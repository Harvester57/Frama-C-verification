From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation AbstractStructure
  TypedMemory.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice
  HptSet.
From MultidimGlueVerified Require Import BoundExp CellLocation.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CellMemory: verified Patricia-backed multi-base memory map with           *)
(** referer-set invariant, tracking scope, parametric hash-consing /          *)
(** O(1) fast-equality hooks, lattice ops, filter, and memexec overwrite.     *)
(**                                                                           *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/cell_memory.ml] ([Make_Generic_Memory]) *)
(** backed by [HptmapVerified] ([ptree] and [pset]) and fixing:               *)
(** - [copy_loses_referers]: every write/replace registers [mem_vars] of the  *)
(**   resulting memory in the referer sets;                                   *)
(** - [scope_drops_referers]: [cm_set_tracking] retains [(tm_top, refs)] for  *)
(**   untracked variables so symbolic bounds in tracked bases remain tracked; *)
(** - [memexec_stale_bounds]: [cm_overwrite] invalidates caller symbolic      *)
(**   bounds referencing any modified base before installing callee memories; *)
(** - [narrow_drops_referers]: [cm_narrow] unions referer sets across both    *)
(**   operands.                                                               *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Bound variables occurring in a memory tree ([mem_vars])                *)
(** ------------------------------------------------------------------------- *)

Definition mb_vars_of (b : mbound) : list var_id :=
  match b with
  | BConst _ => []
  | BVar x _ => [x]
  end.

Fixpoint mem_vars (m : mem) : list var_id :=
  match m with
  | MRaw _ => []
  | MScalar _ _ => []
  | MStruct _ _ flds =>
    flat_map (fun fm => mem_vars (snd fm)) flds
  | MDisj _ cases =>
    flat_map (fun c => mem_vars (snd c)) cases
  | MUnion _ _ m' => mem_vars m'
  | MArray _ start segs _ =>
    mb_vars_of (fst start) ++
    flat_map (fun s => mem_vars (fst s) ++ mb_vars_of (fst (snd s))) segs
  end.

Lemma eval_bound_ext : forall (e e' : env) b,
  (forall x, In x (mb_vars_of b) -> e' x = e x) ->
  eval_bound e' b = eval_bound e b.
Proof.
  intros e e' [c|x c] Heq; simpl in *; [reflexivity |].
  rewrite Heq; [reflexivity | left; reflexivity].
Qed.

Lemma segs_last_ext : forall (e e' : env) (l : Z) (segs : list (mem * abound)),
  (forall x, In x (flat_map (fun s => mem_vars (fst s) ++ mb_vars_of (fst (snd s))) segs) ->
             e' x = e x) ->
  segs_last (eval_bound e') l segs = segs_last (eval_bound e) l segs.
Proof.
  intros e e' l segs. revert l.
  induction segs as [|s q IH]; intros l Heq; simpl in *; [reflexivity |].
  rewrite (eval_bound_ext e e' (fst (snd s))).
  - apply IH. intros x Hx. apply Heq. rewrite in_app_iff. right. exact Hx.
  - intros x Hx. apply Heq. rewrite in_app_iff. left. rewrite in_app_iff. right. exact Hx.
Qed.

Lemma segs_sat_ext : forall (e e' : env) l segs cells,
  Forall (fun s => forall t,
    (forall x, In x (mem_vars (fst s)) -> e' x = e x) ->
    gamma e (fst s) t -> gamma e' (fst s) t) segs ->
  (forall x, In x (flat_map (fun s => mem_vars (fst s) ++ mb_vars_of (fst (snd s))) segs) ->
             e' x = e x) ->
  segs_sat (gamma e) (eval_bound e) l segs cells ->
  segs_sat (gamma e') (eval_bound e') l segs cells.
Proof.
  intros e e' l segs cells HF. revert l.
  induction HF as [|[ms [bs ages]] q Hs Hq IH]; intros l Heq Hsat;
    simpl in Hsat, Heq |- *; [exact I |].
  destruct Hsat as [Hle [Hcell Hrest]].
  assert (Hb : eval_bound e' bs = eval_bound e bs).
  { apply eval_bound_ext. intros x Hx. apply Heq.
    rewrite in_app_iff. left. rewrite in_app_iff. right. exact Hx. }
  rewrite Hb. repeat split; [exact Hle | |].
  - intros i Hi. apply Hs; [| apply Hcell; exact Hi].
    intros x Hx. apply Heq. rewrite in_app_iff. left. rewrite in_app_iff. left. exact Hx.
  - apply IH; [| exact Hrest].
    intros x Hx. apply Heq. rewrite in_app_iff. right. exact Hx.
Qed.

Lemma flds_sat_ext : forall (e e' : env) (padP : ctree -> Prop) flds fi c,
  Forall (fun fm => forall t,
    (forall x, In x (mem_vars (snd fm)) -> e' x = e x) ->
    gamma e (snd fm) t -> gamma e' (snd fm) t) flds ->
  (forall x, In x (flat_map (fun fm => mem_vars (snd fm)) flds) -> e' x = e x) ->
  flds_sat (gamma e) padP flds fi c ->
  flds_sat (gamma e') padP flds fi c.
Proof.
  intros e e' padP flds fi c HF.
  induction HF as [|fm q Hfm Hq IH]; intros Heq Hsat; simpl in *; [exact Hsat |].
  destruct (Z.eqb (fst fm) fi).
  - apply Hfm; [| exact Hsat].
    intros x Hx. apply Heq. rewrite in_app_iff. left. exact Hx.
  - apply IH; [| exact Hsat].
    intros x Hx. apply Heq. rewrite in_app_iff. right. exact Hx.
Qed.

Lemma cases_sat_ext : forall (e e' : env) cases t,
  Forall (fun c => forall t0,
    (forall x, In x (mem_vars (snd c)) -> e' x = e x) ->
    gamma e (snd c) t0 -> gamma e' (snd c) t0) cases ->
  (forall x, In x (flat_map (fun c => mem_vars (snd c)) cases) -> e' x = e x) ->
  cases_sat (gamma e) cases t ->
  cases_sat (gamma e') cases t.
Proof.
  intros e e' cases t HF.
  induction HF as [|c q Hc Hq IH]; intros Heq Hsat; simpl in *; [exact Hsat |].
  destruct Hsat as [Hhd|Htl].
  - left. apply Hc; [| exact Hhd].
    intros x Hx. apply Heq. rewrite in_app_iff. left. exact Hx.
  - right. apply IH; [| exact Htl].
    intros x Hx. apply Heq. rewrite in_app_iff. right. exact Hx.
Qed.

Theorem mem_vars_sound : forall (e e' : env) m t,
  (forall x, In x (mem_vars m) -> e' x = e x) ->
  gamma e m t ->
  gamma e' m t.
Proof.
  intros e e' m. induction m using mem_ind'; intros ct Heq Hg.
  - exact Hg.
  - exact Hg.
  - simpl in *. intros fi. eapply flds_sat_ext; [exact H | exact Heq | apply Hg].
  - simpl in *. eapply cases_sat_ext; [exact H | exact Heq | exact Hg].
  - cbn [mem_vars] in Heq. rewrite gamma_union_iff in Hg |- *.
    intros tg rg Huv. destruct (Hg tg rg Huv) as [Hv Hpad].
    split; [apply IHm; assumption | exact Hpad].
  - cbn [gamma mem_vars] in *. unfold seg_sat in *. destruct Hg as [Hsegs Hpad].
    assert (Hst : eval_bound e' (fst start) = eval_bound e (fst start)).
    { apply eval_bound_ext. intros x Hx. apply Heq. rewrite in_app_iff. left. exact Hx. }
    assert (Hrest : forall x,
      In x (flat_map (fun s => mem_vars (fst s) ++ mb_vars_of (fst (snd s))) segs) ->
      e' x = e x).
    { intros x Hx. apply Heq. rewrite in_app_iff. right. exact Hx. }
    rewrite Hst. split.
    + eapply segs_sat_ext; [exact H | exact Hrest | exact Hsegs].
    + rewrite (segs_last_ext e e' (eval_bound e (fst start)) segs Hrest). exact Hpad.
Qed.

(** ------------------------------------------------------------------------- *)
(** 1b. [mem_vars] preservation across [tm_unify] ([tm_join] and [tm_widen])  *)
(** ------------------------------------------------------------------------- *)

Definition segs_vars (segs : list (mem * abound)) : list var_id :=
  flat_map (fun s => mem_vars (fst s) ++ mb_vars_of (fst (snd s))) segs.

Definition sgm_vars (s : sgm mem) : list var_id :=
  mb_vars_of (fst (sg_start s)) ++ segs_vars (sg_segs s).

Definition strc_vars (s : strc mem) : list var_id :=
  flat_map (fun fm => mem_vars (snd fm)) (st_flds s).

Definition disj_vars (d : disj mem) : list var_id :=
  flat_map (fun c => strc_vars (snd c)) d.

Lemma in_segs_vars_app : forall s1 s2 x,
  In x (segs_vars (s1 ++ s2)) <-> In x (segs_vars s1) \/ In x (segs_vars s2).
Proof.
  intros s1 s2 x. unfold segs_vars. rewrite flat_map_app, in_app_iff. reflexivity.
Qed.

Lemma in_segs_vars_rev : forall s x,
  In x (segs_vars (rev s)) <-> In x (segs_vars s).
Proof.
  induction s as [|h t IH]; intros x; simpl; [reflexivity |].
  rewrite in_segs_vars_app, IH. unfold segs_vars. simpl.
  rewrite app_nil_r, !in_app_iff. tauto.
Qed.

Lemma in_segs_vars_ocons : forall o s x,
  In x (segs_vars (ocons o s)) <->
  (match o with Some h => In x (mem_vars (fst h)) \/ In x (mb_vars_of (fst (snd h))) | None => False end)
  \/ In x (segs_vars s).
Proof.
  intros [h|] s x; simpl.
  - unfold segs_vars. simpl. rewrite !in_app_iff. tauto.
  - tauto.
Qed.

Lemma b_equiv_vars_sub : forall o b b' x,
  In b' (b_equivalent_bounds o b) ->
  In x (mb_vars_of b') ->
  In x (mb_vars_of b).
Proof.
  intros o [c|y c] b' x Hin Hx; cbn [b_equivalent_bounds] in Hin.
  - destruct Hin as [<-|[]]. exact Hx.
  - destruct Hin as [<-|Hin]; [exact Hx |].
    destruct (b_to_integer o (BVar y c)); simpl in Hin; [| contradiction].
    destruct Hin as [<-|[]]. simpl in Hx. contradiction.
Qed.

Lemma find_emerge_vars_sub : forall o1 o2 l u u' x,
  find_emerge o1 o2 l u = Some u' ->
  In x (mb_vars_of (fst u')) ->
  In x (mb_vars_of (fst u)).
Proof.
  intros o1 o2 l u u' x Hfe Hx. unfold find_emerge in Hfe.
  destruct (find (fun b => b_eq o2 (fst l) b) (b_equivalent_bounds o1 (fst u))) as [b|] eqn:Ef;
    [| discriminate].
  inversion Hfe; subst. simpl in Hx.
  apply find_some in Ef. destruct Ef as [Hin _].
  eapply b_equiv_vars_sub; eassumption.
Qed.

Lemma ab_lower_bound_vars_sub : forall bo b1 b2 b x,
  ab_lower_bound bo b1 b2 = Some b ->
  In x (mb_vars_of (fst b)) ->
  In x (mb_vars_of (fst b1)) \/ In x (mb_vars_of (fst b2)).
Proof.
  intros bo b1 b2 b x Hlb Hx. unfold ab_lower_bound, b_lower_bound in Hlb.
  destruct (b_eq o_top (fst b1) (fst b2)).
  - inversion Hlb; subst. left. exact Hx.
  - destruct (b_lo (bo SLeft) (fst b1)), (b_lo (bo SRight) (fst b2)); try discriminate.
    inversion Hlb; subst. simpl in Hx. contradiction.
Qed.

Lemma ab_upper_bound_vars_sub : forall bo b1 b2 b x,
  ab_upper_bound bo b1 b2 = Some b ->
  In x (mb_vars_of (fst b)) ->
  In x (mb_vars_of (fst b1)) \/ In x (mb_vars_of (fst b2)).
Proof.
  intros bo b1 b2 b x Hub Hx. unfold ab_upper_bound, b_upper_bound in Hub.
  destruct (b_eq o_top (fst b1) (fst b2)).
  - inversion Hub; subst. left. exact Hx.
  - destruct (b_hi (bo SLeft) (fst b1)), (b_hi (bo SRight) (fst b2)); try discriminate.
    inversion Hub; subst. simpl in Hx. contradiction.
Qed.

Lemma res_aux_vars_sub : forall o l segs x,
  In x (segs_vars (res_aux o l segs)) -> In x (segs_vars segs).
Proof.
  intros o l segs. revert l. induction segs as [|h t IH]; intros l x H; simpl in *; [exact H |].
  destruct (b_eq o (fst l) (fst (snd h))).
  - unfold segs_vars. simpl. rewrite in_app_iff. right. eapply IH. exact H.
  - unfold segs_vars in H |- *. simpl in H |- *.
    rewrite absorb_age_fst in H. rewrite !in_app_iff in H |- *.
    destruct H as [[H1|H2]|H3]; [left; left; exact H1 | left; right; exact H2 | right; eapply IH; exact H3].
Qed.

Lemma seg_remove_empty_vars_sub : forall o s x,
  In x (sgm_vars (seg_remove_empty o s)) -> In x (sgm_vars s).
Proof.
  intros o s x H. unfold sgm_vars, seg_remove_empty in *. simpl in *.
  rewrite in_app_iff in H |- *. destruct H as [H|H]; [left; exact H | right; eapply res_aux_vars_sub; exact H].
Qed.

Lemma smash2_vars_sub : forall (sm : mem -> mem -> mem) o l s1 s2 s x,
  (forall a b y, In y (mem_vars (sm a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  smash2 o sm l s1 s2 = Some s ->
  In x (mem_vars (fst s)) \/ In x (mb_vars_of (fst (snd s))) ->
  In x (mem_vars (fst s1)) \/ In x (mb_vars_of (fst (snd s1))) \/
  In x (mem_vars (fst s2)) \/ In x (mb_vars_of (fst (snd s2))).
Proof.
  intros sm o l s1 s2 s x Hsm Hs Hx. unfold smash2 in Hs.
  destruct (b_ge o (fst l) (fst (snd s1))); destruct (b_ge o (fst (snd s1)) (fst (snd s2)));
    try discriminate; inversion Hs; subst; simpl in Hx; try tauto.
  destruct Hx as [Hx|Hx]; [| right; right; right; exact Hx].
  destruct (Hsm _ _ _ Hx); tauto.
Qed.

Lemma smash_head_vars_sub : forall (sm : mem -> mem -> mem) o l segs segs' x,
  (forall a b y, In y (mem_vars (sm a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  smash_head o sm l segs = Some segs' ->
  In x (segs_vars segs') ->
  In x (segs_vars segs).
Proof.
  intros sm o l segs segs' x Hsm Hsh Hx.
  destruct segs as [|s1 [|s2 tail]]; simpl in Hsh; try discriminate.
  inversion Hsh; subst. rewrite in_segs_vars_ocons in Hx.
  unfold segs_vars. simpl. rewrite !in_app_iff.
  destruct Hx as [Ho|Ht]; [| right; right; exact Ht].
  destruct (smash2 o sm l s1 s2) as [s|] eqn:Es; [| contradiction].
  destruct (smash2_vars_sub sm o l s1 s2 s x Hsm Es Ho) as [H1|[H2|[H3|H4]]]; tauto.
Qed.

Lemma smash_all_aux_vars_sub : forall (sm : mem -> mem -> mem) o l rest cur x,
  (forall a b y, In y (mem_vars (sm a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  ((match fst (smash_all_aux o sm l cur rest) with Some m => In x (mem_vars m) | None => False end) \/
   In x (mb_vars_of (fst (snd (smash_all_aux o sm l cur rest))))) ->
  In x (mb_vars_of (fst l)) \/ In x (segs_vars (ocons cur rest)).
Proof.
  intros sm o l rest. induction rest as [|s q IH]; intros cur x Hsm Hx; simpl in *.
  - destruct cur as [c|]; simpl in *.
    + unfold segs_vars. simpl. rewrite app_nil_r, in_app_iff. right. exact Hx.
    + destruct Hx as [[]|Hx]. left. exact Hx.
  - destruct cur as [c|].
    + destruct (IH (smash2 o sm l c s) x Hsm Hx) as [Hl|Hr]; [left; exact Hl |].
      right. rewrite in_segs_vars_ocons in Hr.
      unfold segs_vars. simpl. rewrite !in_app_iff.
      destruct Hr as [Ho|Hq]; [| right; right; exact Hq].
      destruct (smash2 o sm l c s) as [c'|] eqn:Ec; [| contradiction].
      destruct (smash2_vars_sub sm o l c s c' x Hsm Ec Ho) as [H1|[H2|[H3|H4]]]; tauto.
    + exact (IH (Some s) x Hsm Hx).
Qed.

Lemma bjoin_vars_sub : forall (f : mem -> mem -> mem) oa ob m x,
  (forall a b y, In y (mem_vars (f a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  bjoin f oa ob = Some m ->
  In x (mem_vars m) ->
  (match oa with Some a => In x (mem_vars a) | None => False end) \/
  (match ob with Some b => In x (mem_vars b) | None => False end).
Proof.
  intros f [a|] [b|] m x Hf Hb Hx; simpl in Hb; try discriminate; inversion Hb; subst; auto.
Qed.

Lemma uend_w_vars_sub : forall (sm : mem -> mem -> mem) o p u r m x,
  uend_w o sm MRaw p u r = Some m ->
  (forall a b y, In y (mem_vars (sm a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  In x (mem_vars m) ->
  match fst r with Some a => In x (mem_vars a) | None => False end.
Proof.
  intros sm o p u r m x Hu Hsm Hx. unfold uend_w in Hu.
  destruct (b_eq o (fst u) (fst (snd r))).
  - rewrite Hu. exact Hx.
  - destruct (bjoin_vars_sub sm (Some (MRaw p)) (fst r) m x Hsm Hu Hx) as [Hm|Hr];
      [simpl in Hm; contradiction | exact Hr].
Qed.

Lemma unify_end_vars_sub : forall bo (sm : side -> mem -> mem -> mem) (f : mem -> mem -> mem)
    p1 p2 l s1 s2 acc res x,
  (forall sd a b y, In y (mem_vars (sm sd a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  (forall a b y, In y (mem_vars (f a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  unify_end bo sm MRaw f p1 p2 l s1 s2 acc = Some res ->
  In x (segs_vars res) ->
  In x (mb_vars_of (fst l)) \/ In x (segs_vars s1) \/ In x (segs_vars s2) \/ In x (segs_vars acc).
Proof.
  intros bo sm f p1 p2 l s1 s2 acc res x Hsm Hf Hue Hx.
  unfold unify_end in Hue.
  set (r1 := smash_all (bo SLeft) (sm SLeft) l s1) in *.
  set (r2 := smash_all (bo SRight) (sm SRight) l s2) in *.
  destruct (ab_upper_bound bo (snd r1) (snd r2)) as [u|] eqn:Eub; [| discriminate].
  inversion Hue; subst. rewrite in_segs_vars_ocons in Hx.
  destruct Hx as [Ho|Hacc]; [| right; right; right; exact Hacc].
  destruct (bjoin f (uend_w (bo SLeft) (sm SLeft) MRaw p1 u r1)
                    (uend_w (bo SRight) (sm SRight) MRaw p2 u r2)) as [w|] eqn:Ebj;
    simpl in Ho; [| contradiction].
  destruct Ho as [Hw|Hu].
  - destruct (bjoin_vars_sub f _ _ w x Hf Ebj Hw) as [H1|H2].
    + destruct (uend_w (bo SLeft) (sm SLeft) MRaw p1 u r1) as [m1|] eqn:Eu1; [| contradiction].
      pose proof (uend_w_vars_sub (sm SLeft) (bo SLeft) p1 u r1 m1 x Eu1 (Hsm SLeft) H1) as Hr1.
      destruct (smash_all_aux_vars_sub (sm SLeft) (bo SLeft) l s1 None x (Hsm SLeft) (or_introl Hr1))
        as [Hl|Hs1]; [left; exact Hl | right; left; exact Hs1].
    + destruct (uend_w (bo SRight) (sm SRight) MRaw p2 u r2) as [m2|] eqn:Eu2; [| contradiction].
      pose proof (uend_w_vars_sub (sm SRight) (bo SRight) p2 u r2 m2 x Eu2 (Hsm SRight) H2) as Hr2.
      destruct (smash_all_aux_vars_sub (sm SRight) (bo SRight) l s2 None x (Hsm SRight) (or_introl Hr2))
        as [Hl|Hs2]; [left; exact Hl | right; right; left; exact Hs2].
  - destruct (ab_upper_bound_vars_sub bo (snd r1) (snd r2) u x Eub Hu) as [H1|H2].
    + destruct (smash_all_aux_vars_sub (sm SLeft) (bo SLeft) l s1 None x (Hsm SLeft) (or_intror H1))
        as [Hl|Hs1]; [left; exact Hl | right; left; exact Hs1].
    + destruct (smash_all_aux_vars_sub (sm SRight) (bo SRight) l s2 None x (Hsm SRight) (or_intror H2))
        as [Hl|Hs2]; [left; exact Hl | right; right; left; exact Hs2].
Qed.

Lemma unify_aux_vars_sub : forall fuel bo (sm : side -> mem -> mem -> mem) (f : mem -> mem -> mem)
    p1 p2 l s1 s2 acc res x,
  (forall sd a b y, In y (mem_vars (sm sd a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  (forall a b y, In y (mem_vars (f a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  unify_aux fuel bo sm MRaw f p1 p2 l s1 s2 acc = Some res ->
  In x (segs_vars res) ->
  In x (mb_vars_of (fst l)) \/ In x (segs_vars s1) \/ In x (segs_vars s2) \/ In x (segs_vars acc).
Proof.
  induction fuel as [|n IH]; intros bo sm f p1 p2 l s1 s2 acc res x Hsm Hf Hu Hx; simpl in Hu;
    [discriminate |].
  destruct (emerging bo l s1 s2) as [v u t|v u t|] eqn:Eem.
  - apply emerging_left in Eem. apply emerge_one_sound in Eem.
    destruct Eem as [u1 [Hs1 Hfe]]. subst s1.
    destruct (b_eq (bo SLeft) (fst l) (fst u)).
    + destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]];
        [left; exact H1 | right; left; unfold segs_vars; simpl; rewrite in_app_iff; right; exact H2
         | right; right; left; exact H3 | right; right; right; exact H4].
    + destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]].
      * right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right.
        eapply find_emerge_vars_sub; eassumption.
      * right; left. unfold segs_vars. simpl. rewrite in_app_iff. right. exact H2.
      * right; right; left. exact H3.
      * unfold segs_vars in H4. simpl in H4. rewrite !in_app_iff in H4.
        destruct H4 as [[Hv|Hu']|Hacc].
        -- right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; left. exact Hv.
        -- right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right.
           eapply find_emerge_vars_sub; eassumption.
        -- right; right; right. exact Hacc.
  - apply emerging_right in Eem. apply emerge_one_sound in Eem.
    destruct Eem as [u1 [Hs2 Hfe]]. subst s2.
    destruct (b_eq (bo SRight) (fst l) (fst u)).
    + destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]];
        [left; exact H1 | right; left; exact H2
         | right; right; left; unfold segs_vars; simpl; rewrite in_app_iff; right; exact H3
         | right; right; right; exact H4].
    + destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]].
      * right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right.
        eapply find_emerge_vars_sub; eassumption.
      * right; left. exact H2.
      * right; right; left. unfold segs_vars. simpl. rewrite in_app_iff. right. exact H3.
      * unfold segs_vars in H4. simpl in H4. rewrite !in_app_iff in H4.
        destruct H4 as [[Hv|Hu']|Hacc].
        -- right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; left. exact Hv.
        -- right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right.
           eapply find_emerge_vars_sub; eassumption.
        -- right; right; right. exact Hacc.
  - destruct s1 as [|x1 t1]; [destruct s2 as [|x2 t2]; [inversion Hu; subst; right; right; right; exact Hx
                                                        | eapply unify_end_vars_sub; eassumption] |].
    destruct s2 as [|x2 t2]; [eapply unify_end_vars_sub; eassumption |].
    destruct (unify_choice _ _ _ _).
    + destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]].
      * right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right. exact H1.
      * right; left. unfold segs_vars. simpl. rewrite in_app_iff. right. exact H2.
      * right; right; left. unfold segs_vars. simpl. rewrite in_app_iff. right. exact H3.
      * unfold segs_vars in H4. simpl in H4. rewrite !in_app_iff in H4.
        destruct H4 as [[Hfv|Hb1]|Hacc].
        -- destruct (Hf _ _ _ Hfv) as [Ha|Hb].
           ++ right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; left. exact Ha.
           ++ right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; left. exact Hb.
        -- right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right. exact Hb1.
        -- right; right; right. exact Hacc.
    + destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]].
      * right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right. exact H1.
      * right; left. unfold segs_vars. simpl. rewrite in_app_iff. right. exact H2.
      * right; right; left. unfold segs_vars. simpl. rewrite in_app_iff. right. exact H3.
      * unfold segs_vars in H4. simpl in H4. rewrite !in_app_iff in H4.
        destruct H4 as [[Hfv|Hb2]|Hacc].
        -- destruct (Hf _ _ _ Hfv) as [Ha|Hb].
           ++ right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; left. exact Ha.
           ++ right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; left. exact Hb.
        -- right; right; left. unfold segs_vars. simpl. rewrite !in_app_iff. left; right. exact Hb2.
        -- right; right; right. exact Hacc.
    + destruct (smash_head (bo SRight) (sm SRight) l (x2 :: t2)) as [s2'|] eqn:Es2.
      * destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]];
          try tauto.
        right; right; left. eapply smash_head_vars_sub; [apply Hsm | exact Es2 | exact H3].
      * eapply unify_end_vars_sub; eassumption.
    + destruct (smash_head (bo SLeft) (sm SLeft) l (x1 :: t1)) as [s1'|] eqn:Es1.
      * destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]];
          try tauto.
        right; left. eapply smash_head_vars_sub; [apply Hsm | exact Es1 | exact H2].
      * eapply unify_end_vars_sub; eassumption.
    + destruct (smash_head (bo SLeft) (sm SLeft) l (x1 :: t1)) as [s1'|] eqn:Es1;
      destruct (smash_head (bo SRight) (sm SRight) l (x2 :: t2)) as [s2'|] eqn:Es2;
      try (eapply unify_end_vars_sub; eassumption).
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ Hsm Hf Hu Hx) as [H1|[H2|[H3|H4]]]; try tauto.
      * right; left. eapply smash_head_vars_sub; [apply Hsm | exact Es1 | exact H2].
      * right; right; left. eapply smash_head_vars_sub; [apply Hsm | exact Es2 | exact H3].
Qed.

Lemma seg_unify_vars_sub : forall bo (sm : side -> mem -> mem -> mem) (f : mem -> mem -> mem)
    a1 a2 res x,
  (forall sd a b y, In y (mem_vars (sm sd a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  (forall a b y, In y (mem_vars (f a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  seg_unify bo sm MRaw f a1 a2 = Some res ->
  In x (sgm_vars res) ->
  In x (sgm_vars a1) \/ In x (sgm_vars a2).
Proof.
  intros bo sm f a1 a2 res x Hsm Hf Hsu Hx. unfold seg_unify in Hsu.
  set (n1 := seg_remove_empty (bo SLeft) a1) in *.
  set (n2 := seg_remove_empty (bo SRight) a2) in *.
  destruct (ab_lower_bound bo (sg_start n1) (sg_start n2)) as [st|] eqn:Elb; [| discriminate].
  set (s1 := if b_eq (bo SLeft) (fst st) (fst (sg_start n1)) then sg_segs n1
             else (MRaw (sg_pad n1), sg_start n1) :: sg_segs n1) in *.
  set (s2 := if b_eq (bo SRight) (fst st) (fst (sg_start n2)) then sg_segs n2
             else (MRaw (sg_pad n2), sg_start n2) :: sg_segs n2) in *.
  destruct (unify_aux _ bo sm MRaw f (sg_pad n1) (sg_pad n2) st s1 s2 []) as [racc|] eqn:Eua;
    [| discriminate].
  inversion Hsu; subst. unfold sgm_vars in Hx. simpl in Hx.
  rewrite in_app_iff, in_segs_vars_rev in Hx.
  assert (Hst : In x (mb_vars_of (fst st)) -> In x (sgm_vars a1) \/ In x (sgm_vars a2)).
  { intros Hs. destruct (ab_lower_bound_vars_sub bo _ _ _ x Elb Hs) as [H1|H2].
    - left. apply (seg_remove_empty_vars_sub (bo SLeft)). unfold sgm_vars. rewrite in_app_iff. left. exact H1.
    - right. apply (seg_remove_empty_vars_sub (bo SRight)). unfold sgm_vars. rewrite in_app_iff. left. exact H2. }
  assert (Hs1 : In x (segs_vars s1) -> In x (sgm_vars a1)).
  { intros H1. apply (seg_remove_empty_vars_sub (bo SLeft)). unfold sgm_vars. rewrite in_app_iff.
    unfold s1 in H1. destruct (b_eq (bo SLeft) (fst st) (fst (sg_start n1))).
    - right. exact H1.
    - unfold segs_vars in H1. simpl in H1. rewrite in_app_iff in H1. exact H1. }
  assert (Hs2 : In x (segs_vars s2) -> In x (sgm_vars a2)).
  { intros H2. apply (seg_remove_empty_vars_sub (bo SRight)). unfold sgm_vars. rewrite in_app_iff.
    unfold s2 in H2. destruct (b_eq (bo SRight) (fst st) (fst (sg_start n2))).
    - right. exact H2.
    - unfold segs_vars in H2. simpl in H2. rewrite in_app_iff in H2. exact H2. }
  destruct Hx as [Hstx|Hracc]; [apply Hst; exact Hstx |].
  destruct (unify_aux_vars_sub _ bo sm f _ _ st s1 s2 [] racc x Hsm Hf Eua Hracc)
    as [H1|[H2|[H3|H4]]]; [apply Hst; exact H1 | left; apply Hs1; exact H2
                           | right; apply Hs2; exact H3 | simpl in H4; contradiction].
Qed.

Lemma raw_to_array_vars_empty : forall o proto b a x,
  raw_to_array o proto b = Some a -> ~ In x (sgm_vars a).
Proof.
  intros o proto b a x Hr. unfold raw_to_array in Hr.
  destruct (seg_hull o proto) as [[l u]|]; [| discriminate].
  simpl in Hr. destruct (Z.leb l u); [| discriminate].
  inversion Hr; subst. unfold sgm_vars, seg_single, segs_vars. simpl. intros [].
Qed.

Lemma fld_find_vars_sub : forall flds fi m x,
  fld_find fi flds = Some m -> In x (mem_vars m) ->
  In x (flat_map (fun fm => mem_vars (snd fm)) flds).
Proof.
  induction flds as [|[k v] q IH]; intros fi m x Hf Hx; simpl in *; [discriminate |].
  rewrite in_app_iff. destruct (Z.eqb k fi).
  - inversion Hf; subst. left. exact Hx.
  - right. eapply IH; eassumption.
Qed.

Lemma st_read_vars_sub : forall s fi x,
  In x (mem_vars (st_read MRaw s fi)) -> In x (strc_vars s).
Proof.
  intros s fi x Hx. unfold st_read in Hx.
  destruct (fld_find fi (st_flds s)) as [m|] eqn:Ef; [| simpl in Hx; contradiction].
  eapply fld_find_vars_sub; eassumption.
Qed.

Lemma st_unify_vars_sub : forall (fu : mem -> mem -> mem) s1 s2 x,
  (forall a b y, In y (mem_vars (fu a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  In x (strc_vars (st_unify MRaw fu s1 s2)) ->
  In x (strc_vars s1) \/ In x (strc_vars s2).
Proof.
  intros fu s1 s2 x Hfu Hx. unfold strc_vars, st_unify in Hx. simpl in Hx.
  rewrite flat_map_app, in_app_iff in Hx.
  destruct Hx as [H1|H2].
  - rewrite in_flat_map in H1. destruct H1 as [[fi m] [Hin Hmv]].
    apply in_map_iff in Hin. destruct Hin as [[fi0 m0] [Heq Hin0]].
    inversion Heq; subst. simpl in Hmv.
    destruct (Hfu _ _ _ Hmv) as [Ha|Hb].
    + left. unfold strc_vars. rewrite in_flat_map. exists (fi, m0). split; assumption.
    + right. eapply st_read_vars_sub; exact Hb.
  - rewrite in_flat_map in H2. destruct H2 as [[fi m] [Hin Hmv]].
    apply in_map_iff in Hin. destruct Hin as [[fi0 m0] [Heq Hin0]].
    inversion Heq; subst. simpl in Hmv. apply filter_In in Hin0. destruct Hin0 as [Hin0 _].
    destruct (Hfu _ _ _ Hmv) as [Ha|Hb]; [simpl in Ha; contradiction |].
    right. unfold strc_vars. rewrite in_flat_map. exists (fi, m0). split; assumption.
Qed.

Lemma dj_insert_vars_sub : forall (mg : strc mem -> strc mem -> strc mem) k s d x,
  (forall a b y, In y (strc_vars (mg a b)) -> In y (strc_vars a) \/ In y (strc_vars b)) ->
  In x (disj_vars (dj_insert mg k s d)) ->
  In x (strc_vars s) \/ In x (disj_vars d).
Proof.
  intros mg k s d. induction d as [|[k0 s0] q IH]; intros x Hmg Hx; simpl in *.
  - unfold disj_vars in Hx. simpl in Hx. rewrite app_nil_r in Hx. left. exact Hx.
  - unfold disj_vars in *. simpl in *.
    destruct (val_eqb k0 k).
    + simpl in Hx. rewrite in_app_iff in Hx |- *.
      destruct Hx as [Hm|Hq]; [| right; right; exact Hq].
      destruct (Hmg _ _ _ Hm) as [Ha|Hb]; [left; exact Ha | right; left; exact Hb].
    + simpl in Hx. rewrite in_app_iff in Hx |- *.
      destruct Hx as [Hs0|Hq]; [right; left; exact Hs0 |].
      destruct (IH x Hmg Hq) as [Ha|Hb]; [left; exact Ha | right; right; exact Hb].
Qed.

Lemma dj_reevaluate_vars_sub : forall toint (mg : strc mem -> strc mem -> strc mem) keys d x,
  (forall a b y, In y (strc_vars (mg a b)) -> In y (strc_vars a) \/ In y (strc_vars b)) ->
  In x (disj_vars (dj_reevaluate toint MRaw mg keys d)) ->
  In x (disj_vars d).
Proof.
  intros toint mg keys d. induction d as [|c q IH]; intros x Hmg Hx; simpl in *; [exact Hx |].
  unfold disj_vars. simpl. rewrite in_app_iff.
  destruct (dj_insert_vars_sub mg _ _ _ x Hmg Hx) as [Hc|Hq];
    [left; exact Hc | right; apply IH; assumption].
Qed.

Lemma dj_find_vars_sub : forall d k s x,
  dj_find k d = Some s -> In x (strc_vars s) -> In x (disj_vars d).
Proof.
  induction d as [|[k0 s0] q IH]; intros k s x Hf Hx; simpl in *; [discriminate |].
  unfold disj_vars. simpl. rewrite in_app_iff.
  destruct (val_eqb k0 k); [inversion Hf; subst; left; exact Hx | right; eapply IH; eassumption].
Qed.

Lemma dj_unify_vars_sub : forall toint (mgl mgr : strc mem -> strc mem -> strc mem)
    (fu : mem -> mem -> mem) d1 d2 x,
  (forall a b y, In y (strc_vars (mgl a b)) -> In y (strc_vars a) \/ In y (strc_vars b)) ->
  (forall a b y, In y (strc_vars (mgr a b)) -> In y (strc_vars a) \/ In y (strc_vars b)) ->
  (forall a b y, In y (mem_vars (fu a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  In x (disj_vars (dj_unify toint MRaw mgl mgr fu d1 d2)) ->
  In x (disj_vars d1) \/ In x (disj_vars d2).
Proof.
  intros toint mgl mgr fu d1 d2 x Hmgl Hmgr Hfu Hx.
  unfold dj_unify in Hx.
  set (keys := key_inter (dj_keys d1) (dj_keys d2)) in *.
  set (m1 := dj_reevaluate toint MRaw mgl keys d1) in *.
  set (m2 := dj_reevaluate toint MRaw mgr keys d2) in *.
  unfold disj_vars in Hx. rewrite flat_map_app, in_app_iff in Hx.
  destruct Hx as [H1|H2].
  - rewrite in_flat_map in H1. destruct H1 as [[k s] [Hin Hs]].
    apply in_map_iff in Hin. destruct Hin as [[k0 s0] [Heq Hin0]].
    simpl in Heq.
    destruct (dj_find k0 m2) as [s2|] eqn:Ef; inversion Heq; subst; simpl in Hs.
    + destruct (st_unify_vars_sub fu s0 s2 x Hfu Hs) as [Ha|Hb].
      * left. apply (dj_reevaluate_vars_sub toint mgl keys d1 x Hmgl).
        unfold disj_vars. rewrite in_flat_map. exists (k, s0). split; assumption.
      * right. apply (dj_reevaluate_vars_sub toint mgr keys d2 x Hmgr).
        eapply dj_find_vars_sub; eassumption.
    + left. apply (dj_reevaluate_vars_sub toint mgl keys d1 x Hmgl).
      unfold disj_vars. rewrite in_flat_map. exists (k, s). split; assumption.
  - rewrite in_flat_map in H2. destruct H2 as [[k s] [Hin Hs]].
    apply filter_In in Hin. destruct Hin as [Hin _].
    right. apply (dj_reevaluate_vars_sub toint mgr keys d2 x Hmgr).
    unfold disj_vars. rewrite in_flat_map. exists (k, s). split; assumption.
Qed.

Lemma tm_weak_erase_vars_sub : forall b m x,
  In x (mem_vars (tm_weak_erase b m)) -> In x (mem_vars m).
Proof.
  intros b m. induction m as [b'|v ty|ci pad flds IH|ci cases IH|fi pad m IH|cell st sg pd IH]
    using mem_ind'; intros x Hx; simpl in *; try contradiction.
  - destruct (bit_is_any b); simpl in Hx; contradiction.
  - rewrite in_flat_map in Hx |- *. destruct Hx as [[fi m0] [Hin Hmv]].
    apply in_map_iff in Hin. destruct Hin as [[fi1 m1] [Heq Hin1]].
    inversion Heq; subst. simpl in Hmv.
    exists (fi, m1). split; [exact Hin1 |].
    rewrite Forall_forall in IH. apply (IH (fi, m1) Hin1 x Hmv).
  - destruct cases as [|c0 q]; [simpl in Hx; contradiction |].
    cbn [mem_vars] in Hx. rewrite in_flat_map in Hx. destruct Hx as [[v m0] [Hin Hmv]].
    apply in_map_iff in Hin. destruct Hin as [[v1 m1] [Heq Hin1]].
    inversion Heq; subst. simpl in Hmv.
    rewrite in_flat_map. exists (v, m1). split; [exact Hin1 |].
    rewrite Forall_forall in IH. apply (IH (v, m1) Hin1 x Hmv).
  - apply IH. exact Hx.
Qed.

Lemma to_strc0_vars_sub : forall m x,
  In x (strc_vars (to_strc0 m)) -> In x (mem_vars m).
Proof.
  intros [b|v ty|ci pad flds|ci cases|fi pad m|cell st sg pd] x Hx;
    unfold to_strc0, strc_vars in Hx; simpl in *; try contradiction.
  exact Hx.
Qed.

Lemma to_d_vars_sub : forall cases x,
  In x (disj_vars (to_d cases)) ->
  In x (flat_map (fun c => mem_vars (snd c)) cases).
Proof.
  induction cases as [|c q IH]; intros x Hx; simpl in *; [exact Hx |].
  unfold disj_vars in Hx. simpl in Hx. rewrite in_app_iff in Hx |- *.
  destruct Hx as [Hc|Hq]; [left; apply to_strc0_vars_sub; exact Hc | right; apply IH; exact Hq].
Qed.

Lemma of_d_vars_sub : forall ci d x,
  In x (flat_map (fun c => mem_vars (snd c)) (of_d ci d)) ->
  In x (disj_vars d).
Proof.
  intros ci d. induction d as [|[k s] q IH]; intros x Hx; simpl in *; [exact Hx |].
  unfold disj_vars. simpl. rewrite in_app_iff in Hx |- *.
  destruct Hx as [Hs|Hq]; [left; exact Hs | right; apply IH; exact Hq].
Qed.

Lemma unify_step_vars_sub : forall c bo fv (rc : mem -> mem -> mem)
    (sm : side -> mem -> mem -> mem) m1 m2 x,
  (forall a b y, In y (mem_vars (rc a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  (forall sd a b y, In y (mem_vars (sm sd a b)) -> In y (mem_vars a) \/ In y (mem_vars b)) ->
  In x (mem_vars (unify_step c bo fv rc sm m1 m2)) ->
  In x (mem_vars m1) \/ In x (mem_vars m2).
Proof.
  intros c bo fv rc sm m1 m2 x Hrc Hsm.
  assert (Hu_str : forall ci s1 s2 y,
            In y (mem_vars (u_struct rc ci s1 s2)) -> In y (strc_vars s1) \/ In y (strc_vars s2)).
  { intros ci s1 s2 y Hy. apply (st_unify_vars_sub rc s1 s2 y Hrc Hy). }
  assert (Hu_dj : forall ci d1 d2 y,
            In y (mem_vars (u_disj sm rc ci d1 d2)) -> In y (disj_vars d1) \/ In y (disj_vars d2)).
  { intros ci d1 d2 y Hy. unfold u_disj in Hy. simpl in Hy. apply of_d_vars_sub in Hy.
    apply (dj_unify_vars_sub tm_toint (st_unify MRaw (sm SLeft)) (st_unify MRaw (sm SRight)) rc
             d1 d2 y (fun a b z Hz => st_unify_vars_sub (sm SLeft) a b z (Hsm SLeft) Hz)
             (fun a b z Hz => st_unify_vars_sub (sm SRight) a b z (Hsm SRight) Hz) Hrc Hy). }
  assert (Hu_arr : forall cell a1 a2 fbk y,
            In y (mem_vars (u_arr bo sm rc cell a1 a2 fbk)) ->
            In y (sgm_vars a1) \/ In y (sgm_vars a2) \/ In y (mem_vars fbk)).
  { intros cell a1 a2 fbk y Hy. unfold u_arr in Hy.
    destruct (seg_unify bo sm MRaw rc a1 a2) as [r|] eqn:Esu; [| right; right; exact Hy].
    destruct (seg_unify_vars_sub bo sm rc a1 a2 r y Hsm Hrc Esu Hy); tauto. }
  destruct m1 as [b1|v1 t1|ci1 pad1 flds1|ci1 cases1|f1 p1 v1|c1 st1 sg1 pd1];
  destruct m2 as [b2|v2 t2|ci2 pad2 flds2|ci2 cases2|f2 p2 v2|c2 st2 sg2 pd2];
  cbn [unify_step]; intros Hx;
  try (simpl in Hx; contradiction);
  try (right; apply tm_weak_erase_vars_sub with (b := b1); exact Hx);
  try (left; apply tm_weak_erase_vars_sub with (b := b2); exact Hx).
  - destruct (Hu_str ci2 (st_of_raw b1) (mk_strc pad2 flds2) x Hx) as [H1|H2];
      [simpl in H1; contradiction | right; exact H2].
  - destruct (Hu_dj ci2 (dj_of_raw tm_toint MRaw (cfg_keys c ci2) b1) (to_d cases2) x Hx) as [H1|H2];
      [simpl in H1; contradiction | right; apply to_d_vars_sub; exact H2].
  - destruct (raw_to_array (bo SRight) (mk_sgm st2 sg2 pd2) b1) as [a1|] eqn:Era.
    + destruct (Hu_arr c2 a1 (mk_sgm st2 sg2 pd2) _ x Hx) as [H1|[H2|H3]].
      * exfalso. eapply raw_to_array_vars_empty; eassumption.
      * right. exact H2.
      * right. eapply tm_weak_erase_vars_sub; exact H3.
    + right. eapply tm_weak_erase_vars_sub; exact Hx.
  - destruct (are_typ_compatible t1 t2); simpl in Hx; contradiction.
  - destruct (Hu_str ci1 (mk_strc pad1 flds1) (st_of_raw b2) x Hx) as [H1|H2];
      [left; exact H1 | simpl in H2; contradiction].
  - destruct (Z.eqb ci1 ci2); [| simpl in Hx; contradiction].
    apply (Hu_str ci1 (mk_strc pad1 flds1) (mk_strc pad2 flds2) x Hx).
  - destruct (Hu_dj ci1 (to_d cases1) (dj_of_raw tm_toint MRaw (cfg_keys c ci1) b2) x Hx) as [H1|H2];
      [left; apply to_d_vars_sub; exact H1 | simpl in H2; contradiction].
  - destruct (Z.eqb ci1 ci2); [| simpl in Hx; contradiction].
    destruct (Hu_dj ci1 (to_d cases1) (to_d cases2) x Hx) as [H1|H2];
      [left | right]; apply to_d_vars_sub; assumption.
  - destruct (Z.eqb f1 f2); [| simpl in Hx; contradiction].
    simpl in Hx |- *. apply Hrc. exact Hx.
  - destruct (raw_to_array (bo SLeft) (mk_sgm st1 sg1 pd1) b2) as [a2|] eqn:Era.
    + destruct (Hu_arr c1 (mk_sgm st1 sg1 pd1) a2 _ x Hx) as [H1|[H2|H3]].
      * left. exact H1.
      * exfalso. eapply raw_to_array_vars_empty; eassumption.
      * left. eapply tm_weak_erase_vars_sub; exact H3.
    + left. eapply tm_weak_erase_vars_sub; exact Hx.
  - destruct (are_typ_compatible c1 c2); [| simpl in Hx; contradiction].
    destruct (Hu_arr c1 (mk_sgm st1 sg1 pd1) (mk_sgm st2 sg2 pd2) _ x Hx) as [H1|[H2|H3]];
      [left; exact H1 | right; exact H2 | simpl in H3; contradiction].
Qed.

Theorem mem_vars_tm_unify_subset : forall c n bo fv m1 m2 x,
  In x (mem_vars (tm_unify n c bo fv m1 m2)) ->
  In x (mem_vars m1) \/ In x (mem_vars m2).
Proof.
  intros c n. induction n as [|n IH]; intros bo fv m1 m2 x Hx; cbn [tm_unify] in Hx;
    [simpl in Hx; contradiction |].
  eapply unify_step_vars_sub; [| | exact Hx].
  - intros a b y Hy. eapply IH; exact Hy.
  - intros sd a b y Hy. eapply IH; exact Hy.
Qed.

Lemma mem_vars_tm_join_subset : forall c bo m1 m2 x,
  In x (mem_vars (tm_join c bo m1 m2)) ->
  In x (mem_vars m1) \/ In x (mem_vars m2).
Proof. intros c bo m1 m2 x. apply mem_vars_tm_unify_subset. Qed.

Lemma mem_vars_tm_widen_subset : forall c bo hints m1 m2 x,
  In x (mem_vars (tm_widen c bo hints m1 m2)) ->
  In x (mem_vars m1) \/ In x (mem_vars m2).
Proof. intros c bo hints m1 m2 x. apply mem_vars_tm_unify_subset. Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Patricia-backed multi-base state ([cm_state]) and HC hook record       *)
(** ------------------------------------------------------------------------- *)

Definition cm_entry : Type := (mem * pset)%type.

Record cm_hc : Type := mk_cm_hc {
  hc_intern_map : ptree cm_entry -> ptree cm_entry;
  hc_fast_eq_map : ptree cm_entry -> ptree cm_entry -> bool;
  hc_intern_ps : pset -> pset;
  hc_fast_eq_ps : pset -> pset -> bool;
  hc_intern_mem : mem -> mem;
  hc_fast_eq_mem : mem -> mem -> bool;
  hc_intern_entry : cm_entry -> cm_entry;
  hc_fast_eq_entry : cm_entry -> cm_entry -> bool
}.

Definition cm_hc_id : cm_hc := mk_cm_hc
  (fun t => t) (fun _ _ => false)
  (fun s => s) (fun _ _ => false)
  (fun m => m) (fun _ _ => false)
  (fun e => e) (fun _ _ => false).

Definition cm_hc_spec (hc : cm_hc) : Prop :=
  (forall t, hc_intern_map hc t = t) /\
  (forall t1 t2, hc_fast_eq_map hc t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) /\
  (forall s, hc_intern_ps hc s = s) /\
  (forall s1 s2, hc_fast_eq_ps hc s1 s2 = true -> forall k, pt_find k s1 = pt_find k s2) /\
  (forall m, hc_intern_mem hc m = m) /\
  (forall m1 m2, hc_fast_eq_mem hc m1 m2 = true -> m1 = m2) /\
  (forall e, hc_intern_entry hc e = e) /\
  (forall e1 e2, hc_fast_eq_entry hc e1 e2 = true -> e1 = e2).

Lemma cm_hc_id_spec : cm_hc_spec cm_hc_id.
Proof. repeat split; intros; try reflexivity; discriminate. Qed.

(** The multi-base state of [Cell_memory.Make_Generic_Memory]:
    - [cm_map] is a canonical Patricia tree mapping each base to [(memory, referers)];
    - [cm_tracked] is [None] (track all bases) or [Some ps] ([eva_domain_scope]). *)
Record cm_state : Type := mk_cm_state {
  cm_map : ptree cm_entry;
  cm_tracked : option pset
}.

Definition wf_cm_state (st : cm_state) : Prop :=
  wf_ptree (cm_map st) /\
  (forall b m r, pt_find b (cm_map st) = Some (m, r) -> wf_pset r) /\
  (match cm_tracked st with None => True | Some ts => wf_pset ts end).

Definition cm_top : cm_state := mk_cm_state pt_empty None.

Definition cm_is_empty (st : cm_state) : bool := pt_is_empty (cm_map st).

Definition cm_cardinal (st : cm_state) : nat := pt_cardinal (cm_map st).

Definition cm_find_entry (st : cm_state) (b : base_id) : cm_entry :=
  match pt_find b (cm_map st) with
  | Some e => e
  | None => (tm_top, ps_empty)
  end.

Definition cm_find_mem (st : cm_state) (b : base_id) : mem :=
  fst (cm_find_entry st b).

Definition cm_find_refs_set (st : cm_state) (x : var_id) : pset :=
  snd (cm_find_entry st x).

Definition cm_find_refs (st : cm_state) (x : var_id) : list base_id :=
  ps_elements (cm_find_refs_set st x).

Definition cm_covers_base (tracked : option pset) (b : base_id) : bool :=
  match tracked with
  | None => true
  | Some bs => ps_mem b bs
  end.

Lemma wf_cm_find_refs_set : forall st x,
  wf_cm_state st -> wf_pset (cm_find_refs_set st x).
Proof.
  intros st x [_ [Hr _]]. unfold cm_find_refs_set, cm_find_entry.
  destruct (pt_find x (cm_map st)) as [[m r]|] eqn:Ef; [eapply Hr; exact Ef | apply wf_ps_empty].
Qed.

Lemma tm_is_top_eq : forall m, tm_is_top m = true -> m = tm_top.
Proof.
  intros [b| | | | |] H; try discriminate.
  destruct b as [| |bs i]; try discriminate.
  destruct bs, i; try discriminate. reflexivity.
Qed.

Lemma ps_is_empty_eq : forall s, ps_is_empty s = true -> s = ps_empty.
Proof. intros [| |]; simpl; intros H; [reflexivity | discriminate | discriminate]. Qed.

(** Concrete multi-base store and concretization. *)
Definition cstore : Type := base_id -> ctree.

Definition gamma_cm (e : env) (st : cm_state) (cs : cstore) : Prop :=
  forall b, gamma e (cm_find_mem st b) (cs b).

(** Referer-set invariant: whenever variable [x] occurs in any symbolic bound
    of base [b]'s memory, [b] is recorded in [x]'s referer set. *)
Definition ref_inv (st : cm_state) : Prop :=
  forall b x, In x (mem_vars (cm_find_mem st b)) -> ps_mem b (cm_find_refs_set st x) = true.

Lemma ref_inv_list_iff : forall st,
  wf_cm_state st ->
  (ref_inv st <-> forall b x, In x (mem_vars (cm_find_mem st b)) -> In b (cm_find_refs st x)).
Proof.
  intros st Hwf. split; intros H b x Hx.
  - apply ps_elements_In_iff; [apply wf_cm_find_refs_set; exact Hwf | apply H; exact Hx].
  - apply ps_elements_In_iff; [apply wf_cm_find_refs_set; exact Hwf | apply H; exact Hx].
Qed.

Theorem cm_top_wf : wf_cm_state cm_top.
Proof.
  repeat split; [apply wf_pt_empty | intros b m r H; unfold cm_top, pt_empty, pt_find in H; simpl in H; discriminate].
Qed.

Theorem cm_top_sound : forall e cs, gamma_cm e cm_top cs.
Proof. intros e cs b. unfold cm_find_mem, cm_find_entry, cm_top, pt_empty, pt_find. cbn [cm_map pt_find_aux fst]. apply tm_top_sound. Qed.

Theorem cm_top_ref_inv : ref_inv cm_top.
Proof. intros b x H. unfold cm_find_mem, cm_find_entry, cm_top, pt_empty, pt_find in H. simpl in H. contradiction. Qed.

(** Helper lemmas connecting [ps_fold], [ps_elements], [NoDup], and [ps_of_list_hc]. *)

Lemma fold_left_map : forall {A B C : Type} (f : C -> B -> C) (g : A -> B) (l : list A) (acc : C),
  fold_left f (map g l) acc = fold_left (fun a x => f a (g x)) l acc.
Proof.
  intros A B C f g l. induction l as [|h t IH]; intros acc; simpl; [reflexivity | apply IH].
Qed.

Lemma ps_fold_elements : forall {A : Type} (f : Z -> A -> A) (s : pset) (acc : A),
  ps_fold f s acc = fold_left (fun a k => f k a) (ps_elements s) acc.
Proof.
  intros A f s acc. unfold ps_fold, ps_elements.
  rewrite pt_fold_to_list, fold_left_map. reflexivity.
Qed.

Lemma sorted_encoded_head_lt : forall {V : Type} k1 v1 (l : list (Z * V)),
  sorted_encoded ((k1, v1) :: l) ->
  forall k2 v2, In (k2, v2) l -> encode_key k1 < encode_key k2.
Proof.
  intros V k1 v1 l. revert k1 v1.
  induction l as [|[k2 v2] q IH]; intros k1 v1 Hs k3 v3 Hin; [contradiction |].
  inversion Hs as [| | ? ? ? ? ? Hlt Hs']; subst.
  destruct Hin as [Heq|Hin].
  - inversion Heq; subst. exact Hlt.
  - pose proof (IH k2 v2 Hs' k3 v3 Hin). lia.
Qed.

Lemma sorted_encoded_NoDup_fst : forall {V : Type} (l : list (Z * V)),
  sorted_encoded l -> NoDup (map fst l).
Proof.
  intros V l. induction l as [|[k1 v1] q IH]; intros Hs; simpl; [constructor |].
  constructor.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as [[k2 v2] [Heq Hin]].
    simpl in Heq. subst k2.
    pose proof (sorted_encoded_head_lt k1 v1 q Hs k1 v2 Hin). lia.
  - apply IH. inversion Hs; [constructor | assumption].
Qed.

Lemma ps_elements_NoDup : forall s, wf_pset s -> NoDup (ps_elements s).
Proof.
  intros s Hs. unfold ps_elements. apply sorted_encoded_NoDup_fst, pt_to_list_sorted. exact Hs.
Qed.

Lemma wf_ps_of_list_hc : forall intern l,
  (forall s, intern s = s) -> wf_pset (ps_of_list_hc intern l).
Proof.
  intros intern l Hintern. induction l as [|k q IH]; simpl; [apply wf_ps_empty |].
  apply wf_pt_add_hc; assumption.
Qed.

Lemma ps_mem_of_list_hc : forall intern l k,
  (forall s, intern s = s) ->
  ps_mem k (ps_of_list_hc intern l) = true <-> In k l.
Proof.
  intros intern l k Hintern. induction l as [|h t IH]; simpl.
  - split; [discriminate | intros []].
  - unfold ps_mem, pt_mem, ps_add_hc.
    rewrite pt_find_add_hc; [| exact Hintern | apply wf_ps_of_list_hc; exact Hintern].
    destruct (Z.eqb_spec k h) as [Heq|Hne].
    + subst k. split; [intros _; left; reflexivity | intros _; reflexivity].
    + fold (pt_mem k (ps_of_list_hc intern t)). fold (ps_mem k (ps_of_list_hc intern t)).
      rewrite IH. split; [intros H; right; exact H | intros [Heq|Ht]; [exfalso; apply Hne; symmetry; exact Heq | exact Ht]].
Qed.

Lemma wf_ps_union_hc : forall intern fast_eq s1 s2,
  (forall s, intern s = s) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset s1 -> wf_pset s2 ->
  wf_pset (ps_union_hc intern fast_eq s1 s2).
Proof.
  intros intern fast_eq s1 s2 Hintern Hfeq H1 H2. unfold ps_union_hc.
  apply (proj1 (pt_join_hc_spec intern fast_eq (fun _ _ => true) (fun _ _ _ => tt)
                  Hintern Hfeq (fun u1 u2 _ => unit_eq u1 u2) (fun _ u => unit_eq tt u) s1 s2 H1 H2)).
Qed.

Lemma ps_mem_union_hc : forall intern fast_eq s1 s2 k,
  (forall s, intern s = s) ->
  (forall a b, fast_eq a b = true -> forall k0, pt_find k0 a = pt_find k0 b) ->
  wf_pset s1 -> wf_pset s2 ->
  ps_mem k (ps_union_hc intern fast_eq s1 s2) = orb (ps_mem k s1) (ps_mem k s2).
Proof.
  intros intern fast_eq s1 s2 k Hintern Hfeq H1 H2. unfold ps_mem, pt_mem, ps_union_hc.
  rewrite (proj2 (pt_join_hc_spec intern fast_eq (fun _ _ => true) (fun _ _ _ => tt)
                    Hintern Hfeq (fun u1 u2 _ => unit_eq u1 u2) (fun _ u => unit_eq tt u) s1 s2 H1 H2) k).
  destruct (pt_find k s1), (pt_find k s2); reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Canonical map update, referer registration, and [cm_write_base_hc]     *)
(** ------------------------------------------------------------------------- *)

Definition cm_put_entry_hc (hc : cm_hc) (b : base_id) (m : mem) (r : pset)
    (mp : ptree cm_entry) : ptree cm_entry :=
  if tm_is_top m && ps_is_empty r then
    pt_remove_hc (hc_intern_map hc) b mp
  else
    let e := hc_intern_entry hc (hc_intern_mem hc m, r) in
    pt_add_hc (hc_intern_map hc) b e mp.

Lemma cm_put_entry_hc_wf : forall hc b m r mp,
  cm_hc_spec hc ->
  wf_ptree mp ->
  (forall b0 m0 r0, pt_find b0 mp = Some (m0, r0) -> wf_pset r0) ->
  wf_pset r ->
  wf_ptree (cm_put_entry_hc hc b m r mp) /\
  (forall b0 m0 r0, pt_find b0 (cm_put_entry_hc hc b m r mp) = Some (m0, r0) -> wf_pset r0).
Proof.
  intros hc b m r mp [Him [_ [_ [_ [Hime [_ [Hie _]]]]]]] Hwf Hwr Hr.
  unfold cm_put_entry_hc.
  destruct (tm_is_top m && ps_is_empty r).
  - split; [apply wf_pt_remove_hc; assumption |].
    intros b0 m0 r0 Hf. rewrite pt_find_remove_hc in Hf; [| exact Him | exact Hwf].
    destruct (Z.eqb b0 b); [discriminate | eapply Hwr; exact Hf].
  - split; [apply wf_pt_add_hc; assumption |].
    intros b0 m0 r0 Hf. rewrite pt_find_add_hc in Hf; [| exact Him | exact Hwf].
    destruct (Z.eqb b0 b).
    + rewrite Hie, Hime in Hf. inversion Hf; subst. exact Hr.
    + eapply Hwr; exact Hf.
Qed.

Lemma cm_put_entry_hc_find_eq : forall hc b m r mp,
  cm_hc_spec hc -> wf_ptree mp ->
  (match pt_find b (cm_put_entry_hc hc b m r mp) with
   | Some e => e
   | None => (tm_top, ps_empty)
   end) = (m, r).
Proof.
  intros hc b m r mp [Him [_ [_ [_ [Hime [_ [Hie _]]]]]]] Hwf.
  unfold cm_put_entry_hc. destruct (tm_is_top m && ps_is_empty r) eqn:E.
  - apply andb_true_iff in E. destruct E as [Ht He].
    rewrite pt_find_remove_hc; [| exact Him | exact Hwf].
    rewrite Z.eqb_refl. rewrite (tm_is_top_eq m Ht), (ps_is_empty_eq r He). reflexivity.
  - rewrite pt_find_add_hc; [| exact Him | exact Hwf].
    rewrite Z.eqb_refl, Hie, Hime. reflexivity.
Qed.

Lemma cm_put_entry_hc_find_neq : forall hc b b' m r mp,
  cm_hc_spec hc -> wf_ptree mp -> b' <> b ->
  pt_find b' (cm_put_entry_hc hc b m r mp) = pt_find b' mp.
Proof.
  intros hc b b' m r mp [Him _] Hwf Hne. unfold cm_put_entry_hc.
  destruct (tm_is_top m && ps_is_empty r).
  - rewrite pt_find_remove_hc; [| exact Him | exact Hwf].
    destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
  - rewrite pt_find_add_hc; [| exact Him | exact Hwf].
    destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
Qed.

Definition cm_add_ref_one_hc (hc : cm_hc) (st : cm_state)
    (referee : base_id) (referer : base_id) : cm_state :=
  let '(m, refs) := cm_find_entry st referee in
  if ps_mem referer refs then st
  else
    let refs' := ps_add_hc (hc_intern_ps hc) referer refs in
    mk_cm_state (cm_put_entry_hc hc referee m refs' (cm_map st)) (cm_tracked st).

Definition cm_add_references_ps_hc (hc : cm_hc) (st : cm_state)
    (referee : base_id) (referers' : pset) : cm_state :=
  if ps_is_empty referers' then st
  else
    let '(m, refs) := cm_find_entry st referee in
    let refs' := ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) refs referers' in
    if hc_fast_eq_ps hc refs refs' then st
    else mk_cm_state (cm_put_entry_hc hc referee m refs' (cm_map st)) (cm_tracked st).

Definition cm_add_references_hc (hc : cm_hc) (st : cm_state)
    (referee : base_id) (referers' : list base_id) : cm_state :=
  cm_add_references_ps_hc hc st referee (ps_of_list_hc (hc_intern_ps hc) referers').

Definition cm_add_references (st : cm_state) (referee : base_id) (referers' : list base_id) :
    cm_state :=
  cm_add_references_hc cm_hc_id st referee referers'.

Lemma cm_add_ref_one_hc_wf : forall hc st referee referer,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_add_ref_one_hc hc st referee referer).
Proof.
  intros hc st referee referer Hhc Hwf.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_add_ref_one_hc.
  destruct (cm_find_entry st referee) as [m refs] eqn:Ee.
  destruct (ps_mem referer refs); [exact Hwf |].
  assert (Hrefs : wf_pset refs).
  { replace refs with (cm_find_refs_set st referee) by (unfold cm_find_refs_set; rewrite Ee; reflexivity).
    apply wf_cm_find_refs_set; exact Hwf. }
  destruct Hwf as [Hm [Hwr Htr]].
  destruct (cm_put_entry_hc_wf hc referee m (ps_add_hc (hc_intern_ps hc) referer refs) (cm_map st)
              Hhc' Hm Hwr (wf_pt_add_hc (hc_intern_ps hc) referer tt refs Hip Hrefs)) as [Hm' Hwr'].
  repeat split; assumption.
Qed.

Lemma cm_add_ref_one_hc_tracked : forall hc st referee referer,
  cm_tracked (cm_add_ref_one_hc hc st referee referer) = cm_tracked st.
Proof.
  intros hc st referee referer. unfold cm_add_ref_one_hc.
  destruct (cm_find_entry st referee) as [m refs].
  destruct (ps_mem referer refs); reflexivity.
Qed.

Lemma cm_add_ref_one_hc_mem : forall hc st referee referer b,
  cm_hc_spec hc -> wf_cm_state st ->
  cm_find_mem (cm_add_ref_one_hc hc st referee referer) b = cm_find_mem st b.
Proof.
  intros hc st referee referer b Hhc [Hwf _].
  unfold cm_add_ref_one_hc.
  destruct (cm_find_entry st referee) as [m refs] eqn:Ee.
  destruct (ps_mem referer refs); [reflexivity |].
  unfold cm_find_mem, cm_find_entry. cbn [cm_map].
  destruct (Z.eqb_spec b referee) as [Heq|Hne].
  - subst b. rewrite cm_put_entry_hc_find_eq; [| exact Hhc | exact Hwf].
    unfold cm_find_entry in Ee. rewrite Ee. reflexivity.
  - rewrite cm_put_entry_hc_find_neq; [reflexivity | exact Hhc | exact Hwf | exact Hne].
Qed.

Lemma cm_add_ref_one_hc_refs : forall hc st referee referer x b,
  cm_hc_spec hc -> wf_cm_state st ->
  ps_mem b (cm_find_refs_set (cm_add_ref_one_hc hc st referee referer) x) = true <->
  ps_mem b (cm_find_refs_set st x) = true \/ (x = referee /\ b = referer).
Proof.
  intros hc st referee referer x b Hhc Hwf.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_add_ref_one_hc.
  destruct (cm_find_entry st referee) as [m refs] eqn:Ee.
  assert (Hrefs_eq : cm_find_refs_set st referee = refs)
    by (unfold cm_find_refs_set; rewrite Ee; reflexivity).
  assert (Hrefs : wf_pset refs) by (rewrite <- Hrefs_eq; apply wf_cm_find_refs_set; exact Hwf).
  destruct (ps_mem referer refs) eqn:Emem.
  - split; [intros H; left; exact H | intros [H|[-> ->]]; [exact H | rewrite Hrefs_eq; exact Emem]].
  - unfold cm_find_refs_set, cm_find_entry. cbn [cm_map].
    destruct (Z.eqb_spec x referee) as [Heq|Hne].
    + subst x. rewrite cm_put_entry_hc_find_eq; [| exact Hhc' | exact (proj1 Hwf)].
      cbn [snd]. unfold ps_mem, pt_mem, ps_add_hc.
      rewrite pt_find_add_hc; [| exact Hip | exact Hrefs].
      fold (pt_mem b refs). fold (ps_mem b refs). rewrite <- Hrefs_eq.
      destruct (Z.eqb_spec b referer) as [Hb|Hnb].
      * subst b. split; [intros _; right; split; reflexivity | intros _; reflexivity].
      * split; [intros H; left; exact H | intros [H|[_ Hb]]; [exact H | contradiction]].
    + rewrite cm_put_entry_hc_find_neq; [| exact Hhc' | exact (proj1 Hwf) | exact Hne].
      fold (cm_find_entry st x). fold (cm_find_refs_set st x).
      split; [intros H; left; exact H | intros [H|[Heq _]]; [exact H | contradiction]].
Qed.

Lemma cm_add_refs_fold_wf : forall hc l b st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (fold_left (fun s r => cm_add_ref_one_hc hc s r b) l st).
Proof.
  intros hc l b. induction l as [|r q IH]; intros st Hhc Hwf; simpl; [exact Hwf |].
  apply IH; [exact Hhc | apply cm_add_ref_one_hc_wf; assumption].
Qed.

Lemma cm_add_refs_fold_tracked : forall hc l b st,
  cm_tracked (fold_left (fun s r => cm_add_ref_one_hc hc s r b) l st) = cm_tracked st.
Proof.
  intros hc l b. induction l as [|r q IH]; intros st; simpl; [reflexivity |].
  rewrite IH, cm_add_ref_one_hc_tracked. reflexivity.
Qed.

Lemma cm_add_refs_fold_mem : forall hc l b st b0,
  cm_hc_spec hc -> wf_cm_state st ->
  cm_find_mem (fold_left (fun s r => cm_add_ref_one_hc hc s r b) l st) b0 = cm_find_mem st b0.
Proof.
  intros hc l b. induction l as [|r q IH]; intros st b0 Hhc Hwf; simpl; [reflexivity |].
  rewrite IH; [apply cm_add_ref_one_hc_mem; assumption
              | exact Hhc | apply cm_add_ref_one_hc_wf; assumption].
Qed.

Lemma cm_add_refs_fold_refs : forall hc l b st x b0,
  cm_hc_spec hc -> wf_cm_state st ->
  ps_mem b0 (cm_find_refs_set (fold_left (fun s r => cm_add_ref_one_hc hc s r b) l st) x) = true <->
  ps_mem b0 (cm_find_refs_set st x) = true \/ (In x l /\ b0 = b).
Proof.
  intros hc l b. induction l as [|r q IH]; intros st x b0 Hhc Hwf; simpl.
  - split; [intros H; left; exact H | intros [H|[[] _]]; exact H].
  - rewrite IH; [| exact Hhc | apply cm_add_ref_one_hc_wf; assumption].
    rewrite cm_add_ref_one_hc_refs; [| exact Hhc | exact Hwf].
    split.
    + intros [[H|[Heq Hb]]|[Hq Hb]];
        [left; exact H | right; split; [left; symmetry; exact Heq | exact Hb]
         | right; split; [right; exact Hq | exact Hb]].
    + intros [H|[[Heq|Hq] Hb]];
        [left; left; exact H | left; right; split; [symmetry; exact Heq | exact Hb]
         | right; split; [exact Hq | exact Hb]].
Qed.

(** Fundamental invariant-preserving single-base memory update:
    interns [m'], short-circuits in O(log N) if unchanged, otherwise updates
    [b]'s memory to [m'] and registers every variable in [mem_vars m'] as
    having [b] in its referer set. *)
Definition cm_write_base_hc (hc : cm_hc) (st : cm_state) (b : base_id) (m' : mem) : cm_state :=
  let m'' := hc_intern_mem hc m' in
  match pt_find b (cm_map st) with
  | None =>
    if tm_is_top m'' then st
    else
      let st1 := mk_cm_state (cm_put_entry_hc hc b m'' ps_empty (cm_map st)) (cm_tracked st) in
      fold_left (fun s r => cm_add_ref_one_hc hc s r b) (mem_vars m'') st1
  | Some (old_m, old_refs) =>
    if hc_fast_eq_mem hc old_m m'' then st
    else
      let st1 := mk_cm_state (cm_put_entry_hc hc b m'' old_refs (cm_map st)) (cm_tracked st) in
      fold_left (fun s r => cm_add_ref_one_hc hc s r b) (mem_vars m'') st1
  end.

Definition cm_write_base (st : cm_state) (b : base_id) (m' : mem) : cm_state :=
  cm_write_base_hc cm_hc_id st b m'.

Theorem cm_write_base_hc_wf : forall hc st b m',
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_write_base_hc hc st b m').
Proof.
  intros hc st b m' Hhc Hwf. unfold cm_write_base_hc.
  destruct (pt_find b (cm_map st)) as [[old_m old_refs]|] eqn:Ef.
  - destruct (hc_fast_eq_mem hc old_m (hc_intern_mem hc m')); [exact Hwf |].
    apply cm_add_refs_fold_wf; [exact Hhc |].
    destruct Hwf as [Hm [Hwr Htr]].
    destruct (cm_put_entry_hc_wf hc b (hc_intern_mem hc m') old_refs (cm_map st) Hhc Hm Hwr (Hwr _ _ _ Ef))
      as [Hm' Hwr'].
    repeat split; assumption.
  - destruct (tm_is_top (hc_intern_mem hc m')); [exact Hwf |].
    apply cm_add_refs_fold_wf; [exact Hhc |].
    destruct Hwf as [Hm [Hwr Htr]].
    destruct (cm_put_entry_hc_wf hc b (hc_intern_mem hc m') ps_empty (cm_map st) Hhc Hm Hwr wf_ps_empty)
      as [Hm' Hwr'].
    repeat split; assumption.
Qed.

Lemma cm_write_base_wf : forall st b m',
  wf_cm_state st -> wf_cm_state (cm_write_base st b m').
Proof. intros. apply cm_write_base_hc_wf; [apply cm_hc_id_spec | assumption]. Qed.

Lemma cm_write_base_hc_tracked : forall hc st b m',
  cm_tracked (cm_write_base_hc hc st b m') = cm_tracked st.
Proof.
  intros hc st b m'. unfold cm_write_base_hc.
  destruct (pt_find b (cm_map st)) as [[old_m old_refs]|].
  - destruct (hc_fast_eq_mem hc old_m (hc_intern_mem hc m')); [reflexivity |].
    rewrite cm_add_refs_fold_tracked. reflexivity.
  - destruct (tm_is_top (hc_intern_mem hc m')); [reflexivity |].
    rewrite cm_add_refs_fold_tracked. reflexivity.
Qed.

Lemma cm_write_base_hc_mem_eq : forall hc st b m',
  cm_hc_spec hc -> wf_cm_state st ->
  cm_find_mem (cm_write_base_hc hc st b m') b = m'.
Proof.
  intros hc st b m' Hhc Hwf.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_write_base_hc. rewrite Hime.
  destruct (pt_find b (cm_map st)) as [[old_m old_refs]|] eqn:Ef.
  - destruct (hc_fast_eq_mem hc old_m m') eqn:Eeq.
    + unfold cm_find_mem, cm_find_entry. rewrite Ef. simpl. apply Hfme. exact Eeq.
    + assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' old_refs (cm_map st)) (cm_tracked st))).
      { destruct Hwf as [Hm [Hwr Htr]].
        destruct (cm_put_entry_hc_wf hc b m' old_refs (cm_map st) Hhc' Hm Hwr (Hwr _ _ _ Ef)) as [Hm' Hwr'].
        repeat split; assumption. }
      rewrite cm_add_refs_fold_mem; [| exact Hhc' | exact Hwf1].
      unfold cm_find_mem, cm_find_entry. cbn [cm_map].
      rewrite cm_put_entry_hc_find_eq; [reflexivity | exact Hhc' | exact (proj1 Hwf)].
  - destruct (tm_is_top m') eqn:Et.
    + unfold cm_find_mem, cm_find_entry. rewrite Ef. simpl. symmetry. apply tm_is_top_eq. exact Et.
    + assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' ps_empty (cm_map st)) (cm_tracked st))).
      { destruct Hwf as [Hm [Hwr Htr]].
        destruct (cm_put_entry_hc_wf hc b m' ps_empty (cm_map st) Hhc' Hm Hwr wf_ps_empty) as [Hm' Hwr'].
        repeat split; assumption. }
      rewrite cm_add_refs_fold_mem; [| exact Hhc' | exact Hwf1].
      unfold cm_find_mem, cm_find_entry. cbn [cm_map].
      rewrite cm_put_entry_hc_find_eq; [reflexivity | exact Hhc' | exact (proj1 Hwf)].
Qed.

Lemma cm_write_base_mem_eq : forall st b m',
  wf_cm_state st -> cm_find_mem (cm_write_base st b m') b = m'.
Proof. intros. apply cm_write_base_hc_mem_eq; [apply cm_hc_id_spec | assumption]. Qed.

Lemma cm_write_base_hc_mem_neq : forall hc st b b' m',
  cm_hc_spec hc -> wf_cm_state st -> b' <> b ->
  cm_find_mem (cm_write_base_hc hc st b m') b' = cm_find_mem st b'.
Proof.
  intros hc st b b' m' Hhc Hwf Hne.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_write_base_hc. rewrite Hime.
  destruct (pt_find b (cm_map st)) as [[old_m old_refs]|] eqn:Ef.
  - destruct (hc_fast_eq_mem hc old_m m'); [reflexivity |].
    assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' old_refs (cm_map st)) (cm_tracked st))).
    { destruct Hwf as [Hm [Hwr Htr]].
      destruct (cm_put_entry_hc_wf hc b m' old_refs (cm_map st) Hhc' Hm Hwr (Hwr _ _ _ Ef)) as [Hm' Hwr'].
      repeat split; assumption. }
    rewrite cm_add_refs_fold_mem; [| exact Hhc' | exact Hwf1].
    unfold cm_find_mem, cm_find_entry. cbn [cm_map].
    rewrite cm_put_entry_hc_find_neq; [reflexivity | exact Hhc' | exact (proj1 Hwf) | exact Hne].
  - destruct (tm_is_top m'); [reflexivity |].
    assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' ps_empty (cm_map st)) (cm_tracked st))).
    { destruct Hwf as [Hm [Hwr Htr]].
      destruct (cm_put_entry_hc_wf hc b m' ps_empty (cm_map st) Hhc' Hm Hwr wf_ps_empty) as [Hm' Hwr'].
      repeat split; assumption. }
    rewrite cm_add_refs_fold_mem; [| exact Hhc' | exact Hwf1].
    unfold cm_find_mem, cm_find_entry. cbn [cm_map].
    rewrite cm_put_entry_hc_find_neq; [reflexivity | exact Hhc' | exact (proj1 Hwf) | exact Hne].
Qed.

Lemma cm_write_base_mem_neq : forall st b b' m',
  wf_cm_state st -> b' <> b -> cm_find_mem (cm_write_base st b m') b' = cm_find_mem st b'.
Proof. intros. apply cm_write_base_hc_mem_neq; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Lemma cm_write_base_hc_refs_mono : forall hc st b m' x b0,
  cm_hc_spec hc -> wf_cm_state st ->
  ps_mem b0 (cm_find_refs_set st x) = true ->
  ps_mem b0 (cm_find_refs_set (cm_write_base_hc hc st b m') x) = true.
Proof.
  intros hc st b m' x b0 Hhc Hwf Hin.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_write_base_hc. rewrite Hime.
  destruct (pt_find b (cm_map st)) as [[old_m old_refs]|] eqn:Ef.
  - destruct (hc_fast_eq_mem hc old_m m'); [exact Hin |].
    assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' old_refs (cm_map st)) (cm_tracked st))).
    { destruct Hwf as [Hm [Hwr Htr]].
      destruct (cm_put_entry_hc_wf hc b m' old_refs (cm_map st) Hhc' Hm Hwr (Hwr _ _ _ Ef)) as [Hm' Hwr'].
      repeat split; assumption. }
    apply cm_add_refs_fold_refs; [exact Hhc' | exact Hwf1 | left].
    unfold cm_find_refs_set, cm_find_entry in *. cbn [cm_map].
    destruct (Z.eqb_spec x b) as [Heq|Hne].
    + subst x. rewrite cm_put_entry_hc_find_eq; [| exact Hhc' | exact (proj1 Hwf)].
      rewrite Ef in Hin. exact Hin.
    + rewrite cm_put_entry_hc_find_neq; [exact Hin | exact Hhc' | exact (proj1 Hwf) | exact Hne].
  - destruct (tm_is_top m'); [exact Hin |].
    assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' ps_empty (cm_map st)) (cm_tracked st))).
    { destruct Hwf as [Hm [Hwr Htr]].
      destruct (cm_put_entry_hc_wf hc b m' ps_empty (cm_map st) Hhc' Hm Hwr wf_ps_empty) as [Hm' Hwr'].
      repeat split; assumption. }
    apply cm_add_refs_fold_refs; [exact Hhc' | exact Hwf1 | left].
    unfold cm_find_refs_set, cm_find_entry in *. cbn [cm_map].
    destruct (Z.eqb_spec x b) as [Heq|Hne].
    + subst x. rewrite cm_put_entry_hc_find_eq; [| exact Hhc' | exact (proj1 Hwf)].
      rewrite Ef in Hin. exact Hin.
    + rewrite cm_put_entry_hc_find_neq; [exact Hin | exact Hhc' | exact (proj1 Hwf) | exact Hne].
Qed.

Theorem cm_write_base_hc_ref_inv : forall hc st b m',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (cm_write_base_hc hc st b m').
Proof.
  intros hc st b m' Hhc Hwf Hinv b0 x Hx.
  destruct (Z.eqb_spec b0 b) as [Heq|Hne].
  - subst b0. rewrite cm_write_base_hc_mem_eq in Hx; [| exact Hhc | exact Hwf].
    destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
    assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
    unfold cm_write_base_hc. rewrite Hime.
    destruct (pt_find b (cm_map st)) as [[old_m old_refs]|] eqn:Ef.
    + destruct (hc_fast_eq_mem hc old_m m') eqn:Eeq.
      * apply Hinv. unfold cm_find_mem, cm_find_entry. rewrite Ef. simpl.
        rewrite (Hfme _ _ Eeq). exact Hx.
      * assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' old_refs (cm_map st)) (cm_tracked st))).
        { destruct Hwf as [Hm [Hwr Htr]].
          destruct (cm_put_entry_hc_wf hc b m' old_refs (cm_map st) Hhc' Hm Hwr (Hwr _ _ _ Ef)) as [Hm' Hwr'].
          repeat split; assumption. }
        apply cm_add_refs_fold_refs; [exact Hhc' | exact Hwf1 | right; split; [exact Hx | reflexivity]].
    + destruct (tm_is_top m') eqn:Et.
      * rewrite (tm_is_top_eq m' Et) in Hx. simpl in Hx. contradiction.
      * assert (Hwf1 : wf_cm_state (mk_cm_state (cm_put_entry_hc hc b m' ps_empty (cm_map st)) (cm_tracked st))).
        { destruct Hwf as [Hm [Hwr Htr]].
          destruct (cm_put_entry_hc_wf hc b m' ps_empty (cm_map st) Hhc' Hm Hwr wf_ps_empty) as [Hm' Hwr'].
          repeat split; assumption. }
        apply cm_add_refs_fold_refs; [exact Hhc' | exact Hwf1 | right; split; [exact Hx | reflexivity]].
  - rewrite cm_write_base_hc_mem_neq in Hx; [| exact Hhc | exact Hwf | exact Hne].
    apply cm_write_base_hc_refs_mono; [exact Hhc | exact Hwf | apply Hinv; exact Hx].
Qed.

Theorem cm_write_base_ref_inv : forall st b m',
  wf_cm_state st -> ref_inv st -> ref_inv (cm_write_base st b m').
Proof. intros. apply cm_write_base_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Updating symbolic bounds on variable assignment                        *)
(** ------------------------------------------------------------------------- *)

Definition cm_update_var_references_hc (hc : cm_hc) (c : cfg) (o : oracle) (x : var_id)
    (incr : option Z) (st : cm_state) : cm_state :=
  let refs := cm_find_refs_set st x in
  if ps_is_empty refs then st
  else
    ps_fold (fun b s =>
               let m' := tm_incr_bound c o x incr (cm_find_mem s b) in
               cm_write_base_hc hc s b m')
            refs st.

Definition cm_update_var_references_nodup (c : cfg) (o : oracle) (x : var_id)
    (incr : option Z) (st : cm_state) : cm_state :=
  cm_update_var_references_hc cm_hc_id c o x incr st.

Theorem cm_update_var_references_hc_wf : forall hc c o x incr st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (cm_update_var_references_hc hc c o x incr st).
Proof.
  intros hc c o x incr st Hhc Hwf. unfold cm_update_var_references_hc.
  destruct (ps_is_empty (cm_find_refs_set st x)); [exact Hwf |].
  rewrite ps_fold_elements.
  generalize (ps_elements (cm_find_refs_set st x)) as l. intros l. revert st Hwf.
  induction l as [|b q IH]; intros st Hwf; simpl; [exact Hwf |].
  apply IH, cm_write_base_hc_wf; assumption.
Qed.

Theorem cm_update_var_references_hc_ref_inv : forall hc c o x incr st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (cm_update_var_references_hc hc c o x incr st).
Proof.
  intros hc c o x incr st Hhc Hwf Hinv. unfold cm_update_var_references_hc.
  destruct (ps_is_empty (cm_find_refs_set st x)); [exact Hinv |].
  rewrite ps_fold_elements.
  generalize (ps_elements (cm_find_refs_set st x)) as l. intros l. revert st Hwf Hinv.
  induction l as [|b q IH]; intros st Hwf Hinv; simpl; [exact Hinv |].
  apply IH; [apply cm_write_base_hc_wf | apply cm_write_base_hc_ref_inv]; assumption.
Qed.

Theorem cm_update_var_references_ref_inv : forall c o x incr st,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_update_var_references_nodup c o x incr st).
Proof. intros. apply cm_update_var_references_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Lemma cm_update_var_refs_fold_sound : forall hc e e' c o x incr l st cs,
  cm_hc_spec hc ->
  wf_cm_state st ->
  oracle_sound o e ->
  env_incr e e' x incr ->
  NoDup l ->
  (forall b, In b l -> gamma e (cm_find_mem st b) (cs b)) ->
  (forall b, ~ In b l -> gamma e' (cm_find_mem st b) (cs b)) ->
  gamma_cm e'
    (fold_left (fun s b0 => cm_write_base_hc hc s b0 (tm_incr_bound c o x incr (cm_find_mem s b0))) l st)
    cs.
Proof.
  intros hc e e' c o x incr l.
  induction l as [|b0 q IH]; intros st cs Hhc Hwf Ho Henv Hnd Hin Hout b; simpl.
  - apply Hout. intros [].
  - inversion Hnd as [|? ? Hnot Hndq]; subst.
    apply IH; [exact Hhc | apply cm_write_base_hc_wf; assumption | exact Ho | exact Henv | exact Hndq | |].
    + intros b1 Hb1.
      assert (Hne : b1 <> b0) by (intros Heq; subst; contradiction).
      rewrite cm_write_base_hc_mem_neq; [| exact Hhc | exact Hwf | exact Hne].
      apply Hin. right. exact Hb1.
    + intros b1 Hnb1.
      destruct (Z.eqb_spec b1 b0) as [Heq|Hne].
      * subst b1. rewrite cm_write_base_hc_mem_eq; [| exact Hhc | exact Hwf].
        eapply tm_incr_bound_sound; [exact Ho | exact Henv | apply Hin; left; reflexivity].
      * rewrite cm_write_base_hc_mem_neq; [| exact Hhc | exact Hwf | exact Hne].
        apply Hout. intros [Hhd|Htl]; [apply Hne; symmetry; exact Hhd | contradiction].
Qed.

Theorem cm_update_var_references_hc_sound : forall hc e e' c o x incr st cs,
  cm_hc_spec hc ->
  wf_cm_state st ->
  oracle_sound o e ->
  env_incr e e' x incr ->
  ref_inv st ->
  gamma_cm e st cs ->
  gamma_cm e' (cm_update_var_references_hc hc c o x incr st) cs.
Proof.
  intros hc e e' c o x incr st cs Hhc Hwf Ho Henv Hinv Hg.
  unfold cm_update_var_references_hc.
  destruct (ps_is_empty (cm_find_refs_set st x)) eqn:Eemp.
  - intros b. eapply mem_vars_sound; [| apply Hg].
    intros y Hy. destruct Henv as [Hother _]. apply Hother. intros Hyx. subst y.
    pose proof (Hinv b x Hy) as Hmem.
    rewrite (ps_is_empty_eq _ Eemp) in Hmem. discriminate.
  - rewrite ps_fold_elements.
    assert (Hwfr : wf_pset (cm_find_refs_set st x)) by (apply wf_cm_find_refs_set; exact Hwf).
    apply cm_update_var_refs_fold_sound with (e := e);
      [exact Hhc | exact Hwf | exact Ho | exact Henv | apply ps_elements_NoDup; exact Hwfr | |].
    + intros b _. apply Hg.
    + intros b Hnot. eapply mem_vars_sound; [| apply Hg].
      intros y Hy. destruct Henv as [Hother _]. apply Hother. intros Hyx. subst y.
      apply Hnot. apply ps_elements_In_iff; [exact Hwfr | apply Hinv; exact Hy].
Qed.

Theorem cm_update_var_references_sound : forall e e' c o x incr st cs,
  wf_cm_state st ->
  oracle_sound o e ->
  env_incr e e' x incr ->
  ref_inv st ->
  gamma_cm e st cs ->
  gamma_cm e' (cm_update_var_references_nodup c o x incr st) cs.
Proof.
  intros. eapply cm_update_var_references_hc_sound; [apply cm_hc_id_spec | ..]; eassumption.
Qed.

Definition cm_update_references_hc (hc : cm_hc) (c : cfg) (o : oracle)
    (base_typ : base_id -> option mtyp) (dst : cloc) (src : option bexp)
    (st : cm_state) : cm_state :=
  match cloc_to_singleton_var base_typ dst with
  | Some vi =>
    let incr := match src with Some ex => incr_of_exp_guarded o vi ex | None => None end in
    cm_update_var_references_hc hc c o vi incr st
  | None =>
    fold_left (fun s b => cm_update_var_references_hc hc c o b None s) (cloc_bases dst) st
  end.

Definition cm_update_references (c : cfg) (o : oracle)
    (base_typ : base_id -> option mtyp) (dst : cloc) (src : option bexp)
    (st : cm_state) : cm_state :=
  cm_update_references_hc cm_hc_id c o base_typ dst src st.

Theorem cm_update_references_hc_wf : forall hc c o bt dst src st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_update_references_hc hc c o bt dst src st).
Proof.
  intros hc c o bt dst src st Hhc Hwf. unfold cm_update_references_hc.
  destruct (cloc_to_singleton_var bt dst) as [vi|];
    [apply cm_update_var_references_hc_wf; assumption |].
  generalize (cloc_bases dst) as bs. intros bs. revert st Hwf.
  induction bs as [|b q IH]; intros st Hwf; simpl; [exact Hwf |].
  apply IH, cm_update_var_references_hc_wf; assumption.
Qed.

Theorem cm_update_references_hc_ref_inv : forall hc c o bt dst src st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (cm_update_references_hc hc c o bt dst src st).
Proof.
  intros hc c o bt dst src st Hhc Hwf Hinv. unfold cm_update_references_hc.
  destruct (cloc_to_singleton_var bt dst) as [vi|];
    [apply cm_update_var_references_hc_ref_inv; assumption |].
  generalize (cloc_bases dst) as bs. intros bs. revert st Hwf Hinv.
  induction bs as [|b q IH]; intros st Hwf Hinv; simpl; [exact Hinv |].
  apply IH; [apply cm_update_var_references_hc_wf | apply cm_update_var_references_hc_ref_inv];
    assumption.
Qed.

Theorem cm_update_references_ref_inv : forall c o bt dst src st,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_update_references c o bt dst src st).
Proof. intros. apply cm_update_references_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Reads ([cm_get], [cm_extract])                                         *)
(** ------------------------------------------------------------------------- *)

Definition bm_get (o : oracle) (m : mem) (off : option aoffset) : mval :=
  match off with
  | None => mv_top
  | Some ao => tm_get o m ao
  end.

Definition bm_extract (c : cfg) (o : oracle) (m : mem) (off : option aoffset) : mem :=
  match off with
  | None => tm_top
  | Some ao => tm_extract c o m ao
  end.

Definition cm_get (o : oracle) (st : cm_state) (src : cloc) : option mval :=
  fold_left (fun acc '(b, off) =>
               let v := bm_get o (cm_find_mem st b) off in
               match acc with
               | None => Some v
               | Some v0 => Some (mv_join v0 v)
               end) src None.

Definition cm_extract (c : cfg) (o : oracle) (st : cm_state) (src : cloc) : option mem :=
  fold_left (fun acc '(b, off) =>
               let m := bm_extract c o (cm_find_mem st b) off in
               match acc with
               | None => Some m
               | Some m0 => Some (tm_smash c o m0 m)
               end) src None.

(** ------------------------------------------------------------------------- *)
(** 6. Writes: [cm_set], [cm_replace], [cm_erase], [cm_reinforce],            *)
(**    [cm_segmentation_hint]                                                 *)
(** ------------------------------------------------------------------------- *)

Definition bm_set (c : cfg) (o : oracle) (weak : bool) (nv : mval)
    (m : mem) (off : option aoffset) : mem :=
  match off with
  | None => tm_top
  | Some ao =>
    match tm_set c o weak m ao nv with
    | Some m' => m'
    | None => tm_top
    end
  end.

Definition bm_replace (c : cfg) (o : oracle) (weak : bool) (src : mem)
    (dst : mem) (off : option aoffset) : mem :=
  match off with
  | None => tm_top
  | Some ao =>
    match tm_overwrite c o weak dst ao src with
    | Some m' => m'
    | None => tm_top
    end
  end.

Definition bm_erase (c : cfg) (o : oracle) (weak : bool) (bv : bit)
    (m : mem) (off : option aoffset) : mem :=
  match off with
  | None => tm_top
  | Some ao =>
    match tm_erase c o weak m ao bv with
    | Some m' => m'
    | None => tm_top
    end
  end.

Definition bm_reinforce (c : cfg) (o : oracle) (red : mval -> option mval)
    (m : mem) (off : option aoffset) : option mem :=
  match off with
  | None => Some m
  | Some ao => tm_reinforce c o red m ao
  end.

Definition bm_segmentation_hint (c : cfg) (o : oracle) (bounds : list mbound)
    (m : mem) (off : option aoffset) : mem :=
  match off with
  | None => tm_top
  | Some ao =>
    match tm_segmentation_hint c o m ao bounds with
    | Some m' => m'
    | None => tm_top
    end
  end.

Definition cm_write_hc (hc : cm_hc) (upd : mem -> option aoffset -> mem)
    (st : cm_state) (dst : cloc) : cm_state :=
  let step s '(b, off) :=
    if cm_covers_base (cm_tracked s) b then
      let m' := upd (cm_find_mem s b) off in
      cm_write_base_hc hc s b m'
    else s
  in
  fold_left step dst st.

Definition cm_write (upd : mem -> option aoffset -> mem) (st : cm_state) (dst : cloc) : cm_state :=
  cm_write_hc cm_hc_id upd st dst.

Definition cm_write_opt_hc (hc : cm_hc) (upd : mem -> option aoffset -> option mem)
    (st : cm_state) (dst : cloc) : option cm_state :=
  let step acc '(b, off) :=
    match acc with
    | None => None
    | Some s =>
      if cm_covers_base (cm_tracked s) b then
        match upd (cm_find_mem s b) off with
        | None => None
        | Some m' => Some (cm_write_base_hc hc s b m')
        end
      else Some s
    end
  in
  fold_left step dst (Some st).

Definition cm_write_opt (upd : mem -> option aoffset -> option mem)
    (st : cm_state) (dst : cloc) : option cm_state :=
  cm_write_opt_hc cm_hc_id upd st dst.

Theorem cm_write_hc_wf : forall hc upd st dst,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_write_hc hc upd st dst).
Proof.
  intros hc upd st dst Hhc Hwf. unfold cm_write_hc. revert st Hwf.
  induction dst as [|[b off] q IH]; intros st Hwf; simpl; [exact Hwf |].
  apply IH. destruct (cm_covers_base (cm_tracked st) b);
    [apply cm_write_base_hc_wf; assumption | exact Hwf].
Qed.

Theorem cm_write_hc_ref_inv : forall hc upd st dst,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st -> ref_inv (cm_write_hc hc upd st dst).
Proof.
  intros hc upd st dst Hhc Hwf Hinv. unfold cm_write_hc. revert st Hwf Hinv.
  induction dst as [|[b off] q IH]; intros st Hwf Hinv; simpl; [exact Hinv |].
  destruct (cm_covers_base (cm_tracked st) b).
  - apply IH; [apply cm_write_base_hc_wf | apply cm_write_base_hc_ref_inv]; assumption.
  - apply IH; assumption.
Qed.

Theorem cm_write_ref_inv : forall upd st dst,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_write upd st dst).
Proof. intros. apply cm_write_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem cm_write_opt_hc_wf : forall hc upd st dst st',
  cm_hc_spec hc -> wf_cm_state st -> cm_write_opt_hc hc upd st dst = Some st' -> wf_cm_state st'.
Proof.
  intros hc upd st dst st' Hhc. unfold cm_write_opt_hc. revert st st'.
  induction dst as [|[b off] q IH]; intros st st' Hwf Hw; simpl in *.
  - inversion Hw; subst. exact Hwf.
  - destruct (cm_covers_base (cm_tracked st) b).
    + destruct (upd (cm_find_mem st b) off) as [m'|].
      * eapply IH; [| exact Hw]. apply cm_write_base_hc_wf; assumption.
      * clear IH. induction q as [|[? ?] q' IHq]; simpl in Hw; [discriminate | exact (IHq Hw)].
    + eapply IH; eassumption.
Qed.

Theorem cm_write_opt_hc_ref_inv : forall hc upd st dst st',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  cm_write_opt_hc hc upd st dst = Some st' -> ref_inv st'.
Proof.
  intros hc upd st dst st' Hhc. unfold cm_write_opt_hc. revert st st'.
  induction dst as [|[b off] q IH]; intros st st' Hwf Hinv Hw; simpl in *.
  - inversion Hw; subst. exact Hinv.
  - destruct (cm_covers_base (cm_tracked st) b).
    + destruct (upd (cm_find_mem st b) off) as [m'|].
      * eapply IH; [| | exact Hw];
          [apply cm_write_base_hc_wf | apply cm_write_base_hc_ref_inv]; assumption.
      * clear IH. induction q as [|[? ?] q' IHq]; simpl in Hw; [discriminate | exact (IHq Hw)].
    + eapply IH; eassumption.
Qed.

Theorem cm_write_opt_ref_inv : forall upd st dst st',
  wf_cm_state st -> ref_inv st -> cm_write_opt upd st dst = Some st' -> ref_inv st'.
Proof. intros. eapply cm_write_opt_hc_ref_inv; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Definition cm_set_hc (hc : cm_hc) (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (st : cm_state) (dst : cloc) (v : mval) : cm_state :=
  let weak := negb (cloc_is_singleton is_weak o dst) in
  cm_write_hc hc (bm_set c o weak v) st dst.

Definition cm_set (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (st : cm_state) (dst : cloc) (v : mval) : cm_state :=
  cm_set_hc cm_hc_id c is_weak o st dst v.

Definition cm_replace_hc (hc : cm_hc) (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (st : cm_state) (dst src : cloc) : cm_state :=
  match cm_extract c o st src with
  | None => st
  | Some v =>
    let weak := negb (cloc_is_singleton is_weak o dst) in
    cm_write_hc hc (bm_replace c o weak v) st dst
  end.

Definition cm_replace (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (st : cm_state) (dst src : cloc) : cm_state :=
  cm_replace_hc cm_hc_id c is_weak o st dst src.

Definition cm_erase_hc (hc : cm_hc) (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (force_weak : option bool) (st : cm_state) (dst : cloc) (bv : bit) : cm_state :=
  let weak :=
    match force_weak with
    | Some w => w
    | None => negb (cloc_is_singleton is_weak o dst)
    end
  in
  cm_write_hc hc (bm_erase c o weak bv) st dst.

Definition cm_erase (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (force_weak : option bool) (st : cm_state) (dst : cloc) (bv : bit) : cm_state :=
  cm_erase_hc cm_hc_id c is_weak o force_weak st dst bv.

Definition cm_reinforce_hc (hc : cm_hc) (c : cfg) (o : oracle) (red : mval -> option mval)
    (st : cm_state) (dst : cloc) : option cm_state :=
  cm_write_opt_hc hc (bm_reinforce c o red) st dst.

Definition cm_reinforce (c : cfg) (o : oracle) (red : mval -> option mval)
    (st : cm_state) (dst : cloc) : option cm_state :=
  cm_reinforce_hc cm_hc_id c o red st dst.

Definition cm_segmentation_hint_hc (hc : cm_hc) (c : cfg) (o : oracle)
    (st : cm_state) (dst : cloc) (bounds : list mbound) : cm_state :=
  cm_write_hc hc (bm_segmentation_hint c o bounds) st dst.

Definition cm_segmentation_hint (c : cfg) (o : oracle)
    (st : cm_state) (dst : cloc) (bounds : list mbound) : cm_state :=
  cm_segmentation_hint_hc cm_hc_id c o st dst bounds.

Theorem cm_set_hc_wf : forall hc c iw o st dst v,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_set_hc hc c iw o st dst v).
Proof. intros. apply cm_write_hc_wf; assumption. Qed.

Theorem cm_replace_hc_wf : forall hc c iw o st dst src,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_replace_hc hc c iw o st dst src).
Proof.
  intros hc c iw o st dst src Hhc Hwf. unfold cm_replace_hc.
  destruct (cm_extract c o st src); [apply cm_write_hc_wf; assumption | exact Hwf].
Qed.

Theorem cm_erase_hc_wf : forall hc c iw o fw st dst bv,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_erase_hc hc c iw o fw st dst bv).
Proof. intros. apply cm_write_hc_wf; assumption. Qed.

Theorem cm_reinforce_hc_wf : forall hc c o red st dst st',
  cm_hc_spec hc -> wf_cm_state st -> cm_reinforce_hc hc c o red st dst = Some st' -> wf_cm_state st'.
Proof. intros. eapply cm_write_opt_hc_wf; eassumption. Qed.

Theorem cm_segmentation_hint_hc_wf : forall hc c o st dst bounds,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_segmentation_hint_hc hc c o st dst bounds).
Proof. intros. apply cm_write_hc_wf; assumption. Qed.

Theorem cm_set_hc_ref_inv : forall hc c iw o st dst v,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st -> ref_inv (cm_set_hc hc c iw o st dst v).
Proof. intros. apply cm_write_hc_ref_inv; assumption. Qed.

Theorem cm_set_ref_inv : forall c iw o st dst v,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_set c iw o st dst v).
Proof. intros. apply cm_set_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem cm_replace_hc_ref_inv : forall hc c iw o st dst src,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st -> ref_inv (cm_replace_hc hc c iw o st dst src).
Proof.
  intros hc c iw o st dst src Hhc Hwf Hinv. unfold cm_replace_hc.
  destruct (cm_extract c o st src); [apply cm_write_hc_ref_inv; assumption | exact Hinv].
Qed.

Theorem cm_replace_ref_inv : forall c iw o st dst src,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_replace c iw o st dst src).
Proof. intros. apply cm_replace_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem cm_erase_hc_ref_inv : forall hc c iw o fw st dst bv,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st -> ref_inv (cm_erase_hc hc c iw o fw st dst bv).
Proof. intros. apply cm_write_hc_ref_inv; assumption. Qed.

Theorem cm_erase_ref_inv : forall c iw o fw st dst bv,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_erase c iw o fw st dst bv).
Proof. intros. apply cm_erase_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem cm_reinforce_hc_ref_inv : forall hc c o red st dst st',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  cm_reinforce_hc hc c o red st dst = Some st' -> ref_inv st'.
Proof. intros. eapply cm_write_opt_hc_ref_inv; eassumption. Qed.

Theorem cm_reinforce_ref_inv : forall c o red st dst st',
  wf_cm_state st -> ref_inv st -> cm_reinforce c o red st dst = Some st' -> ref_inv st'.
Proof. intros. eapply cm_reinforce_hc_ref_inv; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Theorem cm_segmentation_hint_hc_ref_inv : forall hc c o st dst bounds,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (cm_segmentation_hint_hc hc c o st dst bounds).
Proof. intros. apply cm_write_hc_ref_inv; assumption. Qed.

Theorem cm_segmentation_hint_ref_inv : forall c o st dst bounds,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_segmentation_hint c o st dst bounds).
Proof. intros. apply cm_segmentation_hint_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** Tracked-top invariant: every base outside [cm_tracked] has memory [tm_top]. *)
Definition tracked_top_inv (st : cm_state) : Prop :=
  forall b, cm_covers_base (cm_tracked st) b = false -> cm_find_mem st b = tm_top.

Lemma cm_write_base_hc_tracked_top : forall hc st b m',
  cm_hc_spec hc -> wf_cm_state st ->
  tracked_top_inv st ->
  cm_covers_base (cm_tracked st) b = true ->
  tracked_top_inv (cm_write_base_hc hc st b m').
Proof.
  intros hc st b m' Hhc Hwf Htt Hcov b0 Hnc.
  rewrite cm_write_base_hc_tracked in Hnc.
  assert (Hne : b0 <> b) by (intros Heq; subst; congruence).
  rewrite cm_write_base_hc_mem_neq; [apply Htt; exact Hnc | exact Hhc | exact Hwf | exact Hne].
Qed.

Lemma gamma_off_unique_off_single : forall e ao p,
  gamma_off e ao p ->
  (forall p1 p2, gamma_off e ao p1 -> gamma_off e ao p2 -> p1 = p2) ->
  off_single e ao.
Proof.
  intros e ao. induction ao as [t|lo hi el sub IH|ci s fi sub IH]; intros p Hg Huniq; simpl in *.
  - exact I.
  - destruct p as [|[i|fj|fj] q]; try contradiction.
    destruct Hg as [[Hlo Hhi] Hq]. split.
    + specialize (Huniq (PIdx (eval_bound e lo) :: q) (PIdx (eval_bound e hi) :: q)
                    (conj (conj (Z.le_refl _) (Z.le_trans _ _ _ Hlo Hhi)) Hq)
                    (conj (conj (Z.le_trans _ _ _ Hlo Hhi) (Z.le_refl _)) Hq)).
      inversion Huniq. reflexivity.
    + eapply IH; [exact Hq |]. intros q1 q2 G1 G2.
      specialize (Huniq (PIdx i :: q1) (PIdx i :: q2)
                    (conj (conj Hlo Hhi) G1) (conj (conj Hlo Hhi) G2)).
      inversion Huniq. reflexivity.
  - destruct p as [|[i|fj|fj] q]; try contradiction.
    + destruct Hg as [Hs [Hf Hq]]. eapply IH; [exact Hq |].
      intros q1 q2 G1 G2.
      specialize (Huniq (PFld fj :: q1) (PFld fj :: q2) (conj Hs (conj Hf G1)) (conj Hs (conj Hf G2))).
      inversion Huniq. reflexivity.
    + destruct Hg as [Hs [Hf Hq]]. eapply IH; [exact Hq |].
      intros q1 q2 G1 G2.
      specialize (Huniq (PUFld fj :: q1) (PUFld fj :: q2) (conj Hs (conj Hf G1)) (conj Hs (conj Hf G2))).
      inversion Huniq. reflexivity.
Qed.

Lemma cloc_singleton_off_single : forall iw o e b ao p,
  oracle_sound o e ->
  gamma_off e ao p ->
  negb (cloc_is_singleton iw o [(b, Some ao)]) = false ->
  off_single e ao.
Proof.
  intros iw o e b ao p Ho Hg Hw.
  unfold cloc_is_singleton in Hw. simpl in Hw.
  destruct (iw b); simpl in Hw; [discriminate |].
  destruct (ao_is_singleton o ao) eqn:Es; [| discriminate].
  eapply gamma_off_unique_off_single; [exact Hg |].
  intros p1 p2 G1 G2. eapply ao_is_singleton_sound; eassumption.
Qed.

Theorem cm_set_singleton_hc_sound : forall hc e c iw o st b ao nv cs t' p,
  cm_hc_spec hc ->
  wf_cm_state st ->
  oracle_sound o e ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  gamma_off e ao p ->
  ecupd (fun _ x => leaves_sat (gamma_mval nv) x) p (cs b) t' ->
  gamma_cm e (cm_set_hc hc c iw o st [(b, Some ao)] nv)
    (fun b0 => if Z.eqb b0 b then t' else cs b0).
Proof.
  intros hc e c iw o st b ao nv cs t' p Hhc Hwf Ho Htt Hg Hgo Hupd b0.
  unfold cm_set_hc, cm_write_hc. simpl.
  destruct (cm_covers_base (cm_tracked st) b) eqn:Ecov.
  - destruct (Z.eqb_spec b0 b) as [Heq|Hne].
    + subst b0. rewrite cm_write_base_hc_mem_eq; [| exact Hhc | exact Hwf]. unfold bm_set.
      destruct (tm_set_sound e c o (negb (cloc_is_singleton iw o [(b, Some ao)]))
                  (cm_find_mem st b) ao nv (cs b) t' p Ho
                  (cloc_singleton_off_single iw o e b ao p Ho Hgo)
                  (Hg b) Hgo Hupd) as [m' [Eset Gm']].
      rewrite Eset. exact Gm'.
    + rewrite cm_write_base_hc_mem_neq; [apply Hg | exact Hhc | exact Hwf | exact Hne].
  - destruct (Z.eqb_spec b0 b) as [Heq|Hne].
    + subst b0. rewrite (Htt b Ecov). apply tm_top_sound.
    + apply Hg.
Qed.

Theorem cm_set_singleton_sound : forall e c iw o st b ao nv cs t' p,
  wf_cm_state st ->
  oracle_sound o e ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  gamma_off e ao p ->
  ecupd (fun _ x => leaves_sat (gamma_mval nv) x) p (cs b) t' ->
  gamma_cm e (cm_set c iw o st [(b, Some ao)] nv)
    (fun b0 => if Z.eqb b0 b then t' else cs b0).
Proof. intros. eapply cm_set_singleton_hc_sound; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Lemma ecupd_mono : forall (R1 R2 : ctree -> ctree -> Prop) p t t',
  (forall a b, R1 a b -> R2 a b) ->
  ecupd R1 p t t' -> ecupd R2 p t t'.
Proof.
  intros R1 R2 p t t' Himp H.
  induction H.
  - apply ecupd_nil, Himp. assumption.
  - eapply ecupd_idx; eassumption.
  - eapply ecupd_fld; eassumption.
  - apply ecupd_ufld_same. assumption.
  - eapply ecupd_ufld_other; [exact H | exact H0 | exact H1 | exact IHecupd].
Qed.

Theorem cm_replace_singleton_hc_sound : forall hc e c iw o st b_dst ao_dst b_src ao_src cs p_dst p_src r t',
  cm_hc_spec hc ->
  wf_cm_state st ->
  oracle_sound o e ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  gamma_off e ao_src p_src ->
  cread p_src (cs b_src) r ->
  gamma_off e ao_dst p_dst ->
  ecupd (fun _ x => x = r) p_dst (cs b_dst) t' ->
  gamma_cm e (cm_replace_hc hc c iw o st [(b_dst, Some ao_dst)] [(b_src, Some ao_src)])
    (fun b0 => if Z.eqb b0 b_dst then t' else cs b0).
Proof.
  intros hc e c iw o st b_dst ao_dst b_src ao_src cs p_dst p_src r t'
    Hhc Hwf Ho Htt Hg Hgs Hrd Hgd Hupd b0.
  unfold cm_replace_hc, cm_extract, cm_write_hc. simpl.
  destruct (cm_covers_base (cm_tracked st) b_dst) eqn:Ecov.
  - destruct (Z.eqb_spec b0 b_dst) as [Heq|Hne].
    + subst b0. rewrite cm_write_base_hc_mem_eq; [| exact Hhc | exact Hwf]. unfold bm_replace.
      assert (Hext : gamma e (tm_extract c o (cm_find_mem st b_src) ao_src) r).
      { eapply tm_extract_sound; [exact Ho | apply Hg | exact Hgs | exact Hrd]. }
      assert (Hupd' : ecupd (fun _ x => gamma e (tm_extract c o (cm_find_mem st b_src) ao_src) x)
                        p_dst (cs b_dst) t').
      { eapply ecupd_mono; [| exact Hupd]. intros _ x ->. exact Hext. }
      destruct (tm_overwrite_sound e c o (negb (cloc_is_singleton iw o [(b_dst, Some ao_dst)]))
                  (cm_find_mem st b_dst) ao_dst
                  (tm_extract c o (cm_find_mem st b_src) ao_src)
                  (cs b_dst) t' p_dst Ho
                  (cloc_singleton_off_single iw o e b_dst ao_dst p_dst Ho Hgd)
                  (Hg b_dst) Hgd Hupd') as [m' [Eov Gm']].
      rewrite Eov. exact Gm'.
    + rewrite cm_write_base_hc_mem_neq; [apply Hg | exact Hhc | exact Hwf | exact Hne].
  - destruct (Z.eqb_spec b0 b_dst) as [Heq|Hne].
    + subst b0. rewrite (Htt b_dst Ecov). apply tm_top_sound.
    + apply Hg.
Qed.

Theorem cm_replace_singleton_sound : forall e c iw o st b_dst ao_dst b_src ao_src cs p_dst p_src r t',
  wf_cm_state st ->
  oracle_sound o e ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  gamma_off e ao_src p_src ->
  cread p_src (cs b_src) r ->
  gamma_off e ao_dst p_dst ->
  ecupd (fun _ x => x = r) p_dst (cs b_dst) t' ->
  gamma_cm e (cm_replace c iw o st [(b_dst, Some ao_dst)] [(b_src, Some ao_src)])
    (fun b0 => if Z.eqb b0 b_dst then t' else cs b0).
Proof. intros. eapply cm_replace_singleton_hc_sound; [apply cm_hc_id_spec | ..]; eassumption. Qed.

(** ------------------------------------------------------------------------- *)
(** 7. Scope removal ([cm_remove]), tracking ([cm_set_tracking]),             *)
(**    and shape filtering ([cm_filter_ps_hc])                                *)
(** ------------------------------------------------------------------------- *)

Definition cm_remove_hc (hc : cm_hc) (c : cfg) (o : oracle) (vi : base_id)
    (st : cm_state) : cm_state :=
  let st1 := cm_update_var_references_hc hc c o vi None st in
  match pt_find vi (cm_map st1) with
  | None => st1
  | Some (old_m, old_refs) =>
    if tm_is_top old_m then st1
    else mk_cm_state (cm_put_entry_hc hc vi tm_top old_refs (cm_map st1)) (cm_tracked st1)
  end.

Definition cm_remove (c : cfg) (o : oracle) (vi : base_id) (st : cm_state) : cm_state :=
  cm_remove_hc cm_hc_id c o vi st.

Theorem cm_remove_hc_wf : forall hc c o vi st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_remove_hc hc c o vi st).
Proof.
  intros hc c o vi st Hhc Hwf. unfold cm_remove_hc.
  set (st1 := cm_update_var_references_hc hc c o vi None st).
  assert (Hwf1 : wf_cm_state st1) by (apply cm_update_var_references_hc_wf; assumption).
  destruct (pt_find vi (cm_map st1)) as [[old_m old_refs]|] eqn:Ef; [| exact Hwf1].
  destruct (tm_is_top old_m); [exact Hwf1 |].
  destruct Hwf1 as [Hm1 [Hwr1 Htr1]].
  destruct (cm_put_entry_hc_wf hc vi tm_top old_refs (cm_map st1) Hhc Hm1 Hwr1 (Hwr1 _ _ _ Ef))
    as [Hm' Hwr'].
  repeat split; assumption.
Qed.

Theorem cm_remove_hc_ref_inv : forall hc c o vi st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st -> ref_inv (cm_remove_hc hc c o vi st).
Proof.
  intros hc c o vi st Hhc Hwf Hinv. unfold cm_remove_hc.
  set (st1 := cm_update_var_references_hc hc c o vi None st).
  assert (Hwf1 : wf_cm_state st1) by (apply cm_update_var_references_hc_wf; assumption).
  assert (Hinv1 : ref_inv st1) by (apply cm_update_var_references_hc_ref_inv; assumption).
  destruct (pt_find vi (cm_map st1)) as [[old_m old_refs]|] eqn:Ef; [| exact Hinv1].
  destruct (tm_is_top old_m); [exact Hinv1 |].
  intros b x Hx.
  unfold cm_find_mem, cm_find_refs_set, cm_find_entry in *. cbn [cm_map fst snd] in *.
  destruct (Z.eqb_spec b vi) as [Heqb|Hneb].
  - subst b. rewrite cm_put_entry_hc_find_eq in Hx; [| exact Hhc | exact (proj1 Hwf1)].
    simpl in Hx. contradiction.
  - rewrite cm_put_entry_hc_find_neq in Hx; [| exact Hhc | exact (proj1 Hwf1) | exact Hneb].
    destruct (Z.eqb_spec x vi) as [Heqx|Hnex].
    + subst x. rewrite cm_put_entry_hc_find_eq; [| exact Hhc | exact (proj1 Hwf1)].
      cbn [snd]. specialize (Hinv1 b vi Hx).
      unfold cm_find_refs_set, cm_find_entry in Hinv1. rewrite Ef in Hinv1. exact Hinv1.
    + rewrite cm_put_entry_hc_find_neq; [apply Hinv1; exact Hx | exact Hhc | exact (proj1 Hwf1) | exact Hnex].
Qed.

Theorem cm_remove_ref_inv : forall c o vi st,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_remove c o vi st).
Proof. intros. apply cm_remove_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Definition cm_topify_entry_hc (hc : cm_hc) (e : cm_entry) : option cm_entry :=
  if ps_is_empty (snd e) then None
  else if tm_is_top (fst e) then Some e
  else Some (hc_intern_entry hc (hc_intern_mem hc tm_top, snd e)).

Definition cm_topify_only_hc (hc : cm_hc) (t : ptree cm_entry) : ptree cm_entry :=
  pt_filter_map_hc (hc_intern_map hc) (fun _ e => cm_topify_entry_hc hc e) t.

Lemma cm_topify_only_hc_spec : forall hc t,
  cm_hc_spec hc -> wf_ptree t ->
  wf_ptree (cm_topify_only_hc hc t) /\
  forall k, pt_find k (cm_topify_only_hc hc t) =
            match pt_find k t with Some e => cm_topify_entry_hc hc e | None => None end.
Proof.
  intros hc t [Him _] Hwf. unfold cm_topify_only_hc.
  apply pt_filter_map_hc_wf_and_find; assumption.
Qed.

(** Verified [eva_domain_scope]: adds [bases] to the tracked set, topifies
    the memories of untracked bases, drops untracked entries with empty
    referer sets, and PRESERVES non-empty referer sets so symbolic bounds in
    tracked bases remain linked to untracked bound variables (fixing
    [scope_drops_referers]). *)
Definition cm_set_tracking_ps_hc (hc : cm_hc) (st : cm_state) (bases : pset) : cm_state :=
  let tracked' :=
    match cm_tracked st with
    | None => bases
    | Some prev => ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) prev bases
    end
  in
  let map' :=
    pt_filter_map_hc (hc_intern_map hc)
      (fun b e => if ps_mem b tracked' then Some e else cm_topify_entry_hc hc e)
      (cm_map st)
  in
  mk_cm_state map' (Some tracked').

Definition cm_set_tracking_hc (hc : cm_hc) (st : cm_state) (bases : list base_id) : cm_state :=
  cm_set_tracking_ps_hc hc st (ps_of_list_hc (hc_intern_ps hc) bases).

Definition cm_set_tracking (st : cm_state) (bases : list base_id) : cm_state :=
  cm_set_tracking_hc cm_hc_id st bases.

Lemma cm_set_tracking_ps_hc_wf : forall hc st bases,
  cm_hc_spec hc -> wf_cm_state st -> wf_pset bases ->
  wf_cm_state (cm_set_tracking_ps_hc hc st bases).
Proof.
  intros hc st bases [Him [Hfm [Hip [Hfp [Hime [_ [Hie _]]]]]]] [Hm [Hwr Htr]] Hwb.
  unfold cm_set_tracking_ps_hc.
  set (tracked' := match cm_tracked st with None => bases
                   | Some prev => ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) prev bases end).
  assert (Hwt : wf_pset tracked').
  { unfold tracked'. destruct (cm_tracked st) as [prev|]; [apply wf_ps_union_hc; assumption | exact Hwb]. }
  destruct (pt_filter_map_hc_wf_and_find (hc_intern_map hc)
              (fun b e => if ps_mem b tracked' then Some e else cm_topify_entry_hc hc e)
              (cm_map st) Him Hm) as [Hm' Hf'].
  repeat split; [exact Hm' | | exact Hwt].
  intros b m r Hf. rewrite Hf' in Hf.
  destruct (pt_find b (cm_map st)) as [[mb rb]|] eqn:Eb; [| discriminate].
  destruct (ps_mem b tracked').
  - inversion Hf; subst. eapply Hwr; exact Eb.
  - unfold cm_topify_entry_hc in Hf. simpl in Hf.
    destruct (ps_is_empty rb); [discriminate |].
    destruct (tm_is_top mb); [inversion Hf; subst; eapply Hwr; exact Eb |].
    rewrite Hie, Hime in Hf. inversion Hf; subst. eapply Hwr; exact Eb.
Qed.

Theorem cm_set_tracking_hc_wf : forall hc st bases,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (cm_set_tracking_hc hc st bases).
Proof.
  intros hc st bases Hhc Hwf. apply cm_set_tracking_ps_hc_wf;
    [exact Hhc | exact Hwf | apply wf_ps_of_list_hc; exact (proj1 (proj2 (proj2 Hhc)))].
Qed.

Theorem cm_set_tracking_hc_ref_inv : forall hc st bases,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (cm_set_tracking_hc hc st bases).
Proof.
  intros hc st bases [Him [Hfm [Hip [Hfp [Hime [_ [Hie _]]]]]]] [Hm [Hwr Htr]] Hinv b x Hx.
  unfold cm_set_tracking_hc, cm_set_tracking_ps_hc in *.
  set (tracked' := match cm_tracked st with None => ps_of_list_hc (hc_intern_ps hc) bases
                   | Some prev => ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) prev
                                    (ps_of_list_hc (hc_intern_ps hc) bases) end) in *.
  pose proof (proj2 (pt_filter_map_hc_wf_and_find (hc_intern_map hc)
                       (fun b0 e => if ps_mem b0 tracked' then Some e else cm_topify_entry_hc hc e)
                       (cm_map st) Him Hm)) as Hf.
  unfold ref_inv, cm_find_mem, cm_find_refs_set, cm_find_entry in *. cbn [cm_map] in *.
  rewrite Hf in Hx. rewrite Hf.
  destruct (pt_find b (cm_map st)) as [[mb rb]|] eqn:Eb; [| simpl in Hx; contradiction].
  assert (Hxb : In x (mem_vars mb)).
  { destruct (ps_mem b tracked'); [exact Hx |].
    unfold cm_topify_entry_hc in Hx. simpl in Hx.
    destruct (ps_is_empty rb); [simpl in Hx; contradiction |].
    destruct (tm_is_top mb) eqn:Et; [rewrite (tm_is_top_eq mb Et) in Hx; simpl in Hx; contradiction |].
    rewrite Hie, Hime in Hx. simpl in Hx. contradiction. }
  specialize (Hinv b x). rewrite Eb in Hinv. simpl in Hinv. specialize (Hinv Hxb).
  destruct (pt_find x (cm_map st)) as [[mx rx]|] eqn:Ex; [| simpl in Hinv; discriminate].
  destruct (ps_mem x tracked'); [exact Hinv |].
  unfold cm_topify_entry_hc. simpl.
  destruct (ps_is_empty rx) eqn:Eemp.
  - rewrite (ps_is_empty_eq rx Eemp) in Hinv. discriminate.
  - destruct (tm_is_top mx); [exact Hinv | rewrite Hie, Hime; exact Hinv].
Qed.

Theorem cm_set_tracking_ref_inv : forall st bases,
  wf_cm_state st -> ref_inv st -> ref_inv (cm_set_tracking st bases).
Proof. intros. apply cm_set_tracking_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem cm_set_tracking_hc_tracked_top : forall hc st bases,
  cm_hc_spec hc -> wf_cm_state st ->
  tracked_top_inv (cm_set_tracking_hc hc st bases).
Proof.
  intros hc st bases [Him [_ [_ [_ [Hime [_ [Hie _]]]]]]] [Hm _] b Hnc.
  unfold cm_set_tracking_hc, cm_set_tracking_ps_hc in *.
  set (tracked' := match cm_tracked st with None => ps_of_list_hc (hc_intern_ps hc) bases
                   | Some prev => ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) prev
                                    (ps_of_list_hc (hc_intern_ps hc) bases) end) in *.
  cbn [cm_tracked cm_covers_base] in Hnc.
  unfold cm_find_mem, cm_find_entry. cbn [cm_map].
  rewrite (proj2 (pt_filter_map_hc_wf_and_find (hc_intern_map hc)
                    (fun b0 e => if ps_mem b0 tracked' then Some e else cm_topify_entry_hc hc e)
                    (cm_map st) Him Hm) b).
  destruct (pt_find b (cm_map st)) as [[mb rb]|]; [| reflexivity].
  rewrite Hnc. unfold cm_topify_entry_hc. simpl.
  destruct (ps_is_empty rb); [reflexivity |].
  destruct (tm_is_top mb) eqn:Et; [simpl; apply tm_is_top_eq; exact Et | rewrite Hie, Hime; reflexivity].
Qed.

Theorem cm_set_tracking_tracked_top : forall st bases,
  wf_cm_state st -> tracked_top_inv (cm_set_tracking st bases).
Proof. intros. apply cm_set_tracking_hc_tracked_top; [apply cm_hc_id_spec | assumption]. Qed.

Theorem cm_set_tracking_hc_sound : forall hc e st bases cs,
  cm_hc_spec hc -> wf_cm_state st ->
  gamma_cm e st cs -> gamma_cm e (cm_set_tracking_hc hc st bases) cs.
Proof.
  intros hc e st bases cs [Him [_ [_ [_ [Hime [_ [Hie _]]]]]]] [Hm _] Hg b.
  unfold cm_set_tracking_hc, cm_set_tracking_ps_hc.
  set (tracked' := match cm_tracked st with None => ps_of_list_hc (hc_intern_ps hc) bases
                   | Some prev => ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) prev
                                    (ps_of_list_hc (hc_intern_ps hc) bases) end).
  unfold cm_find_mem, cm_find_entry. cbn [cm_map].
  rewrite (proj2 (pt_filter_map_hc_wf_and_find (hc_intern_map hc)
                    (fun b0 e0 => if ps_mem b0 tracked' then Some e0 else cm_topify_entry_hc hc e0)
                    (cm_map st) Him Hm) b).
  destruct (pt_find b (cm_map st)) as [[mb rb]|] eqn:Eb; [| apply tm_top_sound].
  destruct (ps_mem b tracked').
  - specialize (Hg b). unfold cm_find_mem, cm_find_entry in Hg. rewrite Eb in Hg. exact Hg.
  - unfold cm_topify_entry_hc. simpl.
    destruct (ps_is_empty rb); [apply tm_top_sound |].
    destruct (tm_is_top mb) eqn:Et; [simpl; apply tm_is_top_sound; exact Et | rewrite Hie, Hime; apply tm_top_sound].
Qed.

Theorem cm_set_tracking_sound : forall e st bases cs,
  wf_cm_state st -> gamma_cm e st cs -> gamma_cm e (cm_set_tracking st bases) cs.
Proof. intros. apply cm_set_tracking_hc_sound; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** Verified [filter]/[project] for memexec: keeps memories of bases in [keep],
    topifies memories outside [keep], and preserves non-empty referer sets. *)
Lemma pt_empty_merge_left : forall {A B : Type} (t : ptree A),
  wf_ptree t ->
  wf_ptree (@pt_empty B) /\
  forall k, pt_find k (@pt_empty B) = match pt_find k t with Some _ => None | None => None end.
Proof. intros A B t _. split; [apply wf_pt_empty | intro k; destruct (pt_find k t); apply pt_find_empty]. Qed.

Definition cm_filter_ps_hc (hc : cm_hc) (keep : pset) (st : cm_state) : cm_state :=
  let map' :=
    pt_generic_merge_hc (hc_intern_map hc)
      (fun _ _ => None)
      (fun _ => pt_empty)
      (cm_topify_only_hc hc)
      (fun _ _ e => Some e)
      keep (cm_map st)
  in
  mk_cm_state map' (cm_tracked st).

Theorem cm_filter_ps_hc_wf : forall hc keep st,
  cm_hc_spec hc -> wf_pset keep -> wf_cm_state st ->
  wf_cm_state (cm_filter_ps_hc hc keep st).
Proof.
  intros hc keep st Hhc Hwk [Hm [Hwr Htr]].
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_filter_ps_hc.
  destruct (pt_generic_merge_hc_spec (hc_intern_map hc) (fun _ _ => None)
              (fun _ => pt_empty) (cm_topify_only_hc hc) (fun _ _ e => Some e)
              (fun _ _ => None) (fun _ e => cm_topify_entry_hc hc e)
              Him
              (@pt_empty_merge_left unit cm_entry)
              (fun t Ht => cm_topify_only_hc_spec hc t Hhc' Ht)
              (fun _ _ _ _ _ H => match H with end)
              keep (cm_map st) Hwk Hm) as [Hm' Hf'].
  repeat split; [exact Hm' | | exact Htr].
  intros b m r Hf. rewrite Hf' in Hf. unfold merge_spec in Hf.
  destruct (pt_find b keep), (pt_find b (cm_map st)) as [[mb rb]|] eqn:Eb; try discriminate.
  - inversion Hf; subst. eapply Hwr; exact Eb.
  - unfold cm_topify_entry_hc in Hf. simpl in Hf.
    destruct (ps_is_empty rb); [discriminate |].
    destruct (tm_is_top mb); [inversion Hf; subst; eapply Hwr; exact Eb |].
    rewrite Hie, Hime in Hf. inversion Hf; subst. eapply Hwr; exact Eb.
Qed.

Theorem cm_filter_ps_hc_ref_inv : forall hc keep st,
  cm_hc_spec hc -> wf_pset keep -> wf_cm_state st -> ref_inv st ->
  ref_inv (cm_filter_ps_hc hc keep st).
Proof.
  intros hc keep st Hhc Hwk [Hm [Hwr Htr]] Hinv b x Hx.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_filter_ps_hc in *.
  pose proof (proj2 (pt_generic_merge_hc_spec (hc_intern_map hc) (fun _ _ => None)
                       (fun _ => pt_empty) (cm_topify_only_hc hc) (fun _ _ e => Some e)
                       (fun _ _ => None) (fun _ e => cm_topify_entry_hc hc e)
                       Him
                       (@pt_empty_merge_left unit cm_entry)
                       (fun t Ht => cm_topify_only_hc_spec hc t Hhc' Ht)
                       (fun _ _ _ _ _ H => match H with end)
                       keep (cm_map st) Hwk Hm)) as Hf.
  unfold ref_inv, cm_find_mem, cm_find_refs_set, cm_find_entry in *. cbn [cm_map] in *.
  rewrite Hf in Hx. rewrite Hf. unfold merge_spec in *.
  destruct (pt_find b (cm_map st)) as [[mb rb]|] eqn:Eb.
  - assert (Hxb : In x (mem_vars mb)).
    { destruct (pt_find b keep); [exact Hx |].
      unfold cm_topify_entry_hc in Hx. simpl in Hx.
      destruct (ps_is_empty rb); [simpl in Hx; contradiction |].
      destruct (tm_is_top mb) eqn:Et; [rewrite (tm_is_top_eq mb Et) in Hx; simpl in Hx; contradiction |].
      rewrite Hie, Hime in Hx. simpl in Hx. contradiction. }
    specialize (Hinv b x). rewrite Eb in Hinv. simpl in Hinv. specialize (Hinv Hxb).
    destruct (pt_find x (cm_map st)) as [[mx rx]|] eqn:Ex; [| simpl in Hinv; discriminate].
    destruct (pt_find x keep); [exact Hinv |].
    unfold cm_topify_entry_hc. simpl.
    destruct (ps_is_empty rx) eqn:Eemp; [rewrite (ps_is_empty_eq rx Eemp) in Hinv; discriminate |].
    destruct (tm_is_top mx); [exact Hinv | rewrite Hie, Hime; exact Hinv].
  - destruct (pt_find b keep); simpl in Hx; contradiction.
Qed.

Theorem cm_filter_ps_hc_sound : forall hc e keep st cs,
  cm_hc_spec hc -> wf_pset keep -> wf_cm_state st ->
  gamma_cm e st cs -> gamma_cm e (cm_filter_ps_hc hc keep st) cs.
Proof.
  intros hc e keep st cs Hhc Hwk [Hm _] Hg b.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  unfold cm_filter_ps_hc, cm_find_mem, cm_find_entry. cbn [cm_map].
  rewrite (proj2 (pt_generic_merge_hc_spec (hc_intern_map hc) (fun _ _ => None)
                    (fun _ => pt_empty) (cm_topify_only_hc hc) (fun _ _ e0 => Some e0)
                    (fun _ _ => None) (fun _ e0 => cm_topify_entry_hc hc e0)
                    Him
                    (@pt_empty_merge_left unit cm_entry)
                    (fun t Ht => cm_topify_only_hc_spec hc t Hhc' Ht)
                    (fun _ _ _ _ _ H => match H with end)
                    keep (cm_map st) Hwk Hm) b).
  unfold merge_spec.
  destruct (pt_find b keep), (pt_find b (cm_map st)) as [[mb rb]|] eqn:Eb; try (apply tm_top_sound).
  - specialize (Hg b). unfold cm_find_mem, cm_find_entry in Hg. rewrite Eb in Hg. exact Hg.
  - unfold cm_topify_entry_hc. simpl.
    destruct (ps_is_empty rb); [apply tm_top_sound |].
    destruct (tm_is_top mb) eqn:Et; [simpl; apply tm_is_top_sound; exact Et | rewrite Hie, Hime; apply tm_top_sound].
Qed.

(** ------------------------------------------------------------------------- *)
(** 8. Lattice operations: [cm_is_included_hc], [cm_join_hc], [cm_widen_hc],  *)
(**    [cm_narrow_hc] with parametric O(1) [fast_eq] short-circuiting         *)
(** ------------------------------------------------------------------------- *)

Fixpoint pt_all_mem_top (t : ptree cm_entry) : bool :=
  match t with
  | Empty => true
  | Leaf _ e => tm_is_top (fst e)
  | Branch _ _ l r => pt_all_mem_top l && pt_all_mem_top r
  end.

Lemma pt_all_mem_top_sound : forall t k e,
  pt_all_mem_top t = true -> pt_find k t = Some e -> tm_is_top (fst e) = true.
Proof.
  intros t k e. unfold pt_find. induction t as [|k0 e0|p b l IHl r IHr]; simpl; intros Hall Hf.
  - discriminate.
  - destruct (Z.eqb k k0); [inversion Hf; subst; exact Hall | discriminate].
  - apply andb_true_iff in Hall. destruct Hall as [Hl Hr].
    destruct (Z.testbit (encode_key k) b); [apply IHr | apply IHl]; assumption.
Qed.

Definition cm_is_included_hc (hc : cm_hc) (st1 st2 : cm_state) : bool :=
  pt_binary_predicate Pred_Universal
    (fun t1 t2 =>
       if hc_fast_eq_map hc t1 t2 then FD_True
       else match t2 with Empty => FD_True | _ => FD_Unknown end)
    (fun _ e1 e2 =>
       if hc_fast_eq_entry hc e1 e2 then true
       else if hc_fast_eq_mem hc (fst e1) (fst e2) then true
       else tm_is_included (fst e1) (fst e2))
    (fun _ => true)
    pt_all_mem_top
    (cm_map st1) (cm_map st2).

Definition cm_is_included (st1 st2 : cm_state) : bool :=
  cm_is_included_hc cm_hc_id st1 st2.

(** General universal soundness lemma for [pt_binary_predicate] with semantic
    postcondition [R : Z -> option A -> option B -> Prop] (requires no
    syntactic reflexivity of [decide_both]). *)
Lemma pt_binary_predicate_univ_sound :
  forall {A B : Type}
    (decide_fast : ptree A -> ptree B -> fast_decision)
    (decide_both : Z -> A -> B -> bool)
    (decide_left : ptree A -> bool)
    (decide_right : ptree B -> bool)
    (R : Z -> option A -> option B -> Prop),
  (forall k, R k None None) ->
  (forall t, wf_ptree t -> decide_left t = true ->
     forall k a, pt_find k t = Some a -> R k (Some a) None) ->
  (forall t, wf_ptree t -> decide_right t = true ->
     forall k b, pt_find k t = Some b -> R k None (Some b)) ->
  (forall k a b, decide_both k a b = true -> R k (Some a) (Some b)) ->
  (forall t1 t2, wf_ptree t1 -> wf_ptree t2 -> decide_fast t1 t2 = FD_True ->
     forall k, R k (pt_find k t1) (pt_find k t2)) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_binary_predicate Pred_Universal decide_fast decide_both decide_left decide_right t1 t2 = true ->
    forall k, R k (pt_find k t1) (pt_find k t2).
Proof.
  intros A B df db dl dr R Hnn Hdl Hdr Hdb Hdf t1.
  assert (Hdisj : forall a b, wf_ptree a -> wf_ptree b ->
            (forall k x y, pt_find k a = Some x -> pt_find k b = Some y -> False) ->
            (dl a && dr b)%bool = true ->
            forall k, R k (pt_find k a) (pt_find k b)).
  { intros a b Hwa Hwb Hdj Hand k. apply andb_true_iff in Hand. destruct Hand as [Hla Hrb].
    destruct (pt_find k a) as [x|] eqn:Ea; destruct (pt_find k b) as [y|] eqn:Eb.
    - exfalso. eapply Hdj; eauto.
    - apply (Hdl a Hwa Hla k x Ea).
    - apply (Hdr b Hwb Hrb k y Eb).
    - apply Hnn. }
  assert (Hemp_r : forall t2, wf_ptree t2 -> dr t2 = true -> forall k, R k None (pt_find k t2)).
  { intros t2 Hw2 Hr k. destruct (pt_find k t2) as [y|] eqn:Eb; [apply (Hdr t2 Hw2 Hr k y Eb) | apply Hnn]. }
  assert (Hemp_l : forall t1', wf_ptree t1' -> dl t1' = true -> forall k, R k (pt_find k t1') None).
  { intros t1' Hw1 Hl k. destruct (pt_find k t1') as [x|] eqn:Ea; [apply (Hdl t1' Hw1 Hl k x Ea) | apply Hnn]. }
  induction t1 as [|k1 v1|p1 b1 l1 IHl1 r1 IHr1]; intros t2 Hw1 Hw2 Hpred k.
  - assert (Hunf : pt_binary_predicate Pred_Universal df db dl dr Empty t2 =
                   match df Empty t2 with FD_True => true | FD_False => false | FD_Unknown => dr t2 end)
      by (destruct t2; reflexivity).
    rewrite Hunf in Hpred. destruct (df Empty t2) eqn:Ef; try discriminate.
    + apply Hdf; assumption.
    + apply Hemp_r; assumption.
  - induction t2 as [|k2 v2|p2 b2 l2 IHl2 r2 IHr2].
    + simpl in Hpred. destruct (df (Leaf k1 v1) Empty) eqn:Ef; try discriminate;
        [apply Hdf; assumption | apply Hemp_l; assumption].
    + simpl in Hpred. destruct (df (Leaf k1 v1) (Leaf k2 v2)) eqn:Ef; try discriminate;
        [apply Hdf; assumption |].
      destruct (Z.eqb_spec k1 k2) as [Heq|Hne].
      * subst k2. unfold pt_find. simpl. destruct (Z.eqb_spec k k1) as [Ek|Enk];
          [subst k; apply Hdb; exact Hpred | apply Hnn].
      * apply (Hdisj _ _ Hw1 Hw2); [| exact Hpred].
        intros k0 x y Ea Eb. unfold pt_find in Ea, Eb. simpl in Ea, Eb.
        destruct (Z.eqb_spec k0 k1); [subst | discriminate].
        destruct (Z.eqb_spec k1 k2); [contradiction | discriminate].
    + inversion Hw2 as [|? Hne2]; subst.
      inversion Hne2 as [|? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl in Hpred. destruct (df (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:Ef; try discriminate;
        [apply Hdf; assumption |].
      destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
      * destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1; apply andb_true_iff in Hpred; destruct Hpred as [Hp1 Hp2'].
        -- unfold pt_find. simpl. destruct (Z.testbit (encode_key k) b2) eqn:Ek.
           ++ apply (IHr2 (wf_some r2 Hwfr2) Hp2').
           ++ destruct (Z.eqb_spec k k1) as [Eq|Neq]; [subst k; congruence |].
              apply (Hemp_r l2 (wf_some l2 Hwfl2) Hp1 k).
        -- unfold pt_find. simpl. destruct (Z.testbit (encode_key k) b2) eqn:Ek.
           ++ destruct (Z.eqb_spec k k1) as [Eq|Neq]; [subst k; congruence |].
              apply (Hemp_r r2 (wf_some r2 Hwfr2) Hp2' k).
           ++ apply (IHl2 (wf_some l2 Hwfl2) Hp1).
      * apply (Hdisj _ _ Hw1 Hw2); [| exact Hpred].
        intros k0 x y Ea Eb. unfold pt_find in Ea. simpl in Ea.
        destruct (Z.eqb_spec k0 k1); [subst | discriminate].
        pose proof (wf_ne_find_outside_branch p2 b2 l2 r2 Hne2 k1 Hmp). congruence.
  - inversion Hw1 as [|? Hne1]; subst.
    inversion Hne1 as [|? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
    induction t2 as [|k2 v2|p2 b2 l2 IHl2 r2 IHr2].
    + simpl in Hpred. destruct (df (Branch p1 b1 l1 r1) Empty) eqn:Ef; try discriminate;
        [apply Hdf; assumption | apply Hemp_l; assumption].
    + simpl in Hpred. destruct (df (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:Ef; try discriminate;
        [apply Hdf; assumption |].
      destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
      * destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2; apply andb_true_iff in Hpred; destruct Hpred as [Hp1' Hp2'].
        -- unfold pt_find. simpl. destruct (Z.testbit (encode_key k) b1) eqn:Ek.
           ++ apply (IHr1 (Leaf k2 v2) (wf_some r1 Hwfr1) Hw2 Hp2' k).
           ++ destruct (Z.eqb_spec k k2) as [Eq|Neq]; [subst k; congruence |].
              apply (Hemp_l l1 (wf_some l1 Hwfl1) Hp1' k).
        -- unfold pt_find. simpl. destruct (Z.testbit (encode_key k) b1) eqn:Ek.
           ++ destruct (Z.eqb_spec k k2) as [Eq|Neq]; [subst k; congruence |].
              apply (Hemp_l r1 (wf_some r1 Hwfr1) Hp2' k).
           ++ apply (IHl1 (Leaf k2 v2) (wf_some l1 Hwfl1) Hw2 Hp1' k).
      * apply (Hdisj _ _ Hw1 Hw2); [| exact Hpred].
        intros k0 x y Ea Eb. unfold pt_find in Eb. simpl in Eb.
        destruct (Z.eqb_spec k0 k2); [subst | discriminate].
        pose proof (wf_ne_find_outside_branch p1 b1 l1 r1 Hne1 k2 Hmp). congruence.
    + inversion Hw2 as [|? Hne2]; subst.
      inversion Hne2 as [|? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl in Hpred. destruct (df (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:Ef; try discriminate;
        [apply Hdf; assumption |].
      destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
      * apply andb_true_iff in Hsame. destruct Hsame as [Eb Ep].
        apply Z.eqb_eq in Eb. apply Z.eqb_eq in Ep. subst b2 p2.
        apply andb_true_iff in Hpred. destruct Hpred as [Hl Hr].
        unfold pt_find. simpl. destruct (Z.testbit (encode_key k) b1);
          [apply (IHr1 r2 (wf_some r1 Hwfr1) (wf_some r2 Hwfr2) Hr k)
          | apply (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2) Hl k)].
      * destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
        -- apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21]. apply Z.ltb_lt in Hlt.
           destruct (Z.testbit p2 b1) eqn:Hbit2; apply andb_true_iff in Hpred; destruct Hpred as [Hp1' Hp2'].
           ++ destruct (Z.testbit (encode_key k) b1) eqn:Ek.
              ** replace (pt_find k (Branch p1 b1 l1 r1)) with (pt_find k r1)
                   by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                 apply (IHr1 _ (wf_some r1 Hwfr1) Hw2 Hp2' k).
              ** replace (pt_find k (Branch p1 b1 l1 r1)) with (pt_find k l1)
                   by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                 assert (Hnone : pt_find k (Branch p2 b2 l2 r2) = None).
                 { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v|] eqn:Ev; [| reflexivity].
                   pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v Ev) as [_ Bit].
                   simpl in Bit. congruence. }
                 rewrite Hnone. apply (Hemp_l l1 (wf_some l1 Hwfl1) Hp1' k).
           ++ destruct (Z.testbit (encode_key k) b1) eqn:Ek.
              ** replace (pt_find k (Branch p1 b1 l1 r1)) with (pt_find k r1)
                   by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                 assert (Hnone : pt_find k (Branch p2 b2 l2 r2) = None).
                 { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v|] eqn:Ev; [| reflexivity].
                   pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v Ev) as [_ Bit].
                   simpl in Bit. congruence. }
                 rewrite Hnone. apply (Hemp_l r1 (wf_some r1 Hwfr1) Hp2' k).
              ** replace (pt_find k (Branch p1 b1 l1 r1)) with (pt_find k l1)
                   by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                 apply (IHl1 _ (wf_some l1 Hwfl1) Hw2 Hp1' k).
        -- destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
           ++ apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12]. apply Z.ltb_lt in Hlt.
              destruct (Z.testbit p1 b2) eqn:Hbit1; apply andb_true_iff in Hpred; destruct Hpred as [Hp1' Hp2'].
              ** destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                 --- replace (pt_find k (Branch p2 b2 l2 r2)) with (pt_find k r2)
                       by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                     apply (IHr2 (wf_some r2 Hwfr2) Hp2').
                 --- replace (pt_find k (Branch p2 b2 l2 r2)) with (pt_find k l2)
                       by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                     assert (Hnone : pt_find k (Branch p1 b1 l1 r1) = None).
                     { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|] eqn:Ev; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v Ev) as [_ Bit].
                       simpl in Bit. congruence. }
                     rewrite Hnone. apply (Hemp_r l2 (wf_some l2 Hwfl2) Hp1' k).
              ** destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                 --- replace (pt_find k (Branch p2 b2 l2 r2)) with (pt_find k r2)
                       by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                     assert (Hnone : pt_find k (Branch p1 b1 l1 r1) = None).
                     { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|] eqn:Ev; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v Ev) as [_ Bit].
                       simpl in Bit. congruence. }
                     rewrite Hnone. apply (Hemp_r r2 (wf_some r2 Hwfr2) Hp2' k).
                 --- replace (pt_find k (Branch p2 b2 l2 r2)) with (pt_find k l2)
                       by (unfold pt_find; simpl; rewrite Ek; reflexivity).
                     apply (IHl2 (wf_some l2 Hwfl2) Hp1').
           ++ apply (Hdisj _ _ Hw1 Hw2); [| exact Hpred].
              intros k0 x y Ea Eb.
              pose proof (wf_ne_find_branch_prefix p1 b1 l1 r1 Hne1 k0 x Ea) as Mp1.
              pose proof (wf_ne_find_branch_prefix p2 b2 l2 r2 Hne2 k0 y Eb) as Mp2.
              destruct (Z.lt_trichotomy b1 b2) as [Hlt|[Heq|Hgt]].
              ** assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                 rewrite Hltb in H2gt1. simpl in H2gt1.
                 pose proof (match_prefix_not_both (encode_key k0) p1 p2 b1 b2 Hb1 Hlt Mp1 H2gt1). congruence.
              ** subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                 apply Z.eqb_neq in Hsame. rewrite match_prefix_iff in Mp1, Mp2. congruence.
              ** assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                 rewrite Hltb in H1gt2. simpl in H1gt2.
                 pose proof (match_prefix_not_both (encode_key k0) p2 p1 b2 b1 Hb2 Hgt Mp2 H1gt2). congruence.
Qed.

Theorem cm_is_included_hc_sound : forall hc e st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  cm_is_included_hc hc st1 st2 = true ->
  gamma_cm e st1 cs ->
  gamma_cm e st2 cs.
Proof.
  intros hc e st1 st2 cs [_ [Hfm [_ [_ [_ [Hfme [_ Hfe]]]]]]] [Hw1 _] [Hw2 _] Hinc Hg b.
  assert (Hgen :
    gamma e (match pt_find b (cm_map st1) with Some p => fst p | None => tm_top end) (cs b) ->
    gamma e (match pt_find b (cm_map st2) with Some p => fst p | None => tm_top end) (cs b)).
  { eapply (pt_binary_predicate_univ_sound
              (fun t1 t2 => if hc_fast_eq_map hc t1 t2 then FD_True
                            else match t2 with Empty => FD_True | _ => FD_Unknown end)
              (fun _ e1 e2 => if hc_fast_eq_entry hc e1 e2 then true
                              else if hc_fast_eq_mem hc (fst e1) (fst e2) then true
                              else tm_is_included (fst e1) (fst e2))
              (fun _ => true)
              pt_all_mem_top
              (fun k o1 o2 =>
                 gamma e (match o1 with Some p => fst p | None => tm_top end) (cs k) ->
                 gamma e (match o2 with Some p => fst p | None => tm_top end) (cs k)));
      [intros k _; apply tm_top_sound
      | intros t _ _ k a _ _; apply tm_top_sound
      | intros t _ Hall k e2 Hf _; apply tm_is_top_sound; eapply pt_all_mem_top_sound; eassumption
      | | | exact Hw1 | exact Hw2 | exact Hinc].
    - intros k e1 e2 Hdb H1.
      destruct (hc_fast_eq_entry hc e1 e2) eqn:Ee.
      + rewrite <- (Hfe _ _ Ee). exact H1.
      + destruct (hc_fast_eq_mem hc (fst e1) (fst e2)) eqn:Em.
        * rewrite <- (Hfme _ _ Em). exact H1.
        * eapply tm_is_included_sound; [exact Hdb | exact H1].
    - intros t1 t2 _ _ Hdf k H1.
      destruct (hc_fast_eq_map hc t1 t2) eqn:Ef.
      + rewrite <- (Hfm t1 t2 Ef k). exact H1.
      + destruct t2; [unfold pt_find; cbn [pt_find_aux]; apply tm_top_sound | discriminate | discriminate]. }
  specialize (Hg b). unfold cm_find_mem, cm_find_entry in *.
  destruct (pt_find b (cm_map st1)) as [e1|] eqn:E1; destruct (pt_find b (cm_map st2)) as [e2|] eqn:E2;
    exact (Hgen Hg).
Qed.

Theorem cm_is_included_sound : forall e st1 st2 cs,
  wf_cm_state st1 -> wf_cm_state st2 ->
  cm_is_included st1 st2 = true ->
  gamma_cm e st1 cs ->
  gamma_cm e st2 cs.
Proof. intros e st1 st2 cs H1 H2 Hi Hg. exact (cm_is_included_hc_sound cm_hc_id e st1 st2 cs cm_hc_id_spec H1 H2 Hi Hg). Qed.

(** General relational specification for [pt_generic_merge_hc] with O(1)
    [fast_eq] short-circuiting, supporting non-idempotent [decide_both] (such
    as [tm_join] and [tm_widen]). *)
Lemma pt_generic_merge_hc_weak_spec :
  forall {V : Type} (intern : ptree V -> ptree V)
    (fast_eq : ptree V -> ptree V -> bool)
    (on_left on_right : ptree V -> ptree V)
    (f_left f_right : Z -> V -> option V)
    (decide_both : Z -> V -> V -> option V),
  (forall x, intern x = x) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall t, wf_ptree t ->
     wf_ptree (on_left t) /\
     forall k, pt_find k (on_left t) =
               match pt_find k t with Some a => f_left k a | None => None end) ->
  (forall t, wf_ptree t ->
     wf_ptree (on_right t) /\
     forall k, pt_find k (on_right t) =
               match pt_find k t with Some b => f_right k b | None => None end) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    let res := pt_generic_merge_hc intern
                 (fun a b => if fast_eq a b then Some a else None)
                 on_left on_right decide_both t1 t2 in
    wf_ptree res /\
    forall k,
      match pt_find k t1, pt_find k t2 with
      | None, None => pt_find k res = None
      | Some v1, None => pt_find k res = f_left k v1
      | None, Some v2 => pt_find k res = f_right k v2
      | Some v1, Some v2 =>
          pt_find k res = decide_both k v1 v2 \/ (v1 = v2 /\ pt_find k res = Some v1)
      end.
Proof.
  intros V intern fast_eq on_left on_right f_left f_right decide_both Hintern Hfeq Hleft Hright.
  assert (Hdisj : forall t1 t2, wf_ne t1 -> wf_ne t2 ->
            ne_prefix t1 <> ne_prefix t2 ->
            ne_bit t1 < branch_bit (ne_prefix t1) (ne_prefix t2) ->
            ne_bit t2 < branch_bit (ne_prefix t1) (ne_prefix t2) ->
            let j := join_opt_hc intern (ne_prefix t1) (on_left t1) (ne_prefix t2) (on_right t2) in
            wf_ptree j /\
            forall k,
              match pt_find k t1, pt_find k t2 with
              | None, None => pt_find k j = None
              | Some v1, None => pt_find k j = f_left k v1
              | None, Some v2 => pt_find k j = f_right k v2
              | Some v1, Some v2 => pt_find k j = decide_both k v1 v2 \/ (v1 = v2 /\ pt_find k j = Some v1)
              end).
  { intros t1 t2 Hw1 Hw2 Hneq Hlt1 Hlt2.
    destruct (Hleft t1 (wf_some t1 Hw1)) as [Hwl Hfl].
    destruct (Hright t2 (wf_some t2 Hw2)) as [Hwr Hfr].
    destruct (join_opt_disjoint_spec intern on_left on_right decide_both f_left f_right t1 t2
                Hintern Hw1 Hw2 Hneq Hlt1 Hlt2 Hwl Hwr Hfl Hfr) as [Hwj Hfj].
    split; [exact Hwj |].
    intro k. rewrite Hfj. unfold merge_spec.
    destruct (pt_find k t1), (pt_find k t2); try reflexivity. left. reflexivity. }
  assert (Hmkbr : forall p b (ml mr t1 t2 t1l t1r t2l t2r : ptree V),
            0 <= b -> 0 <= p -> mask_prefix p b = p ->
            wf_ptree ml -> wf_ptree mr ->
            (forall k c, pt_find k ml = Some c ->
               match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = false) ->
            (forall k c, pt_find k mr = Some c ->
               match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = true) ->
            (forall k, Z.testbit (encode_key k) b = false ->
               pt_find k t1 = pt_find k t1l /\ pt_find k t2 = pt_find k t2l) ->
            (forall k, Z.testbit (encode_key k) b = true ->
               pt_find k t1 = pt_find k t1r /\ pt_find k t2 = pt_find k t2r) ->
            (forall k, match pt_find k t1l, pt_find k t2l with
                       | None, None => pt_find k ml = None
                       | Some v1, None => pt_find k ml = f_left k v1
                       | None, Some v2 => pt_find k ml = f_right k v2
                       | Some v1, Some v2 => pt_find k ml = decide_both k v1 v2 \/ (v1 = v2 /\ pt_find k ml = Some v1)
                       end) ->
            (forall k, match pt_find k t1r, pt_find k t2r with
                       | None, None => pt_find k mr = None
                       | Some v1, None => pt_find k mr = f_left k v1
                       | None, Some v2 => pt_find k mr = f_right k v2
                       | Some v1, Some v2 => pt_find k mr = decide_both k v1 v2 \/ (v1 = v2 /\ pt_find k mr = Some v1)
                       end) ->
            wf_ptree (mk_branch_hc intern p b ml mr) /\
            forall k,
              match pt_find k t1, pt_find k t2 with
              | None, None => pt_find k (mk_branch_hc intern p b ml mr) = None
              | Some v1, None => pt_find k (mk_branch_hc intern p b ml mr) = f_left k v1
              | None, Some v2 => pt_find k (mk_branch_hc intern p b ml mr) = f_right k v2
              | Some v1, Some v2 =>
                  pt_find k (mk_branch_hc intern p b ml mr) = decide_both k v1 v2 \/
                  (v1 = v2 /\ pt_find k (mk_branch_hc intern p b ml mr) = Some v1)
              end).
  { intros p b ml mr t1 t2 t1l t1r t2l t2r Hb Hp Hmp Hwl Hwr Hkl Hkr Hsl Hsr Hml Hmr.
    split; [apply wf_mk_branch_hc; assumption |].
    intro k. rewrite pt_find_mk_branch_hc; try assumption;
      [| intros k0 c0 H0; apply (proj2 (Hkl k0 c0 H0))
       | intros k0 c0 H0; apply (proj2 (Hkr k0 c0 H0))].
    destruct (Z.testbit (encode_key k) b) eqn:Ek.
    - destruct (Hsr k Ek) as [E1 E2]. rewrite E1, E2. apply Hmr.
    - destruct (Hsl k Ek) as [E1 E2]. rewrite E1, E2. apply Hml. }
  intro t1. induction t1 as [|k1 v1|p1 b1 l1 IHl1 r1 IHr1]; intros t2 Hw1 Hw2.
  - assert (Hunf : pt_generic_merge_hc intern (fun a b => if fast_eq a b then Some a else None) on_left on_right decide_both Empty t2 =
                   if fast_eq Empty t2 then Empty else on_right t2)
      by (destruct t2; simpl; destruct (fast_eq Empty _); reflexivity).
    rewrite Hunf. destruct (fast_eq Empty t2) eqn:Ef.
    + split; [constructor |]. intro k. rewrite <- (Hfeq Empty t2 Ef k). reflexivity.
    + destruct (Hright t2 Hw2) as [Hwr Hfr]. split; [exact Hwr |].
      intro k. rewrite Hfr. destruct (pt_find k t2); reflexivity.
  - induction t2 as [|k2 v2|p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Leaf k1 v1) Empty) eqn:Ef.
      * split; [exact Hw1 |]. intro k. rewrite (Hfeq _ _ Ef k). reflexivity.
      * destruct (Hleft (Leaf k1 v1) Hw1) as [Hwl Hfl]. split; [exact Hwl |].
        intro k. rewrite Hfl. destruct (pt_find k (Leaf k1 v1)); reflexivity.
    + simpl. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)) eqn:Ef.
      * split; [exact Hw1 |]. intro k. rewrite <- (Hfeq _ _ Ef k).
        destruct (pt_find k (Leaf k1 v1)); [right; auto | reflexivity].
      * destruct (Z.eqb_spec k1 k2) as [Heq|Hne].
        -- subst k2. destruct (decide_both k1 v1 v2) as [c|] eqn:Hdb.
           ++ rewrite Hintern. split; [apply wf_some; constructor |].
              intro k. unfold pt_find. simpl. destruct (Z.eqb_spec k k1) as [Ek|Enk];
                [subst k; left; symmetry; exact Hdb | reflexivity].
           ++ split; [constructor |].
              intro k. unfold pt_find. simpl. destruct (Z.eqb_spec k k1) as [Ek|Enk];
                [subst k; left; symmetry; exact Hdb | reflexivity].
        -- apply (Hdisj (Leaf k1 v1) (Leaf k2 v2)); try constructor; simpl;
             [intro Heq; apply Hne, encode_key_inj, Heq
             | pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia
             | pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia].
    + inversion Hw2 as [|? Hne2]; subst.
      inversion Hne2 as [|? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:Ef.
      * split; [exact Hw1 |]. intro k. rewrite <- (Hfeq _ _ Ef k).
        destruct (pt_find k (Leaf k1 v1)); [right; auto | reflexivity].
      * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
           ++ destruct (Hright l2 (wf_some l2 Hwfl2)) as [Hwl' Hfl'].
              destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwr' Hfr'].
              eapply (Hmkbr p2 b2 (on_right l2)
                        (pt_generic_merge_hc intern (fun a b => if fast_eq a b then Some a else None)
                           on_left on_right decide_both (Leaf k1 v1) r2)
                        (Leaf k1 v1) (Branch p2 b2 l2 r2) Empty (Leaf k1 v1) l2 r2);
                try assumption.
              ** intros k c Hf. rewrite Hfl' in Hf. destruct (pt_find k l2) as [v|] eqn:Ev; [| discriminate].
                 eapply wf_ne_find_l; eauto.
              ** intros k c Hf. specialize (Hfr' k).
                 destruct (pt_find k (Leaf k1 v1)) as [v1'|] eqn:E1; destruct (pt_find k r2) as [v2'|] eqn:E2.
                 --- eapply wf_ne_find_r; eauto.
                 --- unfold pt_find in E1. simpl in E1. destruct (Z.eqb_spec k k1); [subst; split; assumption | discriminate].
                 --- eapply wf_ne_find_r; eauto.
                 --- rewrite Hfr' in Hf; discriminate.
              ** intros k Ek. split; [unfold pt_find; simpl; destruct (Z.eqb_spec k k1); [subst; congruence | reflexivity] | unfold pt_find; simpl; rewrite Ek; reflexivity].
              ** intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
              ** intro k. rewrite Hfl'. destruct (pt_find k l2); reflexivity.
           ++ destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwl' Hfl'].
              destruct (Hright r2 (wf_some r2 Hwfr2)) as [Hwr' Hfr'].
              eapply (Hmkbr p2 b2
                        (pt_generic_merge_hc intern (fun a b => if fast_eq a b then Some a else None)
                           on_left on_right decide_both (Leaf k1 v1) l2)
                        (on_right r2) (Leaf k1 v1) (Branch p2 b2 l2 r2) (Leaf k1 v1) Empty l2 r2);
                try assumption.
              ** intros k c Hf. specialize (Hfl' k).
                 destruct (pt_find k (Leaf k1 v1)) as [v1'|] eqn:E1; destruct (pt_find k l2) as [v2'|] eqn:E2.
                 --- eapply wf_ne_find_l; eauto.
                 --- unfold pt_find in E1. simpl in E1. destruct (Z.eqb_spec k k1); [subst; split; assumption | discriminate].
                 --- eapply wf_ne_find_l; eauto.
                 --- rewrite Hfl' in Hf; discriminate.
              ** intros k c Hf. rewrite Hfr' in Hf. destruct (pt_find k r2) as [v|] eqn:Ev; [| discriminate].
                 eapply wf_ne_find_r; eauto.
              ** intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
              ** intros k Ek. split; [unfold pt_find; simpl; destruct (Z.eqb_spec k k1); [subst; congruence | reflexivity] | unfold pt_find; simpl; rewrite Ek; reflexivity].
              ** intro k. rewrite Hfr'. destruct (pt_find k r2); reflexivity.
        -- assert (Hneq : encode_key k1 <> p2).
           { intro Heq. rewrite <- Heq in Hmp, Hmp2. unfold match_prefix in Hmp.
             rewrite Hmp2, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt : b2 < branch_bit (encode_key k1) p2).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption; [apply encode_key_nonneg |].
             rewrite Hmp2. unfold match_prefix in Hmp. apply Z.eqb_neq. exact Hmp. }
           apply (Hdisj (Leaf k1 v1) (Branch p2 b2 l2 r2)); try constructor; try assumption; simpl; lia.
  - inversion Hw1 as [|? Hne1]; subst.
    inversion Hne1 as [|? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
    induction t2 as [|k2 v2|p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) Empty) eqn:Ef.
      * split; [exact Hw1 |]. intro k. rewrite (Hfeq _ _ Ef k). reflexivity.
      * destruct (Hleft (Branch p1 b1 l1 r1) Hw1) as [Hwl Hfl]. split; [exact Hwl |].
        intro k. rewrite Hfl. destruct (pt_find k (Branch p1 b1 l1 r1)); reflexivity.
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:Ef.
      * split; [exact Hw1 |]. intro k. rewrite <- (Hfeq _ _ Ef k).
        destruct (pt_find k (Branch p1 b1 l1 r1)); [right; auto | reflexivity].
      * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
           ++ destruct (Hleft l1 (wf_some l1 Hwfl1)) as [Hwl' Hfl'].
              destruct (IHr1 (Leaf k2 v2) (wf_some r1 Hwfr1) Hw2) as [Hwr' Hfr'].
              eapply (Hmkbr p1 b1 (on_left l1) _ (Branch p1 b1 l1 r1) (Leaf k2 v2) l1 r1 Empty (Leaf k2 v2));
                try assumption.
              ** intros k c Hf. rewrite Hfl' in Hf. destruct (pt_find k l1) as [v|] eqn:Ev; [| discriminate].
                 eapply wf_ne_find_l; eauto.
              ** intros k c Hf. specialize (Hfr' k).
                 destruct (pt_find k r1) as [v1'|] eqn:E1; destruct (pt_find k (Leaf k2 v2)) as [v2'|] eqn:E2.
                 --- eapply wf_ne_find_r; eauto.
                 --- eapply wf_ne_find_r; eauto.
                 --- unfold pt_find in E2. simpl in E2. destruct (Z.eqb_spec k k2); [subst; split; assumption | discriminate].
                 --- rewrite Hfr' in Hf; discriminate.
              ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | unfold pt_find; simpl; destruct (Z.eqb_spec k k2); [subst; congruence | reflexivity]].
              ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
              ** intro k. rewrite Hfl'. destruct (pt_find k l1); reflexivity.
           ++ destruct (IHl1 (Leaf k2 v2) (wf_some l1 Hwfl1) Hw2) as [Hwl' Hfl'].
              destruct (Hleft r1 (wf_some r1 Hwfr1)) as [Hwr' Hfr'].
              eapply (Hmkbr p1 b1 _ (on_left r1) (Branch p1 b1 l1 r1) (Leaf k2 v2) l1 r1 (Leaf k2 v2) Empty);
                try assumption.
              ** intros k c Hf. specialize (Hfl' k).
                 destruct (pt_find k l1) as [v1'|] eqn:E1; destruct (pt_find k (Leaf k2 v2)) as [v2'|] eqn:E2.
                 --- eapply wf_ne_find_l; eauto.
                 --- eapply wf_ne_find_l; eauto.
                 --- unfold pt_find in E2. simpl in E2. destruct (Z.eqb_spec k k2); [subst; split; assumption | discriminate].
                 --- rewrite Hfl' in Hf; discriminate.
              ** intros k c Hf. rewrite Hfr' in Hf. destruct (pt_find k r1) as [v|] eqn:Ev; [| discriminate].
                 eapply wf_ne_find_r; eauto.
              ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
              ** intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | unfold pt_find; simpl; destruct (Z.eqb_spec k k2); [subst; congruence | reflexivity]].
              ** intro k. rewrite Hfr'. destruct (pt_find k r1); reflexivity.
        -- assert (Hneq : p1 <> encode_key k2).
           { intro Heq. rewrite Heq in Hmp, Hmp1. unfold match_prefix in Hmp.
             rewrite Hmp1, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt : b1 < branch_bit p1 (encode_key k2)).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption; [apply encode_key_nonneg |].
             rewrite Hmp1. unfold match_prefix in Hmp. apply not_eq_sym, Z.eqb_neq. exact Hmp. }
           apply (Hdisj (Branch p1 b1 l1 r1) (Leaf k2 v2)); try constructor; try assumption; simpl; lia.
    + inversion Hw2 as [|? Hne2]; subst.
      inversion Hne2 as [|? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:Ef.
      * split; [exact Hw1 |]. intro k. rewrite <- (Hfeq _ _ Ef k).
        destruct (pt_find k (Branch p1 b1 l1 r1)); [right; auto | reflexivity].
      * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
        -- apply andb_true_iff in Hsame. destruct Hsame as [Eb Ep].
           apply Z.eqb_eq in Eb. apply Z.eqb_eq in Ep. subst b2 p2.
           destruct (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2)) as [Hwl' Hfl'].
           destruct (IHr1 r2 (wf_some r1 Hwfr1) (wf_some r2 Hwfr2)) as [Hwr' Hfr'].
           eapply (Hmkbr p1 b1 _ _ (Branch p1 b1 l1 r1) (Branch p1 b1 l2 r2) l1 r1 l2 r2);
             try assumption.
           ++ intros k c Hf. specialize (Hfl' k).
              destruct (pt_find k l1) as [v1'|] eqn:E1; destruct (pt_find k l2) as [v2'|] eqn:E2.
              ** eapply wf_ne_find_l; [exact Hne1 | exact E1].
              ** eapply wf_ne_find_l; [exact Hne1 | exact E1].
              ** eapply wf_ne_find_l; [exact Hne2 | exact E2].
              ** rewrite Hfl' in Hf; discriminate.
           ++ intros k c Hf. specialize (Hfr' k).
              destruct (pt_find k r1) as [v1'|] eqn:E1; destruct (pt_find k r2) as [v2'|] eqn:E2.
              ** eapply wf_ne_find_r; [exact Hne1 | exact E1].
              ** eapply wf_ne_find_r; [exact Hne1 | exact E1].
              ** eapply wf_ne_find_r; [exact Hne2 | exact E2].
              ** rewrite Hfr' in Hf; discriminate.
           ++ intros k Ek. unfold pt_find. simpl. rewrite Ek. split; reflexivity.
           ++ intros k Ek. unfold pt_find. simpl. rewrite Ek. split; reflexivity.
        -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
           ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21]. apply Z.ltb_lt in Hlt.
              destruct (Z.testbit p2 b1) eqn:Hbit2.
              ** destruct (Hleft l1 (wf_some l1 Hwfl1)) as [Hwl' Hfl'].
                 destruct (IHr1 (Branch p2 b2 l2 r2) (wf_some r1 Hwfr1) Hw2) as [Hwr' Hfr'].
                 eapply (Hmkbr p1 b1 (on_left l1) _ (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                           l1 r1 Empty (Branch p2 b2 l2 r2)); try assumption.
                 --- intros k c Hf. rewrite Hfl' in Hf. destruct (pt_find k l1) as [v|] eqn:Ev; [| discriminate].
                     eapply wf_ne_find_l; eauto.
                 --- intros k c Hf. specialize (Hfr' k).
                     destruct (pt_find k r1) as [v1'|] eqn:E1; destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2'|] eqn:E2;
                       try solve [eapply wf_ne_find_r; eauto].
                     +++ pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2' E2).
                         simpl in *. rewrite Hbit2 in *. exact H.
                     +++ rewrite Hfr' in Hf; discriminate.
                 --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity |].
                     destruct (pt_find k (Branch p2 b2 l2 r2)) as [v|] eqn:Ev; [| reflexivity].
                     pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v Ev) as [_ Bit].
                     simpl in Bit. congruence.
                 --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
                 --- intro k. rewrite Hfl'. destruct (pt_find k l1); reflexivity.
              ** destruct (IHl1 (Branch p2 b2 l2 r2) (wf_some l1 Hwfl1) Hw2) as [Hwl' Hfl'].
                 destruct (Hleft r1 (wf_some r1 Hwfr1)) as [Hwr' Hfr'].
                 eapply (Hmkbr p1 b1 _ (on_left r1) (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                           l1 r1 (Branch p2 b2 l2 r2) Empty); try assumption.
                 --- intros k c Hf. specialize (Hfl' k).
                     destruct (pt_find k l1) as [v1'|] eqn:E1; destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2'|] eqn:E2;
                       try solve [eapply wf_ne_find_l; eauto].
                     +++ pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2' E2).
                         simpl in *. rewrite Hbit2 in *. exact H.
                     +++ rewrite Hfl' in Hf; discriminate.
                 --- intros k c Hf. rewrite Hfr' in Hf. destruct (pt_find k r1) as [v|] eqn:Ev; [| discriminate].
                     eapply wf_ne_find_r; eauto.
                 --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity | reflexivity].
                 --- intros k Ek. split; [unfold pt_find; simpl; rewrite Ek; reflexivity |].
                     destruct (pt_find k (Branch p2 b2 l2 r2)) as [v|] eqn:Ev; [| reflexivity].
                     pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v Ev) as [_ Bit].
                     simpl in Bit. congruence.
                 --- intro k. rewrite Hfr'. destruct (pt_find k r1); reflexivity.
           ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
              ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12]. apply Z.ltb_lt in Hlt.
                 destruct (Z.testbit p1 b2) eqn:Hbit1.
                 --- destruct (Hright l2 (wf_some l2 Hwfl2)) as [Hwl' Hfl'].
                     destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwr' Hfr'].
                     eapply (Hmkbr p2 b2 (on_right l2)
                               (pt_generic_merge_hc intern (fun a b => if fast_eq a b then Some a else None)
                                  on_left on_right decide_both (Branch p1 b1 l1 r1) r2)
                               (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                               Empty (Branch p1 b1 l1 r1) l2 r2); try assumption.
                     +++ intros k c Hf. rewrite Hfl' in Hf. destruct (pt_find k l2) as [v|] eqn:Ev; [| discriminate].
                         eapply wf_ne_find_l; eauto.
                     +++ intros k c Hf. specialize (Hfr' k).
                         destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1'|] eqn:E1; destruct (pt_find k r2) as [v2'|] eqn:E2;
                           try solve [eapply wf_ne_find_r; eauto].
                         *** pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1' E1).
                             simpl in *. rewrite Hbit1 in *. exact H.
                         *** rewrite Hfr' in Hf; discriminate.
                     +++ intros k Ek. split; [| unfold pt_find; simpl; rewrite Ek; reflexivity].
                         destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|] eqn:Ev; [| reflexivity].
                         pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v Ev) as [_ Bit].
                         simpl in Bit. congruence.
                     +++ intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
                     +++ intro k. rewrite Hfl'. destruct (pt_find k l2); reflexivity.
                 --- destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwl' Hfl'].
                     destruct (Hright r2 (wf_some r2 Hwfr2)) as [Hwr' Hfr'].
                     eapply (Hmkbr p2 b2
                               (pt_generic_merge_hc intern (fun a b => if fast_eq a b then Some a else None)
                                  on_left on_right decide_both (Branch p1 b1 l1 r1) l2)
                               (on_right r2) (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)
                               (Branch p1 b1 l1 r1) Empty l2 r2); try assumption.
                     +++ intros k c Hf. specialize (Hfl' k).
                         destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1'|] eqn:E1; destruct (pt_find k l2) as [v2'|] eqn:E2;
                           try solve [eapply wf_ne_find_l; eauto].
                         *** pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1' E1).
                             simpl in *. rewrite Hbit1 in *. exact H.
                         *** rewrite Hfl' in Hf; discriminate.
                     +++ intros k c Hf. rewrite Hfr' in Hf. destruct (pt_find k r2) as [v|] eqn:Ev; [| discriminate].
                         eapply wf_ne_find_r; eauto.
                     +++ intros k Ek. split; [reflexivity | unfold pt_find; simpl; rewrite Ek; reflexivity].
                     +++ intros k Ek. split; [| unfold pt_find; simpl; rewrite Ek; reflexivity].
                         destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|] eqn:Ev; [| reflexivity].
                         pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v Ev) as [_ Bit].
                         simpl in Bit. congruence.
                     +++ intro k. rewrite Hfr'. destruct (pt_find k r2); reflexivity.
              ** assert (Hdisj_bb : p1 <> p2 /\ b1 < branch_bit p1 p2 /\ b2 < branch_bit p1 p2).
                 { destruct (Z.lt_trichotomy b1 b2) as [Hlt|[Heq|Hgt]].
                   - assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                     rewrite Hltb in H2gt1. simpl in H2gt1.
                     assert (Hmne : mask_prefix p1 b2 <> mask_prefix p2 b2)
                       by (rewrite Hmp2; unfold match_prefix in H2gt1; apply Z.eqb_neq; exact H2gt1).
                     pose proof (branch_bit_gt_of_prefix_mismatch p1 p2 b2 Hp1 Hp2 Hb2 Hmne).
                     repeat split; [congruence | lia | assumption].
                   - subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame. apply Z.eqb_neq in Hsame.
                     assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1) by (rewrite Hmp1, Hmp2; exact Hsame).
                     pose proof (branch_bit_gt_of_prefix_mismatch p1 p2 b1 Hp1 Hp2 Hb1 Hmne).
                     repeat split; assumption.
                   - assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                     rewrite Hltb in H1gt2. simpl in H1gt2.
                     assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1).
                     { rewrite Hmp1. unfold match_prefix in H1gt2. intro E. apply Z.eqb_neq in H1gt2.
                       apply H1gt2. symmetry. exact E. }
                     pose proof (branch_bit_gt_of_prefix_mismatch p1 p2 b1 Hp1 Hp2 Hb1 Hmne).
                     repeat split; [congruence | assumption | lia]. }
                 destruct Hdisj_bb as [Hpneq [Hlt1 Hlt2]].
                 apply (Hdisj (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)); assumption.
Qed.

Definition merge_tracked_hc (hc : cm_hc) (t1 t2 : option pset) : option pset :=
  match t1, t2 with
  | Some s1, Some s2 => Some (ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) s1 s2)
  | _, _ => None
  end.

Lemma merge_tracked_hc_wf : forall hc t1 t2,
  cm_hc_spec hc ->
  (match t1 with None => True | Some s1 => wf_pset s1 end) ->
  (match t2 with None => True | Some s2 => wf_pset s2 end) ->
  match merge_tracked_hc hc t1 t2 with None => True | Some s => wf_pset s end.
Proof.
  intros hc [s1|] [s2|] [_ [_ [Hip [Hfp _]]]] H1 H2; simpl; try exact I.
  apply wf_ps_union_hc; assumption.
Qed.

Definition cm_combine_both_hc (hc : cm_hc) (comb_mem : base_id -> mem -> mem -> mem)
    (b : base_id) (e1 e2 : cm_entry) : option cm_entry :=
  if hc_fast_eq_entry hc e1 e2 then Some e1
  else
    let m' :=
      if hc_fast_eq_mem hc (fst e1) (fst e2) then fst e1
      else hc_intern_mem hc (comb_mem b (fst e1) (fst e2))
    in
    let r' := ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) (snd e1) (snd e2) in
    if tm_is_top m' && ps_is_empty r' then None
    else Some (hc_intern_entry hc (m', r')).

Definition cm_join_hc (hc : cm_hc) (c : cfg) (bo : bioracle)
    (st1 st2 : cm_state) : cm_state :=
  let map' :=
    pt_generic_merge_hc (hc_intern_map hc)
      (fun t1 t2 => if hc_fast_eq_map hc t1 t2 then Some t1 else None)
      (cm_topify_only_hc hc)
      (cm_topify_only_hc hc)
      (cm_combine_both_hc hc (fun _ m1 m2 => tm_join c bo m1 m2))
      (cm_map st1) (cm_map st2)
  in
  mk_cm_state map' (merge_tracked_hc hc (cm_tracked st1) (cm_tracked st2)).

Definition cm_join (c : cfg) (bo : bioracle) (st1 st2 : cm_state) : cm_state :=
  cm_join_hc cm_hc_id c bo st1 st2.

Definition cm_widen_hc (hc : cm_hc) (c : cfg) (bo : bioracle)
    (hints : base_id -> list Z) (st1 st2 : cm_state) : cm_state :=
  let map' :=
    pt_generic_merge_hc (hc_intern_map hc)
      (fun t1 t2 => if hc_fast_eq_map hc t1 t2 then Some t1 else None)
      (cm_topify_only_hc hc)
      (cm_topify_only_hc hc)
      (cm_combine_both_hc hc (fun b m1 m2 => tm_widen c bo (hints b) m1 m2))
      (cm_map st1) (cm_map st2)
  in
  mk_cm_state map' (merge_tracked_hc hc (cm_tracked st1) (cm_tracked st2)).

Definition cm_widen (c : cfg) (bo : bioracle) (hints : base_id -> list Z)
    (st1 st2 : cm_state) : cm_state :=
  cm_widen_hc cm_hc_id c bo hints st1 st2.

(** Verified narrow: keeps [m1] when non-top (or [m2] when [m1] is top), keeps
    single-sided subtrees in O(1), and unions referer sets across both
    operands (fixing the latent [narrow_drops_referers] invariant defect). *)
Definition cm_narrow_hc (hc : cm_hc) (st1 st2 : cm_state) : cm_state :=
  let map' :=
    pt_generic_merge_hc (hc_intern_map hc)
      (fun t1 t2 => if hc_fast_eq_map hc t1 t2 then Some t1 else None)
      (fun t => t)
      (fun t => t)
      (cm_combine_both_hc hc (fun _ m1 m2 => if tm_is_top m1 then m2 else m1))
      (cm_map st1) (cm_map st2)
  in
  mk_cm_state map' (merge_tracked_hc hc (cm_tracked st1) (cm_tracked st2)).

Definition cm_narrow (st1 st2 : cm_state) : cm_state :=
  cm_narrow_hc cm_hc_id st1 st2.

(** Shared proof helper for [cm_join_hc] and [cm_widen_hc]. *)
Lemma cm_topify_merge_props : forall hc comb_mem st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  let res := mk_cm_state
               (pt_generic_merge_hc (hc_intern_map hc)
                  (fun t1 t2 => if hc_fast_eq_map hc t1 t2 then Some t1 else None)
                  (cm_topify_only_hc hc)
                  (cm_topify_only_hc hc)
                  (cm_combine_both_hc hc comb_mem)
                  (cm_map st1) (cm_map st2))
               (merge_tracked_hc hc (cm_tracked st1) (cm_tracked st2)) in
  wf_cm_state res /\
  (forall b,
     (cm_find_mem res b = tm_top \/
      cm_find_mem res b = cm_find_mem st1 b /\ cm_find_mem st1 b = cm_find_mem st2 b \/
      cm_find_mem res b = comb_mem b (cm_find_mem st1 b) (cm_find_mem st2 b)) /\
     (forall x, (ps_mem x (cm_find_refs_set st1 b) = true \/ ps_mem x (cm_find_refs_set st2 b) = true) ->
                ps_mem x (cm_find_refs_set res b) = true)).
Proof.
  intros hc comb_mem st1 st2 Hhc Hwf1 Hwf2.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  destruct Hwf1 as [Hm1 [Hwr1 Htr1]].
  destruct Hwf2 as [Hm2 [Hwr2 Htr2]].
  destruct (pt_generic_merge_hc_weak_spec (hc_intern_map hc) (hc_fast_eq_map hc)
              (cm_topify_only_hc hc) (cm_topify_only_hc hc)
              (fun _ e => cm_topify_entry_hc hc e) (fun _ e => cm_topify_entry_hc hc e)
              (cm_combine_both_hc hc comb_mem)
              Him Hfm
              (fun t Ht => cm_topify_only_hc_spec hc t Hhc' Ht)
              (fun t Ht => cm_topify_only_hc_spec hc t Hhc' Ht)
              (cm_map st1) (cm_map st2) Hm1 Hm2) as [Hmr Hfr].
  simpl. split.
  - repeat split; [exact Hmr | | apply merge_tracked_hc_wf; assumption].
    intros b m r Hf. cbn [cm_map] in Hf. specialize (Hfr b).
    destruct (pt_find b (cm_map st1)) as [[m1 r1]|] eqn:E1;
    destruct (pt_find b (cm_map st2)) as [[m2 r2]|] eqn:E2.
    + destruct Hfr as [Hdb|[Heq Hs]].
      * rewrite Hdb in Hf. unfold cm_combine_both_hc in Hf.
        destruct (hc_fast_eq_entry hc (m1, r1) (m2, r2)); [inversion Hf; subst; eapply Hwr1; exact E1 |].
        simpl in Hf.
        set (m' := if hc_fast_eq_mem hc m1 m2 then m1 else hc_intern_mem hc (comb_mem b m1 m2)) in Hf.
        set (r' := ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) r1 r2) in Hf.
        destruct (tm_is_top m' && ps_is_empty r'); [discriminate |].
        rewrite Hie in Hf. inversion Hf; subst.
        apply wf_ps_union_hc; [exact Hip | exact Hfp | eapply Hwr1; exact E1 | eapply Hwr2; exact E2].
      * rewrite Hs in Hf. inversion Hf; subst. eapply Hwr1; exact E1.
    + rewrite Hfr in Hf. unfold cm_topify_entry_hc in Hf. simpl in Hf.
      destruct (ps_is_empty r1); [discriminate |].
      destruct (tm_is_top m1); [inversion Hf; subst; eapply Hwr1; exact E1 |].
      rewrite Hie, Hime in Hf. inversion Hf; subst. eapply Hwr1; exact E1.
    + rewrite Hfr in Hf. unfold cm_topify_entry_hc in Hf. simpl in Hf.
      destruct (ps_is_empty r2); [discriminate |].
      destruct (tm_is_top m2); [inversion Hf; subst; eapply Hwr2; exact E2 |].
      rewrite Hie, Hime in Hf. inversion Hf; subst. eapply Hwr2; exact E2.
    + rewrite Hfr in Hf. discriminate.
  - intro b. specialize (Hfr b).
    unfold cm_find_mem, cm_find_refs_set, cm_find_entry. cbn [cm_map].
    destruct (pt_find b (cm_map st1)) as [[m1 r1]|] eqn:E1;
    destruct (pt_find b (cm_map st2)) as [[m2 r2]|] eqn:E2.
    + destruct Hfr as [Hdb|[Heq Hs]].
      * rewrite Hdb. unfold cm_combine_both_hc.
        destruct (hc_fast_eq_entry hc (m1, r1) (m2, r2)) eqn:Eeq.
        -- apply Hfe in Eeq. inversion Eeq; subst.
           split; [right; left; auto | intros x [Hx|Hx]; exact Hx].
        -- simpl. set (m' := if hc_fast_eq_mem hc m1 m2 then m1 else hc_intern_mem hc (comb_mem b m1 m2)).
           set (r' := ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) r1 r2).
           assert (Hrmem : forall x, ps_mem x r' = orb (ps_mem x r1) (ps_mem x r2)).
           { intro x. apply ps_mem_union_hc; [exact Hip | exact Hfp | eapply Hwr1; exact E1 | eapply Hwr2; exact E2]. }
           assert (Hm' : (m' = m1 /\ m1 = m2) \/ m' = comb_mem b m1 m2).
           { unfold m'. destruct (hc_fast_eq_mem hc m1 m2) eqn:Em;
               [left; split; [reflexivity | apply Hfme; exact Em] | right; exact (Hime _)]. }
           destruct (tm_is_top m' && ps_is_empty r') eqn:Edrop.
           ++ apply andb_true_iff in Edrop. destruct Edrop as [Ht He].
              split; [left; reflexivity |].
              intros x Hx. rewrite <- (ps_is_empty_eq r' He). rewrite Hrmem.
              destruct Hx as [H1|H2]; [rewrite H1; reflexivity | rewrite H2; apply orb_true_r].
           ++ rewrite Hie. simpl. split; [destruct Hm' as [[-> E]| ->]; [right; left; auto | right; right; reflexivity] |].
              intros x Hx. rewrite Hrmem. destruct Hx as [H1|H2]; [rewrite H1; reflexivity | rewrite H2; apply orb_true_r].
      * rewrite Hs. inversion Heq; subst.
        split; [right; left; auto | intros x [Hx|Hx]; exact Hx].
    + rewrite Hfr. unfold cm_topify_entry_hc. simpl.
      destruct (ps_is_empty r1) eqn:Eemp.
      * split; [left; reflexivity |].
        intros x [H1|H2]; [rewrite (ps_is_empty_eq r1 Eemp) in H1; discriminate | discriminate].
      * destruct (tm_is_top m1) eqn:Et.
        -- split; [left; apply tm_is_top_eq; exact Et | intros x [H1|H2]; [exact H1 | discriminate]].
        -- rewrite Hie, Hime. simpl.
           split; [left; reflexivity | intros x [H1|H2]; [exact H1 | discriminate]].
    + rewrite Hfr. unfold cm_topify_entry_hc. simpl.
      destruct (ps_is_empty r2) eqn:Eemp.
      * split; [left; reflexivity |].
        intros x [H1|H2]; [discriminate | rewrite (ps_is_empty_eq r2 Eemp) in H2; discriminate].
      * destruct (tm_is_top m2) eqn:Et.
        -- split; [left; apply tm_is_top_eq; exact Et | intros x [H1|H2]; [discriminate | exact H2]].
        -- rewrite Hie, Hime. simpl.
           split; [left; reflexivity | intros x [H1|H2]; [discriminate | exact H2]].
    + rewrite Hfr. simpl. split; [left; reflexivity | intros x [H1|H2]; discriminate].
Qed.

Theorem cm_join_hc_wf : forall hc c bo st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  wf_cm_state (cm_join_hc hc c bo st1 st2).
Proof. intros hc c bo st1 st2 Hhc H1 H2. exact (proj1 (cm_topify_merge_props hc _ st1 st2 Hhc H1 H2)). Qed.

Theorem cm_widen_hc_wf : forall hc c bo hints st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  wf_cm_state (cm_widen_hc hc c bo hints st1 st2).
Proof. intros hc c bo hints st1 st2 Hhc H1 H2. exact (proj1 (cm_topify_merge_props hc _ st1 st2 Hhc H1 H2)). Qed.

Theorem cm_join_hc_ref_inv : forall hc c bo st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  ref_inv st1 -> ref_inv st2 ->
  ref_inv (cm_join_hc hc c bo st1 st2).
Proof.
  intros hc c bo st1 st2 Hhc Hw1 Hw2 Hi1 Hi2 b x Hx. unfold cm_join_hc in *.
  destruct (proj2 (cm_topify_merge_props hc (fun _ m1 m2 => tm_join c bo m1 m2) st1 st2 Hhc Hw1 Hw2) b)
    as [Hm _].
  destruct (proj2 (cm_topify_merge_props hc (fun _ m1 m2 => tm_join c bo m1 m2) st1 st2 Hhc Hw1 Hw2) x)
    as [_ Hr].
  apply Hr. destruct Hm as [Ht|[[Heq _]|Hj]].
  - rewrite Ht in Hx. simpl in Hx. contradiction.
  - rewrite Heq in Hx. left. apply Hi1. exact Hx.
  - rewrite Hj in Hx. destruct (mem_vars_tm_join_subset c bo _ _ x Hx) as [H1|H2];
      [left; apply Hi1; exact H1 | right; apply Hi2; exact H2].
Qed.

Theorem cm_join_ref_inv : forall c bo st1 st2,
  wf_cm_state st1 -> wf_cm_state st2 -> ref_inv st1 -> ref_inv st2 ->
  ref_inv (cm_join c bo st1 st2).
Proof. intros. apply cm_join_hc_ref_inv; [apply cm_hc_id_spec | ..]; assumption. Qed.

Theorem cm_widen_hc_ref_inv : forall hc c bo hints st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  ref_inv st1 -> ref_inv st2 ->
  ref_inv (cm_widen_hc hc c bo hints st1 st2).
Proof.
  intros hc c bo hints st1 st2 Hhc Hw1 Hw2 Hi1 Hi2 b x Hx. unfold cm_widen_hc in *.
  destruct (proj2 (cm_topify_merge_props hc (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2) st1 st2 Hhc Hw1 Hw2) b)
    as [Hm _].
  destruct (proj2 (cm_topify_merge_props hc (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2) st1 st2 Hhc Hw1 Hw2) x)
    as [_ Hr].
  apply Hr. destruct Hm as [Ht|[[Heq _]|Hw]].
  - rewrite Ht in Hx. simpl in Hx. contradiction.
  - rewrite Heq in Hx. left. apply Hi1. exact Hx.
  - rewrite Hw in Hx. destruct (mem_vars_tm_widen_subset c bo (hints b) _ _ x Hx) as [H1|H2];
      [left; apply Hi1; exact H1 | right; apply Hi2; exact H2].
Qed.

Theorem cm_widen_ref_inv : forall c bo hints st1 st2,
  wf_cm_state st1 -> wf_cm_state st2 -> ref_inv st1 -> ref_inv st2 ->
  ref_inv (cm_widen c bo hints st1 st2).
Proof. intros. apply cm_widen_hc_ref_inv; [apply cm_hc_id_spec | ..]; assumption. Qed.

Theorem cm_join_hc_sound_l : forall hc e c bo st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SLeft) e ->
  gamma_cm e st1 cs ->
  gamma_cm e (cm_join_hc hc c bo st1 st2) cs.
Proof.
  intros hc e c bo st1 st2 cs Hhc Hw1 Hw2 Ho Hg b. unfold cm_join_hc.
  destruct (proj2 (cm_topify_merge_props hc (fun _ m1 m2 => tm_join c bo m1 m2) st1 st2 Hhc Hw1 Hw2) b)
    as [Hm _].
  destruct Hm as [Ht|[[Heq _]|Hj]].
  - rewrite Ht. apply tm_top_sound.
  - rewrite Heq. apply Hg.
  - rewrite Hj. eapply tm_join_sound_l; [exact Ho | apply Hg].
Qed.

Theorem cm_join_sound_l : forall e c bo st1 st2 cs,
  wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SLeft) e ->
  gamma_cm e st1 cs ->
  gamma_cm e (cm_join c bo st1 st2) cs.
Proof. intros. eapply cm_join_hc_sound_l; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Theorem cm_join_hc_sound_r : forall hc e c bo st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SRight) e ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_join_hc hc c bo st1 st2) cs.
Proof.
  intros hc e c bo st1 st2 cs Hhc Hw1 Hw2 Ho Hg b. unfold cm_join_hc.
  destruct (proj2 (cm_topify_merge_props hc (fun _ m1 m2 => tm_join c bo m1 m2) st1 st2 Hhc Hw1 Hw2) b)
    as [Hm _].
  destruct Hm as [Ht|[[Heq E12]|Hj]].
  - rewrite Ht. apply tm_top_sound.
  - rewrite Heq, E12. apply Hg.
  - rewrite Hj. eapply tm_join_sound_r; [exact Ho | apply Hg].
Qed.

Theorem cm_join_sound_r : forall e c bo st1 st2 cs,
  wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SRight) e ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_join c bo st1 st2) cs.
Proof. intros. eapply cm_join_hc_sound_r; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Theorem cm_widen_hc_sound_l : forall hc e c bo hints st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SLeft) e ->
  gamma_cm e st1 cs ->
  gamma_cm e (cm_widen_hc hc c bo hints st1 st2) cs.
Proof.
  intros hc e c bo hints st1 st2 cs Hhc Hw1 Hw2 Ho Hg b. unfold cm_widen_hc.
  destruct (proj2 (cm_topify_merge_props hc (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2) st1 st2 Hhc Hw1 Hw2) b)
    as [Hm _].
  destruct Hm as [Ht|[[Heq _]|Hw]].
  - rewrite Ht. apply tm_top_sound.
  - rewrite Heq. apply Hg.
  - rewrite Hw. eapply tm_widen_sound_l; [exact Ho | apply Hg].
Qed.

Theorem cm_widen_sound_l : forall e c bo hints st1 st2 cs,
  wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SLeft) e ->
  gamma_cm e st1 cs ->
  gamma_cm e (cm_widen c bo hints st1 st2) cs.
Proof. intros. eapply cm_widen_hc_sound_l; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Theorem cm_widen_hc_sound_r : forall hc e c bo hints st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SRight) e ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_widen_hc hc c bo hints st1 st2) cs.
Proof.
  intros hc e c bo hints st1 st2 cs Hhc Hw1 Hw2 Ho Hg b. unfold cm_widen_hc.
  destruct (proj2 (cm_topify_merge_props hc (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2) st1 st2 Hhc Hw1 Hw2) b)
    as [Hm _].
  destruct Hm as [Ht|[[Heq E12]|Hw]].
  - rewrite Ht. apply tm_top_sound.
  - rewrite Heq, E12. apply Hg.
  - rewrite Hw. eapply tm_widen_sound_r; [exact Ho | apply Hg].
Qed.

Theorem cm_widen_sound_r : forall e c bo hints st1 st2 cs,
  wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SRight) e ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_widen c bo hints st1 st2) cs.
Proof. intros. eapply cm_widen_hc_sound_r; [apply cm_hc_id_spec | ..]; eassumption. Qed.

Lemma pt_id_merge_side : forall {V : Type} (t : ptree V),
  wf_ptree t ->
  wf_ptree t /\ forall k, pt_find k t = match pt_find k t with Some v => Some v | None => None end.
Proof. intros V t H. split; [exact H | intro k; destruct (pt_find k t); reflexivity]. Qed.

(** Proof helper for [cm_narrow_hc]. *)
Lemma cm_narrow_hc_props : forall hc st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  wf_cm_state (cm_narrow_hc hc st1 st2) /\
  (forall b,
     (cm_find_mem (cm_narrow_hc hc st1 st2) b = cm_find_mem st1 b \/
      cm_find_mem (cm_narrow_hc hc st1 st2) b = cm_find_mem st2 b) /\
     (forall x, (ps_mem x (cm_find_refs_set st1 b) = true \/ ps_mem x (cm_find_refs_set st2 b) = true) ->
                ps_mem x (cm_find_refs_set (cm_narrow_hc hc st1 st2) b) = true)).
Proof.
  intros hc st1 st2 Hhc Hwf1 Hwf2.
  destruct Hhc as [Him [Hfm [Hip [Hfp [Hime [Hfme [Hie Hfe]]]]]]].
  assert (Hhc' : cm_hc_spec hc) by (repeat split; assumption).
  destruct Hwf1 as [Hm1 [Hwr1 Htr1]].
  destruct Hwf2 as [Hm2 [Hwr2 Htr2]].
  unfold cm_narrow_hc.
  destruct (pt_generic_merge_hc_weak_spec (hc_intern_map hc) (hc_fast_eq_map hc)
              (fun t => t) (fun t => t) (fun _ e => Some e) (fun _ e => Some e)
              (cm_combine_both_hc hc (fun _ m1 m2 => if tm_is_top m1 then m2 else m1))
              Him Hfm
              (@pt_id_merge_side cm_entry)
              (@pt_id_merge_side cm_entry)
              (cm_map st1) (cm_map st2) Hm1 Hm2) as [Hmr Hfr].
  simpl. split.
  - repeat split; [exact Hmr | | apply merge_tracked_hc_wf; assumption].
    intros b m r Hf. cbn [cm_map] in Hf. specialize (Hfr b).
    destruct (pt_find b (cm_map st1)) as [[m1 r1]|] eqn:E1;
    destruct (pt_find b (cm_map st2)) as [[m2 r2]|] eqn:E2.
    + destruct Hfr as [Hdb|[Heq Hs]].
      * rewrite Hdb in Hf. unfold cm_combine_both_hc in Hf.
        destruct (hc_fast_eq_entry hc (m1, r1) (m2, r2)); [inversion Hf; subst; eapply Hwr1; exact E1 |].
        simpl in Hf.
        set (m' := if hc_fast_eq_mem hc m1 m2 then m1 else hc_intern_mem hc (if tm_is_top m1 then m2 else m1)) in Hf.
        set (r' := ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) r1 r2) in Hf.
        destruct (tm_is_top m' && ps_is_empty r'); [discriminate |].
        rewrite Hie in Hf. inversion Hf; subst.
        apply wf_ps_union_hc; [exact Hip | exact Hfp | eapply Hwr1; exact E1 | eapply Hwr2; exact E2].
      * rewrite Hs in Hf. inversion Hf; subst. eapply Hwr1; exact E1.
    + rewrite Hfr in Hf. inversion Hf; subst. eapply Hwr1; exact E1.
    + rewrite Hfr in Hf. inversion Hf; subst. eapply Hwr2; exact E2.
    + rewrite Hfr in Hf. discriminate.
  - intro b. specialize (Hfr b).
    unfold cm_find_mem, cm_find_refs_set, cm_find_entry. cbn [cm_map].
    destruct (pt_find b (cm_map st1)) as [[m1 r1]|] eqn:E1;
    destruct (pt_find b (cm_map st2)) as [[m2 r2]|] eqn:E2.
    + destruct Hfr as [Hdb|[Heq Hs]].
      * rewrite Hdb. unfold cm_combine_both_hc.
        destruct (hc_fast_eq_entry hc (m1, r1) (m2, r2)) eqn:Eeq.
        -- apply Hfe in Eeq. inversion Eeq; subst.
           split; [left; reflexivity | intros x [Hx|Hx]; exact Hx].
        -- simpl.
           set (m' := if hc_fast_eq_mem hc m1 m2 then m1 else hc_intern_mem hc (if tm_is_top m1 then m2 else m1)).
           set (r' := ps_union_hc (hc_intern_ps hc) (hc_fast_eq_ps hc) r1 r2).
           assert (Hrmem : forall x, ps_mem x r' = orb (ps_mem x r1) (ps_mem x r2)).
           { intro x. apply ps_mem_union_hc; [exact Hip | exact Hfp | eapply Hwr1; exact E1 | eapply Hwr2; exact E2]. }
           assert (Hm' : m' = m1 \/ m' = m2).
           { unfold m'. destruct (hc_fast_eq_mem hc m1 m2); [left; reflexivity |].
             rewrite Hime. destruct (tm_is_top m1); [right | left]; reflexivity. }
           destruct (tm_is_top m' && ps_is_empty r') eqn:Edrop.
           ++ apply andb_true_iff in Edrop. destruct Edrop as [Ht He].
              split.
              ** destruct Hm' as [->| ->]; [left | right]; symmetry; apply tm_is_top_eq; exact Ht.
              ** intros x Hx. rewrite <- (ps_is_empty_eq r' He). rewrite Hrmem.
                 destruct Hx as [H1|H2]; [rewrite H1; reflexivity | rewrite H2; apply orb_true_r].
           ++ rewrite Hie. simpl. split; [exact Hm' |].
              intros x Hx. rewrite Hrmem. destruct Hx as [H1|H2]; [rewrite H1; reflexivity | rewrite H2; apply orb_true_r].
      * rewrite Hs. inversion Heq; subst.
        split; [left; reflexivity | intros x [Hx|Hx]; exact Hx].
    + rewrite Hfr. simpl. split; [left; reflexivity | intros x [H1|H2]; [exact H1 | discriminate]].
    + rewrite Hfr. simpl. split; [right; reflexivity | intros x [H1|H2]; [discriminate | exact H2]].
    + rewrite Hfr. simpl. split; [left; reflexivity | intros x [H1|H2]; discriminate].
Qed.

Theorem cm_narrow_hc_wf : forall hc st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  wf_cm_state (cm_narrow_hc hc st1 st2).
Proof. intros hc st1 st2 Hhc H1 H2. exact (proj1 (cm_narrow_hc_props hc st1 st2 Hhc H1 H2)). Qed.

Theorem cm_narrow_hc_ref_inv : forall hc st1 st2,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  ref_inv st1 -> ref_inv st2 ->
  ref_inv (cm_narrow_hc hc st1 st2).
Proof.
  intros hc st1 st2 Hhc Hw1 Hw2 Hi1 Hi2 b x Hx.
  destruct (proj2 (cm_narrow_hc_props hc st1 st2 Hhc Hw1 Hw2) b) as [Hm _].
  destruct (proj2 (cm_narrow_hc_props hc st1 st2 Hhc Hw1 Hw2) x) as [_ Hr].
  apply Hr. destruct Hm as [H1|H2]; [rewrite H1 in Hx; left; apply Hi1; exact Hx
                                     | rewrite H2 in Hx; right; apply Hi2; exact Hx].
Qed.

Theorem cm_narrow_ref_inv : forall st1 st2,
  wf_cm_state st1 -> wf_cm_state st2 -> ref_inv st1 -> ref_inv st2 ->
  ref_inv (cm_narrow st1 st2).
Proof. intros. apply cm_narrow_hc_ref_inv; [apply cm_hc_id_spec | ..]; assumption. Qed.

Theorem cm_narrow_hc_sound : forall hc e st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  gamma_cm e st1 cs ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_narrow_hc hc st1 st2) cs.
Proof.
  intros hc e st1 st2 cs Hhc Hw1 Hw2 Hg1 Hg2 b.
  destruct (proj2 (cm_narrow_hc_props hc st1 st2 Hhc Hw1 Hw2) b) as [Hm _].
  destruct Hm as [H1|H2]; [rewrite H1; apply Hg1 | rewrite H2; apply Hg2].
Qed.

Theorem cm_narrow_sound : forall e st1 st2 cs,
  wf_cm_state st1 -> wf_cm_state st2 ->
  gamma_cm e st1 cs ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_narrow st1 st2) cs.
Proof. intros. eapply cm_narrow_hc_sound; [apply cm_hc_id_spec | ..]; eassumption. Qed.

(** ------------------------------------------------------------------------- *)
(** 9. Verified memexec call replay ([cm_overwrite_ps_hc] / [cm_overwrite])   *)
(** ------------------------------------------------------------------------- *)

Definition cm_overwrite_ps_hc (hc : cm_hc) (c : cfg) (mods : pset)
    (on_st by_st : cm_state) : cm_state :=
  let invalidated :=
    ps_fold (fun b s => cm_update_var_references_hc hc c o_top b None s) mods on_st
  in
  let installed :=
    ps_fold (fun b s => cm_write_base_hc hc s b (cm_find_mem by_st b)) mods invalidated
  in
  mk_cm_state (cm_map installed) (merge_tracked_hc hc (cm_tracked on_st) (cm_tracked by_st)).

Definition cm_overwrite_sound_op_hc (hc : cm_hc) (c : cfg) (modified : list base_id)
    (on_st by_st : cm_state) : cm_state :=
  cm_overwrite_ps_hc hc c (ps_of_list_hc (hc_intern_ps hc) modified) on_st by_st.

Definition cm_overwrite_sound_op (c : cfg) (modified : list base_id)
    (on_st by_st : cm_state) : cm_state :=
  cm_overwrite_sound_op_hc cm_hc_id c modified on_st by_st.

Theorem cm_overwrite_ps_hc_wf : forall hc c mods on_st by_st,
  cm_hc_spec hc -> wf_cm_state on_st -> wf_cm_state by_st ->
  wf_cm_state (cm_overwrite_ps_hc hc c mods on_st by_st).
Proof.
  intros hc c mods on_st by_st Hhc Hw1 Hw2. unfold cm_overwrite_ps_hc.
  rewrite !ps_fold_elements.
  assert (Hinv_wf : forall l s, wf_cm_state s ->
            wf_cm_state (fold_left (fun s0 b => cm_update_var_references_hc hc c o_top b None s0) l s)).
  { induction l as [|b q IH]; intros s Hs; simpl; [exact Hs |].
    apply IH, cm_update_var_references_hc_wf; assumption. }
  assert (Hinst_wf : forall l s, wf_cm_state s ->
            wf_cm_state (fold_left (fun s0 b => cm_write_base_hc hc s0 b (cm_find_mem by_st b)) l s)).
  { induction l as [|b q IH]; intros s Hs; simpl; [exact Hs |].
    apply IH, cm_write_base_hc_wf; assumption. }
  specialize (Hinst_wf (ps_elements mods) _ (Hinv_wf (ps_elements mods) on_st Hw1)).
  destruct Hinst_wf as [Hm [Hwr _]].
  repeat split; [exact Hm | exact Hwr |].
  apply merge_tracked_hc_wf; [exact Hhc | exact (proj2 (proj2 Hw1)) | exact (proj2 (proj2 Hw2))].
Qed.

Theorem cm_overwrite_sound_op_hc_wf : forall hc c modified on_st by_st,
  cm_hc_spec hc -> wf_cm_state on_st -> wf_cm_state by_st ->
  wf_cm_state (cm_overwrite_sound_op_hc hc c modified on_st by_st).
Proof. intros. apply cm_overwrite_ps_hc_wf; assumption. Qed.

Theorem cm_overwrite_ps_hc_ref_inv : forall hc c mods on_st by_st,
  cm_hc_spec hc -> wf_cm_state on_st -> ref_inv on_st ->
  ref_inv (cm_overwrite_ps_hc hc c mods on_st by_st).
Proof.
  intros hc c mods on_st by_st Hhc Hw1 Hinv. unfold cm_overwrite_ps_hc.
  rewrite !ps_fold_elements.
  assert (Hinv1 : forall l s, wf_cm_state s -> ref_inv s ->
            wf_cm_state (fold_left (fun s0 b => cm_update_var_references_hc hc c o_top b None s0) l s) /\
            ref_inv (fold_left (fun s0 b => cm_update_var_references_hc hc c o_top b None s0) l s)).
  { induction l as [|b q IH]; intros s Hws His; simpl; [split; assumption |].
    apply IH; [apply cm_update_var_references_hc_wf | apply cm_update_var_references_hc_ref_inv]; assumption. }
  assert (Hinst : forall l s, wf_cm_state s -> ref_inv s ->
            ref_inv (fold_left (fun s0 b => cm_write_base_hc hc s0 b (cm_find_mem by_st b)) l s)).
  { induction l as [|b q IH]; intros s Hws His; simpl; [exact His |].
    apply IH; [apply cm_write_base_hc_wf | apply cm_write_base_hc_ref_inv]; assumption. }
  destruct (Hinv1 (ps_elements mods) on_st Hw1 Hinv) as [Hw_mid Hi_mid].
  exact (Hinst (ps_elements mods) _ Hw_mid Hi_mid).
Qed.

Theorem cm_overwrite_sound_op_hc_ref_inv : forall hc c modified on_st by_st,
  cm_hc_spec hc -> wf_cm_state on_st -> ref_inv on_st ->
  ref_inv (cm_overwrite_sound_op_hc hc c modified on_st by_st).
Proof. intros. apply cm_overwrite_ps_hc_ref_inv; assumption. Qed.

Theorem cm_overwrite_sound_op_ref_inv : forall c modified on_st by_st,
  wf_cm_state on_st -> ref_inv on_st ->
  ref_inv (cm_overwrite_sound_op c modified on_st by_st).
Proof. intros. apply cm_overwrite_sound_op_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Lemma cm_invalidate_list_top_hc_sound : forall hc c l e e' st cs,
  cm_hc_spec hc -> wf_cm_state st ->
  (forall y, ~ In y l -> e' y = e y) ->
  ref_inv st ->
  gamma_cm e st cs ->
  gamma_cm e' (fold_left (fun s b => cm_update_var_references_hc hc c o_top b None s) l st) cs.
Proof.
  intros hc c l. induction l as [|x q IH]; intros e e' st cs Hhc Hwf Hother Hinv Hg; simpl.
  - intros b. eapply mem_vars_sound; [| apply Hg].
    intros y _. apply Hother. intros [].
  - set (e_mid := fun y => if Z.eqb y x then e' x else e y).
    assert (Henv : env_incr e e_mid x None).
    { split; [| exact I]. intros y Hne. unfold e_mid.
      destruct (Z.eqb_spec y x); [contradiction | reflexivity]. }
    eapply IH with (e := e_mid).
    + exact Hhc.
    + apply cm_update_var_references_hc_wf; assumption.
    + intros y Hny. unfold e_mid. destruct (Z.eqb_spec y x) as [Heq|Hne]; [subst; reflexivity |].
      apply Hother. intros [H1|H2]; [apply Hne; symmetry; exact H1 | contradiction].
    + apply cm_update_var_references_hc_ref_inv; assumption.
    + eapply cm_update_var_references_hc_sound;
        [exact Hhc | exact Hwf | apply o_top_sound | exact Henv | exact Hinv | exact Hg].
Qed.

Lemma cm_install_list_hc_mem_in : forall hc l by_st s b,
  cm_hc_spec hc -> wf_cm_state s -> NoDup l -> In b l ->
  cm_find_mem (fold_left (fun s0 b0 => cm_write_base_hc hc s0 b0 (cm_find_mem by_st b0)) l s) b =
  cm_find_mem by_st b.
Proof.
  intros hc l. induction l as [|b0 q IH]; intros by_st s b Hhc Hwf Hnd Hin; simpl in *; [contradiction |].
  inversion Hnd as [|? ? Hnot Hndq]; subst.
  destruct Hin as [Heq|Htl].
  - subst b0.
    assert (Hstay : forall l' s', wf_cm_state s' -> ~ In b l' ->
      cm_find_mem (fold_left (fun s1 b1 => cm_write_base_hc hc s1 b1 (cm_find_mem by_st b1)) l' s') b =
      cm_find_mem s' b).
    { induction l' as [|b1 q' IHq]; intros s' Hws' Hn; simpl; [reflexivity |].
      rewrite IHq; [| apply cm_write_base_hc_wf; assumption | intros H; apply Hn; right; exact H].
      apply cm_write_base_hc_mem_neq; [exact Hhc | exact Hws' | intros E; apply Hn; left; symmetry; exact E]. }
    rewrite Hstay; [apply cm_write_base_hc_mem_eq; assumption | apply cm_write_base_hc_wf; assumption | exact Hnot].
  - apply IH; [exact Hhc | apply cm_write_base_hc_wf; assumption | exact Hndq | exact Htl].
Qed.

Lemma cm_install_list_hc_mem_not_in : forall hc l by_st s b,
  cm_hc_spec hc -> wf_cm_state s -> ~ In b l ->
  cm_find_mem (fold_left (fun s0 b0 => cm_write_base_hc hc s0 b0 (cm_find_mem by_st b0)) l s) b =
  cm_find_mem s b.
Proof.
  intros hc l. induction l as [|b0 q IH]; intros by_st s b Hhc Hwf Hnot; simpl in *; [reflexivity |].
  rewrite IH; [| exact Hhc | apply cm_write_base_hc_wf; assumption | intros H; apply Hnot; right; exact H].
  apply cm_write_base_hc_mem_neq; [exact Hhc | exact Hwf | intros E; apply Hnot; left; symmetry; exact E].
Qed.

Theorem cm_overwrite_ps_hc_sound : forall hc c mods on_st by_st e e' cs cs',
  cm_hc_spec hc -> wf_pset mods -> wf_cm_state on_st ->
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ps_mem y mods = false -> e' y = e y) ->
  (forall b, ps_mem b mods = false -> cs' b = cs b) ->
  (forall b, ps_mem b mods = true -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (cm_overwrite_ps_hc hc c mods on_st by_st) cs'.
Proof.
  intros hc c mods on_st by_st e e' cs cs' Hhc Hwm Hw1 Hinv Hon Heq Hcs Hby b.
  unfold cm_overwrite_ps_hc. rewrite !ps_fold_elements.
  set (l := ps_elements mods).
  set (inv_st := fold_left (fun s b0 => cm_update_var_references_hc hc c o_top b0 None s) l on_st).
  assert (Hwf_inv : wf_cm_state inv_st).
  { unfold inv_st.
    assert (Hgen : forall l0 s, wf_cm_state s ->
              wf_cm_state (fold_left (fun s0 b0 => cm_update_var_references_hc hc c o_top b0 None s0) l0 s)).
    { induction l0 as [|b0 q IH]; intros s Hws; simpl; [exact Hws |].
      apply IH, cm_update_var_references_hc_wf; assumption. }
    exact (Hgen l on_st Hw1). }
  change (gamma e' (cm_find_mem (fold_left (fun s b0 => cm_write_base_hc hc s b0 (cm_find_mem by_st b0)) l inv_st) b) (cs' b)).
  destruct (ps_mem b mods) eqn:Em.
  - assert (Hin : In b l) by (unfold l; apply ps_elements_In_iff; assumption).
    rewrite cm_install_list_hc_mem_in;
      [apply Hby; exact Em | exact Hhc | exact Hwf_inv | apply ps_elements_NoDup; exact Hwm | exact Hin].
  - assert (Hnot : ~ In b l).
    { intros Hin. unfold l in Hin. apply (ps_elements_In_iff mods b Hwm) in Hin. congruence. }
    rewrite cm_install_list_hc_mem_not_in; [| exact Hhc | exact Hwf_inv | exact Hnot].
    rewrite (Hcs b Em).
    eapply cm_invalidate_list_top_hc_sound with (e := e); [exact Hhc | exact Hw1 | | exact Hinv | exact Hon].
    intros y Hny. apply Heq. destruct (ps_mem y mods) eqn:Ey; [| reflexivity].
    exfalso. apply Hny. unfold l. apply ps_elements_In_iff; assumption.
Qed.

Theorem cm_overwrite_hc_sound : forall hc c modified on_st by_st e e' cs cs',
  cm_hc_spec hc -> wf_cm_state on_st ->
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (cm_overwrite_sound_op_hc hc c modified on_st by_st) cs'.
Proof.
  intros hc c modified on_st by_st e e' cs cs' Hhc Hw1 Hinv Hon Heq Hcs Hby.
  assert (Hip : forall s, hc_intern_ps hc s = s) by exact (proj1 (proj2 (proj2 Hhc))).
  unfold cm_overwrite_sound_op_hc.
  eapply cm_overwrite_ps_hc_sound;
    [exact Hhc | apply wf_ps_of_list_hc; exact Hip | exact Hw1 | exact Hinv | exact Hon | | |].
  - intros y Hy. apply Heq. intros Hin.
    pose proof (proj2 (ps_mem_of_list_hc (hc_intern_ps hc) modified y Hip) Hin). congruence.
  - intros b Hb. apply Hcs. intros Hin.
    pose proof (proj2 (ps_mem_of_list_hc (hc_intern_ps hc) modified b Hip) Hin). congruence.
  - intros b Hb. apply Hby. apply (ps_mem_of_list_hc (hc_intern_ps hc) modified b Hip). exact Hb.
Qed.

Theorem cm_overwrite_sound : forall c modified on_st by_st e e' cs cs',
  wf_cm_state on_st ->
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (cm_overwrite_sound_op c modified on_st by_st) cs'.
Proof. intros. eapply cm_overwrite_hc_sound; [apply cm_hc_id_spec | ..]; eassumption. Qed.
