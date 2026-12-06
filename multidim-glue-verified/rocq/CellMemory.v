From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation AbstractStructure
  TypedMemory.
From MultidimGlueVerified Require Import BoundExp CellLocation.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CellMemory: verified multi-base memory map with referer-set invariant,    *)
(** tracking scope, join/widen/narrow/is_included, and memexec overwrite.     *)
(**                                                                           *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/cell_memory.ml] ([Make_Generic_Memory]) *)
(** fixing:                                                                   *)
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
(** 2. Finite base-keyed maps and [cm_state]                                  *)
(** ------------------------------------------------------------------------- *)

Definition cm_entry : Type := (mem * list base_id)%type.

Fixpoint bmap_find {A : Type} (k : base_id) (m : list (base_id * A)) : option A :=
  match m with
  | [] => None
  | (k0, v) :: q => if Z.eqb k0 k then Some v else bmap_find k q
  end.

Definition bmap_remove {A : Type} (k : base_id) (m : list (base_id * A)) : list (base_id * A) :=
  filter (fun kv => negb (Z.eqb (fst kv) k)) m.

Definition bmap_put {A : Type} (k : base_id) (v : A) (m : list (base_id * A)) :
    list (base_id * A) :=
  (k, v) :: bmap_remove k m.

Definition bmap_keys {A : Type} (m : list (base_id * A)) : list base_id :=
  map fst m.

Lemma bmap_find_remove_neq : forall A (k k' : base_id) (m : list (base_id * A)),
  k' <> k -> bmap_find k' (bmap_remove k m) = bmap_find k' m.
Proof.
  intros A k k' m Hne. induction m as [|[k0 v0] q IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k0 k) as [Heq|Hneq]; simpl.
  - subst k0. destruct (Z.eqb_spec k k') as [Heq2|Hneq2]; [exfalso; apply Hne; symmetry; exact Heq2 |].
    exact IH.
  - destruct (Z.eqb_spec k0 k') as [Heq2|Hneq2]; [reflexivity | exact IH].
Qed.

Lemma bmap_find_remove_eq : forall A (k : base_id) (m : list (base_id * A)),
  bmap_find k (bmap_remove k m) = None.
Proof.
  intros A k m. induction m as [|[k0 v0] q IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k0 k) as [Heq|Hneq]; simpl; [exact IH |].
  destruct (Z.eqb_spec k0 k); [contradiction | exact IH].
Qed.

Lemma bmap_find_put_eq : forall A (k : base_id) (v : A) (m : list (base_id * A)),
  bmap_find k (bmap_put k v m) = Some v.
Proof.
  intros A k v m. unfold bmap_put. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma bmap_find_put_neq : forall A (k k' : base_id) (v : A) (m : list (base_id * A)),
  k' <> k -> bmap_find k' (bmap_put k v m) = bmap_find k' m.
Proof.
  intros A k k' v m Hne. unfold bmap_put. simpl.
  destruct (Z.eqb_spec k k') as [Heq|Hneq]; [exfalso; apply Hne; symmetry; exact Heq |].
  apply bmap_find_remove_neq. exact Hne.
Qed.

Lemma bmap_find_in_keys : forall A (k : base_id) (v : A) (m : list (base_id * A)),
  bmap_find k m = Some v -> In k (bmap_keys m).
Proof.
  intros A k v m. induction m as [|[k0 v0] q IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec k0 k) as [Heq|Hne]; intros H.
  - left. exact Heq.
  - right. apply IH. exact H.
Qed.

Definition zlist_union (l1 l2 : list base_id) : list base_id :=
  l1 ++ filter (fun b => negb (zmem b l1)) l2.

Lemma in_zlist_union_iff : forall b l1 l2,
  In b (zlist_union l1 l2) <-> In b l1 \/ In b l2.
Proof.
  intros b l1 l2. unfold zlist_union. rewrite in_app_iff, filter_In.
  split.
  - intros [H|[H _]]; [left | right]; exact H.
  - intros [H|H]; [left; exact H |].
    destruct (zmem b l1) eqn:Ez.
    + left. apply zmem_in_iff. exact Ez.
    + right. split; [exact H | reflexivity].
Qed.

(** The multi-base state of [Cell_memory.Make_Generic_Memory]:
    - [cm_map] maps each base to [(memory, referers)];
    - [cm_tracked] is [None] (track all bases) or [Some bs] ([eva_domain_scope]). *)
Record cm_state : Type := mk_cm_state {
  cm_map : list (base_id * cm_entry);
  cm_tracked : option (list base_id)
}.

Definition cm_top : cm_state := mk_cm_state [] None.

Definition cm_find_entry (st : cm_state) (b : base_id) : cm_entry :=
  match bmap_find b (cm_map st) with
  | Some e => e
  | None => (tm_top, [])
  end.

Definition cm_find_mem (st : cm_state) (b : base_id) : mem :=
  fst (cm_find_entry st b).

Definition cm_find_refs (st : cm_state) (x : var_id) : list base_id :=
  snd (cm_find_entry st x).

Definition cm_covers_base (tracked : option (list base_id)) (b : base_id) : bool :=
  match tracked with
  | None => true
  | Some bs => zmem b bs
  end.

(** Concrete multi-base store and concretization. *)
Definition cstore : Type := base_id -> ctree.

Definition gamma_cm (e : env) (st : cm_state) (cs : cstore) : Prop :=
  forall b, gamma e (cm_find_mem st b) (cs b).

(** Referer-set invariant: whenever variable [x] occurs in any symbolic bound
    of base [b]'s memory, [b] is recorded in [x]'s referer set. *)
Definition ref_inv (st : cm_state) : Prop :=
  forall b x, In x (mem_vars (cm_find_mem st b)) -> In b (cm_find_refs st x).

Theorem cm_top_sound : forall e cs, gamma_cm e cm_top cs.
Proof. intros e cs b. unfold cm_find_mem, cm_find_entry, cm_top. cbn [cm_map bmap_find fst]. apply tm_top_sound. Qed.

Theorem cm_top_ref_inv : ref_inv cm_top.
Proof. intros b x H. unfold cm_find_mem, cm_find_entry, cm_top in H. simpl in H. contradiction. Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Referer registration and invariant-preserving base writes              *)
(** ------------------------------------------------------------------------- *)

Definition cm_add_references (st : cm_state) (referee : base_id) (referers' : list base_id) :
    cm_state :=
  let '(m, refs) := cm_find_entry st referee in
  mk_cm_state (bmap_put referee (m, zlist_union refs referers') (cm_map st)) (cm_tracked st).

Definition cm_add_references_l (st : cm_state) (referees referers : list base_id) : cm_state :=
  fold_left (fun s r => cm_add_references s r referers) referees st.

Lemma cm_add_references_mem : forall st referee referers' b,
  cm_find_mem (cm_add_references st referee referers') b = cm_find_mem st b.
Proof.
  intros st referee referers' b.
  unfold cm_add_references, cm_find_mem, cm_find_entry.
  destruct (bmap_find referee (cm_map st)) as [[m0 r0]|] eqn:Ef; cbn [cm_map fst snd].
  - destruct (Z.eqb_spec b referee) as [Heq|Hne].
    + subst b. rewrite bmap_find_put_eq, Ef. reflexivity.
    + rewrite bmap_find_put_neq; [reflexivity | exact Hne].
  - destruct (Z.eqb_spec b referee) as [Heq|Hne].
    + subst b. rewrite bmap_find_put_eq, Ef. reflexivity.
    + rewrite bmap_find_put_neq; [reflexivity | exact Hne].
Qed.

Lemma cm_add_references_refs : forall st referee referers' x b,
  In b (cm_find_refs (cm_add_references st referee referers') x) <->
  In b (cm_find_refs st x) \/ (x = referee /\ In b referers').
Proof.
  intros st referee referers' x b.
  unfold cm_add_references, cm_find_refs, cm_find_entry.
  destruct (bmap_find referee (cm_map st)) as [[m0 r0]|] eqn:Ef; cbn [cm_map fst snd].
  - destruct (Z.eqb_spec x referee) as [Heq|Hne].
    + subst x. rewrite bmap_find_put_eq, Ef. simpl.
      rewrite in_zlist_union_iff. split; [intros [H|H]; [left; exact H | right; split; [reflexivity | exact H]]
                                       | intros [H|[_ H]]; [left | right]; exact H].
    + rewrite bmap_find_put_neq; [| exact Hne].
      split; [intros H; left; exact H | intros [H|[Heq _]]; [exact H | contradiction]].
  - destruct (Z.eqb_spec x referee) as [Heq|Hne].
    + subst x. rewrite bmap_find_put_eq, Ef. simpl.
      rewrite in_zlist_union_iff. split; [intros [H|H]; [left; exact H | right; split; [reflexivity | exact H]]
                                       | intros [H|[_ H]]; [left | right]; exact H].
    + rewrite bmap_find_put_neq; [| exact Hne].
      split; [intros H; left; exact H | intros [H|[Heq _]]; [exact H | contradiction]].
Qed.

Lemma cm_add_references_l_mem : forall referees referers st b,
  cm_find_mem (cm_add_references_l st referees referers) b = cm_find_mem st b.
Proof.
  induction referees as [|r q IH]; intros referers st b; simpl; [reflexivity |].
  rewrite IH, cm_add_references_mem. reflexivity.
Qed.

Lemma cm_add_references_l_refs : forall referees referers st x b,
  In b (cm_find_refs (cm_add_references_l st referees referers) x) <->
  In b (cm_find_refs st x) \/ (In x referees /\ In b referers).
Proof.
  induction referees as [|r q IH]; intros referers st x b; simpl.
  - split; [intros H; left; exact H | intros [H|[[] _]]; exact H].
  - rewrite IH, cm_add_references_refs.
    split.
    + intros [[H|[Heq Hb]]|[Hq Hb]]; [left; exact H | right; split; [left; symmetry; exact Heq | exact Hb]
                                     | right; split; [right; exact Hq | exact Hb]].
    + intros [H|[[Heq|Hq] Hb]]; [left; left; exact H | left; right; split; [symmetry; exact Heq | exact Hb]
                                | right; split; [exact Hq | exact Hb]].
Qed.

(** Fundamental invariant-preserving single-base memory update:
    updates [b]'s memory to [m'] and registers every variable in [mem_vars m']
    as having [b] in its referer set. *)
Definition cm_write_base (st : cm_state) (b : base_id) (m' : mem) : cm_state :=
  let st1 := mk_cm_state (bmap_put b (m', snd (cm_find_entry st b)) (cm_map st)) (cm_tracked st) in
  cm_add_references_l st1 (mem_vars m') [b].

Lemma cm_write_base_mem_eq : forall st b m',
  cm_find_mem (cm_write_base st b m') b = m'.
Proof.
  intros st b m'. unfold cm_write_base.
  rewrite cm_add_references_l_mem.
  unfold cm_find_mem, cm_find_entry. cbn [cm_map fst snd].
  rewrite bmap_find_put_eq. reflexivity.
Qed.

Lemma cm_write_base_mem_neq : forall st b b' m',
  b' <> b -> cm_find_mem (cm_write_base st b m') b' = cm_find_mem st b'.
Proof.
  intros st b b' m' Hne. unfold cm_write_base.
  rewrite cm_add_references_l_mem.
  unfold cm_find_mem, cm_find_entry. cbn [cm_map fst snd].
  rewrite bmap_find_put_neq; [reflexivity | exact Hne].
Qed.

Lemma cm_write_base_refs_mono : forall st b m' x b0,
  In b0 (cm_find_refs st x) -> In b0 (cm_find_refs (cm_write_base st b m') x).
Proof.
  intros st b m' x b0 Hin. unfold cm_write_base.
  apply cm_add_references_l_refs. left.
  unfold cm_find_refs, cm_find_entry in *. cbn [cm_map fst snd].
  destruct (Z.eqb_spec x b) as [Heq|Hne].
  - subst x. rewrite bmap_find_put_eq. exact Hin.
  - rewrite bmap_find_put_neq; [exact Hin | exact Hne].
Qed.

Theorem cm_write_base_ref_inv : forall st b m',
  ref_inv st -> ref_inv (cm_write_base st b m').
Proof.
  intros st b m' Hinv b0 x Hx.
  destruct (Z.eqb_spec b0 b) as [Heq|Hne].
  - subst b0. rewrite cm_write_base_mem_eq in Hx.
    unfold cm_write_base. apply cm_add_references_l_refs.
    right. split; [exact Hx | left; reflexivity].
  - rewrite cm_write_base_mem_neq in Hx; [| exact Hne].
    apply cm_write_base_refs_mono. apply Hinv. exact Hx.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Updating symbolic bounds on variable assignment                        *)
(** ------------------------------------------------------------------------- *)

(** Deduplicate a list of base IDs so [cm_update_var_references] visits each
    referer base at most once. *)
Fixpoint zlist_dedup (l : list base_id) : list base_id :=
  match l with
  | [] => []
  | b :: q => if zmem b q then zlist_dedup q else b :: zlist_dedup q
  end.

Lemma zlist_dedup_in_iff : forall b l, In b (zlist_dedup l) <-> In b l.
Proof.
  intros b l. induction l as [|h t IH]; simpl; [reflexivity |].
  destruct (zmem h t) eqn:Ez.
  - rewrite IH. split; [intros H; right; exact H | intros [Heq|H]; [subst h; apply zmem_in_iff; exact Ez | exact H]].
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma zlist_dedup_nodup : forall l, NoDup (zlist_dedup l).
Proof.
  induction l as [|h t IH]; simpl; [constructor |].
  destruct (zmem h t) eqn:Ez; [exact IH |].
  constructor; [| exact IH].
  rewrite zlist_dedup_in_iff. intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate.
Qed.

Definition cm_update_var_references_nodup (c : cfg) (o : oracle) (x : var_id)
    (incr : option Z) (st : cm_state) : cm_state :=
  let refs := zlist_dedup (cm_find_refs st x) in
  let step s b :=
    let m' := tm_incr_bound c o x incr (cm_find_mem s b) in
    cm_write_base s b m'
  in
  fold_left step refs st.

Theorem cm_update_var_references_ref_inv : forall c o x incr st,
  ref_inv st -> ref_inv (cm_update_var_references_nodup c o x incr st).
Proof.
  intros c o x incr st Hinv. unfold cm_update_var_references_nodup.
  generalize (zlist_dedup (cm_find_refs st x)) as l. intros l. revert st Hinv.
  induction l as [|b q IH]; intros st Hinv; simpl; [exact Hinv |].
  apply IH. apply cm_write_base_ref_inv. exact Hinv.
Qed.

Lemma cm_update_var_refs_nodup_sound : forall e e' c o x incr l st cs,
  oracle_sound o e ->
  env_incr e e' x incr ->
  NoDup l ->
  (forall b, In b l -> gamma e (cm_find_mem st b) (cs b)) ->
  (forall b, ~ In b l -> gamma e' (cm_find_mem st b) (cs b)) ->
  gamma_cm e'
    (fold_left (fun s b0 => cm_write_base s b0 (tm_incr_bound c o x incr (cm_find_mem s b0))) l st)
    cs.
Proof.
  intros e e' c o x incr l.
  induction l as [|b0 q IH]; intros st cs Ho Henv Hnd Hin Hout b; simpl.
  - apply Hout. intros [].
  - inversion Hnd as [|? ? Hnot Hndq]; subst.
    apply IH; [exact Ho | exact Henv | exact Hndq | |].
    + intros b1 Hb1.
      assert (Hne : b1 <> b0) by (intros Heq; subst; contradiction).
      rewrite cm_write_base_mem_neq; [| exact Hne].
      apply Hin. right. exact Hb1.
    + intros b1 Hnb1.
      destruct (Z.eqb_spec b1 b0) as [Heq|Hne].
      * subst b1. rewrite cm_write_base_mem_eq.
        eapply tm_incr_bound_sound; [exact Ho | exact Henv | apply Hin; left; reflexivity].
      * rewrite cm_write_base_mem_neq; [| exact Hne].
        apply Hout. intros [Hhd|Htl]; [apply Hne; symmetry; exact Hhd | contradiction].
Qed.

Theorem cm_update_var_references_sound : forall e e' c o x incr st cs,
  oracle_sound o e ->
  env_incr e e' x incr ->
  ref_inv st ->
  gamma_cm e st cs ->
  gamma_cm e' (cm_update_var_references_nodup c o x incr st) cs.
Proof.
  intros e e' c o x incr st cs Ho Henv Hinv Hg.
  unfold cm_update_var_references_nodup.
  apply cm_update_var_refs_nodup_sound with (e := e);
    [exact Ho | exact Henv | apply zlist_dedup_nodup | |].
  - intros b _. apply Hg.
  - intros b Hnot. eapply mem_vars_sound; [| apply Hg].
    intros y Hy. destruct Henv as [Hother _].
    apply Hother. intros Hyx. subst y.
    apply Hnot. rewrite zlist_dedup_in_iff. apply Hinv. exact Hy.
Qed.

Definition cm_update_references (c : cfg) (o : oracle)
    (base_typ : base_id -> option mtyp) (dst : cloc) (src : option bexp)
    (st : cm_state) : cm_state :=
  match cloc_to_singleton_var base_typ dst with
  | Some vi =>
    let incr := match src with Some ex => incr_of_exp_guarded o vi ex | None => None end in
    cm_update_var_references_nodup c o vi incr st
  | None =>
    fold_left (fun s b => cm_update_var_references_nodup c o b None s) (cloc_bases dst) st
  end.

Theorem cm_update_references_ref_inv : forall c o bt dst src st,
  ref_inv st -> ref_inv (cm_update_references c o bt dst src st).
Proof.
  intros c o bt dst src st Hinv. unfold cm_update_references.
  destruct (cloc_to_singleton_var bt dst) as [vi|].
  - apply cm_update_var_references_ref_inv. exact Hinv.
  - generalize (cloc_bases dst) as bs. intros bs. revert st Hinv.
    induction bs as [|b q IH]; intros st Hinv; simpl; [exact Hinv |].
    apply IH. apply cm_update_var_references_ref_inv. exact Hinv.
Qed.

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

Definition cm_write (upd : mem -> option aoffset -> mem) (st : cm_state) (dst : cloc) :
    cm_state :=
  let step s '(b, off) :=
    if cm_covers_base (cm_tracked s) b then
      let m' := upd (cm_find_mem s b) off in
      cm_write_base s b m'
    else s
  in
  fold_left step dst st.

Definition cm_write_opt (upd : mem -> option aoffset -> option mem) (st : cm_state) (dst : cloc) :
    option cm_state :=
  let step acc '(b, off) :=
    match acc with
    | None => None
    | Some s =>
      if cm_covers_base (cm_tracked s) b then
        match upd (cm_find_mem s b) off with
        | None => None
        | Some m' => Some (cm_write_base s b m')
        end
      else Some s
    end
  in
  fold_left step dst (Some st).

Theorem cm_write_ref_inv : forall upd st dst,
  ref_inv st -> ref_inv (cm_write upd st dst).
Proof.
  intros upd st dst Hinv. unfold cm_write. revert st Hinv.
  induction dst as [|[b off] q IH]; intros st Hinv; simpl; [exact Hinv |].
  apply IH. destruct (cm_covers_base (cm_tracked st) b); [apply cm_write_base_ref_inv |]; exact Hinv.
Qed.

Theorem cm_write_opt_ref_inv : forall upd st dst st',
  ref_inv st -> cm_write_opt upd st dst = Some st' -> ref_inv st'.
Proof.
  intros upd st dst. unfold cm_write_opt. revert st.
  induction dst as [|[b off] q IH]; intros st st' Hinv Hw; simpl in *.
  - inversion Hw. subst. exact Hinv.
  - destruct (cm_covers_base (cm_tracked st) b).
    + destruct (upd (cm_find_mem st b) off) as [m'|].
      * eapply IH; [apply cm_write_base_ref_inv; exact Hinv | exact Hw].
      * clear IH. induction q as [|[? ?] q' IHq]; simpl in Hw; [discriminate | exact (IHq Hw)].
    + eapply IH; [exact Hinv | exact Hw].
Qed.

Definition cm_set (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (st : cm_state) (dst : cloc) (v : mval) : cm_state :=
  let weak := negb (cloc_is_singleton is_weak o dst) in
  cm_write (bm_set c o weak v) st dst.

(** Verified structure/array copy: extracts [src], overwrites [dst], and via
    [cm_write_base] registers EVERY bound variable occurring in the resulting
    destination memory (including those copied from [src]), fixing
    [copy_loses_referers]. *)
Definition cm_replace (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (st : cm_state) (dst src : cloc) : cm_state :=
  match cm_extract c o st src with
  | None => st
  | Some v =>
    let weak := negb (cloc_is_singleton is_weak o dst) in
    cm_write (bm_replace c o weak v) st dst
  end.

Definition cm_erase (c : cfg) (is_weak : base_id -> bool) (o : oracle)
    (force_weak : option bool) (st : cm_state) (dst : cloc) (bv : bit) : cm_state :=
  let weak :=
    match force_weak with
    | Some w => w
    | None => negb (cloc_is_singleton is_weak o dst)
    end
  in
  cm_write (bm_erase c o weak bv) st dst.

Definition cm_reinforce (c : cfg) (o : oracle) (red : mval -> option mval)
    (st : cm_state) (dst : cloc) : option cm_state :=
  cm_write_opt (bm_reinforce c o red) st dst.

Definition cm_segmentation_hint (c : cfg) (o : oracle)
    (st : cm_state) (dst : cloc) (bounds : list mbound) : cm_state :=
  cm_write (bm_segmentation_hint c o bounds) st dst.

Theorem cm_set_ref_inv : forall c iw o st dst v,
  ref_inv st -> ref_inv (cm_set c iw o st dst v).
Proof. intros. apply cm_write_ref_inv. assumption. Qed.

Theorem cm_replace_ref_inv : forall c iw o st dst src,
  ref_inv st -> ref_inv (cm_replace c iw o st dst src).
Proof.
  intros c iw o st dst src Hinv. unfold cm_replace.
  destruct (cm_extract c o st src); [apply cm_write_ref_inv |]; exact Hinv.
Qed.

Theorem cm_erase_ref_inv : forall c iw o fw st dst bv,
  ref_inv st -> ref_inv (cm_erase c iw o fw st dst bv).
Proof. intros. apply cm_write_ref_inv. assumption. Qed.

Theorem cm_reinforce_ref_inv : forall c o red st dst st',
  ref_inv st -> cm_reinforce c o red st dst = Some st' -> ref_inv st'.
Proof. intros c o red st dst st' Hinv H. eapply cm_write_opt_ref_inv; eassumption. Qed.

Theorem cm_segmentation_hint_ref_inv : forall c o st dst bounds,
  ref_inv st -> ref_inv (cm_segmentation_hint c o st dst bounds).
Proof. intros. apply cm_write_ref_inv. assumption. Qed.

(** Tracked-top invariant: every base outside [cm_tracked] has memory [tm_top]. *)
Definition tracked_top_inv (st : cm_state) : Prop :=
  forall b, cm_covers_base (cm_tracked st) b = false -> cm_find_mem st b = tm_top.

Lemma cm_add_references_l_tracked : forall referees referers s,
  cm_tracked (cm_add_references_l s referees referers) = cm_tracked s.
Proof.
  induction referees as [|r q IH]; intros referers s; simpl; [reflexivity |].
  rewrite IH. unfold cm_add_references. destruct (cm_find_entry s r); reflexivity.
Qed.

Lemma cm_write_base_tracked_top : forall st b m',
  tracked_top_inv st ->
  cm_covers_base (cm_tracked st) b = true ->
  tracked_top_inv (cm_write_base st b m').
Proof.
  intros st b m' Htt Hcov b0 Hnc.
  unfold cm_write_base in Hnc. rewrite cm_add_references_l_tracked in Hnc. simpl in Hnc.
  assert (Hne : b0 <> b) by (intros Heq; subst; congruence).
  rewrite cm_write_base_mem_neq; [apply Htt; exact Hnc | exact Hne].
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

Theorem cm_set_singleton_sound : forall e c iw o st b ao nv cs t' p,
  oracle_sound o e ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  gamma_off e ao p ->
  ecupd (fun _ x => leaves_sat (gamma_mval nv) x) p (cs b) t' ->
  gamma_cm e (cm_set c iw o st [(b, Some ao)] nv)
    (fun b0 => if Z.eqb b0 b then t' else cs b0).
Proof.
  intros e c iw o st b ao nv cs t' p Ho Htt Hg Hgo Hupd b0.
  unfold cm_set, cm_write. simpl.
  destruct (cm_covers_base (cm_tracked st) b) eqn:Ecov.
  - destruct (Z.eqb_spec b0 b) as [Heq|Hne].
    + subst b0. rewrite cm_write_base_mem_eq. unfold bm_set.
      destruct (tm_set_sound e c o (negb (cloc_is_singleton iw o [(b, Some ao)]))
                  (cm_find_mem st b) ao nv (cs b) t' p Ho
                  (cloc_singleton_off_single iw o e b ao p Ho Hgo)
                  (Hg b) Hgo Hupd) as [m' [Eset Gm']].
      rewrite Eset. exact Gm'.
    + rewrite cm_write_base_mem_neq; [apply Hg | exact Hne].
  - destruct (Z.eqb_spec b0 b) as [Heq|Hne].
    + subst b0. rewrite (Htt b Ecov). apply tm_top_sound.
    + apply Hg.
Qed.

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

Theorem cm_replace_singleton_sound : forall e c iw o st b_dst ao_dst b_src ao_src cs p_dst p_src r t',
  oracle_sound o e ->
  tracked_top_inv st ->
  gamma_cm e st cs ->
  gamma_off e ao_src p_src ->
  cread p_src (cs b_src) r ->
  gamma_off e ao_dst p_dst ->
  ecupd (fun _ x => x = r) p_dst (cs b_dst) t' ->
  gamma_cm e (cm_replace c iw o st [(b_dst, Some ao_dst)] [(b_src, Some ao_src)])
    (fun b0 => if Z.eqb b0 b_dst then t' else cs b0).
Proof.
  intros e c iw o st b_dst ao_dst b_src ao_src cs p_dst p_src r t'
    Ho Htt Hg Hgs Hrd Hgd Hupd b0.
  unfold cm_replace, cm_extract, cm_write. simpl.
  destruct (cm_covers_base (cm_tracked st) b_dst) eqn:Ecov.
  - destruct (Z.eqb_spec b0 b_dst) as [Heq|Hne].
    + subst b0. rewrite cm_write_base_mem_eq. unfold bm_replace.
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
    + rewrite cm_write_base_mem_neq; [apply Hg | exact Hne].
  - destruct (Z.eqb_spec b0 b_dst) as [Heq|Hne].
    + subst b0. rewrite (Htt b_dst Ecov). apply tm_top_sound.
    + apply Hg.
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. Scope removal ([cm_remove]) and tracking ([cm_set_tracking])           *)
(** ------------------------------------------------------------------------- *)

Definition cm_remove (c : cfg) (o : oracle) (vi : base_id) (st : cm_state) : cm_state :=
  let st1 := cm_update_var_references_nodup c o vi None st in
  mk_cm_state (bmap_put vi (tm_top, snd (cm_find_entry st1 vi)) (cm_map st1)) (cm_tracked st1).

Theorem cm_remove_ref_inv : forall c o vi st,
  ref_inv st -> ref_inv (cm_remove c o vi st).
Proof.
  intros c o vi st Hinv b x Hx.
  assert (Hinv1 : ref_inv (cm_update_var_references_nodup c o vi None st))
    by (apply cm_update_var_references_ref_inv; exact Hinv).
  unfold cm_remove in *.
  set (st1 := cm_update_var_references_nodup c o vi None st) in *.
  unfold cm_find_mem, cm_find_refs, cm_find_entry in *. cbn [cm_map fst snd] in *.
  destruct (Z.eqb_spec b vi) as [Heqb|Hneb].
  - subst b. rewrite bmap_find_put_eq in Hx. simpl in Hx. contradiction.
  - rewrite bmap_find_put_neq in Hx; [| exact Hneb].
    destruct (Z.eqb_spec x vi) as [Heqx|Hnex].
    + subst x. rewrite bmap_find_put_eq. cbn [snd]. apply Hinv1. exact Hx.
    + rewrite bmap_find_put_neq; [apply Hinv1; exact Hx | exact Hnex].
Qed.

(** Verified [eva_domain_scope]: adds [bases] to the tracked set, topifies
    the memories of untracked bases, and PRESERVES their referer sets so
    that symbolic bounds in tracked bases remain linked to untracked bound
    variables (fixing [scope_drops_referers]). *)
Definition cm_set_tracking (st : cm_state) (bases : list base_id) : cm_state :=
  let tracked' :=
    match cm_tracked st with
    | None => bases
    | Some prev => zlist_union prev bases
    end
  in
  let restrict_entry : base_id * cm_entry -> base_id * cm_entry :=
    fun '(b, e) => (b, if zmem b tracked' then e else (tm_top, snd e))
  in
  mk_cm_state (map restrict_entry (cm_map st)) (Some tracked').

Lemma bmap_find_map_values : forall (f : base_id -> cm_entry -> cm_entry) k m,
  bmap_find k (map (fun '(b, e) => (b, f b e)) m) =
  option_map (f k) (bmap_find k m).
Proof.
  intros f k m. induction m as [|[k0 e0] q IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k0 k) as [Heq|Hne]; [subst; reflexivity | exact IH].
Qed.

Theorem cm_set_tracking_ref_inv : forall st bases,
  ref_inv st -> ref_inv (cm_set_tracking st bases).
Proof.
  intros st bases Hinv b x Hx.
  unfold cm_set_tracking, ref_inv in *.
  set (tracked' := match cm_tracked st with None => bases | Some prev => zlist_union prev bases end) in *.
  unfold cm_find_mem, cm_find_refs, cm_find_entry in *. cbn [cm_map] in *.
  rewrite (bmap_find_map_values (fun b0 e => if zmem b0 tracked' then e else (tm_top, snd e))) in Hx.
  rewrite (bmap_find_map_values (fun b0 e => if zmem b0 tracked' then e else (tm_top, snd e))).
  destruct (bmap_find b (cm_map st)) as [[mb rb]|] eqn:Eb; simpl in Hx; [| contradiction].
  destruct (zmem b tracked') eqn:Ezb; simpl in Hx; [| contradiction].
  specialize (Hinv b x). rewrite Eb in Hinv. simpl in Hinv.
  specialize (Hinv Hx).
  destruct (bmap_find x (cm_map st)) as [[mx rx]|] eqn:Ex; simpl in *; [| contradiction].
  destruct (zmem x tracked'); simpl; exact Hinv.
Qed.

Theorem cm_set_tracking_tracked_top : forall st bases,
  tracked_top_inv (cm_set_tracking st bases).
Proof.
  intros st bases b Hnc. unfold cm_set_tracking in *.
  set (tracked' := match cm_tracked st with None => bases | Some prev => zlist_union prev bases end) in *.
  cbn [cm_tracked cm_covers_base] in Hnc.
  unfold cm_find_mem, cm_find_entry. cbn [cm_map].
  rewrite (bmap_find_map_values (fun b0 e => if zmem b0 tracked' then e else (tm_top, snd e))).
  destruct (bmap_find b (cm_map st)) as [[mb rb]|]; simpl; [| reflexivity].
  rewrite Hnc. reflexivity.
Qed.

Theorem cm_set_tracking_sound : forall e st bases cs,
  gamma_cm e st cs -> gamma_cm e (cm_set_tracking st bases) cs.
Proof.
  intros e st bases cs Hg b. unfold cm_set_tracking.
  set (tracked' := match cm_tracked st with None => bases | Some prev => zlist_union prev bases end).
  unfold cm_find_mem, cm_find_entry. cbn [cm_map].
  rewrite (bmap_find_map_values (fun b0 e => if zmem b0 tracked' then e else (tm_top, snd e))).
  destruct (bmap_find b (cm_map st)) as [[mb rb]|] eqn:Eb; [| cbn [option_map fst]; apply tm_top_sound].
  cbn [option_map]. destruct (zmem b tracked'); [| cbn [fst]; apply tm_top_sound].
  specialize (Hg b). unfold cm_find_mem, cm_find_entry in Hg. rewrite Eb in Hg. exact Hg.
Qed.

(** ------------------------------------------------------------------------- *)
(** 8. Lattice operations: [cm_is_included], [cm_join], [cm_widen],           *)
(**    [cm_narrow]                                                            *)
(** ------------------------------------------------------------------------- *)

Definition cm_is_included (st1 st2 : cm_state) : bool :=
  forallb (fun '(b, (m2, _)) => tm_is_included (cm_find_mem st1 b) m2) (cm_map st2).

Lemma bmap_find_in : forall A (k : base_id) (v : A) (m : list (base_id * A)),
  bmap_find k m = Some v -> In (k, v) m.
Proof.
  intros A k v m. induction m as [|[k0 v0] q IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec k0 k) as [Heq|Hne]; intros H.
  - inversion H. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Theorem cm_is_included_sound : forall e st1 st2 cs,
  cm_is_included st1 st2 = true ->
  gamma_cm e st1 cs ->
  gamma_cm e st2 cs.
Proof.
  intros e st1 st2 cs Hinc Hg b. unfold cm_is_included in Hinc.
  rewrite forallb_forall in Hinc.
  unfold cm_find_mem, cm_find_entry.
  destruct (bmap_find b (cm_map st2)) as [[m2 r2]|] eqn:Ef; [| apply tm_top_sound].
  simpl. pose proof (bmap_find_in _ _ _ _ Ef) as Hin.
  specialize (Hinc (b, (m2, r2)) Hin). simpl in Hinc.
  eapply tm_is_included_sound; [exact Hinc | apply Hg].
Qed.

Definition merge_tracked (t1 t2 : option (list base_id)) : option (list base_id) :=
  match t1, t2 with
  | Some l1, Some l2 => Some (zlist_union l1 l2)
  | _, _ => None
  end.

Definition cm_combine (comb_mem : base_id -> mem -> mem -> mem) (st1 st2 : cm_state) : cm_state :=
  fold_left
    (fun s b =>
       cm_add_references
         (cm_write_base s b (comb_mem b (cm_find_mem st1 b) (cm_find_mem st2 b)))
         b (zlist_union (cm_find_refs st1 b) (cm_find_refs st2 b)))
    (zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2))))
    (mk_cm_state [] (merge_tracked (cm_tracked st1) (cm_tracked st2))).

Lemma cm_combine_ref_inv : forall comb_mem st1 st2,
  ref_inv (cm_combine comb_mem st1 st2).
Proof.
  intros comb_mem st1 st2. unfold cm_combine.
  generalize (zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2)))) as keys.
  assert (Hinit : ref_inv (mk_cm_state [] (merge_tracked (cm_tracked st1) (cm_tracked st2)))).
  { intros b x H. unfold cm_find_mem, cm_find_entry in H. simpl in H. contradiction. }
  revert Hinit.
  generalize (mk_cm_state [] (merge_tracked (cm_tracked st1) (cm_tracked st2))) as s0.
  intros s0 Hinv keys. revert s0 Hinv.
  induction keys as [|b q IH]; intros s0 Hinv; simpl; [exact Hinv |].
  apply IH. intros b0 x Hx.
  rewrite cm_add_references_mem in Hx.
  apply cm_add_references_refs. left.
  apply cm_write_base_ref_inv; [exact Hinv | exact Hx].
Qed.

Lemma cm_combine_mem_in : forall comb_mem st1 st2 keys s0 b,
  NoDup keys ->
  In b keys ->
  cm_find_mem
    (fold_left (fun s b0 =>
                  cm_add_references
                    (cm_write_base s b0 (comb_mem b0 (cm_find_mem st1 b0) (cm_find_mem st2 b0)))
                    b0 (zlist_union (cm_find_refs st1 b0) (cm_find_refs st2 b0)))
               keys s0) b =
  comb_mem b (cm_find_mem st1 b) (cm_find_mem st2 b).
Proof.
  intros comb_mem st1 st2 keys.
  induction keys as [|b0 q IH]; intros s0 b Hnd Hin; simpl in *; [contradiction |].
  inversion Hnd as [|? ? Hnot Hndq]; subst.
  destruct Hin as [Heq|Htl].
  - subst b0.
    assert (Hstay : forall l s, ~ In b l ->
      cm_find_mem
        (fold_left (fun s' b1 =>
                      cm_add_references
                        (cm_write_base s' b1 (comb_mem b1 (cm_find_mem st1 b1) (cm_find_mem st2 b1)))
                        b1 (zlist_union (cm_find_refs st1 b1) (cm_find_refs st2 b1)))
                   l s) b = cm_find_mem s b).
    { induction l as [|b1 l' IHl]; intros s Hn; simpl; [reflexivity |].
      rewrite IHl; [| intros H; apply Hn; right; exact H].
      rewrite cm_add_references_mem, cm_write_base_mem_neq;
        [reflexivity | intros E; apply Hn; left; symmetry; exact E]. }
    rewrite Hstay; [| exact Hnot].
    rewrite cm_add_references_mem, cm_write_base_mem_eq. reflexivity.
  - apply IH; [exact Hndq | exact Htl].
Qed.

Lemma cm_combine_mem_not_in : forall comb_mem st1 st2 keys s0 b,
  ~ In b keys ->
  cm_find_mem
    (fold_left (fun s b0 =>
                  cm_add_references
                    (cm_write_base s b0 (comb_mem b0 (cm_find_mem st1 b0) (cm_find_mem st2 b0)))
                    b0 (zlist_union (cm_find_refs st1 b0) (cm_find_refs st2 b0)))
               keys s0) b = cm_find_mem s0 b.
Proof.
  intros comb_mem st1 st2 keys.
  induction keys as [|b0 q IH]; intros s0 b Hnot; simpl in *; [reflexivity |].
  rewrite IH; [| intros H; apply Hnot; right; exact H].
  rewrite cm_add_references_mem, cm_write_base_mem_neq;
    [reflexivity | intros E; apply Hnot; left; symmetry; exact E].
Qed.

Definition cm_join (c : cfg) (bo : bioracle) (st1 st2 : cm_state) : cm_state :=
  cm_combine (fun _ m1 m2 => tm_join c bo m1 m2) st1 st2.

Definition cm_widen (c : cfg) (bo : bioracle) (hints : base_id -> list Z)
    (st1 st2 : cm_state) : cm_state :=
  cm_combine (fun b m1 m2 => tm_widen c bo (hints b) m1 m2) st1 st2.

(** Verified narrow: keeps [m1] when [b] is in [st1] (or [m2] when [b] is only
    in [st2]), AND via [cm_combine] preserves the union of referer sets and
    all [mem_vars], fixing the latent [narrow_drops_referers] invariant defect. *)
Definition cm_narrow (st1 st2 : cm_state) : cm_state :=
  cm_combine (fun _ m1 m2 => if tm_is_top m1 then m2 else m1) st1 st2.

Theorem cm_join_ref_inv : forall c bo st1 st2,
  ref_inv (cm_join c bo st1 st2).
Proof. intros. apply cm_combine_ref_inv. Qed.

Theorem cm_widen_ref_inv : forall c bo hints st1 st2,
  ref_inv (cm_widen c bo hints st1 st2).
Proof. intros. apply cm_combine_ref_inv. Qed.

Theorem cm_narrow_ref_inv : forall st1 st2,
  ref_inv (cm_narrow st1 st2).
Proof. intros. apply cm_combine_ref_inv. Qed.

Theorem cm_join_sound_l : forall e c bo st1 st2 cs,
  oracle_sound (bo SLeft) e ->
  gamma_cm e st1 cs ->
  gamma_cm e (cm_join c bo st1 st2) cs.
Proof.
  intros e c bo st1 st2 cs Ho Hg b. unfold cm_join, cm_combine.
  set (keys := zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2)))).
  destruct (zmem b keys) eqn:Ez.
  - apply zmem_in_iff in Ez.
    rewrite (cm_combine_mem_in (fun _ m1 m2 => tm_join c bo m1 m2)); [| apply zlist_dedup_nodup | exact Ez].
    eapply tm_join_sound_l; [exact Ho | apply Hg].
  - rewrite (cm_combine_mem_not_in (fun _ m1 m2 => tm_join c bo m1 m2));
      [unfold cm_find_mem, cm_find_entry; cbn [cm_map bmap_find fst]; apply tm_top_sound |].
    intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate.
Qed.

Theorem cm_join_sound_r : forall e c bo st1 st2 cs,
  oracle_sound (bo SRight) e ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_join c bo st1 st2) cs.
Proof.
  intros e c bo st1 st2 cs Ho Hg b. unfold cm_join, cm_combine.
  set (keys := zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2)))).
  destruct (zmem b keys) eqn:Ez.
  - apply zmem_in_iff in Ez.
    rewrite (cm_combine_mem_in (fun _ m1 m2 => tm_join c bo m1 m2)); [| apply zlist_dedup_nodup | exact Ez].
    eapply tm_join_sound_r; [exact Ho | apply Hg].
  - rewrite (cm_combine_mem_not_in (fun _ m1 m2 => tm_join c bo m1 m2));
      [unfold cm_find_mem, cm_find_entry; cbn [cm_map bmap_find fst]; apply tm_top_sound |].
    intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate.
Qed.

Theorem cm_widen_sound_l : forall e c bo hints st1 st2 cs,
  oracle_sound (bo SLeft) e ->
  gamma_cm e st1 cs ->
  gamma_cm e (cm_widen c bo hints st1 st2) cs.
Proof.
  intros e c bo hints st1 st2 cs Ho Hg b. unfold cm_widen, cm_combine.
  set (keys := zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2)))).
  destruct (zmem b keys) eqn:Ez.
  - apply zmem_in_iff in Ez.
    rewrite (cm_combine_mem_in (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2)); [| apply zlist_dedup_nodup | exact Ez].
    eapply tm_widen_sound_l; [exact Ho | apply Hg].
  - rewrite (cm_combine_mem_not_in (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2));
      [unfold cm_find_mem, cm_find_entry; cbn [cm_map bmap_find fst]; apply tm_top_sound |].
    intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate.
Qed.

Theorem cm_widen_sound_r : forall e c bo hints st1 st2 cs,
  oracle_sound (bo SRight) e ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_widen c bo hints st1 st2) cs.
Proof.
  intros e c bo hints st1 st2 cs Ho Hg b. unfold cm_widen, cm_combine.
  set (keys := zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2)))).
  destruct (zmem b keys) eqn:Ez.
  - apply zmem_in_iff in Ez.
    rewrite (cm_combine_mem_in (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2)); [| apply zlist_dedup_nodup | exact Ez].
    eapply tm_widen_sound_r; [exact Ho | apply Hg].
  - rewrite (cm_combine_mem_not_in (fun b0 m1 m2 => tm_widen c bo (hints b0) m1 m2));
      [unfold cm_find_mem, cm_find_entry; cbn [cm_map bmap_find fst]; apply tm_top_sound |].
    intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate.
Qed.

Theorem cm_narrow_sound : forall e st1 st2 cs,
  gamma_cm e st1 cs ->
  gamma_cm e st2 cs ->
  gamma_cm e (cm_narrow st1 st2) cs.
Proof.
  intros e st1 st2 cs Hg1 Hg2 b. unfold cm_narrow, cm_combine.
  set (keys := zlist_dedup (zlist_union (bmap_keys (cm_map st1)) (bmap_keys (cm_map st2)))).
  destruct (zmem b keys) eqn:Ez.
  - apply zmem_in_iff in Ez.
    rewrite (cm_combine_mem_in (fun _ m1 m2 => if tm_is_top m1 then m2 else m1)); [| apply zlist_dedup_nodup | exact Ez].
    destruct (tm_is_top (cm_find_mem st1 b)); [apply Hg2 | apply Hg1].
  - rewrite (cm_combine_mem_not_in (fun _ m1 m2 => if tm_is_top m1 then m2 else m1));
      [unfold cm_find_mem, cm_find_entry; cbn [cm_map bmap_find fst]; apply tm_top_sound |].
    intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** 9. Verified memexec call replay ([cm_overwrite])                          *)
(** ------------------------------------------------------------------------- *)

(** Verified [reuse] / [overwrite]: before installing [by_st]'s memories for
    [modified] bases onto [on_st], invalidates every symbolic bound in [on_st]
    that references any base in [modified] (using [o_top], sound for every
    environment), and registers [mem_vars] of the installed memories via
    [cm_write_base] (fixing [memexec_stale_bounds]). *)
Definition cm_overwrite_sound_op (c : cfg) (modified : list base_id)
    (on_st by_st : cm_state) : cm_state :=
  let mods := zlist_dedup modified in
  let invalidated :=
    fold_left (fun s b => cm_update_var_references_nodup c o_top b None s) mods on_st
  in
  let installed :=
    fold_left (fun s b => cm_write_base s b (cm_find_mem by_st b)) mods invalidated
  in
  mk_cm_state (cm_map installed) (merge_tracked (cm_tracked on_st) (cm_tracked by_st)).

Theorem cm_overwrite_sound_op_ref_inv : forall c modified on_st by_st,
  ref_inv on_st ->
  ref_inv (cm_overwrite_sound_op c modified on_st by_st).
Proof.
  intros c modified on_st by_st Hinv. unfold cm_overwrite_sound_op.
  assert (Hinv1 : ref_inv (fold_left (fun s b => cm_update_var_references_nodup c o_top b None s)
                             (zlist_dedup modified) on_st)).
  { generalize (zlist_dedup modified) as l. intros l. revert on_st Hinv.
    induction l as [|b q IH]; intros s Hs; simpl; [exact Hs |].
    apply IH. apply cm_update_var_references_ref_inv. exact Hs. }
  assert (Hinv2 : ref_inv (fold_left (fun s b => cm_write_base s b (cm_find_mem by_st b))
                             (zlist_dedup modified)
                             (fold_left (fun s b => cm_update_var_references_nodup c o_top b None s)
                                (zlist_dedup modified) on_st))).
  { revert Hinv1.
    generalize (fold_left (fun s b => cm_update_var_references_nodup c o_top b None s)
                  (zlist_dedup modified) on_st) as s1.
    intros s1 Hinv1. generalize (zlist_dedup modified) as l. intros l. revert s1 Hinv1.
    induction l as [|b q IH]; intros s Hs; simpl; [exact Hs |].
    apply IH. apply cm_write_base_ref_inv. exact Hs. }
  exact Hinv2.
Qed.

Lemma cm_invalidate_list_top_sound : forall c l e e' st cs,
  (forall y, ~ In y l -> e' y = e y) ->
  ref_inv st ->
  gamma_cm e st cs ->
  gamma_cm e' (fold_left (fun s b => cm_update_var_references_nodup c o_top b None s) l st) cs.
Proof.
  intros c l. induction l as [|x q IH]; intros e e' st cs Hother Hinv Hg; simpl.
  - intros b. eapply mem_vars_sound; [| apply Hg].
    intros y _. apply Hother. intros [].
  - set (e_mid := fun y => if Z.eqb y x then e' x else e y).
    assert (Henv : env_incr e e_mid x None).
    { split; [| exact I]. intros y Hne. unfold e_mid.
      destruct (Z.eqb_spec y x); [contradiction | reflexivity]. }
    eapply IH with (e := e_mid).
    + intros y Hny. unfold e_mid. destruct (Z.eqb_spec y x) as [Heq|Hne]; [subst; reflexivity |].
      apply Hother. intros [H1|H2]; [apply Hne; symmetry; exact H1 | contradiction].
    + apply cm_update_var_references_ref_inv. exact Hinv.
    + eapply cm_update_var_references_sound;
        [apply o_top_sound | exact Henv | exact Hinv | exact Hg].
Qed.

Lemma cm_install_list_mem_in : forall l by_st s b,
  NoDup l -> In b l ->
  cm_find_mem (fold_left (fun s0 b0 => cm_write_base s0 b0 (cm_find_mem by_st b0)) l s) b =
  cm_find_mem by_st b.
Proof.
  induction l as [|b0 q IH]; intros by_st s b Hnd Hin; simpl in *; [contradiction |].
  inversion Hnd as [|? ? Hnot Hndq]; subst.
  destruct Hin as [Heq|Htl].
  - subst b0.
    assert (Hstay : forall l' s', ~ In b l' ->
      cm_find_mem (fold_left (fun s1 b1 => cm_write_base s1 b1 (cm_find_mem by_st b1)) l' s') b =
      cm_find_mem s' b).
    { induction l' as [|b1 q' IHq]; intros s' Hn; simpl; [reflexivity |].
      rewrite IHq; [| intros H; apply Hn; right; exact H].
      apply cm_write_base_mem_neq. intros E. apply Hn. left. symmetry. exact E. }
    rewrite Hstay; [apply cm_write_base_mem_eq | exact Hnot].
  - apply IH; [exact Hndq | exact Htl].
Qed.

Lemma cm_install_list_mem_not_in : forall l by_st s b,
  ~ In b l ->
  cm_find_mem (fold_left (fun s0 b0 => cm_write_base s0 b0 (cm_find_mem by_st b0)) l s) b =
  cm_find_mem s b.
Proof.
  induction l as [|b0 q IH]; intros by_st s b Hnot; simpl in *; [reflexivity |].
  rewrite IH; [| intros H; apply Hnot; right; exact H].
  apply cm_write_base_mem_neq. intros E. apply Hnot. left. symmetry. exact E.
Qed.

Theorem cm_overwrite_sound : forall c modified on_st by_st e e' cs cs',
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (cm_overwrite_sound_op c modified on_st by_st) cs'.
Proof.
  intros c modified on_st by_st e e' cs cs' Hinv Hon Heq Hcs Hby b.
  unfold cm_overwrite_sound_op.
  set (mods := zlist_dedup modified).
  set (inv_st := fold_left (fun s b0 => cm_update_var_references_nodup c o_top b0 None s) mods on_st).
  change (gamma e' (cm_find_mem (fold_left (fun s b0 => cm_write_base s b0 (cm_find_mem by_st b0)) mods inv_st) b) (cs' b)).
  destruct (zmem b mods) eqn:Ez.
  - apply zmem_in_iff in Ez.
    rewrite cm_install_list_mem_in; [| apply zlist_dedup_nodup | exact Ez].
    apply Hby. apply zlist_dedup_in_iff. exact Ez.
  - assert (Hnot : ~ In b mods).
    { intros Hin. apply zmem_in_iff in Hin. rewrite Hin in Ez. discriminate. }
    rewrite cm_install_list_mem_not_in; [| exact Hnot].
    assert (Hnotm : ~ In b modified).
    { intros Hin. apply Hnot. apply zlist_dedup_in_iff. exact Hin. }
    rewrite (Hcs b Hnotm).
    eapply cm_invalidate_list_top_sound with (e := e); [| exact Hinv | exact Hon].
    intros y Hny. apply Heq. intros Hin. apply Hny. apply zlist_dedup_in_iff. exact Hin.
Qed.
