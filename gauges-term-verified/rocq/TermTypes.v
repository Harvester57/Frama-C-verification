From Stdlib Require Import ZArith Lia Bool List Arith.
From IvalVerified Require IvalSpec.
From GaugesVerified Require Import GaugesTypes GaugesCexp.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Core types, verdict lattice, WTO trees, Gauges_core bound extraction,     *)
(** loop verdict classification, and callgraph acyclicity for                 *)
(** GaugesTerm_core. Links directly to [GaugesVerified.GaugesTypes] and       *)
(** [GaugesVerified.GaugesCexp] with zero duplicated definitions.             *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 0. Small list helpers over [Z]                                            *)
(** ------------------------------------------------------------------------- *)

Fixpoint mem_Z (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: rest => if Z.eqb x y then true else mem_Z x rest
  end.

Lemma mem_Z_iff : forall x l, mem_Z x l = true <-> In x l.
Proof.
  intros x l. induction l as [| y rest IH]; simpl.
  - split; intro H; [discriminate | contradiction].
  - destruct (Z.eqb_spec x y) as [-> | Hne].
    + split; intro; [left; reflexivity | reflexivity].
    + rewrite IH. split; [intro H; right; exact H | intros [Heq | Hin]; [congruence | exact Hin]].
Qed.

Lemma mem_Z_false_iff : forall x l, mem_Z x l = false <-> ~ In x l.
Proof.
  intros x l. split; intro H.
  - intro Hin. apply mem_Z_iff in Hin. congruence.
  - destruct (mem_Z x l) eqn:E; [exfalso; apply H; apply mem_Z_iff; exact E | reflexivity].
Qed.

Fixpoint no_dup_Z (l : list Z) : bool :=
  match l with
  | [] => true
  | x :: xs => negb (mem_Z x xs) && no_dup_Z xs
  end.

Lemma no_dup_Z_iff : forall l, no_dup_Z l = true <-> NoDup l.
Proof.
  induction l as [| x xs IH]; simpl.
  - split; intro; [constructor | reflexivity].
  - rewrite andb_true_iff, negb_true_iff, mem_Z_false_iff, IH.
    split; [intros [H1 H2]; constructor; assumption | intro H; inversion H; subst; split; assumption].
Qed.

Fixpoint dedup_Z (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      let r := dedup_Z xs in
      if mem_Z x r then r else x :: r
  end.

Lemma dedup_Z_in_iff : forall x l, In x (dedup_Z l) <-> In x l.
Proof.
  intros x l. induction l as [| y ys IH]; simpl; [tauto |].
  destruct (mem_Z y (dedup_Z ys)) eqn:Hmem.
  - rewrite mem_Z_iff in Hmem. rewrite IH.
    split; [intro H; right; exact H | intros [-> | Hin]; [apply IH; exact Hmem | exact Hin]].
  - simpl. rewrite IH. tauto.
Qed.

Lemma dedup_Z_NoDup : forall l, NoDup (dedup_Z l).
Proof.
  induction l as [| y ys IH]; simpl; [constructor |].
  destruct (mem_Z y (dedup_Z ys)) eqn:Hmem; [exact IH |].
  rewrite mem_Z_false_iff in Hmem. constructor; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 1. Termination verdict lattice and unknown reasons                        *)
(** ------------------------------------------------------------------------- *)

Inductive unknown_reason : Type :=
| UR_NonAffine
| UR_PointerSentinel
| UR_DataDependent
| UR_UnreducedGuard
| UR_Recursive
| UR_OverflowTainted
| UR_PartialAnalysis.

Inductive term_verdict : Type :=
| TV_Terminates (bound : Z)
| TV_Unknown (reason : unknown_reason)
| TV_NonTerm.

Definition unknown_reason_eqb (r1 r2 : unknown_reason) : bool :=
  match r1, r2 with
  | UR_NonAffine, UR_NonAffine => true
  | UR_PointerSentinel, UR_PointerSentinel => true
  | UR_DataDependent, UR_DataDependent => true
  | UR_UnreducedGuard, UR_UnreducedGuard => true
  | UR_Recursive, UR_Recursive => true
  | UR_OverflowTainted, UR_OverflowTainted => true
  | UR_PartialAnalysis, UR_PartialAnalysis => true
  | _, _ => false
  end.

Lemma unknown_reason_eqb_refl : forall r, unknown_reason_eqb r r = true.
Proof. destruct r; reflexivity. Qed.

Lemma unknown_reason_eqb_eq : forall r1 r2,
  unknown_reason_eqb r1 r2 = true <-> r1 = r2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; try discriminate; exact H.
Qed.

Lemma unknown_reason_eqb_spec : forall r1 r2,
  reflect (r1 = r2) (unknown_reason_eqb r1 r2).
Proof.
  intros r1 r2. destruct (unknown_reason_eqb r1 r2) eqn:Heq; constructor.
  - apply unknown_reason_eqb_eq. exact Heq.
  - intros ->. rewrite unknown_reason_eqb_refl in Heq. discriminate.
Qed.

Definition term_verdict_eqb (v1 v2 : term_verdict) : bool :=
  match v1, v2 with
  | TV_Terminates b1, TV_Terminates b2 => Z.eqb b1 b2
  | TV_Unknown r1, TV_Unknown r2 => unknown_reason_eqb r1 r2
  | TV_NonTerm, TV_NonTerm => true
  | _, _ => false
  end.

Lemma term_verdict_eqb_refl : forall v, term_verdict_eqb v v = true.
Proof.
  destruct v as [b | r |]; simpl; [apply Z.eqb_refl | apply unknown_reason_eqb_refl | reflexivity].
Qed.

Lemma term_verdict_eqb_eq : forall v1 v2,
  term_verdict_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [b1 | r1 |] [b2 | r2 |]; simpl; split; intro H; try discriminate; try reflexivity.
  - apply Z.eqb_eq in H; congruence.
  - inversion H; subst; apply Z.eqb_refl.
  - apply unknown_reason_eqb_eq in H; congruence.
  - inversion H; subst; apply unknown_reason_eqb_refl.
Qed.

Lemma term_verdict_eqb_spec : forall v1 v2,
  reflect (v1 = v2) (term_verdict_eqb v1 v2).
Proof.
  intros v1 v2. destruct (term_verdict_eqb v1 v2) eqn:Heq; constructor.
  - apply term_verdict_eqb_eq. exact Heq.
  - intros ->. rewrite term_verdict_eqb_refl in Heq. discriminate.
Qed.

Definition tv_is_terminates (v : term_verdict) : bool :=
  match v with TV_Terminates _ => true | _ => false end.

Definition tv_bound_opt (v : term_verdict) : option Z :=
  match v with TV_Terminates m => Some m | _ => None end.

(** Concrete semantics: [Some k] terminates in [k] steps, [None] diverges. *)
Definition gamma_verdict (v : term_verdict) (steps : option Z) : Prop :=
  match v, steps with
  | TV_Terminates m, Some k => 0 <= k <= m
  | TV_Terminates _, None => False
  | TV_NonTerm, None => True
  | TV_NonTerm, Some _ => False
  | TV_Unknown _, _ => True
  end.

(** Soundness preorder: [TV_Unknown _] is top; [TV_NonTerm] and [TV_Terminates]
    are incomparable so joining diverging and terminating paths yields top. *)
Definition tv_le (v1 v2 : term_verdict) : Prop :=
  match v1, v2 with
  | _, TV_Unknown _ => True
  | TV_NonTerm, TV_NonTerm => True
  | TV_Terminates m1, TV_Terminates m2 => m1 <= m2
  | _, _ => False
  end.

Definition tv_leb (v1 v2 : term_verdict) : bool :=
  match v1, v2 with
  | _, TV_Unknown _ => true
  | TV_NonTerm, TV_NonTerm => true
  | TV_Terminates m1, TV_Terminates m2 => Z.leb m1 m2
  | _, _ => false
  end.

Lemma tv_leb_iff : forall v1 v2, tv_leb v1 v2 = true <-> tv_le v1 v2.
Proof.
  intros [m1 | r1 |] [m2 | r2 |]; simpl; try tauto;
    try (split; intro H; [discriminate | contradiction]).
  apply Z.leb_le.
Qed.

Lemma tv_le_refl : forall v, tv_le v v.
Proof. destruct v as [m | r |]; simpl; [lia | exact I | exact I]. Qed.

Lemma tv_le_trans : forall v1 v2 v3, tv_le v1 v2 -> tv_le v2 v3 -> tv_le v1 v3.
Proof.
  intros [m1 | r1 |] [m2 | r2 |] [m3 | r3 |]; simpl; intros H12 H23;
    try exact I; try contradiction; lia.
Qed.

Theorem tv_le_sound : forall v1 v2 steps,
  tv_le v1 v2 -> gamma_verdict v1 steps -> gamma_verdict v2 steps.
Proof.
  intros [m1 | r1 |] [m2 | r2 |] [k |]; simpl; intros Hle Hg;
    try exact I; try contradiction; lia.
Qed.

Definition tv_join (v1 v2 : term_verdict) : term_verdict :=
  match v1, v2 with
  | TV_Unknown r, _ => TV_Unknown r
  | _, TV_Unknown r => TV_Unknown r
  | TV_Terminates m1, TV_Terminates m2 => TV_Terminates (Z.max m1 m2)
  | TV_NonTerm, TV_NonTerm => TV_NonTerm
  | TV_Terminates _, TV_NonTerm => TV_Unknown UR_UnreducedGuard
  | TV_NonTerm, TV_Terminates _ => TV_Unknown UR_UnreducedGuard
  end.

Lemma tv_join_ub_l : forall v1 v2, tv_le v1 (tv_join v1 v2).
Proof. intros [m1 | r1 |] [m2 | r2 |]; simpl; try exact I; lia. Qed.

Lemma tv_join_ub_r : forall v1 v2, tv_le v2 (tv_join v1 v2).
Proof. intros [m1 | r1 |] [m2 | r2 |]; simpl; try exact I; lia. Qed.

Lemma tv_join_lub : forall v1 v2 u,
  tv_le v1 u -> tv_le v2 u -> tv_le (tv_join v1 v2) u.
Proof.
  intros [m1 | r1 |] [m2 | r2 |] [mu | ru |]; simpl; intros H1 H2;
    try exact I; try contradiction; lia.
Qed.

Theorem tv_join_sound_l : forall v1 v2 steps,
  gamma_verdict v1 steps -> gamma_verdict (tv_join v1 v2) steps.
Proof. intros v1 v2 steps Hg. eapply tv_le_sound; [apply tv_join_ub_l | exact Hg]. Qed.

Theorem tv_join_sound_r : forall v1 v2 steps,
  gamma_verdict v2 steps -> gamma_verdict (tv_join v1 v2) steps.
Proof. intros v1 v2 steps Hg. eapply tv_le_sound; [apply tv_join_ub_r | exact Hg]. Qed.

Theorem tv_join_comm_gamma : forall v1 v2 steps,
  gamma_verdict (tv_join v1 v2) steps <-> gamma_verdict (tv_join v2 v1) steps.
Proof. intros [m1 | r1 |] [m2 | r2 |] [k |]; simpl; try tauto; lia. Qed.

Theorem tv_join_assoc_gamma : forall v1 v2 v3 steps,
  gamma_verdict (tv_join (tv_join v1 v2) v3) steps <->
  gamma_verdict (tv_join v1 (tv_join v2 v3)) steps.
Proof. intros [m1 | r1 |] [m2 | r2 |] [m3 | r3 |] [k |]; simpl; try tauto; lia. Qed.

(** ------------------------------------------------------------------------- *)
(** 2. WTO component tree ([wto_elem] / [wto_partition])                      *)
(** ------------------------------------------------------------------------- *)

#[local] Set Warnings "-register-all".

Inductive wto_elem : Type :=
| WtoNode (sid : Z)
| WtoComp (head : loop_id) (body : list wto_elem).

Definition wto_partition : Type := list wto_elem.

Lemma wto_elem_ind' : forall (P : wto_elem -> Prop),
  (forall s, P (WtoNode s)) ->
  (forall h body, Forall P body -> P (WtoComp h body)) ->
  forall e, P e.
Proof.
  intros P Hnode Hcomp.
  refine (
    fix go (e : wto_elem) : P e :=
      match e with
      | WtoNode s => Hnode s
      | WtoComp h body =>
          Hcomp h body
            ((fix go_list (l : list wto_elem) : Forall P l :=
                match l with
                | [] => Forall_nil P
                | x :: xs => Forall_cons x (go x) (go_list xs)
                end) body)
      end).
Qed.

Fixpoint wto_elem_heads (e : wto_elem) : list loop_id :=
  match e with
  | WtoNode _ => []
  | WtoComp h body => h :: flat_map wto_elem_heads body
  end.

Definition wto_heads (p : wto_partition) : list loop_id :=
  flat_map wto_elem_heads p.

Definition wto_has_head (h : loop_id) (p : wto_partition) : bool :=
  mem_Z h (wto_heads p).

Definition wto_no_dup_heads (p : wto_partition) : bool :=
  no_dup_Z (wto_heads p).

Fixpoint wto_elem_depth (e : wto_elem) : nat :=
  match e with
  | WtoNode _ => 0%nat
  | WtoComp _ body =>
      S (fold_right (fun x acc => Nat.max (wto_elem_depth x) acc) 0%nat body)
  end.

Definition wto_depth (p : wto_partition) : nat :=
  fold_right (fun x acc => Nat.max (wto_elem_depth x) acc) 0%nat p.

Fixpoint wto_elem_sids (e : wto_elem) : list Z :=
  match e with
  | WtoNode s => [s]
  | WtoComp h body => h :: flat_map wto_elem_sids body
  end.

Definition wto_all_sids (p : wto_partition) : list Z :=
  flat_map wto_elem_sids p.

Lemma wto_heads_app : forall p1 p2,
  wto_heads (p1 ++ p2) = wto_heads p1 ++ wto_heads p2.
Proof. intros p1 p2. unfold wto_heads. apply flat_map_app. Qed.

Lemma wto_all_sids_app : forall p1 p2,
  wto_all_sids (p1 ++ p2) = wto_all_sids p1 ++ wto_all_sids p2.
Proof. intros p1 p2. unfold wto_all_sids. apply flat_map_app. Qed.

Lemma wto_has_head_iff : forall h p,
  wto_has_head h p = true <-> In h (wto_heads p).
Proof. intros h p. apply mem_Z_iff. Qed.

Lemma wto_heads_in_iff : forall h p,
  In h (wto_heads p) <-> exists e, In e p /\ In h (wto_elem_heads e).
Proof. intros h p. unfold wto_heads. apply in_flat_map. Qed.

Lemma wto_no_dup_heads_NoDup : forall p,
  wto_no_dup_heads p = true <-> NoDup (wto_heads p).
Proof. intro p. apply no_dup_Z_iff. Qed.

Lemma wto_comp_head_mem : forall h body p,
  In (WtoComp h body) p -> In h (wto_heads p).
Proof.
  intros h body p Hin. apply wto_heads_in_iff.
  exists (WtoComp h body). split; [exact Hin | left; reflexivity].
Qed.

Lemma wto_comp_body_heads_mem : forall h body p h',
  In (WtoComp h body) p -> In h' (wto_heads body) -> In h' (wto_heads p).
Proof.
  intros h body p h' Hin Hbh. apply wto_heads_in_iff.
  exists (WtoComp h body). split; [exact Hin | right; exact Hbh].
Qed.

Lemma wto_depth_comp_lt : forall h body p,
  In (WtoComp h body) p -> (wto_depth body < wto_depth p)%nat.
Proof.
  intros h body p.
  induction p as [| e rest IH]; simpl; intro Hin; [contradiction |].
  destruct Hin as [-> | Hr].
  - change (wto_depth (WtoComp h body :: rest))
      with (Nat.max (S (wto_depth body)) (wto_depth rest)).
    eapply Nat.lt_le_trans; [apply Nat.lt_succ_diag_r | apply Nat.le_max_l].
  - change (wto_depth (e :: rest))
      with (Nat.max (wto_elem_depth e) (wto_depth rest)).
    eapply Nat.lt_le_trans; [apply IH; exact Hr | apply Nat.le_max_r].
Qed.

Lemma wto_elem_heads_subset_sids : forall e h,
  In h (wto_elem_heads e) -> In h (wto_elem_sids e).
Proof.
  intro e. induction e using wto_elem_ind'; intros h0 Hin; simpl in *; [contradiction |].
  destruct Hin as [-> | Hbody]; [left; reflexivity | right].
  rewrite in_flat_map in *. destruct Hbody as [x [Hx Hxh]].
  exists x. split; [exact Hx |].
  rewrite Forall_forall in H. apply (H x Hx). exact Hxh.
Qed.

Lemma wto_heads_subset_sids : forall p h,
  In h (wto_heads p) -> In h (wto_all_sids p).
Proof.
  intros p h Hin. unfold wto_heads, wto_all_sids in *.
  rewrite in_flat_map in *. destruct Hin as [e [He Hh]].
  exists e. split; [exact He | apply wto_elem_heads_subset_sids; exact Hh].
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Sound [Gauges_core] [iter_info] upper-bound extraction                 *)
(** ------------------------------------------------------------------------- *)

Definition extract_iter_upper_bound (ii : iter_info) : option Z :=
  match ii with
  | PreciseIteration n =>
      if Z.leb 0 n then Some n else None
  | MultipleIterations nb _ =>
      match gb_lo nb, gb_hi nb with
      | Some lo, Some hi =>
          if andb (Z.leb 0 lo) (Z.leb lo hi) then Some hi else None
      | _, _ => None
      end
  end.

Fixpoint find_loop_iter (l : loop_id) (ls : list (loop_id * iter_info)) : option iter_info :=
  match ls with
  | [] => None
  | (lid, ii) :: rest => if Z.eqb lid l then Some ii else find_loop_iter l rest
  end.

Definition extract_loop_bound (l : loop_id) (gs : gstate_ext) : option Z :=
  match gs with
  | GSTop => None
  | GSVal s =>
      match find_loop_iter l (gs_loops s) with
      | Some ii => extract_iter_upper_bound ii
      | None => None
      end
  end.

Fixpoint find_loop_lam (l : loop_id) (ls : list (loop_id * iter_info)) (lams : list Z)
  : option Z :=
  match ls, lams with
  | (lid, _) :: rest, lam :: lq => if Z.eqb lid l then Some lam else find_loop_lam l rest lq
  | _, _ => None
  end.

Definition merge_observed_bound (b1 b2 : option Z) : option Z :=
  match b1, b2 with
  | Some m1, Some m2 =>
      if andb (Z.leb 0 m1) (Z.leb 0 m2) then Some (Z.max m1 m2) else None
  | _, _ => None
  end.

Fixpoint merge_bound_list (bs : list (option Z)) : option Z :=
  match bs with
  | [] => None
  | b :: [] =>
      match b with
      | Some m => if Z.leb 0 m then Some m else None
      | None => None
      end
  | b :: rest => merge_observed_bound b (merge_bound_list rest)
  end.

Lemma extract_iter_upper_bound_nonneg : forall ii m,
  extract_iter_upper_bound ii = Some m -> 0 <= m.
Proof.
  intros [n | nb coeffs] m H; simpl in H.
  - destruct (Z.leb_spec 0 n); [inversion H; lia | discriminate].
  - destruct (gb_lo nb) as [lo |]; [| discriminate].
    destruct (gb_hi nb) as [hi |]; [| discriminate].
    destruct (0 <=? lo) eqn:H0; destruct (lo <=? hi) eqn:Hlh; simpl in H; try discriminate.
    inversion H; subst m. apply Z.leb_le in H0. apply Z.leb_le in Hlh. lia.
Qed.

Theorem extract_iter_upper_bound_sound : forall ii m lam,
  extract_iter_upper_bound ii = Some m ->
  gamma_lam ii lam ->
  0 <= lam <= m.
Proof.
  intros [n | nb coeffs] m lam Hext [Hlam0 Hgb]; simpl in Hext;
    unfold gamma_gb, nb_of, gb_singleton, IvalSpec.bound_le, IvalSpec.bound_ge in Hgb;
    simpl in Hgb.
  - destruct (Z.leb_spec 0 n); [inversion Hext; subst; lia | discriminate].
  - destruct nb as [[lo |] [hi |]]; simpl in *; try discriminate.
    destruct (0 <=? lo) eqn:H0; destruct (lo <=? hi) eqn:Hlh; simpl in Hext; try discriminate.
    inversion Hext; subst m. apply Z.leb_le in H0. apply Z.leb_le in Hlh. lia.
Qed.

Lemma find_loop_iter_exists_lam : forall l ls lams ii,
  gamma_loops ls lams ->
  find_loop_iter l ls = Some ii ->
  exists lam, find_loop_lam l ls lams = Some lam /\ gamma_lam ii lam.
Proof.
  intros l ls lams ii Hgl. revert ii.
  induction Hgl as [| [lid ii0] lam ls' lams' Hlam Hrest IH]; intros ii Hfind; simpl in *.
  - discriminate.
  - destruct (Z.eqb lid l); [inversion Hfind; subst; exists lam; auto | apply IH; exact Hfind].
Qed.

Lemma find_loop_iter_lam_sound : forall l ls lams ii lam,
  gamma_loops ls lams ->
  find_loop_iter l ls = Some ii ->
  find_loop_lam l ls lams = Some lam ->
  gamma_lam ii lam.
Proof.
  intros l ls lams ii lam Hgl. revert ii lam.
  induction Hgl as [| [lid ii0] lam0 ls' lams' Hlam0 Hrest IH]; intros ii lam Hfi Hfl; simpl in *.
  - discriminate.
  - destruct (Z.eqb lid l); [inversion Hfi; inversion Hfl; subst; exact Hlam0 | eapply IH; eassumption].
Qed.

Lemma extract_loop_bound_nonneg : forall l gs m,
  extract_loop_bound l gs = Some m -> 0 <= m.
Proof.
  intros l [| s] m H; simpl in H; [discriminate |].
  destruct (find_loop_iter l (gs_loops s)) as [ii |]; [eapply extract_iter_upper_bound_nonneg; exact H | discriminate].
Qed.

Theorem extract_loop_bound_sound : forall l gs cs m,
  extract_loop_bound l gs = Some m ->
  gamma_gstate_ext gs cs ->
  match gs with
  | GSTop => False
  | GSVal s =>
      exists lam, find_loop_lam l (gs_loops s) (gc_lams cs) = Some lam /\ 0 <= lam <= m
  end.
Proof.
  intros l [| s] cs m Hext Hg; simpl in Hext; [discriminate |].
  destruct (find_loop_iter l (gs_loops s)) as [ii |] eqn:Hfi; [| discriminate].
  destruct Hg as [Hloops _].
  destruct (find_loop_iter_exists_lam l (gs_loops s) (gc_lams cs) ii Hloops Hfi) as [lam [Hfl Hgl]].
  exists lam. split; [exact Hfl | eapply extract_iter_upper_bound_sound; eassumption].
Qed.

Theorem extract_loop_bound_lam_le : forall l s cs m lam,
  extract_loop_bound l (GSVal s) = Some m ->
  gamma_gstate_ext (GSVal s) cs ->
  find_loop_lam l (gs_loops s) (gc_lams cs) = Some lam ->
  0 <= lam <= m.
Proof.
  intros l s cs m lam Hext [Hloops _] Hfl. simpl in Hext.
  destruct (find_loop_iter l (gs_loops s)) as [ii |] eqn:Hfi; [| discriminate].
  eapply extract_iter_upper_bound_sound; [exact Hext | eapply find_loop_iter_lam_sound; eassumption].
Qed.

Lemma merge_observed_bound_nonneg : forall b1 b2 m,
  merge_observed_bound b1 b2 = Some m -> 0 <= m.
Proof.
  intros [m1 |] [m2 |] m H; simpl in H; try discriminate.
  destruct (0 <=? m1) eqn:H1; destruct (0 <=? m2) eqn:H2; simpl in H; try discriminate.
  inversion H; subst. apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

Lemma merge_observed_bound_sound_l : forall b1 b2 m k,
  merge_observed_bound b1 b2 = Some m ->
  match b1 with Some m1 => 0 <= k <= m1 | None => False end ->
  0 <= k <= m.
Proof.
  intros [m1 |] [m2 |] m k Hm Hk; simpl in Hm; try discriminate.
  destruct (0 <=? m1); destruct (0 <=? m2); simpl in Hm; try discriminate.
  inversion Hm; subst. lia.
Qed.

Lemma merge_observed_bound_sound_r : forall b1 b2 m k,
  merge_observed_bound b1 b2 = Some m ->
  match b2 with Some m2 => 0 <= k <= m2 | None => False end ->
  0 <= k <= m.
Proof.
  intros [m1 |] [m2 |] m k Hm Hk; simpl in Hm; try discriminate.
  destruct (0 <=? m1); destruct (0 <=? m2); simpl in Hm; try discriminate.
  inversion Hm; subst. lia.
Qed.

Lemma merge_bound_list_nonneg : forall bs m,
  merge_bound_list bs = Some m -> 0 <= m.
Proof.
  intros [| b [| b2 rest']] m H; [discriminate | |].
  - simpl in H. destruct b as [m0 |]; [destruct (Z.leb_spec 0 m0); [inversion H; lia | discriminate] | discriminate].
  - change (merge_observed_bound b (merge_bound_list (b2 :: rest')) = Some m) in H.
    eapply merge_observed_bound_nonneg. exact H.
Qed.

Theorem merge_bound_list_sound : forall bs m b,
  merge_bound_list bs = Some m ->
  In b bs ->
  exists m0, b = Some m0 /\ 0 <= m0 <= m.
Proof.
  induction bs as [| b1 rest IH]; intros m b Hm Hin; [contradiction |].
  destruct rest as [| b2 rest'].
  - destruct Hin as [Heq | []]. subst b1. simpl in Hm.
    destruct b as [m0 |]; [destruct (Z.leb_spec 0 m0); [inversion Hm; subst m; exists m0; split; [reflexivity | lia] | discriminate] | discriminate].
  - change (merge_observed_bound b1 (merge_bound_list (b2 :: rest')) = Some m) in Hm.
    destruct b1 as [m1 |]; [| discriminate].
    destruct (merge_bound_list (b2 :: rest')) as [mr |] eqn:Hmr; [| simpl in Hm; discriminate].
    unfold merge_observed_bound in Hm.
    destruct (0 <=? m1) eqn:H1; destruct (0 <=? mr) eqn:H2; simpl in Hm; try discriminate.
    inversion Hm; subst m. apply Z.leb_le in H1. apply Z.leb_le in H2.
    destruct Hin as [Heq | Hrest].
    + subst b. exists m1. split; [reflexivity | lia].
    + destruct (IH mr b eq_refl Hrest) as [m0 [Hb0 Hle0]]. exists m0. split; [exact Hb0 | lia].
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Sound loop classification (Nonterm-first + overflow-taint + recursive) *)
(** ------------------------------------------------------------------------- *)

Definition classify_loop_verdict
    (is_rec_or_partial head_reachable all_exits_unreachable overflow_tainted : bool)
    (bound : option Z) (fallback : unknown_reason) : term_verdict :=
  if is_rec_or_partial then TV_Unknown UR_Recursive
  else if andb head_reachable all_exits_unreachable then TV_NonTerm
  else if overflow_tainted then TV_Unknown UR_OverflowTainted
  else
    match bound with
    | Some m => if Z.leb 0 m then TV_Terminates m else TV_Unknown fallback
    | None => TV_Unknown fallback
    end.

Lemma classify_recursive_never_terminates :
  forall head_r exits_unr ovf bound fb m,
    classify_loop_verdict true head_r exits_unr ovf bound fb <> TV_Terminates m.
Proof. intros head_r exits_unr ovf bound fb m H. discriminate H. Qed.

Lemma classify_nonterm_precedes_bound :
  forall ovf bound fb,
    classify_loop_verdict false true true ovf bound fb = TV_NonTerm.
Proof. intros ovf bound fb. reflexivity. Qed.

Lemma classify_overflow_taint_never_terminates :
  forall is_rec head_r exits_unr bound fb m,
    classify_loop_verdict is_rec head_r exits_unr true bound fb <> TV_Terminates m.
Proof. intros [] [] [] bound fb m H; discriminate H. Qed.

Theorem classify_terminates_implies_guards :
  forall is_rec head_r exits_unr ovf bound fb m,
    classify_loop_verdict is_rec head_r exits_unr ovf bound fb = TV_Terminates m ->
    is_rec = false /\
    ~(head_r = true /\ exits_unr = true) /\
    ovf = false /\
    bound = Some m /\
    0 <= m.
Proof.
  intros is_rec head_r exits_unr ovf bound fb m H. unfold classify_loop_verdict in H.
  destruct is_rec; [discriminate |].
  destruct (head_r && exits_unr) eqn:Hnt; [discriminate |].
  destruct ovf; [discriminate |].
  destruct bound as [m0 |]; [| discriminate].
  destruct (Z.leb_spec 0 m0); [| discriminate].
  inversion H; subst m0. repeat split; try reflexivity; try lia.
  intros [-> ->]. discriminate Hnt.
Qed.

Theorem classify_loop_verdict_sound :
  forall is_rec_or_partial head_reachable all_exits_unreachable overflow_tainted
         bound fallback steps,
    (head_reachable = true -> all_exits_unreachable = true -> steps = None) ->
    (is_rec_or_partial = false ->
     ~(head_reachable = true /\ all_exits_unreachable = true) ->
     overflow_tainted = false ->
     forall m, bound = Some m -> 0 <= m ->
       match steps with Some k => 0 <= k <= m | None => False end) ->
    gamma_verdict
      (classify_loop_verdict is_rec_or_partial head_reachable
         all_exits_unreachable overflow_tainted bound fallback)
      steps.
Proof.
  intros is_rec head_r exits_unr ovf bound fb steps Hnt Hbd. unfold classify_loop_verdict.
  destruct is_rec; [exact I |].
  destruct (head_r && exits_unr) eqn:Hboth.
  - apply andb_true_iff in Hboth. destruct Hboth as [Hr He]. rewrite (Hnt Hr He). exact I.
  - destruct ovf; [exact I |].
    destruct bound as [m |]; [| exact I].
    destruct (Z.leb_spec 0 m) as [Hm0 |]; [| exact I].
    assert (Hnb : ~(head_r = true /\ exits_unr = true)) by (intros [-> ->]; discriminate Hboth).
    specialize (Hbd eq_refl Hnb eq_refl m eq_refl Hm0).
    destruct steps as [k |]; exact Hbd.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Callgraph adjacency, acyclicity, and recursive-node computation        *)
(** ------------------------------------------------------------------------- *)

Definition fn_id : Type := Z.
Definition cg_graph : Type := list (fn_id * list fn_id).

Fixpoint cg_succs (g : cg_graph) (u : fn_id) : list fn_id :=
  match g with
  | [] => []
  | (k, vs) :: rest => if Z.eqb k u then vs ++ cg_succs rest u else cg_succs rest u
  end.

Fixpoint cg_raw_nodes (g : cg_graph) : list fn_id :=
  match g with
  | [] => []
  | (u, vs) :: rest => u :: vs ++ cg_raw_nodes rest
  end.

Definition cg_nodes (g : cg_graph) : list fn_id := dedup_Z (cg_raw_nodes g).

Definition cg_has_edge (g : cg_graph) (u v : fn_id) : Prop := In v (cg_succs g u).

Inductive cg_path_plus (g : cg_graph) : fn_id -> fn_id -> Prop :=
| CG_Step : forall u v, cg_has_edge g u v -> cg_path_plus g u v
| CG_Trans : forall u v w, cg_has_edge g u v -> cg_path_plus g v w -> cg_path_plus g u w.

Definition cg_has_cycle (g : cg_graph) : Prop := exists u, cg_path_plus g u u.

Definition cg_reaches_cycle (g : cg_graph) (u : fn_id) : Prop :=
  cg_path_plus g u u \/ exists w, cg_path_plus g u w /\ cg_path_plus g w w.

Lemma cg_has_edge_iff : forall g u v,
  cg_has_edge g u v <-> exists vs, In (u, vs) g /\ In v vs.
Proof.
  intros g u v. unfold cg_has_edge. induction g as [| [k vs] rest IH]; simpl.
  - split; [contradiction | intros [? [[] _]]].
  - destruct (Z.eqb_spec k u) as [-> | Hne].
    + rewrite in_app_iff, IH. split.
      * intros [Hv | [vs' [Hin Hv]]]; [exists vs; split; [left; reflexivity | exact Hv]
                                      | exists vs'; split; [right; exact Hin | exact Hv]].
      * intros [vs' [[Hp | Hin] Hv]]; [inversion Hp; subst; left; exact Hv
                                      | right; exists vs'; split; assumption].
    + rewrite IH. split.
      * intros [vs' [Hin Hv]]. exists vs'. split; [right; exact Hin | exact Hv].
      * intros [vs' [[Hp | Hin] Hv]]; [inversion Hp; subst; contradiction | exists vs'; split; assumption].
Qed.

Lemma cg_nodes_NoDup : forall g, NoDup (cg_nodes g).
Proof. intro g. apply dedup_Z_NoDup. Qed.

Lemma cg_in_raw_nodes_entry : forall g u vs,
  In (u, vs) g -> In u (cg_raw_nodes g) /\ forall v, In v vs -> In v (cg_raw_nodes g).
Proof.
  induction g as [| [k ks] rest IH]; intros u vs Hin; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hrest].
  - inversion Heq; subst. split; [left; reflexivity | intros v Hv; right; apply in_or_app; left; exact Hv].
  - destruct (IH u vs Hrest) as [Hu Hvs].
    split; [right; apply in_or_app; right; exact Hu | intros v Hv; right; apply in_or_app; right; apply Hvs; exact Hv].
Qed.

Lemma cg_has_edge_in_nodes_l : forall g u v, cg_has_edge g u v -> In u (cg_nodes g).
Proof.
  intros g u v He. apply cg_has_edge_iff in He. destruct He as [vs [Hin _]].
  apply dedup_Z_in_iff. exact (proj1 (cg_in_raw_nodes_entry g u vs Hin)).
Qed.

Lemma cg_has_edge_in_nodes_r : forall g u v, cg_has_edge g u v -> In v (cg_nodes g).
Proof.
  intros g u v He. apply cg_has_edge_iff in He. destruct He as [vs [Hin Hv]].
  apply dedup_Z_in_iff. exact (proj2 (cg_in_raw_nodes_entry g u vs Hin) v Hv).
Qed.

Lemma cg_path_plus_in_nodes_l : forall g u w, cg_path_plus g u w -> In u (cg_nodes g).
Proof. intros g u w Hp. destruct Hp; eapply cg_has_edge_in_nodes_l; eassumption. Qed.

Fixpoint rank_lookup (ranks : list (fn_id * Z)) (u : fn_id) : option Z :=
  match ranks with
  | [] => None
  | (k, r) :: rest => if Z.eqb k u then Some r else rank_lookup rest u
  end.

Definition cg_check_edge_rank (ranks : list (fn_id * Z)) (u v : fn_id) : bool :=
  match rank_lookup ranks u, rank_lookup ranks v with
  | Some ru, Some rv => andb (Z.leb 0 rv) (Z.ltb rv ru)
  | _, _ => false
  end.

Definition cg_verify_ranks (g : cg_graph) (ranks : list (fn_id * Z)) : bool :=
  forallb (fun entry =>
    forallb (fun v => cg_check_edge_rank ranks (fst entry) v) (snd entry)) g.

Theorem cg_verify_ranks_sound : forall g ranks u v,
  cg_verify_ranks g ranks = true ->
  cg_has_edge g u v ->
  exists ru rv,
    rank_lookup ranks u = Some ru /\ rank_lookup ranks v = Some rv /\ 0 <= rv /\ rv < ru.
Proof.
  intros g ranks u v Hver He. apply cg_has_edge_iff in He. destruct He as [vs [Hin Hv]].
  unfold cg_verify_ranks in Hver. rewrite forallb_forall in Hver.
  specialize (Hver (u, vs) Hin). simpl in Hver. rewrite forallb_forall in Hver.
  specialize (Hver v Hv). unfold cg_check_edge_rank in Hver.
  destruct (rank_lookup ranks u) as [ru |] eqn:Hu; [| discriminate].
  destruct (rank_lookup ranks v) as [rv |] eqn:Hrv; [| discriminate].
  apply andb_true_iff in Hver. destruct Hver as [H0 Hlt].
  apply Z.leb_le in H0. apply Z.ltb_lt in Hlt. exists ru, rv. repeat split; assumption.
Qed.

Lemma cg_verify_ranks_path_strict : forall g ranks u w,
  cg_verify_ranks g ranks = true ->
  cg_path_plus g u w ->
  exists ru rw, rank_lookup ranks u = Some ru /\ rank_lookup ranks w = Some rw /\ rw < ru.
Proof.
  intros g ranks u w Hver Hp. induction Hp as [u v He | u v w He Hrest IH].
  - destruct (cg_verify_ranks_sound g ranks u v Hver He) as [ru [rv [Hu [Hv [_ Hlt]]]]].
    exists ru, rv. repeat split; assumption.
  - destruct (cg_verify_ranks_sound g ranks u v Hver He) as [ru [rv [Hu [Hv [_ Hlt1]]]]].
    destruct IH as [rv' [rw [Hv' [Hw Hlt2]]]].
    rewrite Hv in Hv'. inversion Hv'; subst. exists ru, rw. repeat split; [exact Hu | exact Hw | lia].
Qed.

Theorem cg_verify_ranks_no_cycle : forall g ranks,
  cg_verify_ranks g ranks = true -> ~ cg_has_cycle g.
Proof.
  intros g ranks Hver [u Hcyc].
  destruct (cg_verify_ranks_path_strict g ranks u u Hver Hcyc) as [ru [ru' [H1 [H2 Hlt]]]].
  rewrite H1 in H2. inversion H2; subst. lia.
Qed.

Definition cg_all_succs_ranked (g : cg_graph) (acc : list (fn_id * Z)) (u : fn_id) : bool :=
  forallb (fun v => match rank_lookup acc v with Some _ => true | None => false end)
          (cg_succs g u).

Definition cg_peel_step (g : cg_graph) (nodes : list fn_id) (round : Z)
    (acc : list (fn_id * Z)) : list (fn_id * Z) :=
  let newly :=
    filter (fun u =>
      match rank_lookup acc u with
      | Some _ => false
      | None => cg_all_succs_ranked g acc u
      end) nodes in
  map (fun u => (u, round)) newly ++ acc.

Fixpoint cg_peel_loop (g : cg_graph) (nodes : list fn_id) (fuel : nat)
    (round : Z) (acc : list (fn_id * Z)) : list (fn_id * Z) :=
  match fuel with
  | O => acc
  | S fuel' => cg_peel_loop g nodes fuel' (round + 1) (cg_peel_step g nodes round acc)
  end.

Definition cg_leaf_peel (g : cg_graph) : list (fn_id * Z) :=
  let nodes := cg_nodes g in
  cg_peel_loop g nodes (List.length nodes) 0 [].

Definition cg_compute_ranks (g : cg_graph) : option (list (fn_id * Z)) :=
  let nodes := cg_nodes g in
  let ranks := cg_leaf_peel g in
  if forallb (fun u => match rank_lookup ranks u with Some _ => true | None => false end) nodes
  then Some ranks
  else None.

Definition cg_is_acyclic (g : cg_graph) : bool :=
  match cg_compute_ranks g with
  | Some r => cg_verify_ranks g r
  | None => false
  end.

Definition cg_recursive_nodes (g : cg_graph) : list fn_id :=
  let nodes := cg_nodes g in
  let ranks := cg_leaf_peel g in
  filter (fun u => match rank_lookup ranks u with Some _ => false | None => true end) nodes.

Definition cg_is_recursive_node (g : cg_graph) (u : fn_id) : bool :=
  mem_Z u (cg_recursive_nodes g).

Lemma cg_is_recursive_node_iff : forall g u,
  cg_is_recursive_node g u = true <-> In u (cg_recursive_nodes g).
Proof. intros g u. apply mem_Z_iff. Qed.

Lemma rank_lookup_app_some : forall l1 l2 u r,
  rank_lookup l1 u = Some r -> rank_lookup (l1 ++ l2) u = Some r.
Proof.
  induction l1 as [| [k rk] rest IH]; intros l2 u r H; simpl in *; [discriminate |].
  destruct (Z.eqb k u); [exact H | apply IH; exact H].
Qed.

Lemma rank_lookup_app_none : forall l1 l2 u,
  rank_lookup l1 u = None -> rank_lookup (l1 ++ l2) u = rank_lookup l2 u.
Proof.
  induction l1 as [| [k rk] rest IH]; intros l2 u H; simpl in *; [reflexivity |].
  destruct (Z.eqb k u); [discriminate | apply IH; exact H].
Qed.

Lemma rank_lookup_map_const_in : forall l r u,
  In u l -> rank_lookup (map (fun x => (x, r)) l) u = Some r.
Proof.
  induction l as [| x xs IH]; intros r u Hin; simpl in *; [contradiction |].
  destruct (Z.eqb_spec x u); [reflexivity | destruct Hin; [contradiction | apply IH; assumption]].
Qed.

Lemma rank_lookup_map_const_notin : forall l r u,
  ~ In u l -> rank_lookup (map (fun x => (x, r)) l) u = None.
Proof.
  induction l as [| x xs IH]; intros r u Hnin; simpl in *; [reflexivity |].
  destruct (Z.eqb_spec x u) as [-> |]; [exfalso; apply Hnin; left; reflexivity |].
  apply IH. intro Hxs. apply Hnin. right. exact Hxs.
Qed.

Definition cg_peel_inv (g : cg_graph) (round : Z) (acc : list (fn_id * Z)) : Prop :=
  0 <= round /\
  (forall u ru, rank_lookup acc u = Some ru -> 0 <= ru /\ ru < round) /\
  (forall u ru v,
     rank_lookup acc u = Some ru -> cg_has_edge g u v ->
     exists rv, rank_lookup acc v = Some rv /\ 0 <= rv /\ rv < ru).

Lemma cg_peel_step_preserves_inv : forall g nodes round acc,
  cg_peel_inv g round acc ->
  cg_peel_inv g (round + 1) (cg_peel_step g nodes round acc).
Proof.
  intros g nodes round acc [Hround [Hlt_round Hstrict]]. unfold cg_peel_step.
  set (newly := filter (fun u =>
    match rank_lookup acc u with Some _ => false | None => cg_all_succs_ranked g acc u end) nodes).
  assert (Hnotin : forall x, rank_lookup acc x <> None -> ~ In x newly).
  { intros x Hsome Hin. apply filter_In in Hin. destruct Hin as [_ Hc].
    destruct (rank_lookup acc x); [discriminate | contradiction]. }
  split; [lia | split].
  - intros u ru Hu. destruct (in_dec Z.eq_dec u newly) as [Hin | Hnin].
    + rewrite rank_lookup_app_some with (r := round) in Hu;
        [inversion Hu; lia | apply rank_lookup_map_const_in; exact Hin].
    + rewrite rank_lookup_app_none in Hu; [| apply rank_lookup_map_const_notin; exact Hnin].
      destruct (Hlt_round u ru Hu). lia.
  - intros u ru v Hu Hedge. destruct (in_dec Z.eq_dec u newly) as [Hin | Hnin].
    + rewrite rank_lookup_app_some with (r := round) in Hu;
        [inversion Hu; subst ru | apply rank_lookup_map_const_in; exact Hin].
      apply filter_In in Hin. destruct Hin as [_ Hc].
      destruct (rank_lookup acc u); [discriminate |].
      unfold cg_all_succs_ranked in Hc. rewrite forallb_forall in Hc. specialize (Hc v Hedge).
      destruct (rank_lookup acc v) as [rv |] eqn:Hrv; [| discriminate].
      destruct (Hlt_round v rv Hrv). exists rv. repeat split; try lia.
      rewrite rank_lookup_app_none; [exact Hrv |].
      apply rank_lookup_map_const_notin. apply Hnotin. rewrite Hrv. discriminate.
    + rewrite rank_lookup_app_none in Hu; [| apply rank_lookup_map_const_notin; exact Hnin].
      destruct (Hstrict u ru v Hu Hedge) as [rv [Hrv [Hv0 Hvlt]]].
      exists rv. repeat split; try lia.
      rewrite rank_lookup_app_none; [exact Hrv |].
      apply rank_lookup_map_const_notin. apply Hnotin. rewrite Hrv. discriminate.
Qed.

Lemma cg_peel_loop_preserves_inv : forall g nodes fuel round acc,
  cg_peel_inv g round acc ->
  exists final_round, cg_peel_inv g final_round (cg_peel_loop g nodes fuel round acc).
Proof.
  intros g nodes fuel. induction fuel as [| fuel' IH]; intros round acc Hinv; simpl.
  - exists round. exact Hinv.
  - apply IH. apply cg_peel_step_preserves_inv. exact Hinv.
Qed.

Theorem cg_leaf_peel_rank_strict : forall g u ru v,
  rank_lookup (cg_leaf_peel g) u = Some ru ->
  cg_has_edge g u v ->
  exists rv, rank_lookup (cg_leaf_peel g) v = Some rv /\ 0 <= rv /\ rv < ru.
Proof.
  intros g u ru v Hu Hedge. unfold cg_leaf_peel in *.
  assert (Hinit : cg_peel_inv g 0 []).
  { split; [lia | split; [intros ? ? H; discriminate H | intros ? ? ? H; discriminate H]]. }
  destruct (cg_peel_loop_preserves_inv g (cg_nodes g) (List.length (cg_nodes g)) 0 [] Hinit)
    as [_ [_ [_ Hstrict]]].
  eapply Hstrict; eassumption.
Qed.

Lemma cg_leaf_peel_path_strict : forall g u w ru,
  rank_lookup (cg_leaf_peel g) u = Some ru ->
  cg_path_plus g u w ->
  exists rw, rank_lookup (cg_leaf_peel g) w = Some rw /\ 0 <= rw /\ rw < ru.
Proof.
  intros g u w ru Hu Hp. revert ru Hu.
  induction Hp as [u v He | u v w He Hrest IH]; intros ru Hu.
  - eapply cg_leaf_peel_rank_strict; eassumption.
  - destruct (cg_leaf_peel_rank_strict g u ru v Hu He) as [rv [Hrv [_ Hlt1]]].
    destruct (IH rv Hrv) as [rw [Hrw [Hrw0 Hlt2]]].
    exists rw. repeat split; [exact Hrw | exact Hrw0 | lia].
Qed.

Theorem cg_ranked_cannot_reach_cycle : forall g u ru,
  rank_lookup (cg_leaf_peel g) u = Some ru ->
  ~ cg_reaches_cycle g u.
Proof.
  intros g u ru Hu [Hself | [w [Huw Hww]]].
  - destruct (cg_leaf_peel_path_strict g u u ru Hu Hself) as [ru' [Hu' [_ Hlt]]].
    rewrite Hu in Hu'. inversion Hu'; subst. lia.
  - destruct (cg_leaf_peel_path_strict g u w ru Hu Huw) as [rw [Hrw _]].
    destruct (cg_leaf_peel_path_strict g w w rw Hrw Hww) as [rw' [Hrw' [_ Hlt]]].
    rewrite Hrw in Hrw'. inversion Hrw'; subst. lia.
Qed.

Theorem cg_reaches_cycle_in_recursive_nodes : forall g u,
  cg_reaches_cycle g u -> In u (cg_recursive_nodes g).
Proof.
  intros g u Hrc. unfold cg_recursive_nodes. apply filter_In. split.
  - destruct Hrc as [Hself | [w [Huw _]]]; eapply cg_path_plus_in_nodes_l; eassumption.
  - destruct (rank_lookup (cg_leaf_peel g) u) as [ru |] eqn:Hu; [| reflexivity].
    exfalso. eapply cg_ranked_cannot_reach_cycle; eassumption.
Qed.

Theorem cg_is_acyclic_no_cycle : forall g,
  cg_is_acyclic g = true -> ~ cg_has_cycle g.
Proof.
  intros g Hacyc. unfold cg_is_acyclic in Hacyc.
  destruct (cg_compute_ranks g) as [r |]; [eapply cg_verify_ranks_no_cycle; exact Hacyc | discriminate].
Qed.

Theorem cg_is_acyclic_no_self_loop : forall g u,
  cg_is_acyclic g = true -> ~ cg_has_edge g u u.
Proof.
  intros g u Hacyc He. apply (cg_is_acyclic_no_cycle g Hacyc). exists u. apply CG_Step. exact He.
Qed.

Theorem cg_recursive_nodes_catches_mutual_rec : forall g u v,
  cg_has_edge g u v ->
  cg_has_edge g v u ->
  In u (cg_recursive_nodes g) /\ In v (cg_recursive_nodes g) /\ cg_is_acyclic g = false.
Proof.
  intros g u v Huv Hvu.
  assert (Huu : cg_path_plus g u u) by (eapply CG_Trans; [exact Huv | apply CG_Step; exact Hvu]).
  assert (Hvv : cg_path_plus g v v) by (eapply CG_Trans; [exact Hvu | apply CG_Step; exact Huv]).
  repeat split.
  - apply cg_reaches_cycle_in_recursive_nodes. left. exact Huu.
  - apply cg_reaches_cycle_in_recursive_nodes. left. exact Hvv.
  - destruct (cg_is_acyclic g) eqn:Ha; [exfalso; apply (cg_is_acyclic_no_cycle g Ha); exists u; exact Huu | reflexivity].
Qed.
