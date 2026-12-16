From Stdlib Require Import ZArith Lia Bool List Arith Wf_nat.
From GaugesVerified Require Import GaugesTypes GaugesBounds GaugesLattice.
From GaugesTermVerified Require Import TermTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Well-founded lexicographic WTO counter measure (Lex_WTO), mixed-radix     *)
(** step-count ranking, interprocedural acyclic callgraph composition,        *)
(** function-level termination verdict composition, and verified ACSL         *)
(** loop variant emission for GaugesTerm_core.                                *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 0. Generic constructive well-foundedness helpers (zero axioms)            *)
(** ------------------------------------------------------------------------- *)

Lemma wf_inverse_image : forall (A B : Type) (R : B -> B -> Prop) (f : A -> B),
  well_founded R ->
  well_founded (fun x y => R (f x) (f y)).
Proof.
  intros A B R f Hwf a.
  remember (f a) as b eqn:Heq.
  revert a Heq.
  induction (Hwf b) as [b _ IH].
  intros a Heq.
  constructor. intros a' Hstep.
  subst b.
  exact (IH (f a') Hstep a' eq_refl).
Qed.

Lemma wf_incl : forall (A : Type) (R1 R2 : A -> A -> Prop),
  (forall x y, R1 x y -> R2 x y) ->
  well_founded R2 ->
  well_founded R1.
Proof.
  intros A R1 R2 Hincl Hwf a.
  induction (Hwf a) as [x _ IH].
  constructor. intros y Hxy.
  exact (IH y (Hincl y x Hxy)).
Qed.

Lemma wf_no_infinite_chain : forall (A : Type) (R : A -> A -> Prop),
  well_founded R ->
  ~ exists tr : nat -> A, forall n, R (tr (S n)) (tr n).
Proof.
  intros A R Hwf [tr Hstep].
  assert (Hacc_elim : forall x, Acc R x -> forall n, tr n = x -> False).
  { intros x Hacc. induction Hacc as [x _ IH].
    intros n Heq.
    apply (IH (tr (S n))) with (n := S n).
    - rewrite <- Heq. exact (Hstep n).
    - reflexivity. }
  exact (Hacc_elim (tr 0%nat) (Hwf (tr 0%nat)) 0%nat eq_refl).
Qed.

(** ------------------------------------------------------------------------- *)
(** 1. Bounded WTO counter vectors and well-founded lexicographic measure     *)
(** ------------------------------------------------------------------------- *)

Definition wto_bounds_valid (bounds : list Z) : Prop :=
  Forall (fun m => 0 <= m) bounds.

Definition wto_counters_valid (bounds c : list Z) : Prop :=
  Forall2 (fun m k => 0 <= k <= m) bounds c.

Lemma wto_counters_valid_length : forall bounds c,
  wto_counters_valid bounds c -> List.length c = List.length bounds.
Proof.
  intros bounds c Hv.
  induction Hv; simpl; [reflexivity | f_equal; exact IHHv].
Qed.

Lemma wto_counters_valid_bounds : forall bounds c,
  wto_counters_valid bounds c -> wto_bounds_valid bounds.
Proof.
  intros bounds c Hv.
  induction Hv; constructor; [lia | exact IHHv].
Qed.

Lemma wto_counters_valid_nth : forall bounds c idx m k,
  wto_counters_valid bounds c ->
  nth_error bounds idx = Some m ->
  nth_error c idx = Some k ->
  0 <= k <= m.
Proof.
  intros bounds c idx m k Hv.
  revert idx m k.
  induction Hv as [| b v bs cs Hbv Hrest IH]; intros [| idx'] m k Hb Hc; simpl in *.
  - discriminate.
  - discriminate.
  - inversion Hb; inversion Hc; subst. exact Hbv.
  - exact (IH idx' m k Hb Hc).
Qed.

Fixpoint lex_remaining (bounds c : list Z) : list nat :=
  match bounds, c with
  | m :: bs, k :: cs => Z.to_nat (m - k) :: lex_remaining bs cs
  | _, _ => []
  end.

Lemma lex_remaining_length : forall bounds c,
  List.length c = List.length bounds ->
  List.length (lex_remaining bounds c) = List.length bounds.
Proof.
  induction bounds as [| m bs IH]; intros [| k cs] Hlen; simpl in *;
    try reflexivity; try discriminate.
  f_equal. apply IH. lia.
Qed.

Inductive lex_nat_lt : list nat -> list nat -> Prop :=
| LexHead : forall x y xs ys,
    (x < y)%nat ->
    List.length xs = List.length ys ->
    lex_nat_lt (x :: xs) (y :: ys)
| LexTail : forall x xs ys,
    lex_nat_lt xs ys ->
    lex_nat_lt (x :: xs) (x :: ys).

Lemma lex_nat_lt_length : forall l1 l2,
  lex_nat_lt l1 l2 -> List.length l1 = List.length l2.
Proof.
  intros l1 l2 Hlt.
  induction Hlt; simpl; f_equal; assumption.
Qed.

Theorem wf_lex_nat_fixed : forall n : nat,
  well_founded (fun l1 l2 => List.length l1 = n /\ List.length l2 = n /\ lex_nat_lt l1 l2).
Proof.
  induction n as [| n' IHn].
  - intro l2. constructor. intros l1 [_ [Hl2 Hlt]].
    destruct l2; simpl in Hl2; [inversion Hlt | discriminate].
  - intro l2.
    destruct l2 as [| x xs].
    + constructor. intros l1 [_ [Hl2 _]]. simpl in Hl2. discriminate.
    + destruct (Nat.eq_dec (List.length xs) n') as [Hxs | Hne].
      * revert xs Hxs.
        induction x as [x IHx] using lt_wf_ind.
        intros xs Hxs.
        generalize (IHn xs). intro Hacc.
        revert Hxs.
        induction Hacc as [xs _ IHxs].
        intro Hxs.
        constructor. intros l1 [Hl1 [Hl2 Hlt]].
        inversion Hlt as [y0 x0 ys0 xs0 Hxy Hlen_eq Heql1 Heql2 | x0 ys0 xs0 Hsub Heql1 Heql2].
        -- inversion Heql2; subst x0 xs0 l1.
           apply IHx; [exact Hxy | simpl in Hl1; lia].
        -- inversion Heql2; subst x0 xs0 l1.
           apply (IHxs ys0).
           ++ split; [simpl in Hl1; lia | split; [exact Hxs | exact Hsub]].
           ++ simpl in Hl1; lia.
      * constructor. intros l1 [_ [Hl2 _]]. simpl in Hl2. lia.
Qed.

(** Concrete WTO counter transition step:
    all outer counters [< idx] stay unchanged, counter at [idx] strictly
    increases within [0 .. M_idx], and inner counters [> idx] may reset
    freely within their bounds [0 .. M_j]. *)
Definition wto_counter_step (bounds c c' : list Z) : Prop :=
  wto_counters_valid bounds c /\
  wto_counters_valid bounds c' /\
  exists idx m k k',
    nth_error bounds idx = Some m /\
    nth_error c idx = Some k /\
    nth_error c' idx = Some k' /\
    k < k' /\
    (forall j, (j < idx)%nat -> nth_error c j = nth_error c' j).

Theorem wto_counter_step_lex_remaining : forall bounds c c',
  wto_counter_step bounds c c' ->
  lex_nat_lt (lex_remaining bounds c') (lex_remaining bounds c).
Proof.
  intros bounds c c' [Hv [Hv' [idx [m [k [k' [Hb [Hc [Hc' [Hlt Hout]]]]]]]]]].
  revert bounds c c' Hv Hv' Hb Hc Hc' Hout.
  induction idx as [| idx' IH]; intros bounds c c' Hv Hv' Hb Hc Hc' Hout.
  - destruct bounds as [| m0 bs]; [simpl in Hb; discriminate |].
    destruct c as [| k0 cs]; [simpl in Hc; discriminate |].
    destruct c' as [| k0' cs']; [simpl in Hc'; discriminate |].
    simpl in Hb, Hc, Hc'.
    inversion Hb; inversion Hc; inversion Hc'; subst m0 k0 k0'.
    inversion Hv; subst. inversion Hv'; subst.
    simpl. apply LexHead.
    + lia.
    + rewrite !lex_remaining_length; [reflexivity | |].
      * apply wto_counters_valid_length. assumption.
      * apply wto_counters_valid_length. assumption.
  - destruct bounds as [| m0 bs]; [simpl in Hb; discriminate |].
    destruct c as [| k0 cs]; [simpl in Hc; discriminate |].
    destruct c' as [| k0' cs']; [simpl in Hc'; discriminate |].
    simpl in Hb, Hc, Hc'.
    assert (Heq0 : k0 = k0').
    { specialize (Hout 0%nat (Nat.lt_0_succ idx')). simpl in Hout.
      inversion Hout. reflexivity. }
    subst k0'.
    inversion Hv; subst. inversion Hv'; subst.
    simpl. apply LexTail.
    eapply IH; try eassumption.
    intros j Hj.
    specialize (Hout (S j) (proj1 (Nat.succ_lt_mono j idx') Hj)).
    exact Hout.
Qed.

(** Explicit finite mixed-radix step-count bound and rank in [nat]. *)
Fixpoint wto_max_steps (bounds : list Z) : nat :=
  match bounds with
  | [] => 1%nat
  | m :: bs => (S (Z.to_nat m) * wto_max_steps bs)%nat
  end.

Fixpoint wto_step_rank (bounds c : list Z) : nat :=
  match bounds, c with
  | m :: bs, k :: cs =>
      (Z.to_nat (m - k) * wto_max_steps bs + wto_step_rank bs cs)%nat
  | _, _ => 0%nat
  end.

Lemma wto_max_steps_pos : forall bounds, (1 <= wto_max_steps bounds)%nat.
Proof.
  induction bounds as [| m bs IH]; simpl; [lia | nia].
Qed.

Theorem wto_bounded_steps_finite : forall bounds c,
  wto_counters_valid bounds c ->
  (wto_step_rank bounds c < wto_max_steps bounds)%nat.
Proof.
  intros bounds c Hv.
  induction Hv as [| m k bs cs Hmk Hrest IH]; simpl; [lia |].
  assert (Hle : (Z.to_nat (m - k) <= Z.to_nat m)%nat) by lia.
  nia.
Qed.

Theorem wto_step_rank_decreases : forall bounds c c',
  wto_counter_step bounds c c' ->
  (wto_step_rank bounds c' < wto_step_rank bounds c)%nat.
Proof.
  intros bounds c c' [Hv [Hv' [idx [m [k [k' [Hb [Hc [Hc' [Hlt Hout]]]]]]]]]].
  revert bounds c c' Hv Hv' Hb Hc Hc' Hout.
  induction idx as [| idx' IH]; intros bounds c c' Hv Hv' Hb Hc Hc' Hout.
  - destruct bounds as [| m0 bs]; [simpl in Hb; discriminate |].
    destruct c as [| k0 cs]; [simpl in Hc; discriminate |].
    destruct c' as [| k0' cs']; [simpl in Hc'; discriminate |].
    simpl in Hb, Hc, Hc'.
    inversion Hb; inversion Hc; inversion Hc'; subst m0 k0 k0'.
    inversion Hv; subst. inversion Hv'; subst.
    simpl.
    assert (Hfin : (wto_step_rank bs cs' < wto_max_steps bs)%nat)
      by (apply wto_bounded_steps_finite; assumption).
    assert (Hrem : (S (Z.to_nat (m - k')) <= Z.to_nat (m - k))%nat) by lia.
    nia.
  - destruct bounds as [| m0 bs]; [simpl in Hb; discriminate |].
    destruct c as [| k0 cs]; [simpl in Hc; discriminate |].
    destruct c' as [| k0' cs']; [simpl in Hc'; discriminate |].
    simpl in Hb, Hc, Hc'.
    assert (Heq0 : k0 = k0').
    { specialize (Hout 0%nat (Nat.lt_0_succ idx')). simpl in Hout.
      inversion Hout. reflexivity. }
    subst k0'.
    inversion Hv; subst. inversion Hv'; subst.
    simpl.
    assert (Hsub : (wto_step_rank bs cs' < wto_step_rank bs cs)%nat).
    { eapply IH; try eassumption.
      intros j Hj.
      exact (Hout (S j) (proj1 (Nat.succ_lt_mono j idx') Hj)). }
    lia.
Qed.

Theorem wto_bounded_counters_wf : forall bounds : list Z,
  well_founded (fun c' c => wto_counter_step bounds c c').
Proof.
  intro bounds.
  eapply wf_incl.
  - intros c' c Hstep. exact (wto_step_rank_decreases bounds c c' Hstep).
  - apply wf_inverse_image. exact lt_wf.
Qed.

Theorem wto_no_infinite_trace : forall bounds : list Z,
  ~ exists tr : nat -> list Z, forall n, wto_counter_step bounds (tr n) (tr (S n)).
Proof.
  intro bounds.
  apply (wf_no_infinite_chain (list Z) (fun c' c => wto_counter_step bounds c c')).
  exact (wto_bounded_counters_wf bounds).
Qed.

(** Computable Z-valued mixed-radix step-count bound and rank (for fast
    Zarith extraction without unary [nat] conversion). *)
Fixpoint wto_max_steps_Z (bounds : list Z) : Z :=
  match bounds with
  | [] => 1
  | m :: bs => (Z.max 0 m + 1) * wto_max_steps_Z bs
  end.

Fixpoint wto_step_rank_Z (bounds c : list Z) : Z :=
  match bounds, c with
  | m :: bs, k :: cs =>
      Z.max 0 (m - k) * wto_max_steps_Z bs + wto_step_rank_Z bs cs
  | _, _ => 0
  end.

Lemma wto_max_steps_Z_pos : forall bounds, 1 <= wto_max_steps_Z bounds.
Proof.
  induction bounds as [| m bs IH]; simpl; [lia | nia].
Qed.

Lemma wto_step_rank_Z_nonneg : forall bounds c, 0 <= wto_step_rank_Z bounds c.
Proof.
  induction bounds as [| m bs IH]; intros [| k cs]; simpl; try lia.
  pose proof (wto_max_steps_Z_pos bs).
  pose proof (IH cs).
  nia.
Qed.

Lemma wto_max_steps_Z_eq : forall bounds,
  wto_bounds_valid bounds ->
  wto_max_steps_Z bounds = Z.of_nat (wto_max_steps bounds).
Proof.
  intros bounds Hv.
  induction Hv as [| m bs Hm Hrest IH]; [reflexivity |].
  change (wto_max_steps_Z (m :: bs)) with ((Z.max 0 m + 1) * wto_max_steps_Z bs).
  change (wto_max_steps (m :: bs)) with ((S (Z.to_nat m) * wto_max_steps bs)%nat).
  rewrite Nat2Z.inj_mul, Nat2Z.inj_succ, Z2Nat.id by lia.
  rewrite IH. replace (Z.max 0 m) with m by lia. lia.
Qed.

Lemma wto_step_rank_Z_eq : forall bounds c,
  wto_counters_valid bounds c ->
  wto_step_rank_Z bounds c = Z.of_nat (wto_step_rank bounds c).
Proof.
  intros bounds c Hv.
  induction Hv as [| m k bs cs Hmk Hrest IH]; [reflexivity |].
  change (wto_step_rank_Z (m :: bs) (k :: cs))
    with (Z.max 0 (m - k) * wto_max_steps_Z bs + wto_step_rank_Z bs cs).
  change (wto_step_rank (m :: bs) (k :: cs))
    with ((Z.to_nat (m - k) * wto_max_steps bs + wto_step_rank bs cs)%nat).
  rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Z2Nat.id by lia.
  rewrite IH, wto_max_steps_Z_eq by (eapply wto_counters_valid_bounds; exact Hrest).
  replace (Z.max 0 (m - k)) with (m - k) by lia. lia.
Qed.

Theorem wto_step_rank_Z_lt_max : forall bounds c,
  wto_counters_valid bounds c ->
  0 <= wto_step_rank_Z bounds c < wto_max_steps_Z bounds.
Proof.
  intros bounds c Hv.
  rewrite wto_step_rank_Z_eq by exact Hv.
  rewrite wto_max_steps_Z_eq by (eapply wto_counters_valid_bounds; exact Hv).
  pose proof (wto_bounded_steps_finite bounds c Hv).
  lia.
Qed.

Theorem wto_step_rank_Z_decreases : forall bounds c c',
  wto_counter_step bounds c c' ->
  0 <= wto_step_rank_Z bounds c' < wto_step_rank_Z bounds c.
Proof.
  intros bounds c c' Hstep.
  destruct Hstep as [Hv [Hv' Hex]].
  assert (Hfull : wto_counter_step bounds c c') by (repeat split; assumption).
  rewrite (wto_step_rank_Z_eq bounds c Hv).
  rewrite (wto_step_rank_Z_eq bounds c' Hv').
  pose proof (wto_step_rank_decreases bounds c c' Hfull).
  lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Interprocedural acyclic callgraph composition                          *)
(** ------------------------------------------------------------------------- *)

Definition interproc_state : Type := (fn_id * list Z)%type.

Inductive interproc_step (g : cg_graph) (bounds_of : fn_id -> list Z)
  : interproc_state -> interproc_state -> Prop :=
| IP_Intra : forall f c c',
    wto_counter_step (bounds_of f) c c' ->
    interproc_step g bounds_of (f, c) (f, c')
| IP_Call : forall f c f' c',
    cg_has_edge g f f' ->
    wto_counters_valid (bounds_of f) c ->
    wto_counters_valid (bounds_of f') c' ->
    interproc_step g bounds_of (f, c) (f', c').

Definition fn_rank_nat (ranks : list (fn_id * Z)) (f : fn_id) : nat :=
  match rank_lookup ranks f with
  | Some r => Z.to_nat r
  | None => 0%nat
  end.

Definition lex_nat_pair (p1 p2 : nat * nat) : Prop :=
  (fst p1 < fst p2)%nat \/ (fst p1 = fst p2 /\ (snd p1 < snd p2)%nat).

Lemma wf_lex_nat_pair : well_founded lex_nat_pair.
Proof.
  intros [a b]. revert b.
  induction a as [a IHa] using lt_wf_ind.
  intro b.
  induction b as [b IHb] using lt_wf_ind.
  constructor. intros [a' b'] [Hlt | [Heq Hlt]]; simpl in *.
  - exact (IHa a' Hlt b').
  - subst a'. exact (IHb b' Hlt).
Qed.

Definition interproc_measure
    (ranks : list (fn_id * Z)) (bounds_of : fn_id -> list Z)
    (s : interproc_state) : nat * nat :=
  (fn_rank_nat ranks (fst s), wto_step_rank (bounds_of (fst s)) (snd s)).

Lemma interproc_step_measure_decreases : forall g ranks bounds_of s s',
  cg_verify_ranks g ranks = true ->
  interproc_step g bounds_of s s' ->
  lex_nat_pair (interproc_measure ranks bounds_of s')
               (interproc_measure ranks bounds_of s).
Proof.
  intros g ranks bounds_of s s' Hver Hstep.
  destruct Hstep as [f c c' Hwto | f c f' c' Hedge _ _].
  - right. unfold interproc_measure; simpl. split; [reflexivity |].
    exact (wto_step_rank_decreases (bounds_of f) c c' Hwto).
  - left. unfold interproc_measure, fn_rank_nat; simpl.
    destruct (cg_verify_ranks_sound g ranks f f' Hver Hedge)
      as [rf [rf' [Hf [Hf' [H0 Hlt]]]]].
    rewrite Hf, Hf'. lia.
Qed.

Theorem interproc_ranks_term : forall g ranks bounds_of,
  cg_verify_ranks g ranks = true ->
  well_founded (fun s' s => interproc_step g bounds_of s s').
Proof.
  intros g ranks bounds_of Hver.
  eapply wf_incl.
  - intros s' s Hstep.
    exact (interproc_step_measure_decreases g ranks bounds_of s s' Hver Hstep).
  - apply wf_inverse_image. exact wf_lex_nat_pair.
Qed.

Theorem interproc_acyclic_term : forall g bounds_of,
  cg_is_acyclic g = true ->
  well_founded (fun s' s => interproc_step g bounds_of s s').
Proof.
  intros g bounds_of Hacyc.
  unfold cg_is_acyclic in Hacyc.
  destruct (cg_compute_ranks g) as [ranks |] eqn:Hr; [| discriminate].
  exact (interproc_ranks_term g ranks bounds_of Hacyc).
Qed.

Theorem interproc_no_infinite_trace : forall g bounds_of,
  cg_is_acyclic g = true ->
  ~ exists tr : nat -> interproc_state,
      forall n, interproc_step g bounds_of (tr n) (tr (S n)).
Proof.
  intros g bounds_of Hacyc.
  apply (wf_no_infinite_chain interproc_state
           (fun s' s => interproc_step g bounds_of s s')).
  exact (interproc_acyclic_term g bounds_of Hacyc).
Qed.

(** Partial-graph interprocedural termination: any execution starting in a
    function [f0] ranked by [cg_leaf_peel g] stays strictly inside the ranked
    non-recursive subgraph and therefore cannot diverge either. *)
Lemma interproc_ranked_step_preserves : forall g bounds_of s s' r,
  rank_lookup (cg_leaf_peel g) (fst s) = Some r ->
  interproc_step g bounds_of s s' ->
  exists r',
    rank_lookup (cg_leaf_peel g) (fst s') = Some r' /\
    lex_nat_pair (interproc_measure (cg_leaf_peel g) bounds_of s')
                 (interproc_measure (cg_leaf_peel g) bounds_of s).
Proof.
  intros g bounds_of s s' r Hr Hstep.
  destruct Hstep as [f c c' Hwto | f c f' c' Hedge _ _]; simpl in *.
  - exists r. split; [exact Hr |].
    right. unfold interproc_measure; simpl. split; [reflexivity |].
    exact (wto_step_rank_decreases (bounds_of f) c c' Hwto).
  - destruct (cg_leaf_peel_rank_strict g f r f' Hr Hedge)
      as [rf' [Hf' [H0 Hlt]]].
    exists rf'. split; [exact Hf' |].
    left. unfold interproc_measure, fn_rank_nat; simpl.
    rewrite Hr, Hf'. lia.
Qed.

Theorem interproc_ranked_no_infinite_trace : forall g bounds_of,
  ~ exists tr : nat -> interproc_state,
      (exists r0, rank_lookup (cg_leaf_peel g) (fst (tr 0%nat)) = Some r0) /\
      (forall n, interproc_step g bounds_of (tr n) (tr (S n))).
Proof.
  intros g bounds_of [tr [[r0 Hr0] Hstep]].
  assert (Hranked : forall n,
    exists r, rank_lookup (cg_leaf_peel g) (fst (tr n)) = Some r).
  { induction n as [| n IH].
    - exists r0. exact Hr0.
    - destruct IH as [rn Hrn].
      destruct (interproc_ranked_step_preserves g bounds_of (tr n) (tr (S n)) rn Hrn (Hstep n))
        as [r' [Hr' _]].
      exists r'. exact Hr'. }
  assert (Hdec : forall n,
    lex_nat_pair (interproc_measure (cg_leaf_peel g) bounds_of (tr (S n)))
                 (interproc_measure (cg_leaf_peel g) bounds_of (tr n))).
  { intro n. destruct (Hranked n) as [rn Hrn].
    destruct (interproc_ranked_step_preserves g bounds_of (tr n) (tr (S n)) rn Hrn (Hstep n))
      as [r' [_ Hlt]].
    exact Hlt. }
  apply (wf_no_infinite_chain (nat * nat) lex_nat_pair wf_lex_nat_pair).
  exists (fun n => interproc_measure (cg_leaf_peel g) bounds_of (tr n)).
  exact Hdec.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. WTO well-formedness, function verdict composition, and loop variants   *)
(** ------------------------------------------------------------------------- *)

Definition wto_is_well_formed (p : wto_partition) : bool :=
  no_dup_Z (wto_all_sids p).

Lemma wto_is_well_formed_iff : forall p,
  wto_is_well_formed p = true <-> NoDup (wto_all_sids p).
Proof.
  intro p. apply no_dup_Z_iff.
Qed.

Inductive subseq_Z : list Z -> list Z -> Prop :=
| Sub_Nil : subseq_Z [] []
| Sub_Cons : forall x l1 l2, subseq_Z l1 l2 -> subseq_Z (x :: l1) (x :: l2)
| Sub_Skip : forall x l1 l2, subseq_Z l1 l2 -> subseq_Z l1 (x :: l2).

Lemma subseq_Z_in : forall l1 l2 x,
  subseq_Z l1 l2 -> In x l1 -> In x l2.
Proof.
  intros l1 l2 x Hsub.
  induction Hsub; simpl; intro Hin; [contradiction | | right; exact (IHHsub Hin)].
  destruct Hin as [-> | Hrest]; [left; reflexivity | right; exact (IHHsub Hrest)].
Qed.

Lemma subseq_Z_NoDup : forall l1 l2,
  subseq_Z l1 l2 -> NoDup l2 -> NoDup l1.
Proof.
  intros l1 l2 Hsub.
  induction Hsub; intro Hnd.
  - constructor.
  - inversion Hnd; subst. constructor.
    + intro Hin. apply H1. exact (subseq_Z_in l1 l2 x Hsub Hin).
    + exact (IHHsub H2).
  - inversion Hnd; subst. exact (IHHsub H2).
Qed.

Lemma subseq_Z_app : forall a1 a2 b1 b2,
  subseq_Z a1 a2 -> subseq_Z b1 b2 -> subseq_Z (a1 ++ b1) (a2 ++ b2).
Proof.
  intros a1 a2 b1 b2 Ha Hb.
  induction Ha; simpl; [exact Hb | constructor; exact IHHa | apply Sub_Skip; exact IHHa].
Qed.

Lemma subseq_Z_flat_map : forall (A : Type) (f g : A -> list Z) (l : list A),
  Forall (fun x => subseq_Z (f x) (g x)) l ->
  subseq_Z (flat_map f l) (flat_map g l).
Proof.
  intros A f g l Hfa.
  induction Hfa; simpl; [constructor | apply subseq_Z_app; assumption].
Qed.

Lemma wto_elem_heads_subseq_sids : forall e,
  subseq_Z (wto_elem_heads e) (wto_elem_sids e).
Proof.
  intro e. induction e using wto_elem_ind'; simpl.
  - apply Sub_Skip. constructor.
  - apply Sub_Cons. apply subseq_Z_flat_map. exact H.
Qed.

Lemma wto_heads_subseq_sids : forall p,
  subseq_Z (wto_heads p) (wto_all_sids p).
Proof.
  intro p. unfold wto_heads, wto_all_sids.
  apply subseq_Z_flat_map. apply Forall_forall.
  intros e _. exact (wto_elem_heads_subseq_sids e).
Qed.

Theorem wto_is_well_formed_no_dup_heads : forall p,
  wto_is_well_formed p = true -> wto_no_dup_heads p = true.
Proof.
  intros p Hwf.
  apply wto_no_dup_heads_NoDup.
  apply (subseq_Z_NoDup (wto_heads p) (wto_all_sids p)).
  - exact (wto_heads_subseq_sids p).
  - apply wto_is_well_formed_iff. exact Hwf.
Qed.

(** Function-level termination verdict composition. *)

Fixpoint sum_terminates_opt (vs : list term_verdict) : option Z :=
  match vs with
  | [] => Some 0
  | TV_Terminates m :: rest =>
      if Z.leb 0 m then
        match sum_terminates_opt rest with
        | Some s => Some (m + s)
        | None => None
        end
      else None
  | _ :: _ => None
  end.

Fixpoint has_unknown_recursive (vs : list term_verdict) : bool :=
  match vs with
  | [] => false
  | TV_Unknown UR_Recursive :: _ => true
  | _ :: rest => has_unknown_recursive rest
  end.

Fixpoint has_nonterm (vs : list term_verdict) : bool :=
  match vs with
  | [] => false
  | TV_NonTerm :: _ => true
  | _ :: rest => has_nonterm rest
  end.

Fixpoint first_unknown_reason (vs : list term_verdict) : unknown_reason :=
  match vs with
  | [] => UR_UnreducedGuard
  | TV_Unknown r :: _ => r
  | _ :: rest => first_unknown_reason rest
  end.

Definition combine_verdicts_all (vs : list term_verdict) : term_verdict :=
  match sum_terminates_opt vs with
  | Some total => TV_Terminates total
  | None =>
      if has_unknown_recursive vs then TV_Unknown UR_Recursive
      else if has_nonterm vs then TV_NonTerm
      else TV_Unknown (first_unknown_reason vs)
  end.

Definition eval_function_verdict
    (is_rec_or_partial : bool)
    (loop_vs callee_vs : list term_verdict) : term_verdict :=
  if is_rec_or_partial then TV_Unknown UR_Recursive
  else combine_verdicts_all (loop_vs ++ callee_vs).

Fixpoint seq_total_steps (ss : list (option Z)) : option Z :=
  match ss with
  | [] => Some 0
  | Some k :: rest =>
      match seq_total_steps rest with
      | Some tot => Some (k + tot)
      | None => None
      end
  | None :: _ => None
  end.

Lemma sum_terminates_opt_nonneg : forall vs total,
  sum_terminates_opt vs = Some total -> 0 <= total.
Proof.
  induction vs as [| v rest IH]; intros total H; simpl in H.
  - inversion H; lia.
  - destruct v as [m | r |]; try discriminate.
    destruct (Z.leb_spec 0 m); [| discriminate].
    destruct (sum_terminates_opt rest) as [s |] eqn:Hs; [| discriminate].
    inversion H; subst. pose proof (IH s eq_refl). lia.
Qed.

Lemma sum_terminates_opt_forall : forall vs total,
  sum_terminates_opt vs = Some total ->
  Forall (fun v => exists m, v = TV_Terminates m /\ 0 <= m /\ m <= total) vs.
Proof.
  induction vs as [| v rest IH]; intros total H; simpl in H.
  - constructor.
  - destruct v as [m | r |]; try discriminate.
    destruct (Z.leb_spec 0 m); [| discriminate].
    destruct (sum_terminates_opt rest) as [s |] eqn:Hs; [| discriminate].
    inversion H; subst total.
    pose proof (sum_terminates_opt_nonneg rest s Hs).
    constructor.
    + exists m. repeat split; lia.
    + eapply Forall_impl; [| exact (IH s eq_refl)].
      intros v' [m' [Hv' [Hm0 Hms]]]. exists m'. repeat split; [exact Hv' | lia | lia].
Qed.

Lemma sum_terminates_opt_complete : forall vs,
  Forall (fun v => exists m, v = TV_Terminates m /\ 0 <= m) vs ->
  exists total, sum_terminates_opt vs = Some total /\ 0 <= total.
Proof.
  induction vs as [| v rest IH]; intro Hfa; simpl.
  - exists 0. split; [reflexivity | lia].
  - inversion Hfa; subst. destruct H1 as [m [-> Hm0]].
    destruct (IH H2) as [s [Hs Hs0]].
    destruct (Z.leb_spec 0 m); [| lia].
    rewrite Hs. exists (m + s). split; [reflexivity | lia].
Qed.

Lemma has_nonterm_iff : forall vs,
  has_nonterm vs = true <-> In TV_NonTerm vs.
Proof.
  induction vs as [| v rest IH]; simpl.
  - split; intro H; [discriminate | contradiction].
  - destruct v; simpl; try (rewrite IH; split; [intro H; right; exact H | intros [Heq | Hin]; [discriminate | exact Hin]]).
    split; intro; [left; reflexivity | reflexivity].
Qed.

Lemma sum_terminates_opt_sound : forall vs ss total,
  sum_terminates_opt vs = Some total ->
  Forall2 gamma_verdict vs ss ->
  exists k, seq_total_steps ss = Some k /\ 0 <= k <= total.
Proof.
  induction vs as [| v rest IH]; intros ss total Hsum Hfa; inversion Hfa; subst.
  - simpl in *. inversion Hsum; subst. exists 0. split; [reflexivity | lia].
  - simpl in Hsum. destruct v as [m | r |]; try discriminate.
    destruct (Z.leb_spec 0 m); [| discriminate].
    destruct (sum_terminates_opt rest) as [s |] eqn:Hs; [| discriminate].
    inversion Hsum; subst total.
    destruct y as [k |]; [| simpl in H1; contradiction].
    simpl in H1.
    destruct (IH l' s eq_refl H3) as [kr [Hkr Hkr_le]].
    simpl. rewrite Hkr. exists (k + kr). split; [reflexivity | lia].
Qed.

Lemma nonterm_in_seq_diverges : forall vs ss,
  In TV_NonTerm vs ->
  Forall2 gamma_verdict vs ss ->
  seq_total_steps ss = None.
Proof.
  intros vs ss Hin Hfa.
  induction Hfa as [| v s vs' ss' Hgv Hrest IH]; simpl in Hin; [contradiction |].
  destruct Hin as [Heq | Htail].
  - subst v. destruct s as [k |]; [simpl in Hgv; contradiction | reflexivity].
  - specialize (IH Htail). destruct s as [k |]; [simpl; rewrite IH; reflexivity | reflexivity].
Qed.

Theorem combine_verdicts_all_terminates_iff : forall vs M,
  combine_verdicts_all vs = TV_Terminates M <->
  sum_terminates_opt vs = Some M.
Proof.
  intros vs M. unfold combine_verdicts_all.
  destruct (sum_terminates_opt vs) as [tot |] eqn:Hsum.
  - split; intro H; [inversion H; reflexivity | inversion H; reflexivity].
  - split; intro H; [| discriminate].
    destruct (has_unknown_recursive vs); [discriminate |].
    destruct (has_nonterm vs); discriminate.
Qed.

Theorem combine_verdicts_all_sound : forall vs ss,
  Forall2 gamma_verdict vs ss ->
  gamma_verdict (combine_verdicts_all vs) (seq_total_steps ss).
Proof.
  intros vs ss Hfa. unfold combine_verdicts_all.
  destruct (sum_terminates_opt vs) as [tot |] eqn:Hsum.
  - destruct (sum_terminates_opt_sound vs ss tot Hsum Hfa) as [k [Hk Hle]].
    rewrite Hk. exact Hle.
  - destruct (has_unknown_recursive vs); [exact I |].
    destruct (has_nonterm vs) eqn:Hnt; [| exact I].
    apply has_nonterm_iff in Hnt.
    rewrite (nonterm_in_seq_diverges vs ss Hnt Hfa).
    exact I.
Qed.

Theorem eval_function_verdict_terminates_iff : forall is_rec loop_vs callee_vs M,
  eval_function_verdict is_rec loop_vs callee_vs = TV_Terminates M <->
  is_rec = false /\ sum_terminates_opt (loop_vs ++ callee_vs) = Some M.
Proof.
  intros is_rec loop_vs callee_vs M. unfold eval_function_verdict.
  destruct is_rec.
  - split; [intro H; discriminate | intros [H _]; discriminate].
  - rewrite combine_verdicts_all_terminates_iff.
    split; [intro H; split; [reflexivity | exact H] | intros [_ H]; exact H].
Qed.

Theorem eval_function_verdict_terminates_all : forall is_rec loop_vs callee_vs M,
  eval_function_verdict is_rec loop_vs callee_vs = TV_Terminates M ->
  is_rec = false /\
  0 <= M /\
  Forall (fun v => exists m, v = TV_Terminates m /\ 0 <= m /\ m <= M) loop_vs /\
  Forall (fun v => exists m, v = TV_Terminates m /\ 0 <= m /\ m <= M) callee_vs.
Proof.
  intros is_rec loop_vs callee_vs M H.
  apply eval_function_verdict_terminates_iff in H.
  destruct H as [Hrec Hsum].
  pose proof (sum_terminates_opt_nonneg _ _ Hsum) as HM0.
  pose proof (sum_terminates_opt_forall _ _ Hsum) as Hall.
  apply Forall_app in Hall. destruct Hall as [Hl Hc].
  repeat split; assumption.
Qed.

Theorem eval_function_verdict_recursive_unknown : forall loop_vs callee_vs,
  eval_function_verdict true loop_vs callee_vs = TV_Unknown UR_Recursive.
Proof. intros loop_vs callee_vs. reflexivity. Qed.

Theorem eval_function_verdict_empty :
  eval_function_verdict false [] [] = TV_Terminates 0.
Proof. reflexivity. Qed.

Theorem eval_function_verdict_sound : forall is_rec loop_vs callee_vs loop_ss callee_ss,
  Forall2 gamma_verdict loop_vs loop_ss ->
  Forall2 gamma_verdict callee_vs callee_ss ->
  gamma_verdict
    (eval_function_verdict is_rec loop_vs callee_vs)
    (seq_total_steps (loop_ss ++ callee_ss)).
Proof.
  intros is_rec loop_vs callee_vs loop_ss callee_ss Hl Hc.
  unfold eval_function_verdict.
  destruct is_rec; [exact I |].
  apply combine_verdicts_all_sound.
  apply Forall2_app; assumption.
Qed.

(** Verified ACSL [loop variant] expression emitter. *)

Inductive variant_expr : Type :=
| VE_SubBoundCounter (bound : Z) (lid : loop_id).

Definition emit_loop_variant (l : loop_id) (v : term_verdict) : option variant_expr :=
  match v with
  | TV_Terminates m =>
      if Z.leb 0 m then Some (VE_SubBoundCounter m l) else None
  | _ => None
  end.

Definition eval_variant (ve : variant_expr) (k : Z) : Z :=
  match ve with
  | VE_SubBoundCounter m _ => m - k
  end.

Lemma emit_loop_variant_some_iff : forall l v ve,
  emit_loop_variant l v = Some ve <->
  exists m, v = TV_Terminates m /\ 0 <= m /\ ve = VE_SubBoundCounter m l.
Proof.
  intros l [m | r |] ve; simpl; split; intro H.
  - destruct (Z.leb_spec 0 m); [| discriminate].
    inversion H; subst. exists m. repeat split; try reflexivity; lia.
  - destruct H as [m0 [Heq [Hm0 Hve]]]. inversion Heq; subst m0 ve.
    destruct (Z.leb_spec 0 m); [reflexivity | lia].
  - discriminate.
  - destruct H as [m0 [Heq _]]. discriminate.
  - discriminate.
  - destruct H as [m0 [Heq _]]. discriminate.
Qed.

Theorem emit_loop_variant_nonneg : forall l m ve k,
  emit_loop_variant l (TV_Terminates m) = Some ve ->
  0 <= k <= m ->
  0 <= eval_variant ve k.
Proof.
  intros l m ve k Hemit Hk.
  apply emit_loop_variant_some_iff in Hemit.
  destruct Hemit as [m0 [Heq [_ ->]]].
  inversion Heq; subst m0. simpl. lia.
Qed.

Theorem emit_loop_variant_decreases : forall ve k,
  eval_variant ve (k + 1) < eval_variant ve k.
Proof.
  intros [m l] k. simpl. lia.
Qed.

Theorem emit_loop_variant_strict_mono : forall ve k k',
  k < k' -> eval_variant ve k' < eval_variant ve k.
Proof.
  intros [m l] k k' Hlt. simpl. lia.
Qed.

Theorem emit_loop_variant_wf : forall ve : variant_expr,
  well_founded (fun k' k => 0 <= eval_variant ve k' /\ eval_variant ve k' < eval_variant ve k).
Proof.
  intro ve.
  apply (wf_incl Z
    (fun k' k => 0 <= eval_variant ve k' /\ eval_variant ve k' < eval_variant ve k)
    (fun k' k => (Z.to_nat (eval_variant ve k') < Z.to_nat (eval_variant ve k))%nat)).
  - intros k' k [Hnonneg Hlt]. lia.
  - exact (wf_inverse_image Z nat lt (fun k => Z.to_nat (eval_variant ve k)) lt_wf).
Qed.

Theorem emit_loop_variant_step_wf : forall l m ve,
  emit_loop_variant l (TV_Terminates m) = Some ve ->
  well_founded (fun k' k => 0 <= k /\ k < k' /\ k' <= m).
Proof.
  intros l m ve Hemit.
  eapply wf_incl; [| exact (emit_loop_variant_wf ve)].
  intros k' k [Hk0 [Hlt Hk'm]].
  split.
  - eapply emit_loop_variant_nonneg; [exact Hemit | lia].
  - exact (emit_loop_variant_strict_mono ve k k' Hlt).
Qed.
