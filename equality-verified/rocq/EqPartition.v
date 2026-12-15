(** * EqPartition: Verified equivalence classes and partitions for Equality_core.

    Mirrors Frama-C 34.0~beta [Equality] and [Equality.Set] from [equality.ml]:
    - Canonical equivalence classes [eq_class] (strictly ascending [list sym_expr]
      under [sym_expr_cmp], [length >= 2] for [NonTrivial]).
    - Canonical partitions [eq_set] (pairwise-disjoint [list eq_class] sorted by
      head element).
    - Complete well-formedness preservation, exact membership specifications,
      lattice/algebraic laws, and concretization soundness proofs, including
      memory-zone invalidation via [eval_sym_expr_frame]. *)

From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Strict order helpers and sorted expression list invariants     *)
(** ========================================================================= *)

Lemma sym_expr_lt_irrefl : forall x, ~ sym_expr_lt x x.
Proof.
  intros x H. unfold sym_expr_lt in H. rewrite sym_expr_cmp_refl in H. discriminate.
Qed.

Lemma sym_expr_cmp_gt_lt : forall x y,
  sym_expr_cmp x y = Gt <-> sym_expr_lt y x.
Proof.
  intros x y. unfold sym_expr_lt. rewrite sym_expr_cmp_antisym.
  destruct (sym_expr_cmp y x); simpl; split; intro H; try reflexivity; discriminate.
Qed.

Lemma sym_expr_lt_asym : forall x y,
  sym_expr_lt x y -> ~ sym_expr_lt y x.
Proof.
  intros x y H1 H2.
  apply (sym_expr_lt_irrefl x).
  exact (sym_expr_cmp_trans x y x H1 H2).
Qed.

Lemma sym_expr_lt_neq : forall x y,
  sym_expr_lt x y -> x <> y.
Proof.
  intros x y H Heq. subst. exact (sym_expr_lt_irrefl y H).
Qed.

Lemma strictly_sorted_tail : forall x l,
  strictly_sorted_exprs (x :: l) -> strictly_sorted_exprs l.
Proof.
  intros x [| y r] H; simpl in *; [exact I | exact (proj2 H)].
Qed.

Lemma strictly_sorted_hd_lt : forall x l y,
  strictly_sorted_exprs (x :: l) -> In y l -> sym_expr_lt x y.
Proof.
  intros x l. revert x.
  induction l as [| z r IH]; intros x y Hs Hin; [contradiction |].
  destruct Hs as [Hlt Hr]. simpl in Hin. destruct Hin as [Heq | Hin].
  - subst. exact Hlt.
  - exact (sym_expr_cmp_trans x z y Hlt (IH z y Hr Hin)).
Qed.

Lemma strictly_sorted_not_in : forall x l,
  strictly_sorted_exprs (x :: l) -> ~ In x l.
Proof.
  intros x l Hs Hin.
  apply (sym_expr_lt_irrefl x).
  exact (strictly_sorted_hd_lt x l x Hs Hin).
Qed.

Lemma strictly_sorted_cons_iff : forall x l,
  strictly_sorted_exprs (x :: l) <->
  strictly_sorted_exprs l /\ (forall y, In y l -> sym_expr_lt x y).
Proof.
  intros x [| z r]; simpl; split.
  - intros _. split; [exact I | intros y []].
  - intros _. exact I.
  - intros [Hlt Hr]. split; [exact Hr |].
    intros y [Heq | Hin]; [subst; exact Hlt |].
    exact (sym_expr_cmp_trans x z y Hlt (strictly_sorted_hd_lt z r y Hr Hin)).
  - intros [Hr Hall]. split; [apply Hall; left; reflexivity | exact Hr].
Qed.

Lemma strictly_sorted_nodup : forall l,
  strictly_sorted_exprs l -> NoDup l.
Proof.
  induction l as [| x r IH]; intro Hs; constructor.
  - exact (strictly_sorted_not_in x r Hs).
  - exact (IH (strictly_sorted_tail x r Hs)).
Qed.

Lemma strictly_sorted_ext : forall l1 l2,
  strictly_sorted_exprs l1 ->
  strictly_sorted_exprs l2 ->
  (forall e, In e l1 <-> In e l2) ->
  l1 = l2.
Proof.
  induction l1 as [| x1 r1 IH]; intros [| x2 r2] Hs1 Hs2 Hiff.
  - reflexivity.
  - exfalso. destruct (proj2 (Hiff x2) (or_introl eq_refl)).
  - exfalso. destruct (proj1 (Hiff x1) (or_introl eq_refl)).
  - assert (Hx : x1 = x2).
    { pose proof (proj1 (Hiff x1) (or_introl eq_refl)) as H1.
      pose proof (proj2 (Hiff x2) (or_introl eq_refl)) as H2.
      simpl in H1, H2.
      destruct H1 as [H1 | H1]; [symmetry; exact H1 |].
      destruct H2 as [H2 | H2]; [exact H2 |].
      exfalso.
      apply (sym_expr_lt_asym x1 x2).
      - exact (strictly_sorted_hd_lt x1 r1 x2 Hs1 H2).
      - exact (strictly_sorted_hd_lt x2 r2 x1 Hs2 H1). }
    subst x2. f_equal.
    apply IH; [exact (strictly_sorted_tail x1 r1 Hs1)
              | exact (strictly_sorted_tail x1 r2 Hs2) |].
    intro e. split; intro He.
    + destruct (proj1 (Hiff e) (or_intror He)) as [Heq | Hr2]; [| exact Hr2].
      subst. exfalso. exact (strictly_sorted_not_in e r1 Hs1 He).
    + destruct (proj2 (Hiff e) (or_intror He)) as [Heq | Hr1]; [| exact Hr1].
      subst. exfalso. exact (strictly_sorted_not_in e r2 Hs2 He).
Qed.

Lemma list_length_ge_2 : forall (A : Type) (l : list A) (a b : A),
  In a l -> In b l -> a <> b -> (2 <= length l)%nat.
Proof.
  intros A [| x [| y r]] a b Ha Hb Hne; simpl in *.
  - contradiction.
  - destruct Ha as [Ha | []]; destruct Hb as [Hb | []]; congruence.
  - lia.
Qed.

(** ========================================================================= *)
(** Section 2: [Equality] operations on [eq_class]                            *)
(** ========================================================================= *)

Definition to_trivial_class (l : list sym_expr) : trivial eq_class :=
  match l with
  | _ :: _ :: _ => NonTrivial l
  | _ => Trivial
  end.

Lemma to_trivial_class_nontrivial : forall l c,
  to_trivial_class l = NonTrivial c -> c = l /\ (2 <= length l)%nat.
Proof.
  intros [| x [| y r]] c H; simpl in H; try discriminate.
  inversion H; subst. split; [reflexivity | simpl; lia].
Qed.

Lemma to_trivial_class_trivial : forall l,
  to_trivial_class l = Trivial <-> (length l < 2)%nat.
Proof.
  intros [| x [| y r]]; simpl; split; intro H; try reflexivity; try lia; discriminate.
Qed.

Lemma to_trivial_class_wf : forall l c,
  strictly_sorted_exprs l ->
  to_trivial_class l = NonTrivial c ->
  wf_eq_class c.
Proof.
  intros l c Hs Hnt. apply to_trivial_class_nontrivial in Hnt as [Hc Hlen].
  subst c. split; assumption.
Qed.

(** [eq_pair]: construct an equivalence class from two expressions. *)
Definition eq_pair (e1 e2 : sym_expr) : trivial eq_class :=
  match sym_expr_cmp e1 e2 with
  | Eq => Trivial
  | Lt => NonTrivial [e1; e2]
  | Gt => NonTrivial [e2; e1]
  end.

Theorem eq_pair_trivial_iff : forall e1 e2,
  eq_pair e1 e2 = Trivial <-> e1 = e2.
Proof.
  intros e1 e2. unfold eq_pair.
  destruct (sym_expr_cmp e1 e2) eqn:E; split; intro H; try discriminate.
  - apply sym_expr_cmp_eq. exact E.
  - reflexivity.
  - subst. rewrite sym_expr_cmp_refl in E. discriminate.
  - subst. rewrite sym_expr_cmp_refl in E. discriminate.
Qed.

Theorem eq_pair_wf : forall e1 e2 c,
  eq_pair e1 e2 = NonTrivial c -> wf_eq_class c.
Proof.
  intros e1 e2 c H. unfold eq_pair in H.
  destruct (sym_expr_cmp e1 e2) eqn:E; try discriminate; inversion H; subst.
  - split; [simpl; split; [exact E | exact I] | simpl; lia].
  - split; [simpl; split; [apply sym_expr_cmp_gt_lt; exact E | exact I] | simpl; lia].
Qed.

Theorem eq_pair_in : forall e1 e2 c e,
  eq_pair e1 e2 = NonTrivial c ->
  (In e c <-> e = e1 \/ e = e2).
Proof.
  intros e1 e2 c e H. unfold eq_pair in H.
  destruct (sym_expr_cmp e1 e2) eqn:E; try discriminate;
    inversion H; subst; simpl; intuition congruence.
Qed.

Theorem eq_pair_sound : forall e1 e2 c st,
  eq_pair e1 e2 = NonTrivial c ->
  eval_sym_expr st e1 = eval_sym_expr st e2 ->
  gamma_eq_class c st.
Proof.
  intros e1 e2 c st H Heval x y Hx Hy.
  apply (eq_pair_in e1 e2 c x H) in Hx.
  apply (eq_pair_in e1 e2 c y H) in Hy.
  destruct Hx as [Hx | Hx]; destruct Hy as [Hy | Hy]; subst;
    try reflexivity; [exact Heval | symmetry; exact Heval].
Qed.

(** [eq_mem]: membership test on a sorted equivalence class. *)
Fixpoint eq_mem (e : sym_expr) (c : eq_class) : bool :=
  match c with
  | [] => false
  | x :: rest =>
      match sym_expr_cmp e x with
      | Eq => true
      | Lt => false
      | Gt => eq_mem e rest
      end
  end.

Theorem eq_mem_iff : forall e c,
  strictly_sorted_exprs c ->
  (eq_mem e c = true <-> In e c).
Proof.
  intros e c. induction c as [| x r IH]; intro Hs; simpl.
  - split; [discriminate | contradiction].
  - destruct (sym_expr_cmp e x) eqn:E.
    + apply sym_expr_cmp_eq in E. subst. split; intro; [left; reflexivity | reflexivity].
    + split; [discriminate |].
      intros [Heq | Hin].
      * subst. rewrite sym_expr_cmp_refl in E. discriminate.
      * exfalso. apply (sym_expr_lt_asym e x E).
        exact (strictly_sorted_hd_lt x r e Hs Hin).
    + rewrite IH by exact (strictly_sorted_tail x r Hs).
      split; [intro Hin; right; exact Hin |].
      intros [Heq | Hin]; [| exact Hin].
      subst. rewrite sym_expr_cmp_refl in E. discriminate.
Qed.

(** [eq_add]: insert an expression into a sorted equivalence class. *)
Fixpoint eq_add (e : sym_expr) (c : eq_class) : eq_class :=
  match c with
  | [] => [e]
  | x :: rest =>
      match sym_expr_cmp e x with
      | Eq => c
      | Lt => e :: c
      | Gt => x :: eq_add e rest
      end
  end.

Theorem eq_add_in : forall e c x,
  strictly_sorted_exprs c ->
  (In x (eq_add e c) <-> x = e \/ In x c).
Proof.
  intros e c. induction c as [| y r IH]; intros x Hs; simpl.
  - intuition congruence.
  - destruct (sym_expr_cmp e y) eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst. intuition congruence.
    + intuition congruence.
    + rewrite IH by exact (strictly_sorted_tail y r Hs). tauto.
Qed.

Theorem eq_add_sorted : forall e c,
  strictly_sorted_exprs c ->
  strictly_sorted_exprs (eq_add e c).
Proof.
  intros e c. induction c as [| y r IH]; intro Hs; simpl.
  - exact I.
  - destruct (sym_expr_cmp e y) eqn:E.
    + exact Hs.
    + simpl. split; [exact E | exact Hs].
    + apply strictly_sorted_cons_iff. split.
      * exact (IH (strictly_sorted_tail y r Hs)).
      * intros z Hz. apply eq_add_in in Hz; [| exact (strictly_sorted_tail y r Hs)].
        destruct Hz as [Hz | Hz].
        -- subst. apply sym_expr_cmp_gt_lt. exact E.
        -- exact (strictly_sorted_hd_lt y r z Hs Hz).
Qed.

Lemma eq_add_length : forall e c,
  (length c <= length (eq_add e c))%nat.
Proof.
  intros e c. induction c as [| y r IH]; simpl; [lia |].
  destruct (sym_expr_cmp e y); simpl; lia.
Qed.

Theorem eq_add_wf : forall e c,
  wf_eq_class c -> wf_eq_class (eq_add e c).
Proof.
  intros e c [Hs Hlen]. split.
  - exact (eq_add_sorted e c Hs).
  - pose proof (eq_add_length e c). lia.
Qed.

Theorem eq_add_sound : forall e c st,
  strictly_sorted_exprs c ->
  gamma_eq_class c st ->
  (exists e0, In e0 c /\ eval_sym_expr st e = eval_sym_expr st e0) ->
  gamma_eq_class (eq_add e c) st.
Proof.
  intros e c st Hs Hgam [e0 [He0 Heval]] x y Hx Hy.
  apply (eq_add_in e c x Hs) in Hx.
  apply (eq_add_in e c y Hs) in Hy.
  destruct Hx as [Hx | Hx]; destruct Hy as [Hy | Hy]; subst.
  - reflexivity.
  - rewrite Heval. exact (Hgam e0 y He0 Hy).
  - rewrite Heval. exact (Hgam x e0 Hx He0).
  - exact (Hgam x y Hx Hy).
Qed.

(** [eq_remove]: remove an expression from a sorted equivalence class. *)
Fixpoint eq_remove_raw (e : sym_expr) (c : eq_class) : list sym_expr :=
  match c with
  | [] => []
  | x :: rest =>
      match sym_expr_cmp e x with
      | Eq => rest
      | Lt => c
      | Gt => x :: eq_remove_raw e rest
      end
  end.

Definition eq_remove (e : sym_expr) (c : eq_class) : trivial eq_class :=
  to_trivial_class (eq_remove_raw e c).

Lemma eq_remove_raw_in : forall e c x,
  strictly_sorted_exprs c ->
  (In x (eq_remove_raw e c) <-> x <> e /\ In x c).
Proof.
  intros e c. induction c as [| y r IH]; intros x Hs; simpl.
  - tauto.
  - destruct (sym_expr_cmp e y) eqn:E.
    + apply sym_expr_cmp_eq in E. subst y. split.
      * intro Hr. split; [| right; exact Hr].
        intro Heq. subst x. exact (strictly_sorted_not_in e r Hs Hr).
      * intros [Hne [Heq | Hr]]; [congruence | exact Hr].
    + simpl. split.
      * intros [Heq | Hr].
        -- subst x. split; [| left; reflexivity].
           intro Heq. subst y. rewrite sym_expr_cmp_refl in E. discriminate.
        -- split; [| right; exact Hr].
           intro Heq. subst x. apply (sym_expr_lt_asym e y E).
           exact (strictly_sorted_hd_lt y r e Hs Hr).
      * intros [_ H]. exact H.
    + simpl. rewrite IH by exact (strictly_sorted_tail y r Hs).
      split.
      * intros [Heq | [Hne Hr]].
        -- subst. split; [| left; reflexivity].
           intro Heq. subst. rewrite sym_expr_cmp_refl in E. discriminate.
        -- split; [exact Hne | right; exact Hr].
      * intros [Hne [Heq | Hr]]; [left; exact Heq | right; split; assumption].
Qed.

Lemma eq_remove_raw_sorted : forall e c,
  strictly_sorted_exprs c ->
  strictly_sorted_exprs (eq_remove_raw e c).
Proof.
  intros e c. induction c as [| y r IH]; intro Hs; simpl; [exact I |].
  destruct (sym_expr_cmp e y) eqn:E.
  - exact (strictly_sorted_tail y r Hs).
  - exact Hs.
  - apply strictly_sorted_cons_iff. split.
    + exact (IH (strictly_sorted_tail y r Hs)).
    + intros z Hz. apply eq_remove_raw_in in Hz; [| exact (strictly_sorted_tail y r Hs)].
      exact (strictly_sorted_hd_lt y r z Hs (proj2 Hz)).
Qed.

Theorem eq_remove_wf : forall e c c',
  strictly_sorted_exprs c ->
  eq_remove e c = NonTrivial c' ->
  wf_eq_class c'.
Proof.
  intros e c c' Hs H. unfold eq_remove in H.
  exact (to_trivial_class_wf _ _ (eq_remove_raw_sorted e c Hs) H).
Qed.

Theorem eq_remove_in : forall e c c' x,
  strictly_sorted_exprs c ->
  eq_remove e c = NonTrivial c' ->
  (In x c' <-> x <> e /\ In x c).
Proof.
  intros e c c' x Hs H. unfold eq_remove in H.
  apply to_trivial_class_nontrivial in H as [Hc' _]. subst c'.
  exact (eq_remove_raw_in e c x Hs).
Qed.

Theorem eq_remove_sound : forall e c c' st,
  strictly_sorted_exprs c ->
  eq_remove e c = NonTrivial c' ->
  gamma_eq_class c st ->
  gamma_eq_class c' st.
Proof.
  intros e c c' st Hs H Hgam x y Hx Hy.
  apply (eq_remove_in e c c' x Hs H) in Hx.
  apply (eq_remove_in e c c' y Hs H) in Hy.
  exact (Hgam x y (proj2 Hx) (proj2 Hy)).
Qed.

(** [eq_union]: linear merge of two sorted equivalence classes. *)
Fixpoint eq_union (c1 c2 : eq_class) : eq_class :=
  match c1 with
  | [] => c2
  | x :: r1 =>
      (fix aux (l2 : eq_class) : eq_class :=
         match l2 with
         | [] => c1
         | y :: r2 =>
             match sym_expr_cmp x y with
             | Eq => x :: eq_union r1 r2
             | Lt => x :: eq_union r1 l2
             | Gt => y :: aux r2
             end
         end) c2
  end.

Theorem eq_union_in : forall c1 c2 e,
  In e (eq_union c1 c2) <-> In e c1 \/ In e c2.
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2 e. simpl. tauto.
  - induction c2 as [| y r2 IH2]; intro e; simpl; [tauto |].
    destruct (sym_expr_cmp x y) eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst. rewrite IH1. tauto.
    + rewrite IH1. simpl. tauto.
    + rewrite IH2. simpl. tauto.
Qed.

Theorem eq_union_sorted : forall c1 c2,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  strictly_sorted_exprs (eq_union c1 c2).
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2 _ Hs2. exact Hs2.
  - induction c2 as [| y r2 IH2]; intros Hs1 Hs2; simpl; [exact Hs1 |].
    destruct (sym_expr_cmp x y) eqn:E.
    + apply sym_expr_cmp_eq in E. subst y.
      apply strictly_sorted_cons_iff. split.
      * exact (IH1 r2 (strictly_sorted_tail x r1 Hs1) (strictly_sorted_tail x r2 Hs2)).
      * intros z Hz. apply eq_union_in in Hz. destruct Hz as [Hz | Hz].
        -- exact (strictly_sorted_hd_lt x r1 z Hs1 Hz).
        -- exact (strictly_sorted_hd_lt x r2 z Hs2 Hz).
    + apply strictly_sorted_cons_iff. split.
      * exact (IH1 (y :: r2) (strictly_sorted_tail x r1 Hs1) Hs2).
      * intros z Hz. apply eq_union_in in Hz. destruct Hz as [Hz | [Heq | Hz]].
        -- exact (strictly_sorted_hd_lt x r1 z Hs1 Hz).
        -- subst. exact E.
        -- exact (sym_expr_cmp_trans x y z E (strictly_sorted_hd_lt y r2 z Hs2 Hz)).
    + apply strictly_sorted_cons_iff. split.
      * exact (IH2 Hs1 (strictly_sorted_tail y r2 Hs2)).
      * intros z Hz. apply sym_expr_cmp_gt_lt in E.
        (* [aux r2] is definitionally [eq_union (x :: r1) r2]. *)
        change (In z (eq_union (x :: r1) r2)) in Hz.
        apply eq_union_in in Hz. destruct Hz as [[Heq | Hz] | Hz].
        -- subst. exact E.
        -- exact (sym_expr_cmp_trans y x z E (strictly_sorted_hd_lt x r1 z Hs1 Hz)).
        -- exact (strictly_sorted_hd_lt y r2 z Hs2 Hz).
Qed.

Lemma eq_union_length_l : forall c1 c2,
  (length c1 <= length (eq_union c1 c2))%nat.
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2. simpl. lia.
  - induction c2 as [| y r2 IH2]; simpl; [lia |].
    destruct (sym_expr_cmp x y); simpl.
    + specialize (IH1 r2). lia.
    + specialize (IH1 (y :: r2)). lia.
    + apply le_S. exact IH2.
Qed.

Theorem eq_union_wf : forall c1 c2,
  wf_eq_class c1 -> wf_eq_class c2 -> wf_eq_class (eq_union c1 c2).
Proof.
  intros c1 c2 [Hs1 Hlen1] [Hs2 _]. split.
  - exact (eq_union_sorted c1 c2 Hs1 Hs2).
  - pose proof (eq_union_length_l c1 c2). lia.
Qed.

Theorem eq_union_sound : forall c1 c2 st,
  gamma_eq_class c1 st ->
  gamma_eq_class c2 st ->
  (exists e0, In e0 c1 /\ In e0 c2) ->
  gamma_eq_class (eq_union c1 c2) st.
Proof.
  intros c1 c2 st H1 H2 [e0 [He1 He2]] x y Hx Hy.
  apply eq_union_in in Hx. apply eq_union_in in Hy.
  destruct Hx as [Hx | Hx]; destruct Hy as [Hy | Hy].
  - exact (H1 x y Hx Hy).
  - rewrite (H1 x e0 Hx He1). exact (H2 e0 y He2 Hy).
  - rewrite (H2 x e0 Hx He2). exact (H1 e0 y He1 Hy).
  - exact (H2 x y Hx Hy).
Qed.

(** [eq_inter]: linear intersection of two sorted equivalence classes. *)
Fixpoint eq_inter_raw (c1 c2 : eq_class) : list sym_expr :=
  match c1 with
  | [] => []
  | x :: r1 =>
      (fix aux (l2 : eq_class) : list sym_expr :=
         match l2 with
         | [] => []
         | y :: r2 =>
             match sym_expr_cmp x y with
             | Eq => x :: eq_inter_raw r1 r2
             | Lt => eq_inter_raw r1 l2
             | Gt => aux r2
             end
         end) c2
  end.

Definition eq_inter (c1 c2 : eq_class) : trivial eq_class :=
  to_trivial_class (eq_inter_raw c1 c2).

Lemma eq_inter_raw_in : forall c1 c2 e,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  (In e (eq_inter_raw c1 c2) <-> In e c1 /\ In e c2).
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2 e _ _. simpl. tauto.
  - induction c2 as [| y r2 IH2]; intros e Hs1 Hs2; simpl; [tauto |].
    destruct (sym_expr_cmp x y) eqn:E; simpl.
    + apply sym_expr_cmp_eq in E. subst y.
      rewrite IH1 by (exact (strictly_sorted_tail x r1 Hs1) || exact (strictly_sorted_tail x r2 Hs2)).
      split.
      * intros [He | [H1 H2]]; [subst; split; left; reflexivity | split; right; assumption].
      * intros [[He1 | H1] [He2 | H2]]; try (left; congruence).
        right; split; assumption.
    + rewrite IH1 by (exact (strictly_sorted_tail x r1 Hs1) || exact Hs2).
      simpl. split.
      * intros [H1 H2]. split; [right; exact H1 | exact H2].
      * intros [[He1 | H1] H2]; [| split; assumption].
        subst x. destruct H2 as [He2 | H2].
        -- subst y. rewrite sym_expr_cmp_refl in E. discriminate.
        -- exfalso. apply (sym_expr_lt_asym e y E).
           exact (strictly_sorted_hd_lt y r2 e Hs2 H2).
    + rewrite IH2 by (exact Hs1 || exact (strictly_sorted_tail y r2 Hs2)).
      simpl. split.
      * intros [H1 H2]. split; [exact H1 | right; exact H2].
      * intros [H1 [He2 | H2]]; [| split; assumption].
        subst y. apply sym_expr_cmp_gt_lt in E. destruct H1 as [He1 | H1].
        -- subst x. exact (False_ind _ (sym_expr_lt_irrefl e E)).
        -- exfalso. apply (sym_expr_lt_asym e x E).
           exact (strictly_sorted_hd_lt x r1 e Hs1 H1).
Qed.

Lemma eq_inter_raw_sorted : forall c1 c2,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  strictly_sorted_exprs (eq_inter_raw c1 c2).
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2 _ _. exact I.
  - induction c2 as [| y r2 IH2]; intros Hs1 Hs2; simpl; [exact I |].
    destruct (sym_expr_cmp x y) eqn:E.
    + apply sym_expr_cmp_eq in E. subst y.
      apply strictly_sorted_cons_iff. split.
      * exact (IH1 r2 (strictly_sorted_tail x r1 Hs1) (strictly_sorted_tail x r2 Hs2)).
      * intros z Hz.
        apply eq_inter_raw_in in Hz;
          [| exact (strictly_sorted_tail x r1 Hs1) | exact (strictly_sorted_tail x r2 Hs2)].
        exact (strictly_sorted_hd_lt x r1 z Hs1 (proj1 Hz)).
    + exact (IH1 (y :: r2) (strictly_sorted_tail x r1 Hs1) Hs2).
    + exact (IH2 Hs1 (strictly_sorted_tail y r2 Hs2)).
Qed.

Theorem eq_inter_wf : forall c1 c2 c,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  eq_inter c1 c2 = NonTrivial c ->
  wf_eq_class c.
Proof.
  intros c1 c2 c Hs1 Hs2 H. unfold eq_inter in H.
  exact (to_trivial_class_wf _ _ (eq_inter_raw_sorted c1 c2 Hs1 Hs2) H).
Qed.

Theorem eq_inter_in : forall c1 c2 c e,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  eq_inter c1 c2 = NonTrivial c ->
  (In e c <-> In e c1 /\ In e c2).
Proof.
  intros c1 c2 c e Hs1 Hs2 H. unfold eq_inter in H.
  apply to_trivial_class_nontrivial in H as [Hc _]. subst c.
  exact (eq_inter_raw_in c1 c2 e Hs1 Hs2).
Qed.

Theorem eq_inter_sound_l : forall c1 c2 c st,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  eq_inter c1 c2 = NonTrivial c ->
  gamma_eq_class c1 st ->
  gamma_eq_class c st.
Proof.
  intros c1 c2 c st Hs1 Hs2 H Hgam x y Hx Hy.
  apply (eq_inter_in c1 c2 c x Hs1 Hs2 H) in Hx.
  apply (eq_inter_in c1 c2 c y Hs1 Hs2 H) in Hy.
  exact (Hgam x y (proj1 Hx) (proj1 Hy)).
Qed.

Theorem eq_inter_sound_r : forall c1 c2 c st,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  eq_inter c1 c2 = NonTrivial c ->
  gamma_eq_class c2 st ->
  gamma_eq_class c st.
Proof.
  intros c1 c2 c st Hs1 Hs2 H Hgam x y Hx Hy.
  apply (eq_inter_in c1 c2 c x Hs1 Hs2 H) in Hx.
  apply (eq_inter_in c1 c2 c y Hs1 Hs2 H) in Hy.
  exact (Hgam x y (proj2 Hx) (proj2 Hy)).
Qed.

(** [eq_intersects]: test whether two sorted equivalence classes share an element. *)
Fixpoint eq_intersects (c1 c2 : eq_class) : bool :=
  match c1 with
  | [] => false
  | x :: r1 =>
      (fix aux (l2 : eq_class) : bool :=
         match l2 with
         | [] => false
         | y :: r2 =>
             match sym_expr_cmp x y with
             | Eq => true
             | Lt => eq_intersects r1 l2
             | Gt => aux r2
             end
         end) c2
  end.

Theorem eq_intersects_iff : forall c1 c2,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  (eq_intersects c1 c2 = true <-> exists e, In e c1 /\ In e c2).
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2 _ _. simpl. split; [discriminate | intros [e [[] _]]].
  - induction c2 as [| y r2 IH2]; intros Hs1 Hs2; simpl.
    + split; [discriminate | intros [e [_ []]]].
    + destruct (sym_expr_cmp x y) eqn:E.
      * apply sym_expr_cmp_eq in E. subst y.
        split; [intros _; exists x; split; left; reflexivity | intros _; reflexivity].
      * rewrite IH1 by (exact (strictly_sorted_tail x r1 Hs1) || exact Hs2).
        split.
        -- intros [e [H1 H2]]. exists e. split; [right; exact H1 | exact H2].
        -- intros [e [[He1 | H1] H2]]; [| exists e; split; assumption].
           subst e. destruct H2 as [He2 | H2].
           ++ subst. rewrite sym_expr_cmp_refl in E. discriminate.
           ++ exfalso. apply (sym_expr_lt_asym x y E).
              exact (strictly_sorted_hd_lt y r2 x Hs2 H2).
      * rewrite IH2 by (exact Hs1 || exact (strictly_sorted_tail y r2 Hs2)).
        split.
        -- intros [e [H1 H2]]. exists e. split; [exact H1 | right; exact H2].
        -- intros [e [H1 [He2 | H2]]]; [| exists e; split; assumption].
           subst e. apply sym_expr_cmp_gt_lt in E. destruct H1 as [He1 | H1].
           ++ subst. exact (False_ind _ (sym_expr_lt_irrefl y E)).
           ++ exfalso. apply (sym_expr_lt_asym y x E).
              exact (strictly_sorted_hd_lt x r1 y Hs1 H1).
Qed.

Lemma eq_intersects_false_iff : forall c1 c2,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  (eq_intersects c1 c2 = false <-> forall e, In e c1 -> In e c2 -> False).
Proof.
  intros c1 c2 Hs1 Hs2.
  pose proof (eq_intersects_iff c1 c2 Hs1 Hs2) as Hiff.
  destruct (eq_intersects c1 c2).
  - split; [discriminate |].
    intro Hdisj. destruct (proj1 Hiff eq_refl) as [e [H1 H2]].
    exfalso. exact (Hdisj e H1 H2).
  - split; [intros _ e H1 H2; assert (H : false = true) by (apply Hiff; exists e; split; assumption); discriminate
          | intros _; reflexivity].
Qed.

(** [eq_subset]: inclusion test on sorted equivalence classes. *)
Fixpoint eq_subset (c1 c2 : eq_class) : bool :=
  match c1 with
  | [] => true
  | x :: r1 =>
      (fix aux (l2 : eq_class) : bool :=
         match l2 with
         | [] => false
         | y :: r2 =>
             match sym_expr_cmp x y with
             | Eq => eq_subset r1 r2
             | Lt => false
             | Gt => aux r2
             end
         end) c2
  end.

Theorem eq_subset_iff : forall c1 c2,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  (eq_subset c1 c2 = true <-> forall e, In e c1 -> In e c2).
Proof.
  induction c1 as [| x r1 IH1].
  - intros c2 _ _. simpl. split; [intros _ e [] | intros _; reflexivity].
  - induction c2 as [| y r2 IH2]; intros Hs1 Hs2; simpl.
    + split; [discriminate |].
      intro Hall. exfalso. exact (Hall x (or_introl eq_refl)).
    + destruct (sym_expr_cmp x y) eqn:E.
      * apply sym_expr_cmp_eq in E. subst y.
        rewrite IH1 by (exact (strictly_sorted_tail x r1 Hs1) || exact (strictly_sorted_tail x r2 Hs2)).
        split.
        -- intros Hall e [He | Hr1]; [left; exact He | right; exact (Hall e Hr1)].
        -- intros Hall e Hr1. destruct (Hall e (or_intror Hr1)) as [He | Hr2]; [| exact Hr2].
           subst. exfalso. exact (strictly_sorted_not_in e r1 Hs1 Hr1).
      * split; [discriminate |].
        intro Hall. destruct (Hall x (or_introl eq_refl)) as [He | Hr2].
        -- subst. rewrite sym_expr_cmp_refl in E. discriminate.
        -- exfalso. apply (sym_expr_lt_asym x y E).
           exact (strictly_sorted_hd_lt y r2 x Hs2 Hr2).
      * rewrite IH2 by (exact Hs1 || exact (strictly_sorted_tail y r2 Hs2)).
        split.
        -- intros Hall e He. right. exact (Hall e He).
        -- intros Hall e He. destruct (Hall e He) as [Heq | Hr2]; [| exact Hr2].
           subst e. apply sym_expr_cmp_gt_lt in E. destruct He as [He | Hr1].
           ++ subst. exact (False_ind _ (sym_expr_lt_irrefl y E)).
           ++ exfalso. apply (sym_expr_lt_asym y x E).
              exact (strictly_sorted_hd_lt x r1 y Hs1 Hr1).
Qed.

Theorem eq_subset_refl : forall c,
  strictly_sorted_exprs c -> eq_subset c c = true.
Proof.
  intros c Hs. apply (eq_subset_iff c c Hs Hs). intros e He. exact He.
Qed.

Theorem eq_subset_trans : forall c1 c2 c3,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  strictly_sorted_exprs c3 ->
  eq_subset c1 c2 = true ->
  eq_subset c2 c3 = true ->
  eq_subset c1 c3 = true.
Proof.
  intros c1 c2 c3 Hs1 Hs2 Hs3 H12 H23.
  rewrite (eq_subset_iff c1 c2 Hs1 Hs2) in H12.
  rewrite (eq_subset_iff c2 c3 Hs2 Hs3) in H23.
  apply (eq_subset_iff c1 c3 Hs1 Hs3).
  intros e He. exact (H23 e (H12 e He)).
Qed.

Theorem eq_subset_sound : forall c1 c2 st,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  eq_subset c1 c2 = true ->
  gamma_eq_class c2 st ->
  gamma_eq_class c1 st.
Proof.
  intros c1 c2 st Hs1 Hs2 Hsub Hgam x y Hx Hy.
  rewrite (eq_subset_iff c1 c2 Hs1 Hs2) in Hsub.
  exact (Hgam x y (Hsub x Hx) (Hsub y Hy)).
Qed.

(** [eq_equal]: structural equality test on equivalence classes. *)
Fixpoint eq_equal (c1 c2 : eq_class) : bool :=
  match c1, c2 with
  | [], [] => true
  | x :: r1, y :: r2 => sym_expr_eqb x y && eq_equal r1 r2
  | _, _ => false
  end.

Theorem eq_equal_eq : forall c1 c2,
  eq_equal c1 c2 = true <-> c1 = c2.
Proof.
  induction c1 as [| x r1 IH]; intros [| y r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hxy Hr].
    apply sym_expr_eqb_eq in Hxy. apply IH in Hr. congruence.
  - inversion H; subst. apply andb_true_iff. split.
    + apply sym_expr_eqb_eq. reflexivity.
    + apply IH. reflexivity.
Qed.

Theorem eq_equal_iff : forall c1 c2,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  (eq_equal c1 c2 = true <-> (forall e, In e c1 <-> In e c2)).
Proof.
  intros c1 c2 Hs1 Hs2. rewrite eq_equal_eq. split.
  - intro H. subst. intro e. tauto.
  - intro Hiff. exact (strictly_sorted_ext c1 c2 Hs1 Hs2 Hiff).
Qed.

(** [eq_filter]: keep expressions satisfying predicate [p], dropping trivial classes. *)
Definition eq_filter (p : sym_expr -> bool) (c : eq_class) : trivial eq_class :=
  to_trivial_class (filter p c).

Lemma filter_sorted : forall p c,
  strictly_sorted_exprs c ->
  strictly_sorted_exprs (filter p c).
Proof.
  intros p c. induction c as [| x r IH]; intro Hs; simpl; [exact I |].
  destruct (p x).
  - apply strictly_sorted_cons_iff. split.
    + exact (IH (strictly_sorted_tail x r Hs)).
    + intros y Hy. apply filter_In in Hy.
      exact (strictly_sorted_hd_lt x r y Hs (proj1 Hy)).
  - exact (IH (strictly_sorted_tail x r Hs)).
Qed.

Theorem eq_filter_wf : forall p c c',
  strictly_sorted_exprs c ->
  eq_filter p c = NonTrivial c' ->
  wf_eq_class c'.
Proof.
  intros p c c' Hs H. unfold eq_filter in H.
  exact (to_trivial_class_wf _ _ (filter_sorted p c Hs) H).
Qed.

Theorem eq_filter_in : forall p c c' e,
  eq_filter p c = NonTrivial c' ->
  (In e c' <-> In e c /\ p e = true).
Proof.
  intros p c c' e H. unfold eq_filter in H.
  apply to_trivial_class_nontrivial in H as [Hc' _]. subst c'.
  apply filter_In.
Qed.

Theorem eq_filter_sound : forall p c c' st,
  eq_filter p c = NonTrivial c' ->
  gamma_eq_class c st ->
  gamma_eq_class c' st.
Proof.
  intros p c c' st H Hgam x y Hx Hy.
  apply (eq_filter_in p c c' x H) in Hx.
  apply (eq_filter_in p c c' y H) in Hy.
  exact (Hgam x y (proj1 Hx) (proj1 Hy)).
Qed.

(** [eq_choose]: return the canonical representative (smallest element) of a class. *)
Definition eq_choose (c : eq_class) : option sym_expr :=
  match c with
  | [] => None
  | x :: _ => Some x
  end.

Theorem eq_choose_in : forall c e,
  eq_choose c = Some e -> In e c.
Proof.
  intros [| x r] e H; simpl in H; [discriminate | inversion H; subst; left; reflexivity].
Qed.

Theorem eq_choose_some : forall c,
  wf_eq_class c -> exists e, eq_choose c = Some e /\ In e c.
Proof.
  intros [| x r] [_ Hlen]; simpl in Hlen; [lia |].
  exists x. split; [reflexivity | left; reflexivity].
Qed.

(** [eq_cardinal]: number of expressions in an equivalence class. *)
Definition eq_cardinal (c : eq_class) : nat := length c.

Theorem eq_cardinal_wf : forall c,
  wf_eq_class c -> (2 <= eq_cardinal c)%nat.
Proof.
  intros c [_ Hlen]. exact Hlen.
Qed.


(** ========================================================================= *)
(** Section 3: Patricia-backed partition invariants and bucket operations     *)
(** ========================================================================= *)

Lemma wf_eq_set_find_wf : forall s e c,
  wf_eq_set s -> eqs_find e s = Some c -> wf_eq_class c /\ In e c.
Proof.
  intros s e c [Hwf [Hbk _]] Hf. unfold eqs_find in Hf.
  destruct (pt_find (sym_expr_hash e) s) as [b|] eqn:Ep; [| discriminate].
  destruct (Hbk _ b Ep) as [_ [Hsb Hall]].
  apply (alist_find_In_iff b e c Hsb) in Hf.
  destruct (Hall e c Hf) as [_ [Hwfc Hin]]. split; assumption.
Qed.

Lemma wf_eq_set_coherent : forall s e c e',
  wf_eq_set s -> eqs_find e s = Some c -> In e' c -> eqs_find e' s = Some c.
Proof.
  intros s e c e' [_ [_ Hcoh]] Hf Hin. exact (Hcoh e c Hf e' Hin).
Qed.

Lemma wf_eq_set_ext : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (forall e, eqs_find e s1 = eqs_find e s2) ->
  s1 = s2.
Proof.
  intros s1 s2 [Hwf1 [Hbk1 _]] [Hwf2 [Hbk2 _]] Hfind.
  apply wf_ptree_canonical; [exact Hwf1 | exact Hwf2 |].
  intro k.
  destruct (pt_find k s1) as [b1|] eqn:E1; destruct (pt_find k s2) as [b2|] eqn:E2.
  - f_equal.
    destruct (Hbk1 k b1 E1) as [_ [Hs1 Hall1]].
    destruct (Hbk2 k b2 E2) as [_ [Hs2 Hall2]].
    apply strictly_sorted_alist_ext; [exact Hs1 | exact Hs2 |].
    intro e.
    destruct (Z.eq_dec (sym_expr_hash e) k) as [Hk | Hnk].
    + specialize (Hfind e). unfold eqs_find in Hfind. rewrite Hk, E1, E2 in Hfind. exact Hfind.
    + destruct (alist_find e b1) as [c1|] eqn:F1.
      * exfalso. apply (alist_find_In_iff b1 e c1 Hs1) in F1.
        destruct (Hall1 e c1 F1) as [He _]. contradiction.
      * destruct (alist_find e b2) as [c2|] eqn:F2; [| reflexivity].
        exfalso. apply (alist_find_In_iff b2 e c2 Hs2) in F2.
        destruct (Hall2 e c2 F2) as [He _]. contradiction.
  - exfalso. destruct (Hbk1 k b1 E1) as [Hne1 [Hs1 Hall1]].
    destruct b1 as [| [e c] r1]; [contradiction |].
    destruct (Hall1 e c (or_introl eq_refl)) as [Hk _].
    specialize (Hfind e). unfold eqs_find in Hfind. rewrite Hk, E1, E2 in Hfind.
    assert (Ha : alist_find e ((e, c) :: r1) = Some c)
      by (apply (alist_find_In_iff _ e c Hs1); left; reflexivity).
    congruence.
  - exfalso. destruct (Hbk2 k b2 E2) as [Hne2 [Hs2 Hall2]].
    destruct b2 as [| [e c] r2]; [contradiction |].
    destruct (Hall2 e c (or_introl eq_refl)) as [Hk _].
    specialize (Hfind e). unfold eqs_find in Hfind. rewrite Hk, E1, E2 in Hfind.
    assert (Ha : alist_find e ((e, c) :: r2) = Some c)
      by (apply (alist_find_In_iff _ e c Hs2); left; reflexivity).
    congruence.
  - reflexivity.
Qed.

(** Low-level Patricia bucket put and delete helpers. *)
Definition eqs_put_hc (intern : eq_set -> eq_set) (e : sym_expr) (c : eq_class)
  (s : eq_set) : eq_set :=
  pt_replace_hc intern
    (fun ob =>
       Some (match ob with
             | None => [(e, c)]
             | Some b => alist_add e c b
             end))
    (sym_expr_hash e) s.

Definition eqs_del_hc (intern : eq_set -> eq_set) (e : sym_expr) (s : eq_set) : eq_set :=
  pt_replace_hc intern
    (fun ob =>
       match ob with
       | None => None
       | Some b =>
           match alist_remove e b with
           | [] => None
           | b' => Some b'
           end
       end)
    (sym_expr_hash e) s.

Definition eqs_put_class_hc (intern : eq_set -> eq_set) (keys : list sym_expr)
  (c : eq_class) (s : eq_set) : eq_set :=
  fold_left (fun acc x => eqs_put_hc intern x c acc) keys s.

Definition eqs_del_list_hc (intern : eq_set -> eq_set) (keys : list sym_expr)
  (s : eq_set) : eq_set :=
  fold_left (fun acc x => eqs_del_hc intern x acc) keys s.

Definition wf_eq_map (s : eq_set) : Prop :=
  wf_ptree s /\
  (forall k b, pt_find k s = Some b -> wf_eq_bucket k b).

Lemma eqs_put_hc_spec : forall intern e c s,
  (forall x, intern x = x) ->
  wf_eq_map s ->
  wf_eq_class c ->
  In e c ->
  wf_eq_map (eqs_put_hc intern e c s) /\
  (forall k, eqs_find k (eqs_put_hc intern e c s) =
             if sym_expr_eqb k e then Some c else eqs_find k s).
Proof.
  intros intern e c s Hintern [Hwf Hbk] Hwfc Hec. unfold eqs_put_hc.
  split.
  - split; [apply wf_pt_replace_hc; assumption |].
    intros k b Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k (sym_expr_hash e)) eqn:Ek.
    + apply Z.eqb_eq in Ek. subst k. inversion Hf; subst; clear Hf.
      destruct (pt_find (sym_expr_hash e) s) as [b0|] eqn:Ep.
      * destruct (Hbk _ b0 Ep) as [_ [Hs0 Hall0]].
        split; [apply alist_add_nonempty |].
        split; [apply alist_add_sorted; exact Hs0 |].
        intros x cx Hin.
        apply (alist_add_in_iff e c b0 x cx Hs0) in Hin as [[Hx Hcx] | [_ Hin0]];
          [subst; auto | exact (Hall0 x cx Hin0)].
      * split; [discriminate | split; [exact I |]].
        intros x cx [Heq | []]. inversion Heq; subst; auto.
    + exact (Hbk k b Hf).
  - intro k. unfold eqs_find.
    rewrite pt_find_replace_hc by assumption.
    destruct (Z.eqb (sym_expr_hash k) (sym_expr_hash e)) eqn:Eh.
    + apply Z.eqb_eq in Eh. rewrite Eh.
      destruct (pt_find (sym_expr_hash e) s) as [b0|] eqn:Ep.
      * destruct (Hbk _ b0 Ep) as [_ [Hs0 _]]. apply alist_find_add. exact Hs0.
      * simpl. destruct (sym_expr_cmp k e) eqn:Ec; unfold sym_expr_eqb; rewrite Ec; reflexivity.
    + destruct (sym_expr_eqb k e) eqn:Ek; [| reflexivity].
      apply sym_expr_eqb_eq in Ek. subst k. rewrite Z.eqb_refl in Eh. discriminate.
Qed.

Lemma eqs_del_hc_spec : forall intern e s,
  (forall x, intern x = x) ->
  wf_eq_map s ->
  wf_eq_map (eqs_del_hc intern e s) /\
  (forall k, eqs_find k (eqs_del_hc intern e s) =
             if sym_expr_eqb k e then None else eqs_find k s).
Proof.
  intros intern e s Hintern [Hwf Hbk]. unfold eqs_del_hc.
  split.
  - split; [apply wf_pt_replace_hc; assumption |].
    intros k b Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k (sym_expr_hash e)) eqn:Ek.
    + apply Z.eqb_eq in Ek. subst k.
      destruct (pt_find (sym_expr_hash e) s) as [b0|] eqn:Ep; [| discriminate].
      destruct (Hbk _ b0 Ep) as [_ [Hs0 Hall0]].
      destruct (alist_remove e b0) as [| p r] eqn:Er; [discriminate |].
      inversion Hf; subst b.
      split; [discriminate |].
      split; [rewrite <- Er; apply alist_remove_sorted; exact Hs0 |].
      intros x cx Hin. rewrite <- Er in Hin.
      apply (alist_remove_in_iff e b0 x cx Hs0) in Hin as [_ Hin0].
      exact (Hall0 x cx Hin0).
    + exact (Hbk k b Hf).
  - intro k. unfold eqs_find.
    rewrite pt_find_replace_hc by assumption.
    destruct (Z.eqb (sym_expr_hash k) (sym_expr_hash e)) eqn:Eh.
    + apply Z.eqb_eq in Eh. rewrite Eh.
      destruct (pt_find (sym_expr_hash e) s) as [b0|] eqn:Ep.
      * destruct (Hbk _ b0 Ep) as [_ [Hs0 _]].
        pose proof (alist_find_remove e b0 k Hs0) as Hr.
        destruct (alist_remove e b0) as [| p r] eqn:Er; [simpl in Hr; exact Hr | exact Hr].
      * destruct (sym_expr_eqb k e); reflexivity.
    + destruct (sym_expr_eqb k e) eqn:Ek; [| reflexivity].
      apply sym_expr_eqb_eq in Ek. subst k. rewrite Z.eqb_refl in Eh. discriminate.
Qed.

Lemma eqs_put_class_hc_spec : forall intern keys c s,
  (forall x, intern x = x) ->
  wf_eq_map s ->
  wf_eq_class c ->
  (forall x, In x keys -> In x c) ->
  wf_eq_map (eqs_put_class_hc intern keys c s) /\
  (forall k, eqs_find k (eqs_put_class_hc intern keys c s) =
             if existsb (sym_expr_eqb k) keys then Some c else eqs_find k s).
Proof.
  intros intern keys. induction keys as [| x r IH]; intros c s Hintern Hwf Hwfc Hsub; simpl.
  - split; [exact Hwf | intro k; reflexivity].
  - destruct (eqs_put_hc_spec intern x c s Hintern Hwf Hwfc (Hsub x (or_introl eq_refl))) as [Hwf1 Hf1].
    destruct (IH c (eqs_put_hc intern x c s) Hintern Hwf1 Hwfc
                (fun y Hy => Hsub y (or_intror Hy))) as [Hwf2 Hf2].
    split; [exact Hwf2 |].
    intro k. rewrite Hf2, Hf1.
    destruct (sym_expr_eqb k x) eqn:Ex; destruct (existsb (sym_expr_eqb k) r) eqn:Er;
      reflexivity.
Qed.

Lemma eqs_del_list_hc_spec : forall intern keys s,
  (forall x, intern x = x) ->
  wf_eq_map s ->
  wf_eq_map (eqs_del_list_hc intern keys s) /\
  (forall k, eqs_find k (eqs_del_list_hc intern keys s) =
             if existsb (sym_expr_eqb k) keys then None else eqs_find k s).
Proof.
  intros intern keys. induction keys as [| x r IH]; intros s Hintern Hwf; simpl.
  - split; [exact Hwf | intro k; reflexivity].
  - destruct (eqs_del_hc_spec intern x s Hintern Hwf) as [Hwf1 Hf1].
    destruct (IH (eqs_del_hc intern x s) Hintern Hwf1) as [Hwf2 Hf2].
    split; [exact Hwf2 |].
    intro k. rewrite Hf2, Hf1.
    destruct (sym_expr_eqb k x); destruct (existsb (sym_expr_eqb k) r); reflexivity.
Qed.

Lemma existsb_sym_expr_eqb_iff : forall k l,
  existsb (sym_expr_eqb k) l = true <-> In k l.
Proof.
  intros k l. rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply sym_expr_eqb_eq in Heq. subst. exact Hin.
  - intro Hin. exists k. split; [exact Hin | apply sym_expr_eqb_eq; reflexivity].
Qed.

(** Bucket-level equality, inclusion, intersection, and filtering. *)
Fixpoint eq_bucket_eqb (b1 b2 : eq_bucket) : bool :=
  match b1, b2 with
  | [], [] => true
  | (e1, c1) :: r1, (e2, c2) :: r2 =>
      sym_expr_eqb e1 e2 && eq_equal c1 c2 && eq_bucket_eqb r1 r2
  | _, _ => false
  end.

Lemma eq_bucket_eqb_eq : forall b1 b2, eq_bucket_eqb b1 b2 = true <-> b1 = b2.
Proof.
  induction b1 as [| [e1 c1] r1 IH]; intros [| [e2 c2] r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hec Hr].
    apply andb_true_iff in Hec as [He Hc].
    apply sym_expr_eqb_eq in He. apply eq_equal_eq in Hc. apply IH in Hr. congruence.
  - inversion H; subst.
    rewrite (proj2 (sym_expr_eqb_eq e2 e2) eq_refl), (proj2 (eq_equal_eq c2 c2) eq_refl).
    apply IH. reflexivity.
Qed.

Lemma eq_bucket_eqb_refl : forall b, eq_bucket_eqb b b = true.
Proof. intro b. apply eq_bucket_eqb_eq. reflexivity. Qed.

Fixpoint eq_bucket_subset (b1 b2 : eq_bucket) : bool :=
  match b1 with
  | [] => true
  | (e1, c1) :: r1 =>
      (fix aux (m2 : eq_bucket) : bool :=
         match m2 with
         | [] => false
         | (e2, c2) :: r2 =>
             match sym_expr_cmp e1 e2 with
             | Eq => eq_subset c1 c2 && eq_bucket_subset r1 r2
             | Lt => false
             | Gt => aux r2
             end
         end) b2
  end.

Definition eq_bucket_subset_idem (b1 b2 : eq_bucket) : bool :=
  eq_bucket_eqb b1 b2 || eq_bucket_subset b1 b2.

Lemma eq_bucket_subset_idem_refl : forall b, eq_bucket_subset_idem b b = true.
Proof. intro b. unfold eq_bucket_subset_idem. rewrite eq_bucket_eqb_refl. reflexivity. Qed.

Lemma eq_bucket_subset_iff : forall b1 b2,
  strictly_sorted_alist b1 ->
  strictly_sorted_alist b2 ->
  (eq_bucket_subset b1 b2 = true <->
   forall e c1, alist_find e b1 = Some c1 ->
     exists c2, alist_find e b2 = Some c2 /\ eq_subset c1 c2 = true).
Proof.
  induction b1 as [| [e1 c1] r1 IH1].
  - intros b2 _ _. simpl. split; [intros _ e c1 H; discriminate | intros _; reflexivity].
  - induction b2 as [| [e2 c2] r2 IH2]; intros Hs1 Hs2; simpl.
    + split; [discriminate |].
      intro H. destruct (H e1 c1) as [c2 [H2 _]];
        [rewrite sym_expr_cmp_refl; reflexivity | discriminate].
    + destruct (sym_expr_cmp e1 e2) eqn:E.
      * apply sym_expr_cmp_eq in E. subst e2.
        rewrite andb_true_iff, IH1
          by (exact (strictly_sorted_alist_tail e1 c1 r1 Hs1)
              || exact (strictly_sorted_alist_tail e1 c2 r2 Hs2)).
        split.
        -- intros [Hsub Hr] e cx Hf.
           destruct (sym_expr_cmp e e1) eqn:Ee; [inversion Hf; subst; exists c2; auto | discriminate |].
           exact (Hr e cx Hf).
        -- intro Hall. split.
           ++ destruct (Hall e1 c1) as [cx [Hx Hsub]];
                [rewrite sym_expr_cmp_refl; reflexivity |].
              rewrite sym_expr_cmp_refl in Hx. inversion Hx; subst. exact Hsub.
           ++ intros e cx Hf.
              apply (alist_find_In_iff r1 e cx (strictly_sorted_alist_tail e1 c1 r1 Hs1)) in Hf.
              pose proof (strictly_sorted_alist_hd_lt e1 c1 r1 e cx Hs1 Hf) as Hlt.
              assert (Hgt : sym_expr_cmp e e1 = Gt).
              { rewrite sym_expr_cmp_antisym, Hlt. reflexivity. }
              destruct (Hall e cx) as [cy [Hy Hsub]].
              { rewrite Hgt. apply (alist_find_In_iff r1 e cx (strictly_sorted_alist_tail e1 c1 r1 Hs1)). exact Hf. }
              rewrite Hgt in Hy. exists cy. split; assumption.
      * split; [discriminate |].
        intro Hall. destruct (Hall e1 c1) as [cy [Hy _]];
          [rewrite sym_expr_cmp_refl; reflexivity |].
        rewrite E in Hy. discriminate.
      * rewrite IH2 by (exact Hs1 || exact (strictly_sorted_alist_tail e2 c2 r2 Hs2)).
        split.
        -- intros Hr e cx Hf.
           destruct (Hr e cx Hf) as [cy [Hy Hsub]].
           apply (alist_find_In_iff r2 e cy (strictly_sorted_alist_tail e2 c2 r2 Hs2)) in Hy.
           pose proof (strictly_sorted_alist_hd_lt e2 c2 r2 e cy Hs2 Hy) as Hlt.
           assert (Hgt : sym_expr_cmp e e2 = Gt).
           { rewrite sym_expr_cmp_antisym, Hlt. reflexivity. }
           exists cy. rewrite Hgt. split;
             [apply (alist_find_In_iff r2 e cy (strictly_sorted_alist_tail e2 c2 r2 Hs2)); exact Hy | exact Hsub].
        -- intros Hall e cx Hf.
           destruct (Hall e cx Hf) as [cy [Hy Hsub]].
           apply (alist_find_In_iff ((e1, c1) :: r1) e cx Hs1) in Hf.
           assert (Hgt : sym_expr_cmp e e2 = Gt).
           { destruct Hf as [Heq | Hr1].
             - inversion Heq; subst. exact E.
             - apply sym_expr_cmp_gt_lt_swap in E.
               pose proof (strictly_sorted_alist_hd_lt e1 c1 r1 e cx Hs1 Hr1) as Hlt.
               pose proof (sym_expr_cmp_trans e2 e1 e E Hlt) as H2e.
               rewrite sym_expr_cmp_antisym, H2e. reflexivity. }
           rewrite Hgt in Hy. exists cy. split; assumption.
Qed.

Fixpoint eq_bucket_inter_raw (b1 b2 : eq_bucket) : eq_bucket :=
  match b1 with
  | [] => []
  | (e1, c1) :: r1 =>
      (fix aux (m2 : eq_bucket) : eq_bucket :=
         match m2 with
         | [] => []
         | (e2, c2) :: r2 =>
             match sym_expr_cmp e1 e2 with
             | Eq =>
                 match eq_inter c1 c2 with
                 | Trivial => eq_bucket_inter_raw r1 r2
                 | NonTrivial c => (e1, c) :: eq_bucket_inter_raw r1 r2
                 end
             | Lt => eq_bucket_inter_raw r1 m2
             | Gt => aux r2
             end
         end) b2
  end.

Definition eq_bucket_inter (b1 b2 : eq_bucket) : option eq_bucket :=
  match eq_bucket_inter_raw b1 b2 with
  | [] => None
  | b => Some b
  end.

Definition eq_bucket_inter_idem (b1 b2 : eq_bucket) : option eq_bucket :=
  if eq_bucket_eqb b1 b2 then Some b1 else eq_bucket_inter b1 b2.

Lemma eq_bucket_inter_idem_refl : forall b, eq_bucket_inter_idem b b = Some b.
Proof. intro b. unfold eq_bucket_inter_idem. rewrite eq_bucket_eqb_refl. reflexivity. Qed.

Lemma eq_bucket_inter_raw_in : forall b1 b2 e c,
  strictly_sorted_alist b1 ->
  strictly_sorted_alist b2 ->
  (In (e, c) (eq_bucket_inter_raw b1 b2) <->
   exists c1 c2, In (e, c1) b1 /\ In (e, c2) b2 /\ eq_inter c1 c2 = NonTrivial c).
Proof.
  induction b1 as [| [e1 c1] r1 IH1].
  - intros b2 e c _ _. simpl. split; [contradiction | intros [c1 [c2 [[] _]]]].
  - induction b2 as [| [e2 c2] r2 IH2]; intros e c Hs1 Hs2; simpl.
    + split; [contradiction | intros [c1' [c2' [_ [[] _]]]]].
    + destruct (sym_expr_cmp e1 e2) eqn:E.
      * apply sym_expr_cmp_eq in E. subst e2.
        destruct (eq_inter c1 c2) as [| ci] eqn:Ei.
        -- rewrite IH1 by (exact (strictly_sorted_alist_tail e1 c1 r1 Hs1)
                           || exact (strictly_sorted_alist_tail e1 c2 r2 Hs2)).
           split.
           ++ intros [x1 [x2 [H1 [H2 Hx]]]]. exists x1, x2. auto.
           ++ intros [x1 [x2 [[H1 | H1] [[H2 | H2] Hx]]]].
              ** inversion H1; inversion H2; subst. congruence.
              ** inversion H1; subst.
                 exfalso. pose proof (strictly_sorted_alist_hd_lt e c2 r2 e x2 Hs2 H2) as Hlt.
                 unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
              ** inversion H2; subst.
                 exfalso. pose proof (strictly_sorted_alist_hd_lt e c1 r1 e x1 Hs1 H1) as Hlt.
                 unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
              ** exists x1, x2. auto.
        -- simpl. rewrite IH1 by (exact (strictly_sorted_alist_tail e1 c1 r1 Hs1)
                                  || exact (strictly_sorted_alist_tail e1 c2 r2 Hs2)).
           split.
           ++ intros [Heq | [x1 [x2 [H1 [H2 Hx]]]]].
              ** inversion Heq; subst. exists c1, c2. auto.
              ** exists x1, x2. auto.
           ++ intros [x1 [x2 [[H1 | H1] [[H2 | H2] Hx]]]].
              ** inversion H1; inversion H2; subst. left. congruence.
              ** inversion H1; subst.
                 exfalso. pose proof (strictly_sorted_alist_hd_lt e c2 r2 e x2 Hs2 H2) as Hlt.
                 unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
              ** inversion H2; subst.
                 exfalso. pose proof (strictly_sorted_alist_hd_lt e c1 r1 e x1 Hs1 H1) as Hlt.
                 unfold sym_expr_lt in Hlt. rewrite sym_expr_cmp_refl in Hlt. discriminate.
              ** right. exists x1, x2. auto.
      * rewrite IH1 by (exact (strictly_sorted_alist_tail e1 c1 r1 Hs1) || exact Hs2).
        split.
        -- intros [x1 [x2 [H1 [H2 Hx]]]]. exists x1, x2. auto.
        -- intros [x1 [x2 [[H1 | H1] [[H2 | H2] Hx]]]]; try (exists x1, x2; simpl; auto).
           ++ inversion H1; inversion H2; subst. rewrite sym_expr_cmp_refl in E. discriminate.
           ++ inversion H1; subst.
              exfalso. pose proof (strictly_sorted_alist_hd_lt e2 c2 r2 e x2 Hs2 H2) as Hlt.
              pose proof (sym_expr_cmp_trans e e2 e E Hlt) as Hc.
              rewrite sym_expr_cmp_refl in Hc. discriminate.
      * rewrite IH2 by (exact Hs1 || exact (strictly_sorted_alist_tail e2 c2 r2 Hs2)).
        split.
        -- intros [x1 [x2 [H1 [H2 Hx]]]]. exists x1, x2. auto.
        -- intros [x1 [x2 [[H1 | H1] [[H2 | H2] Hx]]]]; try (exists x1, x2; simpl; auto).
           ++ inversion H1; inversion H2; subst. rewrite sym_expr_cmp_refl in E. discriminate.
           ++ inversion H2; subst.
              exfalso. apply sym_expr_cmp_gt_lt_swap in E.
              pose proof (strictly_sorted_alist_hd_lt e1 c1 r1 e x1 Hs1 H1) as Hlt.
              pose proof (sym_expr_cmp_trans e e1 e E Hlt) as Hc.
              rewrite sym_expr_cmp_refl in Hc. discriminate.
Qed.

Lemma eq_bucket_inter_raw_sorted : forall b1 b2,
  strictly_sorted_alist b1 ->
  strictly_sorted_alist b2 ->
  strictly_sorted_alist (eq_bucket_inter_raw b1 b2).
Proof.
  induction b1 as [| [e1 c1] r1 IH1].
  - intros b2 _ _. exact I.
  - induction b2 as [| [e2 c2] r2 IH2]; intros Hs1 Hs2; simpl; [exact I |].
    destruct (sym_expr_cmp e1 e2) eqn:E.
    + apply sym_expr_cmp_eq in E. subst e2.
      destruct (eq_inter c1 c2) as [| ci].
      * exact (IH1 r2 (strictly_sorted_alist_tail e1 c1 r1 Hs1)
                      (strictly_sorted_alist_tail e1 c2 r2 Hs2)).
      * apply strictly_sorted_alist_cons_iff. split.
        -- exact (IH1 r2 (strictly_sorted_alist_tail e1 c1 r1 Hs1)
                         (strictly_sorted_alist_tail e1 c2 r2 Hs2)).
        -- intros y cy Hin.
           apply (eq_bucket_inter_raw_in r1 r2 y cy
                    (strictly_sorted_alist_tail e1 c1 r1 Hs1)
                    (strictly_sorted_alist_tail e1 c2 r2 Hs2)) in Hin as [x1 [x2 [H1 _]]].
           exact (strictly_sorted_alist_hd_lt e1 c1 r1 y x1 Hs1 H1).
    + exact (IH1 ((e2, c2) :: r2) (strictly_sorted_alist_tail e1 c1 r1 Hs1) Hs2).
    + exact (IH2 Hs1 (strictly_sorted_alist_tail e2 c2 r2 Hs2)).
Qed.

Fixpoint eq_bucket_filter_raw (p : sym_expr -> bool) (b : eq_bucket) : eq_bucket :=
  match b with
  | [] => []
  | (e, c) :: r =>
      if p e then
        match eq_filter p c with
        | Trivial => eq_bucket_filter_raw p r
        | NonTrivial c' => (e, c') :: eq_bucket_filter_raw p r
        end
      else eq_bucket_filter_raw p r
  end.

Definition eq_bucket_filter (p : sym_expr -> bool) (b : eq_bucket) : option eq_bucket :=
  match eq_bucket_filter_raw p b with
  | [] => None
  | b' => Some b'
  end.

Lemma eq_bucket_filter_raw_in : forall p b e c',
  In (e, c') (eq_bucket_filter_raw p b) <->
  exists c, In (e, c) b /\ p e = true /\ eq_filter p c = NonTrivial c'.
Proof.
  intros p b. induction b as [| [x cx] r IH]; intros e c'; simpl.
  - split; [contradiction | intros [c [[] _]]].
  - destruct (p x) eqn:Px.
    + destruct (eq_filter p cx) as [| cx'] eqn:Ef.
      * rewrite IH. split.
        -- intros [c [Hr [Pe Ec]]]. exists c. auto.
        -- intros [c [[Heq | Hr] [Pe Ec]]]; [inversion Heq; subst; congruence | exists c; auto].
      * simpl. rewrite IH. split.
        -- intros [Heq | [c [Hr [Pe Ec]]]]; [inversion Heq; subst; exists cx; auto | exists c; auto].
        -- intros [c [[Heq | Hr] [Pe Ec]]]; [inversion Heq; subst; left; congruence | right; exists c; auto].
    + rewrite IH. split.
      * intros [c [Hr [Pe Ec]]]. exists c. auto.
      * intros [c [[Heq | Hr] [Pe Ec]]]; [inversion Heq; subst; congruence | exists c; auto].
Qed.

Lemma eq_bucket_filter_raw_sorted : forall p b,
  strictly_sorted_alist b ->
  strictly_sorted_alist (eq_bucket_filter_raw p b).
Proof.
  intros p b. induction b as [| [x cx] r IH]; intro Hs; simpl; [exact I |].
  pose proof (strictly_sorted_alist_tail x cx r Hs) as Hsr.
  destruct (p x); [| exact (IH Hsr)].
  destruct (eq_filter p cx) as [| cx']; [exact (IH Hsr) |].
  apply strictly_sorted_alist_cons_iff. split; [exact (IH Hsr) |].
  intros y cy Hin. apply eq_bucket_filter_raw_in in Hin as [c [Hr _]].
  exact (strictly_sorted_alist_hd_lt x cx r y c Hs Hr).
Qed.

(** Collect distinct equivalence classes in sorted head order (for pretty-printing,
    [eqs_cardinal], and differential inspection). *)
Fixpoint classes_insert (c : eq_class) (acc : list eq_class) : list eq_class :=
  match acc with
  | [] => [c]
  | c' :: rest =>
      if eq_equal c c' then acc
      else
        match c, c' with
        | h :: _, h' :: _ =>
            match sym_expr_cmp h h' with
            | Lt => c :: c' :: rest
            | Eq => c :: c' :: rest
            | Gt => c' :: classes_insert c rest
            end
        | _, _ => c :: c' :: rest
        end
  end.

Lemma classes_insert_in : forall c acc x,
  In x (classes_insert c acc) <-> x = c \/ In x acc.
Proof.
  intros c acc. induction acc as [| c' r IH]; intro x; simpl; [intuition congruence |].
  destruct (eq_equal c c') eqn:Eeq.
  - apply eq_equal_eq in Eeq. subst c'. simpl. intuition congruence.
  - destruct c as [| h t]; [simpl; intuition congruence |].
    destruct c' as [| h' t']; [simpl; intuition congruence |].
    destruct (sym_expr_cmp h h'); simpl;
      [intuition congruence | intuition congruence | rewrite IH; tauto].
Qed.

Definition eqs_classes (s : eq_set) : list eq_class :=
  pt_fold (fun _ b acc => fold_left (fun a ec => classes_insert (snd ec) a) b acc) s [].

Lemma fold_left_classes_insert_in : forall (b : eq_bucket) acc c,
  In c (fold_left (fun a ec => classes_insert (snd ec) a) b acc) <->
  In c acc \/ exists e, In (e, c) b.
Proof.
  induction b as [| [e0 c0] r IH]; intros acc c; simpl.
  - split; [intro H; left; exact H | intros [H | [e []]]; exact H].
  - rewrite IH, classes_insert_in. split.
    + intros [[Heq | Hacc] | [e Hr]].
      * subst c0. right. exists e0. left. reflexivity.
      * left. exact Hacc.
      * right. exists e. right. exact Hr.
    + intros [Hacc | [e [Heq | Hr]]].
      * left. right. exact Hacc.
      * inversion Heq; subst. left. left. reflexivity.
      * right. exists e. exact Hr.
Qed.

Lemma eqs_classes_in_iff : forall s c,
  wf_eq_set s ->
  (In c (eqs_classes s) <-> exists e, eqs_find e s = Some c).
Proof.
  intros s c [Hwf [Hbk _]]. unfold eqs_classes. rewrite pt_fold_to_list.
  assert (Hgen : forall l acc,
    (forall k b, In (k, b) l -> wf_eq_bucket k b) ->
    (In c (fold_left (fun a kv => fold_left (fun a0 ec => classes_insert (snd ec) a0) (snd kv) a) l acc) <->
     In c acc \/ exists k b e, In (k, b) l /\ In (e, c) b)).
  { induction l as [| [k0 b0] r IH]; intros acc Hall; simpl.
    - split; [intro H; left; exact H | intros [H | [k [b [e [[] _]]]]]; exact H].
    - rewrite IH, fold_left_classes_insert_in by (intros k b Hin; exact (Hall k b (or_intror Hin))).
      split.
      + intros [[Hacc | [e He]] | [k [b [e [Hr He]]]]].
        * left. exact Hacc.
        * right. exists k0, b0, e. split; [left; reflexivity | exact He].
        * right. exists k, b, e. split; [right; exact Hr | exact He].
      + intros [Hacc | [k [b [e [[Heq | Hr] He]]]]].
        * left. left. exact Hacc.
        * inversion Heq; subst. left. right. exists e. exact He.
        * right. exists k, b, e. split; assumption. }
  rewrite Hgen by (intros k b Hin; apply (pt_to_list_In_iff s Hwf) in Hin; exact (Hbk k b Hin)).
  split.
  - intros [[] | [k [b [e [Hin Heb]]]]].
    apply (pt_to_list_In_iff s Hwf) in Hin.
    destruct (Hbk k b Hin) as [_ [Hsb Hallb]].
    destruct (Hallb e c Heb) as [Hk _]. subst k.
    exists e. unfold eqs_find. rewrite Hin. apply (alist_find_In_iff b e c Hsb). exact Heb.
  - intros [e Hf]. right. unfold eqs_find in Hf.
    destruct (pt_find (sym_expr_hash e) s) as [b|] eqn:Ep; [| discriminate].
    destruct (Hbk _ b Ep) as [_ [Hsb _]].
    exists (sym_expr_hash e), b, e. split.
    + apply (pt_to_list_In_iff s Hwf). exact Ep.
    + apply (alist_find_In_iff b e c Hsb). exact Hf.
Qed.

(** ========================================================================= *)
(** Section 4: [Equality.Set] operations on Patricia-backed [eq_set]          *)
(** ========================================================================= *)

Definition eqs_empty : eq_set := pt_empty.

Definition eqs_is_empty (s : eq_set) : bool := pt_is_empty s.

Definition eqs_contains (e : sym_expr) (s : eq_set) : bool :=
  match eqs_find e s with
  | Some _ => true
  | None => false
  end.

Definition eqs_mem (target : eq_class) (s : eq_set) : bool :=
  match target with
  | [] => true
  | h :: _ =>
      match eqs_find h s with
      | Some c => eq_subset target c
      | None => false
      end
  end.

Fixpoint eqs_collect_merged (keys : list sym_expr) (s : eq_set) (acc : eq_class) : eq_class :=
  match keys with
  | [] => acc
  | x :: rest =>
      match eqs_find x s with
      | None => eqs_collect_merged rest s acc
      | Some cx => eqs_collect_merged rest s (eq_union acc cx)
      end
  end.

Definition eqs_add_class_hc (h : eq_hc_hooks) (c : eq_class) (s : eq_set) : eq_set :=
  let merged := eqs_collect_merged c s c in
  eqs_put_class_hc (hc_intern_eqs h) merged merged s.

Definition eqs_add_class (c : eq_class) (s : eq_set) : eq_set :=
  eqs_add_class_hc eq_hc_default c s.

Definition eqs_unite_hc (h : eq_hc_hooks) (e1 e2 : sym_expr) (s : eq_set) : eq_set :=
  match eq_pair e1 e2 with
  | Trivial => s
  | NonTrivial c =>
      match eqs_find e1 s with
      | Some c1 => if eq_mem e2 c1 then s else eqs_add_class_hc h c s
      | None => eqs_add_class_hc h c s
      end
  end.

Definition eqs_unite (e1 e2 : sym_expr) (s : eq_set) : eq_set :=
  eqs_unite_hc eq_hc_default e1 e2 s.

Definition eqs_diff_for_union_hc (h : eq_hc_hooks) (s1 s2 : eq_set) : eq_set :=
  pt_generic_merge_hc (hc_intern_eqs h)
    (fun a b => if hc_fast_eq_eqs h a b then Some Empty else None)
    (fun t => t)
    (fun _ => Empty)
    (fun _ b1 b2 => if hc_val_eq_eqs h b1 b2 || eq_bucket_eqb b1 b2 then None else Some b1)
    s1 s2.

Definition eqs_union_hc (h : eq_hc_hooks) (s1 s2 : eq_set) : eq_set :=
  if hc_fast_eq_eqs h s1 s2 then s2
  else if eqs_is_empty s1 then s2
  else if eqs_is_empty s2 then s1
  else
    let diff_s1 := eqs_diff_for_union_hc h s1 s2 in
    pt_fold
      (fun _ b acc =>
         fold_left
           (fun a ec =>
              match ec with
              | (e, c) =>
                  match c with
                  | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a else a
                  | [] => a
                  end
              end)
           b acc)
      diff_s1 s2.

Definition eqs_union (s1 s2 : eq_set) : eq_set :=
  eqs_union_hc eq_hc_default s1 s2.

Definition eqs_inter_hc (h : eq_hc_hooks) (s1 s2 : eq_set) : eq_set :=
  pt_inter_hc (hc_intern_eqs h) (hc_fast_eq_eqs h) (hc_val_eq_eqs h)
    (fun _ b1 b2 => eq_bucket_inter_idem b1 b2) s1 s2.

Definition eqs_inter (s1 s2 : eq_set) : eq_set :=
  eqs_inter_hc eq_hc_default s1 s2.

Definition eqs_subset_fast (fast_eq : eq_set -> eq_set -> bool)
  (val_fast_eq : eq_bucket -> eq_bucket -> bool) (s1 s2 : eq_set) : bool :=
  pt_is_included fast_eq val_fast_eq eq_bucket_subset_idem s1 s2.

Definition eqs_subset (s1 s2 : eq_set) : bool :=
  eqs_subset_fast (fun _ _ => false) (fun _ _ => false) s1 s2.

Definition eqs_equal_fast (fast_eq : eq_set -> eq_set -> bool)
  (val_fast_eq : eq_bucket -> eq_bucket -> bool) (s1 s2 : eq_set) : bool :=
  pt_equal fast_eq val_fast_eq eq_bucket_eqb s1 s2.

Definition eqs_equal (s1 s2 : eq_set) : bool :=
  eqs_equal_fast (fun _ _ => false) (fun _ _ => false) s1 s2.

Definition eqs_remove_found_tracked_hc (h : eq_hc_hooks) (e : sym_expr) (c : eq_class)
  (s : eq_set) : eq_set * list sym_expr :=
  match eq_remove e c with
  | Trivial => (eqs_del_list_hc (hc_intern_eqs h) c s, c)
  | NonTrivial c' =>
      (eqs_put_class_hc (hc_intern_eqs h) c' c' (eqs_del_hc (hc_intern_eqs h) e s), [e])
  end.

Definition eqs_remove_expr_tracked_hc (h : eq_hc_hooks) (e : sym_expr) (s : eq_set)
  : eq_set * list sym_expr :=
  match eqs_find e s with
  | None => (s, [])
  | Some c => eqs_remove_found_tracked_hc h e c s
  end.

Definition eqs_remove_expr_hc (h : eq_hc_hooks) (e : sym_expr) (s : eq_set) : eq_set :=
  fst (eqs_remove_expr_tracked_hc h e s).

Definition eqs_remove_expr (e : sym_expr) (s : eq_set) : eq_set :=
  eqs_remove_expr_hc eq_hc_default e s.

Definition eqs_filter_exprs_hc (h : eq_hc_hooks) (p : sym_expr -> bool) (s : eq_set) : eq_set :=
  pt_filter_map_hc (hc_intern_eqs h) (fun _ b => eq_bucket_filter p b) s.

Definition eqs_filter_exprs (p : sym_expr -> bool) (s : eq_set) : eq_set :=
  eqs_filter_exprs_hc eq_hc_default p s.

Definition eqs_kill_zone_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone) (s : eq_set) : eq_set :=
  eqs_filter_exprs_hc h (fun e => negb (z_intersects (expr_deps dm e) z)) s.

Definition eqs_kill_zone (dm : dep_map) (z : zone) (s : eq_set) : eq_set :=
  eqs_kill_zone_hc eq_hc_default dm z s.

Definition eqs_cardinal (s : eq_set) : nat := length (eqs_classes s).

Definition eqs_choose_set (s : eq_set) : option eq_class :=
  match pt_min_binding s with
  | Some (_, (_, c) :: _) => Some c
  | _ => None
  end.

(** ========================================================================= *)
(** Section 5: Specifications, well-formedness, and soundness for [eq_set]    *)
(** ========================================================================= *)

(** --- [eqs_empty] & [eqs_is_empty] --- *)

Theorem eqs_empty_wf : wf_eq_set eqs_empty.
Proof.
  split; [exact wf_pt_empty |].
  split; [intros k b Hf; unfold eqs_empty in Hf; rewrite pt_find_empty in Hf; discriminate
         | intros e c Hf; unfold eqs_find, eqs_empty in Hf; rewrite pt_find_empty in Hf; discriminate].
Qed.

Theorem eqs_empty_sound : forall st, gamma_eq_set eqs_empty st.
Proof.
  intros st e c Hf. unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
Qed.

Theorem eqs_is_empty_iff : forall s,
  eqs_is_empty s = true <-> s = eqs_empty.
Proof.
  intros [| k v | p b l r]; simpl; split; intro H; try reflexivity; discriminate.
Qed.

(** --- [eqs_find] & [eqs_contains] --- *)

Theorem eqs_find_some : forall e s c,
  wf_eq_set s ->
  (eqs_find e s = Some c <-> In c (eqs_classes s) /\ In e c).
Proof.
  intros e s c Hwfs. rewrite (eqs_classes_in_iff s c Hwfs). split.
  - intro Hf. split; [exists e; exact Hf | exact (proj2 (wf_eq_set_find_wf s e c Hwfs Hf))].
  - intros [[e0 Hf0] Hec]. exact (wf_eq_set_coherent s e0 c e Hwfs Hf0 Hec).
Qed.

Theorem eqs_find_none : forall e s,
  wf_eq_set s ->
  (eqs_find e s = None <-> forall c, In c (eqs_classes s) -> ~ In e c).
Proof.
  intros e s Hwfs. destruct (eqs_find e s) as [c|] eqn:Ef.
  - apply (eqs_find_some e s c Hwfs) in Ef as [Hcs Hec].
    split; [discriminate | intro Hall; exfalso; exact (Hall c Hcs Hec)].
  - split; [| intros _; reflexivity].
    intros _ c Hcs Hec.
    assert (Hs : eqs_find e s = Some c)
      by (apply (eqs_find_some e s c Hwfs); split; assumption).
    congruence.
Qed.

Theorem eqs_contains_iff : forall e s,
  wf_eq_set s ->
  (eqs_contains e s = true <-> exists c, eqs_find e s = Some c /\ In e c).
Proof.
  intros e s Hwfs. unfold eqs_contains.
  destruct (eqs_find e s) as [c|] eqn:Ef.
  - split; [intros _; exists c; split; [reflexivity | exact (proj2 (wf_eq_set_find_wf s e c Hwfs Ef))]
          | intros _; reflexivity].
  - split; [discriminate | intros [c [H _]]; discriminate].
Qed.

(** --- [eqs_mem], [eqs_subset], [eqs_equal] --- *)

Theorem eqs_mem_iff : forall target s,
  wf_eq_set s ->
  wf_eq_class target ->
  (eqs_mem target s = true <-> exists c, In c (eqs_classes s) /\ eq_subset target c = true).
Proof.
  intros target s Hwfs [Hst Hlen]. destruct target as [| h t]; [simpl in Hlen; lia |].
  unfold eqs_mem. split.
  - destruct (eqs_find h s) as [c|] eqn:Ef; [| discriminate].
    intro Hsub. exists c. split; [| exact Hsub].
    apply (eqs_classes_in_iff s c Hwfs). exists h. exact Ef.
  - intros [c [Hcs Hsub]].
    apply (eqs_classes_in_iff s c Hwfs) in Hcs as [e0 Hf0].
    pose proof (proj1 (wf_eq_set_find_wf s e0 c Hwfs Hf0)) as Hwfc.
    pose proof (proj1 (eq_subset_iff (h :: t) c Hst (proj1 Hwfc)) Hsub h (or_introl eq_refl)) as Hhc.
    rewrite (wf_eq_set_coherent s e0 c h Hwfs Hf0 Hhc). exact Hsub.
Qed.

Theorem eqs_subset_fast_iff : forall fast_eq val_fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_subset_fast fast_eq val_fast_eq s1 s2 = true <->
   forall e c1, eqs_find e s1 = Some c1 ->
     exists c2, eqs_find e s2 = Some c2 /\ eq_subset c1 c2 = true).
Proof.
  intros fast_eq val_fast_eq s1 s2 Hfeq Hvfeq [Hwf1 [Hbk1 _]] [Hwf2 [Hbk2 _]].
  unfold eqs_subset_fast.
  rewrite (pt_is_included_iff fast_eq val_fast_eq eq_bucket_subset_idem
             Hfeq Hvfeq eq_bucket_subset_idem_refl s1 s2 Hwf1 Hwf2).
  split.
  - intros Hinc e c1 Hf1. unfold eqs_find in Hf1.
    destruct (pt_find (sym_expr_hash e) s1) as [b1|] eqn:Ep1; [| discriminate].
    destruct (Hinc _ b1 Ep1) as [b2 [Ep2 Hsub]].
    unfold eqs_find. rewrite Ep2.
    unfold eq_bucket_subset_idem in Hsub. apply orb_true_iff in Hsub as [Heq | Hsub].
    + apply eq_bucket_eqb_eq in Heq. subst b2. exists c1. split; [exact Hf1 |].
      destruct (Hbk1 _ b1 Ep1) as [_ [Hs1 Hall1]].
      apply (alist_find_In_iff b1 e c1 Hs1) in Hf1.
      destruct (Hall1 e c1 Hf1) as [_ [Hwfc1 _]].
      exact (eq_subset_refl c1 (proj1 Hwfc1)).
    + destruct (Hbk1 _ b1 Ep1) as [_ [Hs1 _]].
      destruct (Hbk2 _ b2 Ep2) as [_ [Hs2 _]].
      exact (proj1 (eq_bucket_subset_iff b1 b2 Hs1 Hs2) Hsub e c1 Hf1).
  - intros Hall k b1 Ep1.
    destruct (Hbk1 k b1 Ep1) as [Hne1 [Hs1 Hall1]].
    destruct b1 as [| [e0 c0] r1]; [contradiction |].
    destruct (Hall1 e0 c0 (or_introl eq_refl)) as [Hk0 _].
    assert (Hf0 : eqs_find e0 s1 = Some c0).
    { unfold eqs_find. rewrite Hk0, Ep1.
      apply (alist_find_In_iff _ e0 c0 Hs1). left. reflexivity. }
    destruct (Hall e0 c0 Hf0) as [c20 [Hf20 _]].
    unfold eqs_find in Hf20. rewrite Hk0 in Hf20.
    destruct (pt_find k s2) as [b2|] eqn:Ep2; [| discriminate].
    exists b2. split; [reflexivity |].
    unfold eq_bucket_subset_idem. apply orb_true_iff. right.
    destruct (Hbk2 k b2 Ep2) as [_ [Hs2 _]].
    apply (eq_bucket_subset_iff ((e0, c0) :: r1) b2 Hs1 Hs2).
    intros e c1 Ha1.
    pose proof (proj1 (alist_find_In_iff _ e c1 Hs1) Ha1) as Hin1.
    destruct (Hall1 e c1 Hin1) as [Hk _].
    assert (Hfe1 : eqs_find e s1 = Some c1) by (unfold eqs_find; rewrite Hk, Ep1; exact Ha1).
    destruct (Hall e c1 Hfe1) as [c2 [Hfe2 Hsub]].
    unfold eqs_find in Hfe2. rewrite Hk, Ep2 in Hfe2.
    exists c2. split; assumption.
Qed.

Theorem eqs_subset_iff : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_subset s1 s2 = true <->
   forall e c1, eqs_find e s1 = Some c1 ->
     exists c2, eqs_find e s2 = Some c2 /\ eq_subset c1 c2 = true).
Proof.
  intros s1 s2. apply eqs_subset_fast_iff; intros; discriminate.
Qed.

Theorem eqs_subset_fast_sound : forall fast_eq val_fast_eq s1 s2 st,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  eqs_subset_fast fast_eq val_fast_eq s1 s2 = true ->
  gamma_eq_set s2 st ->
  gamma_eq_set s1 st.
Proof.
  intros fast_eq val_fast_eq s1 s2 st Hfeq Hvfeq Hwf1 Hwf2 Hsub Hgam2 e c1 Hf1.
  rewrite (eqs_subset_fast_iff fast_eq val_fast_eq s1 s2 Hfeq Hvfeq Hwf1 Hwf2) in Hsub.
  destruct (Hsub e c1 Hf1) as [c2 [Hf2 Hc12]].
  pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Hf1)) as Hwfc1.
  pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Hf2)) as Hwfc2.
  exact (eq_subset_sound c1 c2 st (proj1 Hwfc1) (proj1 Hwfc2) Hc12 (Hgam2 e c2 Hf2)).
Qed.

Theorem eqs_subset_sound : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  eqs_subset s1 s2 = true ->
  gamma_eq_set s2 st ->
  gamma_eq_set s1 st.
Proof.
  intros s1 s2 st. apply eqs_subset_fast_sound; intros; discriminate.
Qed.

Theorem eqs_subset_refl : forall s,
  wf_eq_set s -> eqs_subset s s = true.
Proof.
  intros s Hwfs. apply (eqs_subset_iff s s Hwfs Hwfs). intros e c Hf.
  pose proof (proj1 (wf_eq_set_find_wf s e c Hwfs Hf)) as Hwfc.
  exists c. split; [exact Hf | exact (eq_subset_refl c (proj1 Hwfc))].
Qed.

Theorem eqs_subset_trans : forall s1 s2 s3,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  wf_eq_set s3 ->
  eqs_subset s1 s2 = true ->
  eqs_subset s2 s3 = true ->
  eqs_subset s1 s3 = true.
Proof.
  intros s1 s2 s3 Hwf1 Hwf2 Hwf3 H12 H23.
  rewrite (eqs_subset_iff s1 s2 Hwf1 Hwf2) in H12.
  rewrite (eqs_subset_iff s2 s3 Hwf2 Hwf3) in H23.
  apply (eqs_subset_iff s1 s3 Hwf1 Hwf3). intros e c1 Hf1.
  destruct (H12 e c1 Hf1) as [c2 [Hf2 Hsub12]].
  destruct (H23 e c2 Hf2) as [c3 [Hf3 Hsub23]].
  pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Hf1)) as Hwfc1.
  pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Hf2)) as Hwfc2.
  pose proof (proj1 (wf_eq_set_find_wf s3 e c3 Hwf3 Hf3)) as Hwfc3.
  exists c3. split; [exact Hf3 |].
  exact (eq_subset_trans c1 c2 c3 (proj1 Hwfc1) (proj1 Hwfc2) (proj1 Hwfc3) Hsub12 Hsub23).
Qed.

Theorem eqs_equal_fast_eq : forall fast_eq val_fast_eq s1 s2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_equal_fast fast_eq val_fast_eq s1 s2 = true <-> s1 = s2).
Proof.
  intros fast_eq val_fast_eq s1 s2 Hfeq Hvfeq [Hwf1 _] [Hwf2 _].
  unfold eqs_equal_fast.
  exact (pt_equal_iff fast_eq val_fast_eq eq_bucket_eqb Hfeq Hvfeq eq_bucket_eqb_eq s1 s2 Hwf1 Hwf2).
Qed.

Theorem eqs_equal_eq : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_equal s1 s2 = true <-> s1 = s2).
Proof.
  intros s1 s2. apply eqs_equal_fast_eq; intros; discriminate.
Qed.

Theorem eqs_subset_antisym : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  eqs_subset s1 s2 = true ->
  eqs_subset s2 s1 = true ->
  s1 = s2.
Proof.
  intros s1 s2 Hwf1 Hwf2 H12 H21.
  rewrite (eqs_subset_iff s1 s2 Hwf1 Hwf2) in H12.
  rewrite (eqs_subset_iff s2 s1 Hwf2 Hwf1) in H21.
  apply wf_eq_set_ext; [exact Hwf1 | exact Hwf2 |].
  intro e.
  destruct (eqs_find e s1) as [c1|] eqn:Ef1; destruct (eqs_find e s2) as [c2|] eqn:Ef2.
  - f_equal.
    destruct (H12 e c1 Ef1) as [c2' [Ef2' Hsub1]].
    rewrite Ef2 in Ef2'. inversion Ef2'; subst c2'.
    destruct (H21 e c2 Ef2) as [c1' [Ef1' Hsub2]].
    rewrite Ef1 in Ef1'. inversion Ef1'; subst c1'.
    pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Ef1)) as Hwfc1.
    pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Ef2)) as Hwfc2.
    apply strictly_sorted_ext; [exact (proj1 Hwfc1) | exact (proj1 Hwfc2) |].
    intro x. split.
    + exact (proj1 (eq_subset_iff c1 c2 (proj1 Hwfc1) (proj1 Hwfc2)) Hsub1 x).
    + exact (proj1 (eq_subset_iff c2 c1 (proj1 Hwfc2) (proj1 Hwfc1)) Hsub2 x).
  - destruct (H12 e c1 Ef1) as [c2' [Ef2' _]]. congruence.
  - destruct (H21 e c2 Ef2) as [c1' [Ef1' _]]. congruence.
  - reflexivity.
Qed.

Theorem eqs_equal_iff : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_equal s1 s2 = true <-> eqs_subset s1 s2 = true /\ eqs_subset s2 s1 = true).
Proof.
  intros s1 s2 Hwf1 Hwf2. rewrite (eqs_equal_eq s1 s2 Hwf1 Hwf2). split.
  - intro H. subst. split; exact (eqs_subset_refl s2 Hwf2).
  - intros [H12 H21]. exact (eqs_subset_antisym s1 s2 Hwf1 Hwf2 H12 H21).
Qed.

(** --- [eqs_add_class_hc] & [eqs_unite_hc] --- *)

Lemma eqs_collect_merged_spec : forall keys s acc,
  wf_eq_set s ->
  wf_eq_class acc ->
  wf_eq_class (eqs_collect_merged keys s acc) /\
  (forall e, In e (eqs_collect_merged keys s acc) <->
             In e acc \/ exists x cx, In x keys /\ eqs_find x s = Some cx /\ In e cx).
Proof.
  induction keys as [| x r IH]; intros s acc Hwfs Hwfa; simpl.
  - split; [exact Hwfa | intro e; split; [intro H; left; exact H | intros [H | [x [cx [[] _]]]]; exact H]].
  - destruct (eqs_find x s) as [cx|] eqn:Ex.
    + pose proof (proj1 (wf_eq_set_find_wf s x cx Hwfs Ex)) as Hwfcx.
      destruct (IH s (eq_union acc cx) Hwfs (eq_union_wf acc cx Hwfa Hwfcx)) as [Hwf' Hin'].
      split; [exact Hwf' |].
      intro e. rewrite Hin', eq_union_in. split.
      * intros [[Ha | Hcx] | [y [cy [Hr [Ey Hcy]]]]].
        -- left. exact Ha.
        -- right. exists x, cx. split; [left; reflexivity | split; assumption].
        -- right. exists y, cy. split; [right; exact Hr | split; assumption].
      * intros [Ha | [y [cy [[Heq | Hr] [Ey Hcy]]]]].
        -- left. left. exact Ha.
        -- subst y. rewrite Ex in Ey. inversion Ey; subst. left. right. exact Hcy.
        -- right. exists y, cy. repeat split; assumption.
    + destruct (IH s acc Hwfs Hwfa) as [Hwf' Hin'].
      split; [exact Hwf' |].
      intro e. rewrite Hin'. split.
      * intros [Ha | [y [cy [Hr [Ey Hcy]]]]]; [left; exact Ha | right; exists y, cy; auto].
      * intros [Ha | [y [cy [[Heq | Hr] [Ey Hcy]]]]];
          [left; exact Ha | subst y; congruence | right; exists y, cy; auto].
Qed.

Lemma eqs_collect_merged_sound : forall keys s acc st,
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_class acc st ->
  (forall x, In x keys -> In x acc) ->
  gamma_eq_class (eqs_collect_merged keys s acc) st.
Proof.
  induction keys as [| x r IH]; intros s acc st Hwfs Hgs Hga Hsub; simpl; [exact Hga |].
  destruct (eqs_find x s) as [cx|] eqn:Ex.
  - apply IH; [exact Hwfs | exact Hgs | |].
    + apply eq_union_sound; [exact Hga | exact (Hgs x cx Ex) |].
      exists x. split; [exact (Hsub x (or_introl eq_refl)) | exact (proj2 (wf_eq_set_find_wf s x cx Hwfs Ex))].
    + intros y Hy. apply eq_union_in. left. exact (Hsub y (or_intror Hy)).
  - exact (IH s acc st Hwfs Hgs Hga (fun y Hy => Hsub y (or_intror Hy))).
Qed.

Lemma eqs_add_class_hc_wf : forall h c s,
  wf_hc_hooks h ->
  wf_eq_class c ->
  wf_eq_set s ->
  wf_eq_set (eqs_add_class_hc h c s).
Proof.
  intros h c s [Hintern _] Hwfc Hwfs. unfold eqs_add_class_hc.
  destruct (eqs_collect_merged_spec c s c Hwfs Hwfc) as [Hwfm Hinm].
  set (m := eqs_collect_merged c s c) in *.
  destruct Hwfs as [Hpt [Hbk Hcoh]].
  destruct (eqs_put_class_hc_spec (hc_intern_eqs h) m m s Hintern (conj Hpt Hbk) Hwfm (fun x H => H))
    as [[Hpt' Hbk'] Hfind'].
  split; [exact Hpt' | split; [exact Hbk' |]].
  intros e ce Hfe e' He'.
  rewrite Hfind' in Hfe. rewrite Hfind'.
  destruct (existsb (sym_expr_eqb e) m) eqn:Ee.
  - inversion Hfe; subst ce.
    assert (He'm : existsb (sym_expr_eqb e') m = true) by (apply existsb_sym_expr_eqb_iff; exact He').
    rewrite He'm. reflexivity.
  - assert (Hnem : ~ In e m).
    { intro Hin. apply existsb_sym_expr_eqb_iff in Hin. congruence. }
    assert (Hne'm : existsb (sym_expr_eqb e') m = false).
    { destruct (existsb (sym_expr_eqb e') m) eqn:Ee'; [| reflexivity].
      exfalso. apply existsb_sym_expr_eqb_iff in Ee'.
      apply Hinm in Ee' as [He'c | [x [cx [Hxc [Hfx He'cx]]]]].
      - apply Hnem. apply Hinm. right. exists e', ce.
        split; [exact He'c | split; [exact (Hcoh e ce Hfe e' He') |]].
        exact (proj2 (wf_eq_set_find_wf s e ce (conj Hpt (conj Hbk Hcoh)) Hfe)).
      - assert (Hce_eq : cx = ce).
        { pose proof (Hcoh x cx Hfx e' He'cx) as H1.
          pose proof (Hcoh e ce Hfe e' He') as H2. congruence. }
        subst cx. apply Hnem. apply Hinm. right. exists x, ce.
        split; [exact Hxc | split; [exact Hfx |]].
        exact (proj2 (wf_eq_set_find_wf s e ce (conj Hpt (conj Hbk Hcoh)) Hfe)). }
    rewrite Hne'm. exact (Hcoh e ce Hfe e' He').
Qed.

Lemma eqs_add_class_hc_sound : forall h c s st,
  wf_hc_hooks h ->
  wf_eq_class c ->
  wf_eq_set s ->
  gamma_eq_class c st ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_add_class_hc h c s) st.
Proof.
  intros h c s st [Hintern _] Hwfc Hwfs Hgc Hgs e ce Hfe.
  unfold eqs_add_class_hc in Hfe.
  destruct (eqs_collect_merged_spec c s c Hwfs Hwfc) as [Hwfm _].
  set (m := eqs_collect_merged c s c) in *.
  destruct (eqs_put_class_hc_spec (hc_intern_eqs h) m m s Hintern
              (conj (proj1 Hwfs) (proj1 (proj2 Hwfs))) Hwfm (fun x H => H)) as [_ Hfind'].
  rewrite Hfind' in Hfe.
  destruct (existsb (sym_expr_eqb e) m).
  - inversion Hfe; subst ce.
    exact (eqs_collect_merged_sound c s c st Hwfs Hgs Hgc (fun x H => H)).
  - exact (Hgs e ce Hfe).
Qed.

Lemma eqs_add_class_hc_sup_s : forall h c s,
  wf_hc_hooks h ->
  wf_eq_class c ->
  wf_eq_set s ->
  eqs_subset s (eqs_add_class_hc h c s) = true.
Proof.
  intros h c s Hh Hwfc Hwfs.
  pose proof (eqs_add_class_hc_wf h c s Hh Hwfc Hwfs) as Hwfa.
  apply (eqs_subset_iff s _ Hwfs Hwfa). intros e ce Hfe.
  destruct Hh as [Hintern _].
  unfold eqs_add_class_hc.
  destruct (eqs_collect_merged_spec c s c Hwfs Hwfc) as [Hwfm Hinm].
  set (m := eqs_collect_merged c s c) in *.
  destruct (eqs_put_class_hc_spec (hc_intern_eqs h) m m s Hintern
              (conj (proj1 Hwfs) (proj1 (proj2 Hwfs))) Hwfm (fun x H => H)) as [_ Hfind'].
  rewrite Hfind'.
  pose proof (wf_eq_set_find_wf s e ce Hwfs Hfe) as [Hwfce Hece].
  destruct (existsb (sym_expr_eqb e) m) eqn:Ee.
  - exists m. split; [reflexivity |].
    apply (eq_subset_iff ce m (proj1 Hwfce) (proj1 Hwfm)).
    intros y Hy. apply existsb_sym_expr_eqb_iff in Ee.
    apply Hinm in Ee as [Hec | [x [cx [Hxc [Hfx Hecx]]]]].
    + apply Hinm. right. exists e, ce. split; [exact Hec | split; [exact Hfe | exact Hy]].
    + assert (Heq : cx = ce).
      { pose proof (wf_eq_set_coherent s x cx e Hwfs Hfx Hecx) as H1. congruence. }
      subst cx. apply Hinm. right. exists x, ce. split; [exact Hxc | split; [exact Hfx | exact Hy]].
  - exists ce. split; [exact Hfe | exact (eq_subset_refl ce (proj1 Hwfce))].
Qed.

Lemma eqs_add_class_hc_contains_c : forall h c s e,
  wf_hc_hooks h ->
  wf_eq_class c ->
  wf_eq_set s ->
  In e c ->
  exists m, eqs_find e (eqs_add_class_hc h c s) = Some m /\ eq_subset c m = true.
Proof.
  intros h c s e [Hintern _] Hwfc Hwfs Hec.
  unfold eqs_add_class_hc.
  destruct (eqs_collect_merged_spec c s c Hwfs Hwfc) as [Hwfm Hinm].
  set (m := eqs_collect_merged c s c) in *.
  destruct (eqs_put_class_hc_spec (hc_intern_eqs h) m m s Hintern
              (conj (proj1 Hwfs) (proj1 (proj2 Hwfs))) Hwfm (fun x H => H)) as [_ Hfind'].
  rewrite Hfind'.
  assert (Hem : existsb (sym_expr_eqb e) m = true).
  { apply existsb_sym_expr_eqb_iff. apply Hinm. left. exact Hec. }
  rewrite Hem. exists m. split; [reflexivity |].
  apply (eq_subset_iff c m (proj1 Hwfc) (proj1 Hwfm)).
  intros x Hx. apply Hinm. left. exact Hx.
Qed.

Theorem eqs_unite_hc_wf : forall h e1 e2 s,
  wf_hc_hooks h -> wf_eq_set s -> wf_eq_set (eqs_unite_hc h e1 e2 s).
Proof.
  intros h e1 e2 s Hh Hwfs. unfold eqs_unite_hc.
  destruct (eq_pair e1 e2) as [| c] eqn:Ep; [exact Hwfs |].
  destruct (eqs_find e1 s) as [c1|]; [destruct (eq_mem e2 c1); [exact Hwfs |] |];
    exact (eqs_add_class_hc_wf h c s Hh (eq_pair_wf e1 e2 c Ep) Hwfs).
Qed.

Theorem eqs_unite_wf : forall e1 e2 s,
  wf_eq_set s -> wf_eq_set (eqs_unite e1 e2 s).
Proof.
  intros e1 e2 s. exact (eqs_unite_hc_wf eq_hc_default e1 e2 s eq_hc_default_wf).
Qed.

Theorem eqs_unite_hc_sound : forall h e1 e2 s st,
  wf_hc_hooks h ->
  wf_eq_set s ->
  eval_sym_expr st e1 = eval_sym_expr st e2 ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_unite_hc h e1 e2 s) st.
Proof.
  intros h e1 e2 s st Hh Hwfs Heval Hgs. unfold eqs_unite_hc.
  destruct (eq_pair e1 e2) as [| c] eqn:Ep; [exact Hgs |].
  destruct (eqs_find e1 s) as [c1|]; [destruct (eq_mem e2 c1); [exact Hgs |] |];
    exact (eqs_add_class_hc_sound h c s st Hh (eq_pair_wf e1 e2 c Ep) Hwfs
             (eq_pair_sound e1 e2 c st Ep Heval) Hgs).
Qed.

Theorem eqs_unite_sound : forall e1 e2 s st,
  wf_eq_set s ->
  eval_sym_expr st e1 = eval_sym_expr st e2 ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_unite e1 e2 s) st.
Proof.
  intros e1 e2 s st. exact (eqs_unite_hc_sound eq_hc_default e1 e2 s st eq_hc_default_wf).
Qed.

(** --- [eqs_union_hc] (abstract [narrow]) --- *)

Lemma eqs_diff_for_union_hc_spec : forall h s1 s2,
  wf_hc_hooks h ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  wf_ptree (eqs_diff_for_union_hc h s1 s2) /\
  forall k,
    pt_find k (eqs_diff_for_union_hc h s1 s2) =
    match pt_find k s1, pt_find k s2 with
    | None, _ => None
    | Some b1, None => Some b1
    | Some b1, Some b2 => if eq_bucket_eqb b1 b2 then None else Some b1
    end.
Proof.
  intros h s1 s2 [Hintern [Hfeq [Hvfeq _]]] [Hwf1 _] [Hwf2 _].
  unfold eqs_diff_for_union_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc (hc_intern_eqs h)
                             (fun a b => if hc_fast_eq_eqs h a b then Some Empty else None)
                             (fun t => t) (fun _ => Empty)
                             (fun _ b1 b2 => if hc_val_eq_eqs h b1 b2 || eq_bucket_eqb b1 b2 then None else Some b1)
                             s1 s2) /\
                 forall k, pt_find k (pt_generic_merge_hc (hc_intern_eqs h)
                             (fun a b => if hc_fast_eq_eqs h a b then Some Empty else None)
                             (fun t => t) (fun _ => Empty)
                             (fun _ b1 b2 => if hc_val_eq_eqs h b1 b2 || eq_bucket_eqb b1 b2 then None else Some b1)
                             s1 s2) =
                           merge_spec (fun _ b => Some b) (fun _ _ => None)
                             (fun _ b1 b2 => if hc_val_eq_eqs h b1 b2 || eq_bucket_eqb b1 b2 then None else Some b1)
                             k (pt_find k s1) (pt_find k s2)).
  { apply pt_generic_merge_hc_spec; try assumption.
    - intros t Hwt. split; [exact Hwt |]. intro k. destruct (pt_find k t); reflexivity.
    - intros t Hwt. split; [constructor |]. intro k. destruct (pt_find k t); reflexivity.
    - intros a b res Hwa Hwb Hfs.
      destruct (hc_fast_eq_eqs h a b) eqn:Ef; [| discriminate].
      inversion Hfs; subst res.
      split; [constructor |].
      intro k. rewrite (Hfeq a b Ef k). unfold merge_spec.
      destruct (pt_find k b) as [v|]; [| reflexivity].
      rewrite eq_bucket_eqb_refl, orb_true_r. reflexivity. }
  destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k s1) as [b1|]; destruct (pt_find k s2) as [b2|]; try reflexivity.
  destruct (hc_val_eq_eqs h b1 b2) eqn:Ev.
  - apply Hvfeq in Ev. subst b2. rewrite eq_bucket_eqb_refl. reflexivity.
  - reflexivity.
Qed.

Lemma fold_eqs_add_bucket_wf : forall h b acc,
  wf_hc_hooks h ->
  wf_eq_set acc ->
  (forall e c, In (e, c) b -> wf_eq_class c) ->
  wf_eq_set (fold_left
    (fun a ec =>
       match ec with
       | (e, c) =>
           match c with
           | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a else a
           | [] => a
           end
       end) b acc).
Proof.
  intros h b. induction b as [| [e c] r IH]; intros acc Hh Hwfa Hall; simpl; [exact Hwfa |].
  destruct c as [| h0 t]; [exact (IH acc Hh Hwfa (fun x cx Hin => Hall x cx (or_intror Hin))) |].
  destruct (sym_expr_eqb e h0).
  - apply IH; [exact Hh | exact (eqs_add_class_hc_wf h (h0 :: t) acc Hh (Hall e (h0 :: t) (or_introl eq_refl)) Hwfa)
              | intros x cx Hin; exact (Hall x cx (or_intror Hin))].
  - exact (IH acc Hh Hwfa (fun x cx Hin => Hall x cx (or_intror Hin))).
Qed.

Lemma fold_eqs_add_bucket_sound : forall h b acc st,
  wf_hc_hooks h ->
  wf_eq_set acc ->
  gamma_eq_set acc st ->
  (forall e c, In (e, c) b -> wf_eq_class c /\ gamma_eq_class c st) ->
  gamma_eq_set (fold_left
    (fun a ec =>
       match ec with
       | (e, c) =>
           match c with
           | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a else a
           | [] => a
           end
       end) b acc) st.
Proof.
  intros h b. induction b as [| [e c] r IH]; intros acc st Hh Hwfa Hga Hall; simpl; [exact Hga |].
  destruct c as [| h0 t];
    [exact (IH acc st Hh Hwfa Hga (fun x cx Hin => Hall x cx (or_intror Hin))) |].
  destruct (sym_expr_eqb e h0).
  - destruct (Hall e (h0 :: t) (or_introl eq_refl)) as [Hwfc Hgc].
    apply IH;
      [exact Hh
      | exact (eqs_add_class_hc_wf h (h0 :: t) acc Hh Hwfc Hwfa)
      | exact (eqs_add_class_hc_sound h (h0 :: t) acc st Hh Hwfc Hwfa Hgc Hga)
      | intros x cx Hin; exact (Hall x cx (or_intror Hin))].
  - exact (IH acc st Hh Hwfa Hga (fun x cx Hin => Hall x cx (or_intror Hin))).
Qed.

Lemma fold_eqs_add_bucket_sup : forall h b acc,
  wf_hc_hooks h ->
  wf_eq_set acc ->
  (forall e c, In (e, c) b -> wf_eq_class c) ->
  eqs_subset acc (fold_left
    (fun a ec =>
       match ec with
       | (e, c) =>
           match c with
           | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a else a
           | [] => a
           end
       end) b acc) = true.
Proof.
  intros h b. induction b as [| [e c] r IH]; intros acc Hh Hwfa Hall; simpl; [exact (eqs_subset_refl acc Hwfa) |].
  destruct c as [| h0 t];
    [exact (IH acc Hh Hwfa (fun x cx Hin => Hall x cx (or_intror Hin))) |].
  destruct (sym_expr_eqb e h0).
  - pose proof (Hall e (h0 :: t) (or_introl eq_refl)) as Hwfc.
    pose proof (eqs_add_class_hc_wf h (h0 :: t) acc Hh Hwfc Hwfa) as Hwf1.
    eapply eqs_subset_trans;
      [exact Hwfa | exact Hwf1
      | exact (fold_eqs_add_bucket_wf h r _ Hh Hwf1 (fun x cx Hin => Hall x cx (or_intror Hin)))
      | exact (eqs_add_class_hc_sup_s h (h0 :: t) acc Hh Hwfc Hwfa)
      | exact (IH _ Hh Hwf1 (fun x cx Hin => Hall x cx (or_intror Hin)))].
  - exact (IH acc Hh Hwfa (fun x cx Hin => Hall x cx (or_intror Hin))).
Qed.

Lemma fold_eqs_add_bucket_contains : forall h b acc h0 t,
  wf_hc_hooks h ->
  wf_eq_set acc ->
  (forall e c, In (e, c) b -> wf_eq_class c) ->
  In (h0, h0 :: t) b ->
  forall e, In e (h0 :: t) ->
    exists m, eqs_find e (fold_left
      (fun a ec =>
         match ec with
         | (x, c) =>
             match c with
             | y :: _ => if sym_expr_eqb x y then eqs_add_class_hc h c a else a
             | [] => a
             end
         end) b acc) = Some m /\ eq_subset (h0 :: t) m = true.
Proof.
  intros h b. induction b as [| [x c] r IH]; intros acc h0 t Hh Hwfa Hall Hin e He; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hr].
  - inversion Heq; subst x c.
    rewrite (proj2 (sym_expr_eqb_eq h0 h0) eq_refl).
    pose proof (Hall h0 (h0 :: t) (or_introl eq_refl)) as Hwfc.
    pose proof (eqs_add_class_hc_wf h (h0 :: t) acc Hh Hwfc Hwfa) as Hwf1.
    destruct (eqs_add_class_hc_contains_c h (h0 :: t) acc e Hh Hwfc Hwfa He) as [m1 [Hf1 Hsub1]].
    pose proof (fold_eqs_add_bucket_sup h r _ Hh Hwf1 (fun y cy H => Hall y cy (or_intror H))) as Hsup.
    pose proof (fold_eqs_add_bucket_wf h r _ Hh Hwf1 (fun y cy H => Hall y cy (or_intror H))) as Hwf2.
    rewrite (eqs_subset_iff _ _ Hwf1 Hwf2) in Hsup.
    destruct (Hsup e m1 Hf1) as [m2 [Hf2 Hsub2]].
    exists m2. split; [exact Hf2 |].
    pose proof (proj1 (wf_eq_set_find_wf _ e m1 Hwf1 Hf1)) as Hwfm1.
    pose proof (proj1 (wf_eq_set_find_wf _ e m2 Hwf2 Hf2)) as Hwfm2.
    exact (eq_subset_trans _ m1 m2 (proj1 Hwfc) (proj1 Hwfm1) (proj1 Hwfm2) Hsub1 Hsub2).
  - destruct c as [| y r0];
      [exact (IH acc h0 t Hh Hwfa (fun z cz H => Hall z cz (or_intror H)) Hr e He) |].
    destruct (sym_expr_eqb x y).
    + exact (IH _ h0 t Hh
               (eqs_add_class_hc_wf h (y :: r0) acc Hh (Hall x (y :: r0) (or_introl eq_refl)) Hwfa)
               (fun z cz H => Hall z cz (or_intror H)) Hr e He).
    + exact (IH acc h0 t Hh Hwfa (fun z cz H => Hall z cz (or_intror H)) Hr e He).
Qed.

Theorem eqs_union_hc_wf : forall h s1 s2,
  wf_hc_hooks h -> wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (eqs_union_hc h s1 s2).
Proof.
  intros h s1 s2 Hh Hwf1 Hwf2. unfold eqs_union_hc.
  destruct (hc_fast_eq_eqs h s1 s2); [exact Hwf2 |].
  destruct (eqs_is_empty s1); [exact Hwf2 |].
  destruct (eqs_is_empty s2); [exact Hwf1 |].
  destruct (eqs_diff_for_union_hc_spec h s1 s2 Hh Hwf1 Hwf2) as [Hwfd Hfindd].
  rewrite pt_fold_to_list.
  assert (Hgen : forall (l : list (Z * eq_bucket)) acc,
    wf_eq_set acc ->
    (forall k b e c, In (k, b) l -> In (e, c) b -> wf_eq_class c) ->
    wf_eq_set (fold_left
      (fun a kv =>
         fold_left
           (fun a0 ec =>
              match ec with
              | (e, c) =>
                  match c with
                  | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a0 else a0
                  | [] => a0
                  end
              end) (snd kv) a) l acc)).
  { induction l as [| [k b] r IH]; intros acc Hwfa Hall; simpl; [exact Hwfa |].
    apply IH;
      [exact (fold_eqs_add_bucket_wf h b acc Hh Hwfa (fun e c He => Hall k b e c (or_introl eq_refl) He))
      | intros k' b' e c Hin He; exact (Hall k' b' e c (or_intror Hin) He)]. }
  apply Hgen; [exact Hwf2 |].
  intros k b e c Hin He.
  apply (pt_to_list_In_iff _ Hwfd) in Hin. rewrite Hfindd in Hin.
  destruct (pt_find k s1) as [b1|] eqn:Ep1; [| discriminate].
  destruct Hwf1 as [_ [Hbk1 _]].
  destruct (Hbk1 k b1 Ep1) as [_ [_ Hall1]].
  destruct (pt_find k s2) as [b2|].
  - destruct (eq_bucket_eqb b1 b2); [discriminate | inversion Hin; subst b1; exact (proj1 (proj2 (Hall1 e c He)))].
  - inversion Hin; subst b1. exact (proj1 (proj2 (Hall1 e c He))).
Qed.

Theorem eqs_union_wf : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (eqs_union s1 s2).
Proof.
  intros s1 s2. exact (eqs_union_hc_wf eq_hc_default s1 s2 eq_hc_default_wf).
Qed.

Theorem eqs_union_hc_sound : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set s2 st ->
  gamma_eq_set (eqs_union_hc h s1 s2) st.
Proof.
  intros h s1 s2 st Hh Hwf1 Hwf2 Hg1 Hg2. unfold eqs_union_hc.
  destruct (hc_fast_eq_eqs h s1 s2); [exact Hg2 |].
  destruct (eqs_is_empty s1); [exact Hg2 |].
  destruct (eqs_is_empty s2); [exact Hg1 |].
  destruct (eqs_diff_for_union_hc_spec h s1 s2 Hh Hwf1 Hwf2) as [Hwfd Hfindd].
  rewrite pt_fold_to_list.
  assert (Hgen : forall (l : list (Z * eq_bucket)) acc,
    wf_eq_set acc ->
    gamma_eq_set acc st ->
    (forall k b e c, In (k, b) l -> In (e, c) b -> wf_eq_class c /\ gamma_eq_class c st) ->
    gamma_eq_set (fold_left
      (fun a kv =>
         fold_left
           (fun a0 ec =>
              match ec with
              | (e, c) =>
                  match c with
                  | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a0 else a0
                  | [] => a0
                  end
              end) (snd kv) a) l acc) st).
  { induction l as [| [k b] r IH]; intros acc Hwfa Hga Hall; simpl; [exact Hga |].
    apply IH;
      [exact (fold_eqs_add_bucket_wf h b acc Hh Hwfa
                (fun e c He => proj1 (Hall k b e c (or_introl eq_refl) He)))
      | exact (fold_eqs_add_bucket_sound h b acc st Hh Hwfa Hga
                 (fun e c He => Hall k b e c (or_introl eq_refl) He))
      | intros k' b' e c Hin He; exact (Hall k' b' e c (or_intror Hin) He)]. }
  apply Hgen; [exact Hwf2 | exact Hg2 |].
  intros k b e c Hin He.
  apply (pt_to_list_In_iff _ Hwfd) in Hin. rewrite Hfindd in Hin.
  destruct (pt_find k s1) as [b1|] eqn:Ep1; [| discriminate].
  destruct Hwf1 as [_ [Hbk1 _]].
  destruct (Hbk1 k b1 Ep1) as [_ [Hs1 Hall1]].
  assert (Hb1 : b1 = b).
  { destruct (pt_find k s2) as [b2|]; [destruct (eq_bucket_eqb b1 b2); [discriminate | congruence] | congruence]. }
  subst b1.
  destruct (Hall1 e c He) as [Hk [Hwfc _]]. split; [exact Hwfc |].
  apply (Hg1 e c). unfold eqs_find. rewrite Hk, Ep1.
  apply (alist_find_In_iff b e c Hs1). exact He.
Qed.

Theorem eqs_union_sound : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set s2 st ->
  gamma_eq_set (eqs_union s1 s2) st.
Proof.
  intros s1 s2 st. exact (eqs_union_hc_sound eq_hc_default s1 s2 st eq_hc_default_wf).
Qed.

Lemma eqs_union_hc_sup_r : forall h s1 s2,
  wf_hc_hooks h -> wf_eq_set s1 -> wf_eq_set s2 ->
  eqs_subset s2 (eqs_union_hc h s1 s2) = true.
Proof.
  intros h s1 s2 Hh Hwf1 Hwf2. unfold eqs_union_hc.
  destruct (hc_fast_eq_eqs h s1 s2); [exact (eqs_subset_refl s2 Hwf2) |].
  destruct (eqs_is_empty s1); [exact (eqs_subset_refl s2 Hwf2) |].
  destruct (eqs_is_empty s2) eqn:E2.
  - apply eqs_is_empty_iff in E2. subst s2.
    apply (eqs_subset_iff eqs_empty s1 Hwf2 Hwf1).
    intros e c Hf. unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
  - destruct (eqs_diff_for_union_hc_spec h s1 s2 Hh Hwf1 Hwf2) as [Hwfd Hfindd].
    rewrite pt_fold_to_list.
    assert (Hgen : forall (l : list (Z * eq_bucket)) acc,
      wf_eq_set acc ->
      (forall k b e c, In (k, b) l -> In (e, c) b -> wf_eq_class c) ->
      eqs_subset acc (fold_left
        (fun a kv =>
           fold_left
             (fun a0 ec =>
                match ec with
                | (e, c) =>
                    match c with
                    | h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a0 else a0
                    | [] => a0
                    end
                end) (snd kv) a) l acc) = true).
    { induction l as [| [k b] r IH]; intros acc Hwfa Hall; simpl; [exact (eqs_subset_refl acc Hwfa) |].
      pose proof (fold_eqs_add_bucket_wf h b acc Hh Hwfa
                    (fun e c He => Hall k b e c (or_introl eq_refl) He)) as Hwf_mid.
      assert (Hwf_end : wf_eq_set (fold_left
        (fun a kv => fold_left (fun a0 ec => match ec with (e, c) => match c with h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a0 else a0 | [] => a0 end end) (snd kv) a)
        r (fold_left (fun a0 ec => match ec with (e, c) => match c with h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a0 else a0 | [] => a0 end end) b acc))).
      { clear IH. revert Hwf_mid.
        generalize (fold_left (fun a0 ec => match ec with (e, c) => match c with h0 :: _ => if sym_expr_eqb e h0 then eqs_add_class_hc h c a0 else a0 | [] => a0 end end) b acc).
        induction r as [| [k' b'] r' IHr]; intros a0 Ha0; simpl; [exact Ha0 |].
        apply IHr; [intros k0 b0 e0 c0 H0 He0; apply (Hall k0 b0 e0 c0); [destruct H0; [left; exact H | right; right; exact H] | exact He0] |].
        exact (fold_eqs_add_bucket_wf h b' a0 Hh Ha0 (fun e0 c0 He0 => Hall k' b' e0 c0 (or_intror (or_introl eq_refl)) He0)). }
      eapply eqs_subset_trans;
        [exact Hwfa | exact Hwf_mid | exact Hwf_end
        | exact (fold_eqs_add_bucket_sup h b acc Hh Hwfa (fun e c He => Hall k b e c (or_introl eq_refl) He))
        | exact (IH _ Hwf_mid (fun k' b' e c Hin He => Hall k' b' e c (or_intror Hin) He))]. }
    apply Hgen; [exact Hwf2 |].
    intros k b e c Hin He.
    apply (pt_to_list_In_iff _ Hwfd) in Hin. rewrite Hfindd in Hin.
    destruct (pt_find k s1) as [b1|] eqn:Ep1; [| discriminate].
    destruct Hwf1 as [_ [Hbk1 _]].
    destruct (Hbk1 k b1 Ep1) as [_ [_ Hall1]].
    destruct (pt_find k s2) as [b2|];
      [destruct (eq_bucket_eqb b1 b2); [discriminate | inversion Hin; subst; exact (proj1 (proj2 (Hall1 e c He)))]
      | inversion Hin; subst; exact (proj1 (proj2 (Hall1 e c He)))].
Qed.

Theorem eqs_union_sup_r : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset s2 (eqs_union s1 s2) = true.
Proof.
  intros s1 s2. exact (eqs_union_hc_sup_r eq_hc_default s1 s2 eq_hc_default_wf).
Qed.

Theorem eqs_union_sup_l : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset s1 (eqs_union s1 s2) = true.
Proof.
  intros s1 s2 Hwf1 Hwf2.
  pose proof (eqs_union_wf s1 s2 Hwf1 Hwf2) as Hwfu.
  apply (eqs_subset_iff s1 _ Hwf1 Hwfu). intros e c Hf1.
  unfold eqs_union, eqs_union_hc. simpl.
  destruct (eqs_is_empty s1) eqn:E1.
  - apply eqs_is_empty_iff in E1. subst s1.
    unfold eqs_find, eqs_empty in Hf1. rewrite pt_find_empty in Hf1. discriminate.
  - destruct (eqs_is_empty s2) eqn:E2.
    + exists c. split; [exact Hf1 | exact (eq_subset_refl c (proj1 (proj1 (wf_eq_set_find_wf s1 e c Hwf1 Hf1))))].
    + destruct (eqs_diff_for_union_hc_spec eq_hc_default s1 s2 eq_hc_default_wf Hwf1 Hwf2) as [Hwfd Hfindd].
      pose proof (wf_eq_set_find_wf s1 e c Hwf1 Hf1) as [Hwfc Hec].
      destruct c as [| h0 t]; [destruct Hwfc as [_ Hlen]; simpl in Hlen; lia |].
      pose proof (wf_eq_set_coherent s1 e (h0 :: t) h0 Hwf1 Hf1 (or_introl eq_refl)) as Hfh0.
      unfold eqs_find in Hfh0.
      destruct (pt_find (sym_expr_hash h0) s1) as [b1|] eqn:Ep1; [| discriminate].
      assert (Hwf_diff_list : forall k b x cx,
        In (k, b) (pt_to_list (eqs_diff_for_union_hc eq_hc_default s1 s2)) ->
        In (x, cx) b -> wf_eq_class cx).
      { intros k b x cx Hin Hx. apply (pt_to_list_In_iff _ Hwfd) in Hin. rewrite Hfindd in Hin.
        destruct (pt_find k s1) as [bx|] eqn:Epx; [| discriminate].
        destruct Hwf1 as [_ [Hbk1 _]]. destruct (Hbk1 k bx Epx) as [_ [_ Hallx]].
        destruct (pt_find k s2) as [by0|];
          [destruct (eq_bucket_eqb bx by0); [discriminate | inversion Hin; subst; exact (proj1 (proj2 (Hallx x cx Hx)))]
          | inversion Hin; subst; exact (proj1 (proj2 (Hallx x cx Hx)))]. }
      pose proof (Hfindd (sym_expr_hash h0)) as Hd0. rewrite Ep1 in Hd0.
      destruct (pt_find (sym_expr_hash h0) s2) as [b2|] eqn:Ep2.
      * destruct (eq_bucket_eqb b1 b2) eqn:Eeq.
        -- apply eq_bucket_eqb_eq in Eeq. subst b2.
           assert (Hfh0_2 : eqs_find h0 s2 = Some (h0 :: t)) by (unfold eqs_find; rewrite Ep2; exact Hfh0).
           pose proof (wf_eq_set_coherent s2 h0 (h0 :: t) e Hwf2 Hfh0_2 Hec) as Hfe2.
           pose proof (eqs_union_sup_r s1 s2 Hwf1 Hwf2) as Hsupr.
           rewrite (eqs_subset_iff s2 _ Hwf2 Hwfu) in Hsupr.
           unfold eqs_union, eqs_union_hc in Hsupr. simpl in Hsupr. rewrite E1, E2 in Hsupr.
           exact (Hsupr e (h0 :: t) Hfe2).
        -- rewrite pt_fold_to_list.
           assert (Hin_d : In (sym_expr_hash h0, b1) (pt_to_list (eqs_diff_for_union_hc eq_hc_default s1 s2))).
           { apply (pt_to_list_In_iff _ Hwfd). exact Hd0. }
           assert (Hin_b1 : In (h0, h0 :: t) b1).
           { destruct Hwf1 as [_ [Hbk1 _]]. destruct (Hbk1 _ b1 Ep1) as [_ [Hsb1 _]].
             apply (alist_find_In_iff b1 h0 (h0 :: t) Hsb1). exact Hfh0. }
           assert (Hfold : forall (l : list (Z * eq_bucket)) acc,
             wf_eq_set acc ->
             (forall k b x cx, In (k, b) l -> In (x, cx) b -> wf_eq_class cx) ->
             In (sym_expr_hash h0, b1) l ->
             exists m, eqs_find e (fold_left
               (fun a kv => fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) (snd kv) a)
               l acc) = Some m /\ eq_subset (h0 :: t) m = true).
           { induction l as [| [k b] r IH]; intros acc Hwfa Hall Hin; simpl in *; [contradiction |].
             pose proof (fold_eqs_add_bucket_wf eq_hc_default b acc eq_hc_default_wf Hwfa
                           (fun x cx H => Hall k b x cx (or_introl eq_refl) H)) as Hwf_mid.
             destruct Hin as [Heq | Hr].
             - inversion Heq; subst k b.
               destruct (fold_eqs_add_bucket_contains eq_hc_default b1 acc h0 t eq_hc_default_wf Hwfa
                           (fun x cx H => Hall (sym_expr_hash h0) b1 x cx (or_introl eq_refl) H)
                           Hin_b1 e Hec) as [m1 [Hf1m Hsub1]].
               assert (Hsup_r : wf_eq_set (fold_left (fun a kv => fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) (snd kv) a) r (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc)) /\
                                eqs_subset (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc)
                                           (fold_left (fun a kv => fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) (snd kv) a) r (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc)) = true).
               { clear IH. revert Hwf_mid.
                 generalize (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc).
                 induction r as [| [k' b'] r' IHr]; intros a0 Ha0; simpl;
                   [split; [exact Ha0 | exact (eqs_subset_refl a0 Ha0)] |].
                 pose proof (fold_eqs_add_bucket_wf eq_hc_default b' a0 eq_hc_default_wf Ha0
                               (fun x cx H => Hall k' b' x cx (or_intror (or_introl eq_refl)) H)) as Ha1.
                 destruct (IHr (fun k0 b0 x cx H0 Hx => Hall k0 b0 x cx (match H0 with or_introl h => or_introl h | or_intror h => or_intror (or_intror h) end) Hx) _ Ha1) as [Hwf_end Hsub_end].
                 split; [exact Hwf_end |].
                 eapply eqs_subset_trans; [exact Ha0 | exact Ha1 | exact Hwf_end
                   | exact (fold_eqs_add_bucket_sup eq_hc_default b' a0 eq_hc_default_wf Ha0 (fun x cx H => Hall k' b' x cx (or_intror (or_introl eq_refl)) H))
                   | exact Hsub_end]. }
               destruct Hsup_r as [Hwf_end Hsub_r].
               rewrite (eqs_subset_iff _ _ Hwf_mid Hwf_end) in Hsub_r.
               destruct (Hsub_r e m1 Hf1m) as [m2 [Hf2m Hsub2]].
               exists m2. split; [exact Hf2m |].
               pose proof (proj1 (wf_eq_set_find_wf _ e m1 Hwf_mid Hf1m)) as Hwfm1.
               pose proof (proj1 (wf_eq_set_find_wf _ e m2 Hwf_end Hf2m)) as Hwfm2.
               exact (eq_subset_trans _ m1 m2 (proj1 Hwfc) (proj1 Hwfm1) (proj1 Hwfm2) Hsub1 Hsub2).
             - exact (IH _ Hwf_mid (fun k' b' x cx H Hx => Hall k' b' x cx (or_intror H) Hx) Hr). }
           exact (Hfold _ s2 Hwf2 Hwf_diff_list Hin_d).
      * rewrite pt_fold_to_list.
        assert (Hin_d : In (sym_expr_hash h0, b1) (pt_to_list (eqs_diff_for_union_hc eq_hc_default s1 s2))).
        { apply (pt_to_list_In_iff _ Hwfd). exact Hd0. }
        assert (Hin_b1 : In (h0, h0 :: t) b1).
        { destruct Hwf1 as [_ [Hbk1 _]]. destruct (Hbk1 _ b1 Ep1) as [_ [Hsb1 _]].
          apply (alist_find_In_iff b1 h0 (h0 :: t) Hsb1). exact Hfh0. }
        assert (Hfold : forall (l : list (Z * eq_bucket)) acc,
          wf_eq_set acc ->
          (forall k b x cx, In (k, b) l -> In (x, cx) b -> wf_eq_class cx) ->
          In (sym_expr_hash h0, b1) l ->
          exists m, eqs_find e (fold_left
            (fun a kv => fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) (snd kv) a)
            l acc) = Some m /\ eq_subset (h0 :: t) m = true).
        { induction l as [| [k b] r IH]; intros acc Hwfa Hall Hin; simpl in *; [contradiction |].
          pose proof (fold_eqs_add_bucket_wf eq_hc_default b acc eq_hc_default_wf Hwfa
                        (fun x cx H => Hall k b x cx (or_introl eq_refl) H)) as Hwf_mid.
          destruct Hin as [Heq | Hr].
          - inversion Heq; subst k b.
            destruct (fold_eqs_add_bucket_contains eq_hc_default b1 acc h0 t eq_hc_default_wf Hwfa
                        (fun x cx H => Hall (sym_expr_hash h0) b1 x cx (or_introl eq_refl) H)
                        Hin_b1 e Hec) as [m1 [Hf1m Hsub1]].
            assert (Hsup_r : wf_eq_set (fold_left (fun a kv => fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) (snd kv) a) r (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc)) /\
                             eqs_subset (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc)
                                        (fold_left (fun a kv => fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) (snd kv) a) r (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc)) = true).
            { clear IH. revert Hwf_mid.
              generalize (fold_left (fun a0 ec => match ec with (x, cx) => match cx with y :: _ => if sym_expr_eqb x y then eqs_add_class_hc eq_hc_default cx a0 else a0 | [] => a0 end end) b1 acc).
              induction r as [| [k' b'] r' IHr]; intros a0 Ha0; simpl;
                [split; [exact Ha0 | exact (eqs_subset_refl a0 Ha0)] |].
              pose proof (fold_eqs_add_bucket_wf eq_hc_default b' a0 eq_hc_default_wf Ha0
                            (fun x cx H => Hall k' b' x cx (or_intror (or_introl eq_refl)) H)) as Ha1.
              destruct (IHr (fun k0 b0 x cx H0 Hx => Hall k0 b0 x cx (match H0 with or_introl h => or_introl h | or_intror h => or_intror (or_intror h) end) Hx) _ Ha1) as [Hwf_end Hsub_end].
              split; [exact Hwf_end |].
              eapply eqs_subset_trans; [exact Ha0 | exact Ha1 | exact Hwf_end
                | exact (fold_eqs_add_bucket_sup eq_hc_default b' a0 eq_hc_default_wf Ha0 (fun x cx H => Hall k' b' x cx (or_intror (or_introl eq_refl)) H))
                | exact Hsub_end]. }
            destruct Hsup_r as [Hwf_end Hsub_r].
            rewrite (eqs_subset_iff _ _ Hwf_mid Hwf_end) in Hsub_r.
            destruct (Hsub_r e m1 Hf1m) as [m2 [Hf2m Hsub2]].
            exists m2. split; [exact Hf2m |].
            pose proof (proj1 (wf_eq_set_find_wf _ e m1 Hwf_mid Hf1m)) as Hwfm1.
            pose proof (proj1 (wf_eq_set_find_wf _ e m2 Hwf_end Hf2m)) as Hwfm2.
            exact (eq_subset_trans _ m1 m2 (proj1 Hwfc) (proj1 Hwfm1) (proj1 Hwfm2) Hsub1 Hsub2).
          - exact (IH _ Hwf_mid (fun k' b' x cx H Hx => Hall k' b' x cx (or_intror H) Hx) Hr). }
        exact (Hfold _ s2 Hwf2 Hwf_diff_list Hin_d).
Qed.

(** --- [eqs_inter_hc] (abstract [join]) --- *)

Lemma eq_inter_self : forall c, wf_eq_class c -> eq_inter c c = NonTrivial c.
Proof.
  intros c [Hs Hlen].
  assert (Hraw : eq_inter_raw c c = c).
  { apply strictly_sorted_ext; [exact (eq_inter_raw_sorted c c Hs Hs) | exact Hs |].
    intro e. rewrite (eq_inter_raw_in c c e Hs Hs). tauto. }
  unfold eq_inter. rewrite Hraw.
  destruct c as [| x [| y r]]; simpl in Hlen; [lia | lia | reflexivity].
Qed.

Lemma eqs_inter_hc_find : forall h s1 s2 e c,
  wf_hc_hooks h ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_find e (eqs_inter_hc h s1 s2) = Some c <->
   exists c1 c2, eqs_find e s1 = Some c1 /\ eqs_find e s2 = Some c2 /\ eq_inter c1 c2 = NonTrivial c).
Proof.
  intros h s1 s2 e c [Hintern [Hfeq [Hvfeq _]]] [Hwf1 [Hbk1 _]] [Hwf2 [Hbk2 _]].
  unfold eqs_inter_hc.
  destruct (pt_inter_hc_spec (hc_intern_eqs h) (hc_fast_eq_eqs h) (hc_val_eq_eqs h)
              (fun _ b1 b2 => eq_bucket_inter_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => eq_bucket_inter_idem_refl b)
              s1 s2 Hwf1 Hwf2) as [_ Hfind].
  unfold eqs_find. rewrite Hfind.
  destruct (pt_find (sym_expr_hash e) s1) as [b1|] eqn:Ep1;
  destruct (pt_find (sym_expr_hash e) s2) as [b2|] eqn:Ep2;
    try (split; [discriminate | intros [c1 [c2 [H1 [H2 _]]]]; discriminate]).
  destruct (Hbk1 _ b1 Ep1) as [_ [Hs1 Hall1]].
  destruct (Hbk2 _ b2 Ep2) as [_ [Hs2 Hall2]].
  unfold eq_bucket_inter_idem.
  destruct (eq_bucket_eqb b1 b2) eqn:Eeq.
  - apply eq_bucket_eqb_eq in Eeq. subst b2. split.
    + intro Hf. exists c, c. repeat split; try exact Hf.
      apply (alist_find_In_iff b1 e c Hs1) in Hf.
      exact (eq_inter_self c (proj1 (proj2 (Hall1 e c Hf)))).
    + intros [c1 [c2 [H1 [H2 Hi]]]].
      rewrite H1 in H2. inversion H2; subst c2.
      pose proof (proj1 (alist_find_In_iff b1 e c1 Hs1) H1) as Hin1.
      rewrite (eq_inter_self c1 (proj1 (proj2 (Hall1 e c1 Hin1)))) in Hi.
      inversion Hi; subst. exact H1.
  - unfold eq_bucket_inter.
    pose proof (eq_bucket_inter_raw_sorted b1 b2 Hs1 Hs2) as Hsi.
    destruct (eq_bucket_inter_raw b1 b2) as [| p r] eqn:Er.
    + split; [discriminate |].
      intros [c1 [c2 [H1 [H2 Hi]]]].
      apply (alist_find_In_iff b1 e c1 Hs1) in H1.
      apply (alist_find_In_iff b2 e c2 Hs2) in H2.
      assert (Hin : In (e, c) (eq_bucket_inter_raw b1 b2))
        by (apply (eq_bucket_inter_raw_in b1 b2 e c Hs1 Hs2); exists c1, c2; auto).
      rewrite Er in Hin. contradiction.
    + cbv beta iota. rewrite (alist_find_In_iff (p :: r) e c Hsi), <- Er, (eq_bucket_inter_raw_in b1 b2 e c Hs1 Hs2).
      split; intros [c1 [c2 [H1 [H2 Hi]]]]; exists c1, c2; repeat split; try exact Hi;
        first [ apply (alist_find_In_iff b1 e c1 Hs1); exact H1
              | apply (alist_find_In_iff b2 e c2 Hs2); exact H2 ].
Qed.

Theorem eqs_inter_in : forall s1 s2 e c,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_find e (eqs_inter s1 s2) = Some c <->
   exists c1 c2, eqs_find e s1 = Some c1 /\ eqs_find e s2 = Some c2 /\ eq_inter c1 c2 = NonTrivial c).
Proof.
  intros s1 s2 e c. exact (eqs_inter_hc_find eq_hc_default s1 s2 e c eq_hc_default_wf).
Qed.

Theorem eqs_inter_hc_wf : forall h s1 s2,
  wf_hc_hooks h -> wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (eqs_inter_hc h s1 s2).
Proof.
  intros h s1 s2 Hh Hwf1 Hwf2.
  pose proof Hh as [Hintern [Hfeq [Hvfeq _]]].
  destruct Hwf1 as [Hpt1 [Hbk1 Hcoh1]].
  destruct Hwf2 as [Hpt2 [Hbk2 Hcoh2]].
  unfold eqs_inter_hc.
  destruct (pt_inter_hc_spec (hc_intern_eqs h) (hc_fast_eq_eqs h) (hc_val_eq_eqs h)
              (fun _ b1 b2 => eq_bucket_inter_idem b1 b2)
              Hintern Hfeq Hvfeq (fun _ b => eq_bucket_inter_idem_refl b)
              s1 s2 Hpt1 Hpt2) as [Hpt' Hfind'].
  split; [exact Hpt' |].
  split.
  - intros k b Hf. rewrite Hfind' in Hf.
    destruct (pt_find k s1) as [b1|] eqn:Ep1; [| discriminate].
    destruct (pt_find k s2) as [b2|] eqn:Ep2; [| discriminate].
    unfold eq_bucket_inter_idem in Hf.
    destruct (eq_bucket_eqb b1 b2); [inversion Hf; subst; exact (Hbk1 k b Ep1) |].
    unfold eq_bucket_inter in Hf.
    destruct (Hbk1 k b1 Ep1) as [_ [Hs1 Hall1]].
    destruct (Hbk2 k b2 Ep2) as [_ [Hs2 Hall2]].
    destruct (eq_bucket_inter_raw b1 b2) as [| p r] eqn:Er; [discriminate |].
    inversion Hf; subst b.
    split; [discriminate |].
    split; [rewrite <- Er; exact (eq_bucket_inter_raw_sorted b1 b2 Hs1 Hs2) |].
    intros e c Hin. rewrite <- Er in Hin.
    apply (eq_bucket_inter_raw_in b1 b2 e c Hs1 Hs2) in Hin as [c1 [c2 [H1 [H2 Hi]]]].
    destruct (Hall1 e c1 H1) as [Hk [Hwfc1 He1]].
    destruct (Hall2 e c2 H2) as [_ [Hwfc2 He2]].
    split; [exact Hk |].
    split; [exact (eq_inter_wf c1 c2 c (proj1 Hwfc1) (proj1 Hwfc2) Hi) |].
    apply (eq_inter_in c1 c2 c e (proj1 Hwfc1) (proj1 Hwfc2) Hi). split; assumption.
  - intros e c Hf e' He'.
    change (eqs_find e (eqs_inter_hc h s1 s2) = Some c) in Hf.
    change (eqs_find e' (eqs_inter_hc h s1 s2) = Some c).
    apply (eqs_inter_hc_find h s1 s2 e c Hh (conj Hpt1 (conj Hbk1 Hcoh1)) (conj Hpt2 (conj Hbk2 Hcoh2))) in Hf
      as [c1 [c2 [Hf1 [Hf2 Hi]]]].
    pose proof (proj1 (wf_eq_set_find_wf s1 e c1 (conj Hpt1 (conj Hbk1 Hcoh1)) Hf1)) as Hwfc1.
    pose proof (proj1 (wf_eq_set_find_wf s2 e c2 (conj Hpt2 (conj Hbk2 Hcoh2)) Hf2)) as Hwfc2.
    apply (eq_inter_in c1 c2 c e' (proj1 Hwfc1) (proj1 Hwfc2) Hi) in He' as [He'1 He'2].
    apply (eqs_inter_hc_find h s1 s2 e' c Hh (conj Hpt1 (conj Hbk1 Hcoh1)) (conj Hpt2 (conj Hbk2 Hcoh2))).
    exists c1, c2. repeat split; [exact (Hcoh1 e c1 Hf1 e' He'1) | exact (Hcoh2 e c2 Hf2 e' He'2) | exact Hi].
Qed.

Theorem eqs_inter_wf : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (eqs_inter s1 s2).
Proof.
  intros s1 s2. exact (eqs_inter_hc_wf eq_hc_default s1 s2 eq_hc_default_wf).
Qed.

Theorem eqs_inter_hc_sound_l : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set (eqs_inter_hc h s1 s2) st.
Proof.
  intros h s1 s2 st Hh Hwf1 Hwf2 Hg1 e c Hf.
  apply (eqs_inter_hc_find h s1 s2 e c Hh Hwf1 Hwf2) in Hf as [c1 [c2 [Hf1 [Hf2 Hi]]]].
  pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Hf1)) as Hwfc1.
  pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Hf2)) as Hwfc2.
  exact (eq_inter_sound_l c1 c2 c st (proj1 Hwfc1) (proj1 Hwfc2) Hi (Hg1 e c1 Hf1)).
Qed.

Theorem eqs_inter_sound_l : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set (eqs_inter s1 s2) st.
Proof.
  intros s1 s2 st. exact (eqs_inter_hc_sound_l eq_hc_default s1 s2 st eq_hc_default_wf).
Qed.

Theorem eqs_inter_hc_sound_r : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s2 st ->
  gamma_eq_set (eqs_inter_hc h s1 s2) st.
Proof.
  intros h s1 s2 st Hh Hwf1 Hwf2 Hg2 e c Hf.
  apply (eqs_inter_hc_find h s1 s2 e c Hh Hwf1 Hwf2) in Hf as [c1 [c2 [Hf1 [Hf2 Hi]]]].
  pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Hf1)) as Hwfc1.
  pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Hf2)) as Hwfc2.
  exact (eq_inter_sound_r c1 c2 c st (proj1 Hwfc1) (proj1 Hwfc2) Hi (Hg2 e c2 Hf2)).
Qed.

Theorem eqs_inter_sound_r : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s2 st ->
  gamma_eq_set (eqs_inter s1 s2) st.
Proof.
  intros s1 s2 st. exact (eqs_inter_hc_sound_r eq_hc_default s1 s2 st eq_hc_default_wf).
Qed.

Theorem eqs_inter_subset_l : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset (eqs_inter s1 s2) s1 = true.
Proof.
  intros s1 s2 Hwf1 Hwf2.
  apply (eqs_subset_iff _ s1 (eqs_inter_wf s1 s2 Hwf1 Hwf2) Hwf1).
  intros e c Hf. apply (eqs_inter_in s1 s2 e c Hwf1 Hwf2) in Hf as [c1 [c2 [Hf1 [Hf2 Hi]]]].
  pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Hf1)) as Hwfc1.
  pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Hf2)) as Hwfc2.
  pose proof (eq_inter_wf c1 c2 c (proj1 Hwfc1) (proj1 Hwfc2) Hi) as Hwfc.
  exists c1. split; [exact Hf1 |].
  apply (eq_subset_iff c c1 (proj1 Hwfc) (proj1 Hwfc1)).
  intros x Hx. exact (proj1 (proj1 (eq_inter_in c1 c2 c x (proj1 Hwfc1) (proj1 Hwfc2) Hi) Hx)).
Qed.

Theorem eqs_inter_subset_r : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset (eqs_inter s1 s2) s2 = true.
Proof.
  intros s1 s2 Hwf1 Hwf2.
  apply (eqs_subset_iff _ s2 (eqs_inter_wf s1 s2 Hwf1 Hwf2) Hwf2).
  intros e c Hf. apply (eqs_inter_in s1 s2 e c Hwf1 Hwf2) in Hf as [c1 [c2 [Hf1 [Hf2 Hi]]]].
  pose proof (proj1 (wf_eq_set_find_wf s1 e c1 Hwf1 Hf1)) as Hwfc1.
  pose proof (proj1 (wf_eq_set_find_wf s2 e c2 Hwf2 Hf2)) as Hwfc2.
  pose proof (eq_inter_wf c1 c2 c (proj1 Hwfc1) (proj1 Hwfc2) Hi) as Hwfc.
  exists c2. split; [exact Hf2 |].
  apply (eq_subset_iff c c2 (proj1 Hwfc) (proj1 Hwfc2)).
  intros x Hx. exact (proj2 (proj1 (eq_inter_in c1 c2 c x (proj1 Hwfc1) (proj1 Hwfc2) Hi) Hx)).
Qed.

(** --- [eqs_remove_expr_hc] --- *)

Lemma eqs_remove_expr_tracked_hc_spec : forall h e s,
  wf_hc_hooks h ->
  wf_eq_set s ->
  let '(s', dropped) := eqs_remove_expr_tracked_hc h e s in
  wf_eq_set s' /\
  eqs_find e s' = None /\
  (forall x, In x dropped -> eqs_find x s' = None) /\
  (forall x c', eqs_find x s' = Some c' ->
     x <> e /\
     exists c, eqs_find x s = Some c /\ forall y, In y c' -> y <> e /\ In y c).
Proof.
  intros h e s [Hintern _] Hwfs. unfold eqs_remove_expr_tracked_hc, eqs_remove_found_tracked_hc.
  destruct (eqs_find e s) as [c|] eqn:Ef.
  - pose proof (wf_eq_set_find_wf s e c Hwfs Ef) as [Hwfc Hec].
    destruct Hwfs as [Hpt [Hbk Hcoh]].
    destruct (eq_remove e c) as [| c'] eqn:Erem.
    + destruct (eqs_del_list_hc_spec (hc_intern_eqs h) c s Hintern (conj Hpt Hbk)) as [[Hpt' Hbk'] Hfind'].
      split.
      * split; [exact Hpt' | split; [exact Hbk' |]].
        intros x cx Hfx y Hy. rewrite Hfind' in Hfx. rewrite Hfind'.
        destruct (existsb (sym_expr_eqb x) c) eqn:Ex; [discriminate |].
        destruct (existsb (sym_expr_eqb y) c) eqn:Ey; [| exact (Hcoh x cx Hfx y Hy)].
        exfalso. apply existsb_sym_expr_eqb_iff in Ey.
        pose proof (Hcoh e c Ef y Ey) as H1.
        pose proof (Hcoh x cx Hfx y Hy) as H2.
        assert (Heq : cx = c) by congruence. subst cx.
        pose proof (proj2 (wf_eq_set_find_wf s x c (conj Hpt (conj Hbk Hcoh)) Hfx)) as Hxc.
        apply existsb_sym_expr_eqb_iff in Hxc. congruence.
      * split; [rewrite Hfind'; rewrite (proj2 (existsb_sym_expr_eqb_iff e c) Hec); reflexivity |].
        split; [intros x Hx; rewrite Hfind', (proj2 (existsb_sym_expr_eqb_iff x c) Hx); reflexivity |].
        intros x cx Hfx. rewrite Hfind' in Hfx.
        destruct (existsb (sym_expr_eqb x) c) eqn:Ex; [discriminate |].
        assert (Hnx : ~ In x c) by (intro Hin; apply existsb_sym_expr_eqb_iff in Hin; congruence).
        split; [intro Heq; subst; contradiction |].
        exists cx. split; [exact Hfx |].
        intros y Hy. split; [| exact Hy].
        intro Heq. subst y.
        pose proof (Hcoh x cx Hfx e Hy) as H1.
        assert (Hcc : cx = c) by congruence. subst cx.
        exact (Hnx (proj2 (wf_eq_set_find_wf s x c (conj Hpt (conj Hbk Hcoh)) Hfx))).
    + pose proof (eq_remove_wf e c c' (proj1 Hwfc) Erem) as Hwfc'.
      destruct (eqs_del_hc_spec (hc_intern_eqs h) e s Hintern (conj Hpt Hbk)) as [Hmap1 Hfind1].
      destruct (eqs_put_class_hc_spec (hc_intern_eqs h) c' c' _ Hintern Hmap1 Hwfc' (fun y H => H))
        as [[Hpt' Hbk'] Hfind2].
      assert (Hne_c' : ~ In e c').
      { intro Hin. apply (eq_remove_in e c c' e (proj1 Hwfc) Erem) in Hin as [Hne _]. contradiction. }
      split.
      * split; [exact Hpt' | split; [exact Hbk' |]].
        intros x cx Hfx y Hy. rewrite Hfind2, Hfind1 in Hfx. rewrite Hfind2, Hfind1.
        destruct (existsb (sym_expr_eqb x) c') eqn:Ex.
        -- inversion Hfx; subst cx.
           rewrite (proj2 (existsb_sym_expr_eqb_iff y c') Hy). reflexivity.
        -- destruct (sym_expr_eqb x e) eqn:Exe; [discriminate |].
           destruct (existsb (sym_expr_eqb y) c') eqn:Ey.
           ++ exfalso. apply existsb_sym_expr_eqb_iff in Ey.
              apply (eq_remove_in e c c' y (proj1 Hwfc) Erem) in Ey as [_ Hyc].
              pose proof (Hcoh e c Ef y Hyc) as H1.
              pose proof (Hcoh x cx Hfx y Hy) as H2.
              assert (Hcc : cx = c) by congruence. subst cx.
              pose proof (proj2 (wf_eq_set_find_wf s x c (conj Hpt (conj Hbk Hcoh)) Hfx)) as Hxc.
              assert (Hxne : x <> e) by (intro Heq; subst; rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl) in Exe; discriminate).
              assert (Hxc' : In x c') by (apply (eq_remove_in e c c' x (proj1 Hwfc) Erem); split; assumption).
              apply existsb_sym_expr_eqb_iff in Hxc'. congruence.
           ++ destruct (sym_expr_eqb y e) eqn:Eye; [| exact (Hcoh x cx Hfx y Hy)].
              exfalso. apply sym_expr_eqb_eq in Eye. subst y.
              pose proof (Hcoh x cx Hfx e Hy) as H1.
              assert (Hcc : cx = c) by congruence. subst cx.
              pose proof (proj2 (wf_eq_set_find_wf s x c (conj Hpt (conj Hbk Hcoh)) Hfx)) as Hxc.
              assert (Hxne : x <> e) by (intro Heq; subst; rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl) in Exe; discriminate).
              assert (Hxc' : In x c') by (apply (eq_remove_in e c c' x (proj1 Hwfc) Erem); split; assumption).
              apply existsb_sym_expr_eqb_iff in Hxc'. congruence.
      * assert (Hnone : eqs_find e (eqs_put_class_hc (hc_intern_eqs h) c' c' (eqs_del_hc (hc_intern_eqs h) e s)) = None).
        { rewrite Hfind2, Hfind1.
          destruct (existsb (sym_expr_eqb e) c') eqn:Ee;
            [apply existsb_sym_expr_eqb_iff in Ee; contradiction |].
          rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl). reflexivity. }
        split; [exact Hnone |].
        split; [intros x [Heq | []]; subst; exact Hnone |].
        intros x cx Hfx. rewrite Hfind2, Hfind1 in Hfx.
        destruct (existsb (sym_expr_eqb x) c') eqn:Ex.
        -- inversion Hfx; subst cx.
           apply existsb_sym_expr_eqb_iff in Ex.
           apply (eq_remove_in e c c' x (proj1 Hwfc) Erem) in Ex as [Hxne Hxc].
           split; [exact Hxne |]. exists c. split; [exact (Hcoh e c Ef x Hxc) |].
           intros y Hy. exact (proj1 (eq_remove_in e c c' y (proj1 Hwfc) Erem) Hy).
        -- destruct (sym_expr_eqb x e) eqn:Exe; [discriminate |].
           assert (Hxne : x <> e) by (intro Heq; subst; rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl) in Exe; discriminate).
           split; [exact Hxne |]. exists cx. split; [exact Hfx |].
           intros y Hy. split; [| exact Hy].
           intro Heq. subst y.
           pose proof (Hcoh x cx Hfx e Hy) as H1.
           assert (Hcc : cx = c) by congruence. subst cx.
           pose proof (proj2 (wf_eq_set_find_wf s x c (conj Hpt (conj Hbk Hcoh)) Hfx)) as Hxc.
           assert (Hxc' : In x c') by (apply (eq_remove_in e c c' x (proj1 Hwfc) Erem); split; assumption).
           apply existsb_sym_expr_eqb_iff in Hxc'. congruence.
  - split; [exact Hwfs |].
    split; [exact Ef |].
    split; [intros x [] |].
    intros x cx Hfx.
    split; [intro Heq; subst; congruence |].
    exists cx. split; [exact Hfx |].
    intros y Hy. split; [| exact Hy].
    intro Heq. subst y.
    pose proof (wf_eq_set_coherent s x cx e Hwfs Hfx Hy) as H1. congruence.
Qed.

Theorem eqs_remove_expr_hc_wf : forall h e s,
  wf_hc_hooks h -> wf_eq_set s -> wf_eq_set (eqs_remove_expr_hc h e s).
Proof.
  intros h e s Hh Hwfs. unfold eqs_remove_expr_hc.
  pose proof (eqs_remove_expr_tracked_hc_spec h e s Hh Hwfs) as H.
  destruct (eqs_remove_expr_tracked_hc h e s). exact (proj1 H).
Qed.

Theorem eqs_remove_expr_wf : forall e s,
  wf_eq_set s -> wf_eq_set (eqs_remove_expr e s).
Proof.
  intros e s. exact (eqs_remove_expr_hc_wf eq_hc_default e s eq_hc_default_wf).
Qed.

Theorem eqs_remove_expr_hc_not_contains : forall h e s,
  wf_hc_hooks h -> wf_eq_set s -> eqs_contains e (eqs_remove_expr_hc h e s) = false.
Proof.
  intros h e s Hh Hwfs. unfold eqs_remove_expr_hc, eqs_contains.
  pose proof (eqs_remove_expr_tracked_hc_spec h e s Hh Hwfs) as H.
  destruct (eqs_remove_expr_tracked_hc h e s) as [s' d].
  simpl. rewrite (proj1 (proj2 H)). reflexivity.
Qed.

Theorem eqs_remove_expr_not_contains : forall e s,
  wf_eq_set s -> eqs_contains e (eqs_remove_expr e s) = false.
Proof.
  intros e s. exact (eqs_remove_expr_hc_not_contains eq_hc_default e s eq_hc_default_wf).
Qed.

Theorem eqs_remove_expr_hc_sound : forall h e s st,
  wf_hc_hooks h ->
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_remove_expr_hc h e s) st.
Proof.
  intros h e s st Hh Hwfs Hgs. unfold eqs_remove_expr_hc.
  pose proof (eqs_remove_expr_tracked_hc_spec h e s Hh Hwfs) as H.
  destruct (eqs_remove_expr_tracked_hc h e s) as [s' d].
  destruct H as [_ [_ [_ Hsub]]]. simpl.
  intros x cx Hfx y1 y2 Hy1 Hy2.
  destruct (Hsub x cx Hfx) as [_ [c [Hfc Hinc]]].
  exact (Hgs x c Hfc y1 y2 (proj2 (Hinc y1 Hy1)) (proj2 (Hinc y2 Hy2))).
Qed.

Theorem eqs_remove_expr_sound : forall e s st,
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_remove_expr e s) st.
Proof.
  intros e s st. exact (eqs_remove_expr_hc_sound eq_hc_default e s st eq_hc_default_wf).
Qed.

(** --- [eqs_filter_exprs_hc] --- *)

Lemma eqs_filter_exprs_hc_find : forall h p s e c',
  wf_hc_hooks h ->
  wf_eq_set s ->
  (eqs_find e (eqs_filter_exprs_hc h p s) = Some c' <->
   exists c, eqs_find e s = Some c /\ p e = true /\ eq_filter p c = NonTrivial c').
Proof.
  intros h p s e c' [Hintern _] [Hwf [Hbk _]]. unfold eqs_filter_exprs_hc.
  destruct (pt_filter_map_hc_wf_and_find (hc_intern_eqs h) (fun _ b => eq_bucket_filter p b) s Hintern Hwf)
    as [_ Hfind].
  unfold eqs_find. rewrite Hfind.
  destruct (pt_find (sym_expr_hash e) s) as [b|] eqn:Ep;
    [| split; [discriminate | intros [c [H _]]; discriminate]].
  destruct (Hbk _ b Ep) as [_ [Hsb _]].
  unfold eq_bucket_filter.
  pose proof (eq_bucket_filter_raw_sorted p b Hsb) as Hsf.
  destruct (eq_bucket_filter_raw p b) as [| q r] eqn:Er.
  - split; [discriminate |].
    intros [c [Hf [Pe Ef]]].
    apply (alist_find_In_iff b e c Hsb) in Hf.
    assert (Hin : In (e, c') (eq_bucket_filter_raw p b))
      by (apply eq_bucket_filter_raw_in; exists c; auto).
    rewrite Er in Hin. contradiction.
  - cbv beta iota. rewrite (alist_find_In_iff (q :: r) e c' Hsf), <- Er, eq_bucket_filter_raw_in.
    split; intros [c [Hf [Pe Ef]]]; exists c; repeat split; try assumption;
      apply (alist_find_In_iff b e c Hsb); exact Hf.
Qed.

Theorem eqs_filter_exprs_hc_wf : forall h p s,
  wf_hc_hooks h -> wf_eq_set s -> wf_eq_set (eqs_filter_exprs_hc h p s).
Proof.
  intros h p s Hh Hwfs.
  pose proof Hh as [Hintern _].
  destruct Hwfs as [Hwf [Hbk Hcoh]]. unfold eqs_filter_exprs_hc.
  destruct (pt_filter_map_hc_wf_and_find (hc_intern_eqs h) (fun _ b => eq_bucket_filter p b) s Hintern Hwf)
    as [Hwf' Hfind'].
  split; [exact Hwf' |].
  split.
  - intros k b' Hf. rewrite Hfind' in Hf.
    destruct (pt_find k s) as [b|] eqn:Ep; [| discriminate].
    destruct (Hbk k b Ep) as [_ [Hsb Hall]].
    unfold eq_bucket_filter in Hf.
    destruct (eq_bucket_filter_raw p b) as [| q r] eqn:Er; [discriminate |].
    inversion Hf; subst b'.
    split; [discriminate |].
    split; [rewrite <- Er; exact (eq_bucket_filter_raw_sorted p b Hsb) |].
    intros e c' Hin. rewrite <- Er in Hin.
    apply eq_bucket_filter_raw_in in Hin as [c [Hec [Pe Ef]]].
    destruct (Hall e c Hec) as [Hk [Hwfc Hine]].
    split; [exact Hk |].
    split; [exact (eq_filter_wf p c c' (proj1 Hwfc) Ef) |].
    apply (eq_filter_in p c c' e Ef). split; assumption.
  - intros e c' Hf e' He'.
    change (eqs_find e (eqs_filter_exprs_hc h p s) = Some c') in Hf.
    change (eqs_find e' (eqs_filter_exprs_hc h p s) = Some c').
    apply (eqs_filter_exprs_hc_find h p s e c' Hh (conj Hwf (conj Hbk Hcoh))) in Hf as [c [Hfc [Pe Ef]]].
    apply (eq_filter_in p c c' e' Ef) in He' as [He'c Pe'].
    apply (eqs_filter_exprs_hc_find h p s e' c' Hh (conj Hwf (conj Hbk Hcoh))).
    exists c. repeat split; [exact (Hcoh e c Hfc e' He'c) | exact Pe' | exact Ef].
Qed.

Theorem eqs_filter_exprs_wf : forall p s,
  wf_eq_set s -> wf_eq_set (eqs_filter_exprs p s).
Proof.
  intros p s. exact (eqs_filter_exprs_hc_wf eq_hc_default p s eq_hc_default_wf).
Qed.

Theorem eqs_filter_exprs_hc_sound : forall h p s st,
  wf_hc_hooks h ->
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_filter_exprs_hc h p s) st.
Proof.
  intros h p s st Hh Hwfs Hgs e c' Hf.
  apply (eqs_filter_exprs_hc_find h p s e c' Hh Hwfs) in Hf as [c [Hfc [_ Ef]]].
  exact (eq_filter_sound p c c' st Ef (Hgs e c Hfc)).
Qed.

Theorem eqs_filter_exprs_sound : forall p s st,
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_filter_exprs p s) st.
Proof.
  intros p s st. exact (eqs_filter_exprs_hc_sound eq_hc_default p s st eq_hc_default_wf).
Qed.

(** --- [eqs_kill_zone_hc] --- *)

Theorem eqs_kill_zone_hc_wf : forall h dm z s,
  wf_hc_hooks h -> wf_eq_set s -> wf_eq_set (eqs_kill_zone_hc h dm z s).
Proof.
  intros h dm z s Hh Hwfs. unfold eqs_kill_zone_hc.
  exact (eqs_filter_exprs_hc_wf h _ s Hh Hwfs).
Qed.

Theorem eqs_kill_zone_wf : forall dm z s,
  wf_eq_set s -> wf_eq_set (eqs_kill_zone dm z s).
Proof.
  intros dm z s. exact (eqs_kill_zone_hc_wf eq_hc_default dm z s eq_hc_default_wf).
Qed.

Lemma z_intersects_false_disjoint : forall z1 z2,
  wf_zone z1 -> wf_zone z2 ->
  z_intersects z1 z2 = false ->
  zones_disjoint z1 z2.
Proof.
  intros z1 z2 Hw1 Hw2 Hf b p H1 H2.
  pose proof (z_intersects_sound z1 z2 Hw1 Hw2 (ex_intro _ b (ex_intro _ p (conj H1 H2)))) as Ht.
  congruence.
Qed.

Theorem eqs_kill_zone_hc_sound : forall h dm zw st1 st2 s,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (eqs_kill_zone_hc h dm zw s) st2.
Proof.
  intros h dm zw st1 st2 s Hh Hwfs Hwdm Hwzw Hdms Hagree Hgs e c' Hf.
  unfold eqs_kill_zone_hc in Hf.
  apply (eqs_filter_exprs_hc_find h _ s e c' Hh Hwfs) in Hf as [c [Hfc [_ Ef]]].
  intros e1 e2 He1 He2.
  apply (eq_filter_in _ c c' e1 Ef) in He1 as [He1c Hni1].
  apply (eq_filter_in _ c c' e2 Ef) in He2 as [He2c Hni2].
  apply negb_true_iff in Hni1.
  apply negb_true_iff in Hni2.
  assert (Hd1 : zones_disjoint (expr_deps dm e1) zw)
    by exact (z_intersects_false_disjoint _ _ (expr_deps_wf dm e1 Hwdm) Hwzw Hni1).
  assert (Hd2 : zones_disjoint (expr_deps dm e2) zw)
    by exact (z_intersects_false_disjoint _ _ (expr_deps_wf dm e2 Hwdm) Hwzw Hni2).
  rewrite <- (eval_sym_expr_frame dm st1 st2 zw e1 Hwdm Hwzw Hdms Hagree Hd1).
  rewrite <- (eval_sym_expr_frame dm st1 st2 zw e2 Hwdm Hwzw Hdms Hagree Hd2).
  exact (Hgs e c Hfc e1 e2 He1c He2c).
Qed.

Theorem eqs_kill_zone_sound : forall dm zw st1 st2 s,
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (eqs_kill_zone dm zw s) st2.
Proof.
  intros dm zw st1 st2 s. exact (eqs_kill_zone_hc_sound eq_hc_default dm zw st1 st2 s eq_hc_default_wf).
Qed.

(** ========================================================================= *)
(** Section 6: Reverse base-to-expression index and O(|affected| log N)       *)
(**            indexed partition zone invalidation ([eqs_kill_zone_indexed])  *)
(** ========================================================================= *)

Definition rev_empty : eq_rev_index :=
  mk_eq_rev_index pt_empty [].

Definition rev_add_base_hc (h : eq_hc_hooks) (e : sym_expr) (b : base_id)
  (m : rev_map) : rev_map :=
  pt_replace_hc (hc_intern_rev h)
    (fun ol => Some (match ol with None => [e] | Some l => eq_add e l end))
    b m.

Definition rev_add_expr_hc (h : eq_hc_hooks) (dm : dep_map) (e : sym_expr)
  (rev : eq_rev_index) : eq_rev_index :=
  match z_get_bases (expr_deps dm e) with
  | CvalTypes.BSTop =>
      mk_eq_rev_index (eri_by_base rev) (eq_add e (eri_top rev))
  | CvalTypes.BSFin bs =>
      mk_eq_rev_index
        (fold_left (fun acc b => rev_add_base_hc h e b acc) bs (eri_by_base rev))
        (eri_top rev)
  end.

Definition rev_remove_base_hc (h : eq_hc_hooks) (e : sym_expr) (b : base_id)
  (m : rev_map) : rev_map :=
  pt_replace_hc (hc_intern_rev h)
    (fun ol =>
       match ol with
       | None => None
       | Some l =>
           match eq_remove_raw e l with
           | [] => None
           | l' => Some l'
           end
       end)
    b m.

Definition rev_remove_expr_hc (h : eq_hc_hooks) (dm : dep_map) (e : sym_expr)
  (rev : eq_rev_index) : eq_rev_index :=
  let top' := match eri_top rev with [] => [] | t => eq_remove_raw e t end in
  let by_base' :=
    match z_get_bases (expr_deps dm e) with
    | CvalTypes.BSTop => eri_by_base rev
    | CvalTypes.BSFin bs =>
        fold_left (fun acc b => rev_remove_base_hc h e b acc) bs (eri_by_base rev)
    end in
  mk_eq_rev_index by_base' top'.

Definition rev_build_hc (h : eq_hc_hooks) (eqs : eq_set) (dm : dep_map) : eq_rev_index :=
  pt_fold
    (fun _ b acc => fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b acc)
    eqs rev_empty.

Definition rev_build (eqs : eq_set) (dm : dep_map) : eq_rev_index :=
  rev_build_hc eq_hc_default eqs dm.

Definition wf_rev_struct (rev : eq_rev_index) : Prop :=
  wf_ptree (eri_by_base rev) /\
  strictly_sorted_exprs (eri_top rev) /\
  (forall b l, pt_find b (eri_by_base rev) = Some l -> strictly_sorted_exprs l /\ l <> []).

Lemma rev_empty_wf : forall dm, wf_rev_index eqs_empty dm rev_empty.
Proof.
  intro dm. split; [exact wf_pt_empty |].
  split; [exact I |].
  split; [intros b l Hf; simpl in Hf; rewrite pt_find_empty in Hf; discriminate |].
  intros e c Hf. unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
Qed.

Lemma rev_add_base_hc_spec : forall h e b m,
  wf_hc_hooks h ->
  wf_ptree m ->
  (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
  wf_ptree (rev_add_base_hc h e b m) /\
  (forall k l, pt_find k (rev_add_base_hc h e b m) = Some l -> strictly_sorted_exprs l /\ l <> []) /\
  (forall k l, pt_find k m = Some l -> exists l', pt_find k (rev_add_base_hc h e b m) = Some l' /\ forall x, In x l -> In x l') /\
  (exists l', pt_find b (rev_add_base_hc h e b m) = Some l' /\ In e l').
Proof.
  intros h e b m (_ & _ & _ & _ & _ & _ & Hintern & _) Hwf Hall.
  unfold rev_add_base_hc.
  split; [apply wf_pt_replace_hc; assumption |].
  split.
  - intros k l Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k b) eqn:Ek; [| exact (Hall k l Hf)].
    inversion Hf; subst l.
    destruct (pt_find b m) as [l0|] eqn:Ep.
    + destruct (Hall b l0 Ep) as [Hsl0 Hnel0].
      split; [exact (eq_add_sorted e l0 Hsl0) |].
      intro Hnil. pose proof (eq_add_length e l0) as Hlen.
      rewrite Hnil in Hlen. destruct l0; [contradiction | simpl in Hlen; lia].
    + split; [exact I | discriminate].
  - split.
    + intros k l Hf. rewrite pt_find_replace_hc by assumption.
      destruct (Z.eqb k b) eqn:Ek; [| exists l; split; [exact Hf | intros x H; exact H]].
      apply Z.eqb_eq in Ek. subst k. rewrite Hf.
      exists (eq_add e l). split; [reflexivity |].
      intros x Hx. apply (eq_add_in e l x (proj1 (Hall b l Hf))). right. exact Hx.
    + rewrite pt_find_replace_hc by assumption. rewrite Z.eqb_refl.
      destruct (pt_find b m) as [l0|] eqn:Ep.
      * exists (eq_add e l0). split; [reflexivity |].
        apply (eq_add_in e l0 e (proj1 (Hall b l0 Ep))). left. reflexivity.
      * exists [e]. split; [reflexivity | left; reflexivity].
Qed.

Lemma rev_add_bases_fold_spec : forall h e bs m,
  wf_hc_hooks h ->
  wf_ptree m ->
  (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
  wf_ptree (fold_left (fun acc b => rev_add_base_hc h e b acc) bs m) /\
  (forall k l, pt_find k (fold_left (fun acc b => rev_add_base_hc h e b acc) bs m) = Some l ->
     strictly_sorted_exprs l /\ l <> []) /\
  (forall k l, pt_find k m = Some l ->
     exists l', pt_find k (fold_left (fun acc b => rev_add_base_hc h e b acc) bs m) = Some l' /\
                forall x, In x l -> In x l') /\
  (forall b, In b bs ->
     exists l', pt_find b (fold_left (fun acc b0 => rev_add_base_hc h e b0 acc) bs m) = Some l' /\
                In e l').
Proof.
  intros h e bs. induction bs as [| b0 r IH]; intros m Hh Hwf Hall; simpl.
  - split; [exact Hwf | split; [exact Hall | split; [intros k l Hf; exists l; auto | intros b []]]].
  - destruct (rev_add_base_hc_spec h e b0 m Hh Hwf Hall) as [Hwf1 [Hall1 [Hmono1 [l0 [Hl0 He0]]]]].
    destruct (IH (rev_add_base_hc h e b0 m) Hh Hwf1 Hall1) as [Hwf2 [Hall2 [Hmono2 Hin2]]].
    split; [exact Hwf2 | split; [exact Hall2 | split]].
    + intros k l Hf. destruct (Hmono1 k l Hf) as [l1 [Hf1 Hsub1]].
      destruct (Hmono2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
      exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
    + intros b [Heq | Hr]; [| exact (Hin2 b Hr)].
      subst b0. destruct (Hmono2 b l0 Hl0) as [l2 [Hf2 Hsub2]].
      exists l2. split; [exact Hf2 | exact (Hsub2 e He0)].
Qed.

Lemma rev_add_expr_hc_spec : forall h dm e rev,
  wf_hc_hooks h ->
  wf_rev_struct rev ->
  wf_rev_struct (rev_add_expr_hc h dm e rev) /\
  (forall x, In x (eri_top rev) -> In x (eri_top (rev_add_expr_hc h dm e rev))) /\
  (forall b l, pt_find b (eri_by_base rev) = Some l ->
     exists l', pt_find b (eri_by_base (rev_add_expr_hc h dm e rev)) = Some l' /\
                forall x, In x l -> In x l') /\
  (In e (eri_top (rev_add_expr_hc h dm e rev)) \/
   match z_get_bases (expr_deps dm e) with
   | CvalTypes.BSTop => False
   | CvalTypes.BSFin bs =>
       forall b, In b bs ->
         exists l, pt_find b (eri_by_base (rev_add_expr_hc h dm e rev)) = Some l /\ In e l
   end).
Proof.
  intros h dm e rev Hh [Hwf [Hstop Hall]]. unfold rev_add_expr_hc.
  destruct (z_get_bases (expr_deps dm e)) as [| bs] eqn:Ebs; simpl.
  - split; [split; [exact Hwf | split; [exact (eq_add_sorted e (eri_top rev) Hstop) | exact Hall]] |].
    split; [intros x Hx; apply (eq_add_in e _ x Hstop); right; exact Hx |].
    split; [intros b l Hf; exists l; auto |].
    left. apply (eq_add_in e _ e Hstop). left. reflexivity.
  - destruct (rev_add_bases_fold_spec h e bs (eri_by_base rev) Hh Hwf Hall)
      as [Hwf' [Hall' [Hmono' Hin']]].
    split; [split; [exact Hwf' | split; [exact Hstop | exact Hall']] |].
    split; [intros x Hx; exact Hx |].
    split; [exact Hmono' | right; exact Hin'].
Qed.

Lemma rev_remove_base_hc_spec : forall h e b m,
  wf_hc_hooks h ->
  wf_ptree m ->
  (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
  wf_ptree (rev_remove_base_hc h e b m) /\
  (forall k l, pt_find k (rev_remove_base_hc h e b m) = Some l -> strictly_sorted_exprs l /\ l <> []) /\
  (forall k l x, x <> e -> pt_find k m = Some l -> In x l ->
     exists l', pt_find k (rev_remove_base_hc h e b m) = Some l' /\ In x l').
Proof.
  intros h e b m (_ & _ & _ & _ & _ & _ & Hintern & _) Hwf Hall.
  unfold rev_remove_base_hc.
  split; [apply wf_pt_replace_hc; assumption |].
  split.
  - intros k l Hf. rewrite pt_find_replace_hc in Hf by assumption.
    destruct (Z.eqb k b) eqn:Ek; [| exact (Hall k l Hf)].
    apply Z.eqb_eq in Ek. subst k.
    destruct (pt_find b m) as [l0|] eqn:Ep; [| discriminate].
    destruct (Hall b l0 Ep) as [Hsl0 _].
    destruct (eq_remove_raw e l0) as [| y r] eqn:Er; [discriminate |].
    inversion Hf; subst l.
    split; [rewrite <- Er; exact (eq_remove_raw_sorted e l0 Hsl0) | discriminate].
  - intros k l x Hne Hf Hxl. rewrite pt_find_replace_hc by assumption.
    destruct (Z.eqb k b) eqn:Ek; [| exists l; split; assumption].
    apply Z.eqb_eq in Ek. subst k. rewrite Hf.
    destruct (Hall b l Hf) as [Hsl _].
    assert (Hin' : In x (eq_remove_raw e l)) by (apply (eq_remove_raw_in e l x Hsl); split; assumption).
    destruct (eq_remove_raw e l) as [| y r] eqn:Er; [contradiction |].
    exists (y :: r). split; [reflexivity | exact Hin'].
Qed.

Lemma rev_remove_expr_hc_spec : forall h dm e rev,
  wf_hc_hooks h ->
  wf_rev_struct rev ->
  wf_rev_struct (rev_remove_expr_hc h dm e rev) /\
  (forall x, x <> e -> In x (eri_top rev) -> In x (eri_top (rev_remove_expr_hc h dm e rev))) /\
  (forall b l x, x <> e -> pt_find b (eri_by_base rev) = Some l -> In x l ->
     exists l', pt_find b (eri_by_base (rev_remove_expr_hc h dm e rev)) = Some l' /\ In x l').
Proof.
  intros h dm e rev Hh [Hwf [Hstop Hall]]. unfold rev_remove_expr_hc.
  assert (Htop : strictly_sorted_exprs (match eri_top rev with [] => [] | t => eq_remove_raw e t end) /\
                 forall x, x <> e -> In x (eri_top rev) ->
                   In x (match eri_top rev with [] => [] | t => eq_remove_raw e t end)).
  { destruct (eri_top rev) as [| y r] eqn:Et; [split; [exact I | intros x _ []] |].
    split; [exact (eq_remove_raw_sorted e (y :: r) Hstop) |].
    intros x Hne Hin. apply (eq_remove_raw_in e (y :: r) x Hstop). split; assumption. }
  destruct Htop as [Htop_s Htop_in].
  destruct (z_get_bases (expr_deps dm e)) as [| bs]; simpl.
  - split; [split; [exact Hwf | split; [exact Htop_s | exact Hall]] |].
    split; [exact Htop_in | intros b l x _ Hf Hx; exists l; split; assumption].
  - assert (Hfold : forall bs0 m,
      wf_ptree m ->
      (forall k l, pt_find k m = Some l -> strictly_sorted_exprs l /\ l <> []) ->
      wf_ptree (fold_left (fun acc b => rev_remove_base_hc h e b acc) bs0 m) /\
      (forall k l, pt_find k (fold_left (fun acc b => rev_remove_base_hc h e b acc) bs0 m) = Some l ->
         strictly_sorted_exprs l /\ l <> []) /\
      (forall k l x, x <> e -> pt_find k m = Some l -> In x l ->
         exists l', pt_find k (fold_left (fun acc b => rev_remove_base_hc h e b acc) bs0 m) = Some l' /\
                    In x l')).
    { induction bs0 as [| b0 r IH]; intros m Hwfm Hallm; simpl.
      - split; [exact Hwfm | split; [exact Hallm | intros k l x _ Hf Hx; exists l; split; assumption]].
      - destruct (rev_remove_base_hc_spec h e b0 m Hh Hwfm Hallm) as [Hwf1 [Hall1 Hpres1]].
        destruct (IH _ Hwf1 Hall1) as [Hwf2 [Hall2 Hpres2]].
        split; [exact Hwf2 | split; [exact Hall2 |]].
        intros k l x Hne Hf Hx. destruct (Hpres1 k l x Hne Hf Hx) as [l1 [Hf1 Hx1]].
        exact (Hpres2 k l1 x Hne Hf1 Hx1). }
    destruct (Hfold bs (eri_by_base rev) Hwf Hall) as [Hwf' [Hall' Hpres']].
    split; [split; [exact Hwf' | split; [exact Htop_s | exact Hall']] | split; [exact Htop_in | exact Hpres']].
Qed.

Theorem rev_build_hc_wf : forall h eqs dm,
  wf_hc_hooks h -> wf_eq_set eqs -> wf_rev_index eqs dm (rev_build_hc h eqs dm).
Proof.
  intros h eqs dm Hh [Hpt [Hbk _]]. unfold rev_build_hc. rewrite pt_fold_to_list.
  assert (Hbucket : forall (b : eq_bucket) rev,
    wf_rev_struct rev ->
    wf_rev_struct (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev) /\
    (forall x, In x (eri_top rev) ->
       In x (eri_top (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev))) /\
    (forall k l, pt_find k (eri_by_base rev) = Some l ->
       exists l', pt_find k (eri_by_base (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev)) = Some l' /\
                  forall x, In x l -> In x l') /\
    (forall e c, In (e, c) b ->
       In e (eri_top (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev)) \/
       match z_get_bases (expr_deps dm e) with
       | CvalTypes.BSTop => False
       | CvalTypes.BSFin bs =>
           forall k, In k bs ->
             exists l, pt_find k (eri_by_base (fold_left (fun a ec => rev_add_expr_hc h dm (fst ec) a) b rev)) = Some l /\
                       In e l
       end)).
  { induction b as [| [e0 c0] r IH]; intros rev Hwfr; simpl.
    - split; [exact Hwfr | split; [intros x H; exact H | split; [intros k l H; exists l; auto | intros e c []]]].
    - destruct (rev_add_expr_hc_spec h dm e0 rev Hh Hwfr) as [Hwf1 [Htop1 [Hbase1 Hcov1]]].
      destruct (IH _ Hwf1) as [Hwf2 [Htop2 [Hbase2 Hcov2]]].
      split; [exact Hwf2 | split; [| split]].
      + intros x Hx. exact (Htop2 x (Htop1 x Hx)).
      + intros k l Hf. destruct (Hbase1 k l Hf) as [l1 [Hf1 Hsub1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
      + intros e c [Heq | Hr]; [| exact (Hcov2 e c Hr)].
        inversion Heq; subst e0 c0.
        destruct Hcov1 as [Ht | Hb]; [left; exact (Htop2 e Ht) |].
        right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
        intros k Hk. destruct (Hb k Hk) as [l1 [Hf1 He1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | exact (Hsub2 e He1)]. }
  assert (Hlist : forall (l : list (Z * eq_bucket)) rev,
    wf_rev_struct rev ->
    wf_rev_struct (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev) /\
    (forall x, In x (eri_top rev) ->
       In x (eri_top (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev))) /\
    (forall k l0, pt_find k (eri_by_base rev) = Some l0 ->
       exists l', pt_find k (eri_by_base (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev)) = Some l' /\
                  forall x, In x l0 -> In x l') /\
    (forall hk b e c, In (hk, b) l -> In (e, c) b ->
       In e (eri_top (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev)) \/
       match z_get_bases (expr_deps dm e) with
       | CvalTypes.BSTop => False
       | CvalTypes.BSFin bs =>
           forall k, In k bs ->
             exists l0, pt_find k (eri_by_base (fold_left (fun a kv => fold_left (fun a0 ec => rev_add_expr_hc h dm (fst ec) a0) (snd kv) a) l rev)) = Some l0 /\
                        In e l0
       end)).
  { induction l as [| [hk0 b0] r IH]; intros rev Hwfr; simpl.
    - split; [exact Hwfr | split; [intros x H; exact H | split; [intros k l0 H; exists l0; auto | intros hk b e c []]]].
    - destruct (Hbucket b0 rev Hwfr) as [Hwf1 [Htop1 [Hbase1 Hcov1]]].
      destruct (IH _ Hwf1) as [Hwf2 [Htop2 [Hbase2 Hcov2]]].
      split; [exact Hwf2 | split; [| split]].
      + intros x Hx. exact (Htop2 x (Htop1 x Hx)).
      + intros k l0 Hf. destruct (Hbase1 k l0 Hf) as [l1 [Hf1 Hsub1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | intros x Hx; exact (Hsub2 x (Hsub1 x Hx))].
      + intros hk b e c [Heq | Hr] Hec; [| exact (Hcov2 hk b e c Hr Hec)].
        inversion Heq; subst hk0 b0.
        destruct (Hcov1 e c Hec) as [Ht | Hb]; [left; exact (Htop2 e Ht) |].
        right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
        intros k Hk. destruct (Hb k Hk) as [l1 [Hf1 He1]].
        destruct (Hbase2 k l1 Hf1) as [l2 [Hf2 Hsub2]].
        exists l2. split; [exact Hf2 | exact (Hsub2 e He1)]. }
  assert (Hwf0 : wf_rev_struct rev_empty).
  { split; [exact wf_pt_empty | split; [exact I | intros b l Hf; simpl in Hf; rewrite pt_find_empty in Hf; discriminate]]. }
  destruct (Hlist (pt_to_list eqs) rev_empty Hwf0) as [[Hwf' [Htop' Hall']] [_ [_ Hcov']]].
  split; [exact Hwf' | split; [exact Htop' | split; [exact Hall' |]]].
  intros e c Hf. unfold eqs_find in Hf.
  destruct (pt_find (sym_expr_hash e) eqs) as [b|] eqn:Ep; [| discriminate].
  destruct (Hbk _ b Ep) as [_ [Hsb _]].
  apply (alist_find_In_iff b e c Hsb) in Hf.
  apply (pt_to_list_In_iff eqs Hpt) in Ep.
  exact (Hcov' (sym_expr_hash e) b e c Ep Hf).
Qed.

Theorem rev_build_wf : forall eqs dm,
  wf_eq_set eqs -> wf_rev_index eqs dm (rev_build eqs dm).
Proof.
  intros eqs dm. exact (rev_build_hc_wf eq_hc_default eqs dm eq_hc_default_wf).
Qed.

Lemma rev_remove_list_hc_spec : forall h dm dropped eqs rev,
  wf_hc_hooks h ->
  wf_rev_index eqs dm rev ->
  (forall x, In x dropped -> eqs_find x eqs = None) ->
  wf_rev_index eqs dm (fold_left (fun r x => rev_remove_expr_hc h dm x r) dropped rev).
Proof.
  intros h dm dropped. induction dropped as [| d r IH]; intros eqs rev Hh Hwfr Hnone; simpl; [exact Hwfr |].
  destruct Hwfr as [Hpt [Htop [Hall Hcov]]].
  destruct (rev_remove_expr_hc_spec h dm d rev Hh (conj Hpt (conj Htop Hall)))
    as [[Hpt1 [Htop1 Hall1]] [Hptop1 Hpbase1]].
  apply IH; [exact Hh | | intros x Hx; exact (Hnone x (or_intror Hx))].
  split; [exact Hpt1 | split; [exact Htop1 | split; [exact Hall1 |]]].
  intros e c Hfe.
  assert (Hne : e <> d).
  { intro Heq. subst d. pose proof (Hnone e (or_introl eq_refl)) as Hn. congruence. }
  destruct (Hcov e c Hfe) as [Ht | Hb]; [left; exact (Hptop1 e Hne Ht) |].
  right. destruct (z_get_bases (expr_deps dm e)) as [| bs]; [contradiction |].
  intros b Hinb. destruct (Hb b Hinb) as [l [Hfl Hel]].
  exact (Hpbase1 b l e Hne Hfl Hel).
Qed.

(** Kill candidates from [cands] whose [expr_deps dm e] intersects [z].
    Checks [eqs_find e eqs] before computing [expr_deps] so stale or
    already-dropped entries incur no footprint work, reuses the found class
    [c] without a second lookup, and short-circuits once [eqs] is empty. *)
Fixpoint kill_cands_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (cands : list sym_expr) (st : eq_set * eq_rev_index) : eq_set * eq_rev_index :=
  match cands with
  | [] => st
  | e :: rest =>
      let '(eqs, rev) := st in
      if eqs_is_empty eqs then (eqs_empty, rev_empty)
      else
        match eqs_find e eqs with
        | None => kill_cands_hc h dm z rest st
        | Some c =>
            if z_intersects (expr_deps dm e) z then
              let '(eqs1, dropped) := eqs_remove_found_tracked_hc h e c eqs in
              if eqs_is_empty eqs1 then (eqs_empty, rev_empty)
              else
                let rev1 := fold_left (fun r x => rev_remove_expr_hc h dm x r) dropped rev in
                kill_cands_hc h dm z rest (eqs1, rev1)
            else
              kill_cands_hc h dm z rest st
        end
  end.

Fixpoint kill_bases_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (by_base0 : rev_map) (bs : list base_id) (st : eq_set * eq_rev_index)
  : eq_set * eq_rev_index :=
  match bs with
  | [] => st
  | b :: rest =>
      let '(eqs, _) := st in
      if eqs_is_empty eqs then (eqs_empty, rev_empty)
      else
        match pt_find b by_base0 with
        | None => kill_bases_hc h dm z by_base0 rest st
        | Some cands => kill_bases_hc h dm z by_base0 rest (kill_cands_hc h dm z cands st)
        end
  end.

Fixpoint kill_zmap_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (by_base0 : rev_map) (m : list (base_id * int_intervals)) (st : eq_set * eq_rev_index)
  : eq_set * eq_rev_index :=
  match m with
  | [] => st
  | (b, _) :: rest =>
      let '(eqs, _) := st in
      if eqs_is_empty eqs then (eqs_empty, rev_empty)
      else
        match pt_find b by_base0 with
        | None => kill_zmap_hc h dm z by_base0 rest st
        | Some cands => kill_zmap_hc h dm z by_base0 rest (kill_cands_hc h dm z cands st)
        end
  end.

(** Indexed O(|affected| log N) partition zone invalidation backed by
    [HptmapVerified] reverse base index [eq_rev_index].
    - Returns in O(1) when [s] is empty or [z = ZMap []] ([z_bottom]).
    - For finite zones ([ZMap m] or [ZTop (BSFin bs) _]), inspects only
      [eri_top rev] and bases in [z], never scanning untouched classes.
    - For [ZTop BSTop _], falls back to [eqs_kill_zone_hc]. *)
Definition eqs_kill_zone_indexed_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (s : eq_set) (rev : eq_rev_index) : eq_set * eq_rev_index :=
  if eqs_is_empty s then (eqs_empty, rev_empty)
  else
    match z with
    | ZTop CvalTypes.BSTop _ =>
        let eqs' := eqs_kill_zone_hc h dm z s in
        let rev' := if eqs_is_empty eqs' then rev_empty else rev_build_hc h eqs' dm in
        (eqs', rev')
    | ZTop (CvalTypes.BSFin bs) _ =>
        let st0 :=
          match eri_top rev with
          | [] => (s, rev)
          | tops => kill_cands_hc h dm z tops (s, rev)
          end in
        kill_bases_hc h dm z (eri_by_base rev) bs st0
    | ZMap [] => (s, rev)
    | ZMap m =>
        let st0 :=
          match eri_top rev with
          | [] => (s, rev)
          | tops => kill_cands_hc h dm z tops (s, rev)
          end in
        kill_zmap_hc h dm z (eri_by_base rev) m st0
    end.

Definition eqs_kill_zone_indexed (dm : dep_map) (z : zone)
  (s : eq_set) (rev : eq_rev_index) : eq_set * eq_rev_index :=
  eqs_kill_zone_indexed_hc eq_hc_default dm z s rev.

Lemma filter_eq_remove_raw_false : forall p e c,
  strictly_sorted_exprs c ->
  p e = false ->
  filter p (eq_remove_raw e c) = filter p c.
Proof.
  intros p e c Hs Hpe.
  apply strictly_sorted_ext;
    [exact (filter_sorted p _ (eq_remove_raw_sorted e c Hs))
    | exact (filter_sorted p c Hs) |].
  intro x. rewrite !filter_In, (eq_remove_raw_in e c x Hs). split.
  - intros [[_ Hxc] Hpx]. split; assumption.
  - intros [Hxc Hpx]. split; [split; [intro Heq; subst; congruence | exact Hxc] | exact Hpx].
Qed.

Lemma eq_filter_eq_remove_false : forall p e c,
  strictly_sorted_exprs c ->
  p e = false ->
  match eq_remove e c with
  | Trivial => eq_filter p c = Trivial
  | NonTrivial c' => eq_filter p c' = eq_filter p c
  end.
Proof.
  intros p e c Hs Hpe. unfold eq_remove, eq_filter.
  destruct (to_trivial_class (eq_remove_raw e c)) as [| c'] eqn:Et.
  - apply to_trivial_class_trivial in Et. apply to_trivial_class_trivial.
    rewrite <- (filter_eq_remove_raw_false p e c Hs Hpe).
    assert (Hlen : (length (filter p (eq_remove_raw e c)) <= length (eq_remove_raw e c))%nat).
    { clear. induction (eq_remove_raw e c) as [| x r IH]; simpl; [lia |].
      destruct (p x); simpl; lia. }
    lia.
  - apply to_trivial_class_nontrivial in Et as [Hc' _]. subst c'.
    rewrite (filter_eq_remove_raw_false p e c Hs Hpe). reflexivity.
Qed.

Lemma eqs_filter_exprs_remove_false : forall h p e s,
  wf_hc_hooks h ->
  wf_eq_set s ->
  p e = false ->
  eqs_filter_exprs_hc h p (eqs_remove_expr_hc h e s) = eqs_filter_exprs_hc h p s.
Proof.
  intros h p e s Hh Hwfs Hpe.
  pose proof (eqs_remove_expr_hc_wf h e s Hh Hwfs) as Hwfr.
  apply wf_eq_set_ext;
    [exact (eqs_filter_exprs_hc_wf h p _ Hh Hwfr)
    | exact (eqs_filter_exprs_hc_wf h p s Hh Hwfs) |].
  intro x.
  assert (Hiff : forall cf,
    eqs_find x (eqs_filter_exprs_hc h p (eqs_remove_expr_hc h e s)) = Some cf <->
    eqs_find x (eqs_filter_exprs_hc h p s) = Some cf).
  { intro cf.
    rewrite (eqs_filter_exprs_hc_find h p _ x cf Hh Hwfr).
    rewrite (eqs_filter_exprs_hc_find h p s x cf Hh Hwfs).
    unfold eqs_remove_expr_hc, eqs_remove_expr_tracked_hc, eqs_remove_found_tracked_hc.
    destruct (eqs_find e s) as [ce|] eqn:Efe; [| simpl; tauto].
    pose proof (wf_eq_set_find_wf s e ce Hwfs Efe) as [Hwfce Hece].
    destruct Hh as [Hintern _].
    destruct (eq_remove e ce) as [| ce'] eqn:Erem; simpl.
    - destruct (eqs_del_list_hc_spec (hc_intern_eqs h) ce s Hintern
                  (conj (proj1 Hwfs) (proj1 (proj2 Hwfs)))) as [_ Hfind'].
      rewrite Hfind'.
      split.
      + intros [cx [Hfx [Hpx Hfilt]]].
        destruct (existsb (sym_expr_eqb x) ce); [discriminate |].
        exists cx. auto.
      + intros [cx [Hfx [Hpx Hfilt]]].
        destruct (existsb (sym_expr_eqb x) ce) eqn:Ex.
        * apply existsb_sym_expr_eqb_iff in Ex.
          pose proof (wf_eq_set_coherent s e ce x Hwfs Efe Ex) as Hxce.
          assert (Heq : cx = ce) by congruence. subst cx.
          pose proof (eq_filter_eq_remove_false p e ce (proj1 Hwfce) Hpe) as Htriv.
          rewrite Erem in Htriv. congruence.
        * exists cx. auto.
    - pose proof (eq_remove_wf e ce ce' (proj1 Hwfce) Erem) as Hwfce'.
      destruct (eqs_del_hc_spec (hc_intern_eqs h) e s Hintern
                  (conj (proj1 Hwfs) (proj1 (proj2 Hwfs)))) as [Hmap1 Hfind1].
      destruct (eqs_put_class_hc_spec (hc_intern_eqs h) ce' ce' _ Hintern Hmap1 Hwfce' (fun y H => H))
        as [_ Hfind2].
      rewrite Hfind2, Hfind1.
      pose proof (eq_filter_eq_remove_false p e ce (proj1 Hwfce) Hpe) as Hfeq.
      rewrite Erem in Hfeq.
      split.
      + intros [cx [Hfx [Hpx Hfilt]]].
        destruct (existsb (sym_expr_eqb x) ce') eqn:Ex.
        * inversion Hfx; subst cx.
          apply existsb_sym_expr_eqb_iff in Ex.
          apply (eq_remove_in e ce ce' x (proj1 Hwfce) Erem) in Ex as [_ Hxce].
          exists ce. split; [exact (wf_eq_set_coherent s e ce x Hwfs Efe Hxce) | split; [exact Hpx |]].
          rewrite <- Hfeq. exact Hfilt.
        * destruct (sym_expr_eqb x e); [discriminate |].
          exists cx. auto.
      + intros [cx [Hfx [Hpx Hfilt]]].
        destruct (sym_expr_eqb x e) eqn:Exe.
        * apply sym_expr_eqb_eq in Exe. subst x. congruence.
        * assert (Hxne : x <> e) by (intro Heq; subst; rewrite (proj2 (sym_expr_eqb_eq e e) eq_refl) in Exe; discriminate).
          destruct (existsb (sym_expr_eqb x) ce') eqn:Ex.
          -- apply existsb_sym_expr_eqb_iff in Ex.
             apply (eq_remove_in e ce ce' x (proj1 Hwfce) Erem) in Ex as [_ Hxce].
             pose proof (wf_eq_set_coherent s e ce x Hwfs Efe Hxce) as Hfxce.
             assert (Heq : cx = ce) by congruence. subst cx.
             exists ce'. split; [reflexivity | split; [exact Hpx | rewrite Hfeq; exact Hfilt]].
          -- exists cx. auto. }
  destruct (eqs_find x (eqs_filter_exprs_hc h p (eqs_remove_expr_hc h e s))) as [c1|] eqn:E1;
  destruct (eqs_find x (eqs_filter_exprs_hc h p s)) as [c2|] eqn:E2.
  - pose proof (proj1 (Hiff c1) eq_refl) as Hc. congruence.
  - pose proof (proj1 (Hiff c1) eq_refl) as Hc. discriminate.
  - pose proof (proj2 (Hiff c2) eq_refl) as Hc. discriminate.
  - reflexivity.
Qed.

Lemma eqs_filter_exprs_all_true : forall h p s,
  wf_hc_hooks h ->
  wf_eq_set s ->
  (forall e c, eqs_find e s = Some c -> p e = true) ->
  eqs_filter_exprs_hc h p s = s.
Proof.
  intros h p s Hh Hwfs Hall.
  apply wf_eq_set_ext; [exact (eqs_filter_exprs_hc_wf h p s Hh Hwfs) | exact Hwfs |].
  intro e.
  assert (Hfilt : forall c, eqs_find e s = Some c -> eq_filter p c = NonTrivial c).
  { intros c Hf. unfold eq_filter.
    pose proof (proj1 (wf_eq_set_find_wf s e c Hwfs Hf)) as [Hs Hlen].
    assert (Hfeq : filter p c = c).
    { assert (Hgen : forall l, (forall y, In y l -> p y = true) -> filter p l = l).
      { induction l as [| x r IH]; intros Hl; simpl; [reflexivity |].
        rewrite (Hl x (or_introl eq_refl)). f_equal. apply IH. intros y Hy. exact (Hl y (or_intror Hy)). }
      apply Hgen. intros y Hy. exact (Hall y c (wf_eq_set_coherent s e c y Hwfs Hf Hy)). }
    rewrite Hfeq. destruct c as [| x [| y r]]; simpl in Hlen; [lia | lia | reflexivity]. }
  destruct (eqs_find e (eqs_filter_exprs_hc h p s)) as [c1|] eqn:E1;
  destruct (eqs_find e s) as [c2|] eqn:E2.
  - apply (eqs_filter_exprs_hc_find h p s e c1 Hh Hwfs) in E1 as [c [Hfc [_ Ef]]].
    rewrite E2 in Hfc. inversion Hfc; subst c. rewrite (Hfilt c2 eq_refl) in Ef. congruence.
  - apply (eqs_filter_exprs_hc_find h p s e c1 Hh Hwfs) in E1 as [c [Hfc _]]. congruence.
  - assert (E1' : eqs_find e (eqs_filter_exprs_hc h p s) = Some c2).
    { apply (eqs_filter_exprs_hc_find h p s e c2 Hh Hwfs).
      exists c2. split; [exact E2 | split; [exact (Hall e c2 E2) | exact (Hfilt c2 eq_refl)]]. }
    congruence.
  - reflexivity.
Qed.

Lemma eqs_filter_exprs_empty : forall h p,
  wf_hc_hooks h ->
  eqs_filter_exprs_hc h p eqs_empty = eqs_empty.
Proof.
  intros h p Hh.
  apply eqs_filter_exprs_all_true; [exact Hh | exact eqs_empty_wf |].
  intros e c Hf. unfold eqs_find, eqs_empty in Hf. rewrite pt_find_empty in Hf. discriminate.
Qed.

Lemma kill_cands_hc_spec : forall h dm z cands eqs rev,
  wf_hc_hooks h ->
  wf_eq_set eqs ->
  wf_rev_index eqs dm rev ->
  let '(eqs', rev') := kill_cands_hc h dm z cands (eqs, rev) in
  wf_eq_set eqs' /\
  wf_rev_index eqs' dm rev' /\
  eqs_kill_zone_hc h dm z eqs' = eqs_kill_zone_hc h dm z eqs /\
  (forall x cx, eqs_find x eqs' = Some cx ->
     exists c0, eqs_find x eqs = Some c0 /\ forall y, In y cx -> In y c0) /\
  (forall e, In e cands -> z_intersects (expr_deps dm e) z = true -> eqs_find e eqs' = None).
Proof.
  intros h dm z cands. induction cands as [| e r IH]; intros eqs rev Hh Hwfe Hwfr; simpl.
  - split; [exact Hwfe | split; [exact Hwfr | split; [reflexivity | split; [intros x cx Hfx; exists cx; auto | intros e []]]]].
  - destruct (eqs_is_empty eqs) eqn:Eemp0.
    + apply eqs_is_empty_iff in Eemp0. subst eqs.
      split; [exact eqs_empty_wf | split; [exact (rev_empty_wf dm) | split; [reflexivity | split]]].
      * intros x cx Hfx. unfold eqs_find, eqs_empty in Hfx. rewrite pt_find_empty in Hfx. discriminate.
      * intros x _ _. unfold eqs_find, eqs_empty. rewrite pt_find_empty. reflexivity.
    + destruct (eqs_find e eqs) as [ce|] eqn:Efe.
      * destruct (z_intersects (expr_deps dm e) z) eqn:Eint.
        -- pose proof (eqs_remove_expr_tracked_hc_spec h e eqs Hh Hwfe) as Hrem.
           unfold eqs_remove_expr_tracked_hc in Hrem. rewrite Efe in Hrem.
           assert (Hfeq : eqs_kill_zone_hc h dm z (fst (eqs_remove_found_tracked_hc h e ce eqs)) =
                          eqs_kill_zone_hc h dm z eqs).
           { unfold eqs_kill_zone_hc.
             assert (Heq_rem : fst (eqs_remove_found_tracked_hc h e ce eqs) = eqs_remove_expr_hc h e eqs).
             { unfold eqs_remove_expr_hc, eqs_remove_expr_tracked_hc. rewrite Efe. reflexivity. }
             rewrite Heq_rem.
             apply eqs_filter_exprs_remove_false; [exact Hh | exact Hwfe | rewrite Eint; reflexivity]. }
           destruct (eqs_remove_found_tracked_hc h e ce eqs) as [eqs1 dropped]. simpl in Hfeq.
           destruct Hrem as [Hwfe1 [Hnone_e [Hnone_d Hsub1]]].
           destruct (eqs_is_empty eqs1) eqn:Eemp1.
           ++ apply eqs_is_empty_iff in Eemp1. subst eqs1.
              split; [exact eqs_empty_wf | split; [exact (rev_empty_wf dm) | split; [exact Hfeq | split]]].
              ** intros x cx Hfx. unfold eqs_find, eqs_empty in Hfx. rewrite pt_find_empty in Hfx. discriminate.
              ** intros x _ _. unfold eqs_find, eqs_empty. rewrite pt_find_empty. reflexivity.
           ++ assert (Hwfr1_pre : wf_rev_index eqs1 dm rev).
              { destruct Hwfr as [Hpt [Htop [Hall Hcov]]].
                split; [exact Hpt | split; [exact Htop | split; [exact Hall |]]].
                intros x cx Hfx. destruct (Hsub1 x cx Hfx) as [_ [c0 [Hfc0 _]]].
                exact (Hcov x c0 Hfc0). }
              pose proof (rev_remove_list_hc_spec h dm dropped eqs1 rev Hh Hwfr1_pre Hnone_d) as Hwfr1.
              pose proof (IH eqs1 _ Hh Hwfe1 Hwfr1) as Hih.
              destruct (kill_cands_hc h dm z r (eqs1, _)) as [eqs' rev'].
              destruct Hih as [Hwfe' [Hwfr' [Hkill_eq [Hsub2 Hkilled2]]]].
              split; [exact Hwfe' | split; [exact Hwfr' | split; [rewrite Hkill_eq, Hfeq; reflexivity | split]]].
              ** intros x cx Hfx. destruct (Hsub2 x cx Hfx) as [c1 [Hfc1 Hinc1]].
                 destruct (Hsub1 x c1 Hfc1) as [_ [c0 [Hfc0 Hinc0]]].
                 exists c0. split; [exact Hfc0 | intros y Hy; exact (proj2 (Hinc0 y (Hinc1 y Hy)))].
              ** intros x [Heq | Hr] Hint; [| exact (Hkilled2 x Hr Hint)].
                 subst x. destruct (eqs_find e eqs') as [cx|] eqn:Efx; [| reflexivity].
                 destruct (Hsub2 e cx Efx) as [c1 [Hfc1 _]]. congruence.
        -- pose proof (IH eqs rev Hh Hwfe Hwfr) as Hih.
           destruct (kill_cands_hc h dm z r (eqs, rev)) as [eqs' rev'].
           destruct Hih as [Hwfe' [Hwfr' [Hkill_eq [Hsub2 Hkilled2]]]].
           split; [exact Hwfe' | split; [exact Hwfr' | split; [exact Hkill_eq | split; [exact Hsub2 |]]]].
           intros x [Heq | Hr] Hint; [subst x; congruence | exact (Hkilled2 x Hr Hint)].
      * pose proof (IH eqs rev Hh Hwfe Hwfr) as Hih.
        destruct (kill_cands_hc h dm z r (eqs, rev)) as [eqs' rev'].
        destruct Hih as [Hwfe' [Hwfr' [Hkill_eq [Hsub2 Hkilled2]]]].
        split; [exact Hwfe' | split; [exact Hwfr' | split; [exact Hkill_eq | split; [exact Hsub2 |]]]].
        intros x [Heq | Hr] Hint; [| exact (Hkilled2 x Hr Hint)].
        subst x. destruct (eqs_find e eqs') as [cx|] eqn:Efx; [| reflexivity].
        destruct (Hsub2 e cx Efx) as [c0 [Hfc0 _]]. congruence.
Qed.

Lemma kill_bases_hc_spec : forall h dm z by_base0 bs eqs rev,
  wf_hc_hooks h ->
  wf_eq_set eqs ->
  wf_rev_index eqs dm rev ->
  let '(eqs', rev') := kill_bases_hc h dm z by_base0 bs (eqs, rev) in
  wf_eq_set eqs' /\
  wf_rev_index eqs' dm rev' /\
  eqs_kill_zone_hc h dm z eqs' = eqs_kill_zone_hc h dm z eqs /\
  (forall x cx, eqs_find x eqs' = Some cx ->
     exists c0, eqs_find x eqs = Some c0 /\ forall y, In y cx -> In y c0) /\
  (forall b l e, In b bs -> pt_find b by_base0 = Some l -> In e l ->
     z_intersects (expr_deps dm e) z = true -> eqs_find e eqs' = None).
Proof.
  intros h dm z by_base0 bs. induction bs as [| b0 r IH]; intros eqs rev Hh Hwfe Hwfr; simpl.
  - split; [exact Hwfe | split; [exact Hwfr | split; [reflexivity | split; [intros x cx Hfx; exists cx; auto | intros b l e []]]]].
  - destruct (eqs_is_empty eqs) eqn:Eemp.
    + apply eqs_is_empty_iff in Eemp. subst eqs.
      split; [exact eqs_empty_wf | split; [exact (rev_empty_wf dm) | split; [reflexivity | split]]].
      * intros x cx Hfx. unfold eqs_find, eqs_empty in Hfx. rewrite pt_find_empty in Hfx. discriminate.
      * intros b l e _ _ _ _. unfold eqs_find, eqs_empty. rewrite pt_find_empty. reflexivity.
    + destruct (pt_find b0 by_base0) as [cands|] eqn:Ep.
      * pose proof (kill_cands_hc_spec h dm z cands eqs rev Hh Hwfe Hwfr) as Hk.
        destruct (kill_cands_hc h dm z cands (eqs, rev)) as [eqs1 rev1].
        destruct Hk as [Hwfe1 [Hwfr1 [Hkeq1 [Hsub1 Hkilled1]]]].
        pose proof (IH eqs1 rev1 Hh Hwfe1 Hwfr1) as Hih.
        destruct (kill_bases_hc h dm z by_base0 r (eqs1, rev1)) as [eqs' rev'].
        destruct Hih as [Hwfe' [Hwfr' [Hkeq2 [Hsub2 Hkilled2]]]].
        split; [exact Hwfe' | split; [exact Hwfr' | split; [rewrite Hkeq2, Hkeq1; reflexivity | split]]].
        -- intros x cx Hfx. destruct (Hsub2 x cx Hfx) as [c1 [Hfc1 Hinc1]].
           destruct (Hsub1 x c1 Hfc1) as [c0 [Hfc0 Hinc0]].
           exists c0. split; [exact Hfc0 | intros y Hy; exact (Hinc0 y (Hinc1 y Hy))].
        -- intros b l e [Heq | Hr] Hfl Hel Hint; [| exact (Hkilled2 b l e Hr Hfl Hel Hint)].
           subst b0. rewrite Ep in Hfl. inversion Hfl; subst l.
           pose proof (Hkilled1 e Hel Hint) as Hn1.
           destruct (eqs_find e eqs') as [ce|] eqn:Efe; [| reflexivity].
           destruct (Hsub2 e ce Efe) as [c1 [Hfc1 _]]. congruence.
      * pose proof (IH eqs rev Hh Hwfe Hwfr) as Hih.
        destruct (kill_bases_hc h dm z by_base0 r (eqs, rev)) as [eqs' rev'].
        destruct Hih as [Hwfe' [Hwfr' [Hkeq2 [Hsub2 Hkilled2]]]].
        split; [exact Hwfe' | split; [exact Hwfr' | split; [exact Hkeq2 | split; [exact Hsub2 |]]]].
        intros b l e [Heq | Hr] Hfl Hel Hint; [subst b0; congruence | exact (Hkilled2 b l e Hr Hfl Hel Hint)].
Qed.

Lemma kill_zmap_hc_spec : forall h dm z by_base0 m eqs rev,
  wf_hc_hooks h ->
  wf_eq_set eqs ->
  wf_rev_index eqs dm rev ->
  let '(eqs', rev') := kill_zmap_hc h dm z by_base0 m (eqs, rev) in
  wf_eq_set eqs' /\
  wf_rev_index eqs' dm rev' /\
  eqs_kill_zone_hc h dm z eqs' = eqs_kill_zone_hc h dm z eqs /\
  (forall x cx, eqs_find x eqs' = Some cx ->
     exists c0, eqs_find x eqs = Some c0 /\ forall y, In y cx -> In y c0) /\
  (forall b l e, In b (map fst m) -> pt_find b by_base0 = Some l -> In e l ->
     z_intersects (expr_deps dm e) z = true -> eqs_find e eqs' = None).
Proof.
  intros h dm z by_base0 m. induction m as [| [b0 itv0] r IH]; intros eqs rev Hh Hwfe Hwfr; simpl.
  - split; [exact Hwfe | split; [exact Hwfr | split; [reflexivity | split; [intros x cx Hfx; exists cx; auto | intros b l e []]]]].
  - destruct (eqs_is_empty eqs) eqn:Eemp.
    + apply eqs_is_empty_iff in Eemp. subst eqs.
      split; [exact eqs_empty_wf | split; [exact (rev_empty_wf dm) | split; [reflexivity | split]]].
      * intros x cx Hfx. unfold eqs_find, eqs_empty in Hfx. rewrite pt_find_empty in Hfx. discriminate.
      * intros b l e _ _ _ _. unfold eqs_find, eqs_empty. rewrite pt_find_empty. reflexivity.
    + destruct (pt_find b0 by_base0) as [cands|] eqn:Ep.
      * pose proof (kill_cands_hc_spec h dm z cands eqs rev Hh Hwfe Hwfr) as Hk.
        destruct (kill_cands_hc h dm z cands (eqs, rev)) as [eqs1 rev1].
        destruct Hk as [Hwfe1 [Hwfr1 [Hkeq1 [Hsub1 Hkilled1]]]].
        pose proof (IH eqs1 rev1 Hh Hwfe1 Hwfr1) as Hih.
        destruct (kill_zmap_hc h dm z by_base0 r (eqs1, rev1)) as [eqs' rev'].
        destruct Hih as [Hwfe' [Hwfr' [Hkeq2 [Hsub2 Hkilled2]]]].
        split; [exact Hwfe' | split; [exact Hwfr' | split; [rewrite Hkeq2, Hkeq1; reflexivity | split]]].
        -- intros x cx Hfx. destruct (Hsub2 x cx Hfx) as [c1 [Hfc1 Hinc1]].
           destruct (Hsub1 x c1 Hfc1) as [c0 [Hfc0 Hinc0]].
           exists c0. split; [exact Hfc0 | intros y Hy; exact (Hinc0 y (Hinc1 y Hy))].
        -- intros b l e [Heq | Hr] Hfl Hel Hint; [| exact (Hkilled2 b l e Hr Hfl Hel Hint)].
           subst b0. rewrite Ep in Hfl. inversion Hfl; subst l.
           pose proof (Hkilled1 e Hel Hint) as Hn1.
           destruct (eqs_find e eqs') as [ce|] eqn:Efe; [| reflexivity].
           destruct (Hsub2 e ce Efe) as [c1 [Hfc1 _]]. congruence.
      * pose proof (IH eqs rev Hh Hwfe Hwfr) as Hih.
        destruct (kill_zmap_hc h dm z by_base0 r (eqs, rev)) as [eqs' rev'].
        destruct Hih as [Hwfe' [Hwfr' [Hkeq2 [Hsub2 Hkilled2]]]].
        split; [exact Hwfe' | split; [exact Hwfr' | split; [exact Hkeq2 | split; [exact Hsub2 |]]]].
        intros b l e [Heq | Hr] Hfl Hel Hint; [subst b0; congruence | exact (Hkilled2 b l e Hr Hfl Hel Hint)].
Qed.

Lemma z_intersects_zmap_nil : forall z,
  z_intersects z (ZMap []) = false.
Proof.
  intros [[| l] o | m]; simpl; try reflexivity.
  unfold zmap_intersects. induction m as [| [k s] r IH]; simpl; [reflexivity | exact IH].
Qed.

Lemma z_intersects_common_base : forall z1 z2 bs1 bs2,
  wf_zone z1 -> wf_zone z2 ->
  z_get_bases z1 = CvalTypes.BSFin bs1 ->
  z_get_bases z2 = CvalTypes.BSFin bs2 ->
  z_intersects z1 z2 = true ->
  exists b, In b bs1 /\ In b bs2.
Proof.
  intros z1 z2 bs1 bs2 Hw1 Hw2 Hb1 Hb2 Hint.
  destruct z1 as [[| l1] o1 | m1]; destruct z2 as [[| l2] o2 | m2];
    simpl in *; try discriminate.
  - inversion Hb1; inversion Hb2; subst.
    apply existsb_exists in Hint as [b [Hb1' Hb2']].
    apply existsb_eqb_iff in Hb2'. exists b. split; assumption.
  - inversion Hb1; inversion Hb2; subst.
    apply existsb_exists in Hint as [[b s] [Hm2 Hl1]]. simpl in Hl1.
    apply existsb_eqb_iff in Hl1. exists b. split; [exact Hl1 |].
    apply in_map_iff. exists (b, s). auto.
  - inversion Hb1; inversion Hb2; subst.
    apply existsb_exists in Hint as [[b s] [Hm1 Hl2]]. simpl in Hl2.
    apply existsb_eqb_iff in Hl2. exists b. split; [| exact Hl2].
    apply in_map_iff. exists (b, s). auto.
  - inversion Hb1; inversion Hb2; subst.
    apply (z_intersects_map_iff m1 m2 Hw1 Hw2) in Hint as [b [p [G1 G2]]].
    pose proof (z_get_bases_sound (ZMap m1) b p Hw1 G1) as B1.
    pose proof (z_get_bases_sound (ZMap m2) b p Hw2 G2) as B2.
    simpl in B1, B2. exists b. split; assumption.
Qed.

Theorem eqs_kill_zone_indexed_hc_wf : forall h dm z s rev,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_rev_index s dm rev ->
  let '(s', rev') := eqs_kill_zone_indexed_hc h dm z s rev in
  wf_eq_set s' /\ wf_rev_index s' dm rev'.
Proof.
  intros h dm z s rev Hh Hwfe Hwfr. unfold eqs_kill_zone_indexed_hc.
  destruct (eqs_is_empty s); [split; [exact eqs_empty_wf | exact (rev_empty_wf dm)] |].
  destruct z as [[| bs] o | [| p m]].
  - pose proof (eqs_kill_zone_hc_wf h dm (ZTop CvalTypes.BSTop o) s Hh Hwfe) as Hwf'.
    split; [exact Hwf' |].
    destruct (eqs_is_empty (eqs_kill_zone_hc h dm (ZTop CvalTypes.BSTop o) s)) eqn:E;
      [apply eqs_is_empty_iff in E; rewrite E; exact (rev_empty_wf dm)
      | exact (rev_build_hc_wf h _ dm Hh Hwf')].
  - assert (Hst0 : let '(eqs0, rev0) := match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZTop (CvalTypes.BSFin bs) o) tops (s, rev) end in
                   wf_eq_set eqs0 /\ wf_rev_index eqs0 dm rev0).
    { destruct (eri_top rev) as [| t0 tr]; [split; assumption |].
      pose proof (kill_cands_hc_spec h dm (ZTop (CvalTypes.BSFin bs) o) (t0 :: tr) s rev Hh Hwfe Hwfr) as Hk.
      destruct (kill_cands_hc h dm (ZTop (CvalTypes.BSFin bs) o) (t0 :: tr) (s, rev)) as [eqs0 rev0].
      destruct Hk as [He0 [Hr0 _]]. split; assumption. }
    destruct (match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZTop (CvalTypes.BSFin bs) o) tops (s, rev) end) as [eqs0 rev0].
    destruct Hst0 as [He0 Hr0].
    pose proof (kill_bases_hc_spec h dm (ZTop (CvalTypes.BSFin bs) o) (eri_by_base rev) bs eqs0 rev0 Hh He0 Hr0) as Hk.
    destruct (kill_bases_hc h dm (ZTop (CvalTypes.BSFin bs) o) (eri_by_base rev) bs (eqs0, rev0)) as [eqs' rev'].
    destruct Hk as [He' [Hr' _]]. split; assumption.
  - split; assumption.
  - assert (Hst0 : let '(eqs0, rev0) := match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZMap (p :: m)) tops (s, rev) end in
                   wf_eq_set eqs0 /\ wf_rev_index eqs0 dm rev0).
    { destruct (eri_top rev) as [| t0 tr]; [split; assumption |].
      pose proof (kill_cands_hc_spec h dm (ZMap (p :: m)) (t0 :: tr) s rev Hh Hwfe Hwfr) as Hk.
      destruct (kill_cands_hc h dm (ZMap (p :: m)) (t0 :: tr) (s, rev)) as [eqs0 rev0].
      destruct Hk as [He0 [Hr0 _]]. split; assumption. }
    destruct (match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZMap (p :: m)) tops (s, rev) end) as [eqs0 rev0].
    destruct Hst0 as [He0 Hr0].
    pose proof (kill_zmap_hc_spec h dm (ZMap (p :: m)) (eri_by_base rev) (p :: m) eqs0 rev0 Hh He0 Hr0) as Hk.
    destruct (kill_zmap_hc h dm (ZMap (p :: m)) (eri_by_base rev) (p :: m) (eqs0, rev0)) as [eqs' rev'].
    destruct Hk as [He' [Hr' _]]. split; assumption.
Qed.

Theorem eqs_kill_zone_indexed_wf : forall dm z s rev,
  wf_eq_set s ->
  wf_rev_index s dm rev ->
  let '(s', rev') := eqs_kill_zone_indexed dm z s rev in
  wf_eq_set s' /\ wf_rev_index s' dm rev'.
Proof.
  intros dm z s rev. exact (eqs_kill_zone_indexed_hc_wf eq_hc_default dm z s rev eq_hc_default_wf).
Qed.

Theorem eqs_kill_zone_indexed_hc_eq : forall h dm z s rev,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone z ->
  wf_rev_index s dm rev ->
  fst (eqs_kill_zone_indexed_hc h dm z s rev) = eqs_kill_zone_hc h dm z s.
Proof.
  intros h dm z s rev Hh Hwfe Hwdm Hwz Hwfr. unfold eqs_kill_zone_indexed_hc.
  destruct (eqs_is_empty s) eqn:Eemp.
  - apply eqs_is_empty_iff in Eemp. subst s. simpl.
    unfold eqs_kill_zone_hc. rewrite eqs_filter_exprs_empty by exact Hh. reflexivity.
  - destruct z as [[| bs] o | [| p m]].
    + simpl. reflexivity.
    + assert (Hst0 : let '(eqs0, rev0) := match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZTop (CvalTypes.BSFin bs) o) tops (s, rev) end in
                     wf_eq_set eqs0 /\ wf_rev_index eqs0 dm rev0 /\
                     eqs_kill_zone_hc h dm (ZTop (CvalTypes.BSFin bs) o) eqs0 = eqs_kill_zone_hc h dm (ZTop (CvalTypes.BSFin bs) o) s /\
                     (forall x cx, eqs_find x eqs0 = Some cx -> exists c0, eqs_find x s = Some c0 /\ forall y, In y cx -> In y c0) /\
                     (forall e, In e (eri_top rev) -> z_intersects (expr_deps dm e) (ZTop (CvalTypes.BSFin bs) o) = true -> eqs_find e eqs0 = None)).
      { destruct (eri_top rev) as [| t0 tr] eqn:Etop.
        - split; [exact Hwfe | split; [exact Hwfr | split; [reflexivity | split; [intros x cx Hf; exists cx; auto | intros e []]]]].
        - pose proof (kill_cands_hc_spec h dm (ZTop (CvalTypes.BSFin bs) o) (t0 :: tr) s rev Hh Hwfe Hwfr) as Hk.
          destruct (kill_cands_hc h dm (ZTop (CvalTypes.BSFin bs) o) (t0 :: tr) (s, rev)) as [eqs0 rev0].
          exact Hk. }
      destruct (match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZTop (CvalTypes.BSFin bs) o) tops (s, rev) end) as [eqs0 rev0].
      destruct Hst0 as [He0 [Hr0 [Hkeq0 [Hsub0 Hkill0]]]].
      pose proof (kill_bases_hc_spec h dm (ZTop (CvalTypes.BSFin bs) o) (eri_by_base rev) bs eqs0 rev0 Hh He0 Hr0) as Hk1.
      destruct (kill_bases_hc h dm (ZTop (CvalTypes.BSFin bs) o) (eri_by_base rev) bs (eqs0, rev0)) as [eqs' rev'].
      destruct Hk1 as [He' [_ [Hkeq1 [Hsub1 Hkill1]]]]. simpl.
      rewrite <- Hkeq0, <- Hkeq1. symmetry.
      unfold eqs_kill_zone_hc. apply eqs_filter_exprs_all_true; [exact Hh | exact He' |].
      intros e ce Hfe.
      destruct (z_intersects (expr_deps dm e) (ZTop (CvalTypes.BSFin bs) o)) eqn:Eint; [| reflexivity].
      exfalso.
      destruct (Hsub1 e ce Hfe) as [c0 [Hfc0 _]].
      destruct (Hsub0 e c0 Hfc0) as [c [Hfc _]].
      destruct Hwfr as [_ [_ [_ Hcov]]].
      destruct (Hcov e c Hfc) as [Htop | Hby].
      * pose proof (Hkill0 e Htop Eint) as Hn0. congruence.
      * destruct (z_get_bases (expr_deps dm e)) as [| bse] eqn:Ebse; [contradiction |].
        destruct (z_intersects_common_base _ _ bse bs (expr_deps_wf dm e Hwdm) Hwz Ebse eq_refl Eint)
          as [b [Hbe Hbz]].
        destruct (Hby b Hbe) as [l [Hfl Hel]].
        pose proof (Hkill1 b l e Hbz Hfl Hel Eint) as Hn1. congruence.
    + simpl. symmetry. unfold eqs_kill_zone_hc.
      apply eqs_filter_exprs_all_true; [exact Hh | exact Hwfe |].
      intros e ce _. rewrite z_intersects_zmap_nil. reflexivity.
    + assert (Hst0 : let '(eqs0, rev0) := match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZMap (p :: m)) tops (s, rev) end in
                     wf_eq_set eqs0 /\ wf_rev_index eqs0 dm rev0 /\
                     eqs_kill_zone_hc h dm (ZMap (p :: m)) eqs0 = eqs_kill_zone_hc h dm (ZMap (p :: m)) s /\
                     (forall x cx, eqs_find x eqs0 = Some cx -> exists c0, eqs_find x s = Some c0 /\ forall y, In y cx -> In y c0) /\
                     (forall e, In e (eri_top rev) -> z_intersects (expr_deps dm e) (ZMap (p :: m)) = true -> eqs_find e eqs0 = None)).
      { destruct (eri_top rev) as [| t0 tr] eqn:Etop.
        - split; [exact Hwfe | split; [exact Hwfr | split; [reflexivity | split; [intros x cx Hf; exists cx; auto | intros e []]]]].
        - pose proof (kill_cands_hc_spec h dm (ZMap (p :: m)) (t0 :: tr) s rev Hh Hwfe Hwfr) as Hk.
          destruct (kill_cands_hc h dm (ZMap (p :: m)) (t0 :: tr) (s, rev)) as [eqs0 rev0].
          exact Hk. }
      destruct (match eri_top rev with [] => (s, rev) | tops => kill_cands_hc h dm (ZMap (p :: m)) tops (s, rev) end) as [eqs0 rev0].
      destruct Hst0 as [He0 [Hr0 [Hkeq0 [Hsub0 Hkill0]]]].
      pose proof (kill_zmap_hc_spec h dm (ZMap (p :: m)) (eri_by_base rev) (p :: m) eqs0 rev0 Hh He0 Hr0) as Hk1.
      destruct (kill_zmap_hc h dm (ZMap (p :: m)) (eri_by_base rev) (p :: m) (eqs0, rev0)) as [eqs' rev'].
      destruct Hk1 as [He' [_ [Hkeq1 [Hsub1 Hkill1]]]]. simpl.
      rewrite <- Hkeq0, <- Hkeq1. symmetry.
      unfold eqs_kill_zone_hc. apply eqs_filter_exprs_all_true; [exact Hh | exact He' |].
      intros e ce Hfe.
      destruct (z_intersects (expr_deps dm e) (ZMap (p :: m))) eqn:Eint; [| reflexivity].
      exfalso.
      destruct (Hsub1 e ce Hfe) as [c0 [Hfc0 _]].
      destruct (Hsub0 e c0 Hfc0) as [c [Hfc _]].
      destruct Hwfr as [_ [_ [_ Hcov]]].
      destruct (Hcov e c Hfc) as [Htop | Hby].
      * pose proof (Hkill0 e Htop Eint) as Hn0. congruence.
      * destruct (z_get_bases (expr_deps dm e)) as [| bse] eqn:Ebse; [contradiction |].
        destruct (z_intersects_common_base _ _ bse (map fst (p :: m)) (expr_deps_wf dm e Hwdm) Hwz Ebse eq_refl Eint)
          as [b [Hbe Hbz]].
        destruct (Hby b Hbe) as [l [Hfl Hel]].
        pose proof (Hkill1 b l e Hbz Hfl Hel Eint) as Hn1. congruence.
Qed.

Theorem eqs_kill_zone_indexed_eq : forall dm z s rev,
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone z ->
  wf_rev_index s dm rev ->
  fst (eqs_kill_zone_indexed dm z s rev) = eqs_kill_zone dm z s.
Proof.
  intros dm z s rev. exact (eqs_kill_zone_indexed_hc_eq eq_hc_default dm z s rev eq_hc_default_wf).
Qed.

Theorem eqs_kill_zone_indexed_hc_sound : forall h dm zw st1 st2 s rev,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  wf_rev_index s dm rev ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (fst (eqs_kill_zone_indexed_hc h dm zw s rev)) st2.
Proof.
  intros h dm zw st1 st2 s rev Hh Hwfs Hwdm Hwzw Hwfr Hdms Hagree Hgs.
  rewrite (eqs_kill_zone_indexed_hc_eq h dm zw s rev Hh Hwfs Hwdm Hwzw Hwfr).
  exact (eqs_kill_zone_hc_sound h dm zw st1 st2 s Hh Hwfs Hwdm Hwzw Hdms Hagree Hgs).
Qed.

Theorem eqs_kill_zone_indexed_sound : forall dm zw st1 st2 s rev,
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  wf_rev_index s dm rev ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (fst (eqs_kill_zone_indexed dm zw s rev)) st2.
Proof.
  intros dm zw st1 st2 s rev.
  exact (eqs_kill_zone_indexed_hc_sound eq_hc_default dm zw st1 st2 s rev eq_hc_default_wf).
Qed.

Lemma eqs_kill_zone_indexed_hc_survive_spec : forall h dm z s rev,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone z ->
  wf_rev_index s dm rev ->
  forall e c',
    eqs_find e (fst (eqs_kill_zone_indexed_hc h dm z s rev)) = Some c' ->
    (exists c, eqs_find e s = Some c /\ forall y, In y c' -> In y c) /\
    forall y, In y c' -> zones_disjoint (expr_deps dm y) z.
Proof.
  intros h dm z s rev Hh Hwfs Hwdm Hwz Hwfr e c' Hf.
  rewrite (eqs_kill_zone_indexed_hc_eq h dm z s rev Hh Hwfs Hwdm Hwz Hwfr) in Hf.
  unfold eqs_kill_zone_hc in Hf.
  apply (eqs_filter_exprs_hc_find h _ s e c' Hh Hwfs) in Hf as [c [Hfc [_ Ef]]].
  split.
  - exists c. split; [exact Hfc | intros y Hy; exact (proj1 (proj1 (eq_filter_in _ c c' y Ef) Hy))].
  - intros y Hy. apply (eq_filter_in _ c c' y Ef) in Hy as [_ Hni].
    apply negb_true_iff in Hni.
    exact (z_intersects_false_disjoint _ _ (expr_deps_wf dm y Hwdm) Hwz Hni).
Qed.
