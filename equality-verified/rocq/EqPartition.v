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
(** Section 3: Partition invariants and helper lemmas for [eq_set]            *)
(** ========================================================================= *)

Definition class_hd_lt (c1 c2 : eq_class) : Prop :=
  match c1, c2 with
  | h1 :: _, h2 :: _ => sym_expr_lt h1 h2
  | _, _ => False
  end.

Lemma class_hd_lt_trans : forall c1 c2 c3,
  class_hd_lt c1 c2 -> class_hd_lt c2 c3 -> class_hd_lt c1 c3.
Proof.
  intros [| h1 r1] [| h2 r2] [| h3 r3] H1 H2; simpl in *; try contradiction.
  exact (sym_expr_cmp_trans h1 h2 h3 H1 H2).
Qed.

Lemma strictly_sorted_heads_tail : forall c s,
  strictly_sorted_heads (c :: s) -> strictly_sorted_heads s.
Proof.
  intros c [| c2 r] H; simpl in *; [exact I |].
  destruct c; [contradiction |].
  destruct c2; [contradiction | exact (proj2 H)].
Qed.

Lemma strictly_sorted_heads_hd_lt : forall c s c',
  strictly_sorted_heads (c :: s) -> In c' s -> class_hd_lt c c'.
Proof.
  intros c s. revert c.
  induction s as [| c2 r IH]; intros c c' Hs Hin; [contradiction |].
  destruct c as [| h1 t1]; simpl in Hs; [contradiction |].
  destruct c2 as [| h2 t2]; [contradiction |].
  destruct Hs as [Hlt Hr].
  simpl in Hin. destruct Hin as [Heq | Hin].
  - subst. exact Hlt.
  - exact (class_hd_lt_trans (h1 :: t1) (h2 :: t2) c' Hlt (IH (h2 :: t2) c' Hr Hin)).
Qed.

Lemma strictly_sorted_heads_cons_iff : forall c s,
  strictly_sorted_heads (c :: s) <->
  strictly_sorted_heads s /\ (forall c', In c' s -> class_hd_lt c c').
Proof.
  intros c [| c2 r]; simpl; split.
  - intros _. split; [exact I | intros c' []].
  - intros _. exact I.
  - destruct c as [| h1 t1]; [contradiction |].
    destruct c2 as [| h2 t2]; [contradiction |].
    intros [Hlt Hr]. split; [exact Hr |].
    intros c' [Heq | Hin]; [subst; exact Hlt |].
    exact (class_hd_lt_trans (h1 :: t1) (h2 :: t2) c' Hlt
             (strictly_sorted_heads_hd_lt (h2 :: t2) r c' Hr Hin)).
  - intros [Hr Hall].
    pose proof (Hall c2 (or_introl eq_refl)) as Hlt.
    destruct c as [| h1 t1]; [contradiction |].
    destruct c2 as [| h2 t2]; [contradiction |].
    split; [exact Hlt | exact Hr].
Qed.

Lemma pairwise_disjoint_cons_iff : forall c s,
  pairwise_disjoint (c :: s) <->
  pairwise_disjoint s /\ (forall c' e, In c' s -> In e c -> In e c' -> False).
Proof.
  intros c s. split.
  - intro Hpd. split.
    + intros i j c1 c2 e Hi Hj H1 H2.
      assert (Heq : S i = S j) by (exact (Hpd (S i) (S j) c1 c2 e Hi Hj H1 H2)).
      lia.
    + intros c' e Hin Hc Hc'.
      apply In_nth_error in Hin as [j Hj].
      assert (Heq : 0%nat = S j) by (exact (Hpd 0%nat (S j) c c' e eq_refl Hj Hc Hc')).
      discriminate.
  - intros [Hpd Hdisj] [| i] [| j] c1 c2 e Hi Hj H1 H2; simpl in *.
    + reflexivity.
    + inversion Hi; subst. exfalso.
      apply (Hdisj c2 e); [exact (nth_error_In _ _ Hj) | exact H1 | exact H2].
    + inversion Hj; subst. exfalso.
      apply (Hdisj c1 e); [exact (nth_error_In _ _ Hi) | exact H2 | exact H1].
    + f_equal. exact (Hpd i j c1 c2 e Hi Hj H1 H2).
Qed.

Lemma wf_eq_set_tail : forall c s,
  wf_eq_set (c :: s) -> wf_eq_set s.
Proof.
  intros c s [Hfa [Hpd Hsh]].
  inversion Hfa; subst.
  apply pairwise_disjoint_cons_iff in Hpd as [Hpds _].
  split; [assumption | split; [exact Hpds | exact (strictly_sorted_heads_tail c s Hsh)]].
Qed.

Lemma wf_eq_set_in_wf : forall s c,
  wf_eq_set s -> In c s -> wf_eq_class c.
Proof.
  intros s c [Hfa _] Hin. rewrite Forall_forall in Hfa. exact (Hfa c Hin).
Qed.

Lemma wf_eq_set_disjoint_in : forall s c1 c2 e,
  wf_eq_set s ->
  In c1 s -> In c2 s ->
  In e c1 -> In e c2 ->
  c1 = c2.
Proof.
  intros s c1 c2 e [_ [Hpd _]] Hin1 Hin2 He1 He2.
  apply In_nth_error in Hin1 as [i Hi].
  apply In_nth_error in Hin2 as [j Hj].
  pose proof (Hpd i j c1 c2 e Hi Hj He1 He2) as Hij.
  subst j. congruence.
Qed.

Lemma wf_eq_set_filter : forall (f : eq_class -> bool) s,
  wf_eq_set s -> wf_eq_set (filter f s).
Proof.
  intros f s. induction s as [| c r IH]; intro Hwf; simpl.
  - split; [constructor | split; [intros [| i] ? ? ? ? H; discriminate | exact I]].
  - pose proof (wf_eq_set_tail c r Hwf) as Hwfr.
    destruct Hwf as [Hfa [Hpd Hsh]].
    inversion Hfa as [| ? ? Hwfc Hfar]; subst.
    apply pairwise_disjoint_cons_iff in Hpd as [Hpdr Hdisj].
    apply strictly_sorted_heads_cons_iff in Hsh as [Hshr Hhd].
    destruct (f c); [| exact (IH Hwfr)].
    destruct (IH Hwfr) as [Hfaf [Hpdf Hshf]].
    split; [constructor; assumption |].
    split.
    + apply pairwise_disjoint_cons_iff. split; [exact Hpdf |].
      intros c' e Hin Hc Hc'. apply filter_In in Hin as [Hin _].
      exact (Hdisj c' e Hin Hc Hc').
    + apply strictly_sorted_heads_cons_iff. split; [exact Hshf |].
      intros c' Hin. apply filter_In in Hin as [Hin _].
      exact (Hhd c' Hin).
Qed.

(** Insert a non-empty class [c] disjoint from all classes in [s] into [s]
    while preserving [strictly_sorted_heads]. *)
Fixpoint eqs_insert_disjoint (c : eq_class) (s : eq_set) : eq_set :=
  match s with
  | [] => [c]
  | c' :: rest =>
      match c, c' with
      | h :: _, h' :: _ =>
          match sym_expr_cmp h h' with
          | Lt => c :: c' :: rest
          | Eq => c :: c' :: rest
          | Gt => c' :: eqs_insert_disjoint c rest
          end
      | _, _ => c :: c' :: rest
      end
  end.

Lemma eqs_insert_disjoint_in : forall c s x,
  In x (eqs_insert_disjoint c s) <-> x = c \/ In x s.
Proof.
  intros c s. induction s as [| c' r IH]; intro x; simpl; [intuition congruence |].
  destruct c as [| h t]; [simpl; intuition congruence |].
  destruct c' as [| h' t']; [simpl; intuition congruence |].
  destruct (sym_expr_cmp h h'); simpl;
    [intuition congruence | intuition congruence | rewrite IH; tauto].
Qed.

Lemma eqs_insert_disjoint_wf : forall c s,
  wf_eq_class c ->
  wf_eq_set s ->
  (forall c' e, In c' s -> In e c -> In e c' -> False) ->
  wf_eq_set (eqs_insert_disjoint c s).
Proof.
  intros c s Hwfc. induction s as [| c' r IH]; intros Hwfs Hdisj; simpl.
  - split; [constructor; [exact Hwfc | constructor] |].
    split; [| exact I].
    apply pairwise_disjoint_cons_iff. split.
    + intros [| i] ? ? ? ? H; discriminate.
    + intros c' e [].
  - pose proof (wf_eq_set_tail c' r Hwfs) as Hwfr.
    destruct Hwfs as [Hfa [Hpd Hsh]].
    inversion Hfa as [| ? ? Hwfc' Hfar]; subst.
    apply pairwise_disjoint_cons_iff in Hpd as [Hpdr Hdisjr].
    apply strictly_sorted_heads_cons_iff in Hsh as [Hshr Hhd].
    destruct c as [| h t]; [destruct Hwfc as [_ Hlen]; simpl in Hlen; lia |].
    destruct c' as [| h' t']; [destruct Hwfc' as [_ Hlen]; simpl in Hlen; lia |].
    destruct (sym_expr_cmp h h') eqn:E.
    + apply sym_expr_cmp_eq in E. subst h'. exfalso.
      exact (Hdisj (h :: t') h (or_introl eq_refl) (or_introl eq_refl) (or_introl eq_refl)).
    + split; [constructor; [exact Hwfc | constructor; assumption] |].
      split.
      * apply pairwise_disjoint_cons_iff. split.
        -- apply pairwise_disjoint_cons_iff. split; assumption.
        -- exact Hdisj.
      * apply strictly_sorted_heads_cons_iff. split.
        -- apply strictly_sorted_heads_cons_iff. split; assumption.
        -- intros c'' [Heq | Hin]; [subst; exact E |].
           exact (class_hd_lt_trans (h :: t) (h' :: t') c'' E (Hhd c'' Hin)).
    + assert (Hdisj_sub : forall c'' e, In c'' r -> In e (h :: t) -> In e c'' -> False).
      { intros c'' e Hin. exact (Hdisj c'' e (or_intror Hin)). }
      destruct (IH Hwfr Hdisj_sub) as [Hfa' [Hpd' Hsh']].
      split; [constructor; assumption |].
      split.
      * apply pairwise_disjoint_cons_iff. split; [exact Hpd' |].
        intros c'' e Hin Hc' Hc''. apply eqs_insert_disjoint_in in Hin.
        destruct Hin as [Heq | Hin].
        -- subst c''. exact (Hdisj (h' :: t') e (or_introl eq_refl) Hc'' Hc').
        -- exact (Hdisjr c'' e Hin Hc' Hc'').
      * apply strictly_sorted_heads_cons_iff. split; [exact Hsh' |].
        intros c'' Hin. apply eqs_insert_disjoint_in in Hin.
        destruct Hin as [Heq | Hin].
        -- subst c''. apply sym_expr_cmp_gt_lt. exact E.
        -- exact (Hhd c'' Hin).
Qed.

(** Add a well-formed class [c] to a well-formed partition [s], transitively
    merging all overlapping classes in [s] with [c]. *)
Definition eqs_add_class (c : eq_class) (s : eq_set) : eq_set :=
  let overlapping := filter (fun c' => eq_intersects c c') s in
  let disjoint := filter (fun c' => negb (eq_intersects c c')) s in
  let merged := fold_left eq_union overlapping c in
  eqs_insert_disjoint merged disjoint.

Lemma fold_left_eq_union_in : forall l acc e,
  In e (fold_left eq_union l acc) <-> In e acc \/ exists c', In c' l /\ In e c'.
Proof.
  induction l as [| c r IH]; intros acc e; simpl.
  - split; [intro H; left; exact H | intros [H | [c' [[] _]]]; exact H].
  - rewrite IH, eq_union_in. split.
    + intros [[Hacc | Hc] | [c' [Hr He]]].
      * left. exact Hacc.
      * right. exists c. split; [left; reflexivity | exact Hc].
      * right. exists c'. split; [right; exact Hr | exact He].
    + intros [Hacc | [c' [[Heq | Hr] He]]].
      * left. left. exact Hacc.
      * subst c'. left. right. exact He.
      * right. exists c'. split; assumption.
Qed.

Lemma fold_left_eq_union_wf : forall l acc,
  wf_eq_class acc ->
  Forall wf_eq_class l ->
  wf_eq_class (fold_left eq_union l acc).
Proof.
  induction l as [| c r IH]; intros acc Hacc Hfa; simpl; [exact Hacc |].
  inversion Hfa; subst.
  exact (IH (eq_union acc c) (eq_union_wf acc c Hacc H1) H2).
Qed.

Lemma fold_left_eq_union_sound : forall l acc st,
  strictly_sorted_exprs acc ->
  Forall (fun c' => strictly_sorted_exprs c' /\ eq_intersects acc c' = true /\ gamma_eq_class c' st) l ->
  gamma_eq_class acc st ->
  gamma_eq_class (fold_left eq_union l acc) st.
Proof.
  induction l as [| c r IH]; intros acc st Hs Hfa Hgam; simpl; [exact Hgam |].
  inversion Hfa as [| ? ? [Hsc [Hint Hgamc]] Hfar]; subst.
  apply IH.
  - exact (eq_union_sorted acc c Hs Hsc).
  - eapply Forall_impl; [| exact Hfar].
    intros c' [Hsc' [Hint' Hgam']].
    split; [exact Hsc' | split; [| exact Hgam']].
    apply (eq_intersects_iff (eq_union acc c) c' (eq_union_sorted acc c Hs Hsc) Hsc').
    apply (eq_intersects_iff acc c' Hs Hsc') in Hint'.
    destruct Hint' as [e [He1 He2]].
    exists e. split; [apply eq_union_in; left; exact He1 | exact He2].
  - apply eq_union_sound; [exact Hgam | exact Hgamc |].
    apply (eq_intersects_iff acc c Hs Hsc). exact Hint.
Qed.

Lemma eqs_add_class_wf : forall c s,
  wf_eq_class c -> wf_eq_set s -> wf_eq_set (eqs_add_class c s).
Proof.
  intros c s Hwfc Hwfs. unfold eqs_add_class.
  set (ov := filter (fun c' => eq_intersects c c') s).
  set (dj := filter (fun c' => negb (eq_intersects c c')) s).
  assert (Hwf_ov : Forall wf_eq_class ov).
  { apply Forall_forall. intros c' Hin. apply filter_In in Hin as [Hin _].
    exact (wf_eq_set_in_wf s c' Hwfs Hin). }
  assert (Hwf_m : wf_eq_class (fold_left eq_union ov c))
    by exact (fold_left_eq_union_wf ov c Hwfc Hwf_ov).
  apply eqs_insert_disjoint_wf; [exact Hwf_m | exact (wf_eq_set_filter _ s Hwfs) |].
  intros c' e Hin Hm Hc'.
  apply filter_In in Hin as [Hins Hnint].
  apply negb_true_iff in Hnint.
  pose proof (wf_eq_set_in_wf s c' Hwfs Hins) as Hwfc'.
  apply fold_left_eq_union_in in Hm.
  destruct Hm as [Hc | [c0 [Hov Hc0]]].
  - rewrite (eq_intersects_false_iff c c' (proj1 Hwfc) (proj1 Hwfc')) in Hnint.
    exact (Hnint e Hc Hc').
  - apply filter_In in Hov as [Hc0s Hint0].
    assert (Heq : c0 = c') by exact (wf_eq_set_disjoint_in s c0 c' e Hwfs Hc0s Hins Hc0 Hc').
    subst c0. congruence.
Qed.

Lemma eqs_add_class_sound : forall c s st,
  wf_eq_class c ->
  wf_eq_set s ->
  gamma_eq_class c st ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_add_class c s) st.
Proof.
  intros c s st Hwfc Hwfs Hgc Hgs. unfold eqs_add_class.
  apply Forall_forall. intros c' Hin.
  apply eqs_insert_disjoint_in in Hin. destruct Hin as [Heq | Hin].
  - subst c'. apply fold_left_eq_union_sound; [exact (proj1 Hwfc) | | exact Hgc].
    apply Forall_forall. intros c0 H0. apply filter_In in H0 as [H0s Hint0].
    pose proof (wf_eq_set_in_wf s c0 Hwfs H0s) as Hwfc0.
    unfold gamma_eq_set in Hgs. rewrite Forall_forall in Hgs.
    split; [exact (proj1 Hwfc0) | split; [exact Hint0 | exact (Hgs c0 H0s)]].
  - apply filter_In in Hin as [Hins _].
    unfold gamma_eq_set in Hgs. rewrite Forall_forall in Hgs. exact (Hgs c' Hins).
Qed.

(** ========================================================================= *)
(** Section 4: [Equality.Set] operations on [eq_set]                          *)
(** ========================================================================= *)

Definition eqs_empty : eq_set := [].

Definition eqs_is_empty (s : eq_set) : bool :=
  match s with
  | [] => true
  | _ => false
  end.

Fixpoint eqs_find (e : sym_expr) (s : eq_set) : option eq_class :=
  match s with
  | [] => None
  | c :: rest => if eq_mem e c then Some c else eqs_find e rest
  end.

Definition eqs_contains (e : sym_expr) (s : eq_set) : bool :=
  match eqs_find e s with
  | Some _ => true
  | None => false
  end.

Definition eqs_mem (target : eq_class) (s : eq_set) : bool :=
  existsb (fun c => eq_subset target c) s.

Definition eqs_unite (e1 e2 : sym_expr) (s : eq_set) : eq_set :=
  match eq_pair e1 e2 with
  | Trivial => s
  | NonTrivial c => eqs_add_class c s
  end.

Fixpoint eqs_union (s1 s2 : eq_set) : eq_set :=
  match s1 with
  | [] => s2
  | c :: rest => eqs_union rest (eqs_add_class c s2)
  end.

Fixpoint eqs_inter_class (c1 : eq_class) (s2 acc : eq_set) : eq_set :=
  match s2 with
  | [] => acc
  | c2 :: r2 =>
      let acc' :=
        match eq_inter c1 c2 with
        | Trivial => acc
        | NonTrivial c => eqs_insert_disjoint c acc
        end in
      eqs_inter_class c1 r2 acc'
  end.

Fixpoint eqs_inter_aux (s1 s2 acc : eq_set) : eq_set :=
  match s1 with
  | [] => acc
  | c1 :: r1 => eqs_inter_aux r1 s2 (eqs_inter_class c1 s2 acc)
  end.

Definition eqs_inter (s1 s2 : eq_set) : eq_set :=
  eqs_inter_aux s1 s2 [].

Definition eqs_subset (s1 s2 : eq_set) : bool :=
  forallb (fun c1 => eqs_mem c1 s2) s1.

Fixpoint eqs_equal (s1 s2 : eq_set) : bool :=
  match s1, s2 with
  | [], [] => true
  | c1 :: r1, c2 :: r2 => eq_equal c1 c2 && eqs_equal r1 r2
  | _, _ => false
  end.

Fixpoint eqs_remove_expr (e : sym_expr) (s : eq_set) : eq_set :=
  match s with
  | [] => []
  | c :: rest =>
      if eq_mem e c then
        match eq_remove e c with
        | Trivial => rest
        | NonTrivial c' => eqs_insert_disjoint c' rest
        end
      else c :: eqs_remove_expr e rest
  end.

Fixpoint eqs_filter_exprs (p : sym_expr -> bool) (s : eq_set) : eq_set :=
  match s with
  | [] => []
  | c :: rest =>
      match eq_filter p c with
      | Trivial => eqs_filter_exprs p rest
      | NonTrivial c' => eqs_insert_disjoint c' (eqs_filter_exprs p rest)
      end
  end.

Definition eqs_kill_zone (dm : dep_map) (z : zone) (s : eq_set) : eq_set :=
  eqs_filter_exprs (fun e => negb (z_intersects (expr_deps dm e) z)) s.

Definition eqs_cardinal (s : eq_set) : nat := length s.

(** ========================================================================= *)
(** Section 5: Specifications, well-formedness, and soundness for [eq_set]    *)
(** ========================================================================= *)

(** --- [eqs_empty] & [eqs_is_empty] --- *)

Theorem eqs_empty_wf : wf_eq_set eqs_empty.
Proof.
  split; [constructor | split; [intros [| i] ? ? ? ? H; discriminate | exact I]].
Qed.

Theorem eqs_empty_sound : forall st, gamma_eq_set eqs_empty st.
Proof.
  intro st. constructor.
Qed.

Theorem eqs_is_empty_iff : forall s,
  eqs_is_empty s = true <-> s = eqs_empty.
Proof.
  intros [| c r]; simpl; split; intro H; try reflexivity; discriminate.
Qed.

(** --- [eqs_find] & [eqs_contains] --- *)

Theorem eqs_find_some : forall e s c,
  wf_eq_set s ->
  (eqs_find e s = Some c <-> In c s /\ In e c).
Proof.
  intros e s. induction s as [| c0 r IH]; intros c Hwfs; simpl.
  - split; [discriminate | intros [[] _]].
  - pose proof (wf_eq_set_tail c0 r Hwfs) as Hwfr.
    pose proof (wf_eq_set_in_wf (c0 :: r) c0 Hwfs (or_introl eq_refl)) as Hwfc0.
    destruct (eq_mem e c0) eqn:Em.
    + apply (eq_mem_iff e c0 (proj1 Hwfc0)) in Em. split.
      * intro H. inversion H; subst. split; [left; reflexivity | exact Em].
      * intros [[Heq | Hin] Hec].
        -- subst. reflexivity.
        -- assert (Heq : c0 = c)
             by exact (wf_eq_set_disjoint_in (c0 :: r) c0 c e Hwfs
                         (or_introl eq_refl) (or_intror Hin) Em Hec).
           subst. reflexivity.
    + rewrite IH by exact Hwfr. split.
      * intros [Hin Hec]. split; [right; exact Hin | exact Hec].
      * intros [[Heq | Hin] Hec]; [| split; assumption].
        subst c0. apply (eq_mem_iff e c (proj1 Hwfc0)) in Hec. congruence.
Qed.

Theorem eqs_find_none : forall e s,
  wf_eq_set s ->
  (eqs_find e s = None <-> forall c, In c s -> ~ In e c).
Proof.
  intros e s Hwfs. destruct (eqs_find e s) as [c |] eqn:Ef.
  - apply (eqs_find_some e s c Hwfs) in Ef as [Hin Hec].
    split; [discriminate |].
    intro Hall. exfalso. exact (Hall c Hin Hec).
  - split; [| intros _; reflexivity].
    intros _ c Hin Hec.
    assert (Hs : eqs_find e s = Some c)
      by (apply (eqs_find_some e s c Hwfs); split; assumption).
    congruence.
Qed.

Theorem eqs_contains_iff : forall e s,
  wf_eq_set s ->
  (eqs_contains e s = true <-> exists c, In c s /\ In e c).
Proof.
  intros e s Hwfs. unfold eqs_contains.
  destruct (eqs_find e s) as [c |] eqn:Ef.
  - apply (eqs_find_some e s c Hwfs) in Ef.
    split; [intros _; exists c; exact Ef | intros _; reflexivity].
  - rewrite (eqs_find_none e s Hwfs) in Ef.
    split; [discriminate | intros [c [Hin Hec]]; exfalso; exact (Ef c Hin Hec)].
Qed.

(** --- [eqs_mem], [eqs_subset], [eqs_equal] --- *)

Theorem eqs_mem_iff : forall target s,
  eqs_mem target s = true <-> exists c, In c s /\ eq_subset target c = true.
Proof.
  intros target s. unfold eqs_mem. apply existsb_exists.
Qed.

Theorem eqs_subset_iff : forall s1 s2,
  eqs_subset s1 s2 = true <->
  forall c1, In c1 s1 -> exists c2, In c2 s2 /\ eq_subset c1 c2 = true.
Proof.
  intros s1 s2. unfold eqs_subset. rewrite forallb_forall.
  split; intros H c1 Hin; apply eqs_mem_iff; exact (H c1 Hin).
Qed.

Theorem eqs_subset_sound : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  eqs_subset s1 s2 = true ->
  gamma_eq_set s2 st ->
  gamma_eq_set s1 st.
Proof.
  intros s1 s2 st Hwf1 Hwf2 Hsub Hgam2.
  rewrite eqs_subset_iff in Hsub.
  apply Forall_forall. intros c1 Hc1.
  destruct (Hsub c1 Hc1) as [c2 [Hc2 Hc12]].
  pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
  pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
  unfold gamma_eq_set in Hgam2. rewrite Forall_forall in Hgam2.
  exact (eq_subset_sound c1 c2 st (proj1 Hwfc1) (proj1 Hwfc2) Hc12 (Hgam2 c2 Hc2)).
Qed.

Theorem eqs_subset_refl : forall s,
  wf_eq_set s -> eqs_subset s s = true.
Proof.
  intros s Hwfs. apply eqs_subset_iff. intros c Hc.
  pose proof (wf_eq_set_in_wf s c Hwfs Hc) as Hwfc.
  exists c. split; [exact Hc | exact (eq_subset_refl c (proj1 Hwfc))].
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
  rewrite eqs_subset_iff in H12. rewrite eqs_subset_iff in H23.
  apply eqs_subset_iff. intros c1 Hc1.
  destruct (H12 c1 Hc1) as [c2 [Hc2 Hsub12]].
  destruct (H23 c2 Hc2) as [c3 [Hc3 Hsub23]].
  pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
  pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
  pose proof (wf_eq_set_in_wf s3 c3 Hwf3 Hc3) as Hwfc3.
  exists c3. split; [exact Hc3 |].
  exact (eq_subset_trans c1 c2 c3 (proj1 Hwfc1) (proj1 Hwfc2) (proj1 Hwfc3) Hsub12 Hsub23).
Qed.

Theorem eqs_equal_eq : forall s1 s2,
  eqs_equal s1 s2 = true <-> s1 = s2.
Proof.
  induction s1 as [| c1 r1 IH]; intros [| c2 r2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H as [Hc Hr].
    apply eq_equal_eq in Hc. apply IH in Hr. congruence.
  - inversion H; subst. apply andb_true_iff. split.
    + apply eq_equal_eq. reflexivity.
    + apply IH. reflexivity.
Qed.

Lemma wf_eq_set_ext : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (forall c, In c s1 <-> In c s2) ->
  s1 = s2.
Proof.
  induction s1 as [| c1 r1 IH]; intros [| c2 r2] Hwf1 Hwf2 Hiff.
  - reflexivity.
  - exfalso. destruct (proj2 (Hiff c2) (or_introl eq_refl)).
  - exfalso. destruct (proj1 (Hiff c1) (or_introl eq_refl)).
  - assert (Hc : c1 = c2).
    { pose proof (proj1 (Hiff c1) (or_introl eq_refl)) as H1.
      pose proof (proj2 (Hiff c2) (or_introl eq_refl)) as H2.
      simpl in H1, H2.
      destruct H1 as [H1 | H1]; [symmetry; exact H1 |].
      destruct H2 as [H2 | H2]; [exact H2 |].
      exfalso.
      destruct Hwf1 as [_ [_ Hsh1]]. destruct Hwf2 as [_ [_ Hsh2]].
      pose proof (strictly_sorted_heads_hd_lt c1 r1 c2 Hsh1 H2) as Hlt1.
      pose proof (strictly_sorted_heads_hd_lt c2 r2 c1 Hsh2 H1) as Hlt2.
      destruct c1 as [| h1 t1]; [contradiction |].
      destruct c2 as [| h2 t2]; [contradiction |].
      exact (sym_expr_lt_asym h1 h2 Hlt1 Hlt2). }
    subst c2. f_equal.
    apply IH; [exact (wf_eq_set_tail c1 r1 Hwf1)
              | exact (wf_eq_set_tail c1 r2 Hwf2) |].
    intro c. split; intro Hc.
    + destruct (proj1 (Hiff c) (or_intror Hc)) as [Heq | Hr2]; [| exact Hr2].
      subst c. exfalso.
      destruct Hwf1 as [Hfa1 [Hpd1 _]].
      inversion Hfa1 as [| ? ? Hwfc1 _]; subst.
      destruct (eq_choose_some c1 Hwfc1) as [e [_ He]].
      apply pairwise_disjoint_cons_iff in Hpd1 as [_ Hdisj1].
      exact (Hdisj1 c1 e Hc He He).
    + destruct (proj2 (Hiff c) (or_intror Hc)) as [Heq | Hr1]; [| exact Hr1].
      subst c. exfalso.
      destruct Hwf2 as [Hfa2 [Hpd2 _]].
      inversion Hfa2 as [| ? ? Hwfc1 _]; subst.
      destruct (eq_choose_some c1 Hwfc1) as [e [_ He]].
      apply pairwise_disjoint_cons_iff in Hpd2 as [_ Hdisj2].
      exact (Hdisj2 c1 e Hc He He).
Qed.

Theorem eqs_subset_antisym : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  eqs_subset s1 s2 = true ->
  eqs_subset s2 s1 = true ->
  s1 = s2.
Proof.
  intros s1 s2 Hwf1 Hwf2 H12 H21.
  rewrite eqs_subset_iff in H12. rewrite eqs_subset_iff in H21.
  apply wf_eq_set_ext; [exact Hwf1 | exact Hwf2 |].
  intro c. split; intro Hc.
  - destruct (H12 c Hc) as [c2 [Hc2 Hsub1]].
    destruct (H21 c2 Hc2) as [c1' [Hc1' Hsub2]].
    pose proof (wf_eq_set_in_wf s1 c Hwf1 Hc) as Hwfc.
    pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
    pose proof (wf_eq_set_in_wf s1 c1' Hwf1 Hc1') as Hwfc1'.
    rewrite (eq_subset_iff c c2 (proj1 Hwfc) (proj1 Hwfc2)) in Hsub1.
    rewrite (eq_subset_iff c2 c1' (proj1 Hwfc2) (proj1 Hwfc1')) in Hsub2.
    destruct (eq_choose_some c Hwfc) as [e [_ He]].
    assert (Heq1 : c = c1')
      by exact (wf_eq_set_disjoint_in s1 c c1' e Hwf1 Hc Hc1' He (Hsub2 e (Hsub1 e He))).
    subst c1'.
    assert (Heq2 : c = c2).
    { apply strictly_sorted_ext; [exact (proj1 Hwfc) | exact (proj1 Hwfc2) |].
      intro x. split; [exact (Hsub1 x) | exact (Hsub2 x)]. }
    subst c2. exact Hc2.
  - destruct (H21 c Hc) as [c1 [Hc1 Hsub1]].
    destruct (H12 c1 Hc1) as [c2' [Hc2' Hsub2]].
    pose proof (wf_eq_set_in_wf s2 c Hwf2 Hc) as Hwfc.
    pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
    pose proof (wf_eq_set_in_wf s2 c2' Hwf2 Hc2') as Hwfc2'.
    rewrite (eq_subset_iff c c1 (proj1 Hwfc) (proj1 Hwfc1)) in Hsub1.
    rewrite (eq_subset_iff c1 c2' (proj1 Hwfc1) (proj1 Hwfc2')) in Hsub2.
    destruct (eq_choose_some c Hwfc) as [e [_ He]].
    assert (Heq1 : c = c2')
      by exact (wf_eq_set_disjoint_in s2 c c2' e Hwf2 Hc Hc2' He (Hsub2 e (Hsub1 e He))).
    subst c2'.
    assert (Heq2 : c = c1).
    { apply strictly_sorted_ext; [exact (proj1 Hwfc) | exact (proj1 Hwfc1) |].
      intro x. split; [exact (Hsub1 x) | exact (Hsub2 x)]. }
    subst c1. exact Hc1.
Qed.

Theorem eqs_equal_iff : forall s1 s2,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  (eqs_equal s1 s2 = true <-> eqs_subset s1 s2 = true /\ eqs_subset s2 s1 = true).
Proof.
  intros s1 s2 Hwf1 Hwf2. rewrite eqs_equal_eq. split.
  - intro H. subst. split; exact (eqs_subset_refl s2 Hwf2).
  - intros [H12 H21]. exact (eqs_subset_antisym s1 s2 Hwf1 Hwf2 H12 H21).
Qed.

(** --- [eqs_unite] --- *)

Theorem eqs_unite_wf : forall e1 e2 s,
  wf_eq_set s -> wf_eq_set (eqs_unite e1 e2 s).
Proof.
  intros e1 e2 s Hwfs. unfold eqs_unite.
  destruct (eq_pair e1 e2) as [| c] eqn:Ep; [exact Hwfs |].
  exact (eqs_add_class_wf c s (eq_pair_wf e1 e2 c Ep) Hwfs).
Qed.

Theorem eqs_unite_sound : forall e1 e2 s st,
  wf_eq_set s ->
  eval_sym_expr st e1 = eval_sym_expr st e2 ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_unite e1 e2 s) st.
Proof.
  intros e1 e2 s st Hwfs Heval Hgs. unfold eqs_unite.
  destruct (eq_pair e1 e2) as [| c] eqn:Ep; [exact Hgs |].
  exact (eqs_add_class_sound c s st
           (eq_pair_wf e1 e2 c Ep) Hwfs (eq_pair_sound e1 e2 c st Ep Heval) Hgs).
Qed.

(** --- [eqs_union] (abstract [narrow]) --- *)

Lemma eqs_add_class_sup_s : forall c s,
  wf_eq_class c ->
  wf_eq_set s ->
  eqs_subset s (eqs_add_class c s) = true.
Proof.
  intros c s Hwfc Hwfs. apply eqs_subset_iff. intros c' Hc'.
  unfold eqs_add_class.
  set (ov := filter (fun c0 => eq_intersects c c0) s).
  set (dj := filter (fun c0 => negb (eq_intersects c c0)) s).
  set (merged := fold_left eq_union ov c).
  pose proof (wf_eq_set_in_wf s c' Hwfs Hc') as Hwfc'.
  destruct (eq_intersects c c') eqn:Eint.
  - exists merged. split.
    + apply eqs_insert_disjoint_in. left. reflexivity.
    + assert (Hwf_ov : Forall wf_eq_class ov).
      { apply Forall_forall. intros c0 H0. apply filter_In in H0 as [H0 _].
        exact (wf_eq_set_in_wf s c0 Hwfs H0). }
      pose proof (fold_left_eq_union_wf ov c Hwfc Hwf_ov) as Hwfm.
      apply (eq_subset_iff c' merged (proj1 Hwfc') (proj1 Hwfm)).
      intros e He. apply fold_left_eq_union_in. right.
      exists c'. split; [apply filter_In; split; assumption | exact He].
  - exists c'. split.
    + apply eqs_insert_disjoint_in. right.
      apply filter_In. split; [exact Hc' | rewrite Eint; reflexivity].
    + exact (eq_subset_refl c' (proj1 Hwfc')).
Qed.

Lemma eqs_add_class_mem_c : forall c s,
  wf_eq_class c ->
  wf_eq_set s ->
  eqs_mem c (eqs_add_class c s) = true.
Proof.
  intros c s Hwfc Hwfs. apply eqs_mem_iff.
  unfold eqs_add_class.
  set (ov := filter (fun c0 => eq_intersects c c0) s).
  set (merged := fold_left eq_union ov c).
  assert (Hwf_ov : Forall wf_eq_class ov).
  { apply Forall_forall. intros c0 H0. apply filter_In in H0 as [H0 _].
    exact (wf_eq_set_in_wf s c0 Hwfs H0). }
  pose proof (fold_left_eq_union_wf ov c Hwfc Hwf_ov) as Hwfm.
  exists merged. split.
  - apply eqs_insert_disjoint_in. left. reflexivity.
  - apply (eq_subset_iff c merged (proj1 Hwfc) (proj1 Hwfm)).
    intros e He. apply fold_left_eq_union_in. left. exact He.
Qed.

Theorem eqs_union_wf : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (eqs_union s1 s2).
Proof.
  induction s1 as [| c r IH]; intros s2 Hwf1 Hwf2; simpl; [exact Hwf2 |].
  pose proof (wf_eq_set_in_wf (c :: r) c Hwf1 (or_introl eq_refl)) as Hwfc.
  exact (IH (eqs_add_class c s2) (wf_eq_set_tail c r Hwf1) (eqs_add_class_wf c s2 Hwfc Hwf2)).
Qed.

Theorem eqs_union_sound : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set s2 st ->
  gamma_eq_set (eqs_union s1 s2) st.
Proof.
  induction s1 as [| c r IH]; intros s2 st Hwf1 Hwf2 Hg1 Hg2; simpl; [exact Hg2 |].
  inversion Hg1 as [| ? ? Hgc Hgr]; subst.
  pose proof (wf_eq_set_in_wf (c :: r) c Hwf1 (or_introl eq_refl)) as Hwfc.
  exact (IH (eqs_add_class c s2) st
           (wf_eq_set_tail c r Hwf1)
           (eqs_add_class_wf c s2 Hwfc Hwf2)
           Hgr
           (eqs_add_class_sound c s2 st Hwfc Hwf2 Hgc Hg2)).
Qed.

Theorem eqs_union_sup_r : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset s2 (eqs_union s1 s2) = true.
Proof.
  induction s1 as [| c r IH]; intros s2 Hwf1 Hwf2; simpl; [exact (eqs_subset_refl s2 Hwf2) |].
  pose proof (wf_eq_set_in_wf (c :: r) c Hwf1 (or_introl eq_refl)) as Hwfc.
  pose proof (wf_eq_set_tail c r Hwf1) as Hwfr.
  pose proof (eqs_add_class_wf c s2 Hwfc Hwf2) as Hwfa.
  exact (eqs_subset_trans s2 (eqs_add_class c s2) (eqs_union r (eqs_add_class c s2))
           Hwf2 Hwfa (eqs_union_wf r _ Hwfr Hwfa)
           (eqs_add_class_sup_s c s2 Hwfc Hwf2)
           (IH (eqs_add_class c s2) Hwfr Hwfa)).
Qed.

Theorem eqs_union_sup_l : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset s1 (eqs_union s1 s2) = true.
Proof.
  induction s1 as [| c r IH]; intros s2 Hwf1 Hwf2; cbn [eqs_union]; [reflexivity |].
  pose proof (wf_eq_set_in_wf (c :: r) c Hwf1 (or_introl eq_refl)) as Hwfc.
  pose proof (wf_eq_set_tail c r Hwf1) as Hwfr.
  pose proof (eqs_add_class_wf c s2 Hwfc Hwf2) as Hwfa.
  pose proof (eqs_union_wf r (eqs_add_class c s2) Hwfr Hwfa) as Hwfu.
  apply eqs_subset_iff. intros c1 [Heq | Hin].
  - subst c1.
    pose proof (eqs_add_class_mem_c c s2 Hwfc Hwf2) as Hmem.
    apply eqs_mem_iff in Hmem as [c_mid [Hmid Hsub1]].
    pose proof (eqs_union_sup_r r (eqs_add_class c s2) Hwfr Hwfa) as Hsup.
    rewrite eqs_subset_iff in Hsup.
    destruct (Hsup c_mid Hmid) as [c_fin [Hfin Hsub2]].
    pose proof (wf_eq_set_in_wf _ c_mid Hwfa Hmid) as Hwfmid.
    pose proof (wf_eq_set_in_wf _ c_fin Hwfu Hfin) as Hwffin.
    exists c_fin. split; [exact Hfin |].
    exact (eq_subset_trans c c_mid c_fin (proj1 Hwfc) (proj1 Hwfmid) (proj1 Hwffin) Hsub1 Hsub2).
  - pose proof (IH (eqs_add_class c s2) Hwfr Hwfa) as Hih.
    rewrite eqs_subset_iff in Hih. exact (Hih c1 Hin).
Qed.

(** --- [eqs_inter] (abstract [join]) --- *)

Lemma eqs_inter_class_in : forall c1 s2 acc c,
  In c (eqs_inter_class c1 s2 acc) <->
  In c acc \/ (exists c2, In c2 s2 /\ eq_inter c1 c2 = NonTrivial c).
Proof.
  intros c1 s2. induction s2 as [| c2 r2 IH]; intros acc c; simpl.
  - split; [intro H; left; exact H | intros [H | [c2 [[] _]]]; exact H].
  - destruct (eq_inter c1 c2) as [| ci] eqn:Eint.
    + rewrite IH. split.
      * intros [Hacc | [c2' [Hr2 He]]].
        -- left. exact Hacc.
        -- right. exists c2'. split; [right; exact Hr2 | exact He].
      * intros [Hacc | [c2' [[Heq | Hr2] He]]].
        -- left. exact Hacc.
        -- subst c2'. congruence.
        -- right. exists c2'. split; assumption.
    + rewrite IH, eqs_insert_disjoint_in. split.
      * intros [[Heq | Hacc] | [c2' [Hr2 He]]].
        -- subst c. right. exists c2. split; [left; reflexivity | exact Eint].
        -- left. exact Hacc.
        -- right. exists c2'. split; [right; exact Hr2 | exact He].
      * intros [Hacc | [c2' [[Heq | Hr2] He]]].
        -- left. right. exact Hacc.
        -- subst c2'. rewrite Eint in He. inversion He; subst. left. left. reflexivity.
        -- right. exists c2'. split; assumption.
Qed.

Lemma eqs_inter_aux_in : forall s1 s2 acc c,
  In c (eqs_inter_aux s1 s2 acc) <->
  In c acc \/ (exists c1 c2, In c1 s1 /\ In c2 s2 /\ eq_inter c1 c2 = NonTrivial c).
Proof.
  induction s1 as [| c1 r1 IH]; intros s2 acc c; simpl.
  - split; [intro H; left; exact H | intros [H | [c1 [c2 [[] _]]]]; exact H].
  - rewrite IH, eqs_inter_class_in. split.
    + intros [[Hacc | [c2 [Hc2 He]]] | [c1' [c2 [Hr1 [Hc2 He]]]]].
      * left. exact Hacc.
      * right. exists c1, c2. split; [left; reflexivity | split; assumption].
      * right. exists c1', c2. split; [right; exact Hr1 | split; assumption].
    + intros [Hacc | [c1' [c2 [[Heq | Hr1] [Hc2 He]]]]].
      * left. left. exact Hacc.
      * subst c1'. left. right. exists c2. split; assumption.
      * right. exists c1', c2. split; [exact Hr1 | split; assumption].
Qed.

Theorem eqs_inter_in : forall s1 s2 c,
  In c (eqs_inter s1 s2) <->
  exists c1 c2, In c1 s1 /\ In c2 s2 /\ eq_inter c1 c2 = NonTrivial c.
Proof.
  intros s1 s2 c. unfold eqs_inter. rewrite eqs_inter_aux_in. simpl. tauto.
Qed.

Lemma eqs_inter_class_wf : forall c1 s2 acc,
  wf_eq_class c1 ->
  wf_eq_set s2 ->
  wf_eq_set acc ->
  (forall ca c2 e, In ca acc -> In c2 s2 -> In e ca -> In e c1 -> In e c2 -> False) ->
  wf_eq_set (eqs_inter_class c1 s2 acc).
Proof.
  intros c1 s2. induction s2 as [| c2 r2 IH]; intros acc Hwfc1 Hwfs2 Hwfacc Hdisj; simpl.
  - exact Hwfacc.
  - pose proof (wf_eq_set_in_wf (c2 :: r2) c2 Hwfs2 (or_introl eq_refl)) as Hwfc2.
    pose proof (wf_eq_set_tail c2 r2 Hwfs2) as Hwfr2.
    destruct (eq_inter c1 c2) as [| ci] eqn:Eint.
    + apply IH; [exact Hwfc1 | exact Hwfr2 | exact Hwfacc |].
      intros ca c2' e Ha Hr2. exact (Hdisj ca c2' e Ha (or_intror Hr2)).
    + pose proof (eq_inter_wf c1 c2 ci (proj1 Hwfc1) (proj1 Hwfc2) Eint) as Hwfci.
      assert (Hwfacc' : wf_eq_set (eqs_insert_disjoint ci acc)).
      { apply eqs_insert_disjoint_wf; [exact Hwfci | exact Hwfacc |].
        intros ca e Ha Hei Hea.
        apply (eq_inter_in c1 c2 ci e (proj1 Hwfc1) (proj1 Hwfc2) Eint) in Hei as [He1 He2].
        exact (Hdisj ca c2 e Ha (or_introl eq_refl) Hea He1 He2). }
      apply IH; [exact Hwfc1 | exact Hwfr2 | exact Hwfacc' |].
      intros ca c2' e Ha Hr2 Hea He1 He2'.
      apply eqs_insert_disjoint_in in Ha. destruct Ha as [Heq | Ha].
      * subst ca.
        apply (eq_inter_in c1 c2 ci e (proj1 Hwfc1) (proj1 Hwfc2) Eint) in Hea as [_ He2].
        destruct Hwfs2 as [_ [Hpd2 _]].
        apply pairwise_disjoint_cons_iff in Hpd2 as [_ Hdisj2].
        exact (Hdisj2 c2' e Hr2 He2 He2').
      * exact (Hdisj ca c2' e Ha (or_intror Hr2) Hea He1 He2').
Qed.

Lemma eqs_inter_aux_wf : forall s1 s2 acc,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  wf_eq_set acc ->
  (forall ca c1 e, In ca acc -> In c1 s1 -> In e ca -> In e c1 -> False) ->
  wf_eq_set (eqs_inter_aux s1 s2 acc).
Proof.
  induction s1 as [| c1 r1 IH]; intros s2 acc Hwfs1 Hwfs2 Hwfacc Hdisj; simpl.
  - exact Hwfacc.
  - pose proof (wf_eq_set_in_wf (c1 :: r1) c1 Hwfs1 (or_introl eq_refl)) as Hwfc1.
    pose proof (wf_eq_set_tail c1 r1 Hwfs1) as Hwfr1.
    assert (Hwfacc' : wf_eq_set (eqs_inter_class c1 s2 acc)).
    { apply eqs_inter_class_wf; [exact Hwfc1 | exact Hwfs2 | exact Hwfacc |].
      intros ca c2 e Ha _ Hea He1 _.
      exact (Hdisj ca c1 e Ha (or_introl eq_refl) Hea He1). }
    apply IH; [exact Hwfr1 | exact Hwfs2 | exact Hwfacc' |].
    intros ca c1' e Ha Hr1 Hea He1'.
    apply eqs_inter_class_in in Ha. destruct Ha as [Ha | [c2 [Hc2 Eint]]].
    + exact (Hdisj ca c1' e Ha (or_intror Hr1) Hea He1').
    + pose proof (wf_eq_set_in_wf s2 c2 Hwfs2 Hc2) as Hwfc2.
      apply (eq_inter_in c1 c2 ca e (proj1 Hwfc1) (proj1 Hwfc2) Eint) in Hea as [He1 _].
      destruct Hwfs1 as [_ [Hpd1 _]].
      apply pairwise_disjoint_cons_iff in Hpd1 as [_ Hdisj1].
      exact (Hdisj1 c1' e Hr1 He1 He1').
Qed.

Theorem eqs_inter_wf : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> wf_eq_set (eqs_inter s1 s2).
Proof.
  intros s1 s2 Hwf1 Hwf2. unfold eqs_inter.
  apply eqs_inter_aux_wf; [exact Hwf1 | exact Hwf2 | exact eqs_empty_wf |].
  intros ca c1 e [].
Qed.

Theorem eqs_inter_sound_l : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set (eqs_inter s1 s2) st.
Proof.
  intros s1 s2 st Hwf1 Hwf2 Hg1.
  apply Forall_forall. intros c Hc.
  apply eqs_inter_in in Hc as [c1 [c2 [Hc1 [Hc2 Eint]]]].
  pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
  pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
  unfold gamma_eq_set in Hg1. rewrite Forall_forall in Hg1.
  exact (eq_inter_sound_l c1 c2 c st (proj1 Hwfc1) (proj1 Hwfc2) Eint (Hg1 c1 Hc1)).
Qed.

Theorem eqs_inter_sound_r : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s2 st ->
  gamma_eq_set (eqs_inter s1 s2) st.
Proof.
  intros s1 s2 st Hwf1 Hwf2 Hg2.
  apply Forall_forall. intros c Hc.
  apply eqs_inter_in in Hc as [c1 [c2 [Hc1 [Hc2 Eint]]]].
  pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
  pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
  unfold gamma_eq_set in Hg2. rewrite Forall_forall in Hg2.
  exact (eq_inter_sound_r c1 c2 c st (proj1 Hwfc1) (proj1 Hwfc2) Eint (Hg2 c2 Hc2)).
Qed.

Theorem eqs_inter_subset_l : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset (eqs_inter s1 s2) s1 = true.
Proof.
  intros s1 s2 Hwf1 Hwf2. apply eqs_subset_iff. intros c Hc.
  apply eqs_inter_in in Hc as [c1 [c2 [Hc1 [Hc2 Eint]]]].
  pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
  pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
  pose proof (eq_inter_wf c1 c2 c (proj1 Hwfc1) (proj1 Hwfc2) Eint) as Hwfc.
  exists c1. split; [exact Hc1 |].
  apply (eq_subset_iff c c1 (proj1 Hwfc) (proj1 Hwfc1)).
  intros e He.
  exact (proj1 (proj1 (eq_inter_in c1 c2 c e (proj1 Hwfc1) (proj1 Hwfc2) Eint) He)).
Qed.

Theorem eqs_inter_subset_r : forall s1 s2,
  wf_eq_set s1 -> wf_eq_set s2 -> eqs_subset (eqs_inter s1 s2) s2 = true.
Proof.
  intros s1 s2 Hwf1 Hwf2. apply eqs_subset_iff. intros c Hc.
  apply eqs_inter_in in Hc as [c1 [c2 [Hc1 [Hc2 Eint]]]].
  pose proof (wf_eq_set_in_wf s1 c1 Hwf1 Hc1) as Hwfc1.
  pose proof (wf_eq_set_in_wf s2 c2 Hwf2 Hc2) as Hwfc2.
  pose proof (eq_inter_wf c1 c2 c (proj1 Hwfc1) (proj1 Hwfc2) Eint) as Hwfc.
  exists c2. split; [exact Hc2 |].
  apply (eq_subset_iff c c2 (proj1 Hwfc) (proj1 Hwfc2)).
  intros e He.
  exact (proj2 (proj1 (eq_inter_in c1 c2 c e (proj1 Hwfc1) (proj1 Hwfc2) Eint) He)).
Qed.

(** --- [eqs_remove_expr] --- *)

Lemma eqs_remove_expr_in_subset : forall e s c',
  wf_eq_set s ->
  In c' (eqs_remove_expr e s) ->
  exists c, In c s /\ (forall x, In x c' -> x <> e /\ In x c) /\
            (forall h, eq_choose c = Some h -> exists h', eq_choose c' = Some h' /\ (h = h' \/ sym_expr_lt h h')).
Proof.
  intros e s. induction s as [| c0 r IH]; intros c' Hwfs Hin; simpl in Hin; [contradiction |].
  pose proof (wf_eq_set_in_wf (c0 :: r) c0 Hwfs (or_introl eq_refl)) as Hwfc0.
  pose proof (wf_eq_set_tail c0 r Hwfs) as Hwfr.
  destruct (eq_mem e c0) eqn:Em.
  - apply (eq_mem_iff e c0 (proj1 Hwfc0)) in Em.
    destruct (eq_remove e c0) as [| c1] eqn:Erem.
    + exists c'. split; [right; exact Hin |].
      pose proof (wf_eq_set_in_wf r c' Hwfr Hin) as Hwfc'.
      split.
      * intros x Hx. split; [| exact Hx].
        intro Heq. subst x.
        destruct Hwfs as [_ [Hpd _]].
        apply pairwise_disjoint_cons_iff in Hpd as [_ Hdisj].
        exact (Hdisj c' e Hin Em Hx).
      * intros h Hh. exists h. split; [exact Hh | left; reflexivity].
    + apply eqs_insert_disjoint_in in Hin. destruct Hin as [Heq | Hin].
      * subst c'. exists c0. split; [left; reflexivity |].
        pose proof (eq_remove_wf e c0 c1 (proj1 Hwfc0) Erem) as Hwfc1.
        split.
        -- intros x Hx. exact (proj1 (eq_remove_in e c0 c1 x (proj1 Hwfc0) Erem) Hx).
        -- intros h Hh.
           destruct (eq_choose_some c1 Hwfc1) as [h' [Hh' Hinh']].
           exists h'. split; [exact Hh' |].
           apply (eq_remove_in e c0 c1 h' (proj1 Hwfc0) Erem) in Hinh' as [_ Hinc0].
           destruct c0 as [| h0 t0]; simpl in Hh; [discriminate | inversion Hh; subst h0].
           destruct Hinc0 as [Heq | Hint0]; [left; exact Heq |].
           right. exact (strictly_sorted_hd_lt h t0 h' (proj1 Hwfc0) Hint0).
      * exists c'. split; [right; exact Hin |].
        split.
        -- intros x Hx. split; [| exact Hx].
           intro Heq. subst x.
           destruct Hwfs as [_ [Hpd _]].
           apply pairwise_disjoint_cons_iff in Hpd as [_ Hdisj].
           exact (Hdisj c' e Hin Em Hx).
        -- intros h Hh. exists h. split; [exact Hh | left; reflexivity].
  - simpl in Hin. destruct Hin as [Heq | Hin].
    + subst c'. exists c0. split; [left; reflexivity |].
      split.
      * intros x Hx. split; [| exact Hx].
        intro Heq. subst x. apply (eq_mem_iff e c0 (proj1 Hwfc0)) in Hx. congruence.
      * intros h Hh. exists h. split; [exact Hh | left; reflexivity].
    + destruct (IH c' Hwfr Hin) as [c [Hcr [Hsub Hhd]]].
      exists c. split; [right; exact Hcr | split; assumption].
Qed.

Theorem eqs_remove_expr_wf : forall e s,
  wf_eq_set s -> wf_eq_set (eqs_remove_expr e s).
Proof.
  intros e s. induction s as [| c r IH]; intro Hwfs; simpl; [exact eqs_empty_wf |].
  pose proof (wf_eq_set_in_wf (c :: r) c Hwfs (or_introl eq_refl)) as Hwfc.
  pose proof (wf_eq_set_tail c r Hwfs) as Hwfr.
  destruct Hwfs as [Hfa [Hpd Hsh]].
  apply pairwise_disjoint_cons_iff in Hpd as [Hpdr Hdisj].
  apply strictly_sorted_heads_cons_iff in Hsh as [Hshr Hhd].
  destruct (eq_mem e c) eqn:Em.
  - destruct (eq_remove e c) as [| c'] eqn:Erem; [exact Hwfr |].
    apply eqs_insert_disjoint_wf;
      [exact (eq_remove_wf e c c' (proj1 Hwfc) Erem) | exact Hwfr |].
    intros c0 x H0 Hx' Hx0.
    apply (eq_remove_in e c c' x (proj1 Hwfc) Erem) in Hx' as [_ Hxc].
    exact (Hdisj c0 x H0 Hxc Hx0).
  - destruct (IH Hwfr) as [Hfar' [Hpdr' Hshr']].
    split; [constructor; assumption |].
    split.
    + apply pairwise_disjoint_cons_iff. split; [exact Hpdr' |].
      intros c' x Hc' Hxc Hxc'.
      destruct (eqs_remove_expr_in_subset e r c' Hwfr Hc') as [c0 [Hc0 [Hsub _]]].
      exact (Hdisj c0 x Hc0 Hxc (proj2 (Hsub x Hxc'))).
    + apply strictly_sorted_heads_cons_iff. split; [exact Hshr' |].
      intros c' Hc'.
      destruct (eqs_remove_expr_in_subset e r c' Hwfr Hc') as [c0 [Hc0 [_ Hhd0]]].
      pose proof (Hhd c0 Hc0) as Hlt.
      destruct c as [| h t]; [destruct Hwfc as [_ Hlen]; simpl in Hlen; lia |].
      destruct c0 as [| h0 t0]; [contradiction |].
      destruct (Hhd0 h0 eq_refl) as [h' [Hh' Hord]].
      destruct c' as [| h1 t1]; simpl in Hh'; [discriminate | inversion Hh'; subst h1].
      simpl. destruct Hord as [Heq | Hlt0]; [subst; exact Hlt |].
      exact (sym_expr_cmp_trans h h0 h' Hlt Hlt0).
Qed.

Theorem eqs_remove_expr_not_contains : forall e s,
  wf_eq_set s -> eqs_contains e (eqs_remove_expr e s) = false.
Proof.
  intros e s Hwfs.
  destruct (eqs_contains e (eqs_remove_expr e s)) eqn:Ec; [| reflexivity].
  apply (eqs_contains_iff e _ (eqs_remove_expr_wf e s Hwfs)) in Ec as [c' [Hc' He]].
  destruct (eqs_remove_expr_in_subset e s c' Hwfs Hc') as [c [_ [Hsub _]]].
  destruct (Hsub e He) as [Hne _]. congruence.
Qed.

Theorem eqs_remove_expr_sound : forall e s st,
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (eqs_remove_expr e s) st.
Proof.
  intros e s st Hwfs Hgs.
  apply Forall_forall. intros c' Hc'.
  destruct (eqs_remove_expr_in_subset e s c' Hwfs Hc') as [c [Hc [Hsub _]]].
  unfold gamma_eq_set in Hgs. rewrite Forall_forall in Hgs.
  intros x y Hx Hy.
  exact (Hgs c Hc x y (proj2 (Hsub x Hx)) (proj2 (Hsub y Hy))).
Qed.

(** --- [eqs_filter_exprs] --- *)

Lemma eqs_filter_exprs_in : forall p s c',
  In c' (eqs_filter_exprs p s) <->
  exists c, In c s /\ eq_filter p c = NonTrivial c'.
Proof.
  intros p s. induction s as [| c r IH]; intro c'; simpl.
  - split; [contradiction | intros [c [[] _]]].
  - destruct (eq_filter p c) as [| c1] eqn:Ef.
    + rewrite IH. split.
      * intros [c0 [Hr H0]]. exists c0. split; [right; exact Hr | exact H0].
      * intros [c0 [[Heq | Hr] H0]]; [subst c0; congruence | exists c0; split; assumption].
    + rewrite eqs_insert_disjoint_in, IH. split.
      * intros [Heq | [c0 [Hr H0]]].
        -- subst c'. exists c. split; [left; reflexivity | exact Ef].
        -- exists c0. split; [right; exact Hr | exact H0].
      * intros [c0 [[Heq | Hr] H0]].
        -- subst c0. rewrite Ef in H0. inversion H0; subst. left. reflexivity.
        -- right. exists c0. split; assumption.
Qed.

Theorem eqs_filter_exprs_wf : forall p s,
  wf_eq_set s -> wf_eq_set (eqs_filter_exprs p s).
Proof.
  intros p s. induction s as [| c r IH]; intro Hwfs; simpl; [exact eqs_empty_wf |].
  pose proof (wf_eq_set_in_wf (c :: r) c Hwfs (or_introl eq_refl)) as Hwfc.
  pose proof (wf_eq_set_tail c r Hwfs) as Hwfr.
  destruct (eq_filter p c) as [| c'] eqn:Ef; [exact (IH Hwfr) |].
  apply eqs_insert_disjoint_wf;
    [exact (eq_filter_wf p c c' (proj1 Hwfc) Ef) | exact (IH Hwfr) |].
  intros c0 e H0 Hec' Hec0.
  apply eqs_filter_exprs_in in H0 as [c1 [Hr Ef1]].
  apply (eq_filter_in p c c' e Ef) in Hec' as [Hec _].
  apply (eq_filter_in p c1 c0 e Ef1) in Hec0 as [Hec1 _].
  destruct Hwfs as [_ [Hpd _]].
  apply pairwise_disjoint_cons_iff in Hpd as [_ Hdisj].
  exact (Hdisj c1 e Hr Hec Hec1).
Qed.

Theorem eqs_filter_exprs_sound : forall p s st,
  gamma_eq_set s st ->
  gamma_eq_set (eqs_filter_exprs p s) st.
Proof.
  intros p s st Hgs. apply Forall_forall. intros c' Hc'.
  apply eqs_filter_exprs_in in Hc' as [c [Hc Ef]].
  unfold gamma_eq_set in Hgs. rewrite Forall_forall in Hgs.
  exact (eq_filter_sound p c c' st Ef (Hgs c Hc)).
Qed.

(** --- [eqs_kill_zone] --- *)

Theorem eqs_kill_zone_wf : forall dm z s,
  wf_eq_set s -> wf_eq_set (eqs_kill_zone dm z s).
Proof.
  intros dm z s Hwfs. unfold eqs_kill_zone.
  exact (eqs_filter_exprs_wf _ s Hwfs).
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

Theorem eqs_kill_zone_sound : forall dm zw st1 st2 s,
  wf_dep_map dm ->
  wf_zone zw ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (eqs_kill_zone dm zw s) st2.
Proof.
  intros dm zw st1 st2 s Hwdm Hwzw Hdms Hagree Hgs.
  unfold eqs_kill_zone.
  apply Forall_forall. intros c' Hc'.
  apply eqs_filter_exprs_in in Hc' as [c [Hc Ef]].
  unfold gamma_eq_set in Hgs. rewrite Forall_forall in Hgs.
  intros e1 e2 He1 He2.
  apply (eq_filter_in _ c c' e1 Ef) in He1 as [He1c Hni1].
  apply (eq_filter_in _ c c' e2 Ef) in He2 as [He2c Hni2].
  apply negb_true_iff in Hni1.
  apply negb_true_iff in Hni2.
  assert (Hd1 : zones_disjoint (expr_deps dm e1) zw)
    by exact (z_intersects_false_disjoint _ _ (expr_deps_wf dm e1 Hwdm) Hwzw Hni1).
  assert (Hd2 : zones_disjoint (expr_deps dm e2) zw)
    by exact (z_intersects_false_disjoint _ _ (expr_deps_wf dm e2 Hwdm) Hwzw Hni2).
  rewrite <- (eval_sym_expr_frame dm st1 st2 zw e1 Hwdm Hdms Hagree Hd1).
  rewrite <- (eval_sym_expr_frame dm st1 st2 zw e2 Hwdm Hdms Hagree Hd2).
  exact (Hgs c Hc e1 e2 He1c He2c).
Qed.
