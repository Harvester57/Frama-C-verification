(* AcslSpec.v -- Stage 40 (AcslTyping_core).

   Merging of function contracts attached to several declarations of
   the same function: Logic_utils.is_same_behavior / is_same_spec
   (logic_utils.ml:1219-1235), merge_allocation (2089-2101),
   merge_ip_list / merge_post_cond (2169-2185), merge_behaviors
   (2194-2224) and merge_funspec (2226-2267).

   Identified predicates and terms are abstracted by identifiers
   compared with [Nat.eqb] (is_same_identified_predicate is structural
   equality); clauses are requires, assumes, post-conditions and the
   frees / allocates terms of the allocation clause.

   Specification ([merge_complete]): unless the kernel warns that it
   keeps only one of two incompatible clauses, every clause of each
   declaration is a clause of the merged contract.  The upstream
   [is_same_behavior] ignores [b_allocation], so two behaviors that
   differ only by their frees/allocates clauses are considered equal and
   the second one is dropped silently (issue #239, refuted in
   NegativeWitnesses.v). *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.

Inductive allocation : Type :=
  | AllocAny                                  (* FreeAllocAny: no clause *)
  | Alloc (frees : list nat) (allocs : list nat).

Inductive assigns : Type :=
  | WritesAny
  | Writes (locs : list nat).

Record behavior : Type := mk_behavior {
  b_name : nat;
  b_assumes : list nat;
  b_requires : list nat;
  b_post : list (nat * nat);       (* termination kind, predicate *)
  b_assigns : assigns;
  b_alloc : allocation
}.

Fixpoint list_eqb {A} (eqb : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => eqb x y && list_eqb eqb xs ys
  | _, _ => false
  end.

Definition pair_eqb (p q : nat * nat) : bool :=
  Nat.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q).

Definition is_same_assigns (a1 a2 : assigns) : bool :=
  match a1, a2 with
  | WritesAny, WritesAny => true
  | Writes l1, Writes l2 => list_eqb Nat.eqb l1 l2
  | _, _ => false
  end.

Definition is_same_allocation (a1 a2 : allocation) : bool :=
  match a1, a2 with
  | AllocAny, AllocAny => true
  | Alloc f1 a1, Alloc f2 a2 => list_eqb Nat.eqb f1 f2 && list_eqb Nat.eqb a1 a2
  | _, _ => false
  end.

(* logic_utils.ml:1219-1224, verbatim: no b_allocation. *)
Definition is_same_behavior_upstream (b1 b2 : behavior) : bool :=
  Nat.eqb (b_name b1) (b_name b2) &&
  list_eqb Nat.eqb (b_assumes b1) (b_assumes b2) &&
  list_eqb Nat.eqb (b_requires b1) (b_requires b2) &&
  list_eqb pair_eqb (b_post b1) (b_post b2) &&
  is_same_assigns (b_assigns b1) (b_assigns b2).

Definition is_same_behavior (b1 b2 : behavior) : bool :=
  is_same_behavior_upstream b1 b2 &&
  is_same_allocation (b_alloc b1) (b_alloc b2).

(* merge_ip_list l1 l2: elements of l1 not already in the accumulator
   (initially l2) are prepended. *)
Definition merge_ip_list (l1 l2 : list nat) : list nat :=
  fold_right (fun p acc => if existsb (Nat.eqb p) acc then acc else p :: acc) l2 l1.

Definition merge_post_cond (l1 l2 : list (nat * nat)) : list (nat * nat) :=
  fold_right (fun pc acc => if existsb (pair_eqb pc) acc then acc else pc :: acc) l2 l1.

Definition merge_assigns (a1 a2 : assigns) : assigns :=
  match a1, a2 with
  | WritesAny, _ => a2
  | _, WritesAny => a1
  | Writes l1, Writes l2 => Writes (merge_ip_list l1 l2)
  end.

(* merge_allocation: returns the merged clause and whether the kernel
   warned "incompatible allocations clauses. Keeping only the first
   one." *)
Definition merge_allocation (fa1 fa2 : allocation) : allocation * bool :=
  if is_same_allocation fa1 fa2 then (fa1, false)
  else
    match fa1, fa2 with
    | AllocAny, _ => (fa2, false)
    | _, AllocAny => (fa1, false)
    | Alloc [] a, Alloc f [] => (Alloc f a, false)
    | Alloc f [], Alloc [] a => (Alloc f a, false)
    | _, _ => (fa1, true)
    end.

(* Merge of a fresh behavior into the old behavior of the same name
   (the body of the filter of merge_behaviors). The boolean is the
   "keeping only the first one" warning, the only one that reports a
   lost clause ("found two contracts. Merging them" loses nothing). *)
Definition merge_behavior_with (same : behavior -> behavior -> bool)
    (old fresh : behavior) : behavior * bool :=
  if same fresh old then (old, false)
  else
    let (al, lost) := merge_allocation (b_alloc old) (b_alloc fresh) in
    (mk_behavior (b_name old)
       (merge_ip_list (b_assumes old) (b_assumes fresh))
       (merge_ip_list (b_requires old) (b_requires fresh))
       (merge_post_cond (b_post old) (b_post fresh))
       (merge_assigns (b_assigns old) (b_assigns fresh))
       al, lost).

Definition merge_behavior_upstream := merge_behavior_with is_same_behavior_upstream.
Definition merge_behavior := merge_behavior_with is_same_behavior.

(* ------------------------------------------------------------------ *)
(* Clauses of a behavior and completeness of the merge.               *)
(* ------------------------------------------------------------------ *)

Inductive clause : Type :=
  | KAssumes (p : nat)
  | KRequires (p : nat)
  | KPost (k p : nat)
  | KAssigns (t : nat)
  | KFrees (t : nat)
  | KAllocates (t : nat).

Definition assigns_locs (a : assigns) : list nat :=
  match a with WritesAny => [] | Writes l => l end.
Definition alloc_frees (a : allocation) : list nat :=
  match a with AllocAny => [] | Alloc f _ => f end.
Definition alloc_allocs (a : allocation) : list nat :=
  match a with AllocAny => [] | Alloc _ l => l end.

Definition has_clause (b : behavior) (c : clause) : Prop :=
  match c with
  | KAssumes p => In p (b_assumes b)
  | KRequires p => In p (b_requires b)
  | KPost k p => In (k, p) (b_post b)
  | KAssigns t => In t (assigns_locs (b_assigns b))
  | KFrees t => In t (alloc_frees (b_alloc b))
  | KAllocates t => In t (alloc_allocs (b_alloc b))
  end.

Lemma list_eqb_nat : forall l1 l2, list_eqb Nat.eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate; auto.
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst.
  f_equal. apply IH. exact H2.
Qed.

Lemma list_eqb_pair : forall l1 l2, list_eqb pair_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|[a b] xs IH]; intros [|[c d] ys] H; simpl in H; try discriminate; auto.
  apply andb_prop in H as [H1 H2]. unfold pair_eqb in H1. simpl in H1.
  apply andb_prop in H1 as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst.
  f_equal. apply IH. exact H2.
Qed.

Lemma merge_ip_list_in : forall l1 l2 p, In p l1 \/ In p l2 -> In p (merge_ip_list l1 l2).
Proof.
  induction l1 as [|x xs IH]; simpl; intros l2 p H.
  - destruct H; [contradiction | exact H].
  - destruct (existsb (Nat.eqb x) (merge_ip_list xs l2)) eqn:E.
    + destruct H as [[-> | H] | H].
      * apply existsb_exists in E as [y [Hy Ey]]. apply Nat.eqb_eq in Ey. subst. exact Hy.
      * apply IH. left. exact H.
      * apply IH. right. exact H.
    + destruct H as [[-> | H] | H]; [left; reflexivity | right; apply IH; auto | right; apply IH; auto].
Qed.

Lemma merge_post_cond_in : forall l1 l2 p, In p l1 \/ In p l2 -> In p (merge_post_cond l1 l2).
Proof.
  induction l1 as [|x xs IH]; simpl; intros l2 p H.
  - destruct H; [contradiction | exact H].
  - destruct (existsb (pair_eqb x) (merge_post_cond xs l2)) eqn:E.
    + destruct H as [[-> | H] | H].
      * apply existsb_exists in E as [y [Hy Ey]].
        destruct p as [a b], y as [c d]. unfold pair_eqb in Ey. simpl in Ey.
        apply andb_prop in Ey as [E1 E2]. apply Nat.eqb_eq in E1, E2. subst. exact Hy.
      * apply IH. left. exact H.
      * apply IH. right. exact H.
    + destruct H as [[-> | H] | H]; [left; reflexivity | right; apply IH; auto | right; apply IH; auto].
Qed.

Lemma is_same_behavior_eq : forall b1 b2, is_same_behavior b1 b2 = true ->
  forall c, has_clause b1 c <-> has_clause b2 c.
Proof.
  intros [n1 as1 rq1 po1 ag1 al1] [n2 as2 rq2 po2 ag2 al2] H c.
  unfold is_same_behavior, is_same_behavior_upstream in H. simpl in H.
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
  end.
  repeat match goal with
  | H : list_eqb Nat.eqb _ _ = true |- _ => apply list_eqb_nat in H
  | H : list_eqb pair_eqb _ _ = true |- _ => apply list_eqb_pair in H
  end. subst.
  assert (ag1 = ag2).
  { destruct ag1, ag2;
      match goal with H : is_same_assigns _ _ = true |- _ => simpl in H end;
      try discriminate; auto.
    match goal with H : list_eqb Nat.eqb _ _ = true |- _ => apply list_eqb_nat in H end.
    subst. reflexivity. }
  assert (al1 = al2).
  { destruct al1, al2;
      match goal with H : is_same_allocation _ _ = true |- _ => simpl in H end;
      try discriminate; auto.
    match goal with H : _ && _ = true |- _ => apply andb_prop in H as [E1 E2] end.
    apply list_eqb_nat in E1, E2. subst. reflexivity. }
  subst. destruct c; simpl; tauto.
Qed.

Lemma merge_allocation_complete : forall a1 a2 r,
  merge_allocation a1 a2 = (r, false) ->
  (forall t, In t (alloc_frees a1) \/ In t (alloc_frees a2) -> In t (alloc_frees r)) /\
  (forall t, In t (alloc_allocs a1) \/ In t (alloc_allocs a2) -> In t (alloc_allocs r)).
Proof.
  intros a1 a2 r H. unfold merge_allocation in H.
  destruct (is_same_allocation a1 a2) eqn:S.
  - inversion H; subst.
    destruct r, a2; simpl in S; try discriminate; simpl.
    + split; intros t [Ht | Ht]; contradiction.
    + apply andb_prop in S as [E1 E2]. apply list_eqb_nat in E1, E2. subst.
      split; intros t [Ht | Ht]; exact Ht.
  - destruct a1 as [|f1 l1]; destruct a2 as [|f2 l2];
      try destruct f1; try destruct l1; try destruct f2; try destruct l2;
      simpl in H; inversion H; subst; simpl; split; intros t Ht; simpl in *; tauto.
Qed.

Theorem merge_complete : forall old fresh r,
  merge_behavior old fresh = (r, false) ->
  forall c, has_clause old c \/ has_clause fresh c -> has_clause r c.
Proof.
  intros old fresh r H c Hc.
  unfold merge_behavior, merge_behavior_with in H.
  destruct (is_same_behavior fresh old) eqn:S.
  - inversion H; subst.
    destruct Hc as [Hc | Hc]; [exact Hc|].
    apply (is_same_behavior_eq fresh r S). exact Hc.
  - destruct (merge_allocation (b_alloc old) (b_alloc fresh)) as [al lost] eqn:M.
    inversion H; subst.
    destruct (merge_allocation_complete _ _ _ M) as [Hf Ha].
    destruct c; simpl in *.
    + apply merge_ip_list_in. exact Hc.
    + apply merge_ip_list_in. exact Hc.
    + apply merge_post_cond_in. exact Hc.
    + destruct (b_assigns old), (b_assigns fresh); simpl in *;
        try tauto; apply merge_ip_list_in; exact Hc.
    + apply Hf. exact Hc.
    + apply Ha. exact Hc.
Qed.

(* The merge keeps the name of the old behavior. *)
Theorem merge_name : forall old fresh,
  b_name (fst (merge_behavior old fresh)) = b_name old.
Proof.
  intros old fresh. unfold merge_behavior, merge_behavior_with.
  destruct (is_same_behavior fresh old); [reflexivity|].
  destruct (merge_allocation _ _); reflexivity.
Qed.
