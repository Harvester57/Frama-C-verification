(** * CtSwitch: [-simplify-cfg] switch dispatch ([cfg.ml])

    A [switch] body is modelled by the label lists of its statements
    (in program order). C99 6.8.4.2p5: control jumps to the statement
    labelled by the case constant equal to the controlling value, else
    to the [default] statement, else past the body.

    [cfg.ml:547-590] lowers the switch to a chain of tests visited in a
    dispatch order; every label of a visited statement is tested in
    turn, and a [Default] label is an unconditional jump. The order
    moves a statement last only when its *first* label is [Default]
    ([upstream_order], #245); [verified_order] moves every statement
    carrying a [Default] label last.

    Theorem [dispatch_sound]: with at most one [default] statement, the
    verified dispatch satisfies the C99 specification [sw_spec].

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive slabel : Type := LCase (z : Z) | LDefault | LUser (l : Z).

Definition is_default (l : slabel) : bool := match l with LDefault => true | _ => false end.
Definition is_case (v : Z) (l : slabel) : bool := match l with LCase z => Z.eqb z v | _ => false end.

Definition has_default (ls : list slabel) : bool := existsb is_default ls.
Definition has_case (v : Z) (ls : list slabel) : bool := existsb (is_case v) ls.
Definition head_default (ls : list slabel) : bool :=
  match ls with LDefault :: _ => true | _ => false end.

(** A visited statement is selected when one of its labels fires. *)
Definition fires (v : Z) (ls : list slabel) : bool := has_case v ls || has_default ls.

Definition lab (items : list (list slabel)) (i : nat) : list slabel := nth i items [].

Fixpoint first_match (order : list nat) (m : nat -> bool) : option nat :=
  match order with
  | [] => None
  | i :: r => if m i then Some i else first_match r m
  end.

Definition order_by (key : list slabel -> bool) (items : list (list slabel)) : list nat :=
  filter (fun i => negb (key (lab items i))) (seq 0 (length items)) ++
  filter (fun i => key (lab items i)) (seq 0 (length items)).

Definition verified_order := order_by has_default.
Definition upstream_order := order_by head_default.

Definition dispatch (order : list nat) (items : list (list slabel)) (v : Z) : option nat :=
  first_match order (fun i => fires v (lab items i)).

Definition dispatch_fixed (items : list (list slabel)) (v : Z) : option nat :=
  dispatch (verified_order items) items v.
Definition dispatch_upstream (items : list (list slabel)) (v : Z) : option nat :=
  dispatch (upstream_order items) items v.

(** C99 6.8.4.2p5. *)
Definition sw_spec (items : list (list slabel)) (v : Z) (r : option nat) : Prop :=
  ((exists j, (j < length items)%nat /\ has_case v (lab items j) = true) ->
     exists i, r = Some i /\ (i < length items)%nat /\ has_case v (lab items i) = true) /\
  ((forall j, (j < length items)%nat -> has_case v (lab items j) = false) ->
     ((exists j, (j < length items)%nat /\ has_default (lab items j) = true) ->
        exists i, r = Some i /\ (i < length items)%nat /\ has_default (lab items i) = true) /\
     ((forall j, (j < length items)%nat -> has_default (lab items j) = false) -> r = None)).

Definition one_default (items : list (list slabel)) : Prop :=
  forall i j, (i < length items)%nat -> (j < length items)%nat ->
    has_default (lab items i) = true -> has_default (lab items j) = true -> i = j.

Lemma first_match_some : forall order m i, first_match order m = Some i -> In i order /\ m i = true.
Proof.
  induction order as [|a r IH]; simpl; intros m i H; [discriminate|].
  destruct (m a) eqn:E; [inversion H; subst; auto|].
  destruct (IH m i H); auto.
Qed.

Lemma first_match_none : forall order m, first_match order m = None -> forall i, In i order -> m i = false.
Proof.
  induction order as [|a r IH]; simpl; intros m H i I; [contradiction|].
  destruct (m a) eqn:E; [discriminate|]. destruct I as [<-|I]; auto.
Qed.

Lemma first_match_in : forall order m i, In i order -> m i = true -> exists j, first_match order m = Some j.
Proof.
  induction order as [|a r IH]; simpl; intros m i I M; [contradiction|].
  destruct (m a) eqn:E; [eauto|]. destruct I as [<-|I]; [congruence|eauto].
Qed.

Lemma first_match_app : forall l1 l2 m, first_match (l1 ++ l2) m =
  match first_match l1 m with Some i => Some i | None => first_match l2 m end.
Proof.
  induction l1 as [|a r IH]; simpl; intros l2 m; [reflexivity|].
  destruct (m a); auto.
Qed.

Lemma in_filter_seq : forall f n i, In i (filter f (seq 0 n)) <-> (i < n)%nat /\ f i = true.
Proof.
  intros f n i; rewrite filter_In, in_seq; split; intros [A B]; split; auto; lia.
Qed.

Theorem dispatch_sound : forall items v, one_default items -> sw_spec items v (dispatch_fixed items v).
Proof.
  intros items v OD.
  unfold dispatch_fixed, dispatch, verified_order, order_by; rewrite first_match_app.
  set (m := fun i => fires v (lab items i)).
  set (l1 := filter (fun i => negb (has_default (lab items i))) (seq 0 (length items))).
  set (l2 := filter (fun i => has_default (lab items i)) (seq 0 (length items))).
  split.
  - intros (j & Lj & Cj).
    destruct (first_match l1 m) as [i|] eqn:F1.
    + destruct (first_match_some _ _ _ F1) as [I M].
      apply in_filter_seq in I; destruct I as [Li Di].
      exists i; repeat split; auto.
      unfold m, fires in M; apply negb_true_iff in Di; rewrite Di, orb_false_r in M; exact M.
    + destruct (has_default (lab items j)) eqn:Dj.
      * assert (Ij : In j l2) by (apply in_filter_seq; auto).
        assert (Mj : m j = true) by (unfold m, fires; rewrite Cj; reflexivity).
        destruct (first_match_in _ _ _ Ij Mj) as [i F2]; rewrite F2.
        destruct (first_match_some _ _ _ F2) as [I _]; apply in_filter_seq in I; destruct I as [Li Di].
        rewrite (OD i j Li Lj Di Dj). exists j; auto.
      * assert (Ij : In j l1) by (apply in_filter_seq; rewrite Dj; auto).
        pose proof (first_match_none _ _ F1 j Ij) as Mj.
        unfold m, fires in Mj; rewrite Cj in Mj; discriminate.
  - intros NC; split.
    + intros (j & Lj & Dj).
      destruct (first_match l1 m) as [i|] eqn:F1.
      * destruct (first_match_some _ _ _ F1) as [I M]; apply in_filter_seq in I; destruct I as [Li Di].
        unfold m, fires in M; rewrite (NC i Li) in M; apply negb_true_iff in Di; rewrite Di in M; discriminate.
      * assert (Ij : In j l2) by (apply in_filter_seq; auto).
        assert (Mj : m j = true) by (unfold m, fires; rewrite Dj, orb_true_r; reflexivity).
        destruct (first_match_in _ _ _ Ij Mj) as [i F2]; rewrite F2.
        destruct (first_match_some _ _ _ F2) as [I _]; apply in_filter_seq in I; destruct I as [Li Di].
        exists i; auto.
    + intros ND.
      assert (N : forall l, (forall i, In i l -> (i < length items)%nat) -> first_match l m = None).
      { intros l Hl; destruct (first_match l m) as [i|] eqn:F; auto.
        destruct (first_match_some _ _ _ F) as [I M]; pose proof (Hl i I) as Li.
        unfold m, fires in M; rewrite (NC i Li), (ND i Li) in M; discriminate. }
      rewrite (N l1), (N l2); auto; intros i I; apply in_filter_seq in I; tauto.
Qed.
