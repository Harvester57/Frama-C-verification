(** * PartitionTypes: core types, keys, policies, stores, flows, loop-unroll AST,
    and Bourdoncle WTO structures for [Partitioning_core].

    Mirrors Frama-C 34.0~beta Eva partitioning ([partitioning/partition.ml],
    [trace_partitioning.ml], [auto_loop_unroll.ml], [per_stmt_slevel.ml],
    [engine/iterator.ml], [fclib/utils/wto.ml]), composing directly on
    [EngineVerified.EngineTypes] and upstream CompCert 3.18 [ClightBigstep].

    Every type here is non-dependent so OCaml extraction emits zero [Obj.magic].
    All theorems in this file are [Closed under the global context]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.cfrontend Require Import ClightBigstep.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Partition keys and total order                                 *)
(** ========================================================================= *)

(** Loop unrolling marker [(loop_id, current, limit)], mirroring
    [Partition.LoopUnrolling.t]. *)
Record loop_marker : Type := mk_loop_marker {
  lm_loop : Z;
  lm_current : Z;
  lm_limit : Z
}.

(** Partition key mirroring [Partition.key]:
    - [pk_ration_stamp]: [Some (store_id, transfer_id)] while within slevel
      rationing budget, [None] once rationing is exceeded (subject to merging
      and widening);
    - [pk_branches]: bounded FIFO branch history (truncated to [history_size]);
    - [pk_loops]: stack of active loop unrolling markers (innermost first);
    - [pk_splits]: sorted map of [(split_id, value)] dynamic/static splits;
    - [pk_return]: optional return-value split key ([-eva-split-return]). *)
Record part_key : Type := mk_part_key {
  pk_ration_stamp : option (Z * Z);
  pk_branches : list Z;
  pk_loops : list loop_marker;
  pk_splits : list (Z * Z);
  pk_return : option Z
}.

Definition part_key_empty : part_key :=
  mk_part_key None [] [] [] None.

Definition key_exceed_rationing (k : part_key) : bool :=
  match pk_ration_stamp k with
  | None => true
  | Some _ => false
  end.

(** Key manipulation helpers. *)

Fixpoint take_n {A : Type} (cnt : nat) (xs : list A) : list A :=
  match cnt, xs with
  | O, _ => []
  | S k, [] => []
  | S k, x :: r => x :: take_n k r
  end.

Definition key_add_branch (history_size : nat) (b : Z) (k : part_key) : part_key :=
  let bs :=
    match history_size with
    | O => []
    | S n => b :: take_n n (pk_branches k)
    end in
  mk_part_key (pk_ration_stamp k) bs (pk_loops k) (pk_splits k) (pk_return k).

Definition key_set_ration (st : option (Z * Z)) (k : part_key) : part_key :=
  mk_part_key st (pk_branches k) (pk_loops k) (pk_splits k) (pk_return k).

Definition key_set_return (r : option Z) (k : part_key) : part_key :=
  mk_part_key (pk_ration_stamp k) (pk_branches k) (pk_loops k) (pk_splits k) r.

Definition key_set_split (split_id val : Z) (k : part_key) : part_key :=
  mk_part_key (pk_ration_stamp k) (pk_branches k) (pk_loops k)
    (am_add split_id val (pk_splits k)) (pk_return k).

Fixpoint split_map_remove (id : Z) (m : list (Z * Z)) : list (Z * Z) :=
  match m with
  | [] => []
  | (k, v) :: r =>
      if Z.eqb k id then r
      else if Z.ltb id k then (k, v) :: r
      else (k, v) :: split_map_remove id r
  end.

Definition key_remove_split (split_id : Z) (k : part_key) : part_key :=
  mk_part_key (pk_ration_stamp k) (pk_branches k) (pk_loops k)
    (split_map_remove split_id (pk_splits k)) (pk_return k).

Definition key_enter_loop (loop_id limit : Z) (k : part_key) : part_key :=
  mk_part_key (pk_ration_stamp k) (pk_branches k)
    (mk_loop_marker loop_id 0 limit :: pk_loops k) (pk_splits k) (pk_return k).

Definition key_incr_loop (loop_id : Z) (k : part_key) : part_key :=
  let ls :=
    match pk_loops k with
    | mk_loop_marker lid cur lim :: rest =>
        if Z.eqb lid loop_id then
          let next := if Z.ltb cur lim then cur + 1 else lim in
          mk_loop_marker lid next lim :: rest
        else mk_loop_marker lid cur lim :: rest
    | [] => []
    end in
  mk_part_key (pk_ration_stamp k) (pk_branches k) ls (pk_splits k) (pk_return k).

Fixpoint loop_markers_remove (loop_id : Z) (ls : list loop_marker) : list loop_marker :=
  match ls with
  | [] => []
  | m :: r =>
      if Z.eqb (lm_loop m) loop_id then loop_markers_remove loop_id r
      else m :: loop_markers_remove loop_id r
  end.

Definition key_leave_loop (loop_id : Z) (k : part_key) : part_key :=
  mk_part_key (pk_ration_stamp k) (pk_branches k)
    (loop_markers_remove loop_id (pk_loops k)) (pk_splits k) (pk_return k).

(** Total lexicographic comparison on [part_key]. *)

Definition cmp_lex (c1 c2 : comparison) : comparison :=
  match c1 with
  | Eq => c2
  | _ => c1
  end.

Definition cmp_option {A : Type} (cmp : A -> A -> comparison)
  (o1 o2 : option A) : comparison :=
  match o1, o2 with
  | None, None => Eq
  | None, Some _ => Lt
  | Some _, None => Gt
  | Some a, Some b => cmp a b
  end.

Definition cmp_pair {A B : Type} (ca : A -> A -> comparison)
  (cb : B -> B -> comparison) (p1 p2 : A * B) : comparison :=
  cmp_lex (ca (fst p1) (fst p2)) (cb (snd p1) (snd p2)).

Fixpoint cmp_list {A : Type} (cmp : A -> A -> comparison)
  (l1 l2 : list A) : comparison :=
  match l1, l2 with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: r1, y :: r2 => cmp_lex (cmp x y) (cmp_list cmp r1 r2)
  end.

Definition loop_marker_compare (m1 m2 : loop_marker) : comparison :=
  cmp_lex (Z.compare (lm_loop m1) (lm_loop m2))
    (cmp_lex (Z.compare (lm_current m1) (lm_current m2))
       (Z.compare (lm_limit m1) (lm_limit m2))).

(** Order matches upstream [Partition.Key.compare]: loops, splits, branches,
    ration stamp, return key. *)
Definition part_key_compare (k1 k2 : part_key) : comparison :=
  cmp_lex (cmp_list loop_marker_compare (pk_loops k1) (pk_loops k2))
    (cmp_lex (cmp_list (cmp_pair Z.compare Z.compare) (pk_splits k1) (pk_splits k2))
       (cmp_lex (cmp_list Z.compare (pk_branches k1) (pk_branches k2))
          (cmp_lex (cmp_option (cmp_pair Z.compare Z.compare)
                      (pk_ration_stamp k1) (pk_ration_stamp k2))
             (cmp_option Z.compare (pk_return k1) (pk_return k2))))).

Definition part_key_eqb (k1 k2 : part_key) : bool :=
  match part_key_compare k1 k2 with
  | Eq => true
  | _ => false
  end.

Definition part_key_ltb (k1 k2 : part_key) : bool :=
  match part_key_compare k1 k2 with
  | Lt => true
  | _ => false
  end.

(** Order proofs for [part_key_compare]. *)

Lemma cmp_lex_eq : forall c1 c2,
  cmp_lex c1 c2 = Eq <-> c1 = Eq /\ c2 = Eq.
Proof.
  intros [] []; simpl; split; intro H;
    try (split; reflexivity); try discriminate;
    destruct H; discriminate.
Qed.

Lemma cmp_lex_antisym : forall c1 c2 c1' c2',
  CompOpp c1 = c1' -> CompOpp c2 = c2' ->
  CompOpp (cmp_lex c1 c2) = cmp_lex c1' c2'.
Proof.
  intros [] [] c1' c2' H1 H2; simpl in *; subst; reflexivity.
Qed.

Lemma cmp_option_eq : forall A (cmp : A -> A -> comparison),
  (forall x y, cmp x y = Eq <-> x = y) ->
  forall o1 o2, cmp_option cmp o1 o2 = Eq <-> o1 = o2.
Proof.
  intros A cmp Heq [a |] [b |]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply Heq in H. subst. reflexivity.
  - inversion H; subst. apply Heq. reflexivity.
Qed.

Lemma cmp_option_antisym : forall A (cmp : A -> A -> comparison),
  (forall x y, CompOpp (cmp x y) = cmp y x) ->
  forall o1 o2, CompOpp (cmp_option cmp o1 o2) = cmp_option cmp o2 o1.
Proof.
  intros A cmp H [a |] [b |]; simpl; auto.
Qed.

Lemma cmp_option_trans : forall A (cmp : A -> A -> comparison),
  (forall x y z, cmp x y = Lt -> cmp y z = Lt -> cmp x z = Lt) ->
  forall o1 o2 o3,
    cmp_option cmp o1 o2 = Lt -> cmp_option cmp o2 o3 = Lt ->
    cmp_option cmp o1 o3 = Lt.
Proof.
  intros A cmp Ht [a |] [b |] [c |]; simpl; intros H1 H2;
    try discriminate; try reflexivity; eauto.
Qed.

Lemma cmp_pair_eq : forall A B (ca : A -> A -> comparison) (cb : B -> B -> comparison),
  (forall x y, ca x y = Eq <-> x = y) ->
  (forall x y, cb x y = Eq <-> x = y) ->
  forall p1 p2, cmp_pair ca cb p1 p2 = Eq <-> p1 = p2.
Proof.
  intros A B ca cb Ha Hb [a1 b1] [a2 b2]. unfold cmp_pair. simpl.
  rewrite cmp_lex_eq, Ha, Hb. split; [intros [E1 E2]; subst; reflexivity |].
  intros E. inversion E; subst; auto.
Qed.

Lemma cmp_pair_antisym : forall A B (ca : A -> A -> comparison) (cb : B -> B -> comparison),
  (forall x y, CompOpp (ca x y) = ca y x) ->
  (forall x y, CompOpp (cb x y) = cb y x) ->
  forall p1 p2, CompOpp (cmp_pair ca cb p1 p2) = cmp_pair ca cb p2 p1.
Proof.
  intros A B ca cb Ha Hb [a1 b1] [a2 b2]. unfold cmp_pair. simpl.
  apply cmp_lex_antisym; auto.
Qed.

Lemma cmp_pair_trans : forall A B (ca : A -> A -> comparison) (cb : B -> B -> comparison),
  (forall x y, ca x y = Eq <-> x = y) ->
  (forall x y z, ca x y = Lt -> ca y z = Lt -> ca x z = Lt) ->
  (forall x y z, cb x y = Lt -> cb y z = Lt -> cb x z = Lt) ->
  forall p1 p2 p3,
    cmp_pair ca cb p1 p2 = Lt -> cmp_pair ca cb p2 p3 = Lt ->
    cmp_pair ca cb p1 p3 = Lt.
Proof.
  intros A B ca cb Hae Hat Hbt [a1 b1] [a2 b2] [a3 b3].
  unfold cmp_pair. simpl.
  destruct (ca a1 a2) eqn:E12, (ca a2 a3) eqn:E23; simpl; intros H1 H2;
    try discriminate.
  - apply Hae in E12. apply Hae in E23. subst.
    assert (Haa : ca a3 a3 = Eq) by (apply Hae; reflexivity).
    rewrite Haa. simpl. eapply Hbt; eassumption.
  - apply Hae in E12. subst. rewrite E23. reflexivity.
  - apply Hae in E23. subst. rewrite E12. reflexivity.
  - rewrite (Hat _ _ _ E12 E23). reflexivity.
Qed.

Lemma cmp_list_eq : forall A (cmp : A -> A -> comparison),
  (forall x y, cmp x y = Eq <-> x = y) ->
  forall l1 l2, cmp_list cmp l1 l2 = Eq <-> l1 = l2.
Proof.
  intros A cmp Heq. induction l1 as [| x r1 IH]; intros [| y r2]; simpl;
    split; intro H; try reflexivity; try discriminate.
  - apply cmp_lex_eq in H. destruct H as [H1 H2].
    apply Heq in H1. apply IH in H2. subst. reflexivity.
  - inversion H; subst. apply cmp_lex_eq. split; [apply Heq | apply IH]; reflexivity.
Qed.

Lemma cmp_list_antisym : forall A (cmp : A -> A -> comparison),
  (forall x y, CompOpp (cmp x y) = cmp y x) ->
  forall l1 l2, CompOpp (cmp_list cmp l1 l2) = cmp_list cmp l2 l1.
Proof.
  intros A cmp Ha. induction l1 as [| x r1 IH]; intros [| y r2]; simpl; auto.
  apply cmp_lex_antisym; auto.
Qed.

Lemma cmp_list_trans : forall A (cmp : A -> A -> comparison),
  (forall x y, cmp x y = Eq <-> x = y) ->
  (forall x y z, cmp x y = Lt -> cmp y z = Lt -> cmp x z = Lt) ->
  forall l1 l2 l3,
    cmp_list cmp l1 l2 = Lt -> cmp_list cmp l2 l3 = Lt ->
    cmp_list cmp l1 l3 = Lt.
Proof.
  intros A cmp Heq Ht.
  induction l1 as [| x r1 IH]; intros [| y r2] [| z r3]; simpl; intros H1 H2;
    try discriminate; try reflexivity.
  destruct (cmp x y) eqn:E12, (cmp y z) eqn:E23; simpl in *; try discriminate.
  - apply Heq in E12. apply Heq in E23. subst.
    assert (Hzz : cmp z z = Eq) by (apply Heq; reflexivity).
    rewrite Hzz. simpl. eapply IH; eassumption.
  - apply Heq in E12. subst. rewrite E23. reflexivity.
  - apply Heq in E23. subst. rewrite E12. reflexivity.
  - rewrite (Ht _ _ _ E12 E23). reflexivity.
Qed.

Lemma z_cmp_eq : forall x y, Z.compare x y = Eq <-> x = y.
Proof. exact Z.compare_eq_iff. Qed.

Lemma z_cmp_antisym : forall x y, CompOpp (Z.compare x y) = Z.compare y x.
Proof. intros x y. symmetry. apply Z.compare_antisym. Qed.

Lemma z_cmp_trans : forall x y z,
  Z.compare x y = Lt -> Z.compare y z = Lt -> Z.compare x z = Lt.
Proof.
  intros x y z H1 H2. apply Z.compare_lt_iff in H1. apply Z.compare_lt_iff in H2.
  apply Z.compare_lt_iff. eapply Z.lt_trans; eassumption.
Qed.

Lemma loop_marker_compare_eq : forall m1 m2,
  loop_marker_compare m1 m2 = Eq <-> m1 = m2.
Proof.
  intros [l1 c1 m1] [l2 c2 m2]. unfold loop_marker_compare. simpl.
  rewrite !cmp_lex_eq, !z_cmp_eq. split.
  - intros [E1 [E2 E3]]. subst. reflexivity.
  - intro E. inversion E; subst; auto.
Qed.

Lemma loop_marker_compare_antisym : forall m1 m2,
  CompOpp (loop_marker_compare m1 m2) = loop_marker_compare m2 m1.
Proof.
  intros [l1 c1 m1] [l2 c2 m2]. unfold loop_marker_compare. simpl.
  apply cmp_lex_antisym; [apply z_cmp_antisym |].
  apply cmp_lex_antisym; apply z_cmp_antisym.
Qed.

Lemma loop_marker_compare_trans : forall m1 m2 m3,
  loop_marker_compare m1 m2 = Lt -> loop_marker_compare m2 m3 = Lt ->
  loop_marker_compare m1 m3 = Lt.
Proof.
  intros [l1 c1 m1] [l2 c2 m2] [l3 c3 m3]. unfold loop_marker_compare. simpl.
  destruct (Z.compare l1 l2) eqn:El12, (Z.compare l2 l3) eqn:El23; simpl;
    intros H1 H2; try discriminate.
  - apply z_cmp_eq in El12. apply z_cmp_eq in El23. subst.
    rewrite Z.compare_refl. simpl.
    destruct (Z.compare c1 c2) eqn:Ec12, (Z.compare c2 c3) eqn:Ec23; simpl in *;
      try discriminate.
    + apply z_cmp_eq in Ec12. apply z_cmp_eq in Ec23. subst.
      rewrite Z.compare_refl. simpl. eapply z_cmp_trans; eassumption.
    + apply z_cmp_eq in Ec12. subst. rewrite Ec23. reflexivity.
    + apply z_cmp_eq in Ec23. subst. rewrite Ec12. reflexivity.
    + rewrite (z_cmp_trans _ _ _ Ec12 Ec23). reflexivity.
  - apply z_cmp_eq in El12. subst. rewrite El23. reflexivity.
  - apply z_cmp_eq in El23. subst. rewrite El12. reflexivity.
  - rewrite (z_cmp_trans _ _ _ El12 El23). reflexivity.
Qed.

Lemma cmp_lex_trans_gen : forall A B (ca : A -> A -> comparison) (cb : B -> B -> comparison),
  (forall x y, ca x y = Eq <-> x = y) ->
  (forall x y z, ca x y = Lt -> ca y z = Lt -> ca x z = Lt) ->
  (forall x y z, cb x y = Lt -> cb y z = Lt -> cb x z = Lt) ->
  forall x1 y1 x2 y2 x3 y3,
    cmp_lex (ca x1 x2) (cb y1 y2) = Lt ->
    cmp_lex (ca x2 x3) (cb y2 y3) = Lt ->
    cmp_lex (ca x1 x3) (cb y1 y3) = Lt.
Proof.
  intros A B ca cb Hae Hat Hbt x1 y1 x2 y2 x3 y3 H1 H2.
  destruct (ca x1 x2) eqn:E12, (ca x2 x3) eqn:E23; simpl in *; try discriminate.
  - apply Hae in E12. apply Hae in E23. subst.
    assert (Hxx : ca x3 x3 = Eq) by (apply Hae; reflexivity).
    rewrite Hxx. simpl. eapply Hbt; eassumption.
  - apply Hae in E12. subst. rewrite E23. reflexivity.
  - apply Hae in E23. subst. rewrite E12. reflexivity.
  - rewrite (Hat _ _ _ E12 E23). reflexivity.
Qed.

Theorem part_key_compare_eq : forall k1 k2,
  part_key_compare k1 k2 = Eq <-> k1 = k2.
Proof.
  intros [r1 b1 l1 s1 ret1] [r2 b2 l2 s2 ret2].
  unfold part_key_compare. simpl.
  rewrite !cmp_lex_eq.
  rewrite cmp_list_eq by exact loop_marker_compare_eq.
  rewrite cmp_list_eq by (apply cmp_pair_eq; exact z_cmp_eq).
  rewrite cmp_list_eq by exact z_cmp_eq.
  rewrite cmp_option_eq by (apply cmp_pair_eq; exact z_cmp_eq).
  rewrite cmp_option_eq by exact z_cmp_eq.
  split.
  - intros (E1 & E2 & E3 & E4 & E5). subst. reflexivity.
  - intro E. inversion E; subst. repeat split; reflexivity.
Qed.

Theorem part_key_compare_refl : forall k, part_key_compare k k = Eq.
Proof. intros k. apply part_key_compare_eq. reflexivity. Qed.

Theorem part_key_compare_antisym : forall k1 k2,
  CompOpp (part_key_compare k1 k2) = part_key_compare k2 k1.
Proof.
  intros [r1 b1 l1 s1 ret1] [r2 b2 l2 s2 ret2].
  unfold part_key_compare. simpl.
  apply cmp_lex_antisym; [apply cmp_list_antisym; exact loop_marker_compare_antisym |].
  apply cmp_lex_antisym;
    [apply cmp_list_antisym; apply cmp_pair_antisym; exact z_cmp_antisym |].
  apply cmp_lex_antisym; [apply cmp_list_antisym; exact z_cmp_antisym |].
  apply cmp_lex_antisym;
    [apply cmp_option_antisym; apply cmp_pair_antisym; exact z_cmp_antisym |].
  apply cmp_option_antisym; exact z_cmp_antisym.
Qed.

Theorem part_key_compare_trans : forall k1 k2 k3,
  part_key_compare k1 k2 = Lt -> part_key_compare k2 k3 = Lt ->
  part_key_compare k1 k3 = Lt.
Proof.
  intros [r1 b1 l1 s1 ret1] [r2 b2 l2 s2 ret2] [r3 b3 l3 s3 ret3].
  unfold part_key_compare. simpl.
  set (cl := cmp_list loop_marker_compare).
  set (cs := cmp_list (cmp_pair Z.compare Z.compare)).
  set (cb := cmp_list Z.compare).
  set (cr := cmp_option (cmp_pair Z.compare Z.compare)).
  set (cret := cmp_option Z.compare).
  assert (Hle : forall x y, cl x y = Eq <-> x = y)
    by (apply cmp_list_eq; exact loop_marker_compare_eq).
  assert (Hlt : forall x y z, cl x y = Lt -> cl y z = Lt -> cl x z = Lt)
    by (apply cmp_list_trans; [exact loop_marker_compare_eq | exact loop_marker_compare_trans]).
  assert (Hse : forall x y, cs x y = Eq <-> x = y)
    by (apply cmp_list_eq; apply cmp_pair_eq; exact z_cmp_eq).
  assert (Hst : forall x y z, cs x y = Lt -> cs y z = Lt -> cs x z = Lt)
    by (apply cmp_list_trans;
        [apply cmp_pair_eq; exact z_cmp_eq |
         apply cmp_pair_trans; [exact z_cmp_eq | exact z_cmp_trans | exact z_cmp_trans]]).
  assert (Hbe : forall x y, cb x y = Eq <-> x = y)
    by (apply cmp_list_eq; exact z_cmp_eq).
  assert (Hbt : forall x y z, cb x y = Lt -> cb y z = Lt -> cb x z = Lt)
    by (apply cmp_list_trans; [exact z_cmp_eq | exact z_cmp_trans]).
  assert (Hre : forall x y, cr x y = Eq <-> x = y)
    by (apply cmp_option_eq; apply cmp_pair_eq; exact z_cmp_eq).
  assert (Hrt : forall x y z, cr x y = Lt -> cr y z = Lt -> cr x z = Lt)
    by (apply cmp_option_trans;
        apply cmp_pair_trans; [exact z_cmp_eq | exact z_cmp_trans | exact z_cmp_trans]).
  assert (Hrett : forall x y z, cret x y = Lt -> cret y z = Lt -> cret x z = Lt)
    by (apply cmp_option_trans; exact z_cmp_trans).
  intros H1 H2.
  destruct (cl l1 l2) eqn:El12, (cl l2 l3) eqn:El23; simpl in *; try discriminate.
  - apply Hle in El12. apply Hle in El23. subst.
    assert (El : cl l3 l3 = Eq) by (apply Hle; reflexivity). rewrite El. simpl.
    destruct (cs s1 s2) eqn:Es12, (cs s2 s3) eqn:Es23; simpl in *; try discriminate.
    + apply Hse in Es12. apply Hse in Es23. subst.
      assert (Es : cs s3 s3 = Eq) by (apply Hse; reflexivity). rewrite Es. simpl.
      destruct (cb b1 b2) eqn:Eb12, (cb b2 b3) eqn:Eb23; simpl in *; try discriminate.
      * apply Hbe in Eb12. apply Hbe in Eb23. subst.
        assert (Eb : cb b3 b3 = Eq) by (apply Hbe; reflexivity). rewrite Eb. simpl.
        destruct (cr r1 r2) eqn:Er12, (cr r2 r3) eqn:Er23; simpl in *; try discriminate.
        -- apply Hre in Er12. apply Hre in Er23. subst.
           assert (Er : cr r3 r3 = Eq) by (apply Hre; reflexivity). rewrite Er. simpl.
           eapply Hrett; eassumption.
        -- apply Hre in Er12. subst. rewrite Er23. reflexivity.
        -- apply Hre in Er23. subst. rewrite Er12. reflexivity.
        -- rewrite (Hrt _ _ _ Er12 Er23). reflexivity.
      * apply Hbe in Eb12. subst. rewrite Eb23. reflexivity.
      * apply Hbe in Eb23. subst. rewrite Eb12. reflexivity.
      * rewrite (Hbt _ _ _ Eb12 Eb23). reflexivity.
    + apply Hse in Es12. subst. rewrite Es23. reflexivity.
    + apply Hse in Es23. subst. rewrite Es12. reflexivity.
    + rewrite (Hst _ _ _ Es12 Es23). reflexivity.
  - apply Hle in El12. subst. rewrite El23. reflexivity.
  - apply Hle in El23. subst. rewrite El12. reflexivity.
  - rewrite (Hlt _ _ _ El12 El23). reflexivity.
Qed.

Theorem part_key_eqb_spec : forall k1 k2,
  part_key_eqb k1 k2 = true <-> k1 = k2.
Proof.
  intros k1 k2. unfold part_key_eqb.
  destruct (part_key_compare k1 k2) eqn:E; split; intro H;
    try discriminate; try reflexivity.
  - apply part_key_compare_eq. exact E.
  - subst. rewrite part_key_compare_refl in E. discriminate.
  - subst. rewrite part_key_compare_refl in E. discriminate.
Qed.

Theorem part_key_ltb_irrefl : forall k, part_key_ltb k k = false.
Proof.
  intros k. unfold part_key_ltb. rewrite part_key_compare_refl. reflexivity.
Qed.

Theorem part_key_ltb_trans : forall k1 k2 k3,
  part_key_ltb k1 k2 = true -> part_key_ltb k2 k3 = true ->
  part_key_ltb k1 k3 = true.
Proof.
  intros k1 k2 k3 H1 H2. unfold part_key_ltb in *.
  destruct (part_key_compare k1 k2) eqn:E1; try discriminate.
  destruct (part_key_compare k2 k3) eqn:E2; try discriminate.
  rewrite (part_key_compare_trans _ _ _ E1 E2). reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Partitioning directives, widening config, and policies         *)
(** ========================================================================= *)

(** [-eva-split-return] mode mirroring [Split_return.t]. *)
Inductive split_return_mode : Type :=
| SRNone
| SRAuto
| SRFull
| SRValues (vs : list Z).

(** Partitioning directives matching ACSL / CLI annotations:
    - [PDSlevel n]: [//@ slevel n;]
    - [PDMergeAll]: [//@ slevel merge;]
    - [PDSplit id lim]: [//@ split expr;] with cardinality cap [lim]
    - [PDMerge id]: [//@ merge expr;]
    - [PDUnroll lid n]: [//@ loop unroll n;]
    - [PDMergeAfterLoop lid]: merge loop-unrolling keys on loop exit
    - [PDSplitReturn m]: [-eva-split-return] mode. *)
Inductive part_directive : Type :=
| PDSlevel (n : Z)
| PDMergeAll
| PDSplit (split_id : Z) (limit : Z)
| PDMerge (split_id : Z)
| PDUnroll (loop_id : Z) (n : Z)
| PDMergeAfterLoop (loop_id : Z)
| PDSplitReturn (mode : split_return_mode).

(** Widening configuration for Bourdoncle WTO iteration:
    - [wc_delay]: [-eva-widening-delay] (plain joins before first widening);
    - [wc_period]: [-eva-widening-period] (iterations between widenings;
      clamped to >= 1 in the iterator);
    - [wc_hints]: static widening hints;
    - [wc_wfuel]: ascending iteration budget;
    - [wc_nfuel]: descending (narrowing) iteration budget. *)
Record widen_config : Type := mk_widen_config {
  wc_delay : nat;
  wc_period : nat;
  wc_hints : list Z;
  wc_wfuel : nat;
  wc_nfuel : nat
}.

Definition default_widen_config : widen_config :=
  mk_widen_config 3%nat 1%nat [] 16%nat 2%nat.

(** Combined partitioning policy for an analysis pass. *)
Record part_policy : Type := mk_part_policy {
  pp_slevel : nat;
  pp_merge_after_loop : bool;
  pp_history_size : nat;
  pp_auto_unroll_limit : nat;
  pp_split_return : split_return_mode;
  pp_widen : widen_config
}.

Definition default_part_policy : part_policy :=
  mk_part_policy 0%nat false 0%nat 0%nat SRNone default_widen_config.

(** ========================================================================= *)
(** Section 3: Partitioned Store, Flow, and Outcomes                          *)
(** ========================================================================= *)

Definition bucket_list : Type := list (part_key * abs_state).

(** Partitioned store at a program point (mirrors [Trace_partitioning.store]):
    buckets are kept in strictly ascending [part_key_compare] order with no
    [ASBottom] entries, plus accumulated alarms. *)
Record pstore : Type := mk_pstore {
  ps_buckets : bucket_list;
  ps_alarms : alarmset
}.

(** Partitioned flow along a CFG edge (mirrors [Partition.Flow.t]):
    buckets in strictly ascending [part_key_compare] order with no [ASBottom]
    entries, plus accumulated alarms. *)
Record pflow : Type := mk_pflow {
  pf_buckets : bucket_list;
  pf_alarms : alarmset
}.

(** Partitioned statement outcome lifting [EngineTypes.abs_out]. *)
Record pout : Type := mk_pout {
  po_normal : pflow;
  po_break : pflow;
  po_continue : pflow;
  po_return : pflow;
  po_alarms : alarmset
}.

Definition pout_channel (po : pout) (out : ClightBigstep.outcome) : pflow :=
  match out with
  | Out_normal => po_normal po
  | Out_break => po_break po
  | Out_continue => po_continue po
  | Out_return _ => po_return po
  end.

(** Strict sortedness of key lists under [part_key_compare]. *)
Fixpoint sorted_pkeys {A : Type} (m : list (part_key * A)) : Prop :=
  match m with
  | [] => True
  | (k, _) :: r =>
      match r with
      | [] => True
      | (k', _) :: _ => part_key_compare k k' = Lt /\ sorted_pkeys r
      end
  end.

Definition wf_buckets (ax : actx) (bs : bucket_list) : Prop :=
  sorted_pkeys bs /\
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) bs.

Definition wf_pstore (ax : actx) (ps : pstore) : Prop :=
  wf_buckets ax (ps_buckets ps) /\ wf_alarmset (ps_alarms ps).

Definition wf_pflow (ax : actx) (pf : pflow) : Prop :=
  wf_buckets ax (pf_buckets pf) /\ wf_alarmset (pf_alarms pf).

Definition wf_pout (ax : actx) (po : pout) : Prop :=
  wf_pflow ax (po_normal po) /\
  wf_pflow ax (po_break po) /\
  wf_pflow ax (po_continue po) /\
  wf_pflow ax (po_return po) /\
  wf_alarmset (po_alarms po).

(** Generic bucket-union concretization: a concrete state belongs to a
    partitioned bucket list iff it belongs to at least one bucket. *)
Definition buckets_exists (P : abs_state -> Prop) (bs : bucket_list) : Prop :=
  exists k st, In (k, st) bs /\ P st.

Definition gamma_buckets (ax : actx) (bs : bucket_list) (c : conc_state) : Prop :=
  buckets_exists (fun st => gamma_state ax st c) bs.

Definition gamma_pstore (ax : actx) (ps : pstore) (c : conc_state) : Prop :=
  gamma_buckets ax (ps_buckets ps) c.

Definition gamma_pflow (ax : actx) (pf : pflow) (c : conc_state) : Prop :=
  gamma_buckets ax (pf_buckets pf) c.

Definition gamma_pout (ax : actx) (po : pout) (out : ClightBigstep.outcome)
  (c : conc_state) : Prop :=
  gamma_pflow ax (pout_channel po out) c.

(** Parameterized concretization form for generic bridges. *)
Definition gamma_pstore_gen (G : abs_state -> conc_state -> Prop)
  (ps : pstore) (c : conc_state) : Prop :=
  buckets_exists (fun st => G st c) (ps_buckets ps).

Definition gamma_pflow_gen (G : abs_state -> conc_state -> Prop)
  (pf : pflow) (c : conc_state) : Prop :=
  buckets_exists (fun st => G st c) (pf_buckets pf).

Theorem gamma_pstore_as_gen : forall ax ps c,
  gamma_pstore ax ps c <-> gamma_pstore_gen (gamma_state ax) ps c.
Proof. intros ax ps c. reflexivity. Qed.

Theorem gamma_pflow_as_gen : forall ax pf c,
  gamma_pflow ax pf c <-> gamma_pflow_gen (gamma_state ax) pf c.
Proof. intros ax pf c. reflexivity. Qed.

(** ========================================================================= *)
(** Section 4: Loop-unroll bound AST & decisions                              *)
(** ========================================================================= *)

Inductive cmp_dir : Type :=
| CmpLt
| CmpLe
| CmpGt
| CmpGe
| CmpNe.

Inductive counter_kind : Type :=
| CKTemp (id : Z)
| CKVar (id : Z).

(** Loop body side-effect summary mirroring [Auto_loop_unroll.loop_effect]. *)
Record loop_effect : Type := mk_loop_effect {
  le_written : list Z;
  le_pointer_writes : bool;
  le_has_call : bool;
  le_has_asm : bool;
  le_volatile : list Z;
  le_addrof : list Z
}.

(** Syntactic/semantic loop-bound candidate specification for
    [-eva-auto-loop-unroll]. *)
Record loop_bound_spec : Type := mk_loop_bound_spec {
  lbs_counter : counter_kind;
  lbs_init : Z;
  lbs_bound : Z;
  lbs_step : Z;
  lbs_cmp : cmp_dir;
  lbs_bits : Z;
  lbs_signed : bool;
  lbs_is_volatile : bool;
  lbs_may_alias : bool;
  lbs_inner_modified : bool
}.

Inductive unroll_decision : Type :=
| UDNoUnroll
| UDUnroll (k : nat).

(** ========================================================================= *)
(** Section 5: Bourdoncle WTO component tree & widening state                 *)
(** ========================================================================= *)

(** Bourdoncle Weak Topological Ordering ([fclib/utils/wto.ml]):
    a hierarchical decomposition of a CFG into vertices and strongly
    connected components headed by a widening point. *)
Inductive wto_elem (N : Type) : Type :=
| WTOVertex (v : N)
| WTOComponent (head : N) (body : list (wto_elem N)).

Arguments WTOVertex {N} _.
Arguments WTOComponent {N} _ _.

Definition wto (N : Type) : Type := list (wto_elem N).

(** Per-key widening state mirroring [Trace_partitioning.widening_state]. *)
Record key_widen_state : Type := mk_key_widen_state {
  kws_widened : option abs_state;
  kws_previous : abs_state;
  kws_counter : nat;
  kws_steps : nat
}.

Definition widen_table : Type := list (part_key * key_widen_state).

(** Per-head WTO iteration state tracking iteration count, current head
    partitioned store, per-key widening table, and dynamic hints. *)
Record head_widen_state : Type := mk_head_widen_state {
  hws_iter : nat;
  hws_store : pstore;
  hws_table : widen_table;
  hws_hints : list Z
}.

(** Structural size of a WTO element/list (useful for induction). *)
Fixpoint wto_elem_size {N : Type} (e : wto_elem N) : nat :=
  match e with
  | WTOVertex _ => 1%nat
  | WTOComponent _ body =>
      S (fold_right (fun x acc => (wto_elem_size x + acc)%nat) 0%nat body)
  end.

Definition wto_size {N : Type} (w : wto N) : nat :=
  fold_right (fun x acc => (wto_elem_size x + acc)%nat) 0%nat w.

Theorem wto_elem_size_pos : forall N (e : wto_elem N), (1 <= wto_elem_size e)%nat.
Proof. intros N [v | h body]; simpl; lia. Qed.
