From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates.
Open Scope Z_scope.

(** * Lattice, Order, and Algebraic Laws for Verified Patricia Trees

    Every structural equality theorem ([pt_join_comm], [pt_join_assoc],
    [pt_join_idem], [pt_inter_comm], [pt_inter_assoc], [pt_inter_idem],
    [pt_is_included_antisym], [pt_compare_eq_iff]) yields literal Rocq
    equality [=] via [wf_ptree_canonical]. All laws hold parametrically for
    any sound [fast_eq] and [val_fast_eq] callbacks. *)

(** * Inclusion Partial Order *)

Theorem pt_is_included_refl : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  wf_ptree t ->
  pt_is_included fast_eq val_fast_eq val_le t t = true.
Proof.
  intros V fast_eq val_fast_eq val_le t Hfeq Hvfeq Hrefl Hwf.
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t t Hwf Hwf)).
  intros k v1 E1. exists v1. split; [exact E1 | apply Hrefl].
Qed.

Theorem pt_is_included_antisym : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall v1 v2, val_le v1 v2 = true -> val_le v2 v1 = true -> v1 = v2) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le t1 t2 = true ->
  pt_is_included fast_eq val_fast_eq val_le t2 t1 = true ->
  t1 = t2.
Proof.
  intros V fast_eq val_fast_eq val_le t1 t2 Hfeq Hvfeq Hrefl Hanti H1 H2 H12 H21.
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t1 t2 H1 H2) in H12.
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t2 t1 H2 H1) in H21.
  apply wf_ptree_canonical; [exact H1 | exact H2 |].
  intro k.
  destruct (pt_find k t1) as [v1|] eqn:E1; destruct (pt_find k t2) as [v2|] eqn:E2.
  - destruct (H12 k v1 E1) as [v2' [E2' Hle12]].
    destruct (H21 k v2 E2) as [v1' [E1' Hle21]].
    rewrite E2 in E2'. inversion E2'; subst v2'.
    rewrite E1 in E1'. inversion E1'; subst v1'.
    f_equal. apply Hanti; assumption.
  - destruct (H12 k v1 E1) as [v2 [E2' _]]. congruence.
  - destruct (H21 k v2 E2) as [v1 [E1' _]]. congruence.
  - reflexivity.
Qed.

Theorem pt_is_included_trans : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool) (t1 t2 t3 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall v1 v2 v3, val_le v1 v2 = true -> val_le v2 v3 = true -> val_le v1 v3 = true) ->
  wf_ptree t1 -> wf_ptree t2 -> wf_ptree t3 ->
  pt_is_included fast_eq val_fast_eq val_le t1 t2 = true ->
  pt_is_included fast_eq val_fast_eq val_le t2 t3 = true ->
  pt_is_included fast_eq val_fast_eq val_le t1 t3 = true.
Proof.
  intros V fast_eq val_fast_eq val_le t1 t2 t3 Hfeq Hvfeq Hrefl Htrans H1 H2 H3 H12 H23.
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t1 t2 H1 H2) in H12.
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t2 t3 H2 H3) in H23.
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl t1 t3 H1 H3)).
  intros k v1 E1.
  destruct (H12 k v1 E1) as [v2 [E2 Hle12]].
  destruct (H23 k v2 E2) as [v3 [E3 Hle23]].
  exists v3. split; [exact E3 | eapply Htrans; eauto].
Qed.

Theorem pt_is_included_empty : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  wf_ptree t ->
  pt_is_included fast_eq val_fast_eq val_le Empty t = true.
Proof.
  intros V fast_eq val_fast_eq val_le t Hfeq Hvfeq Hrefl Hwf.
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl Empty t wf_empty Hwf)).
  intros k v1 E1. discriminate.
Qed.

(** * Join-Semilattice Laws *)

Theorem pt_join_comm : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  (forall k v1 v2, decide k v1 v2 = decide k v2 v1) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_join fast_eq val_fast_eq decide t1 t2 = pt_join fast_eq val_fast_eq decide t2 t1.
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 Hfeq Hvfeq Hidem Hcomm H1 H2.
  apply wf_ptree_canonical;
    [apply wf_pt_join; assumption | apply wf_pt_join; assumption |].
  intro k.
  rewrite (pt_find_join fast_eq val_fast_eq decide t1 t2 k Hfeq Hvfeq Hidem H1 H2).
  rewrite (pt_find_join fast_eq val_fast_eq decide t2 t1 k Hfeq Hvfeq Hidem H2 H1).
  destruct (pt_find k t1) as [v1|], (pt_find k t2) as [v2|];
    try reflexivity.
  f_equal. apply Hcomm.
Qed.

Theorem pt_join_assoc : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 t3 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  (forall k v1 v2 v3, decide k (decide k v1 v2) v3 = decide k v1 (decide k v2 v3)) ->
  wf_ptree t1 -> wf_ptree t2 -> wf_ptree t3 ->
  pt_join fast_eq val_fast_eq decide (pt_join fast_eq val_fast_eq decide t1 t2) t3 =
  pt_join fast_eq val_fast_eq decide t1 (pt_join fast_eq val_fast_eq decide t2 t3).
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 t3 Hfeq Hvfeq Hidem Hassoc H1 H2 H3.
  assert (H12 : wf_ptree (pt_join fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_join; assumption).
  assert (H23 : wf_ptree (pt_join fast_eq val_fast_eq decide t2 t3)) by (apply wf_pt_join; assumption).
  apply wf_ptree_canonical; [apply wf_pt_join; assumption | apply wf_pt_join; assumption |].
  intro k.
  rewrite (pt_find_join _ _ _ _ t3 k Hfeq Hvfeq Hidem H12 H3).
  rewrite (pt_find_join _ _ _ t1 _ k Hfeq Hvfeq Hidem H1 H23).
  rewrite (pt_find_join _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2).
  rewrite (pt_find_join _ _ _ t2 t3 k Hfeq Hvfeq Hidem H2 H3).
  destruct (pt_find k t1), (pt_find k t2), (pt_find k t3);
    try reflexivity; f_equal; apply Hassoc.
Qed.

Theorem pt_join_idem : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  wf_ptree t ->
  pt_join fast_eq val_fast_eq decide t t = t.
Proof.
  intros V fast_eq val_fast_eq decide t Hfeq Hvfeq Hidem Hwf.
  apply wf_ptree_canonical; [apply wf_pt_join; assumption | exact Hwf |].
  intro k. rewrite (pt_find_join _ _ _ t t k Hfeq Hvfeq Hidem Hwf Hwf).
  destruct (pt_find k t) as [v|]; [f_equal; apply Hidem | reflexivity].
Qed.

Theorem pt_join_empty_l : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  wf_ptree t ->
  pt_join fast_eq val_fast_eq decide Empty t = t.
Proof.
  intros V fast_eq val_fast_eq decide t Hfeq Hvfeq Hidem Hwf.
  apply wf_ptree_canonical; [apply wf_pt_join; try assumption; constructor | exact Hwf |].
  intro k. rewrite (pt_find_join _ _ _ Empty t k Hfeq Hvfeq Hidem wf_empty Hwf).
  destruct (pt_find k t); reflexivity.
Qed.

Theorem pt_join_empty_r : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = v) ->
  wf_ptree t ->
  pt_join fast_eq val_fast_eq decide t Empty = t.
Proof.
  intros V fast_eq val_fast_eq decide t Hfeq Hvfeq Hidem Hwf.
  apply wf_ptree_canonical; [apply wf_pt_join; try assumption; constructor | exact Hwf |].
  intro k. rewrite (pt_find_join _ _ _ t Empty k Hfeq Hvfeq Hidem Hwf wf_empty).
  destruct (pt_find k t); reflexivity.
Qed.

Theorem pt_join_upper_l : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v, decide k v v = v) ->
  (forall k v1 v2, val_le v1 (decide k v1 v2) = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le t1 (pt_join fast_eq val_fast_eq decide t1 t2) = true.
Proof.
  intros V fast_eq val_fast_eq val_le decide t1 t2 Hfeq Hvfeq Hrefl Hidem Hub H1 H2.
  assert (Hj : wf_ptree (pt_join fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_join; assumption).
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ H1 Hj)).
  intros k v1 E1.
  rewrite (pt_find_join _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2).
  rewrite E1. destruct (pt_find k t2) as [v2|].
  - exists (decide k v1 v2). split; [reflexivity | apply Hub].
  - exists v1. split; [reflexivity | apply Hrefl].
Qed.

Theorem pt_join_upper_r : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v, decide k v v = v) ->
  (forall k v1 v2, val_le v2 (decide k v1 v2) = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le t2 (pt_join fast_eq val_fast_eq decide t1 t2) = true.
Proof.
  intros V fast_eq val_fast_eq val_le decide t1 t2 Hfeq Hvfeq Hrefl Hidem Hub H1 H2.
  assert (Hj : wf_ptree (pt_join fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_join; assumption).
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ H2 Hj)).
  intros k v2 E2.
  rewrite (pt_find_join _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2).
  rewrite E2. destruct (pt_find k t1) as [v1|].
  - exists (decide k v1 v2). split; [reflexivity | apply Hub].
  - exists v2. split; [reflexivity | apply Hrefl].
Qed.

Theorem pt_join_lub : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (decide : Z -> V -> V -> V) (t1 t2 u : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v, decide k v v = v) ->
  (forall k v1 v2 w, val_le v1 w = true -> val_le v2 w = true -> val_le (decide k v1 v2) w = true) ->
  wf_ptree t1 -> wf_ptree t2 -> wf_ptree u ->
  pt_is_included fast_eq val_fast_eq val_le t1 u = true ->
  pt_is_included fast_eq val_fast_eq val_le t2 u = true ->
  pt_is_included fast_eq val_fast_eq val_le (pt_join fast_eq val_fast_eq decide t1 t2) u = true.
Proof.
  intros V fast_eq val_fast_eq val_le decide t1 t2 u Hfeq Hvfeq Hrefl Hidem Hlub H1 H2 Hu H1u H2u.
  assert (Hj : wf_ptree (pt_join fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_join; assumption).
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ H1 Hu) in H1u.
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ H2 Hu) in H2u.
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hj Hu)).
  intros k v Ef.
  rewrite (pt_find_join _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2) in Ef.
  destruct (pt_find k t1) as [v1|] eqn:E1; destruct (pt_find k t2) as [v2|] eqn:E2.
  - inversion Ef; subst v.
    destruct (H1u k v1 E1) as [w1 [Ew1 Hle1]].
    destruct (H2u k v2 E2) as [w2 [Ew2 Hle2]].
    rewrite Ew1 in Ew2. inversion Ew2; subst w2.
    exists w1. split; [exact Ew1 | apply Hlub; assumption].
  - inversion Ef; subst v. apply H1u. exact E1.
  - inversion Ef; subst v. apply H2u. exact E2.
  - discriminate.
Qed.

(** * Meet-Semilattice Laws ([pt_inter]) *)

Theorem pt_inter_comm : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = Some v) ->
  (forall k v1 v2, decide k v1 v2 = decide k v2 v1) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_inter fast_eq val_fast_eq decide t1 t2 = pt_inter fast_eq val_fast_eq decide t2 t1.
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 Hfeq Hvfeq Hidem Hcomm H1 H2.
  apply wf_ptree_canonical; [apply wf_pt_inter; assumption | apply wf_pt_inter; assumption |].
  intro k.
  rewrite (pt_find_inter _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2).
  rewrite (pt_find_inter _ _ _ t2 t1 k Hfeq Hvfeq Hidem H2 H1).
  destruct (pt_find k t1), (pt_find k t2); try reflexivity.
  apply Hcomm.
Qed.

Theorem pt_inter_assoc : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 t3 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = Some v) ->
  (forall k v1 v2 v3,
     match decide k v1 v2 with Some v12 => decide k v12 v3 | None => None end =
     match decide k v2 v3 with Some v23 => decide k v1 v23 | None => None end) ->
  wf_ptree t1 -> wf_ptree t2 -> wf_ptree t3 ->
  pt_inter fast_eq val_fast_eq decide (pt_inter fast_eq val_fast_eq decide t1 t2) t3 =
  pt_inter fast_eq val_fast_eq decide t1 (pt_inter fast_eq val_fast_eq decide t2 t3).
Proof.
  intros V fast_eq val_fast_eq decide t1 t2 t3 Hfeq Hvfeq Hidem Hassoc H1 H2 H3.
  assert (H12 : wf_ptree (pt_inter fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_inter; assumption).
  assert (H23 : wf_ptree (pt_inter fast_eq val_fast_eq decide t2 t3)) by (apply wf_pt_inter; assumption).
  apply wf_ptree_canonical; [apply wf_pt_inter; assumption | apply wf_pt_inter; assumption |].
  intro k.
  rewrite (pt_find_inter _ _ _ _ t3 k Hfeq Hvfeq Hidem H12 H3).
  rewrite (pt_find_inter _ _ _ t1 _ k Hfeq Hvfeq Hidem H1 H23).
  rewrite (pt_find_inter _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2).
  rewrite (pt_find_inter _ _ _ t2 t3 k Hfeq Hvfeq Hidem H2 H3).
  destruct (pt_find k t1) as [v1|], (pt_find k t2) as [v2|], (pt_find k t3) as [v3|];
    try reflexivity.
  - apply Hassoc.
  - destruct (decide k v1 v2); reflexivity.
Qed.

Theorem pt_inter_idem : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall k v, decide k v v = Some v) ->
  wf_ptree t ->
  pt_inter fast_eq val_fast_eq decide t t = t.
Proof.
  intros V fast_eq val_fast_eq decide t Hfeq Hvfeq Hidem Hwf.
  apply wf_ptree_canonical; [apply wf_pt_inter; assumption | exact Hwf |].
  intro k. rewrite (pt_find_inter _ _ _ t t k Hfeq Hvfeq Hidem Hwf Hwf).
  destruct (pt_find k t) as [v|]; [apply Hidem | reflexivity].
Qed.

Theorem pt_inter_lower_l : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v, decide k v v = Some v) ->
  (forall k v1 v2 w, decide k v1 v2 = Some w -> val_le w v1 = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le (pt_inter fast_eq val_fast_eq decide t1 t2) t1 = true.
Proof.
  intros V fast_eq val_fast_eq val_le decide t1 t2 Hfeq Hvfeq Hrefl Hidem Hlb H1 H2.
  assert (Hi : wf_ptree (pt_inter fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_inter; assumption).
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hi H1)).
  intros k w Ef.
  rewrite (pt_find_inter _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2) in Ef.
  destruct (pt_find k t1) as [v1|] eqn:E1; [| discriminate].
  destruct (pt_find k t2) as [v2|] eqn:E2; [| discriminate].
  exists v1. split; [reflexivity | eapply Hlb; eauto].
Qed.

Theorem pt_inter_lower_r : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v, decide k v v = Some v) ->
  (forall k v1 v2 w, decide k v1 v2 = Some w -> val_le w v2 = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le (pt_inter fast_eq val_fast_eq decide t1 t2) t2 = true.
Proof.
  intros V fast_eq val_fast_eq val_le decide t1 t2 Hfeq Hvfeq Hrefl Hidem Hlb H1 H2.
  assert (Hi : wf_ptree (pt_inter fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_inter; assumption).
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hi H2)).
  intros k w Ef.
  rewrite (pt_find_inter _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2) in Ef.
  destruct (pt_find k t1) as [v1|] eqn:E1; [| discriminate].
  destruct (pt_find k t2) as [v2|] eqn:E2; [| discriminate].
  exists v2. split; [reflexivity | eapply Hlb; eauto].
Qed.

Theorem pt_inter_glb : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (decide : Z -> V -> V -> option V) (t1 t2 u : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v, decide k v v = Some v) ->
  (forall k v1 v2 w, val_le w v1 = true -> val_le w v2 = true ->
     exists m, decide k v1 v2 = Some m /\ val_le w m = true) ->
  wf_ptree t1 -> wf_ptree t2 -> wf_ptree u ->
  pt_is_included fast_eq val_fast_eq val_le u t1 = true ->
  pt_is_included fast_eq val_fast_eq val_le u t2 = true ->
  pt_is_included fast_eq val_fast_eq val_le u (pt_inter fast_eq val_fast_eq decide t1 t2) = true.
Proof.
  intros V fast_eq val_fast_eq val_le decide t1 t2 u Hfeq Hvfeq Hrefl Hidem Hglb H1 H2 Hu Hu1 Hu2.
  assert (Hi : wf_ptree (pt_inter fast_eq val_fast_eq decide t1 t2)) by (apply wf_pt_inter; assumption).
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hu H1) in Hu1.
  rewrite (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hu H2) in Hu2.
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hu Hi)).
  intros k w Ew.
  destruct (Hu1 k w Ew) as [v1 [E1 Hle1]].
  destruct (Hu2 k w Ew) as [v2 [E2 Hle2]].
  destruct (Hglb k v1 v2 w Hle1 Hle2) as [m [Hm Hlem]].
  exists m. split.
  - rewrite (pt_find_inter _ _ _ t1 t2 k Hfeq Hvfeq Hidem H1 H2).
    rewrite E1, E2. exact Hm.
  - exact Hlem.
Qed.

(** * Widening Upper-Bound Soundness *)

Theorem pt_widen_upper_l : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (widen_val : Z -> V -> V -> V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v1 v2, val_le v1 (widen_val k v1 v2) = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le t1 (pt_widen fast_eq val_fast_eq widen_val t1 t2) = true.
Proof.
  intros V fast_eq val_fast_eq val_le widen_val t1 t2 Hfeq Hvfeq Hrefl Hwub H1 H2.
  destruct (pt_widen_hc_spec (fun x => x) fast_eq val_fast_eq widen_val
              (fun _ => eq_refl) Hfeq Hvfeq t1 t2 H1 H2) as [Hw Hfind].
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ H1 Hw)).
  intros k v1 E1.
  specialize (Hfind k). rewrite E1 in Hfind.
  destruct (pt_find k t2) as [v2|].
  - destruct Hfind as [Hwid | [Heq Hsame]].
    + exists (widen_val k v1 v2). split; [exact Hwid | apply Hwub].
    + exists v1. split; [exact Hsame | apply Hrefl].
  - exists v1. split; [exact Hfind | apply Hrefl].
Qed.

Theorem pt_widen_upper_r : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool)
    (widen_val : Z -> V -> V -> V) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  (forall k v1 v2, val_le v2 (widen_val k v1 v2) = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le t2 (pt_widen fast_eq val_fast_eq widen_val t1 t2) = true.
Proof.
  intros V fast_eq val_fast_eq val_le widen_val t1 t2 Hfeq Hvfeq Hrefl Hwub H1 H2.
  destruct (pt_widen_hc_spec (fun x => x) fast_eq val_fast_eq widen_val
              (fun _ => eq_refl) Hfeq Hvfeq t1 t2 H1 H2) as [Hw Hfind].
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ H2 Hw)).
  intros k v2 E2.
  specialize (Hfind k). rewrite E2 in Hfind.
  destruct (pt_find k t1) as [v1|].
  - destruct Hfind as [Hwid | [Heq Hsame]].
    + exists (widen_val k v1 v2). split; [exact Hwid | apply Hwub].
    + subst v2. exists v1. split; [exact Hsame | apply Hrefl].
  - exists v2. split; [exact Hfind | apply Hrefl].
Qed.

(** * Difference Laws *)

Theorem pt_diff_self_empty : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (t : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_ptree t ->
  pt_diff fast_eq t t = Empty.
Proof.
  intros V fast_eq t Hfeq Hwf.
  apply wf_ptree_canonical; [apply wf_pt_diff; assumption | constructor |].
  intro k. rewrite (pt_find_diff fast_eq t t k Hfeq Hwf Hwf).
  destruct (pt_find k t); reflexivity.
Qed.

Theorem pt_diff_disjoint : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_intersects fast_eq (pt_diff fast_eq t1 t2) t2 = false.
Proof.
  intros V fast_eq t1 t2 Hfeq H1 H2.
  assert (Hd : wf_ptree (pt_diff fast_eq t1 t2)) by (apply wf_pt_diff; assumption).
  destruct (pt_intersects fast_eq (pt_diff fast_eq t1 t2) t2) eqn:E; [| reflexivity].
  apply (proj1 (pt_intersects_iff fast_eq Hfeq _ _ Hd H2)) in E.
  destruct E as [k [v1 [v2 [E1 E2]]]].
  rewrite (pt_find_diff fast_eq t1 t2 k Hfeq H1 H2) in E1.
  rewrite E2 in E1. discriminate.
Qed.

Theorem pt_diff_included : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_fast_eq : V -> V -> bool)
    (val_le : V -> V -> bool) (t1 t2 : ptree V),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  (forall v, val_le v v = true) ->
  wf_ptree t1 -> wf_ptree t2 ->
  pt_is_included fast_eq val_fast_eq val_le (pt_diff fast_eq t1 t2) t1 = true.
Proof.
  intros V fast_eq val_fast_eq val_le t1 t2 Hfeq Hvfeq Hrefl H1 H2.
  assert (Hd : wf_ptree (pt_diff fast_eq t1 t2)) by (apply wf_pt_diff; assumption).
  apply (proj2 (pt_is_included_iff fast_eq val_fast_eq val_le Hfeq Hvfeq Hrefl _ _ Hd H1)).
  intros k v Ef.
  rewrite (pt_find_diff fast_eq t1 t2 k Hfeq H1 H2) in Ef.
  destruct (pt_find k t2); [discriminate |].
  exists v. split; [exact Ef | apply Hrefl].
Qed.

(** * Structural Comparison Total-Order Laws *)

Lemma pt_compare_pure_eq : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_cmp : V -> V -> comparison),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v, val_cmp v v = Eq) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_compare fast_eq val_cmp t1 t2 = pt_compare (fun _ _ => false) val_cmp t1 t2.
Proof.
  intros V fast_eq val_cmp Hfeq Hvcmp_refl t1.
  assert (Hpure_refl : forall t, pt_compare (fun _ _ => false) val_cmp t t = Eq).
  { induction t; simpl.
    - reflexivity.
    - rewrite Z.compare_refl. apply Hvcmp_refl.
    - rewrite !Z.compare_refl, IHt1, IHt2. reflexivity. }
  induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2 H1 H2.
  - simpl. destruct (fast_eq Empty t2) eqn:E; [| reflexivity].
    assert (Heq : Empty = t2) by (apply wf_ptree_canonical; [exact H1 | exact H2 | apply Hfeq; exact E]).
    subst t2. reflexivity.
  - simpl. destruct (fast_eq (Leaf k1 v1) t2) eqn:E; [| reflexivity].
    assert (Heq : Leaf k1 v1 = t2) by (apply wf_ptree_canonical; [exact H1 | exact H2 | apply Hfeq; exact E]).
    subst t2. symmetry. rewrite Z.compare_refl. apply Hvcmp_refl.
  - simpl. destruct (fast_eq (Branch p1 b1 l1 r1) t2) eqn:E.
    + assert (Heq : Branch p1 b1 l1 r1 = t2)
        by (apply wf_ptree_canonical; [exact H1 | exact H2 | apply Hfeq; exact E]).
      subst t2. symmetry. rewrite !Z.compare_refl, !Hpure_refl. reflexivity.
    + destruct t2 as [| k2 v2 | p2 b2 l2 r2]; try reflexivity.
      inversion H1 as [| ? Hne1]; subst.
      inversion Hne1 as [| ? ? ? ? ? ? ? Hwfl1 Hwfr1 ? ? ? ? ? ?]; subst.
      inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? ? ? ? Hwfl2 Hwfr2 ? ? ? ? ? ?]; subst.
      destruct (Z.compare p1 p2); try reflexivity.
      destruct (Z.compare b1 b2); try reflexivity.
      rewrite (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2)).
      destruct (pt_compare (fun _ _ => false) val_cmp l1 l2); try reflexivity.
      apply IHr1; [apply wf_some; exact Hwfr1 | apply wf_some; exact Hwfr2].
Qed.

Theorem pt_compare_eq_iff : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_cmp : V -> V -> comparison),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_cmp v1 v2 = Eq <-> v1 = v2) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_compare fast_eq val_cmp t1 t2 = Eq <-> t1 = t2.
Proof.
  intros V fast_eq val_cmp Hfeq Hveq t1 t2 H1 H2.
  assert (Hrefl : forall v, val_cmp v v = Eq) by (intro v; apply Hveq; reflexivity).
  rewrite (pt_compare_pure_eq fast_eq val_cmp Hfeq Hrefl t1 t2 H1 H2).
  clear Hfeq H1 H2.
  revert t2. induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2.
  - destruct t2; simpl; split; intro H; try reflexivity; try discriminate.
  - destruct t2 as [| k2 v2 |]; simpl; split; intro H; try discriminate.
    + destruct (Z.compare k1 k2) eqn:Ek; try discriminate.
      apply Z.compare_eq in Ek. apply Hveq in H. subst. reflexivity.
    + inversion H; subst. rewrite Z.compare_refl. apply Hrefl.
  - destruct t2 as [| | p2 b2 l2 r2]; simpl; split; intro H; try discriminate.
    + destruct (Z.compare p1 p2) eqn:Ep; try discriminate.
      destruct (Z.compare b1 b2) eqn:Eb; try discriminate.
      destruct (pt_compare (fun _ _ => false) val_cmp l1 l2) eqn:El; try discriminate.
      apply Z.compare_eq in Ep. apply Z.compare_eq in Eb.
      apply IHl1 in El. apply IHr1 in H. subst. reflexivity.
    + inversion H; subst. rewrite !Z.compare_refl.
      rewrite (proj2 (IHl1 l2) eq_refl). apply IHr1. reflexivity.
Qed.

Theorem pt_compare_antisym : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_cmp : V -> V -> comparison),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v, val_cmp v v = Eq) ->
  (forall v1 v2, val_cmp v1 v2 = CompOpp (val_cmp v2 v1)) ->
  forall t1 t2, wf_ptree t1 -> wf_ptree t2 ->
    pt_compare fast_eq val_cmp t1 t2 = CompOpp (pt_compare fast_eq val_cmp t2 t1).
Proof.
  intros V fast_eq val_cmp Hfeq Hrefl Hanti t1 t2 H1 H2.
  rewrite (pt_compare_pure_eq fast_eq val_cmp Hfeq Hrefl t1 t2 H1 H2).
  rewrite (pt_compare_pure_eq fast_eq val_cmp Hfeq Hrefl t2 t1 H2 H1).
  clear Hfeq H1 H2.
  revert t2. induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2.
  - destruct t2; reflexivity.
  - destruct t2 as [| k2 v2 |]; try reflexivity.
    simpl. rewrite (Z.compare_antisym k2 k1).
    destruct (Z.compare k2 k1); simpl; [apply Hanti | reflexivity | reflexivity].
  - destruct t2 as [| | p2 b2 l2 r2]; try reflexivity.
    simpl. rewrite (Z.compare_antisym p2 p1).
    destruct (Z.compare p2 p1); simpl; try reflexivity.
    rewrite (Z.compare_antisym b2 b1).
    destruct (Z.compare b2 b1); simpl; try reflexivity.
    rewrite (IHl1 l2).
    destruct (pt_compare (fun _ _ => false) val_cmp l2 l1); simpl; try reflexivity.
    apply IHr1.
Qed.

Theorem pt_compare_trans : forall {V : Type}
    (fast_eq : ptree V -> ptree V -> bool)
    (val_cmp : V -> V -> comparison),
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_cmp v1 v2 = Eq <-> v1 = v2) ->
  (forall v1 v2 v3, val_cmp v1 v2 = Lt -> val_cmp v2 v3 = Lt -> val_cmp v1 v3 = Lt) ->
  forall t1 t2 t3, wf_ptree t1 -> wf_ptree t2 -> wf_ptree t3 ->
    pt_compare fast_eq val_cmp t1 t2 = Lt ->
    pt_compare fast_eq val_cmp t2 t3 = Lt ->
    pt_compare fast_eq val_cmp t1 t3 = Lt.
Proof.
  intros V fast_eq val_cmp Hfeq Hveq Htrans t1 t2 t3 H1 H2 H3.
  assert (Hrefl : forall v, val_cmp v v = Eq) by (intro v; apply Hveq; reflexivity).
  rewrite (pt_compare_pure_eq fast_eq val_cmp Hfeq Hrefl t1 t2 H1 H2).
  rewrite (pt_compare_pure_eq fast_eq val_cmp Hfeq Hrefl t2 t3 H2 H3).
  rewrite (pt_compare_pure_eq fast_eq val_cmp Hfeq Hrefl t1 t3 H1 H3).
  clear Hfeq H1 H2 H3.
  assert (Heq_iff : forall a b, pt_compare (fun _ _ => false) val_cmp a b = Eq <-> a = b).
  { induction a; intros b; destruct b; simpl; split; intro H; try reflexivity; try discriminate.
    - destruct (Z.compare z z0) eqn:Ez; try discriminate.
      apply Z.compare_eq in Ez. apply Hveq in H. subst. reflexivity.
    - inversion H; subst. rewrite Z.compare_refl. apply Hrefl.
    - destruct (Z.compare z z1) eqn:Ep; try discriminate.
      destruct (Z.compare z0 z2) eqn:Eb; try discriminate.
      destruct (pt_compare (fun _ _ => false) val_cmp a1 b1) eqn:El; try discriminate.
      apply Z.compare_eq in Ep. apply Z.compare_eq in Eb.
      apply IHa1 in El. apply IHa2 in H. subst. reflexivity.
    - inversion H; subst. rewrite !Z.compare_refl, (proj2 (IHa1 b1) eq_refl). apply IHa2. reflexivity. }
  revert t2 t3. induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros t2 t3 H12 H23.
  - destruct t2, t3; simpl in *; try discriminate; reflexivity.
  - destruct t2 as [| k2 v2 |], t3 as [| k3 v3 |]; simpl in *; try discriminate; try reflexivity.
    destruct (Z.compare k1 k2) eqn:E12; try discriminate;
    destruct (Z.compare k2 k3) eqn:E23; try discriminate.
    + apply Z.compare_eq in E12. apply Z.compare_eq in E23. subst.
      rewrite Z.compare_refl. eapply Htrans; eauto.
    + apply Z.compare_eq in E12. subst. rewrite E23. reflexivity.
    + apply Z.compare_eq in E23. subst. rewrite E12. reflexivity.
    + apply Z.compare_lt_iff in E12. apply Z.compare_lt_iff in E23.
      assert (Hlt : (k1 ?= k3) = Lt) by (apply Z.compare_lt_iff; exact (Z.lt_trans k1 k2 k3 E12 E23)).
      rewrite Hlt. reflexivity.
  - destruct t2 as [| | p2 b2 l2 r2], t3 as [| | p3 b3 l3 r3]; simpl in *; try discriminate.
    destruct (Z.compare p1 p2) eqn:Ep12; try discriminate;
    destruct (Z.compare p2 p3) eqn:Ep23; try discriminate.
    + apply Z.compare_eq in Ep12. apply Z.compare_eq in Ep23. subst.
      rewrite Z.compare_refl.
      destruct (Z.compare b1 b2) eqn:Eb12; try discriminate;
      destruct (Z.compare b2 b3) eqn:Eb23; try discriminate.
      * apply Z.compare_eq in Eb12. apply Z.compare_eq in Eb23. subst.
        rewrite Z.compare_refl.
        destruct (pt_compare (fun _ _ => false) val_cmp l1 l2) eqn:El12; try discriminate;
        destruct (pt_compare (fun _ _ => false) val_cmp l2 l3) eqn:El23; try discriminate.
        -- apply Heq_iff in El12. apply Heq_iff in El23. subst.
           rewrite (proj2 (Heq_iff l3 l3) eq_refl). eapply IHr1; eauto.
        -- apply Heq_iff in El12. subst. rewrite El23. reflexivity.
        -- apply Heq_iff in El23. subst. rewrite El12. reflexivity.
        -- rewrite (IHl1 l2 l3 El12 El23). reflexivity.
      * apply Z.compare_eq in Eb12. subst. rewrite Eb23. reflexivity.
      * apply Z.compare_eq in Eb23. subst. rewrite Eb12. reflexivity.
      * apply Z.compare_lt_iff in Eb12. apply Z.compare_lt_iff in Eb23.
        assert (Hlt : (b1 ?= b3) = Lt) by (apply Z.compare_lt_iff; exact (Z.lt_trans b1 b2 b3 Eb12 Eb23)).
        rewrite Hlt. reflexivity.
    + apply Z.compare_eq in Ep12. subst. rewrite Ep23. reflexivity.
    + apply Z.compare_eq in Ep23. subst. rewrite Ep12. reflexivity.
    + apply Z.compare_lt_iff in Ep12. apply Z.compare_lt_iff in Ep23.
      assert (Hlt : (p1 ?= p3) = Lt) by (apply Z.compare_lt_iff; exact (Z.lt_trans p1 p2 p3 Ep12 Ep23)).
      rewrite Hlt. reflexivity.
Qed.
