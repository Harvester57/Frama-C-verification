(** * WgWhy3Math: remaining unproved cmath.mlw lemmas and domain-guard audits

    Frama-C 35.0~~dev (Bromine),
    [plugins/wp/share/why3/frama_c_wp/cmath.mlw].

    Stage 39 ([WrwWhy3Coll.v]) proved the twelve [ExpLog] axioms of
    [cmath.mlw] in [Stdlib.Reals] and left the remaining unproved lemmas
    ([abs_def], [sqrt_0], [sqrt_1], [sqrt_lin0], [sqrt_lin1],
    [exp_sum_opposite], [log2_increasing], [log10_increasing],
    [Pow_pos], [Pow_plus], [Pow_mult], [Pow_x_zero], [Pow_x_one],
    [Pow_one_y], [Pow_x_two], [Pow_half], [pow_from_int], [Sin_asin],
    [Cos_acos]) out of scope. This module proves every one of them in the
    same [Stdlib.Reals] model and establishes the sharpness of their
    domain guards ([0 < x < 1], [1 < x], [0 < x /\ 0 <= y], [-1 <= x <= 1]).

    Section 1 contains purely integer/boolean computable helpers (free of
    [Reals]) so they extract cleanly to OCaml without touching
    [Rdefinitions] or [Classical]. *)

From Stdlib Require Import ZArith Lia Bool Reals Lra.

Ltac wg_splits :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ========================================================================= *)
(* Section 1: Pure Z/bool computable helpers (extractable, Reals-free)       *)
(* ========================================================================= *)

Open Scope Z_scope.

Definition wg_cabs (x : Z) : Z :=
  if (0 <=? x) then x else - x.

Definition wg_pow_int_ok (x y : Z) : bool :=
  (0 <? x) && (0 <=? y).

Definition wg_pow_int (x y : Z) : option Z :=
  if wg_pow_int_ok x y then Some (Z.pow x y) else None.

(** Rational guard checkers for [num / den] with [den > 0]. *)
Definition wg_sqrt_lin1_ok (num den : Z) : bool :=
  (0 <? den) && (den <? num).

Definition wg_sqrt_lin0_ok (num den : Z) : bool :=
  (0 <? num) && (num <? den).

Definition wg_arctrig_domain_ok (num den : Z) : bool :=
  (0 <? den) && (Z.abs num <=? den).

Theorem cmath_abs_def : forall x : Z,
  Z.abs x = wg_cabs x.
Proof.
  intros x. unfold wg_cabs. destruct (Z.leb_spec 0 x); lia.
Qed.

Theorem wg_pow_int_ok_spec : forall x y : Z,
  wg_pow_int_ok x y = true <-> 0 < x /\ 0 <= y.
Proof.
  intros x y. unfold wg_pow_int_ok.
  rewrite Bool.andb_true_iff, Z.ltb_lt, Z.leb_le. reflexivity.
Qed.

Close Scope Z_scope.

(* ========================================================================= *)
(* Section 2: Square theory (cmath.mlw:32-42)                                *)
(* ========================================================================= *)

Open Scope R_scope.

Theorem cmath_square_lemmas :
  sqrt 0 = 0 /\
  sqrt 1 = 1 /\
  (forall x, 1 < x -> sqrt x < x) /\
  (forall x, 0 < x < 1 -> x < sqrt x).
Proof.
  wg_splits.
  - apply sqrt_0.
  - apply sqrt_1.
  - intros x Hx.
    assert (Hpos : 0 < sqrt x) by (apply sqrt_lt_R0; lra).
    assert (Hsq : sqrt x * sqrt x = x) by (apply sqrt_sqrt; lra).
    assert (Hlt : sqrt x * sqrt x < x * x) by nra.
    nra.
  - intros x [Hx0 Hx1].
    assert (Hpos : 0 < sqrt x) by (apply sqrt_lt_R0; lra).
    assert (Hsq : sqrt x * sqrt x = x) by (apply sqrt_sqrt; lra).
    assert (Hlt : x * x < sqrt x * sqrt x) by nra.
    nra.
Qed.

Theorem cmath_sqrt_domain_audit :
  (~ (sqrt 1 < 1)) /\
  (~ (0 < sqrt 0)) /\
  (~ (1 < sqrt 1)) /\
  (~ exists y : R, y * y = -1).
Proof.
  wg_splits.
  - rewrite sqrt_1. lra.
  - rewrite sqrt_0. lra.
  - rewrite sqrt_1. lra.
  - intros [y Hy]. nra.
Qed.

(* ========================================================================= *)
(* Section 3: ExpLog theory (cmath.mlw:44-114)                               *)
(* ========================================================================= *)

Definition wg_rpow (x y : R) : R := Rpower x y.
Definition wg_log2 (x : R) : R := ln x / ln 2.
Definition wg_log10 (x : R) : R := ln x / ln 10.

Lemma ln_gt_0 : forall a : R, 1 < a -> 0 < ln a.
Proof.
  intros a Ha. rewrite <- ln_1. apply ln_increasing; lra.
Qed.

Theorem cmath_exp_sum_opposite : forall x : R,
  exp x + exp (- x) >= 2.
Proof.
  intros x.
  rewrite exp_Ropp.
  pose proof (exp_pos x) as Hp.
  pose proof (Rle_0_sqr (exp x - 1)) as Hsq. unfold Rsqr in Hsq.
  apply Rle_ge.
  apply (Rmult_le_reg_r (exp x)); [exact Hp|].
  rewrite Rmult_plus_distr_r, Rinv_l by lra.
  lra.
Qed.

Theorem cmath_log_base_increasing :
  (forall x y, 0 < x <= y -> wg_log2 x <= wg_log2 y) /\
  (forall x y, 0 < x <= y -> wg_log10 x <= wg_log10 y).
Proof.
  unfold wg_log2, wg_log10, Rdiv.
  split; intros x y [Hx Hxy].
  - assert (H2 : 0 < ln 2) by (apply ln_gt_0; lra).
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact H2|].
    destruct (Rle_lt_or_eq_dec x y Hxy) as [Hlt | ->];
      [left; apply ln_increasing; assumption | right; reflexivity].
  - assert (H10 : 0 < ln 10) by (apply ln_gt_0; lra).
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact H10|].
    destruct (Rle_lt_or_eq_dec x y Hxy) as [Hlt | ->];
      [left; apply ln_increasing; assumption | right; reflexivity].
Qed.

Theorem cmath_pow_lemmas :
  (forall x y, x > 0 -> wg_rpow x y > 0) /\
  (forall x y z, z > 0 -> wg_rpow z (x + y) = wg_rpow z x * wg_rpow z y) /\
  (forall x y z, x > 0 -> wg_rpow (wg_rpow x y) z = wg_rpow x (y * z)) /\
  (forall x, x > 0 -> wg_rpow x 0 = 1) /\
  (forall x, x > 0 -> wg_rpow x 1 = x) /\
  (forall y, wg_rpow 1 y = 1) /\
  (forall x, x > 0 -> wg_rpow x 2 = Rsqr x) /\
  (forall x, x > 0 -> wg_rpow x (1 / 2) = sqrt x).
Proof.
  unfold wg_rpow. wg_splits.
  - intros x y _. unfold Rpower. apply exp_pos.
  - intros x y z _. apply Rpower_plus.
  - intros x y z _. apply Rpower_mult.
  - intros x Hx. apply Rpower_O. lra.
  - intros x Hx. apply Rpower_1. lra.
  - intros y. unfold Rpower. rewrite ln_1, Rmult_0_r. apply exp_0.
  - intros x Hx. replace 2 with (INR 2) by (cbn; lra).
    rewrite Rpower_pow by lra. unfold Rsqr. cbn. ring.
  - intros x Hx. replace (1 / 2) with (/ 2) by lra.
    apply Rpower_sqrt. lra.
Qed.

Lemma IZR_Zpow_nat : forall (x : Z) (n : nat),
  IZR (Z.pow x (Z.of_nat n)) = pow (IZR x) n.
Proof.
  intros x n. induction n as [|k IH].
  - cbn. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite mult_IZR, IH. cbn. reflexivity.
Qed.

Theorem cmath_pow_from_int : forall x y : Z,
  (0 < x)%Z -> (0 <= y)%Z ->
  wg_rpow (IZR x) (IZR y) = IZR (Z.pow x y).
Proof.
  intros x y Hx Hy. unfold wg_rpow.
  replace y with (Z.of_nat (Z.to_nat y)) by lia.
  rewrite IZR_Zpow_nat, <- INR_IZR_INZ.
  apply Rpower_pow. apply IZR_lt. exact Hx.
Qed.

Theorem cmath_pow_from_int_guards_necessary :
  (wg_rpow (IZR 2) (IZR (-1)) <> IZR (Z.pow 2 (-1))) /\
  (wg_rpow (IZR (-1)) (IZR 1) <> IZR (Z.pow (-1) 1)).
Proof.
  unfold wg_rpow, Rpower. split.
  - replace (Z.pow 2 (-1)) with 0%Z by reflexivity.
    pose proof (exp_pos (IZR (-1) * ln (IZR 2))). cbn [IZR] in *. lra.
  - replace (Z.pow (-1) 1) with (-1)%Z by reflexivity.
    pose proof (exp_pos (IZR 1 * ln (IZR (-1)))).
    cbn [IZR IPR] in *. lra.
Qed.

(* ========================================================================= *)
(* Section 4: ArcTrigo theory (cmath.mlw:116-128)                            *)
(* ========================================================================= *)

Theorem cmath_arctrig_lemmas :
  (forall x, -1 <= x <= 1 -> sin (asin x) = x) /\
  (forall x, -1 <= x <= 1 -> cos (acos x) = x).
Proof.
  split; [exact sin_asin | exact cos_acos].
Qed.

Theorem cmath_arctrig_domain_necessary :
  (forall x, Rabs x > 1 -> ~ exists y, sin y = x) /\
  (forall x, Rabs x > 1 -> ~ exists y, cos y = x).
Proof.
  split; intros x Hx [y Hy]; subst x.
  - pose proof (SIN_bound y) as Hb. unfold Rabs in Hx.
    destruct (Rcase_abs (sin y)); lra.
  - pose proof (COS_bound y) as Hb. unfold Rabs in Hx.
    destruct (Rcase_abs (cos y)); lra.
Qed.

(* ========================================================================= *)
(* Section 5: Soundness of computable rational/integer guard checkers        *)
(* ========================================================================= *)

Theorem wg_cmath_guards_sound :
  (forall num den : Z,
     wg_sqrt_lin1_ok num den = true ->
     sqrt (IZR num / IZR den) < IZR num / IZR den) /\
  (forall num den : Z,
     wg_sqrt_lin0_ok num den = true ->
     IZR num / IZR den < sqrt (IZR num / IZR den)) /\
  (forall num den : Z,
     wg_arctrig_domain_ok num den = true ->
     sin (asin (IZR num / IZR den)) = IZR num / IZR den /\
     cos (acos (IZR num / IZR den)) = IZR num / IZR den) /\
  (forall x y r : Z,
     wg_pow_int x y = Some r ->
     wg_rpow (IZR x) (IZR y) = IZR r).
Proof.
  destruct cmath_square_lemmas as (_ & _ & Hlin1 & Hlin0).
  wg_splits.
  - intros num den H. unfold wg_sqrt_lin1_ok in H.
    rewrite Bool.andb_true_iff, !Z.ltb_lt in H. destruct H as [Hd Hdn].
    apply Hlin1.
    assert (H1 : 0 < IZR den) by (apply IZR_lt; exact Hd).
    assert (H2 : IZR den < IZR num) by (apply IZR_lt; exact Hdn).
    unfold Rdiv. apply (Rmult_lt_reg_r (IZR den)); [exact H1|].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l; lra.
  - intros num den H. unfold wg_sqrt_lin0_ok in H.
    rewrite Bool.andb_true_iff, !Z.ltb_lt in H. destruct H as [Hn Hnd].
    apply Hlin0.
    assert (H1 : 0 < IZR num) by (apply IZR_lt; exact Hn).
    assert (H2 : IZR num < IZR den) by (apply IZR_lt; exact Hnd).
    assert (H3 : 0 < IZR den) by lra.
    unfold Rdiv. split.
    + apply Rmult_lt_0_compat; [exact H1 | apply Rinv_0_lt_compat; exact H3].
    + apply (Rmult_lt_reg_r (IZR den)); [exact H3|].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l; lra.
  - intros num den H. unfold wg_arctrig_domain_ok in H.
    rewrite Bool.andb_true_iff, Z.ltb_lt, Z.leb_le in H. destruct H as [Hd Ha].
    assert (H1 : 0 < IZR den) by (apply IZR_lt; exact Hd).
    assert (Hlo : (- den <= num)%Z) by lia.
    assert (Hhi : (num <= den)%Z) by lia.
    assert (HloR : - IZR den <= IZR num).
    { rewrite <- opp_IZR. apply IZR_le. exact Hlo. }
    assert (HhiR : IZR num <= IZR den) by (apply IZR_le; exact Hhi).
    assert (Hdom : -1 <= IZR num / IZR den <= 1).
    { unfold Rdiv. split;
        apply (Rmult_le_reg_r (IZR den)); try exact H1;
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
    split; [apply sin_asin | apply cos_acos]; exact Hdom.
  - intros x y r H. unfold wg_pow_int in H.
    destruct (wg_pow_int_ok x y) eqn:E; [|discriminate].
    injection H as <-. apply wg_pow_int_ok_spec in E as [Hx Hy].
    apply cmath_pow_from_int; assumption.
Qed.
