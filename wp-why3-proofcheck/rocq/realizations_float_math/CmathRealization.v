(** * CmathRealization: Complete Rocq 9.2 Realization of frama_c_wp/cmath.mlw

    Covers 100% of the six Why3 theories in
    [plugins/wp/share/why3/frama_c_wp/cmath.mlw]:
    - [Cmath] (1 lemma: [abs_def])
    - [IAbs] (integer abs definition)
    - [RAbs] (real abs definition)
    - [Square] (4 lemmas: [sqrt_lin1], [sqrt_lin0], [sqrt_0], [sqrt_1])
    - [ExpLog] (12 axioms + 12 lemmas)
    - [ArcTrigo] (2 lemmas: [Sin_asin], [Cos_acos])

    Total: 12 axioms + 19 lemmas = 31 individually named Theorem/Lemma
    declarations proved in [Stdlib.Reals] with zero [Admitted] and zero
    custom axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra.

(* ========================================================================= *)
(* Theory 1: Cmath (cmath.mlw:13-22)                                         *)
(* ========================================================================= *)

Module Cmath.

  Open Scope Z_scope.

  Definition abs (x : Z) : Z := Z.abs x.

  Lemma abs_def : forall x : Z,
    if Z_ge_dec x 0 then abs x = x else abs x = - x.
  Proof.
    intros x. unfold abs. destruct (Z_ge_dec x 0); lia.
  Qed.

  Close Scope Z_scope.

End Cmath.

(* ========================================================================= *)
(* Theory 2: IAbs (cmath.mlw:24-26)                                          *)
(* ========================================================================= *)

Module IAbs.

  Definition abs (x : Z) : Z := Z.abs x.

End IAbs.

(* ========================================================================= *)
(* Theory 3: RAbs (cmath.mlw:28-30)                                          *)
(* ========================================================================= *)

Module RAbs.

  Definition abs (x : R) : R := Rabs x.

End RAbs.

(* ========================================================================= *)
(* Theory 4: Square (cmath.mlw:32-42)                                        *)
(* ========================================================================= *)

Module Square.

  Open Scope R_scope.

  Definition sqr (x : R) : R := Rsqr x.
  Definition sqrt (x : R) : R := R_sqrt.sqrt x.

  Lemma sqrt_lin1 : forall x : R, 1 < x -> sqrt x < x.
  Proof.
    intros x Hx. unfold sqrt.
    assert (Hpos : 0 < R_sqrt.sqrt x) by (apply sqrt_lt_R0; lra).
    assert (Hsq : R_sqrt.sqrt x * R_sqrt.sqrt x = x) by (apply sqrt_sqrt; lra).
    nra.
  Qed.

  Lemma sqrt_lin0 : forall x : R, 0 < x < 1 -> x < sqrt x.
  Proof.
    intros x [Hx0 Hx1]. unfold sqrt.
    assert (Hpos : 0 < R_sqrt.sqrt x) by (apply sqrt_lt_R0; lra).
    assert (Hsq : R_sqrt.sqrt x * R_sqrt.sqrt x = x) by (apply sqrt_sqrt; lra).
    nra.
  Qed.

  Lemma sqrt_0 : sqrt 0 = 0.
  Proof.
    exact R_sqrt.sqrt_0.
  Qed.

  Lemma sqrt_1 : sqrt 1 = 1.
  Proof.
    exact R_sqrt.sqrt_1.
  Qed.

  Close Scope R_scope.

End Square.

(* ========================================================================= *)
(* Theory 5: ExpLog (cmath.mlw:44-114)                                       *)
(* ========================================================================= *)

Module ExpLog.

  Open Scope R_scope.

  Definition exp (x : R) : R := Rtrigo_def.exp x.

  Theorem Exp_zero : exp 0 = 1.
  Proof.
    exact exp_0.
  Qed.

  Theorem Exp_sum : forall x y : R, exp (x + y) = exp x * exp y.
  Proof.
    exact exp_plus.
  Qed.

  Theorem exp_increasing : forall x y : R, x <= y -> exp x <= exp y.
  Proof.
    intros x y H. unfold exp.
    destruct (Rle_lt_or_eq_dec x y H) as [Hlt | ->];
      [left; apply Rpower.exp_increasing; exact Hlt | right; reflexivity].
  Qed.

  Theorem exp_positive : forall x : R, exp x > 0.
  Proof.
    exact Exp_prop.exp_pos.
  Qed.

  Theorem exp_inv : forall x : R, exp (- x) = / exp x.
  Proof.
    exact exp_Ropp.
  Qed.

  Lemma exp_sum_opposite : forall x : R, exp x + exp (- x) >= 2.
  Proof.
    intros x. unfold exp.
    rewrite exp_Ropp.
    pose proof (Exp_prop.exp_pos x) as Hp.
    pose proof (Rle_0_sqr (Rtrigo_def.exp x - 1)) as Hsq.
    unfold Rsqr in Hsq.
    apply Rle_ge.
    apply (Rmult_le_reg_r (Rtrigo_def.exp x)); [exact Hp |].
    rewrite Rmult_plus_distr_r, Rinv_l by lra.
    lra.
  Qed.

  Definition e : R := exp 1.

  Definition log (x : R) : R := Rpower.ln x.

  Theorem Log_one : log 1 = 0.
  Proof.
    exact ln_1.
  Qed.

  Theorem Log_mul : forall x y : R, x > 0 /\ y > 0 -> log (x * y) = log x + log y.
  Proof.
    intros x y [Hx Hy]. apply ln_mult; assumption.
  Qed.

  Theorem log_increasing : forall x y : R, 0 < x <= y -> log x <= log y.
  Proof.
    intros x y [Hx Hxy]. unfold log.
    destruct (Rle_lt_or_eq_dec x y Hxy) as [Hlt | ->];
      [left; apply ln_increasing; assumption | right; reflexivity].
  Qed.

  Theorem Log_exp : forall x : R, log (exp x) = x.
  Proof.
    exact ln_exp.
  Qed.

  Theorem Exp_log : forall x : R, x > 0 -> exp (log x) = x.
  Proof.
    intros x Hx. apply exp_ln; exact Hx.
  Qed.

  Definition log2 (x : R) : R := log x / log 2.
  Definition log10 (x : R) : R := log x / log 10.

  Local Lemma ln_gt_0 : forall a : R, 1 < a -> 0 < ln a.
  Proof.
    intros a Ha. rewrite <- ln_1. apply ln_increasing; lra.
  Qed.

  Lemma log2_increasing : forall x y : R, 0 < x <= y -> log2 x <= log2 y.
  Proof.
    intros x y [Hx Hxy]. unfold log2, log, Rdiv.
    assert (H2 : 0 < ln 2) by (apply ln_gt_0; lra).
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact H2 |].
    apply log_increasing; split; assumption.
  Qed.

  Lemma log10_increasing : forall x y : R, 0 < x <= y -> log10 x <= log10 y.
  Proof.
    intros x y [Hx Hxy]. unfold log10, log, Rdiv.
    assert (H10 : 0 < ln 10) by (apply ln_gt_0; lra).
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact H10 |].
    apply log_increasing; split; assumption.
  Qed.

  Theorem exp_pos : forall x : R, exp x > 0.
  Proof.
    exact Exp_prop.exp_pos.
  Qed.

  Definition pow (x y : R) : R := Rpower x y.

  Theorem Pow_def : forall x y : R, x > 0 -> pow x y = exp (y * log x).
  Proof.
    intros x y _. reflexivity.
  Qed.

  Lemma Pow_pos : forall x y : R, x > 0 -> pow x y > 0.
  Proof.
    intros x y _. unfold pow, Rpower. apply Exp_prop.exp_pos.
  Qed.

  Lemma Pow_plus : forall x y z : R, z > 0 -> pow z (x + y) = pow z x * pow z y.
  Proof.
    intros x y z _. apply Rpower_plus.
  Qed.

  Lemma Pow_mult : forall x y z : R, x > 0 -> pow (pow x y) z = pow x (y * z).
  Proof.
    intros x y z _. apply Rpower_mult.
  Qed.

  Lemma Pow_x_zero : forall x : R, x > 0 -> pow x 0 = 1.
  Proof.
    intros x Hx. apply Rpower_O. lra.
  Qed.

  Lemma Pow_x_one : forall x : R, x > 0 -> pow x 1 = x.
  Proof.
    intros x Hx. apply Rpower_1. lra.
  Qed.

  Lemma Pow_one_y : forall y : R, pow 1 y = 1.
  Proof.
    intros y. unfold pow, Rpower. rewrite ln_1, Rmult_0_r. exact exp_0.
  Qed.

  Definition sqr (x : R) : R := Rsqr x.

  Lemma Pow_x_two : forall x : R, x > 0 -> pow x 2 = sqr x.
  Proof.
    intros x Hx. unfold pow, sqr.
    replace 2 with (INR 2) by (cbn; lra).
    rewrite Rpower_pow by lra. unfold Rsqr. cbn. ring.
  Qed.

  Lemma Pow_half : forall x : R, x > 0 -> pow x (1 / 2) = sqrt x.
  Proof.
    intros x Hx. unfold pow.
    replace (1 / 2) with (/ 2) by lra.
    apply Rpower_sqrt. lra.
  Qed.

  Definition from_int (x : Z) : R := IZR x.
  Definition power (x y : Z) : Z := Z.pow x y.

  Local Lemma IZR_Zpow_nat : forall (x : Z) (n : nat),
    IZR (Z.pow x (Z.of_nat n)) = Rpow_def.pow (IZR x) n.
  Proof.
    intros x n. induction n as [|k IH].
    - cbn. reflexivity.
    - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      rewrite mult_IZR, IH. cbn. reflexivity.
  Qed.

  Lemma pow_from_int : forall x y : Z,
    (0 < x)%Z -> (0 <= y)%Z ->
    pow (from_int x) (from_int y) = from_int (power x y).
  Proof.
    intros x y Hx Hy. unfold pow, from_int, power.
    replace y with (Z.of_nat (Z.to_nat y)) by lia.
    rewrite IZR_Zpow_nat, <- INR_IZR_INZ.
    apply Rpower_pow. apply IZR_lt. exact Hx.
  Qed.

  Close Scope R_scope.

End ExpLog.

(* ========================================================================= *)
(* Theory 6: ArcTrigo (cmath.mlw:116-128)                                    *)
(* ========================================================================= *)

Module ArcTrigo.

  Open Scope R_scope.

  Definition atan (x : R) : R := Ratan.atan x.
  Definition asin (x : R) : R := Ratan.asin x.
  Definition acos (x : R) : R := Ratan.acos x.

  Lemma Sin_asin : forall x : R, - 1 <= x <= 1 -> sin (asin x) = x.
  Proof.
    exact sin_asin.
  Qed.

  Lemma Cos_acos : forall x : R, - 1 <= x <= 1 -> cos (acos x) = x.
  Proof.
    exact cos_acos.
  Qed.

  Close Scope R_scope.

End ArcTrigo.
