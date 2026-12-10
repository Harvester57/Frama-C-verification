(** * CfloatNegativeWitnesses: Refutation of Unsound cfloat.mlw Lemmas (#441)
    and Directed-Rounding Soundness Audit (#166)

    Refutes the unguarded Why3 lemmas at [cfloat.mlw:115-116] (GitHub issue
    #441, unproved [null] entries in [cfloat/proof.json]):
      [lemma real_0_is_zero_f32: forall f:f32. 0.0 = of_f32 f -> F32.is_zero f]
      [lemma real_0_is_zero_f64: forall f:f64. 0.0 = of_f64 f -> F64.is_zero f]

    Under the standard IEEE-754 Flocq 4.2.2 model ([of_f32 := B2R],
    [of_f64 := B2R]), [B2R NaN = B2R (+inf) = B2R (-inf) = 0%R] while
    [is_zero] is false, so assuming either unguarded lemma derives [False]
    on all three non-finite IEEE-754 values.

    Also verifies that the #441-fixed guarded statements hold and that
    [Cfloat.round_float] / [Cfloat.round_double] agree with Flocq IEEE-754
    clamping on directed-mode overflows ([RTZ], [RTN], [RTP]) and [RNE]/[RNA]. *)

From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core IEEE754.BinarySingleNaN.
From WpWhy3FloatMath Require Import FlocqBridge CfloatRealization.

Open Scope R_scope.

(* ========================================================================= *)
(* Section 1: Refutation of unguarded real_0_is_zero_f32 / f64 (Issue #441)  *)
(* ========================================================================= *)

Theorem refute_unguarded_real_0_is_zero_f32_nan :
  (forall f : Cfloat.f32, 0 = Cfloat.of_f32 f -> Cfloat.F32.is_zero f) -> False.
Proof.
  intro H. exact (H B754_nan eq_refl).
Qed.

Theorem refute_unguarded_real_0_is_zero_f32_pos_inf :
  (forall f : Cfloat.f32, 0 = Cfloat.of_f32 f -> Cfloat.F32.is_zero f) -> False.
Proof.
  intro H. exact (H (B754_infinity false) eq_refl).
Qed.

Theorem refute_unguarded_real_0_is_zero_f32_neg_inf :
  (forall f : Cfloat.f32, 0 = Cfloat.of_f32 f -> Cfloat.F32.is_zero f) -> False.
Proof.
  intro H. exact (H (B754_infinity true) eq_refl).
Qed.

Theorem refute_unguarded_real_0_is_zero_f64_nan :
  (forall f : Cfloat.f64, 0 = Cfloat.of_f64 f -> Cfloat.F64.is_zero f) -> False.
Proof.
  intro H. exact (H B754_nan eq_refl).
Qed.

Theorem refute_unguarded_real_0_is_zero_f64_pos_inf :
  (forall f : Cfloat.f64, 0 = Cfloat.of_f64 f -> Cfloat.F64.is_zero f) -> False.
Proof.
  intro H. exact (H (B754_infinity false) eq_refl).
Qed.

Theorem refute_unguarded_real_0_is_zero_f64_neg_inf :
  (forall f : Cfloat.f64, 0 = Cfloat.of_f64 f -> Cfloat.F64.is_zero f) -> False.
Proof.
  intro H. exact (H (B754_infinity true) eq_refl).
Qed.

Theorem guarded_real_0_is_zero_f32_sound :
  forall f : Cfloat.f32,
    Cfloat.is_finite_f32 f -> 0 = Cfloat.of_f32 f -> Cfloat.F32.is_zero f.
Proof.
  exact Cfloat.real_0_is_zero_f32.
Qed.

Theorem guarded_real_0_is_zero_f64_sound :
  forall f : Cfloat.f64,
    Cfloat.is_finite_f64 f -> 0 = Cfloat.of_f64 f -> Cfloat.F64.is_zero f.
Proof.
  exact Cfloat.real_0_is_zero_f64.
Qed.

(* ========================================================================= *)
(* Section 2: Soundness of round_float / round_double under all 5 modes      *)
(* ========================================================================= *)

Lemma flt_round_idempotent : forall prec emax,
  FLX.Prec_gt_0 prec ->
  forall m1 m2 x,
    flt_round prec emax m1 (flt_round prec emax m2 x) = flt_round prec emax m2 x.
Proof.
  intros prec emax Hprec m1 m2 x.
  unfold flt_round.
  apply round_generic.
  - apply valid_rnd_round_mode.
  - apply generic_format_round;
      [apply FLT.FLT_exp_valid; exact Hprec | apply valid_rnd_round_mode].
Qed.

Theorem round_float_in_range_spec : forall (m : Cfloat.Rounding.mode) (r : R),
  Cfloat.F32.in_range (Cfloat.F32.round m r) ->
  Cfloat.is_finite_f32 (Cfloat.round_float m r) /\
  Cfloat.of_f32 (Cfloat.round_float m r) = Cfloat.F32.round m r.
Proof.
  intros m r [Hlo Hhi].
  unfold Cfloat.round_float, Cfloat.F32.max_real in *.
  destruct (Rle_lt_dec (- max_real 24 128) (Cfloat.F32.round m r)); [| lra].
  destruct (Rle_lt_dec (Cfloat.F32.round m r) (max_real 24 128)); [| lra].
  split.
  - apply Cfloat.to_f32_range_finite; split; assumption.
  - rewrite Cfloat.to_f32_range_round by (split; assumption).
    apply flt_round_idempotent; exact bf32_prec_gt_0.
Qed.

Theorem round_float_pos_overflow_spec : forall (m : Cfloat.Rounding.mode) (r : R),
  Cfloat.F32.round m r > Cfloat.F32.max_real ->
  match m with
  | Cfloat.Rounding.RTZ | Cfloat.Rounding.RTN =>
      Cfloat.is_finite_f32 (Cfloat.round_float m r) /\
      Cfloat.of_f32 (Cfloat.round_float m r) = Cfloat.F32.max_real
  | _ =>
      Cfloat.is_positive_infinite_f32 (Cfloat.round_float m r)
  end.
Proof.
  intros m r Hgt.
  pose proof (max_real_pos 24 128 bf32_prec_gt_0 bf32_prec_lt_emax) as Hmpos.
  change (max_real 24 128) with Cfloat.F32.max_real in Hmpos.
  unfold Cfloat.round_float.
  destruct (Rle_lt_dec (- Cfloat.F32.max_real) (Cfloat.F32.round m r)); [| lra].
  destruct (Rle_lt_dec (Cfloat.F32.round m r) Cfloat.F32.max_real); [lra |].
  assert (Hmrng : Cfloat.F32.in_range Cfloat.F32.max_real) by (unfold Cfloat.F32.in_range, in_range, Cfloat.F32.max_real in *; lra).
  assert (Hmgen : generic_format radix2 (SpecFloat.fexp 24 128) Cfloat.F32.max_real)
    by (apply generic_format_max_real; [exact bf32_prec_gt_0 | exact bf32_prec_lt_emax]).
  destruct m.
  - apply Cfloat.to_f32_plus_infinity. unfold Cfloat.F32.round in *. rewrite flt_round_idempotent by exact bf32_prec_gt_0. exact Hgt.
  - apply Cfloat.to_f32_plus_infinity. unfold Cfloat.F32.round in *. rewrite flt_round_idempotent by exact bf32_prec_gt_0. exact Hgt.
  - apply Cfloat.to_f32_plus_infinity. unfold Cfloat.F32.round in *. rewrite flt_round_idempotent by exact bf32_prec_gt_0. exact Hgt.
  - split.
    + apply Cfloat.to_f32_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f32_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
  - split.
    + apply Cfloat.to_f32_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f32_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
Qed.

Theorem round_float_neg_overflow_spec : forall (m : Cfloat.Rounding.mode) (r : R),
  Cfloat.F32.round m r < - Cfloat.F32.max_real ->
  match m with
  | Cfloat.Rounding.RTZ | Cfloat.Rounding.RTP =>
      Cfloat.is_finite_f32 (Cfloat.round_float m r) /\
      Cfloat.of_f32 (Cfloat.round_float m r) = - Cfloat.F32.max_real
  | _ =>
      Cfloat.is_negative_infinite_f32 (Cfloat.round_float m r)
  end.
Proof.
  intros m r Hlt.
  pose proof (max_real_pos 24 128 bf32_prec_gt_0 bf32_prec_lt_emax) as Hmpos.
  change (max_real 24 128) with Cfloat.F32.max_real in Hmpos.
  unfold Cfloat.round_float.
  destruct (Rle_lt_dec (- Cfloat.F32.max_real) (Cfloat.F32.round m r)); [lra |].
  assert (Hmrng : Cfloat.F32.in_range (- Cfloat.F32.max_real)) by (unfold Cfloat.F32.in_range, in_range, Cfloat.F32.max_real in *; lra).
  assert (Hmgen : generic_format radix2 (SpecFloat.fexp 24 128) (- Cfloat.F32.max_real))
    by (apply generic_format_neg_max_real; [exact bf32_prec_gt_0 | exact bf32_prec_lt_emax]).
  destruct m.
  - apply Cfloat.to_f32_minus_infinity. unfold Cfloat.F32.round in *. rewrite flt_round_idempotent by exact bf32_prec_gt_0. exact Hlt.
  - apply Cfloat.to_f32_minus_infinity. unfold Cfloat.F32.round in *. rewrite flt_round_idempotent by exact bf32_prec_gt_0. exact Hlt.
  - split.
    + apply Cfloat.to_f32_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f32_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
  - apply Cfloat.to_f32_minus_infinity. unfold Cfloat.F32.round in *. rewrite flt_round_idempotent by exact bf32_prec_gt_0. exact Hlt.
  - split.
    + apply Cfloat.to_f32_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f32_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
Qed.

Theorem round_double_in_range_spec : forall (m : Cfloat.Rounding.mode) (r : R),
  Cfloat.F64.in_range (Cfloat.F64.round m r) ->
  Cfloat.is_finite_f64 (Cfloat.round_double m r) /\
  Cfloat.of_f64 (Cfloat.round_double m r) = Cfloat.F64.round m r.
Proof.
  intros m r [Hlo Hhi].
  unfold Cfloat.round_double, Cfloat.F64.max_real in *.
  destruct (Rle_lt_dec (- max_real 53 1024) (Cfloat.F64.round m r)); [| lra].
  destruct (Rle_lt_dec (Cfloat.F64.round m r) (max_real 53 1024)); [| lra].
  split.
  - apply Cfloat.to_f64_range_finite; split; assumption.
  - rewrite Cfloat.to_f64_range_round by (split; assumption).
    apply flt_round_idempotent; exact bf64_prec_gt_0.
Qed.

Theorem round_double_pos_overflow_spec : forall (m : Cfloat.Rounding.mode) (r : R),
  Cfloat.F64.round m r > Cfloat.F64.max_real ->
  match m with
  | Cfloat.Rounding.RTZ | Cfloat.Rounding.RTN =>
      Cfloat.is_finite_f64 (Cfloat.round_double m r) /\
      Cfloat.of_f64 (Cfloat.round_double m r) = Cfloat.F64.max_real
  | _ =>
      Cfloat.is_positive_infinite_f64 (Cfloat.round_double m r)
  end.
Proof.
  intros m r Hgt.
  pose proof (max_real_pos 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax) as Hmpos.
  change (max_real 53 1024) with Cfloat.F64.max_real in Hmpos.
  unfold Cfloat.round_double.
  destruct (Rle_lt_dec (- Cfloat.F64.max_real) (Cfloat.F64.round m r)); [| lra].
  destruct (Rle_lt_dec (Cfloat.F64.round m r) Cfloat.F64.max_real); [lra |].
  assert (Hmrng : Cfloat.F64.in_range Cfloat.F64.max_real) by (unfold Cfloat.F64.in_range, in_range, Cfloat.F64.max_real in *; lra).
  assert (Hmgen : generic_format radix2 (SpecFloat.fexp 53 1024) Cfloat.F64.max_real)
    by (apply generic_format_max_real; [exact bf64_prec_gt_0 | exact bf64_prec_lt_emax]).
  destruct m.
  - apply Cfloat.to_f64_plus_infinity. unfold Cfloat.F64.round in *. rewrite flt_round_idempotent by exact bf64_prec_gt_0. exact Hgt.
  - apply Cfloat.to_f64_plus_infinity. unfold Cfloat.F64.round in *. rewrite flt_round_idempotent by exact bf64_prec_gt_0. exact Hgt.
  - apply Cfloat.to_f64_plus_infinity. unfold Cfloat.F64.round in *. rewrite flt_round_idempotent by exact bf64_prec_gt_0. exact Hgt.
  - split.
    + apply Cfloat.to_f64_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f64_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
  - split.
    + apply Cfloat.to_f64_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f64_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
Qed.

Theorem round_double_neg_overflow_spec : forall (m : Cfloat.Rounding.mode) (r : R),
  Cfloat.F64.round m r < - Cfloat.F64.max_real ->
  match m with
  | Cfloat.Rounding.RTZ | Cfloat.Rounding.RTP =>
      Cfloat.is_finite_f64 (Cfloat.round_double m r) /\
      Cfloat.of_f64 (Cfloat.round_double m r) = - Cfloat.F64.max_real
  | _ =>
      Cfloat.is_negative_infinite_f64 (Cfloat.round_double m r)
  end.
Proof.
  intros m r Hlt.
  pose proof (max_real_pos 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax) as Hmpos.
  change (max_real 53 1024) with Cfloat.F64.max_real in Hmpos.
  unfold Cfloat.round_double.
  destruct (Rle_lt_dec (- Cfloat.F64.max_real) (Cfloat.F64.round m r)); [lra |].
  assert (Hmrng : Cfloat.F64.in_range (- Cfloat.F64.max_real)) by (unfold Cfloat.F64.in_range, in_range, Cfloat.F64.max_real in *; lra).
  assert (Hmgen : generic_format radix2 (SpecFloat.fexp 53 1024) (- Cfloat.F64.max_real))
    by (apply generic_format_neg_max_real; [exact bf64_prec_gt_0 | exact bf64_prec_lt_emax]).
  destruct m.
  - apply Cfloat.to_f64_minus_infinity. unfold Cfloat.F64.round in *. rewrite flt_round_idempotent by exact bf64_prec_gt_0. exact Hlt.
  - apply Cfloat.to_f64_minus_infinity. unfold Cfloat.F64.round in *. rewrite flt_round_idempotent by exact bf64_prec_gt_0. exact Hlt.
  - split.
    + apply Cfloat.to_f64_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f64_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
  - apply Cfloat.to_f64_minus_infinity. unfold Cfloat.F64.round in *. rewrite flt_round_idempotent by exact bf64_prec_gt_0. exact Hlt.
  - split.
    + apply Cfloat.to_f64_range_finite; exact Hmrng.
    + rewrite Cfloat.to_f64_range_round by exact Hmrng.
      apply round_generic; [apply valid_rnd_round_mode | exact Hmgen].
Qed.

Close Scope R_scope.
