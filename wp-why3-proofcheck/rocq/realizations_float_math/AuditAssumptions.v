(** * AuditAssumptions: Exhaustive Print Assumptions Audit for WpWhy3FloatMath

    Invokes [Print Assumptions] on every realized Why3 axiom and lemma in
    [CmathRealization] (31), [CfloatRealization] (20), [FlocqBridge] (2),
    and [CfloatNegativeWitnesses] (14), for automated parsing by
    [verify_float_math.sh]. *)

From WpWhy3FloatMath Require Import
  CmathRealization
  FlocqBridge
  CfloatRealization
  CfloatNegativeWitnesses.

(* CmathRealization: Cmath (1 lemma) *)
Print Assumptions CmathRealization.Cmath.abs_def.

(* CmathRealization: Square (4 lemmas) *)
Print Assumptions CmathRealization.Square.sqrt_lin1.
Print Assumptions CmathRealization.Square.sqrt_lin0.
Print Assumptions CmathRealization.Square.sqrt_0.
Print Assumptions CmathRealization.Square.sqrt_1.

(* CmathRealization: ExpLog (12 axioms + 12 lemmas) *)
Print Assumptions CmathRealization.ExpLog.Exp_zero.
Print Assumptions CmathRealization.ExpLog.Exp_sum.
Print Assumptions CmathRealization.ExpLog.exp_increasing.
Print Assumptions CmathRealization.ExpLog.exp_positive.
Print Assumptions CmathRealization.ExpLog.exp_inv.
Print Assumptions CmathRealization.ExpLog.exp_sum_opposite.
Print Assumptions CmathRealization.ExpLog.Log_one.
Print Assumptions CmathRealization.ExpLog.Log_mul.
Print Assumptions CmathRealization.ExpLog.log_increasing.
Print Assumptions CmathRealization.ExpLog.Log_exp.
Print Assumptions CmathRealization.ExpLog.Exp_log.
Print Assumptions CmathRealization.ExpLog.log2_increasing.
Print Assumptions CmathRealization.ExpLog.log10_increasing.
Print Assumptions CmathRealization.ExpLog.exp_pos.
Print Assumptions CmathRealization.ExpLog.Pow_def.
Print Assumptions CmathRealization.ExpLog.Pow_pos.
Print Assumptions CmathRealization.ExpLog.Pow_plus.
Print Assumptions CmathRealization.ExpLog.Pow_mult.
Print Assumptions CmathRealization.ExpLog.Pow_x_zero.
Print Assumptions CmathRealization.ExpLog.Pow_x_one.
Print Assumptions CmathRealization.ExpLog.Pow_one_y.
Print Assumptions CmathRealization.ExpLog.Pow_x_two.
Print Assumptions CmathRealization.ExpLog.Pow_half.
Print Assumptions CmathRealization.ExpLog.pow_from_int.

(* CmathRealization: ArcTrigo (2 lemmas) *)
Print Assumptions CmathRealization.ArcTrigo.Sin_asin.
Print Assumptions CmathRealization.ArcTrigo.Cos_acos.

(* CfloatRealization: Cfloat (18 axioms + 2 guarded lemmas) *)
Print Assumptions CfloatRealization.Cfloat.to_float_is_finite_32.
Print Assumptions CfloatRealization.Cfloat.to_f32_range_round.
Print Assumptions CfloatRealization.Cfloat.to_f32_range_finite.
Print Assumptions CfloatRealization.Cfloat.to_f32_minus_infinity.
Print Assumptions CfloatRealization.Cfloat.to_f32_plus_infinity.
Print Assumptions CfloatRealization.Cfloat.to_float_is_finite_64.
Print Assumptions CfloatRealization.Cfloat.to_f64_range_round.
Print Assumptions CfloatRealization.Cfloat.to_f64_range_finite.
Print Assumptions CfloatRealization.Cfloat.to_f64_minus_infinity.
Print Assumptions CfloatRealization.Cfloat.to_f64_plus_infinity.
Print Assumptions CfloatRealization.Cfloat.is_zero_to_f32_zero.
Print Assumptions CfloatRealization.Cfloat.is_zero_to_f64_zero.
Print Assumptions CfloatRealization.Cfloat.real_0_is_zero_f32.
Print Assumptions CfloatRealization.Cfloat.real_0_is_zero_f64.
Print Assumptions CfloatRealization.Cfloat.f32_to_f64.
Print Assumptions CfloatRealization.Cfloat.f64_to_f32.
Print Assumptions CfloatRealization.Cfloat.positive_f32_sign.
Print Assumptions CfloatRealization.Cfloat.negative_f32_sign.
Print Assumptions CfloatRealization.Cfloat.positive_f64_sign.
Print Assumptions CfloatRealization.Cfloat.negative_f64_sign.

(* FlocqBridge core theorems (2) *)
Print Assumptions FlocqBridge.bf_of_R_correct.
Print Assumptions FlocqBridge.bf_of_R_eq_bf_conv.

(* CfloatNegativeWitnesses (#441 refutations + #166 round_float/double audit, 14) *)
Print Assumptions CfloatNegativeWitnesses.refute_unguarded_real_0_is_zero_f32_nan.
Print Assumptions CfloatNegativeWitnesses.refute_unguarded_real_0_is_zero_f32_pos_inf.
Print Assumptions CfloatNegativeWitnesses.refute_unguarded_real_0_is_zero_f32_neg_inf.
Print Assumptions CfloatNegativeWitnesses.refute_unguarded_real_0_is_zero_f64_nan.
Print Assumptions CfloatNegativeWitnesses.refute_unguarded_real_0_is_zero_f64_pos_inf.
Print Assumptions CfloatNegativeWitnesses.refute_unguarded_real_0_is_zero_f64_neg_inf.
Print Assumptions CfloatNegativeWitnesses.guarded_real_0_is_zero_f32_sound.
Print Assumptions CfloatNegativeWitnesses.guarded_real_0_is_zero_f64_sound.
Print Assumptions CfloatNegativeWitnesses.round_float_in_range_spec.
Print Assumptions CfloatNegativeWitnesses.round_float_pos_overflow_spec.
Print Assumptions CfloatNegativeWitnesses.round_float_neg_overflow_spec.
Print Assumptions CfloatNegativeWitnesses.round_double_in_range_spec.
Print Assumptions CfloatNegativeWitnesses.round_double_pos_overflow_spec.
Print Assumptions CfloatNegativeWitnesses.round_double_neg_overflow_spec.
