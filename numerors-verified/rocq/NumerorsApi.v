From Stdlib Require Import ZArith QArith List.
From IvalVerified Require IvalSpec.
From NumerorsVerified Require Import
  NumScalar FieldInterval ErrorModel NumerorsValue NumerorsTransfer NumerorsDomain UpstreamModels.

(** * Extracted API of Numerors_core ([extracted/numerors_core_rocq.ml]).

    Every [api_*] value is computable (rationals, integers, booleans): the
    real-number definitions of ErrorModel stay proof-only.  The [_upstream]
    values are the faithful upstream models refuted in NegativeWitnesses,
    exported for the differential replay. *)

(** Field_interval. *)
Definition api_itv_singleton : Q -> itv := singleton.
Definition api_itv_top : itv := top.
Definition api_itv_join : itv -> itv -> itv := join.
Definition api_itv_is_included : itv -> itv -> bool := is_included.
Definition api_itv_narrow : itv -> itv -> option itv := narrow.
Definition api_itv_neg : itv -> itv := neg.
Definition api_itv_add : itv -> itv -> itv := add.
Definition api_itv_sub : itv -> itv -> itv := sub.
Definition api_itv_mul : itv -> itv -> itv := mul.
Definition api_itv_div : itv -> itv -> itv := div.
Definition api_itv_sqrt : itv -> itv := sqrt_itv.
Definition api_itv_backward_le : itv -> itv -> option itv := backward_le.
Definition api_itv_backward_ge : itv -> itv -> option itv := backward_ge.
Definition api_itv_abs_bounds : itv -> option (Q * Q) := abs_bounds.
Definition api_qsqrt_lo : Q -> Q := qsqrt_lo.
Definition api_qsqrt_hi : Q -> Q := qsqrt_hi.
Definition api_qlog2_floor : Q -> Z := qlog2_floor.

(** IEEE754 error semantics. *)
Definition api_elementary_abs : fmt -> itv -> itv := elementary_abs.
Definition api_linear_exact : itv -> itv -> bool := linear_exact.
Definition api_pow2_of : itv -> option Z := pow2_of.
Definition api_normal_range : fmt -> itv -> bool := normal_range.

(** Numerors values. *)
Definition api_value_add : value -> value -> value := add_v.
Definition api_value_sub : value -> value -> value := sub_v.
Definition api_value_mul : value -> value -> value := mul_v.
Definition api_value_div : value -> value -> value := div_v.
Definition api_value_neg : value -> value := neg_v.
Definition api_value_sqrt : value -> value := sqrt_v.
Definition api_value_cast : fmt -> value -> value := cast_v.
Definition api_value_int_cast : fmt -> IvalSpec.itv -> value := int_cast_v.
Definition api_value_double_interval : value -> value -> value := double_interval_v.
Definition api_value_constant : fmt -> Q -> value := constant_v.
Definition api_value_backward_le : value -> value -> option (value * value) := backward_le_v.
Definition api_value_backward_eq : value -> value -> option (value * value) := backward_eq_v.
Definition api_value_join : value -> value -> value := join_v.
Definition api_value_is_included : value -> value -> bool := is_included_v.
Definition api_value_narrow : value -> value -> option value := narrow_v.
Definition api_value_widen : list Q -> list Q -> value -> value -> value := widen_v.
Definition api_value_make : itv -> itv -> fmt -> value := make.

(** Domain (Simple_memory). *)
Definition api_env_assign : Z -> value -> env -> env := assign.
Definition api_env_remove : Z -> env -> env := remove.
Definition api_env_join : env -> env -> env := join_env.
Definition api_env_is_included : env -> env -> bool := is_included_env.
Definition api_env_find : Z -> env -> option value := find.

(** Upstream models (refuted). *)
Definition api_elementary_upstream : fmt -> itv -> option itv := elementary_upstream.
Definition api_mul_exact_upstream : itv -> itv -> bool := mul_exact_upstream.
Definition api_linear_exact_master : itv -> itv -> bool := linear_exact_master.
Definition api_backward_gt_false_upstream : repr -> repr -> option (itv * itv) := backward_gt_false_upstream.
Definition api_backward_ne_false_upstream : repr -> repr -> option itv := backward_ne_false_upstream.
Definition api_int_cast_upstream : fmt -> IvalSpec.itv -> value := int_cast_upstream.
Definition api_double_interval_upstream : repr -> repr -> value := double_interval_upstream.

Definition api_exported_ops : Z := 50.
