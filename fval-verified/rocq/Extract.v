From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast
  FvalExt FvalBits NegativeWitnesses FvalApi FvalCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: every top-level well-formedness, soundness, and refutation   *)
(** theorem across FvalSpec, FvalLattice, FvalArith, FvalBackward, FvalCast,  *)
(** NegativeWitnesses, FvalApi, and FvalCompCertBridge.                       *)
(** Discrete theorems MUST print "Closed under the global context".           *)
(** Flocq-backed theorems may only use the 4 standard Stdlib.Reals axioms.    *)
(** ========================================================================= *)

(* FvalSpec (32 theorems - all discrete) *)
Print Assumptions FvalSpec.nan_wf.
Print Assumptions FvalSpec.nan_sound.
Print Assumptions FvalSpec.pos_infinity_wf.
Print Assumptions FvalSpec.pos_infinity_sound.
Print Assumptions FvalSpec.neg_infinity_wf.
Print Assumptions FvalSpec.neg_infinity_sound.
Print Assumptions FvalSpec.singleton_wf.
Print Assumptions FvalSpec.singleton_sound.
Print Assumptions FvalSpec.inject_wf.
Print Assumptions FvalSpec.inject_sound.
Print Assumptions FvalSpec.inject_bottom_spec.
Print Assumptions FvalSpec.top_wf.
Print Assumptions FvalSpec.top_sound.
Print Assumptions FvalSpec.top_finite_wf.
Print Assumptions FvalSpec.top_finite_sound.
Print Assumptions FvalSpec.add_nan_wf.
Print Assumptions FvalSpec.add_nan_sound.
Print Assumptions FvalSpec.add_pos_infinity_wf.
Print Assumptions FvalSpec.add_pos_infinity_sound.
Print Assumptions FvalSpec.add_neg_infinity_wf.
Print Assumptions FvalSpec.add_neg_infinity_sound.
Print Assumptions FvalSpec.is_finite_sound.
Print Assumptions FvalSpec.is_infinite_sound.
Print Assumptions FvalSpec.is_not_nan_sound.
Print Assumptions FvalSpec.is_negative_sound.
Print Assumptions FvalSpec.contains_pos_zero_sound.
Print Assumptions FvalSpec.contains_neg_zero_sound.
Print Assumptions FvalSpec.contains_a_zero_sound.
Print Assumptions FvalSpec.contains_non_zero_sound.
Print Assumptions FvalSpec.contains_pos_infinity_sound.
Print Assumptions FvalSpec.contains_neg_infinity_sound.
Print Assumptions FvalSpec.contains_nan_sound.

(* FvalLattice (9 theorems - all discrete) *)
Print Assumptions FvalLattice.is_included_sound.
Print Assumptions FvalLattice.is_included_complete.
Print Assumptions FvalLattice.join_wf.
Print Assumptions FvalLattice.join_sound.
Print Assumptions FvalLattice.narrow_wf.
Print Assumptions FvalLattice.narrow_sound.
Print Assumptions FvalLattice.narrow_complete.
Print Assumptions FvalLattice.widen_wf.
Print Assumptions FvalLattice.widen_sound.

(* FvalArith (22 theorems: 12 discrete, 10 Flocq-backed) *)
Print Assumptions FvalArith.neg_wf.
Print Assumptions FvalArith.neg_sound.
Print Assumptions FvalArith.abs_wf.
Print Assumptions FvalArith.abs_sound.
Print Assumptions FvalArith.floor_wf.
Print Assumptions FvalArith.floor_sound.
Print Assumptions FvalArith.ceil_wf.
Print Assumptions FvalArith.ceil_sound.
Print Assumptions FvalArith.trunc_wf.
Print Assumptions FvalArith.trunc_sound.
Print Assumptions FvalArith.round_wf.
Print Assumptions FvalArith.round_sound.
Print Assumptions FvalArith.sqrt_wf.
Print Assumptions FvalArith.sqrt_sound.
Print Assumptions FvalArith.add_wf.
Print Assumptions FvalArith.add_sound.
Print Assumptions FvalArith.sub_wf.
Print Assumptions FvalArith.sub_sound.
Print Assumptions FvalArith.mul_wf.
Print Assumptions FvalArith.mul_sound.
Print Assumptions FvalArith.div_wf.
Print Assumptions FvalArith.div_sound.
Print Assumptions FvalArith.sqrt_outward_wf.
Print Assumptions FvalArith.sqrt_outward_sound.
Print Assumptions FvalArith.add_outward_wf.
Print Assumptions FvalArith.add_outward_sound.
Print Assumptions FvalArith.sub_outward_wf.
Print Assumptions FvalArith.sub_outward_sound.
Print Assumptions FvalArith.mul_outward_wf.
Print Assumptions FvalArith.mul_outward_sound.
Print Assumptions FvalArith.div_outward_wf.
Print Assumptions FvalArith.div_outward_sound.

(* FvalBackward (15 theorems: 11 discrete, 4 Flocq-backed) *)
Print Assumptions FvalBackward.forward_comp_sound.
Print Assumptions FvalBackward.backward_comp_left_true_wf.
Print Assumptions FvalBackward.backward_comp_left_false_wf.
Print Assumptions FvalBackward.backward_comp_left_true_sound.
Print Assumptions FvalBackward.backward_comp_left_false_sound.
Print Assumptions FvalBackward.backward_is_nan_wf.
Print Assumptions FvalBackward.backward_is_nan_sound.
Print Assumptions FvalBackward.backward_is_infinite_wf.
Print Assumptions FvalBackward.backward_is_infinite_sound.
Print Assumptions FvalBackward.backward_is_finite_wf.
Print Assumptions FvalBackward.backward_is_finite_sound.
Print Assumptions FvalBackward.backward_add_wf.
Print Assumptions FvalBackward.backward_sub_wf.
Print Assumptions FvalBackward.backward_add_sound.
Print Assumptions FvalBackward.backward_sub_sound.
Print Assumptions FvalBackward.backward_comp_left_true_inexact_wf.
Print Assumptions FvalBackward.backward_comp_left_false_inexact_wf.
Print Assumptions FvalBackward.backward_comp_left_true_inexact_sound.
Print Assumptions FvalBackward.backward_comp_left_false_inexact_sound.
Print Assumptions FvalBackward.backward_is_finite_inexact_wf.
Print Assumptions FvalBackward.backward_is_finite_inexact_sound.
Print Assumptions FvalBackward.backward_is_infinite_inexact_wf.
Print Assumptions FvalBackward.backward_is_infinite_inexact_sound.
Print Assumptions FvalBackward.backward_add_inexact_wf.
Print Assumptions FvalBackward.backward_sub_inexact_wf.
Print Assumptions FvalBackward.backward_add_inexact_sound.
Print Assumptions FvalBackward.backward_sub_inexact_sound.

(* FvalCast (22 theorems: 6 discrete, 16 Flocq-backed) *)
Print Assumptions FvalCast.forward_cast_id_wf.
Print Assumptions FvalCast.forward_cast_id_sound.
Print Assumptions FvalCast.backward_cast_id_wf.
Print Assumptions FvalCast.backward_cast_id_sound.
Print Assumptions FvalCast.cast_float_to_int_wf.
Print Assumptions FvalCast.cast_float_to_int_sound.
Print Assumptions FvalCast.forward_cast_gen_wf.
Print Assumptions FvalCast.forward_cast_gen_sound.
Print Assumptions FvalCast.forward_cast_s2d_wf.
Print Assumptions FvalCast.forward_cast_s2d_sound.
Print Assumptions FvalCast.forward_cast_d2s_wf.
Print Assumptions FvalCast.forward_cast_d2s_sound.
Print Assumptions FvalCast.backward_cast_narrow_gen_wf.
Print Assumptions FvalCast.backward_cast_s2d_wf.
Print Assumptions FvalCast.backward_cast_narrow_gen_sound.
Print Assumptions FvalCast.backward_cast_s2d_sound.
Print Assumptions FvalCast.backward_cast_widen_gen_wf.
Print Assumptions FvalCast.backward_cast_d2s_wf.
Print Assumptions FvalCast.backward_cast_widen_gen_sound.
Print Assumptions FvalCast.backward_cast_d2s_sound.
Print Assumptions FvalCast.cast_int_to_float_wf.
Print Assumptions FvalCast.cast_int_to_float_sound.
Print Assumptions FvalCast.backward_cast_inexact_s_wf.
Print Assumptions FvalCast.backward_cast_inexact_s_sound.
Print Assumptions FvalCast.backward_cast_inexact_d_wf.
Print Assumptions FvalCast.backward_cast_inexact_d_sound.
Print Assumptions FvalCast.cast_int_to_float_outward_wf.
Print Assumptions FvalCast.cast_int_to_float_outward_sound.

(* NegativeWitnesses (10 theorems: 4 core refutations discrete, 6 Flocq-backed) *)
Print Assumptions NegativeWitnesses.refute_buggy_backward_cast_d2s.
Print Assumptions NegativeWitnesses.refute_buggy_backward_cast_d2s_pos_inf.
Print Assumptions NegativeWitnesses.refute_buggy_backward_add.
Print Assumptions NegativeWitnesses.refute_buggy_backward_sub.
Print Assumptions NegativeWitnesses.refute_buggy_backward_cast_d2s_flocq.
Print Assumptions NegativeWitnesses.fixed_backward_cast_d2s_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_backward_add_flocq.
Print Assumptions NegativeWitnesses.fixed_backward_add_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_backward_sub_flocq.
Print Assumptions NegativeWitnesses.fixed_backward_sub_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_double_round_int_to_single.
Print Assumptions NegativeWitnesses.fixed_cast_int_to_float_single_exact.

(* FvalExt (27 theorems: 22 discrete, 5 Flocq-backed) *)
Print Assumptions FvalExt.is_singleton_sound.
Print Assumptions FvalExt.has_greater_min_bound_spec.
Print Assumptions FvalExt.has_greater_min_bound_antisym.
Print Assumptions FvalExt.has_smaller_max_bound_spec.
Print Assumptions FvalExt.has_smaller_max_bound_antisym.
Print Assumptions FvalExt.flt_next_frama_pos_inf.
Print Assumptions FvalExt.flt_next_frama_neg_inf.
Print Assumptions FvalExt.flt_prev_frama_pos_inf.
Print Assumptions FvalExt.flt_prev_frama_neg_inf.
Print Assumptions FvalExt.flt_next_frama_neg_zero.
Print Assumptions FvalExt.flt_next_frama_pos_zero.
Print Assumptions FvalExt.flt_prev_frama_pos_zero.
Print Assumptions FvalExt.flt_prev_frama_neg_zero.
Print Assumptions FvalExt.flt_next_frama_finite_gt.
Print Assumptions FvalExt.flt_next_frama_adjacent.
Print Assumptions FvalExt.flt_prev_frama_finite_lt.
Print Assumptions FvalExt.flt_prev_frama_adjacent.
Print Assumptions FvalExt.widen_hints_single_wf.
Print Assumptions FvalExt.widen_hints_single_sound.
Print Assumptions FvalExt.widen_hints_wf.
Print Assumptions FvalExt.widen_hints_sound.
Print Assumptions FvalExt.widen_hints_included.
Print Assumptions FvalExt.fval_subdivide_wf.
Print Assumptions FvalExt.fval_subdivide_sound.
Print Assumptions FvalExt.fval_subdivide_disjoint.
Print Assumptions FvalExt.fval_subdivide_progress.
Print Assumptions FvalExt.fval_subdivide_none_iff.

(* FvalBits (6 theorems - all discrete) *)
Print Assumptions FvalBits.bits_of_float32_list_wf.
Print Assumptions FvalBits.bits_of_float32_list_disjoint.
Print Assumptions FvalBits.bits_of_float32_list_sound.
Print Assumptions FvalBits.bits_of_float64_list_wf.
Print Assumptions FvalBits.bits_of_float64_list_disjoint.
Print Assumptions FvalBits.bits_of_float64_list_sound.

(* FvalApi (27 theorems: 22 discrete wrapper specs + 5 Flocq-backed) *)
Print Assumptions FvalApi.forward_cast_wf.
Print Assumptions FvalApi.forward_cast_sound.
Print Assumptions FvalApi.backward_cast_wf.
Print Assumptions FvalApi.backward_cast_sound.
Print Assumptions FvalApi.api_top_finite_wf.
Print Assumptions FvalApi.api_top_finite_sound.
Print Assumptions FvalApi.api_inject_bottom_spec.
Print Assumptions FvalApi.api_inject_sound.
Print Assumptions FvalApi.api_is_included_iff.
Print Assumptions FvalApi.api_join_sound.
Print Assumptions FvalApi.api_narrow_sound.
Print Assumptions FvalApi.api_contains_a_zero_sound.
Print Assumptions FvalApi.api_contains_pos_zero_sound.
Print Assumptions FvalApi.api_contains_neg_zero_sound.
Print Assumptions FvalApi.api_contains_non_zero_sound.
Print Assumptions FvalApi.api_contains_pos_infinity_sound.
Print Assumptions FvalApi.api_contains_neg_infinity_sound.
Print Assumptions FvalApi.api_contains_nan_sound.
Print Assumptions FvalApi.api_add_sound.
Print Assumptions FvalApi.api_sub_sound.
Print Assumptions FvalApi.api_mul_sound.
Print Assumptions FvalApi.api_div_sound.
Print Assumptions FvalApi.api_sqrt_sound.
Print Assumptions FvalApi.api_floor_sound.
Print Assumptions FvalApi.api_ceil_sound.
Print Assumptions FvalApi.api_trunc_sound.
Print Assumptions FvalApi.api_round_sound.
Print Assumptions FvalApi.api_backward_comp_left_true_sound.
Print Assumptions FvalApi.api_backward_comp_left_false_sound.
Print Assumptions FvalApi.api_backward_is_finite_sound.
Print Assumptions FvalApi.api_backward_is_infinite_sound.
Print Assumptions FvalApi.api_backward_is_nan_sound.
Print Assumptions FvalApi.api_backward_add_sound.
Print Assumptions FvalApi.api_backward_sub_sound.
Print Assumptions FvalApi.api_cast_int_to_float_sound.
Print Assumptions FvalApi.api_is_singleton_sound.
Print Assumptions FvalApi.api_next_float_frama_finite_gt.
Print Assumptions FvalApi.api_prev_float_frama_finite_lt.
Print Assumptions FvalApi.api_next_float_frama_inexact_id.
Print Assumptions FvalApi.api_prev_float_frama_inexact_id.
Print Assumptions FvalApi.api_widen_hints_sound.
Print Assumptions FvalApi.api_subdivide_inexact_sound.

(* FvalCompCertBridge (48 upstream CompCert 3.18 bridge theorems: 18 discrete, 30 Flocq-backed) *)
Print Assumptions FvalCompCertBridge.compcert_float_neg_sound.
Print Assumptions FvalCompCertBridge.compcert_float_abs_sound.
Print Assumptions FvalCompCertBridge.compcert_float_sqrt_sound.
Print Assumptions FvalCompCertBridge.compcert_float_add_sound.
Print Assumptions FvalCompCertBridge.compcert_float_sub_sound.
Print Assumptions FvalCompCertBridge.compcert_float_mul_sound.
Print Assumptions FvalCompCertBridge.compcert_float_div_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_neg_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_abs_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_sqrt_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_add_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_sub_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_mul_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_div_sound.
Print Assumptions FvalCompCertBridge.compcert_float_forward_comp_sound.
Print Assumptions FvalCompCertBridge.compcert_float_backward_comp_left_true_sound.
Print Assumptions FvalCompCertBridge.compcert_float_backward_comp_left_false_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_forward_comp_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_backward_comp_left_true_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_backward_comp_left_false_sound.
Print Assumptions FvalCompCertBridge.compcert_float_backward_add_sound.
Print Assumptions FvalCompCertBridge.compcert_float_backward_sub_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_backward_add_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_backward_sub_sound.
Print Assumptions FvalCompCertBridge.compcert_float_of_single_forward_sound.
Print Assumptions FvalCompCertBridge.compcert_float_of_single_backward_sound.
Print Assumptions FvalCompCertBridge.compcert_float_to_single_forward_sound.
Print Assumptions FvalCompCertBridge.compcert_float_to_single_backward_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_of_double_forward_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_of_double_backward_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_to_double_forward_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_to_double_backward_sound.
Print Assumptions FvalCompCertBridge.compcert_float_of_int_sound.
Print Assumptions FvalCompCertBridge.compcert_float_of_intu_sound.
Print Assumptions FvalCompCertBridge.compcert_float_of_long_sound.
Print Assumptions FvalCompCertBridge.compcert_float_of_longu_sound.
Print Assumptions FvalCompCertBridge.compcert_float_to_int_sound.
Print Assumptions FvalCompCertBridge.compcert_float_to_intu_sound.
Print Assumptions FvalCompCertBridge.compcert_float_to_long_sound.
Print Assumptions FvalCompCertBridge.compcert_float_to_longu_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_of_int_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_of_intu_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_of_long_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_of_longu_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_to_int_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_to_intu_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_to_long_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_to_longu_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_bits_of_float32_list_exact.
Print Assumptions FvalCompCertBridge.compcert_float32_bits_of_float32_list_sound.
Print Assumptions FvalCompCertBridge.compcert_float_bits_of_float64_list_exact.
Print Assumptions FvalCompCertBridge.compcert_float_bits_of_float64_list_sound.
Print Assumptions FvalCompCertBridge.compcert_float32_subdivide_exact.
Print Assumptions FvalCompCertBridge.compcert_float_subdivide_exact.

(** ========================================================================= *)
(** Native OCaml + Zarith + Float_shim extraction directives                  *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Float_shim.

Extract Inductive positive => "Zarith_shim.z"
  [ "Zarith_shim.z_2p1"
    "Zarith_shim.z_2p"
    "Zarith_shim.z_one" ]
  "Zarith_shim.z_pos_case".

Extract Inductive Z => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" "Zarith_shim.z_opp" ]
  "Zarith_shim.z_case".

Extract Inductive N => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" ]
  "Zarith_shim.z_n_case".

Extract Inductive nat => "int"
  [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n = 0 then fO () else fS (n - 1))".

Extract Inductive comparison => "int"
  [ "0" "(-1)" "1" ]
  "(fun fEq fLt fGt c -> if c = 0 then fEq () else if c < 0 then fLt () else fGt ())".

Extract Inlined Constant Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Z.abs => "Zarith_shim.z_abs".
Extract Inlined Constant Z.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Z.pred => "Zarith_shim.z_pred".
Extract Inlined Constant Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Z.geb => "Zarith_shim.z_geb".
Extract Inlined Constant Z.gtb => "Zarith_shim.z_gtb".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo => "Zarith_shim.z_fmod".
Extract Inlined Constant Z.quot => "Zarith_shim.z_quot".
Extract Inlined Constant Z.rem => "Zarith_shim.z_rem".
Extract Inlined Constant Z.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant Z.lcm => "Zarith_shim.z_lcm".
Extract Inlined Constant Z.pow => "Zarith_shim.z_pow".
Extract Inlined Constant Z.land => "Zarith_shim.z_land".
Extract Inlined Constant Z.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Z.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Z.lnot => "Zarith_shim.z_lnot".
Extract Inlined Constant Z.log2 => "Zarith_shim.z_log2".
Extract Inlined Constant Z.shiftr => "Zarith_shim.z_shiftr".
Extract Inlined Constant Z.shiftl => "Zarith_shim.z_shiftl".

(* Prune unreachable Stdlib Z/Pos/N internal helpers so dead definitions do
   not collide with or rename top-level FVAL_CORE exports. *)
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2_up => "(fun a -> Zarith_shim.z_shiftr (Zarith_shim.z_succ a) Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Nsucc_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Ndouble => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.even => "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even => "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".

(* IEEE-754 float type, rounding modes, and audited Float_shim primitives *)
Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun _ _ _ -> assert false)" ]
  "(fun _ _ _ _ _ -> assert false)".

Extract Inductive BinarySingleNaN.mode => "Float_shim.rmode"
  [ "Float_shim.NE"
    "Float_shim.ZR"
    "Float_shim.DN"
    "Float_shim.UP"
    "Float_shim.NA" ].

Extract Inductive FvalFloat.int_round_mode => "int"
  [ "0" "1" "2" "3" ]
  "(fun fFl fCe fTr fRd m -> if m = 0 then fFl () else if m = 1 then fCe () else if m = 2 then fTr () else fRd ())".

Extract Inlined Constant FvalFloat.flt_zero => "(fun _ _ -> Float_shim.f_zero)".
Extract Inlined Constant FvalFloat.flt_inf => "(fun _ _ -> Float_shim.f_inf)".
Extract Inlined Constant FvalFloat.flt_nan => "(fun _ _ -> Float_shim.f_nan)".
Extract Inlined Constant FvalFloat.flt_max_fin => "Float_shim.f_max_fin".
Extract Inlined Constant FvalFloat.flt_min_sub => "Float_shim.f_min_sub".
Extract Inlined Constant FvalFloat.flt_is_nan => "(fun _ _ -> Float_shim.f_is_nan)".
Extract Inlined Constant FvalFloat.flt_is_inf => "(fun _ _ -> Float_shim.f_is_inf)".
Extract Inlined Constant FvalFloat.flt_is_finite => "(fun _ _ -> Float_shim.f_is_finite)".
Extract Inlined Constant FvalFloat.flt_sign => "(fun _ _ -> Float_shim.f_sign)".
Extract Inlined Constant FvalFloat.flt_total_compare => "(fun _ _ -> Float_shim.f_total_compare)".
Extract Inlined Constant FvalFloat.flt_ieee_compare => "(fun _ _ -> Float_shim.f_ieee_compare)".
Extract Inlined Constant FvalFloat.flt_neg => "(fun _ _ -> Float_shim.f_neg)".
Extract Inlined Constant FvalFloat.flt_abs => "(fun _ _ -> Float_shim.f_abs)".
Extract Inlined Constant FvalFloat.flt_next => "Float_shim.f_next".
Extract Inlined Constant FvalFloat.flt_prev => "Float_shim.f_prev".
Extract Inlined Constant FvalFloat.flt_add => "Float_shim.f_add".
Extract Inlined Constant FvalFloat.flt_sub => "Float_shim.f_sub".
Extract Inlined Constant FvalFloat.flt_mul => "Float_shim.f_mul".
Extract Inlined Constant FvalFloat.flt_div => "Float_shim.f_div".
Extract Inlined Constant FvalFloat.flt_sqrt => "Float_shim.f_sqrt".
Extract Inlined Constant FvalFloat.flt_round_integral =>
  "(fun _ _ rm x -> if rm = 0 then Float_shim.f_floor x else if rm = 1 then Float_shim.f_ceil x else if rm = 2 then Float_shim.f_trunc x else Float_shim.f_round x)".
Extract Inlined Constant FvalFloat.flt_floor => "(fun _ _ -> Float_shim.f_floor)".
Extract Inlined Constant FvalFloat.flt_ceil => "(fun _ _ -> Float_shim.f_ceil)".
Extract Inlined Constant FvalFloat.flt_trunc => "(fun _ _ -> Float_shim.f_trunc)".
Extract Inlined Constant FvalFloat.flt_round => "(fun _ _ -> Float_shim.f_round)".
Extract Inlined Constant FvalFloat.flt_conv => "Float_shim.f_conv".
Extract Inlined Constant FvalFloat.flt_of_Z => "Float_shim.f_of_Z".
Extract Inlined Constant FvalFloat.flt_trunc_to_Z => "(fun _ _ -> Float_shim.f_trunc_to_Z)".
(* Inline overflow-free IEEE-754 bit-level conversions without modifying
   zarith_shim.ml or float_shim.ml. *)
Extract Inlined Constant FvalBits.fb_flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant FvalBits.fb_flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".

(* Inline internal precision-parameterized definitions so FvalApi exports
   keep exact un-renamed FVAL_CORE identifiers. *)
Extraction Inline
  FvalSpec.nan
  FvalSpec.pos_infinity
  FvalSpec.neg_infinity
  FvalSpec.singleton
  FvalSpec.inject
  FvalSpec.top
  FvalSpec.top_finite
  FvalSpec.is_finite
  FvalSpec.is_infinite
  FvalSpec.is_not_nan
  FvalSpec.is_negative
  FvalSpec.contains_a_zero
  FvalSpec.contains_pos_zero
  FvalSpec.contains_neg_zero
  FvalSpec.contains_non_zero
  FvalSpec.contains_pos_infinity
  FvalSpec.contains_neg_infinity
  FvalSpec.contains_nan
  FvalLattice.is_included
  FvalLattice.join
  FvalLattice.narrow
  FvalLattice.widen
  FvalArith.neg
  FvalArith.abs
  FvalArith.add
  FvalArith.sub
  FvalArith.mul
  FvalArith.div
  FvalArith.sqrt
  FvalArith.floor
  FvalArith.ceil
  FvalArith.trunc
  FvalArith.round
  FvalBackward.forward_comp
  FvalBackward.backward_comp_left_true
  FvalBackward.backward_comp_left_false
  FvalBackward.backward_is_finite
  FvalBackward.backward_is_infinite
  FvalBackward.backward_is_nan
  FvalBackward.backward_add
  FvalBackward.backward_sub
  FvalCast.cast_int_to_float
  FvalCast.cast_float_to_int
  FvalExt.is_singleton
  FvalExt.has_greater_min_bound
  FvalExt.has_smaller_max_bound
  FvalExt.flt_next_frama
  FvalExt.flt_prev_frama
  FvalExt.widen_hints
  FvalExt.fval_subdivide
  FvalBits.bits_of_float32_list
  FvalBits.bits_of_float64_list.

(* The operations Frama-C calls (dropin-integration/kernel_v11_patch: float_interval.ml,
   fval.ml, ival.ml), with the casts forward_cast_d2s and forward_cast_id and the
   binary64 parameters default_prec and default_emax that Fc_verified.forward_cast
   applies. The differential harness links fval_diff_rocq.ml, extracted by
   ExtractDiff.v under the same directives, which adds the operations no Frama-C
   file calls: widen (Frama-C calls widen_hints), forward_cast (Frama-C calls the
   two casts above) and cast_float_to_int (Ival routes it to Cvalue_core). *)
Extraction "fval_core_rocq.ml"
  FvalApi.nan
  FvalApi.pos_infinity
  FvalApi.neg_infinity
  FvalApi.singleton
  FvalApi.inject
  FvalApi.top
  FvalApi.top_finite
  FvalApi.is_included
  FvalApi.join
  FvalApi.narrow
  FvalApi.is_finite
  FvalApi.is_infinite
  FvalApi.is_not_nan
  FvalApi.is_negative
  FvalApi.contains_a_zero
  FvalApi.contains_pos_zero
  FvalApi.contains_neg_zero
  FvalApi.contains_non_zero
  FvalApi.contains_pos_infinity
  FvalApi.contains_neg_infinity
  FvalApi.contains_nan
  FvalApi.neg
  FvalApi.abs
  FvalApi.add
  FvalApi.sub
  FvalApi.mul
  FvalApi.div
  FvalApi.sqrt
  FvalApi.floor
  FvalApi.ceil
  FvalApi.trunc
  FvalApi.round
  FvalApi.forward_comp
  FvalApi.backward_comp_left_true
  FvalApi.backward_comp_left_false
  FvalApi.backward_is_finite
  FvalApi.backward_is_infinite
  FvalApi.backward_is_nan
  FvalApi.backward_add
  FvalApi.backward_sub
  FvalCast.forward_cast_d2s
  FvalCast.forward_cast_id
  FvalApi.default_prec
  FvalApi.default_emax
  FvalApi.backward_cast
  FvalApi.cast_int_to_float
  FvalApi.is_singleton
  FvalApi.has_greater_min_bound
  FvalApi.has_smaller_max_bound
  FvalApi.next_float_frama
  FvalApi.prev_float_frama
  FvalApi.widen_hints
  FvalApi.subdivide
  FvalApi.bits_of_float32_list
  FvalApi.bits_of_float64_list.
