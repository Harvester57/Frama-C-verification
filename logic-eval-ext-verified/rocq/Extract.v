(** * Extract: axiom audit and OCaml extraction of LogicEvalExt_core. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith QArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec.
From LogicEvalExtVerified Require Import
  ExtCommon FloatReal Lifetime EvalOpUnder Labels SpecExt LogicEvalExtApi LogicExtCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: one Print Assumptions per Theorem of every file.             *)
(** ========================================================================= *)

(* FloatReal (22 theorems) *)
Print Assumptions FloatReal.a_is_finite_sound.
Print Assumptions FloatReal.a_is_infinite_sound.
Print Assumptions FloatReal.a_is_nan_sound.
Print Assumptions FloatReal.a_is_plus_infinity_sound.
Print Assumptions FloatReal.a_is_minus_infinity_sound.
Print Assumptions FloatReal.reduce_is_finite_sound.
Print Assumptions FloatReal.reduce_is_infinite_sound.
Print Assumptions FloatReal.reduce_is_nan_sound.
Print Assumptions FloatReal.r_add_sound.
Print Assumptions FloatReal.r_neg_sound.
Print Assumptions FloatReal.r_sub_sound.
Print Assumptions FloatReal.r_scale_sound.
Print Assumptions FloatReal.r_divc_sound.
Print Assumptions FloatReal.r_min_sound.
Print Assumptions FloatReal.r_max_sound.
Print Assumptions FloatReal.r_abs_sound.
Print Assumptions FloatReal.r_cmp_sound.
Print Assumptions FloatReal.real_of_signed_zeros.
Print Assumptions FloatReal.real_of_non_finite.
Print Assumptions FloatReal.aeval_sound.
Print Assumptions FloatReal.extremum_fixed_satisfies_spec.
Print Assumptions FloatReal.cmax_in_extremum.

(* Lifetime (8 theorems) *)
Print Assumptions Lifetime.freeable_fixed_sound.
Print Assumptions Lifetime.allocable_fixed_sound.
Print Assumptions Lifetime.fresh_fixed_sound.
Print Assumptions Lifetime.a_initialized_sound.
Print Assumptions Lifetime.a_dangling_sound.
Print Assumptions Lifetime.reduce_initialized_sound.
Print Assumptions Lifetime.reduce_dangling_sound.
Print Assumptions Lifetime.apply_frees_sound.

(* EvalOpUnder (2 theorems) *)
Print Assumptions EvalOpUnder.under_fixed_satisfies_spec.
Print Assumptions EvalOpUnder.wrap_size_t_range.

(* Labels (9 theorems) *)
Print Assumptions Labels.aeval_sound.
Print Assumptions Labels.missing_label_top.
Print Assumptions Labels.post_env_sound.
Print Assumptions Labels.a_le_sound.
Print Assumptions Labels.eval_le_at_sound.
Print Assumptions Labels.loop_invariant_inductive.
Print Assumptions Labels.loop_invariant_status_sound.
Print Assumptions Labels.havoc_wf.
Print Assumptions Labels.loop_assigns_sound.

(* SpecExt (6 theorems) *)
Print Assumptions SpecExt.active_behaviors_sound.
Print Assumptions SpecExt.behavior_clause_status_satisfies_spec.
Print Assumptions SpecExt.for_behavior_annot_satisfies_spec.
Print Assumptions SpecExt.use_spec_post_satisfies_spec.
Print Assumptions SpecExt.check_from_satisfies_spec.
Print Assumptions SpecExt.result_after_from_sound.

(* LogicExtCompCertBridge (12 theorems) *)
Print Assumptions LogicExtCompCertBridge.bridge_is_finite_float.
Print Assumptions LogicExtCompCertBridge.bridge_is_nan_float32.
Print Assumptions LogicExtCompCertBridge.bridge_is_finite_float32.
Print Assumptions LogicExtCompCertBridge.bridge_signed_zero_equal.
Print Assumptions LogicExtCompCertBridge.bridge_signed_zero_equal32.
Print Assumptions LogicExtCompCertBridge.bridge_alloc_freeable.
Print Assumptions LogicExtCompCertBridge.bridge_free_not_freeable.
Print Assumptions LogicExtCompCertBridge.bridge_free_keeps_valid_block.
Print Assumptions LogicExtCompCertBridge.bridge_free_lifetime.
Print Assumptions LogicExtCompCertBridge.bridge_loop_invariant.
Print Assumptions LogicExtCompCertBridge.bridge_loop_assigns.
Print Assumptions LogicExtCompCertBridge.bridge_call_contract.

(* NegativeWitnesses (25 theorems) *)
Print Assumptions NegativeWitnesses.companion_freeable_ignores_free_upstream_valid.
Print Assumptions NegativeWitnesses.companion_freeable_ignores_free_fixed_invalid.
Print Assumptions NegativeWitnesses.refute_buggy_freeable_ignores_free.
Print Assumptions NegativeWitnesses.fixed_freeable_ignores_free_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_extremum_real_empty_range_crash_upstream_aborts.
Print Assumptions NegativeWitnesses.companion_extremum_real_empty_range_crash_cast_only_total.
Print Assumptions NegativeWitnesses.refute_buggy_extremum_real_empty_range_crash.
Print Assumptions NegativeWitnesses.fixed_extremum_real_empty_range_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_extremum_real_empty_range_crash_max_contained.
Print Assumptions NegativeWitnesses.refute_buggy_offsm_under_interval_misaligned.
Print Assumptions NegativeWitnesses.fixed_offsm_under_interval_misaligned_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_offsm_under_interval_misaligned_fixed_drops_7.
Print Assumptions NegativeWitnesses.companion_from_verify_under_assigns_zone_upstream_valid.
Print Assumptions NegativeWitnesses.companion_from_verify_under_assigns_zone_fixed_unknown.
Print Assumptions NegativeWitnesses.refute_buggy_from_verify_under_assigns_zone.
Print Assumptions NegativeWitnesses.fixed_from_verify_under_assigns_zone_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_use_spec_post_valid_without_hyps.
Print Assumptions NegativeWitnesses.fixed_use_spec_post_valid_without_hyps_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_use_spec_post_valid_without_hyps_fixed_not_valid.
Print Assumptions NegativeWitnesses.refute_buggy_per_behavior_unknown_assumes_active.
Print Assumptions NegativeWitnesses.fixed_per_behavior_unknown_assumes_active_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_per_behavior_unknown_assumes_active_statuses.
Print Assumptions NegativeWitnesses.refute_buggy_for_behavior_annot_raw_status.
Print Assumptions NegativeWitnesses.fixed_for_behavior_annot_raw_status_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_for_behavior_annot_raw_status_statuses.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
(** (the directives of fval-verified/rocq/Extract.v)                          *)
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
Extract Inlined Constant Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.gcdn => "(fun _ a b -> Zarith_shim.z_gcd a b)".
Extract Inlined Constant BinPos.Pos.size => "(fun _ -> Zarith_shim.z_zero)".
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant BinPos.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.iter => "(fun _ x _ -> x)".
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.NatDef.N.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant BinPos.Pos.succ_double_mask => "(fun x -> x)".
Extract Inlined Constant BinPos.Pos.double_mask => "(fun x -> x)".
Extract Inlined Constant BinPos.Pos.double_pred_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ_double_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.double_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.double_pred_mask => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> x)".
Extract Inlined Constant Z.even => "(fun _ -> false)".
Extract Inlined Constant Z.sqrtrem => "(fun a -> (a, a))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even => "(fun _ -> false)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> x)".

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

Extraction "logic_eval_ext_core_rocq.ml"
  LogicEvalExtApi.api_is_finite
  LogicEvalExtApi.api_is_infinite
  LogicEvalExtApi.api_is_nan
  LogicEvalExtApi.api_is_plus_infinity
  LogicEvalExtApi.api_is_minus_infinity
  LogicEvalExtApi.api_reduce_is_finite
  LogicEvalExtApi.api_reduce_is_nan
  LogicEvalExtApi.api_q
  LogicEvalExtApi.api_r_range
  LogicEvalExtApi.api_r_mem
  LogicEvalExtApi.api_r_add
  LogicEvalExtApi.api_r_sub
  LogicEvalExtApi.api_r_neg
  LogicEvalExtApi.api_r_scale
  LogicEvalExtApi.api_r_divc
  LogicEvalExtApi.api_r_min
  LogicEvalExtApi.api_r_max
  LogicEvalExtApi.api_r_abs
  LogicEvalExtApi.api_r_cmp
  LogicEvalExtApi.api_qmin
  LogicEvalExtApi.api_qmax
  LogicEvalExtApi.api_qabs
  LogicEvalExtApi.api_qle
  LogicEvalExtApi.api_qeq
  LogicEvalExtApi.api_ceval
  LogicEvalExtApi.api_aeval
  LogicEvalExtApi.api_extremum
  LogicEvalExtApi.api_extremum_upstream
  LogicEvalExtApi.api_cmax
  LogicEvalExtApi.api_itv_single
  LogicEvalExtApi.api_itv_range
  LogicEvalExtApi.api_itv_mem
  LogicEvalExtApi.api_freeable
  LogicEvalExtApi.api_freeable_upstream
  LogicEvalExtApi.api_allocable
  LogicEvalExtApi.api_fresh
  LogicEvalExtApi.api_initialized
  LogicEvalExtApi.api_dangling
  LogicEvalExtApi.api_reduce_initialized
  LogicEvalExtApi.api_reduce_dangling
  LogicEvalExtApi.api_apply_frees
  LogicEvalExtApi.api_under
  LogicEvalExtApi.api_under_upstream
  LogicEvalExtApi.api_aeval_at
  LogicEvalExtApi.api_ceval_at
  LogicEvalExtApi.api_le_at
  LogicEvalExtApi.api_havoc
  LogicEvalExtApi.api_active_behaviors
  LogicEvalExtApi.api_behavior_clause
  LogicEvalExtApi.api_per_behavior_upstream
  LogicEvalExtApi.api_for_behavior
  LogicEvalExtApi.api_for_behavior_upstream
  LogicEvalExtApi.api_use_spec_post
  LogicEvalExtApi.api_use_spec_post_upstream
  LogicEvalExtApi.api_check_from
  LogicEvalExtApi.api_check_from_upstream
  LogicEvalExtApi.api_result_after_from
  LogicEvalExtApi.api_st_implies
  LogicEvalExtApi.api_st_not.
