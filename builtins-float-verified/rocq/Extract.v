From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
From BuiltinsFloatVerified Require Import
  FloatBuiltinTypes IEEE754Helpers FloatBuiltins FloatBuiltinWrapper SplitMiscBuiltins BuiltinsFloatCompCertBridge NegativeWitnesses BuiltinsFloatApi.

(** ========================================================================= *)
(** Axiom audit: one Print Assumptions per Theorem of every theory file.      *)
(** Discrete theorems must print "Closed under the global context"; the      *)
(** Flocq-backed ones listed in verify.sh may use only the 4 Stdlib.Reals     *)
(** axioms.  This block is regenerated from the Theorem set.                  *)
(** ========================================================================= *)

(* IEEE754Helpers (3 theorems) *)
Print Assumptions IEEE754Helpers.elementary_abs_fixed_sound.
Print Assumptions IEEE754Helpers.linear_exact_sound.
Print Assumptions IEEE754Helpers.addition_exact_sound.
(* FloatBuiltins (16 theorems) *)
Print Assumptions FloatBuiltins.approx_un_wf.
Print Assumptions FloatBuiltins.approx_un_sound.
Print Assumptions FloatBuiltins.log_aux_wf.
Print Assumptions FloatBuiltins.log_aux_sound.
Print Assumptions FloatBuiltins.acos_asin_wf.
Print Assumptions FloatBuiltins.acos_asin_sound.
Print Assumptions FloatBuiltins.cos_sin_wf.
Print Assumptions FloatBuiltins.cos_sin_sound.
Print Assumptions FloatBuiltins.pow_wf.
Print Assumptions FloatBuiltins.pow_sound.
Print Assumptions FloatBuiltins.atan2_wf.
Print Assumptions FloatBuiltins.atan2_sound.
Print Assumptions FloatBuiltins.fmod_wf.
Print Assumptions FloatBuiltins.fmod_sound.
Print Assumptions FloatBuiltins.fabs_sound.
Print Assumptions FloatBuiltins.fabs_wf.
(* FloatBuiltinWrapper (9 theorems) *)
Print Assumptions FloatBuiltinWrapper.remove_special_sound.
Print Assumptions FloatBuiltinWrapper.arity1_sound.
Print Assumptions FloatBuiltinWrapper.arity2_sound.
Print Assumptions FloatBuiltinWrapper.builtin_float64_arity1_sound.
Print Assumptions FloatBuiltinWrapper.builtin_float32_arity1_sound.
Print Assumptions FloatBuiltinWrapper.builtin_float64_arity2_sound.
Print Assumptions FloatBuiltinWrapper.builtin_float32_arity2_sound.
Print Assumptions FloatBuiltinWrapper.builtin_arity1_address_topified.
Print Assumptions FloatBuiltinWrapper.builtin_arity1_bottom_empty.
(* SplitMiscBuiltins (14 theorems) *)
Print Assumptions SplitMiscBuiltins.split_v_cover.
Print Assumptions SplitMiscBuiltins.split_v_pieces_included.
Print Assumptions SplitMiscBuiltins.split_v_join_equal.
Print Assumptions SplitMiscBuiltins.split_v_flags_preserved.
Print Assumptions SplitMiscBuiltins.aux_split_total_sound.
Print Assumptions SplitMiscBuiltins.add_watch_identity.
Print Assumptions SplitMiscBuiltins.abstract_min_sound.
Print Assumptions SplitMiscBuiltins.abstract_max_sound.
Print Assumptions SplitMiscBuiltins.interval_contract_sound.
Print Assumptions SplitMiscBuiltins.interval_contract_inverted.
Print Assumptions SplitMiscBuiltins.float_interval_contract_sound.
Print Assumptions SplitMiscBuiltins.float_interval_contract_nan_bound_top.
Print Assumptions SplitMiscBuiltins.float_interval_contract_inverted.
Print Assumptions SplitMiscBuiltins.make_unknown_sound.
(* BuiltinsFloatCompCertBridge (12 theorems) *)
Print Assumptions BuiltinsFloatCompCertBridge.compcert_fabs64_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_fabs32_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_sqrt64_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_sqrt32_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_builtin_sqrt_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_builtin_sqrtf_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_builtin_fabs_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_builtin_fabsf_sound.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_split_level_crash_reachable.
Print Assumptions BuiltinsFloatCompCertBridge.compcert_split_level_fixed_total.
Print Assumptions BuiltinsFloatCompCertBridge.api_next_float_adjacent.
Print Assumptions BuiltinsFloatCompCertBridge.api_prev_float_adjacent.
(* NegativeWitnesses (12 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_pow_nan_special_values.
Print Assumptions NegativeWitnesses.refute_buggy_pow_nan_special_values_one.
Print Assumptions NegativeWitnesses.fixed_pow_nan_special_values_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_split_level_overflow.
Print Assumptions NegativeWitnesses.refute_buggy_split_level_overflow_max_int64.
Print Assumptions NegativeWitnesses.fixed_split_level_overflow_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_watch_outside_fatal.
Print Assumptions NegativeWitnesses.fixed_watch_outside_fatal_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ieee754_elementary_threshold.
Print Assumptions NegativeWitnesses.fixed_ieee754_elementary_threshold_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ieee754_exactness_on_reals.
Print Assumptions NegativeWitnesses.fixed_ieee754_exactness_on_reals_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith + Float_shim extraction directives (identical to   *)
(** fval-verified/rocq/Extract.v).                                           *)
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

(* Inline internal precision-parameterized definitions so FvalApi exports
   keep exact un-renamed FVAL_CORE identifiers. *)

Extraction Inline
  FvalSpec.singleton
  FvalSpec.top
  FvalSpec.top_finite
  FvalSpec.add_nan
  FvalSpec.contains_nan
  FvalSpec.contains_a_zero
  FvalSpec.contains_neg_zero
  FvalSpec.contains_pos_zero
  FvalLattice.join
  FvalLattice.narrow
  FvalArith.abs
  FvalArith.sqrt
  FvalArith.floor
  FvalArith.ceil
  FvalArith.trunc
  FvalArith.round
  FvalArith.round_integral_fval.

Extraction "builtins_float_core_rocq.ml"
  BuiltinsFloatApi.api_exp
  BuiltinsFloatApi.api_atan
  BuiltinsFloatApi.api_log
  BuiltinsFloatApi.api_log10
  BuiltinsFloatApi.api_asin
  BuiltinsFloatApi.api_acos
  BuiltinsFloatApi.api_cos
  BuiltinsFloatApi.api_sin
  BuiltinsFloatApi.api_pow
  BuiltinsFloatApi.api_pow_upstream
  BuiltinsFloatApi.api_fmod
  BuiltinsFloatApi.api_atan2
  BuiltinsFloatApi.api_sqrt
  BuiltinsFloatApi.api_fabs
  BuiltinsFloatApi.api_floor
  BuiltinsFloatApi.api_ceil
  BuiltinsFloatApi.api_trunc
  BuiltinsFloatApi.api_round
  BuiltinsFloatApi.api_next_float
  BuiltinsFloatApi.api_prev_float
  BuiltinsFloatApi.api_pi_up
  BuiltinsFloatApi.api_remove_special
  BuiltinsFloatApi.api_builtin_arity1_double
  BuiltinsFloatApi.api_builtin_arity2_double
  BuiltinsFloatApi.api_builtin_arity1_float
  BuiltinsFloatApi.api_builtin_arity2_float
  BuiltinsFloatApi.api_split_v
  BuiltinsFloatApi.api_aux_split
  BuiltinsFloatApi.api_aux_split_upstream
  BuiltinsFloatApi.api_add_watch
  BuiltinsFloatApi.api_add_watch_upstream
  BuiltinsFloatApi.api_abstract_min
  BuiltinsFloatApi.api_abstract_max
  BuiltinsFloatApi.api_interval_contract
  BuiltinsFloatApi.api_float_interval_contract
  BuiltinsFloatApi.api_exported_ops.
