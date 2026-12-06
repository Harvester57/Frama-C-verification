From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import IvalUnified.
From SubdividedEvalVerified Require SubdivSplit SubdivEval SubdivApi SubdivCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level [Theorem] of every subdivided-eval file.     *)
(** ========================================================================= *)

(* SubdivSplit.v (18 theorems) *)
Print Assumptions SubdivSplit.split_int_set_wf.
Print Assumptions SubdivSplit.split_int_set_cover.
Print Assumptions SubdivSplit.split_int_set_strict_decrease.
Print Assumptions SubdivSplit.split_itv_wf.
Print Assumptions SubdivSplit.split_itv_cover.
Print Assumptions SubdivSplit.split_itv_bounded_decrease.
Print Assumptions SubdivSplit.split_fval_wf.
Print Assumptions SubdivSplit.split_fval_cover.
Print Assumptions SubdivSplit.split_fval_strict_decrease.
Print Assumptions SubdivSplit.split_ival_wf.
Print Assumptions SubdivSplit.split_ival_cover.
Print Assumptions SubdivSplit.split_cval_wf.
Print Assumptions SubdivSplit.split_cval_cover.
Print Assumptions SubdivSplit.split_env_list_wf.
Print Assumptions SubdivSplit.split_env_list_cover.
Print Assumptions SubdivSplit.split_env_list_length_bound.
Print Assumptions SubdivSplit.enumerate_ival_wf.
Print Assumptions SubdivSplit.enumerate_ival_cover.
Print Assumptions SubdivSplit.enumerate_cval_wf.
Print Assumptions SubdivSplit.enumerate_cval_cover.

(* SubdivEval.v (20 theorems) *)
Print Assumptions SubdivEval.select_nonlinear_vars_safe.
Print Assumptions SubdivEval.select_influential_vars_safe.
Print Assumptions SubdivEval.pick_worst_disjunct_in.
Print Assumptions SubdivEval.subdiv_loop_wf.
Print Assumptions SubdivEval.subdiv_loop_cover.
Print Assumptions SubdivEval.subdiv_loop_from_compute.
Print Assumptions SubdivEval.subdiv_evaluate_wf.
Print Assumptions SubdivEval.subdiv_evaluate_value_sound.
Print Assumptions SubdivEval.subdiv_evaluate_alarms_sound.
Print Assumptions SubdivEval.subdiv_evaluate_hyps_sound.
Print Assumptions SubdivEval.subdiv_evaluate_alarm_true_covering.
Print Assumptions SubdivEval.cv_contains_zero_sound_int.
Print Assumptions SubdivEval.cv_contains_zero_sound_f32.
Print Assumptions SubdivEval.cv_contains_zero_sound_f64.
Print Assumptions SubdivEval.cv_contains_non_zero_sound_int.
Print Assumptions SubdivEval.cv_contains_non_zero_sound_f32.
Print Assumptions SubdivEval.cv_contains_non_zero_sound_f64.
Print Assumptions SubdivEval.cv_contains_non_zero_sound_ptr.
Print Assumptions SubdivEval.reduce_by_enumeration_wf.
Print Assumptions SubdivEval.reduce_by_enumeration_sound.

(* SubdivApi.v (4 theorems) *)
Print Assumptions SubdivApi.api_split_cval_sound.
Print Assumptions SubdivApi.api_subdiv_evaluate_sound.
Print Assumptions SubdivApi.api_reduce_by_enumeration_sound.
Print Assumptions SubdivApi.api_cv_range_wf.

(* SubdivCompCertBridge.v (24 theorems) *)
Print Assumptions SubdivCompCertBridge.clight_subdiv_eval_wf.
Print Assumptions SubdivCompCertBridge.clight_subdiv_eval_expr_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_eval_defined.
Print Assumptions SubdivCompCertBridge.clight_subdiv_eval_sound_defined.
Print Assumptions SubdivCompCertBridge.clight_subdiv_eval_hyps_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_only_true_covering.
Print Assumptions SubdivCompCertBridge.clight_subdiv_binop_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_no_alarm_progress_div.
Print Assumptions SubdivCompCertBridge.clight_subdiv_div_ub_implies_alarm.
Print Assumptions SubdivCompCertBridge.clight_subdiv_no_alarm_progress_shift.
Print Assumptions SubdivCompCertBridge.clight_subdiv_shift_ub_implies_alarm.
Print Assumptions SubdivCompCertBridge.split_fval_cc64_cover.
Print Assumptions SubdivCompCertBridge.split_fval_cc32_cover.
Print Assumptions SubdivCompCertBridge.clight_subdiv_float64_eval_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_float32_eval_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_float_x_sub_x_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_float_x_mul_one_minus_x_sound.
Print Assumptions SubdivCompCertBridge.split_cval_cc_ptr_cover.
Print Assumptions SubdivCompCertBridge.clight_subdiv_ptr_diff_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_ptr_add_sound.
Print Assumptions SubdivCompCertBridge.clight_subdiv_no_alarm_progress_read_int32.
Print Assumptions SubdivCompCertBridge.cond_may_hold_bool_val_sound.
Print Assumptions SubdivCompCertBridge.clight_reduce_by_enumeration_wf.
Print Assumptions SubdivCompCertBridge.clight_reduce_by_enumeration_sound.

(* NegativeWitnesses.v (10 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_subdiv_volatile_lvalue.
Print Assumptions NegativeWitnesses.fixed_subdiv_volatile_lvalue_rejected.
Print Assumptions NegativeWitnesses.fixed_subdiv_volatile_lvalue_sound.
Print Assumptions NegativeWitnesses.refute_buggy_flatten_drop_bottom_alarms.
Print Assumptions NegativeWitnesses.fixed_flatten_preserves_bottom_alarms.
Print Assumptions NegativeWitnesses.refute_buggy_imprecise_pointer_subdiv.
Print Assumptions NegativeWitnesses.fixed_imprecise_pointer_rejected.
Print Assumptions NegativeWitnesses.refute_buggy_float_split_drop_neg_zero.
Print Assumptions NegativeWitnesses.fixed_float_split_preserves_neg_zero_and_nan.
Print Assumptions NegativeWitnesses.refute_buggy_bounds_int_unbounded_congruence.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Float_shim Int32 Int64.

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
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

(* Prune unreachable Stdlib Z/Pos/N internal helpers. *)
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
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".

(* IEEE-754 float type, rounding modes, and audited Float_shim primitives *)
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

Extract Inlined Constant IvalUnified.flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt32_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 32 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int32.shift_left 1l i else 0l in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int32.logor acc bit) in Int32.float_of_bits (go 0 b 0l))".
Extract Inlined Constant IvalUnified.flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt64_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 64 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int64.shift_left 1L i else 0L in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int64.logor acc bit) in Int64.float_of_bits (go 0 b 0L))".
Extract Inlined Constant IvalUnified.flt_floor_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_floor x))".
Extract Inlined Constant IvalUnified.flt_ceil_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_ceil x))".

Extract Inlined Constant Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> if Zarith_shim.z_eqb a Zarith_shim.z_one then a else Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.iter =>
  "(let rec pos_iter f x n = Zarith_shim.z_pos_case (fun q -> f (pos_iter f (pos_iter f x q) q)) (fun q -> pos_iter f (pos_iter f x q) q) (fun () -> f x) n in pos_iter)".
Extract Inlined Constant BinPos.Pos.size =>
  "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".

Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun (s, m, e) -> let x = Stdlib.ldexp (Q.to_float (Q.of_bigint m)) (Q.to_int (Q.of_bigint e)) in if s then Stdlib.Float.neg x else x)" ]
  "(fun _ _ _ _ _ -> Float_shim.f_nan)".

Extraction "subdivided_eval_rocq.ml"
  SubdivApi.api_split_int_set
  SubdivApi.api_split_itv
  SubdivApi.api_split_fval32
  SubdivApi.api_split_fval64
  SubdivApi.api_split_ival
  SubdivApi.api_split_cval
  SubdivApi.api_can_subdivide_cval
  SubdivApi.api_split_env_list
  SubdivApi.api_enumerate_ival
  SubdivApi.api_enumerate_cval
  SubdivApi.api_select_nonlinear_vars
  SubdivApi.api_select_influential_vars
  SubdivApi.api_is_enumerable_cval
  SubdivApi.api_scale_budget
  SubdivApi.api_subdiv_evaluate
  SubdivApi.api_flatten_disjuncts
  SubdivApi.api_cv_contains_zero
  SubdivApi.api_cv_contains_non_zero
  SubdivApi.api_cond_may_hold_cval
  SubdivApi.api_reduce_by_enumeration
  SubdivApi.api_mini_temp_occs
  SubdivApi.api_subdiv_eval_mini
  SubdivApi.api_reduce_enum_mini
  SubdivApi.api_cv_range
  SubdivApi.api_cv_f64_range
  SubdivApi.api_cv_f32_range
  SubdivApi.api_cv_is_bottom
  SubdivApi.api_cv_int_min
  SubdivApi.api_cv_int_max
  SubdivApi.api_disjunct_val
  SubdivApi.api_disjunct_alarms
  SubdivApi.api_disjunct_hyps
  SubdivApi.api_make_state
  SubdivApi.api_empty_actx
  SubdivApi.api_exported_ops.
