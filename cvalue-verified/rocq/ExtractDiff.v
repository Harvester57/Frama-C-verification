(** Extraction for the differential harness (diff/): the operations of Extract.v
    together with those no Frama-C file calls, in one module so that they share
    the unified ival, cval, and forward/backward types. Frama-C links
    cvalue_core_rocq.ml only.
    The directives below are those of Extract.v (verify.sh checks that both files
    state the same directives and that every definition of cvalue_core_rocq.{ml,mli}
    appears in cvalue_diff_rocq.{ml,mli}, verbatim or with local binders renamed
    where a global of this module would shadow them). This file states no theorem. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec FvalBits.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice CvalPointerArith
  CvalForwardBackward CvalApi CvalCompCertBridge CvalOffsetmapBridge
  IntValExt IntValBitwise IvalExt CvalExt CvalApiExt
  NegativeWitnesses.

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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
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
Extract Inlined Constant Init.Nat.sub => "(fun a b -> let d = a - b in if d < 0 then 0 else d)".
Extract Inlined Constant Init.Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.sub => "(fun a b -> let d = a - b in if d < 0 then 0 else d)".
Extract Inlined Constant Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.ltb => "(<)".
Extract Inlined Constant Nat.div => "(fun a b -> if b = 0 then 0 else a / b)".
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
    "(fun _ _ _ -> Float_shim.f_nan)" ]
  "(fun _ _ _ _ _ -> Float_shim.f_nan)".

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

(* Inline overflow-free IEEE-754 bit-level conversions & floor/ceil-to-Z
   without modifying zarith_shim.ml or float_shim.ml. *)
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
Extract Inlined Constant FvalBits.fb_flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant FvalBits.fb_flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".

Extraction "cvalue_diff_rocq.ml"
  (* Direct core primitives also named as roots in Extract.v (22 operations) *)
  CvalTypes.base_null
  CvalTypes.map_lookup
  CvalForwardBackward.cv_of_ctruth
  IvalUnified.iv_top
  IvalUnified.iv_inject_singleton
  IvalUnified.iv_inject_range
  IvalUnified.iv_inject_interval
  IvalUnified.iv_is_zero
  IvalUnified.iv_contains_zero
  IvalUnified.iv_contains_non_zero
  IvalUnified.iv_cardinal_zero_or_one
  IvalUnified.iv_project_small_set
  IvalUnified.iv_is_included
  IvalUnified.iv_narrow
  IvalUnified.iv_cast_int_to_int
  IvalUnified.iv_bitwise_not
  IvalUnified.iv_forward_comp_int
  IvalUnified.iv_reinterpret_as_float
  IvalUnified.iv_cast_float_to_int
  IvalUnified.iv_cast_int_to_float
  IvalUnified.iv_cast_float_to_int_inverse
  IvalUnified.iv_cast_int_to_float_inverse
  (* Section 1: Unified Ival operations (43 operations) *)
  CvalApi.api_iv_bottom
  CvalApi.api_iv_zero
  CvalApi.api_iv_one
  CvalApi.api_iv_top
  CvalApi.api_iv_inject_singleton
  CvalApi.api_iv_inject_set
  CvalApi.api_iv_inject_range
  CvalApi.api_iv_inject_interval
  CvalApi.api_iv_inject_float32
  CvalApi.api_iv_inject_float64
  CvalApi.api_iv_is_bottom
  CvalApi.api_iv_is_zero
  CvalApi.api_iv_is_int
  CvalApi.api_iv_is_float
  CvalApi.api_iv_contains_zero
  CvalApi.api_iv_contains_non_zero
  CvalApi.api_iv_cardinal_zero_or_one
  CvalApi.api_iv_project_small_set
  CvalApi.api_iv_is_included
  CvalApi.api_iv_join
  CvalApi.api_iv_narrow
  CvalApi.api_iv_widen
  CvalApi.api_iv_add_int
  CvalApi.api_iv_sub_int
  CvalApi.api_iv_mul
  CvalApi.api_iv_div
  CvalApi.api_iv_c_rem
  CvalApi.api_iv_cast_int_to_int
  CvalApi.api_iv_bitwise_and
  CvalApi.api_iv_bitwise_or
  CvalApi.api_iv_bitwise_xor
  CvalApi.api_iv_bitwise_not
  CvalApi.api_iv_shift_left
  CvalApi.api_iv_shift_right
  CvalApi.api_iv_forward_comp_int
  CvalApi.api_iv_backward_comp_int_left
  CvalApi.api_iv_backward_mult_int_left
  CvalApi.api_iv_reinterpret_as_float
  CvalApi.api_iv_reinterpret_as_int
  CvalApi.api_iv_cast_float_to_int
  CvalApi.api_iv_cast_int_to_float
  CvalApi.api_iv_cast_float_to_int_inverse
  CvalApi.api_iv_cast_int_to_float_inverse
  (* Section 2: Cvalue.V operations (48 operations) *)
  CvalApi.api_cv_bottom
  CvalApi.api_cv_top
  CvalApi.api_cv_top_int
  CvalApi.api_cv_singleton_zero
  CvalApi.api_cv_inject_int
  CvalApi.api_cv_inject_ival
  CvalApi.api_cv_inject_float32
  CvalApi.api_cv_inject_float64
  CvalApi.api_cv_inject_ptr
  CvalApi.api_cv_is_bottom
  CvalApi.api_cv_is_arithmetic
  CvalApi.api_cv_is_isotropic
  CvalApi.api_cv_contains_zero
  CvalApi.api_cv_contains_non_zero
  CvalApi.api_cv_cardinal_zero_or_one
  CvalApi.api_cv_may_reach
  CvalApi.api_cv_topify_with_origin
  CvalApi.api_cv_filter_base
  CvalApi.api_cv_remove_escaping_locals
  CvalApi.api_cv_replace_base
  CvalApi.api_cv_is_included
  CvalApi.api_cv_join
  CvalApi.api_cv_narrow
  CvalApi.api_cv_widen
  CvalApi.api_cv_anisotropic_cast
  CvalApi.api_cv_extract_bits
  CvalApi.api_cv_shift_bits
  CvalApi.api_cv_merge_neutral_element
  CvalApi.api_cv_merge_distinct_bits
  CvalApi.api_cv_add_untyped
  CvalApi.api_cv_sub_untyped_pointwise
  CvalApi.api_cv_cast_int_to_int
  CvalApi.api_cv_mul
  CvalApi.api_cv_div
  CvalApi.api_cv_c_rem
  CvalApi.api_cv_shift_left
  CvalApi.api_cv_shift_right
  CvalApi.api_cv_bitwise_and
  CvalApi.api_cv_bitwise_or
  CvalApi.api_cv_bitwise_xor
  CvalApi.api_cv_bitwise_not
  CvalApi.api_cv_forward_comp_int
  CvalApi.api_cv_backward_comp_int_left
  CvalApi.api_cv_backward_comp_float32_left_true
  CvalApi.api_cv_backward_comp_float32_left_false
  CvalApi.api_cv_backward_comp_float64_left_true
  CvalApi.api_cv_backward_comp_float64_left_false
  CvalApi.api_cv_backward_mult_int_left
  (* Section 3: Cvalue_forward & Cvalue_backward operations (15 operations) *)
  CvalApi.api_assume_non_zero
  CvalApi.api_assume_bounded
  CvalApi.api_assume_not_nan
  CvalApi.api_assume_pointer
  CvalApi.api_assume_aligned
  CvalApi.api_assume_comparable
  CvalApi.api_forward_unop
  CvalApi.api_forward_binop_int
  CvalApi.api_forward_binop_float
  CvalApi.api_forward_cast
  CvalApi.api_rewrap_integer
  CvalApi.api_reinterpret
  CvalApi.api_backward_unop
  CvalApi.api_backward_binop
  CvalApi.api_backward_cast
  (* Section 4: Wave 2 extended Int_val operations (33 operations) *)
  CvalApiExt.api_iv_join_v2
  CvalApiExt.api_iv_join_int_v2
  CvalApiExt.api_iv_diff_if_one
  CvalApiExt.api_iv_diff
  CvalApiExt.api_iv_backward_comp_int_left_full
  CvalApiExt.api_iv_widen_full
  CvalApiExt.api_iv_cardinal
  CvalApiExt.api_iv_intersects
  CvalApiExt.api_iv_link
  CvalApiExt.api_iv_add_under
  CvalApiExt.api_iv_add_singleton
  CvalApiExt.api_iv_neg
  CvalApiExt.api_iv_abs
  CvalApiExt.api_iv_scale
  CvalApiExt.api_iv_scale_div
  CvalApiExt.api_iv_scale_div_under
  CvalApiExt.api_iv_scale_rem
  CvalApiExt.api_iv_subdivide
  CvalApiExt.api_iv_extract_bits
  CvalApiExt.api_iv_create_all_values
  CvalApiExt.api_iv_all_values
  CvalApiExt.api_iv_complement_under
  CvalApiExt.api_iv_add_int_v2
  CvalApiExt.api_iv_sub_int_v2
  CvalApiExt.api_iv_mul_v2
  CvalApiExt.api_iv_div_v2
  CvalApiExt.api_iv_ediv_v2
  CvalApiExt.api_iv_c_rem_v2
  CvalApiExt.api_iv_shift_left_v2
  CvalApiExt.api_iv_shift_right_v2
  CvalApiExt.api_iv_bitwise_and_precise
  CvalApiExt.api_iv_bitwise_or_precise
  CvalApiExt.api_iv_bitwise_xor_precise
  (* Section 5: Wave 2 extended Ival operations (7 operations) *)
  CvalApiExt.api_ival_narrow_full
  CvalApiExt.api_ival_intersects_v2
  CvalApiExt.api_ival_reinterpret_as_int_v2
  CvalApiExt.api_ival_extract_bits_v2
  CvalApiExt.api_ival_subdivide
  CvalApiExt.api_ival_cardinal
  CvalApiExt.api_ival_cardinal_zero_or_one
  (* Section 6: Wave 2 extended Cvalue.V operations (19 operations) *)
  CvalApiExt.api_cv_contains_zero_v2
  CvalApiExt.api_cv_cardinal_zero_or_one_v2
  CvalApiExt.api_cv_intersects_v2
  CvalApiExt.api_cv_forward_comp_int_v2
  CvalApiExt.api_cv_diff_if_one
  CvalApiExt.api_cv_backward_comp_int_left_v2
  CvalApiExt.api_cv_cast_int_to_int_v2
  CvalApiExt.api_cv_reinterpret_as_int_v2
  CvalApiExt.api_cv_add_untyped_v2
  CvalApiExt.api_cv_add_untyped_under
  CvalApiExt.api_cv_sub_untyped_pointwise_v2
  CvalApiExt.api_cv_bitwise_or_v2
  CvalApiExt.api_cv_bitwise_and_v2
  CvalApiExt.api_cv_bitwise_xor_v2
  CvalApiExt.api_cv_extract_bits_v2
  CvalApiExt.api_cv_shift_bits_v2
  CvalApiExt.api_cv_merge_distinct_bits_v2
  CvalApiExt.api_cv_all_values_v2
  CvalApiExt.api_cv_anisotropic_cast_v2.
