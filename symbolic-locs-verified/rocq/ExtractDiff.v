(** Extraction for the differential harness (diff/): the values of Extract.v that
    Frama-C names, together with the operations only the harness runs, in one module
    so that they share their types. Frama-C links symbolic_locs_core_rocq.ml only. The
    directives below are those of Extract.v (verify.sh gate 4 checks that both files
    state the same directives and that every definition of
    symbolic_locs_core_rocq.{ml,mli} appears in symbolic_locs_diff_rocq.{ml,mli}). This
    file states no theorem and audits no assumption: the axiom audit is in Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified CvalSpec CvalLattice.
From HptmapVerified Require Import HptTree HptTreeOps HptCombine HptPredicates.
From SymbolicLocsVerified Require
  SymLocTypes SymLocState SymLocDomain SymLocsCexp SymLocApi SymLocCompCertBridge NegativeWitnesses.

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
Extract Inlined Constant Z.testbit => "(fun z n -> if Zarith_shim.z_ltb n Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr z n) Zarith_shim.z_one) Zarith_shim.z_one)".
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

(* SYMBOLIC_LOCS_DIFF: the 126 SymLocApi operations the differential harness runs, and the
   SymLocTypes functions sym_expr_hash, aval_eqb, zone_eqb, klist_eqb and bkt_eqb, so that
   every root of Extract.v is a root here (131 roots). *)
Extraction "symbolic_locs_diff_rocq.ml"
  SymLocTypes.sym_expr_hash
  SymLocTypes.aval_eqb
  SymLocTypes.zone_eqb
  SymLocTypes.klist_eqb
  SymLocTypes.bkt_eqb
  SymLocApi.api_ty_int
  SymLocApi.api_ty_float
  SymLocApi.api_ty_ptr
  SymLocApi.api_econst_int
  SymLocApi.api_econst_float
  SymLocApi.api_elvar
  SymLocApi.api_elmem
  SymLocApi.api_eaddrof
  SymLocApi.api_eunop
  SymLocApi.api_ebinop
  SymLocApi.api_ecast
  SymLocApi.api_is_lval
  SymLocApi.api_expr_ty
  SymLocApi.api_expr_is_volatile
  SymLocApi.api_sym_expr_cmp
  SymLocApi.api_sym_expr_eqb
  SymLocApi.api_sym_expr_hash
  SymLocApi.api_key_vars
  SymLocApi.api_conc_int
  SymLocApi.api_conc_ptr
  SymLocApi.api_conc_float
  SymLocApi.api_conc_view
  SymLocApi.api_wrap_int
  SymLocApi.api_eval_unop
  SymLocApi.api_eval_binop
  SymLocApi.api_eval_cast
  SymLocApi.api_conc_eq
  SymLocApi.api_mem_make
  SymLocApi.api_mem_write
  SymLocApi.api_mem_kill
  SymLocApi.api_mem_cell
  SymLocApi.api_raw_eval
  SymLocApi.api_eval_addr
  SymLocApi.api_aval_int
  SymLocApi.api_aval_ints
  SymLocApi.api_aval_ptr
  SymLocApi.api_aval_join
  SymLocApi.api_aval_is_included
  SymLocApi.api_aval_bases
  SymLocApi.api_zone_bottom
  SymLocApi.api_zone_base
  SymLocApi.api_zone_range
  SymLocApi.api_zone_join
  SymLocApi.api_zone_intersects
  SymLocApi.api_zone_bases
  SymLocApi.api_top
  SymLocApi.api_empty
  SymLocApi.api_find
  SymLocApi.api_find_zone
  SymLocApi.api_keys
  SymLocApi.api_cardinal
  SymLocApi.api_deps_of
  SymLocApi.api_syn_of
  SymLocApi.api_add_key
  SymLocApi.api_remove_key
  SymLocApi.api_kill
  SymLocApi.api_remove_bases
  SymLocApi.api_prune
  SymLocApi.api_join
  SymLocApi.api_widen
  SymLocApi.api_narrow
  SymLocApi.api_is_included
  SymLocApi.api_entry
  SymLocApi.api_interesting_exp
  SymLocApi.api_update
  SymLocApi.api_assume
  SymLocApi.api_extract
  SymLocApi.api_store_value
  SymLocApi.api_store_indeterminate
  SymLocApi.api_assign
  SymLocApi.api_logic_assign
  SymLocApi.api_enter_scope
  SymLocApi.api_leave_scope
  SymLocApi.api_free
  SymLocApi.api_overwrite
  SymLocApi.api_start_call
  SymLocApi.api_finalize_call
  SymLocApi.api_filter
  SymLocApi.api_rebuild
  SymLocApi.api_reuse
  SymLocApi.api_leave_scope_upstream
  SymLocApi.api_free_upstream
  SymLocApi.api_start_call_upstream
  SymLocApi.api_finalize_call_upstream
  SymLocApi.api_reuse_upstream
  SymLocApi.api_widen_upstream
  SymLocApi.api_hc_default
  SymLocApi.api_add_key_hc
  SymLocApi.api_remove_key_hc
  SymLocApi.api_kill_hc
  SymLocApi.api_remove_bases_hc
  SymLocApi.api_prune_hc
  SymLocApi.api_join_hc
  SymLocApi.api_widen_hc
  SymLocApi.api_is_included_hc
  SymLocApi.api_update_hc
  SymLocApi.api_assume_hc
  SymLocApi.api_store_value_hc
  SymLocApi.api_store_indeterminate_hc
  SymLocApi.api_assign_hc
  SymLocApi.api_assign_lval_hc
  SymLocApi.api_logic_assign_hc
  SymLocApi.api_logic_assign_dispatch_hc
  SymLocApi.api_enter_scope_hc
  SymLocApi.api_leave_scope_hc
  SymLocApi.api_free_hc
  SymLocApi.api_overwrite_hc
  SymLocApi.api_start_call_hc
  SymLocApi.api_finalize_call_hc
  SymLocApi.api_filter_hc
  SymLocApi.api_rebuild_hc
  SymLocApi.api_reuse_hc
  SymLocApi.api_lower_cexp_tagged
  SymLocApi.api_lower_cexp
  SymLocApi.api_lower_clval_tagged
  SymLocApi.api_lower_clval
  SymLocApi.api_zone_of_bit_entries
  SymLocApi.api_state_cmp
  SymLocApi.api_state_eqb
  SymLocApi.api_state_hash
  SymLocApi.api_values_sorted
  SymLocApi.api_join_hc_fast
  SymLocApi.api_widen_hc_fast
  SymLocApi.api_expr_fkind
  SymLocApi.api_extract_opt
  SymLocApi.api_zone_top.
