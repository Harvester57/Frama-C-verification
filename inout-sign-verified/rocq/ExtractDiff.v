(** Extraction for the differential harness (diff/): the values of Extract.v that
    Frama-C names, together with the operations only the harness runs, in one module
    so that they share their types. Frama-C links inout_sign_core_rocq.ml only. The
    directives below are those of Extract.v (verify.sh gate 4 checks that both files
    state the same directives and that every definition of inout_sign_core_rocq.{ml,mli}
    appears in inout_sign_diff_rocq.{ml,mli}). This file states no theorem and audits
    no assumption: the axiom audit is in Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From InoutSignVerified Require
  SignValue SimpleMemory SignCexp InoutDomain HcexprsSpec InoutSignApi InoutSignCompCertBridge NegativeWitnesses.
From OffsetmapVerified Require IntIntervals.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Int32 Int64.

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
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

(* Prune unreachable Stdlib Z/Pos/N internal helpers. *)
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".

(* INOUT_SIGN_DIFF: the 113 InoutSignApi operations the differential harness and the
   smoke test of verify.sh run, and the 12 SignValue and 2 IntIntervals functions that
   Frama-C names directly, so that every root of Extract.v is a root here (127 roots). *)
Extraction "inout_sign_diff_rocq.ml"
  SignValue.s_top
  SignValue.s_zerov
  SignValue.sign_eqb
  SignValue.s_is_included
  SignValue.s_join
  SignValue.s_narrow
  SignValue.inject_int
  SignValue.forward_binop
  SignValue.rewrap_integer
  SignValue.forward_cast
  SignValue.assume_non_zero
  SignValue.backward_binop
  IntIntervals.insert_itv
  IntIntervals.itv_of_list
  InoutSignApi.api_sign
  InoutSignApi.api_sign_flags
  InoutSignApi.api_sign_top
  InoutSignApi.api_sign_join
  InoutSignApi.api_sign_narrow
  InoutSignApi.api_sign_is_included
  InoutSignApi.api_sign_eqb
  InoutSignApi.api_inject_int
  InoutSignApi.api_neg_unop
  InoutSignApi.api_bitwise_not
  InoutSignApi.api_logical_not
  InoutSignApi.api_plus
  InoutSignApi.api_mul
  InoutSignApi.api_cdiv
  InoutSignApi.api_cmod
  InoutSignApi.api_bitwise_and
  InoutSignApi.api_bitwise_or
  InoutSignApi.api_bitwise_xor
  InoutSignApi.api_logical_and
  InoutSignApi.api_logical_or
  InoutSignApi.api_forward_binop
  InoutSignApi.api_math_binop
  InoutSignApi.api_rewrap_integer
  InoutSignApi.api_wrap
  InoutSignApi.api_forward_cast
  InoutSignApi.api_assume_non_zero
  InoutSignApi.api_backward_comp_right
  InoutSignApi.api_backward_binop
  InoutSignApi.api_cmp_value
  InoutSignApi.api_sign_of_ints
  InoutSignApi.api_reduce_with_ints
  InoutSignApi.api_sign_mem
  InoutSignApi.api_var_info
  InoutSignApi.api_loc_map
  InoutSignApi.api_loc_garbled
  InoutSignApi.api_loc_top
  InoutSignApi.api_sm_top
  InoutSignApi.api_ps_empty
  InoutSignApi.api_ps_add
  InoutSignApi.api_sm_add
  InoutSignApi.api_sm_add_hc
  InoutSignApi.api_sm_find
  InoutSignApi.api_sm_binding
  InoutSignApi.api_sm_bindings
  InoutSignApi.api_sm_of_list
  InoutSignApi.api_sm_of_list_hc
  InoutSignApi.api_sm_remove_upstream
  InoutSignApi.api_sm_remove
  InoutSignApi.api_sm_remove_hc
  InoutSignApi.api_sm_remove_variables
  InoutSignApi.api_sm_remove_variables_hc
  InoutSignApi.api_sm_join
  InoutSignApi.api_sm_join_hc
  InoutSignApi.api_sm_widen_hc
  InoutSignApi.api_sm_is_included
  InoutSignApi.api_sm_is_included_hc
  InoutSignApi.api_sm_narrow
  InoutSignApi.api_sm_narrow_hc
  InoutSignApi.api_sm_filter_shape_hc
  InoutSignApi.api_sm_overwrite_shape_hc
  InoutSignApi.api_sm_reuse
  InoutSignApi.api_sm_reuse_shape_hc
  InoutSignApi.api_sm_start_recursive_call
  InoutSignApi.api_sm_start_recursive_call_hc
  InoutSignApi.api_sm_finalize_recursive_call
  InoutSignApi.api_sm_finalize_recursive_call_shape_hc
  InoutSignApi.api_zone_bottom
  InoutSignApi.api_zone_top
  InoutSignApi.api_zone_var
  InoutSignApi.api_zone_join
  InoutSignApi.api_zone_mem_base
  InoutSignApi.api_zone_is_included
  InoutSignApi.api_io
  InoutSignApi.api_io_view
  InoutSignApi.api_io_empty
  InoutSignApi.api_io_top
  InoutSignApi.api_io_join
  InoutSignApi.api_io_narrow
  InoutSignApi.api_io_is_included
  InoutSignApi.api_catenate
  InoutSignApi.api_io_assign
  InoutSignApi.api_io_assume
  InoutSignApi.api_io_remove_variables
  InoutSignApi.api_io_finalize_call_upstream
  InoutSignApi.api_io_finalize_call
  InoutSignApi.api_io_entry_state_upstream
  InoutSignApi.api_io_entry_state
  InoutSignApi.api_ecint
  InoutSignApi.api_ecreal
  InoutSignApi.api_evar
  InoutSignApi.api_emul
  InoutSignApi.api_eplus
  InoutSignApi.api_eaddrof_var
  InoutSignApi.api_eindex_var
  InoutSignApi.api_float_eq_upstream
  InoutSignApi.api_exp_eqb_upstream
  InoutSignApi.api_exp_eqb
  InoutSignApi.api_hashcons_upstream
  InoutSignApi.api_hashcons
  InoutSignApi.api_replace_upstream
  InoutSignApi.api_replace
  InoutSignApi.api_syntactic_read_count
  InoutSignApi.api_syntactic_addr_count
  InoutSignApi.api_sc_sign_code
  InoutSignApi.api_sc_sign_cmp
  InoutSignApi.api_sc_constant
  InoutSignApi.api_sc_forward_unop
  InoutSignApi.api_sc_find_hc
  InoutSignApi.api_sc_bind_loc_hc
  InoutSignApi.api_sc_bind_entries_hc
  InoutSignApi.api_sc_assign_hc
  InoutSignApi.api_sc_start_call_hc
  InoutSignApi.api_sc_finalize_call_hc.
