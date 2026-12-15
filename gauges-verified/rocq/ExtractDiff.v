(** Extraction for the differential harness (diff/): the values of Extract.v that
    Frama-C names, together with the operations only the harness runs, in one module
    so that they share their types. Frama-C links gauges_core_rocq.ml only. The
    directives below are those of Extract.v (verify.sh gate 4 checks that both files
    state the same directives and that every definition of gauges_core_rocq.{ml,mli}
    appears in gauges_diff_rocq.{ml,mli}). This file states no theorem and audits
    no assumption: the axiom audit is in Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From GaugesVerified Require Import
  GaugesTypes GaugesBounds GaugesLattice GaugesTransfer GaugesCexp GaugesApi GaugesCompCertBridge.

(** ========================================================================= *)
(** Native OCaml 5.5.2 + Zarith extraction directives (integer-only domain:  *)
(** no float shim).                                                           *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim.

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
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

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
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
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
Extract Inlined Constant Corelib.BinNums.NatDef.N.land => "Zarith_shim.z_land".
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

(* GAUGES_DIFF: the 130 GaugesApi operations the differential harness runs, and
   GaugesTypes.base_null, so that every root of Extract.v is a root here (131 roots). *)
Extraction "gauges_diff_rocq.ml"
  GaugesTypes.base_null
  GaugesApi.api_gb_make
  GaugesApi.api_gb_lo
  GaugesApi.api_gb_hi
  GaugesApi.api_gb_zero
  GaugesApi.api_gb_singleton
  GaugesApi.api_gb_inject_range
  GaugesApi.api_gb_enlarge
  GaugesApi.api_gb_equal
  GaugesApi.api_gb_is_included
  GaugesApi.api_gb_delta
  GaugesApi.api_gb_join
  GaugesApi.api_gb_add
  GaugesApi.api_gb_narrow
  GaugesApi.api_gb_succ
  GaugesApi.api_gb_neg
  GaugesApi.api_gb_mul_ct
  GaugesApi.api_gb_mul
  GaugesApi.api_gb_widen
  GaugesApi.api_gb_to_itv
  GaugesApi.api_gb_from_itv
  GaugesApi.api_gb_classify_sign
  GaugesApi.api_div_towards_minus_infty
  GaugesApi.api_div_towards_plus_infty
  GaugesApi.api_gb_backward_nb
  GaugesApi.api_gv_make
  GaugesApi.api_gv_base
  GaugesApi.api_gv_itv
  GaugesApi.api_gv_of_int
  GaugesApi.api_gv_of_itv
  GaugesApi.api_gv_add
  GaugesApi.api_gv_neg
  GaugesApi.api_gv_scale
  GaugesApi.api_gv_shift
  GaugesApi.api_gv_project_int
  GaugesApi.api_gauge_make
  GaugesApi.api_gauge_ct_part
  GaugesApi.api_gauge_coeffs
  GaugesApi.api_gauge_ct
  GaugesApi.api_gauge_neg
  GaugesApi.api_gauge_mul_ct
  GaugesApi.api_gauge_mul
  GaugesApi.api_gauge_add
  GaugesApi.api_gauge_sub
  GaugesApi.api_iter_precise
  GaugesApi.api_iter_multiple
  GaugesApi.api_state_make
  GaugesApi.api_state_values
  GaugesApi.api_state_loops
  GaugesApi.api_empty
  GaugesApi.api_top
  GaugesApi.api_find_value
  GaugesApi.api_coeffs_of
  GaugesApi.api_extract_gauge
  GaugesApi.api_eval_gauge
  GaugesApi.api_store_gauge
  GaugesApi.api_kill_base
  GaugesApi.api_config_make
  GaugesApi.api_config_default
  GaugesApi.api_typ_int
  GaugesApi.api_typ_ptr
  GaugesApi.api_typ_other
  GaugesApi.api_exp_leaf
  GaugesApi.api_exp_var
  GaugesApi.api_exp_cast
  GaugesApi.api_exp_neg
  GaugesApi.api_exp_bin
  GaugesApi.api_fits_in_type
  GaugesApi.api_fits_in_type_upstream
  GaugesApi.api_gauge_from_state_upstream
  GaugesApi.api_translate_exp
  GaugesApi.api_translate_exp_upstream
  GaugesApi.api_dest_var
  GaugesApi.api_dest_bases
  GaugesApi.api_dest_top
  GaugesApi.api_assign
  GaugesApi.api_assign_upstream
  GaugesApi.api_kill_list
  GaugesApi.api_eval_var
  GaugesApi.api_backward_loop
  GaugesApi.api_assume
  GaugesApi.api_bind_arg
  GaugesApi.api_start_call
  GaugesApi.api_enter_loop
  GaugesApi.api_inc
  GaugesApi.api_leave_loop
  GaugesApi.api_join
  GaugesApi.api_join_upstream
  GaugesApi.api_is_included
  GaugesApi.api_widen
  GaugesApi.api_widen_upstream
  GaugesApi.api_narrow
  GaugesApi.api_kill_bases
  GaugesApi.api_gauges_ext_top
  GaugesApi.api_gauges_ext_empty
  GaugesApi.api_gauges_canon_state
  GaugesApi.api_gauges_is_included_checked
  GaugesApi.api_gauges_join_checked
  GaugesApi.api_gauges_widen_checked
  GaugesApi.api_gauges_narrow_checked
  GaugesApi.api_gauges_enter_loop_checked
  GaugesApi.api_gauges_leave_loop_checked
  GaugesApi.api_gauges_inc_checked
  GaugesApi.api_gauges_kill_bases_checked
  GaugesApi.api_gauges_top_preserve_loops
  GaugesApi.api_gauges_eval_var_checked
  GaugesApi.api_gauges_assume_checked
  GaugesApi.api_gauges_start_call_checked
  GaugesApi.api_gauges_gv_make_checked
  GaugesApi.api_gauges_translate_cexp
  GaugesApi.api_gauges_assign_cexp
  GaugesApi.api_mk_gauges_hc_hooks
  GaugesApi.api_gv_eqb
  GaugesApi.api_mc_cardinal
  GaugesApi.api_mc_to_list
  GaugesApi.api_ps_empty
  GaugesApi.api_ps_of_list_hc
  GaugesApi.api_gauges_is_included_checked_hc
  GaugesApi.api_gauges_join_checked_hc
  GaugesApi.api_gauges_widen_checked_hc
  GaugesApi.api_gauges_inc_checked_hc
  GaugesApi.api_gauges_leave_loop_checked_hc
  GaugesApi.api_gauges_kill_bases_checked_hc
  GaugesApi.api_gauges_kill_pset_checked_hc
  GaugesApi.api_gauges_start_call_checked_hc
  GaugesApi.api_gauges_assign_cexp_hc
  GaugesApi.api_gauges_join_checked_hc_fast
  GaugesApi.api_gauges_widen_checked_hc_fast
  GaugesApi.api_gauges_assume_list
  GaugesApi.api_gauges_assign_cexp_after_assume_hc
  GaugesApi.api_gauges_eval_opt_var.
