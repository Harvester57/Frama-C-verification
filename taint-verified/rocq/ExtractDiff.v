(** Extraction for the differential harness (diff/): the values of Extract.v that
    Frama-C names, together with the operations only the harness runs, in one module
    so that they share their types. Frama-C links taint_core_rocq.ml only. The
    directives below are those of Extract.v (verify.sh gate 4 checks that both files
    state the same directives and that every definition of taint_core_rocq.{ml,mli}
    appears in taint_diff_rocq.{ml,mli}). This file states no theorem and audits
    no assumption: the axiom audit is in Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From TaintVerified Require Import
  TaintZone TaintTypes TaintState TaintDomain TaintCexp TaintApi.
From TaintVerified Require TaintEngineHooks.
From TaintVerified Require TaintCompCertBridge.
From TaintVerified Require NegativeWitnesses.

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

(* TAINT_DIFF: the 144 TaintApi values the differential harness runs (143 operations
   and the constant api_exported_ops), and IntIntervals.insert_itv, so that every root
   of Extract.v is a root here (145 roots). *)
Extraction "taint_diff_rocq.ml"
  IntIntervals.insert_itv
  TaintApi.api_taint_leb
  TaintApi.api_taint_eqb
  TaintApi.api_taint_join
  TaintApi.api_taint_meet
  TaintApi.api_taint_lat_ops
  TaintApi.api_tlmb_empty
  TaintApi.api_tlmb_top
  TaintApi.api_tlmb_bottom
  TaintApi.api_tlmb_find
  TaintApi.api_tlmb_add_binding
  TaintApi.api_tlmb_add_binding_loc
  TaintApi.api_tlmb_join
  TaintApi.api_tlmb_is_included
  TaintApi.api_tlmb_remove_base
  TaintApi.api_tlmb_filter_base
  TaintApi.api_ts_to_lmb
  TaintApi.api_z_bottom
  TaintApi.api_z_top
  TaintApi.api_z_inject
  TaintApi.api_z_add
  TaintApi.api_z_join
  TaintApi.api_z_diff
  TaintApi.api_z_narrow
  TaintApi.api_z_is_included
  TaintApi.api_z_intersects
  TaintApi.api_z_of_bases
  TaintApi.api_zone_memb
  TaintApi.api_ss_empty
  TaintApi.api_ss_add
  TaintApi.api_ss_union
  TaintApi.api_ss_inter
  TaintApi.api_ss_included
  TaintApi.api_ss_mem
  TaintApi.api_ts_empty
  TaintApi.api_ts_top
  TaintApi.api_ts_join
  TaintApi.api_ts_widen
  TaintApi.api_ts_narrow
  TaintApi.api_ts_is_included
  TaintApi.api_ts_intersects
  TaintApi.api_ts_is_in_tainted_scope
  TaintApi.api_ts_bit_taint
  TaintApi.api_ts_write
  TaintApi.api_ts_remove_bases
  TaintApi.api_ts_filter_memexec
  TaintApi.api_ts_reuse_memexec
  TaintApi.api_mt_empty
  TaintApi.api_mt_top
  TaintApi.api_mt_join
  TaintApi.api_mt_widen
  TaintApi.api_mt_narrow
  TaintApi.api_mt_is_included
  TaintApi.api_mt_is_tainted
  TaintApi.api_mt_taint_names_by_kind
  TaintApi.api_mt_remove_bases
  TaintApi.api_mt_relate
  TaintApi.api_mt_filter
  TaintApi.api_mt_reuse
  TaintApi.api_ts_eval_deps
  TaintApi.api_et_kind
  TaintApi.api_ts_filter_assumes
  TaintApi.api_ts_assume
  TaintApi.api_ts_assign_aux
  TaintApi.api_ts_assign
  TaintApi.api_ts_assign_loc
  TaintApi.api_ts_start_call
  TaintApi.api_ts_finalize_call
  TaintApi.api_ts_rename_bases
  TaintApi.api_ts_start_recursive_call
  TaintApi.api_ts_finalize_recursive_call
  TaintApi.api_mt_assign
  TaintApi.api_mt_assume
  TaintApi.api_mt_start_call
  TaintApi.api_mt_finalize_call
  TaintApi.api_mt_start_recursive_call
  TaintApi.api_mt_finalize_recursive_call
  TaintApi.api_mt_enter_scope
  TaintApi.api_mt_leave_scope
  TaintApi.api_ts_acsl_taint
  TaintApi.api_ts_acsl_untaint
  TaintApi.api_mt_acsl_taint
  TaintApi.api_mt_acsl_untaint
  TaintApi.api_ts_logic_assign
  TaintApi.api_mt_logic_assign
  TaintApi.api_ts_auto_taint_buf
  TaintApi.api_mt_auto_taint_buf
  TaintApi.api_mt_leave_scope_upstream
  TaintApi.api_ts_filter_upstream
  TaintApi.api_ts_is_included_upstream
  TaintApi.api_ts_start_call_upstream
  TaintApi.api_ts_logic_assign_upstream
  TaintApi.api_ts_auto_taint_buf_upstream
  TaintApi.api_memexec_extend_bases
  TaintApi.api_ss_scope_closes_at
  TaintApi.api_ts_scope_closes_at
  TaintApi.api_mt_scope_closes_at
  TaintApi.api_partitions_must_merge
  TaintApi.api_ts_merge_partitions
  TaintApi.api_ts_partition_merge_assign
  TaintApi.api_ts_slevel_postdom_fixed
  TaintApi.api_mk_taint_hc_hooks
  TaintApi.api_tzone_of_map_hc
  TaintApi.api_tz_add_hc
  TaintApi.api_tz_join_hc
  TaintApi.api_tz_narrow_hc
  TaintApi.api_tz_diff_hc
  TaintApi.api_tz_is_included_hc
  TaintApi.api_tz_intersects_hc
  TaintApi.api_tz_to_list
  TaintApi.api_ss_elements
  TaintApi.api_mt_all_assumes
  TaintApi.api_mt_bindings
  TaintApi.api_mt_find_ns
  TaintApi.api_mt_join_hc
  TaintApi.api_mt_widen_hc
  TaintApi.api_mt_narrow_hc
  TaintApi.api_mt_is_included_hc
  TaintApi.api_mt_is_tainted_hc
  TaintApi.api_mt_remove_bases_hc
  TaintApi.api_mt_filter_hc
  TaintApi.api_mt_reuse_hc
  TaintApi.api_mt_assign_hc
  TaintApi.api_mt_assume_hc
  TaintApi.api_mt_start_call_hc
  TaintApi.api_mt_finalize_call_hc
  TaintApi.api_mt_start_recursive_call_hc
  TaintApi.api_mt_finalize_recursive_call_hc
  TaintApi.api_mt_enter_scope_hc
  TaintApi.api_mt_leave_scope_hc
  TaintApi.api_mt_acsl_taint_hc
  TaintApi.api_mt_acsl_untaint_hc
  TaintApi.api_mt_logic_assign_hc
  TaintApi.api_mt_auto_taint_buf_hc
  TaintApi.api_mt_assign_interference_hc
  TaintApi.api_mt_assume_interference_hc
  TaintApi.api_mt_logic_assign_deps_hc
  TaintApi.api_join_auto_target
  TaintApi.api_mt_apply_auto_taint_hc
  TaintApi.api_eval_taint_pred_hc
  TaintApi.api_reduce_taint_pred_hc
  TaintApi.api_mt_assign_hc_opt
  TaintApi.api_mt_assume_hc_opt
  TaintApi.api_mt_logic_assign_deps_hc_opt
  TaintApi.api_exported_ops.
