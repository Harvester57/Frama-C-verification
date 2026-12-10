From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From TaintVerified Require Import
  TaintZone TaintTypes TaintState TaintDomain TaintCexp TaintApi.
From TaintVerified Require TaintEngineHooks.
From TaintVerified Require TaintCompCertBridge.
From TaintVerified Require NegativeWitnesses.

(* TaintZone.v (42 theorems) *)
Print Assumptions TaintZone.tzone_to_zone_wf.
Print Assumptions TaintZone.tzone_to_zone_gamma.
Print Assumptions TaintZone.zone_to_tzone_hc_spec.
Print Assumptions TaintZone.zone_to_tzone_wf.
Print Assumptions TaintZone.zone_to_tzone_gamma.
Print Assumptions TaintZone.tz_bottom_wf.
Print Assumptions TaintZone.tz_top_wf.
Print Assumptions TaintZone.tz_bottom_empty.
Print Assumptions TaintZone.tz_top_full.
Print Assumptions TaintZone.tz_is_bottom_sound.
Print Assumptions TaintZone.tz_inject_hc_eq.
Print Assumptions TaintZone.tz_inject_wf.
Print Assumptions TaintZone.tz_inject_iff.
Print Assumptions TaintZone.tz_add_hc_eq.
Print Assumptions TaintZone.tz_add_wf.
Print Assumptions TaintZone.tz_add_map_iff.
Print Assumptions TaintZone.tz_find_wf.
Print Assumptions TaintZone.tz_find_sound.
Print Assumptions TaintZone.tz_join_hc_eq.
Print Assumptions TaintZone.tz_join_wf.
Print Assumptions TaintZone.tz_join_sound.
Print Assumptions TaintZone.tz_narrow_hc_eq.
Print Assumptions TaintZone.tz_narrow_wf.
Print Assumptions TaintZone.tz_narrow_sound.
Print Assumptions TaintZone.tz_diff_hc_eq.
Print Assumptions TaintZone.tz_diff_wf.
Print Assumptions TaintZone.tz_diff_sound.
Print Assumptions TaintZone.tz_diff_map.
Print Assumptions TaintZone.tz_is_included_hc_eq.
Print Assumptions TaintZone.tz_is_included_refl.
Print Assumptions TaintZone.tz_is_included_sound.
Print Assumptions TaintZone.tz_intersects_hc_eq.
Print Assumptions TaintZone.tz_intersects_sound.
Print Assumptions TaintZone.tz_filter_base_hc_eq.
Print Assumptions TaintZone.tz_filter_base_wf.
Print Assumptions TaintZone.tz_filter_base_sound.
Print Assumptions TaintZone.tz_filter_pset_hc_eq.
Print Assumptions TaintZone.tz_remove_pset_hc_eq.
Print Assumptions TaintZone.tz_of_bases_hc_eq.
Print Assumptions TaintZone.tz_of_bases_wf.
Print Assumptions TaintZone.tz_of_bases_iff.
Print Assumptions TaintZone.tz_of_bases_covering.
(* TaintTypes.v (31 theorems) *)
Print Assumptions TaintTypes.taint_leb_spec.
Print Assumptions TaintTypes.taint_leb_refl.
Print Assumptions TaintTypes.taint_eqb_spec.
Print Assumptions TaintTypes.taint_join_comm.
Print Assumptions TaintTypes.taint_join_assoc.
Print Assumptions TaintTypes.taint_join_idem.
Print Assumptions TaintTypes.taint_meet_comm.
Print Assumptions TaintTypes.taint_meet_le_l.
Print Assumptions TaintTypes.taint_meet_le_r.
Print Assumptions TaintTypes.taint_meet_glb.
Print Assumptions TaintTypes.taint_lat_laws.
Print Assumptions TaintTypes.tlmb_empty_wf.
Print Assumptions TaintTypes.tlmb_top_wf.
Print Assumptions TaintTypes.tlmb_join_wf.
Print Assumptions TaintTypes.tlmb_join_sound_l.
Print Assumptions TaintTypes.tlmb_join_sound_r.
Print Assumptions TaintTypes.tlmb_is_included_sound.
Print Assumptions TaintTypes.tlmb_is_included_refl.
Print Assumptions TaintTypes.tlmb_find_sound.
Print Assumptions TaintTypes.tlmb_add_binding_wf.
Print Assumptions TaintTypes.tlmb_add_binding_weak_sound.
Print Assumptions TaintTypes.tlmb_add_binding_exact_sound.
Print Assumptions TaintTypes.tlmb_add_binding_loc_wf.
Print Assumptions TaintTypes.tlmb_add_binding_loc_weak_sound.
Print Assumptions TaintTypes.tlmb_add_binding_loc_exact_sound.
Print Assumptions TaintTypes.gamma_single_prov_implies_rel.
Print Assumptions TaintTypes.gamma_single_rel_untainted_agree.
Print Assumptions TaintTypes.gamma_single_prov_taint_le.
Print Assumptions TaintTypes.gamma_multi_prov_implies_rel.
Print Assumptions TaintTypes.ts_to_lmb_wf.
Print Assumptions TaintTypes.ts_to_lmb_sound.
(* TaintState.v (59 theorems) *)
Print Assumptions TaintState.ts_join_hc_eq.
Print Assumptions TaintState.ts_narrow_hc_eq.
Print Assumptions TaintState.ts_intersects_hc_eq.
Print Assumptions TaintState.ts_empty_wf.
Print Assumptions TaintState.ts_top_wf.
Print Assumptions TaintState.ts_join_wf.
Print Assumptions TaintState.ts_widen_wf.
Print Assumptions TaintState.ts_narrow_wf.
Print Assumptions TaintState.ts_empty_sound.
Print Assumptions TaintState.ts_top_sound.
Print Assumptions TaintState.ts_top_prov_sound.
Print Assumptions TaintState.ts_join_sound_l.
Print Assumptions TaintState.ts_join_sound_r.
Print Assumptions TaintState.ts_join_prov_sound_l.
Print Assumptions TaintState.ts_join_prov_sound_r.
Print Assumptions TaintState.ts_widen_sound_l.
Print Assumptions TaintState.ts_widen_sound_r.
Print Assumptions TaintState.ts_narrow_sound.
Print Assumptions TaintState.ts_is_included_sound.
Print Assumptions TaintState.ts_is_included_prov_sound.
Print Assumptions TaintState.ts_is_included_refl.
Print Assumptions TaintState.ts_is_included_hc_eq.
Print Assumptions TaintState.ts_is_included_top.
Print Assumptions TaintState.ts_intersects_sound.
Print Assumptions TaintState.ts_write_hc_eq.
Print Assumptions TaintState.ts_update_zone_wf.
Print Assumptions TaintState.ts_write_wf.
Print Assumptions TaintState.ts_write_weak_never_untaints.
Print Assumptions TaintState.ts_write_weak_sound.
Print Assumptions TaintState.ts_write_strong_sound.
Print Assumptions TaintState.ts_write_prov_sound.
Print Assumptions TaintState.ts_remove_bases_hc_eq.
Print Assumptions TaintState.ts_filter_memexec_hc_eq.
Print Assumptions TaintState.ts_remove_bases_wf.
Print Assumptions TaintState.ts_filter_memexec_wf.
Print Assumptions TaintState.ts_reuse_memexec_hc_eq.
Print Assumptions TaintState.ts_reuse_memexec_wf.
Print Assumptions TaintState.ts_remove_bases_sound.
Print Assumptions TaintState.ts_reuse_memexec_sound.
Print Assumptions TaintState.mt_empty_wf.
Print Assumptions TaintState.mt_top_wf.
Print Assumptions TaintState.mt_join_hc_eq.
Print Assumptions TaintState.mt_narrow_hc_eq.
Print Assumptions TaintState.mt_join_wf.
Print Assumptions TaintState.mt_widen_wf.
Print Assumptions TaintState.mt_narrow_wf.
Print Assumptions TaintState.mt_join_sound_l.
Print Assumptions TaintState.mt_join_sound_r.
Print Assumptions TaintState.mt_is_included_hc_eq.
Print Assumptions TaintState.mt_is_included_sound.
Print Assumptions TaintState.mt_is_included_refl.
Print Assumptions TaintState.mt_remove_bases_hc_eq.
Print Assumptions TaintState.mt_filter_hc_eq.
Print Assumptions TaintState.mt_filter_wf.
Print Assumptions TaintState.mt_reuse_hc_eq.
Print Assumptions TaintState.mt_reuse_wf.
Print Assumptions TaintState.mt_reuse_sound.
Print Assumptions TaintState.mt_is_tainted_sound.
Print Assumptions TaintState.mt_taint_names_by_kind_sound.
(* TaintDomain.v (37 theorems) *)
Print Assumptions TaintDomain.ts_eval_deps_sound.
Print Assumptions TaintDomain.ts_eval_deps_indirect_taint.
Print Assumptions TaintDomain.ts_filter_assumes_wf.
Print Assumptions TaintDomain.ts_filter_assumes_active.
Print Assumptions TaintDomain.ts_assume_wf.
Print Assumptions TaintDomain.ts_assume_sound.
Print Assumptions TaintDomain.ts_assign_aux_wf.
Print Assumptions TaintDomain.ts_assign_wf.
Print Assumptions TaintDomain.ts_assign_loc_wf.
Print Assumptions TaintDomain.ts_assign_aux_strong_sound.
Print Assumptions TaintDomain.ts_assign_aux_weak_sound.
Print Assumptions TaintDomain.ts_start_call_wf.
Print Assumptions TaintDomain.ts_start_call_callee_taint_sound.
Print Assumptions TaintDomain.ts_finalize_call_wf.
Print Assumptions TaintDomain.ts_finalize_call_sound.
Print Assumptions TaintDomain.ts_rename_bases_wf.
Print Assumptions TaintDomain.ts_rename_bases_sound.
Print Assumptions TaintDomain.ts_start_recursive_call_wf.
Print Assumptions TaintDomain.ts_start_recursive_call_sound.
Print Assumptions TaintDomain.ts_finalize_recursive_call_wf.
Print Assumptions TaintDomain.ts_finalize_recursive_call_sound.
Print Assumptions TaintDomain.mt_start_recursive_call_wf.
Print Assumptions TaintDomain.mt_finalize_recursive_call_wf.
Print Assumptions TaintDomain.mt_start_recursive_call_sound.
Print Assumptions TaintDomain.mt_finalize_recursive_call_sound.
Print Assumptions TaintDomain.mt_leave_scope_wf.
Print Assumptions TaintDomain.mt_leave_scope_recursive_sound.
Print Assumptions TaintDomain.mt_leave_scope_nonrec_sound.
Print Assumptions TaintDomain.ts_auto_taint_buf_wf.
Print Assumptions TaintDomain.ts_auto_taint_buf_covers.
Print Assumptions TaintDomain.ts_acsl_taint_wf.
Print Assumptions TaintDomain.mt_auto_taint_buf_wf.
Print Assumptions TaintDomain.mt_auto_taint_buf_covers.
Print Assumptions TaintDomain.ts_acsl_untaint_wf.
Print Assumptions TaintDomain.ts_acsl_taint_sound.
Print Assumptions TaintDomain.ts_logic_assign_wf.
Print Assumptions TaintDomain.ts_logic_assign_sound.
(* TaintEngineHooks.v (13 theorems) *)
Print Assumptions TaintEngineHooks.memexec_extend_bases_spec.
Print Assumptions TaintEngineHooks.memexec_extend_bases_keeps_logic_written.
Print Assumptions TaintEngineHooks.memexec_extend_bases_keeps_c_bases.
Print Assumptions TaintEngineHooks.ts_filter_memexec_extended_keeps_taint.
Print Assumptions TaintEngineHooks.mt_reuse_extended_sound.
Print Assumptions TaintEngineHooks.ts_filter_memexec_extended_key_agree.
Print Assumptions TaintEngineHooks.ts_reuse_extended_key_preserves_partial_taint.
Print Assumptions TaintEngineHooks.mt_reuse_extended_key_sound.
Print Assumptions TaintEngineHooks.memexec_unextended_key_partial_array_unsound.
Print Assumptions TaintEngineHooks.ss_scope_closes_at_false_iff.
Print Assumptions TaintEngineHooks.ts_scope_kept_if_not_closing.
Print Assumptions TaintEngineHooks.partitions_must_merge_if_scope_closed.
Print Assumptions TaintEngineHooks.ts_merge_partitions_wf.
Print Assumptions TaintEngineHooks.ts_merge_partitions_sound.
Print Assumptions TaintEngineHooks.ts_partition_merge_assign_sound.
Print Assumptions TaintEngineHooks.ts_partition_merge_assign_strong_sound.
Print Assumptions TaintEngineHooks.partitions_must_merge_conservative_true.
Print Assumptions TaintEngineHooks.ts_slevel_postdom_fixed_is_merge.
(* TaintCexp.v (31 theorems) *)
Print Assumptions TaintCexp.ts_eval_deps_hc_eq.
Print Assumptions TaintCexp.ts_filter_assumes_hc_eq.
Print Assumptions TaintCexp.ts_assume_hc_eq.
Print Assumptions TaintCexp.ts_assign_aux_hc_eq.
Print Assumptions TaintCexp.ts_assign_hc_eq.
Print Assumptions TaintCexp.ts_start_call_hc_eq.
Print Assumptions TaintCexp.z_rename_bases_hc_eq.
Print Assumptions TaintCexp.ts_rename_bases_hc_eq.
Print Assumptions TaintCexp.ts_start_recursive_call_hc_eq.
Print Assumptions TaintCexp.ts_finalize_recursive_call_hc_eq.
Print Assumptions TaintCexp.ts_acsl_taint_hc_eq.
Print Assumptions TaintCexp.ts_acsl_untaint_hc_eq.
Print Assumptions TaintCexp.ts_logic_assign_hc_eq.
Print Assumptions TaintCexp.mt_assign_hc_eq.
Print Assumptions TaintCexp.mt_assume_hc_eq.
Print Assumptions TaintCexp.mt_start_call_hc_eq.
Print Assumptions TaintCexp.mt_finalize_call_hc_eq.
Print Assumptions TaintCexp.mt_start_recursive_call_hc_eq.
Print Assumptions TaintCexp.mt_finalize_recursive_call_hc_eq.
Print Assumptions TaintCexp.mt_acsl_taint_hc_eq.
Print Assumptions TaintCexp.mt_acsl_untaint_hc_eq.
Print Assumptions TaintCexp.mt_logic_assign_hc_eq.
Print Assumptions TaintCexp.mt_leave_scope_hc_eq.
Print Assumptions TaintCexp.mt_auto_taint_buf_hc_eq.
Print Assumptions TaintCexp.mt_assign_interference_sound.
Print Assumptions TaintCexp.mt_logic_assign_deps_hc_wf.
Print Assumptions TaintCexp.join_auto_target_assoc.
Print Assumptions TaintCexp.mt_apply_auto_taint_hc_wf.
Print Assumptions TaintCexp.eval_taint_leaf_sound.
Print Assumptions TaintCexp.reduce_taint_pred_hc_wf.
Print Assumptions TaintCexp.tzone_of_map_hc_wf.
(* TaintApi.v (23 theorems) *)
Print Assumptions TaintApi.api_ts_join_sound.
Print Assumptions TaintApi.api_ts_is_included_sound.
Print Assumptions TaintApi.api_mt_is_tainted_sound.
Print Assumptions TaintApi.api_ts_assume_sound.
Print Assumptions TaintApi.api_ts_start_call_callee_taint_sound.
Print Assumptions TaintApi.api_ts_logic_assign_sound.
Print Assumptions TaintApi.api_mt_leave_scope_recursive_sound.
Print Assumptions TaintApi.api_ts_auto_taint_buf_covers.
Print Assumptions TaintApi.api_mt_start_recursive_call_sound.
Print Assumptions TaintApi.api_mt_finalize_recursive_call_sound.
Print Assumptions TaintApi.api_mt_auto_taint_buf_covers.
Print Assumptions TaintApi.api_mt_reuse_extended_sound.
Print Assumptions TaintApi.api_memexec_extend_bases_spec.
Print Assumptions TaintApi.api_ts_filter_memexec_extended_key_agree.
Print Assumptions TaintApi.api_ts_reuse_extended_key_preserves_partial_taint.
Print Assumptions TaintApi.api_mt_reuse_extended_key_sound.
Print Assumptions TaintApi.api_memexec_unextended_key_partial_array_unsound.
Print Assumptions TaintApi.api_partitions_must_merge_conservative_true.
Print Assumptions TaintApi.api_partitions_must_merge_if_scope_closed.
Print Assumptions TaintApi.api_ts_partition_merge_assign_sound.
Print Assumptions TaintApi.api_mt_join_hc_eq.
Print Assumptions TaintApi.api_mt_is_included_hc_eq.
Print Assumptions TaintApi.api_reduce_taint_pred_hc_wf.
(* TaintCompCertBridge.v (25 theorems) *)
Print Assumptions TaintCompCertBridge.clight_taint_rel_untainted_byte_agree.
Print Assumptions TaintCompCertBridge.clight_taint_rel_untainted_temp_agree.
Print Assumptions TaintCompCertBridge.clight_taint_rel_join_l.
Print Assumptions TaintCompCertBridge.clight_taint_rel_join_r.
Print Assumptions TaintCompCertBridge.clight_taint_rel_weaken.
Print Assumptions TaintCompCertBridge.bridge_eval_expr_noninterference.
Print Assumptions TaintCompCertBridge.bridge_eval_lvalue_noninterference.
Print Assumptions TaintCompCertBridge.bridge_eval_exprlist_noninterference.
Print Assumptions TaintCompCertBridge.bridge_ts_eval_deps_byte_agree.
Print Assumptions TaintCompCertBridge.clight_confined_pair_sound.
Print Assumptions TaintCompCertBridge.bridge_confined_sloop.
Print Assumptions TaintCompCertBridge.bridge_ni_sskip.
Print Assumptions TaintCompCertBridge.bridge_ni_sset.
Print Assumptions TaintCompCertBridge.bridge_ni_sassign_strong.
Print Assumptions TaintCompCertBridge.bridge_ni_sassign_weak.
Print Assumptions TaintCompCertBridge.bridge_ni_ssequence.
Print Assumptions TaintCompCertBridge.bridge_ni_sifthenelse_untainted.
Print Assumptions TaintCompCertBridge.bridge_ni_sifthenelse_tainted.
Print Assumptions TaintCompCertBridge.bridge_ni_sloop_lockstep.
Print Assumptions TaintCompCertBridge.bridge_ni_sloop_confined.
Print Assumptions TaintCompCertBridge.bridge_ni_eval_funcall_internal.
Print Assumptions TaintCompCertBridge.bridge_ni_scall_untainted_callee.
Print Assumptions TaintCompCertBridge.bridge_ni_scall_tainted_callee.
Print Assumptions TaintCompCertBridge.bridge_example1_direct_flow_ni.
Print Assumptions TaintCompCertBridge.bridge_example2_tainted_branch_ni.
(* NegativeWitnesses.v (21 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_taint_recursive_unscope_drops_caller_taint.
Print Assumptions NegativeWitnesses.fixed_taint_recursive_unscope_drops_caller_taint_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_recursive_args_swap_clobbers.
Print Assumptions NegativeWitnesses.fixed_taint_recursive_args_swap_sound.
Print Assumptions NegativeWitnesses.refute_buggy_taint_recursive_addr_taken_drops_copy.
Print Assumptions NegativeWitnesses.fixed_taint_recursive_addr_taken_restores_copy.
Print Assumptions NegativeWitnesses.fixed_taint_recursive_withdrawal_restores_pre.
Print Assumptions NegativeWitnesses.refute_buggy_taint_memexec_acsl_taint_dropped.
Print Assumptions NegativeWitnesses.fixed_taint_memexec_acsl_taint_dropped_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_is_included_ignores_assume_stmts.
Print Assumptions NegativeWitnesses.fixed_taint_is_included_ignores_assume_stmts_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_start_call_ignores_callee_fnptr.
Print Assumptions NegativeWitnesses.fixed_taint_start_call_ignores_callee_fnptr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_logic_assign_drops_control_and_lhs_taint.
Print Assumptions NegativeWitnesses.fixed_taint_logic_assign_drops_control_and_lhs_taint_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_logic_assign_misclassifies_indirect_as_direct.
Print Assumptions NegativeWitnesses.fixed_taint_logic_assign_misclassifies_indirect_as_direct_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_auto_taint_arg_only_first_byte.
Print Assumptions NegativeWitnesses.fixed_taint_auto_taint_arg_only_first_byte_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_taint_slevel_one_sided_branch_drops_taint.
Print Assumptions NegativeWitnesses.fixed_taint_slevel_one_sided_branch_drops_taint_satisfies_spec.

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
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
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

Extraction "taint_core_rocq.ml"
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
  TaintApi.api_exported_ops.
