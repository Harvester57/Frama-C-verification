From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith QArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From EvaGapVerified Require Import
  EvaGapPointerMem EvaGapOffsmValue EvaGapMthreadExt EvaGapEngineDomains
  EvaGapPartitionWto EvaGapGlueReplacements EvaGapAdapterInvariants
  EvaGapFloatField EvaGapApi EvaGapCompCertBridge NegativeWitnesses.

(* EvaGapPointerMem.v (45 theorems) *)
Print Assumptions EvaGapPointerMem.pmem_cell_bot_wf.
Print Assumptions EvaGapPointerMem.pmem_cell_bot_sound.
Print Assumptions EvaGapPointerMem.pmem_cell_top_wf.
Print Assumptions EvaGapPointerMem.pmem_cell_top_sound.
Print Assumptions EvaGapPointerMem.pmem_cell_join_wf.
Print Assumptions EvaGapPointerMem.pmem_cell_join_sound.
Print Assumptions EvaGapPointerMem.pmem_cell_narrow_wf.
Print Assumptions EvaGapPointerMem.pmem_cell_narrow_sound.
Print Assumptions EvaGapPointerMem.pmem_cell_is_included_sound.
Print Assumptions EvaGapPointerMem.pmem_join_base_wf.
Print Assumptions EvaGapPointerMem.pmem_join_base_read_sound.
Print Assumptions EvaGapPointerMem.pmem_write_read_inside_sound.
Print Assumptions EvaGapPointerMem.pmem_write_wf.
Print Assumptions EvaGapPointerMem.gm_join_wf.
Print Assumptions EvaGapPointerMem.gm_join_sound.
Print Assumptions EvaGapPointerMem.gm_narrow_wf.
Print Assumptions EvaGapPointerMem.gm_narrow_sound.
Print Assumptions EvaGapPointerMem.gm_is_included_sound.
Print Assumptions EvaGapPointerMem.ptr_is_aligned_sound.
Print Assumptions EvaGapPointerMem.ival_assume_aligned_sound.
Print Assumptions EvaGapPointerMem.bits_convert_absolute_addresses_wf.
Print Assumptions EvaGapPointerMem.bits_convert_absolute_addresses_sound.
Print Assumptions EvaGapPointerMem.bits_convert_absolute_strict_interior.
Print Assumptions EvaGapPointerMem.bits_convert_absolute_drops_covered_null.
Print Assumptions EvaGapPointerMem.bits_remove_absolute_addresses_wf.
Print Assumptions EvaGapPointerMem.bits_remove_absolute_addresses_sound.
Print Assumptions EvaGapPointerMem.last_valid_offset_positive_access.
Print Assumptions EvaGapPointerMem.last_valid_offset_empty_struct_extra_bit.
Print Assumptions EvaGapPointerMem.valid_offset_empty_base_spec.
Print Assumptions EvaGapPointerMem.valid_offset_object_ptr_one_past_end.
Print Assumptions EvaGapPointerMem.int_set_inject_periodic_wf.
Print Assumptions EvaGapPointerMem.int_set_inject_periodic_sound.
Print Assumptions EvaGapPointerMem.int_set_fuse_intervals_sound.
Print Assumptions EvaGapPointerMem.bit_op_forward_sound.
Print Assumptions EvaGapPointerMem.bit_op_backward_sound.
Print Assumptions EvaGapPointerMem.bm_forward_sound.
Print Assumptions EvaGapPointerMem.bm_to_rem_modu_sound.
Print Assumptions EvaGapPointerMem.bm_unsigned_bounds_sound.
Print Assumptions EvaGapPointerMem.fixed_base_alignof_abs_sound.
Print Assumptions EvaGapPointerMem.fixed_final_empty_struct_union_nonempty_false.
Print Assumptions EvaGapPointerMem.fixed_final_empty_struct_nested_struct_true.
Print Assumptions EvaGapPointerMem.fixed_convert_abs_targets_strict_interior_sound.
Print Assumptions EvaGapPointerMem.fixed_int_set_complement_under_sound.
Print Assumptions EvaGapPointerMem.fixed_int_set_scale_sorted.
Print Assumptions EvaGapPointerMem.fixed_int_set_scale_sound.
(* EvaGapOffsmValue.v (24 theorems) *)
Print Assumptions EvaGapOffsmValue.ov_join_wf.
Print Assumptions EvaGapOffsmValue.ov_join_sound.
Print Assumptions EvaGapOffsmValue.ov_narrow_wf.
Print Assumptions EvaGapOffsmValue.ov_narrow_sound.
Print Assumptions EvaGapOffsmValue.ov_is_included_sound.
Print Assumptions EvaGapOffsmValue.ov_inject_int_wf.
Print Assumptions EvaGapOffsmValue.ov_inject_int_sound.
Print Assumptions EvaGapOffsmValue.ov_forward_unop_wf.
Print Assumptions EvaGapOffsmValue.ov_forward_unop_bnot_sound.
Print Assumptions EvaGapOffsmValue.ov_forward_binop_wf.
Print Assumptions EvaGapOffsmValue.ov_forward_binop_bitwise_sound.
Print Assumptions EvaGapOffsmValue.ov_shift_wf.
Print Assumptions EvaGapOffsmValue.ov_shift_left_sound.
Print Assumptions EvaGapOffsmValue.ov_forward_cast_wf.
Print Assumptions EvaGapOffsmValue.ov_forward_cast_trunc_sound.
Print Assumptions EvaGapOffsmValue.ov_forward_cast_zext_sound.
Print Assumptions EvaGapOffsmValue.ov_backward_binop_sound.
Print Assumptions EvaGapOffsmValue.ov_of_cval_wf.
Print Assumptions EvaGapOffsmValue.ov_of_cval_sound.
Print Assumptions EvaGapOffsmValue.cval_of_ov_u_wf.
Print Assumptions EvaGapOffsmValue.cval_of_ov_u_sound.
Print Assumptions EvaGapOffsmValue.co_mutual_reduce_wf.
Print Assumptions EvaGapOffsmValue.co_mutual_reduce_sound.
Print Assumptions EvaGapOffsmValue.narrow_any_truth_sound.
(* EvaGapMthreadExt.v (26 theorems) *)
Print Assumptions EvaGapMthreadExt.cmq_send_preserves_wf.
Print Assumptions EvaGapMthreadExt.cmq_fifo_order.
Print Assumptions EvaGapMthreadExt.amq_send_wf.
Print Assumptions EvaGapMthreadExt.amq_send_sound.
Print Assumptions EvaGapMthreadExt.amq_recv_sound.
Print Assumptions EvaGapMthreadExt.irq_lock_wf.
Print Assumptions EvaGapMthreadExt.irq_unlock_wf.
Print Assumptions EvaGapMthreadExt.irq_lock_unlock_cancel.
Print Assumptions EvaGapMthreadExt.irq_masked_no_preemption.
Print Assumptions EvaGapMthreadExt.irq_preempt_requires_higher_prio.
Print Assumptions EvaGapMthreadExt.pthread_join_hb_visibility.
Print Assumptions EvaGapMthreadExt.merge_thread_writes_wf.
Print Assumptions EvaGapMthreadExt.pthread_mutex_mutual_exclusion.
Print Assumptions EvaGapMthreadExt.pthread_mutex_lock_unlock_roundtrip.
Print Assumptions EvaGapMthreadExt.apply_interferences_multi_wf.
Print Assumptions EvaGapMthreadExt.apply_interferences_multi_preserves_local.
Print Assumptions EvaGapMthreadExt.apply_interferences_multi_captures_write.
Print Assumptions EvaGapMthreadExt.mt_fp_leb_iff.
Print Assumptions EvaGapMthreadExt.mt_fp_join_wf.
Print Assumptions EvaGapMthreadExt.mt_fp_step_extensive.
Print Assumptions EvaGapMthreadExt.mt_fp_step_captures_discovered.
Print Assumptions EvaGapMthreadExt.mt_fp_le_trans.
Print Assumptions EvaGapMthreadExt.mt_fp_iter_extensive.
Print Assumptions EvaGapMthreadExt.mt_fp_iter_converges.
Print Assumptions EvaGapMthreadExt.fixed_pthread_trylock_ebusy_reachable.
Print Assumptions EvaGapMthreadExt.fixed_pthread_join_ret_preserves_ptr.
(* EvaGapEngineDomains.v (34 theorems) *)
Print Assumptions EvaGapEngineDomains.apply_spec_cell_unassigned_preserves.
Print Assumptions EvaGapEngineDomains.apply_spec_cell_assigned_sound.
Print Assumptions EvaGapEngineDomains.merge_call_status_comm.
Print Assumptions EvaGapEngineDomains.merge_call_status_idem.
Print Assumptions EvaGapEngineDomains.merge_call_status_assoc.
Print Assumptions EvaGapEngineDomains.recursion_decide_terminates.
Print Assumptions EvaGapEngineDomains.recursion_decide_progress.
Print Assumptions EvaGapEngineDomains.recursion_subst_revert_caller.
Print Assumptions EvaGapEngineDomains.signal_async_merge_sound.
Print Assumptions EvaGapEngineDomains.inout_join_wf.
Print Assumptions EvaGapEngineDomains.inout_join_sound.
Print Assumptions EvaGapEngineDomains.inout_seq_wf.
Print Assumptions EvaGapEngineDomains.inout_seq_sound.
Print Assumptions EvaGapEngineDomains.sm_find_sound.
Print Assumptions EvaGapEngineDomains.sm_join_wf.
Print Assumptions EvaGapEngineDomains.sm_join_sound.
Print Assumptions EvaGapEngineDomains.sm_narrow_sound.
Print Assumptions EvaGapEngineDomains.sm_is_included_sound.
Print Assumptions EvaGapEngineDomains.hce_of_exp_canonical.
Print Assumptions EvaGapEngineDomains.hce_to_of_canonical.
Print Assumptions EvaGapEngineDomains.sexp_replace_sound.
Print Assumptions EvaGapEngineDomains.split_ival_states_complete.
Print Assumptions EvaGapEngineDomains.split_ival_states_sound.
Print Assumptions EvaGapEngineDomains.watch_value_trigger_sound.
Print Assumptions EvaGapEngineDomains.cell_make_escaping_no_dangling_map.
Print Assumptions EvaGapEngineDomains.cell_make_escaping_marks_esc_flag.
Print Assumptions EvaGapEngineDomains.fixed_recursion_check_spec_never_valid.
Print Assumptions EvaGapEngineDomains.fixed_inout_assign_wf.
Print Assumptions EvaGapEngineDomains.fixed_inout_assign_volatile_preserves_under.
Print Assumptions EvaGapEngineDomains.fixed_inout_overwrite_captures_inputs.
Print Assumptions EvaGapEngineDomains.fixed_sm_remove_never_crashes.
Print Assumptions EvaGapEngineDomains.fixed_sm_remove_top_sound.
Print Assumptions EvaGapEngineDomains.fixed_domain_mode_pretty_total.
Print Assumptions EvaGapEngineDomains.fixed_domain_mode_pretty_distinct_modes.
(* EvaGapPartitionWto.v (33 theorems) *)
Print Assumptions EvaGapPartitionWto.auto_unroll_zero_delta_rejected.
Print Assumptions EvaGapPartitionWto.auto_unroll_pos_bound_sound.
Print Assumptions EvaGapPartitionWto.auto_unroll_neg_bound_sound.
Print Assumptions EvaGapPartitionWto.auto_unroll_trace_completeness.
Print Assumptions EvaGapPartitionWto.split_return_classify_complete.
Print Assumptions EvaGapPartitionWto.split_return_abstract_complete.
Print Assumptions EvaGapPartitionWto.split_return_keys_isolated.
Print Assumptions EvaGapPartitionWto.slevel_balanced_push_pop.
Print Assumptions EvaGapPartitionWto.slevel_underflow_detected.
Print Assumptions EvaGapPartitionWto.partition_budget_never_drops_trace.
Print Assumptions EvaGapPartitionWto.partition_budget_respects_cap.
Print Assumptions EvaGapPartitionWto.pph_heuristic_sound.
Print Assumptions EvaGapPartitionWto.pt_join_sound_r.
Print Assumptions EvaGapPartitionWto.pt_join_sound_l.
Print Assumptions EvaGapPartitionWto.pt_included_sound.
Print Assumptions EvaGapPartitionWto.pt_do_assignment_contains_targets.
Print Assumptions EvaGapPartitionWto.pt_do_assignment_weak_preserves_old.
Print Assumptions EvaGapPartitionWto.pt_do_assignment_alloc_included.
Print Assumptions EvaGapPartitionWto.recursive_locs_contains_init.
Print Assumptions EvaGapPartitionWto.recursive_locs_one_step_sound.
Print Assumptions EvaGapPartitionWto.basic_edge_accesses_write_complete.
Print Assumptions EvaGapPartitionWto.basic_edge_accesses_read_complete.
Print Assumptions EvaGapPartitionWto.eva_wto_priority_bounded.
Print Assumptions EvaGapPartitionWto.eva_wto_priority_loop_head_maximal.
Print Assumptions EvaGapPartitionWto.wto_index_contains_only_heads.
Print Assumptions EvaGapPartitionWto.wto_back_edge_targets_head.
Print Assumptions EvaGapPartitionWto.wto_every_cycle_contains_head.
Print Assumptions EvaGapPartitionWto.wto_stabilization_implies_post_fixpoint.
Print Assumptions EvaGapPartitionWto.widen_hints_join_monotone_l.
Print Assumptions EvaGapPartitionWto.widen_hints_join_monotone_r.
Print Assumptions EvaGapPartitionWto.widen_upper_sound.
Print Assumptions EvaGapPartitionWto.widen_upper_strict_progress.
Print Assumptions EvaGapPartitionWto.widen_finite_hints_chain_bounded.
(* EvaGapGlueReplacements.v (60 theorems) *)
Print Assumptions EvaGapGlueReplacements.glue_fix_49_preserves_reachable.
Print Assumptions EvaGapGlueReplacements.glue_fix_49_bottom_stays_bottom.
Print Assumptions EvaGapGlueReplacements.glue_fix_55_preserves_src_bases.
Print Assumptions EvaGapGlueReplacements.glue_fix_55_preserves_fresh.
Print Assumptions EvaGapGlueReplacements.glue_fix_68_reset_clears_index.
Print Assumptions EvaGapGlueReplacements.glue_fix_68_no_incoming_preserves.
Print Assumptions EvaGapGlueReplacements.glue_fix_68_preserves_index_bound.
Print Assumptions EvaGapGlueReplacements.glue_fix_69_wto_head_always_rationed.
Print Assumptions EvaGapGlueReplacements.glue_fix_69_loop_annot_always_rationed.
Print Assumptions EvaGapGlueReplacements.glue_fix_69_v2_return_split.
Print Assumptions EvaGapGlueReplacements.glue_fix_69_v2_wto_head_stmt_ration.
Print Assumptions EvaGapGlueReplacements.glue_fix_69_v2_non_skip_stmt_ration.
Print Assumptions EvaGapGlueReplacements.glue_fix_69_v2_skip_non_head_no_ration.
Print Assumptions EvaGapGlueReplacements.glue_fix_70_stops_cycle.
Print Assumptions EvaGapGlueReplacements.glue_fix_70_records_fresh.
Print Assumptions EvaGapGlueReplacements.glue_fix_70_fresh_returns_true.
Print Assumptions EvaGapGlueReplacements.glue_fix_71_iff.
Print Assumptions EvaGapGlueReplacements.glue_fix_72_sound.
Print Assumptions EvaGapGlueReplacements.glue_fix_73_top_rhs.
Print Assumptions EvaGapGlueReplacements.glue_fix_73_top_lhs_non_top_rhs.
Print Assumptions EvaGapGlueReplacements.glue_fix_74_incl_requires_eps.
Print Assumptions EvaGapGlueReplacements.glue_fix_74_join_preserves_all.
Print Assumptions EvaGapGlueReplacements.glue_fix_75_distinct_origins_fresh.
Print Assumptions EvaGapGlueReplacements.glue_fix_75_same_origin_noop.
Print Assumptions EvaGapGlueReplacements.glue_fix_77_temps_disjoint_from_formals.
Print Assumptions EvaGapGlueReplacements.glue_fix_77_temps_pairwise_distinct.
Print Assumptions EvaGapGlueReplacements.glue_fix_78_start_always_bound.
Print Assumptions EvaGapGlueReplacements.glue_fix_79_top_preserved.
Print Assumptions EvaGapGlueReplacements.glue_fix_79_leave_underflow_sound_top.
Print Assumptions EvaGapGlueReplacements.glue_fix_83_nexists_no_reduce.
Print Assumptions EvaGapGlueReplacements.glue_fix_83_positive_exists_allowed.
Print Assumptions EvaGapGlueReplacements.glue_fix_87_bool_never_noop.
Print Assumptions EvaGapGlueReplacements.glue_fix_87_norm_bool_range.
Print Assumptions EvaGapGlueReplacements.glue_fix_87_norm_bool_nonzero.
Print Assumptions EvaGapGlueReplacements.bool_never_noop.
Print Assumptions EvaGapGlueReplacements.int_range_sound.
Print Assumptions EvaGapGlueReplacements.float_rank_iff.
Print Assumptions EvaGapGlueReplacements.logic_supertypes.
Print Assumptions EvaGapGlueReplacements.ptr_gated.
Print Assumptions EvaGapGlueReplacements.glue_fix_87_norm_bool_v2_range.
Print Assumptions EvaGapGlueReplacements.glue_fix_87_norm_bool_v2_set_sound.
Print Assumptions EvaGapGlueReplacements.glue_fix_87_norm_bool_v2_abstract_sound.
Print Assumptions EvaGapGlueReplacements.glue_fix_88_block_length_is_linteger.
Print Assumptions EvaGapGlueReplacements.glue_fix_90_blocks_int_to_real_narrow.
Print Assumptions EvaGapGlueReplacements.glue_fix_94_comprehension_sound.
Print Assumptions EvaGapGlueReplacements.glue_fix_95_weak_preserves_old_bits.
Print Assumptions EvaGapGlueReplacements.glue_fix_95_preserves_new_bits.
Print Assumptions EvaGapGlueReplacements.glue_fix_96_error_or_imprecise_is_top.
Print Assumptions EvaGapGlueReplacements.glue_fix_100_keeps_writable_local_stack.
Print Assumptions EvaGapGlueReplacements.glue_fix_100_excludes_null_fn_ro.
Print Assumptions EvaGapGlueReplacements.glue_fix_101_sync_injects_every_domain.
Print Assumptions EvaGapGlueReplacements.glue_fix_103_all_candidates_affected.
Print Assumptions EvaGapGlueReplacements.glue_fix_103_preserves_existing.
Print Assumptions EvaGapGlueReplacements.glue_fix_124_unverified_use_spec_not_unconditional.
Print Assumptions EvaGapGlueReplacements.glue_fix_124_unverified_use_spec_has_hyps.
Print Assumptions EvaGapGlueReplacements.glue_fix_124_verified_use_spec_valid.
Print Assumptions EvaGapGlueReplacements.leaf_builtin_never_valid.
Print Assumptions EvaGapGlueReplacements.unverified_use_spec_not_unconditional.
Print Assumptions EvaGapGlueReplacements.verified_use_spec_valid.
Print Assumptions EvaGapGlueReplacements.body_valid_iff.
(* EvaGapAdapterInvariants.v (16 theorems) *)
Print Assumptions EvaGapAdapterInvariants.sl_alarmset_none_sound.
Print Assumptions EvaGapAdapterInvariants.sl_extract_miss_emits_all_alarms.
Print Assumptions EvaGapAdapterInvariants.sl_remove_bases_zero_dangling.
Print Assumptions EvaGapAdapterInvariants.sl_remove_bases_preserves_unrelated.
Print Assumptions EvaGapAdapterInvariants.sl_free_top_clears_all.
Print Assumptions EvaGapAdapterInvariants.sl_remove_bases_preserves_soundness.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_expr_injective.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_lval_injective.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_offset_injective.
Print Assumptions EvaGapAdapterInvariants.eqk_expr_key_eqb_spec.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_signed_zero_f64_distinct.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_signed_zero_f32_distinct.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_cast_bool_vs_uchar_distinct.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_addrof_startof_lval_distinct.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_unop_distinct.
Print Assumptions EvaGapAdapterInvariants.encode_eqk_binop_distinct.
(* EvaGapFloatField.v (36 theorems) *)
Print Assumptions EvaGapFloatField.numerors_classify_rejects_empty.
Print Assumptions EvaGapFloatField.numerors_classify_detects_nan.
Print Assumptions EvaGapFloatField.numerors_classify_detects_inf.
Print Assumptions EvaGapFloatField.numerors_guard_rejects_nonfinite.
Print Assumptions EvaGapFloatField.numerors_guard_rejects_negative_mantissa.
Print Assumptions EvaGapFloatField.numerors_guard_decimal_exact.
Print Assumptions EvaGapFloatField.numerors_guard_hex_exact.
Print Assumptions EvaGapFloatField.numerors_guard_neg_exact.
Print Assumptions EvaGapFloatField.numerors_guard_singleton_bounds.
Print Assumptions EvaGapFloatField.fixed_rational_of_string_sound.
Print Assumptions EvaGapFloatField.buggy_rational_of_string_hex_fails.
Print Assumptions EvaGapFloatField.buggy_rational_of_string_zero_huge_exp_fails.
Print Assumptions EvaGapFloatField.numerors_eval_constant_nonreal_top.
Print Assumptions EvaGapFloatField.numerors_eval_constant_rejects_nonfinite.
Print Assumptions EvaGapFloatField.numerors_eval_constant_exact_sound.
Print Assumptions EvaGapFloatField.fval_long_double_fallback_wf.
Print Assumptions EvaGapFloatField.fval_long_double_fallback_special_sound.
Print Assumptions EvaGapFloatField.fval_long_double_fallback_finite_sound.
Print Assumptions EvaGapFloatField.fval_expand_one_ulp_wf.
Print Assumptions EvaGapFloatField.fval_expand_one_ulp_contains_orig.
Print Assumptions EvaGapFloatField.fval_fma_fallback_wf.
Print Assumptions EvaGapFloatField.fval_fma_fallback_sound.
Print Assumptions EvaGapFloatField.fi_top_covers_all.
Print Assumptions EvaGapFloatField.fi_is_included_sound.
Print Assumptions EvaGapFloatField.fi_join_sound_l.
Print Assumptions EvaGapFloatField.fi_join_sound_r.
Print Assumptions EvaGapFloatField.fi_narrow_sound.
Print Assumptions EvaGapFloatField.fi_neg_sound.
Print Assumptions EvaGapFloatField.fi_add_sound.
Print Assumptions EvaGapFloatField.fi_sub_sound.
Print Assumptions EvaGapFloatField.fi_mul_fin_sound.
Print Assumptions EvaGapFloatField.fi_div_zero_crossing_returns_top.
Print Assumptions EvaGapFloatField.fi_div_fin_sound.
Print Assumptions EvaGapFloatField.fi_backward_lt_sound.
Print Assumptions EvaGapFloatField.fi_backward_gt_sound.
Print Assumptions EvaGapFloatField.fi_sqrt_sound.
(* EvaGapCompCertBridge.v (20 theorems) *)
Print Assumptions EvaGapCompCertBridge.compcert_long_double_fallback_sound.
Print Assumptions EvaGapCompCertBridge.compcert_long_double_fallback_finite_sound.
Print Assumptions EvaGapCompCertBridge.compcert_fma_fallback_sound.
Print Assumptions EvaGapCompCertBridge.compcert_expand_one_ulp_sound.
Print Assumptions EvaGapCompCertBridge.compcert_mem_free_preserves_other_load.
Print Assumptions EvaGapCompCertBridge.compcert_sl_free_preserves_soundness.
Print Assumptions EvaGapCompCertBridge.compcert_eqk_signed_zero_f64_distinct.
Print Assumptions EvaGapCompCertBridge.compcert_eqk_signed_zero_f32_distinct.
Print Assumptions EvaGapCompCertBridge.compcert_eqk_vint_vptr_distinct.
Print Assumptions EvaGapCompCertBridge.compcert_eqk_vptr_injective.
Print Assumptions EvaGapCompCertBridge.compcert_glue_fix_87_bool_norm.
Print Assumptions EvaGapCompCertBridge.compcert_split_return_vint_complete.
Print Assumptions EvaGapCompCertBridge.compcert_mem_store_load_int32.
Print Assumptions EvaGapCompCertBridge.compcert_mem_store_load_ptr.
Print Assumptions EvaGapCompCertBridge.compcert_encode_byte_fragment_nonempty.
Print Assumptions EvaGapCompCertBridge.compcert_pmem_cell_join_val_sound.
Print Assumptions EvaGapCompCertBridge.compcert_pthread_join_preserves_vptr.
Print Assumptions EvaGapCompCertBridge.compcert_ov_inject_vint_sound.
Print Assumptions EvaGapCompCertBridge.compcert_sm_remove_top_sound_on_mem.
Print Assumptions EvaGapCompCertBridge.compcert_mem_store_ptr_preserves_other.
(* NegativeWitnesses.v (22 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_base_alignof_abs_bits.
Print Assumptions NegativeWitnesses.fixed_base_alignof_abs_bytes_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_final_empty_struct_nested_and_union.
Print Assumptions NegativeWitnesses.fixed_final_empty_struct_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_convert_abs_adjacent_oob.
Print Assumptions NegativeWitnesses.fixed_convert_abs_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_int_set_complement_under_unclamped.
Print Assumptions NegativeWitnesses.fixed_int_set_complement_under_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_int_set_scale_zero_dup.
Print Assumptions NegativeWitnesses.fixed_int_set_scale_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_mthread_trylock_and_join.
Print Assumptions NegativeWitnesses.fixed_mthread_trylock_and_join_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_recursion_check_spec_skips_unknown_requires.
Print Assumptions NegativeWitnesses.fixed_recursion_check_spec_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inout_domain_volatile_and_overwrite.
Print Assumptions NegativeWitnesses.fixed_inout_domain_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_simple_memory_remove_top_crash.
Print Assumptions NegativeWitnesses.fixed_simple_memory_remove_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_domain_mode_missing_pretty_crash.
Print Assumptions NegativeWitnesses.fixed_domain_mode_pretty_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_rational_of_string_hex_and_zero_exp.
Print Assumptions NegativeWitnesses.fixed_rational_of_string_satisfies_spec.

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
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".

Extraction "eva_gap_core_rocq.ml"
  EvaGapApi.api_base_alignof_abs
  EvaGapApi.api_convert_abs_targets
  EvaGapApi.api_int_set_complement_under
  EvaGapApi.api_int_set_scale
  EvaGapApi.api_pmem_cell_join
  EvaGapApi.api_pmem_cell_narrow
  EvaGapApi.api_pmem_cell_is_included
  EvaGapApi.api_pmem_read
  EvaGapApi.api_pmem_write
  EvaGapApi.api_gm_join
  EvaGapApi.api_gm_narrow
  EvaGapApi.api_gm_is_included
  EvaGapApi.api_ptr_is_aligned
  EvaGapApi.api_ival_assume_aligned
  EvaGapApi.api_bits_convert_absolute
  EvaGapApi.api_bits_remove_absolute
  EvaGapApi.api_final_empty_struct
  EvaGapApi.api_valid_offset
  EvaGapApi.api_int_set_periodic
  EvaGapApi.api_int_set_fuse
  EvaGapApi.api_bm_forward
  EvaGapApi.api_bm_to_rem_modu
  EvaGapApi.api_ov_join
  EvaGapApi.api_ov_narrow
  EvaGapApi.api_ov_is_included
  EvaGapApi.api_ov_inject_int
  EvaGapApi.api_ov_forward_unop
  EvaGapApi.api_ov_forward_binop
  EvaGapApi.api_ov_shift
  EvaGapApi.api_ov_forward_cast
  EvaGapApi.api_ov_backward_binop
  EvaGapApi.api_co_mutual_reduce
  EvaGapApi.api_amq_send
  EvaGapApi.api_amq_recv
  EvaGapApi.api_irq_lock
  EvaGapApi.api_irq_unlock
  EvaGapApi.api_irq_can_preempt
  EvaGapApi.api_pthread_mutex_lock
  EvaGapApi.api_pthread_mutex_unlock
  EvaGapApi.api_pthread_mutex_trylock
  EvaGapApi.api_pthread_join_ret
  EvaGapApi.api_apply_interferences_multi
  EvaGapApi.api_mt_fp_join
  EvaGapApi.api_mt_fp_leb
  EvaGapApi.api_apply_spec_cell
  EvaGapApi.api_merge_call_status
  EvaGapApi.api_recursion_decide
  EvaGapApi.api_recursion_check_spec
  EvaGapApi.api_signal_async_merge
  EvaGapApi.api_inout_join
  EvaGapApi.api_inout_seq
  EvaGapApi.api_inout_assign
  EvaGapApi.api_inout_overwrite
  EvaGapApi.api_sm_find
  EvaGapApi.api_sm_join
  EvaGapApi.api_sm_narrow
  EvaGapApi.api_sm_is_included
  EvaGapApi.api_sm_remove
  EvaGapApi.api_domain_mode_pretty
  EvaGapApi.api_hce_of_exp
  EvaGapApi.api_sexp_replace
  EvaGapApi.api_split_ival_states
  EvaGapApi.api_watch_triggers
  EvaGapApi.api_cell_make_escaping
  EvaGapApi.api_auto_unroll_bound
  EvaGapApi.api_assign_unroll_bucket
  EvaGapApi.api_split_return_classify
  EvaGapApi.api_split_return_abstract
  EvaGapApi.api_slevel_step
  EvaGapApi.api_partition_insert_budgeted
  EvaGapApi.api_pph_apply_decision
  EvaGapApi.api_pt_lookup
  EvaGapApi.api_pt_join
  EvaGapApi.api_pt_included
  EvaGapApi.api_pt_widen_is_fixpoint
  EvaGapApi.api_pt_do_assignment
  EvaGapApi.api_recursive_locs_fuel
  EvaGapApi.api_basic_edge_accesses
  EvaGapApi.api_eva_wto_priority
  EvaGapApi.api_wto_flatten
  EvaGapApi.api_wto_heads
  EvaGapApi.api_wto_index_of
  EvaGapApi.api_wh_join
  EvaGapApi.api_find_upper_hint
  EvaGapApi.api_widen_upper_with_hints
  EvaGapApi.api_glue_fix_49
  EvaGapApi.api_glue_fix_55
  EvaGapApi.api_glue_fix_68
  EvaGapApi.api_glue_fix_69
  EvaGapApi.api_glue_fix_69_v2
  EvaGapApi.api_glue_fix_70
  EvaGapApi.api_glue_fix_71
  EvaGapApi.api_glue_fix_72
  EvaGapApi.api_glue_fix_73
  EvaGapApi.api_glue_fix_74
  EvaGapApi.api_glue_fix_74_join
  EvaGapApi.api_glue_fix_75
  EvaGapApi.api_glue_fix_77
  EvaGapApi.api_glue_fix_78
  EvaGapApi.api_glue_fix_79
  EvaGapApi.api_glue_fix_83
  EvaGapApi.api_glue_fix_87
  EvaGapApi.api_glue_fix_87_v2
  EvaGapApi.api_glue_fix_87_norm_bool
  EvaGapApi.api_glue_fix_87_norm_bool_v2
  EvaGapApi.api_glue_fix_88
  EvaGapApi.api_glue_fix_90
  EvaGapApi.api_glue_fix_94
  EvaGapApi.api_glue_fix_95
  EvaGapApi.api_glue_fix_96
  EvaGapApi.api_glue_fix_100
  EvaGapApi.api_glue_fix_101
  EvaGapApi.api_glue_fix_103
  EvaGapApi.api_glue_fix_124
  EvaGapApi.api_glue_fix_124_v2
  EvaGapApi.api_sl_extract_with_alarms
  EvaGapApi.api_sl_remove_bases
  EvaGapApi.api_sl_free_dispatch
  EvaGapApi.api_sl_leave_scope
  EvaGapApi.api_encode_eqk_expr
  EvaGapApi.api_encode_eqk_lval
  EvaGapApi.api_encode_eqk_offset
  EvaGapApi.api_eqk_expr_key_eqb
  EvaGapApi.api_numerors_classify_str_bytes
  EvaGapApi.api_num_literal_to_q
  EvaGapApi.api_numerors_rational_of_string_guard
  EvaGapApi.api_numerors_eval_constant
  EvaGapApi.api_rational_of_string
  EvaGapApi.api_fi_between
  EvaGapApi.api_fi_is_included
  EvaGapApi.api_fi_join
  EvaGapApi.api_fi_narrow
  EvaGapApi.api_fi_neg
  EvaGapApi.api_fi_add
  EvaGapApi.api_fi_sub
  EvaGapApi.api_fi_mul
  EvaGapApi.api_fi_div
  EvaGapApi.api_fi_sqrt
  EvaGapApi.api_fi_backward_lt
  EvaGapApi.api_fi_backward_gt
  EvaGapApi.api_base_alignof_abs_upstream
  EvaGapApi.api_final_empty_struct_upstream
  EvaGapApi.api_convert_abs_targets_upstream
  EvaGapApi.api_int_set_complement_under_upstream
  EvaGapApi.api_int_set_scale_upstream
  EvaGapApi.api_pthread_mutex_trylock_upstream
  EvaGapApi.api_pthread_join_ret_upstream
  EvaGapApi.api_recursion_check_spec_upstream
  EvaGapApi.api_inout_assign_upstream
  EvaGapApi.api_inout_overwrite_upstream
  EvaGapApi.api_sm_remove_upstream
  EvaGapApi.api_domain_mode_pretty_upstream
  EvaGapApi.api_rational_of_string_upstream.
