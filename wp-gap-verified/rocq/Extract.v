From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From WpGapVerified Require
  WgWhy3Math WgWhy3MemBytes WgSigmaLowering WgCompilerLogic WgWhy3Import
  WgSequent WgTacticalsA WgTacticalsB WgMemFrontier WgCfgFrontier
  WgWpSoundness
  NegativeWitnesses WpGapApi WpGapCompCertBridge.
Import WpGapApi.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem/Corollary of every WpGap_core file.*)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions WgWhy3Math.cmath_abs_def.
Print Assumptions WgWhy3Math.wg_pow_int_ok_spec.
Print Assumptions WgWhy3Math.cmath_square_lemmas.
Print Assumptions WgWhy3Math.cmath_sqrt_domain_audit.
Print Assumptions WgWhy3Math.cmath_exp_sum_opposite.
Print Assumptions WgWhy3Math.cmath_log_base_increasing.
Print Assumptions WgWhy3Math.cmath_pow_lemmas.
Print Assumptions WgWhy3Math.cmath_pow_from_int.
Print Assumptions WgWhy3Math.cmath_pow_from_int_guards_necessary.
Print Assumptions WgWhy3Math.cmath_arctrig_lemmas.
Print Assumptions WgWhy3Math.cmath_arctrig_domain_necessary.
Print Assumptions WgWhy3Math.wg_cmath_guards_sound.
Print Assumptions WgWhy3MemBytes.membytes_value_codec_lemmas.
Print Assumptions WgWhy3MemBytes.membytes_value_codec_std_widths.
Print Assumptions WgWhy3MemBytes.membytes_init_codec_lemma.
Print Assumptions WgWhy3MemBytes.membytes_init_codec_zero_guard.
Print Assumptions WgWhy3MemBytes.bread_bwrite_nbits_eq.
Print Assumptions WgWhy3MemBytes.bread_nbits_bwrite_seq_sep.
Print Assumptions WgWhy3MemBytes.bread_nbits_bwrite_nbits_sep.
Print Assumptions WgWhy3MemBytes.membytes_rw_all_endian.
Print Assumptions WgWhy3MemBytes.membytes_float_admit_inconsistent.
Print Assumptions WgWhy3MemBytes.membytes_float_admit_guarded_consistent.
Print Assumptions WgWhy3MemBytes.membytes_pointers_int_range_inconsistent.
Print Assumptions WgWhy3MemBytes.membytes_pointers_bounded_consistent.
Print Assumptions WgWhy3MemBytes.refusage_fixed_addrof_heap.
Print Assumptions WgWhy3MemBytes.refusage_iterate_prop_step_sound.
Print Assumptions WgWhy3MemBytes.refusage_288_and_chain_divergence.
Print Assumptions WgWhy3MemBytes.refusage_param_fixed_preserves_addrof.
Print Assumptions WgWhy3MemBytes.refusage_param_byaddr_bug_witness.
Print Assumptions WgSigmaLowering.sigma_havoc_frame.
Print Assumptions WgSigmaLowering.sigma_havoc_wf.
Print Assumptions WgSigmaLowering.sigma_havoc_any_call_framed.
Print Assumptions WgSigmaLowering.sigma_writes_spec.
Print Assumptions WgSigmaLowering.sigma_assigned_frame_sound.
Print Assumptions WgSigmaLowering.sigma_merge_sound.
Print Assumptions WgSigmaLowering.sigma_lowering_sound.
Print Assumptions WgSigmaLowering.sigma_lowering_example_valid.
Print Assumptions WgCompilerLogic.vset_is_empty_fixed_spec.
Print Assumptions WgCompilerLogic.vset_sub_range_fixed_spec.
Print Assumptions WgCompilerLogic.vset_map_opp_spec.
Print Assumptions WgCompilerLogic.vset_upstream_bugs_witness.
Print Assumptions WgCompilerLogic.vlist_rewriters_sound.
Print Assumptions WgCompilerLogic.matrix_merge_comm.
Print Assumptions WgCompilerLogic.matrix_offset_bounds_and_injective.
Print Assumptions WgCompilerLogic.logic_semantics_get_set.
Print Assumptions WgCompilerLogic.cvalues_init_value_sound.
Print Assumptions WgCompilerLogic.wg_ptr_subset_fixed_spec.
Print Assumptions WgCompilerLogic.wp_subset_union_bug_witness.
Print Assumptions WgCompilerLogic.wg_ptr_comparable_fixed_spec.
Print Assumptions WgCompilerLogic.wp_pointer_comparable_bug_witness.
Print Assumptions WgCompilerLogic.logic_assigns_seq_frame_sound.
Print Assumptions WgCompilerLogic.memory_context_separation_sound.
Print Assumptions WgCompilerLogic.assigns_completeness_sound.
Print Assumptions WgCompilerLogic.wprte_missing_fixed_spec.
Print Assumptions WgCompilerLogic.wprte_special_float_bug_witness.
Print Assumptions WgCompilerLogic.wpreached_is_pred_fixed_sound.
Print Assumptions WgCompilerLogic.wpreached_por_bug_witness.
Print Assumptions WgCompilerLogic.wpreached_cfg_reach_complete.
Print Assumptions WgCompilerLogic.wpreached_dfs_cycle_bug_witness.
Print Assumptions WgWhy3Import.definitions_trigger_vars_exact.
Print Assumptions WgWhy3Import.driver_fixed_lookup_sound.
Print Assumptions WgWhy3Import.driver_boolean_mismatch_witness.
Print Assumptions WgWhy3Import.why3import_fixed_preserves_ddata.
Print Assumptions WgWhy3Import.why3import_fixed_preserves_range.
Print Assumptions WgWhy3Import.why3import_upstream_bugs_witness.
Print Assumptions WgWhy3Import.why3import_rec_ddata_fixed_unique.
Print Assumptions WgWhy3Import.why3import_rec_ddata_bug_witness.
Print Assumptions WgSequent.subst_wform_eval.
Print Assumptions WgSequent.rw_wform_eval.
Print Assumptions WgTacticalsA.tac_array_sound.
Print Assumptions WgTacticalsA.tac_choice_sound.
Print Assumptions WgTacticalsA.tac_absurd_goal_sound.
Print Assumptions WgTacticalsA.tac_absurd_step_sound.
Print Assumptions WgTacticalsA.tac_contrapose_step_sound.
Print Assumptions WgTacticalsA.tac_compound_goal_sound.
Print Assumptions WgTacticalsA.tac_compound_array2_goal_sound.
Print Assumptions WgTacticalsA.tac_filter_sound.
Print Assumptions WgTacticalsA.tac_instance_goal_sound.
Print Assumptions WgTacticalsA.tac_instance_hyp_sound.
Print Assumptions WgTacticalsA.tac_instance_range_sound.
Print Assumptions WgTacticalsA.tac_unfold_fun_goal_sound.
Print Assumptions WgTacticalsA.tac_unfold_goal_sound.
Print Assumptions WgTacticalsA.tac_unfold_step_sound.
Print Assumptions WgTacticalsA.tac_unfold_multi_sound.
Print Assumptions WgTacticalsB.tac_bitrange_land_leq_sound.
Print Assumptions WgTacticalsB.tac_bitrange_leq_land_sound.
Print Assumptions WgTacticalsB.tac_bitrange_lor_leq_sound.
Print Assumptions WgTacticalsB.tac_bitrange_leq_lor_sound.
Print Assumptions WgTacticalsB.tac_bitwised_sound.
Print Assumptions WgTacticalsB.tac_normal_form_goal_sound.
Print Assumptions WgTacticalsB.tac_normal_form_step_sound.
Print Assumptions WgTacticalsB.tac_range_sound.
Print Assumptions WgTacticalsB.tac_sequence_sound.
Print Assumptions WgTacticalsB.locate_top_step_sound.
Print Assumptions WgTacticalsB.ps_replay_sound.
Print Assumptions WgTacticalsB.ps_replay_zero_pending.
Print Assumptions WgMemFrontier.caveat_context_sep_globals.
Print Assumptions WgMemFrontier.caveat_nullable_sep_core.
Print Assumptions WgMemFrontier.caveat_heap_sep_core.
Print Assumptions WgMemFrontier.check_pairwise_sep_sound.
Print Assumptions WgMemFrontier.caveat_main_sep_fixed_sound.
Print Assumptions WgMemFrontier.dh_malloc_wf.
Print Assumptions WgMemFrontier.dh_malloc_fresh_valid_freeable.
Print Assumptions WgMemFrontier.dh_free_wf_and_liveness.
Print Assumptions WgMemFrontier.dh_double_free_rejected.
Print Assumptions WgMemFrontier.dh_stack_global_not_freeable.
Print Assumptions WgMemFrontier.ranges_merge_covers.
Print Assumptions WgMemFrontier.rmerge_layout_gcd_divides.
Print Assumptions WgMemFrontier.rmerge_layout_nonneg.
Print Assumptions WgMemFrontier.radd_field_range_fixed_wf.
Print Assumptions WgMemFrontier.rflags_join_ub.
Print Assumptions WgMemFrontier.rflags_join_lub.
Print Assumptions WgCfgFrontier.goto_cfg_partial_sound.
Print Assumptions WgCfgFrontier.goto_cycle_terminates.
Print Assumptions WgCfgFrontier.elim_dumb_gotos_sound.
Print Assumptions WgCfgFrontier.is_pred_const_fixed_sound.
Print Assumptions WgCfgFrontier.compute_reachable_fixed_complete.
Print Assumptions WgCfgFrontier.ctor_cfg_init_hyps_sound.
Print Assumptions WgWpSoundness.round_q_to_ieee_exact_spec.
Print Assumptions WgWpSoundness.f64_bits_is_finite_spec.
Print Assumptions WgWpSoundness.q_is_finite_spec.
Print Assumptions WgWpSoundness.probe_frame_preservation.
Print Assumptions WgWpSoundness.probe_vc_vars_fixed_spec.
Print Assumptions WgWpSoundness.void_fun_object_kind_spec.
Print Assumptions WgWpSoundness.q_truncate_fixed_spec.
Print Assumptions WgWpSoundness.range_comb_add_fixed_iff.
Print Assumptions WgWpSoundness.range_comb_sub_fixed_iff.
Print Assumptions WgWpSoundness.pred_protected_nopol_exact.
Print Assumptions WgWpSoundness.call_pred_in_ctx_sound.
Print Assumptions NegativeWitnesses.fixed_caveat_nullable_missing_sep_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_caveat_nullable_missing_sep.
Print Assumptions NegativeWitnesses.fixed_wp_subset_union_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_wp_subset_union.
Print Assumptions NegativeWitnesses.fixed_wp_pointer_comparable_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_wp_pointer_comparable.
Print Assumptions NegativeWitnesses.fixed_tac_bitrange_land_any_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_bitrange_land_any.
Print Assumptions NegativeWitnesses.refute_buggy_tac_bitrange_land_any_neg.
Print Assumptions NegativeWitnesses.fixed_wprte_special_float_status_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_wprte_special_float_status.
Print Assumptions NegativeWitnesses.fixed_refusage_param_byaddr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_refusage_param_byaddr.
Print Assumptions NegativeWitnesses.fixed_why3import_recursive_ddata_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_why3import_recursive_ddata.
Print Assumptions NegativeWitnesses.fixed_driver_boolean_kind_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_driver_boolean_kind.
Print Assumptions NegativeWitnesses.fixed_wp_from_nothing_typed_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_wp_from_nothing_typed.
Print Assumptions NegativeWitnesses.fixed_membytes_float_admit_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_membytes_float_admit.
Print Assumptions NegativeWitnesses.refute_buggy_membytes_addr_pigeonhole.
Print Assumptions NegativeWitnesses.fixed_membytes_addr_pigeonhole_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_tac_bitwised_63bit_mask_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_bitwised_63bit_mask.
Print Assumptions NegativeWitnesses.fixed_vset_is_empty_descr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_vset_is_empty_descr.
Print Assumptions NegativeWitnesses.fixed_wpreached_por_const_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_wpreached_por_const.
Print Assumptions NegativeWitnesses.fixed_region_add_field_range_strict_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_add_field_range_strict.
Print Assumptions NegativeWitnesses.fixed_cfloat_double_rounding_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_double_rounding.
Print Assumptions NegativeWitnesses.fixed_non_finite_const_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_non_finite_const.
Print Assumptions NegativeWitnesses.fixed_probe_drops_frame_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_probe_drops_frame.
Print Assumptions NegativeWitnesses.fixed_void_object_size_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_void_object_size.
Print Assumptions NegativeWitnesses.fixed_floor_ceil_truncate_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_floor_ceil_truncate.
Print Assumptions NegativeWitnesses.fixed_empty_range_add_sub_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_empty_range_add_sub.
Print Assumptions NegativeWitnesses.fixed_dangling_in_predicate_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_dangling_in_predicate.
Print Assumptions WpGapApi.api_encode_decode_uint_spec.
Print Assumptions WpGapApi.api_ptr_comparable_sound.
Print Assumptions WpGapApi.api_bitrange_land_leq_cond_sound.
Print Assumptions WpGapApi.api_bitwised_eq_sound.
Print Assumptions WpGapApi.api_heap_malloc_free_roundtrip_sound.
Print Assumptions WpGapApi.api_region_merge_size_divides.
Print Assumptions WpGapApi.api_q_to_float32_spec.
Print Assumptions WpGapApi.api_q_to_float64_spec.
Print Assumptions WpGapApi.api_f64_bits_is_finite_spec.
Print Assumptions WpGapApi.api_q_is_finite_spec.
Print Assumptions WpGapApi.api_probe_vc_vars_spec.
Print Assumptions WpGapApi.api_void_fun_object_kind_spec.
Print Assumptions WpGapApi.api_q_truncate_spec.
Print Assumptions WpGapApi.api_range_comb_action_spec.
Print Assumptions WpGapApi.api_pred_def_polarity_spec.
Print Assumptions WpGapCompCertBridge.bridge_to_uint32_compcert.
Print Assumptions WpGapCompCertBridge.bridge_to_uint64_compcert.
Print Assumptions WpGapCompCertBridge.bridge_to_sint32_compcert.
Print Assumptions WpGapCompCertBridge.bridge_to_sint64_compcert.
Print Assumptions WpGapCompCertBridge.bridge_decode_le_raw_compcert.
Print Assumptions WpGapCompCertBridge.bridge_encode_uint_bytes_compcert.
Print Assumptions WpGapCompCertBridge.bridge_decode_encode_int32_compcert.
Print Assumptions WpGapCompCertBridge.bridge_decode_encode_int64_compcert.
Print Assumptions WpGapCompCertBridge.bridge_sigma_chunk_load_store_other.
Print Assumptions WpGapCompCertBridge.bridge_ptr_comparable_compcert_valid.
Print Assumptions WpGapCompCertBridge.bridge_bitrange_int32_land.
Print Assumptions WpGapCompCertBridge.bridge_bitrange_int32_lor.
Print Assumptions WpGapCompCertBridge.bridge_bitwised_int32.
Print Assumptions WpGapCompCertBridge.bridge_bitwised_int64.
Print Assumptions WpGapCompCertBridge.bridge_caveat_sep_compcert_store.
Print Assumptions WpGapCompCertBridge.bridge_malloc_compcert_alloc.
Print Assumptions WpGapCompCertBridge.bridge_free_compcert_free.
Print Assumptions WpGapCompCertBridge.bridge_region_gcd_align_divides.
(* AUDIT_END *)

Extraction Language OCaml.
Set Extraction Output Directory ".".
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
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo => "Zarith_shim.z_fmod".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quot => "Zarith_shim.z_quot".
Extract Inlined Constant Z.rem => "Zarith_shim.z_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant Z.lcm => "Zarith_shim.z_lcm".
Extract Inlined Constant Z.pow => "Zarith_shim.z_pow".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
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
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".

Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".

Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2_up => "(fun a -> Zarith_shim.z_shiftr (Zarith_shim.z_succ a) Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Nsucc_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Ndouble => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lxor => "Zarith_shim.z_lxor".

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
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant Init.Nat.eqb => "(=)".
Extract Inlined Constant Init.Nat.leb => "(<=)".
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.min => "(fun a b -> Stdlib.min (Stdlib.max 0 a) (Stdlib.max 0 b))".
Extract Inlined Constant Nat.eqb => "(=)".
Extract Inlined Constant Nat.ltb => "(<)".

(* WP_GAP_CORE: 62 operations (44 verified + 18 _upstream). *)
Extraction "wp_gap_core_rocq.ml"
  api_cabs
  api_pow_int_ok
  api_pow_int
  api_sqrt_lin1_ok
  api_sqrt_lin0_ok
  api_arctrig_domain_ok
  api_encode_uint
  api_decode_uint
  api_encode_sint
  api_decode_sint
  api_encode_init
  api_float_guard
  api_float_guard_upstream
  api_refusage_288_is_heap
  api_refusage_288_is_heap_upstream
  api_refusage_param_byaddr_ok
  api_refusage_param_byaddr_ok_upstream
  api_ptr_subset
  api_ptr_subset_upstream
  api_ptr_comparable
  api_ptr_comparable_upstream
  api_wprte_missing_sf
  api_wprte_missing_sf_upstream
  api_rec_ddata_count
  api_rec_ddata_count_upstream
  api_driver_lookup_bool
  api_driver_lookup_bool_upstream
  api_vset_descr_is_empty
  api_vset_descr_is_empty_upstream
  api_bitrange_land_leq_cond
  api_bitrange_land_leq_cond_upstream
  api_bitwised_mask
  api_bitwised_mask_upstream
  api_bitwised_eq
  api_bitwised_eq_upstream
  api_tac_range_covers
  api_seq_repeat_len
  api_proofscript_pending
  api_caveat_main_sep
  api_caveat_main_sep_upstream
  api_heap_malloc_free_roundtrip
  api_heap_free_region_allowed
  api_region_merge_size
  api_region_add_field_range_strict
  api_region_add_field_range_strict_upstream
  api_wpreached_por_false_is_dead
  api_wpreached_por_false_is_dead_upstream
  api_ctor_retained_globs
  api_q_to_float32
  api_q_to_float32_upstream
  api_q_to_float64
  api_f64_bits_is_finite
  api_q_is_finite
  api_probe_vc_vars
  api_probe_vc_vars_upstream
  api_void_fun_object_kind
  api_allow_var_alloc_sizeof
  api_memvar_fun_uses_mem
  api_q_truncate
  api_q_truncate_upstream
  api_range_comb_action
  api_pred_def_polarity.
