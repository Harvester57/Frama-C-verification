From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From SpecializedPluginsVerified Require
  SpBase SpAorai SpAoraiProof SpInstantiate SpAcslImporter
  SpInoutCallgraph SpLoopAnalysis SpNontermMisc
  NegativeWitnesses SpecializedPluginsApi SpecializedPluginsCompCertBridge.
Import SpecializedPluginsApi.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem/Corollary of SpecializedPlugins_core. *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions SpBase.bmem_copy_in_range.
Print Assumptions SpBase.bmem_copy_outside.
Print Assumptions SpBase.bmem_set_in_range.
Print Assumptions SpBase.bmem_set_outside.
Print Assumptions SpBase.eval_rel_sym.
Print Assumptions SpBase.eval_rel_neg.
Print Assumptions SpBase.b3_not_sound.
Print Assumptions SpBase.b3_and_sound.
Print Assumptions SpBase.b3_or_sound.
Print Assumptions SpBase.eval_expr_noninterference.
Print Assumptions SpBase.dg_reach_contains_roots.
Print Assumptions SpAorai.b3_of_bool_refines.
Print Assumptions SpAorai.b3_and_comm.
Print Assumptions SpAorai.b3_and_assoc.
Print Assumptions SpAorai.b3_or_comm.
Print Assumptions SpAorai.b3_or_assoc.
Print Assumptions SpAorai.b3_not_involutive.
Print Assumptions SpAorai.b3_demorgan_and.
Print Assumptions SpAorai.b3_demorgan_or.
Print Assumptions SpAorai.aorai_swap_rel_equiv.
Print Assumptions SpAorai.aorai_contradict_rel_sound.
Print Assumptions SpAorai.aorai_init_eval_sound.
Print Assumptions SpAorai.aorai_init_eval_crossable_sound.
Print Assumptions SpAorai.aorai_included_range_sound.
Print Assumptions SpAorai.aorai_merge_range_sound_l.
Print Assumptions SpAorai.aorai_merge_range_sound_r.
Print Assumptions SpAorai.aorai_merge_range_sound.
Print Assumptions SpAorai.aorai_compose_range_sound.
Print Assumptions SpAorai.aorai_join_range_sound.
Print Assumptions SpAorai.aorai_exit_loops_sound.
Print Assumptions SpAorai.aorai_exit_loops_complete.
Print Assumptions SpAorai.aorai_post_guard_sound.
Print Assumptions SpAorai.aorai_loop_inv_label_sound.
Print Assumptions SpAorai.aorai_default_trans_sound.
Print Assumptions SpAorai.aorai_parse_sub_left_eval.
Print Assumptions SpAoraiProof.aorai_positive_call_ret_sound.
Print Assumptions SpAoraiProof.aorai_simplify_clauses_sound.
Print Assumptions SpAoraiProof.aorai_simplify_cond_equiv.
Print Assumptions SpAoraiProof.aorai_instrumentation_sound.
Print Assumptions SpAoraiProof.aorai_spec_off_trace_sound.
Print Assumptions SpInstantiate.instantiate_memmove_sound.
Print Assumptions SpInstantiate.instantiate_memcpy_sound.
Print Assumptions SpInstantiate.sp10_memmove_upstream_unsound_witness.
Print Assumptions SpInstantiate.sp10_upstream_post_derives_false_elem.
Print Assumptions SpInstantiate.instantiate_memset_sound.
Print Assumptions SpInstantiate.sp11_memset_upstream_unsound_witnesses.
Print Assumptions SpInstantiate.instantiate_memcmp_sound.
Print Assumptions SpInstantiate.sp12_memcmp_upstream_unsound_witnesses.
Print Assumptions SpInstantiate.instantiate_calloc_sound.
Print Assumptions SpInstantiate.instantiate_alloc_never_allocable_sound.
Print Assumptions SpInstantiate.sp13_calloc_and_allocable_upstream_unsound_witnesses.
Print Assumptions SpInstantiate.instantiate_no_user_hijack_sound.
Print Assumptions SpInstantiate.instantiate_type_guard_total.
Print Assumptions SpInstantiate.sp14_upstream_hijack_and_crash_witnesses.
Print Assumptions SpAcslImporter.acsl_importer_unroll_for_sound.
Print Assumptions SpAcslImporter.sp15_unroll_for_upstream_diverges_witness.
Print Assumptions SpAcslImporter.acsl_importer_scope_sound.
Print Assumptions SpAcslImporter.sp16_scope_upstream_unsound_witnesses.
Print Assumptions SpAcslImporter.acsl_importer_funspec_label_wf.
Print Assumptions SpAcslImporter.acsl_importer_merge_total.
Print Assumptions SpAcslImporter.acsl_importer_include_terminates.
Print Assumptions SpAcslImporter.acsl_importer_no_silent_drop.
Print Assumptions SpAcslImporter.sp17_funspec_include_markup_upstream_witnesses.
Print Assumptions SpInoutCallgraph.inout_nonterm_subcall_sound.
Print Assumptions SpInoutCallgraph.inout_nonterm_subcall_upstream_unsound.
Print Assumptions SpInoutCallgraph.inout_volatile_sound.
Print Assumptions SpInoutCallgraph.inout_add_out_upstream_unsound.
Print Assumptions SpInoutCallgraph.inout_compound_init_sound.
Print Assumptions SpInoutCallgraph.inout_compound_init_upstream_unsound.
Print Assumptions SpInoutCallgraph.inout_derefs_sound.
Print Assumptions SpInoutCallgraph.inout_derefs_upstream_unsound.
Print Assumptions SpInoutCallgraph.inout_asm_sound.
Print Assumptions SpInoutCallgraph.inout_over_inputs_sound.
Print Assumptions SpInoutCallgraph.inout_under_outputs_sound.
Print Assumptions SpInoutCallgraph.dg_reach_iff.
Print Assumptions SpInoutCallgraph.cg_subgraph_sound.
Print Assumptions SpInoutCallgraph.cg_subgraph_upstream_unsound.
Print Assumptions SpInoutCallgraph.cg_service_roots_total.
Print Assumptions SpInoutCallgraph.cg_service_roots_upstream_unsound.
Print Assumptions SpInoutCallgraph.cg_uncalled_leaf_exact.
Print Assumptions SpInoutCallgraph.cg_prune_uncalled_sound.
Print Assumptions SpInoutCallgraph.cg_prune_uncalled_upstream_unsound.
Print Assumptions SpInoutCallgraph.cg_nb_calls_exact.
Print Assumptions SpInoutCallgraph.cg_nb_calls_upstream_unsound.
Print Assumptions SpLoopAnalysis.wrap_int_in_range.
Print Assumptions SpLoopAnalysis.wrap_int_id.
Print Assumptions SpLoopAnalysis.loop_not_cond_exact.
Print Assumptions SpLoopAnalysis.loop_not_cond_upstream_unsound.
Print Assumptions SpLoopAnalysis.loop_store_and_wrap_sound.
Print Assumptions SpLoopAnalysis.loop_store_and_wrap_upstream_unsound.
Print Assumptions SpLoopAnalysis.verified_loop_bound_sound.
Print Assumptions SpLoopAnalysis.verified_loop_bound_diverges_none.
Print Assumptions SpLoopAnalysis.loop_bound_upstream_unsound.
Print Assumptions SpLoopAnalysis.verified_region_terminates.
Print Assumptions SpLoopAnalysis.region_compile_preds_upstream_diverges.
Print Assumptions SpNontermMisc.dg_reach_closed.
Print Assumptions SpNontermMisc.dg_reach_complete.
Print Assumptions SpNontermMisc.dg_reach_sound.
Print Assumptions SpNontermMisc.nonterm_dead_code_monotonic.
Print Assumptions SpNontermMisc.nonterm_sound.
Print Assumptions SpNontermMisc.sp28_witness_goto_and_dead_code.
Print Assumptions SpNontermMisc.sp29_witness_spec_rec_ub_exit.
Print Assumptions SpNontermMisc.volatile_hook_sound.
Print Assumptions SpNontermMisc.sp30_witness_lpath_conflation.
Print Assumptions SpNontermMisc.sp31_witness_init_const_bitfield_stub.
Print Assumptions SpNontermMisc.security_slicing_noninterference.
Print Assumptions SpNontermMisc.security_slicing_secret_disjoint_noninterference.
Print Assumptions SpNontermMisc.security_slicing_top_sound.
Print Assumptions SpNontermMisc.sp32_witness_addr_and_inctrl.
Print Assumptions SpNontermMisc.sp33_witness_pdg_top.
Print Assumptions SpNontermMisc.constant_propagation_sound.
Print Assumptions SpNontermMisc.sp34_witness_volatile_fold.
Print Assumptions SpNontermMisc.sp35_witness_float_prec_and_inf.
Print Assumptions SpNontermMisc.sp36_witness_ub_heap_zst.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_swap_rel.
Print Assumptions NegativeWitnesses.fixed_aorai_swap_rel_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_simplify_clauses.
Print Assumptions NegativeWitnesses.fixed_aorai_simplify_clauses_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_positive_call_ret.
Print Assumptions NegativeWitnesses.fixed_aorai_positive_call_ret_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_init_eval.
Print Assumptions NegativeWitnesses.fixed_aorai_init_eval_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_included_range.
Print Assumptions NegativeWitnesses.fixed_aorai_included_range_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_nested_loop_exit.
Print Assumptions NegativeWitnesses.fixed_aorai_nested_loop_exit_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_post_and_loop_label.
Print Assumptions NegativeWitnesses.fixed_aorai_post_and_loop_label_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_other_and_sub_assoc.
Print Assumptions NegativeWitnesses.fixed_aorai_other_and_sub_assoc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_aorai_spec_off_and_assigns.
Print Assumptions NegativeWitnesses.fixed_aorai_spec_off_and_assigns_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inst_memmove_old.
Print Assumptions NegativeWitnesses.fixed_inst_memmove_old_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inst_memset_align_and_bits.
Print Assumptions NegativeWitnesses.fixed_inst_memset_align_and_bits_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inst_memcmp_pad_float.
Print Assumptions NegativeWitnesses.fixed_inst_memcmp_pad_float_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inst_calloc_and_allocable.
Print Assumptions NegativeWitnesses.fixed_inst_calloc_and_allocable_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inst_user_hijack_and_types.
Print Assumptions NegativeWitnesses.fixed_inst_user_hijack_and_types_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_acsl_unroll_for_continue.
Print Assumptions NegativeWitnesses.fixed_acsl_unroll_for_continue_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_acsl_label_and_tu_scope.
Print Assumptions NegativeWitnesses.fixed_acsl_label_and_tu_scope_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_acsl_funspec_and_include.
Print Assumptions NegativeWitnesses.fixed_acsl_funspec_and_include_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inout_nonterm_subcall.
Print Assumptions NegativeWitnesses.fixed_inout_nonterm_subcall_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inout_compound_init.
Print Assumptions NegativeWitnesses.fixed_inout_compound_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inout_volatile_sure_out.
Print Assumptions NegativeWitnesses.fixed_inout_volatile_sure_out_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inout_derefs_and_asm.
Print Assumptions NegativeWitnesses.fixed_inout_derefs_and_asm_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cg_subgraph_and_roots.
Print Assumptions NegativeWitnesses.fixed_cg_subgraph_and_roots_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cg_pruning_and_nb_calls.
Print Assumptions NegativeWitnesses.fixed_cg_pruning_and_nb_calls_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_loop_not_cond.
Print Assumptions NegativeWitnesses.fixed_loop_not_cond_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_loop_store_and_wraparound.
Print Assumptions NegativeWitnesses.fixed_loop_store_and_wraparound_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_loop_bound_offset_and_dowhile.
Print Assumptions NegativeWitnesses.fixed_loop_bound_offset_and_dowhile_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_loop_region_unreach_hang.
Print Assumptions NegativeWitnesses.fixed_loop_region_unreach_hang_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_nonterm_goto_and_dead_code.
Print Assumptions NegativeWitnesses.fixed_nonterm_goto_and_dead_code_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_nonterm_spec_rec_and_ub.
Print Assumptions NegativeWitnesses.fixed_nonterm_spec_rec_and_ub_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_volatile_lpath_conflation.
Print Assumptions NegativeWitnesses.fixed_volatile_lpath_conflation_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_volatile_init_const_and_stubs.
Print Assumptions NegativeWitnesses.fixed_volatile_init_const_and_stubs_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_sec_addr_and_inctrl.
Print Assumptions NegativeWitnesses.fixed_sec_addr_and_inctrl_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_sec_pdg_top_and_cli.
Print Assumptions NegativeWitnesses.fixed_sec_pdg_top_and_cli_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cp_volatile_fold.
Print Assumptions NegativeWitnesses.fixed_cp_volatile_fold_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cp_float_prec_and_inf.
Print Assumptions NegativeWitnesses.fixed_cp_float_prec_and_inf_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cp_ub_heap_and_zst.
Print Assumptions NegativeWitnesses.fixed_cp_ub_heap_and_zst_satisfies_spec.
Print Assumptions SpecializedPluginsApi.api_aorai_b3_spec.
Print Assumptions SpecializedPluginsApi.api_aorai_guard_spec.
Print Assumptions SpecializedPluginsApi.api_aorai_init_range_loop_spec.
Print Assumptions SpecializedPluginsApi.api_aorai_instrumentation_spec.
Print Assumptions SpecializedPluginsApi.api_instantiate_mem_spec.
Print Assumptions SpecializedPluginsApi.api_instantiate_alloc_guard_spec.
Print Assumptions SpecializedPluginsApi.api_acsl_importer_spec.
Print Assumptions SpecializedPluginsApi.api_inout_spec.
Print Assumptions SpecializedPluginsApi.api_callgraph_spec.
Print Assumptions SpecializedPluginsApi.api_loop_analysis_spec.
Print Assumptions SpecializedPluginsApi.api_nonterm_spec.
Print Assumptions SpecializedPluginsApi.api_volatile_spec.
Print Assumptions SpecializedPluginsApi.api_security_slicing_spec.
Print Assumptions SpecializedPluginsApi.api_constant_propagation_spec.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_aorai_cond_simplify_preserves_eval.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_aorai_trace_preservation.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_mem_store_disjoint_load.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_instantiate_memmove_refinement.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_instantiate_memset_refinement.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_instantiate_memcmp_float_witness.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_inout_noninterference.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_cp_preserves_exec.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_cp_verified_set_preserves_exec.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_nonterm_terminating_no_fp.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_loop_int_wraparound.
Print Assumptions SpecializedPluginsCompCertBridge.compcert_int64_and_byte_wraparound.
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
Extract Inlined Constant Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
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
Extract Inlined Constant Corelib.BinNums.NatDef.N.pos_div_eucl => "Zarith_shim.z_fdiv_rem".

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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(* SPECIALIZED_PLUGINS_CORE: 116 operations (64 verified + 52 _upstream). *)
Extraction "specialized_plugins_core_rocq.ml"
  api_b3_and
  api_b3_or
  api_b3_not
  api_aorai_swap_rel
  api_aorai_contradict_rel
  api_aorai_simplify_clauses
  api_aorai_positive_call_ret
  api_aorai_simplify_cond
  api_aorai_eval_rel_init
  api_aorai_included_range
  api_aorai_merge_range
  api_aorai_join_range
  api_aorai_compose_range
  api_aorai_exit_loops
  api_aorai_post_guard
  api_aorai_loop_inv_label
  api_aorai_mk_loop_inv_eq
  api_aorai_default_trans
  api_aorai_parse_sub_left
  api_aorai_sync_step
  api_inst_memmove_post
  api_inst_memset_aligned
  api_inst_memset_assigns_bytes
  api_inst_memset_byte_val
  api_inst_memcmp_iff
  api_inst_calloc_count
  api_inst_never_allocable
  api_inst_can_specialize
  api_acsl_unroll_for
  api_acsl_resolve_var
  api_acsl_merge_funspec
  api_acsl_resolve_includes
  api_acsl_resolve_markup
  api_inout_nonterm_subcall
  api_inout_compound_init
  api_inout_add_read
  api_inout_add_out
  api_inout_derefs
  api_inout_asm
  api_inout_asm_raw_inputs
  api_inout_eval
  api_cg_subgraph
  api_cg_service_roots
  api_cg_is_uncalled_leaf
  api_cg_prune_uncalled
  api_cg_nb_calls
  api_loop_not_cond
  api_loop_store_transfer
  api_loop_no_wrap_check
  api_loop_bound_compute
  api_region_compile_preds
  api_region_compile_fuel
  api_nonterm_analyze
  api_nonterm_call_status
  api_vol_match_lpath
  api_vol_rewrite_instr
  api_sec_slice_bwd
  api_sec_slice_fwd
  api_sec_handle_top
  api_cp_fold_expr
  api_cp_format_float
  api_cp_parse_float
  api_cp_guard_fold
  api_cp_fold_verified
  api_aorai_swap_rel_upstream
  api_aorai_contradict_rel_upstream
  api_aorai_simplify_clauses_upstream
  api_aorai_positive_call_ret_upstream
  api_aorai_eval_rel_init_upstream
  api_aorai_included_range_upstream
  api_aorai_join_range_upstream
  api_aorai_exit_loops_upstream
  api_aorai_post_guard_upstream
  api_aorai_loop_inv_label_upstream
  api_aorai_mk_loop_inv_eq_upstream
  api_aorai_default_trans_upstream
  api_aorai_parse_sub_right_upstream
  api_aorai_sync_step_upstream
  api_inst_memmove_post_upstream
  api_inst_memset_aligned_upstream
  api_inst_memset_byte_val_upstream
  api_inst_memcmp_iff_upstream
  api_inst_calloc_count_upstream
  api_inst_never_allocable_upstream
  api_inst_can_specialize_upstream
  api_acsl_unroll_for_upstream
  api_acsl_resolve_var_upstream
  api_acsl_merge_funspec_upstream
  api_acsl_resolve_includes_upstream
  api_acsl_resolve_markup_upstream
  api_inout_nonterm_subcall_upstream
  api_inout_compound_init_upstream
  api_inout_add_out_upstream
  api_inout_derefs_upstream
  api_inout_asm_upstream
  api_inout_asm_raw_inputs_upstream
  api_cg_subgraph_upstream
  api_cg_service_roots_upstream
  api_cg_is_uncalled_leaf_upstream
  api_cg_prune_uncalled_upstream
  api_cg_nb_calls_upstream
  api_loop_not_cond_upstream
  api_loop_store_transfer_upstream
  api_loop_no_wrap_check_upstream
  api_loop_bound_compute_upstream
  api_region_compile_preds_upstream
  api_region_step_upstream
  api_nonterm_analyze_upstream
  api_nonterm_call_status_upstream
  api_vol_match_lpath_upstream
  api_vol_rewrite_instr_upstream
  api_sec_slice_upstream
  api_sec_handle_top_upstream
  api_cp_fold_expr_upstream
  api_cp_format_float_upstream
  api_cp_guard_fold_upstream.
