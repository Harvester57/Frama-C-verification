From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
Set Printing Width 1000.
From CilClightBridge Require
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit CilClightPostInc
  CilClightNormalize CilClightValidator ValidatorTierASoundness ValidatorSoundness
  ValidatorTierBSoundness
  MultiTuIdExtern MultiTuLink CilClightExprNorm CilClightStmtNorm
  CilClightTierBNorm CilClightNestedSc CilClightPreInc CilClightTierBPolish
  CilClightTierBPolish2
  CilClightTierCExpr ValidatorTierCExprSound
  CilClightTierCCfgInit ValidatorTierCCfgInitSound CilClightTierC2 CilClightTierC3 CilClightTierC4 CilClightTierC5 CilClightTierC6 CilClightTierC7 CilClightTierC
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain CertifiedEvaFloatCast
  CertifiedEvaBinopSound CertifiedEvaShiftSound CertifiedEvaExprSound
  CertifiedEvaMemSound CertifiedEvaAllocSound CertifiedEvaChecker CertifiedEvaFlowChecker
  CertifiedEvaRelState CertifiedEvaRelTransfer CertifiedEvaRelTransferSound
  CertifiedEvaListPool CertifiedEvaListTransfer CertifiedEvaListSound
  CertifiedEvaListLoadSound CertifiedEvaListStoreSound CertifiedEvaListStoreMain
  CertifiedEvaRelChecker CertifiedEvaRelCheckerSound CertifiedEvaAllocWitness
  CertifiedEvaLower CertifiedEvaLowerExprSound
  CertifiedEvaLowerWitnesses CertifiedEvaLowerStmtSound
  NegativeWitnesses NegativeWitnessesTierC CilClightBridgeApi.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of CilClightBridge_core (343 theorems).
    CilBridgeTypes (19), MachdepLockstep (25), ClightEmbedding (6),
    CilClightShortCircuit (2), CilClightPostInc (1), CilClightNormalize (8),
    CilClightValidator (15), ValidatorTierASoundness (21),
    ValidatorSoundness (10), MultiTuIdExtern (11), MultiTuLink (9),
    CilClightExprNorm (12), CilClightStmtNorm (14),
    CertifiedEvaFloat (22), CertifiedEvaDomain (2),
    CertifiedEvaFloatCast (2), CertifiedEvaBinopSound (4),
    CertifiedEvaShiftSound (3), CertifiedEvaExprSound (1),
    CertifiedEvaMemSound (3), CertifiedEvaChecker (8),
    CertifiedEvaFlowChecker (3), CertifiedEvaRelState (2),
    CertifiedEvaRelTransfer (3), CertifiedEvaRelTransferSound (4),
    CertifiedEvaListSound (4), CertifiedEvaListLoadSound (2),
    CertifiedEvaListStoreSound (1), CertifiedEvaListStoreMain (1),
    CertifiedEvaRelCheckerSound (3), CertifiedEvaAllocWitness (2),
    CertifiedEvaLower (25), CertifiedEvaLowerExprSound (6),
    CertifiedEvaLowerWitnesses (15), CertifiedEvaLowerStmtSound (5),
    NegativeWitnesses (56), CilClightBridgeApi (15). *)
(** ========================================================================= *)

(* CilBridgeTypes (19 theorems) *)
Print Assumptions CilBridgeTypes.bsignedness_eqb_eq.
Print Assumptions CilBridgeTypes.bintsize_eqb_eq.
Print Assumptions CilBridgeTypes.bfloatsize_eqb_eq.
Print Assumptions CilBridgeTypes.bunop_eqb_eq.
Print Assumptions CilBridgeTypes.bbinop_eqb_eq.
Print Assumptions CilBridgeTypes.init_datum_eqb_eq.
Print Assumptions CilBridgeTypes.init_list_eqb_eq.
Print Assumptions CilBridgeTypes.btype_eqb_eq.
Print Assumptions CilBridgeTypes.btype_list_eqb_eq.
Print Assumptions CilBridgeTypes.cil_machdep_eqb_eq.
Print Assumptions CilBridgeTypes.compcert_target_cfg_eqb_eq.
Print Assumptions CilBridgeTypes.init_datum_size_nonneg.
Print Assumptions CilBridgeTypes.init_list_size_nonneg.
Print Assumptions CilBridgeTypes.init_list_size_app.
Print Assumptions CilBridgeTypes.strlit_bytes_of_init_map.
Print Assumptions CilBridgeTypes.strlit_bytes_of_init_inv.
Print Assumptions CilBridgeTypes.last_byte_is_zero_spec.
Print Assumptions CilBridgeTypes.z_list_eqb_eq.
Print Assumptions CilBridgeTypes.strlit_desc_eqb_eq.
Print Assumptions CilBridgeTypes.wstrlit_words_of_init_map.
Print Assumptions CilBridgeTypes.wstrlit_words_of_init_inv.

(* MachdepLockstep (25 theorems) *)
Print Assumptions MachdepLockstep.check_machdep_x86_64_ok.
Print Assumptions MachdepLockstep.check_machdep_char_signed_agree.
Print Assumptions MachdepLockstep.check_machdep_ikind_signedness_agree.
Print Assumptions MachdepLockstep.check_composite_env_sizeof_agree.
Print Assumptions MachdepLockstep.check_composite_env_alignof_agree.
Print Assumptions MachdepLockstep.check_composite_env_field_offset_agree.
Print Assumptions MachdepLockstep.check_machdep_rejects_unsigned_char.
Print Assumptions MachdepLockstep.check_machdep_rejects_32bit.
Print Assumptions MachdepLockstep.check_composite_rejects_packed.
Print Assumptions MachdepLockstep.check_composite_rejects_bitfield.
Print Assumptions MachdepLockstep.check_composite_env_complete_no_extra.
Print Assumptions MachdepLockstep.check_composite_env_list_rejects_extra_right.
Print Assumptions MachdepLockstep.check_machdep_aarch64_ok.
Print Assumptions MachdepLockstep.check_machdep_riscv64_ok.
Print Assumptions MachdepLockstep.check_machdep_aarch64_char_unsigned_agree.
Print Assumptions MachdepLockstep.check_machdep_riscv64_char_unsigned_agree.
Print Assumptions MachdepLockstep.check_machdep_aarch64_ikind_signedness_agree.
Print Assumptions MachdepLockstep.check_machdep_riscv64_ikind_signedness_agree.
Print Assumptions MachdepLockstep.check_composite_env_sizeof_agree_aarch64.
Print Assumptions MachdepLockstep.check_composite_env_alignof_agree_aarch64.
Print Assumptions MachdepLockstep.check_composite_env_sizeof_agree_riscv64.
Print Assumptions MachdepLockstep.check_composite_env_alignof_agree_riscv64.
Print Assumptions MachdepLockstep.check_machdep_aarch64_rejects_signed_char.
Print Assumptions MachdepLockstep.check_machdep_riscv64_rejects_signed_char.
Print Assumptions MachdepLockstep.check_machdep_rejects_big_endian.

(* CilClightShortCircuit (2 theorems) *)
Print Assumptions CilClightShortCircuit.norm_sc_pass_sound.
Print Assumptions CilClightShortCircuit.norm_shortcircuit_clight_sound.

(* CilClightPostInc (1 theorem) *)
Print Assumptions CilClightPostInc.norm_postinc_clight_sound.

(* CilClightNormalize (8 theorems) *)
Print Assumptions CilClightNormalize.norm_reassoc_cil_sound.
Print Assumptions CilClightNormalize.norm_reassoc_clight_sound.
Print Assumptions CilClightNormalize.norm_strip_trailing_void_return_sound.
Print Assumptions CilClightNormalize.norm_inline_retres_cil_sound.
Print Assumptions CilClightNormalize.norm_flip_neg_break_clight_sound.
Print Assumptions CilClightNormalize.norm_loops_clight_sound.
Print Assumptions CilClightNormalize.norm_clight_body_sound.
Print Assumptions CilClightNormalize.norm_cil_body_sound.

(* CilClightValidator (15 theorems) *)
Print Assumptions CilClightValidator.validate_type_eq.
Print Assumptions CilClightValidator.validate_cast_type_eq.
Print Assumptions CilClightValidator.validate_type_refl.
Print Assumptions CilClightValidator.validate_expr_typeof.
Print Assumptions CilClightValidator.tm_match_spec.
Print Assumptions CilClightValidator.check_init_datum_wf_true.
Print Assumptions CilClightValidator.validate_init_datum_eq.
Print Assumptions CilClightValidator.validate_init_list_eq.
Print Assumptions CilClightValidator.validate_global_eq.
Print Assumptions CilClightValidator.validate_global_checked_eq.
Print Assumptions CilClightValidator.validate_extern_array_decl_eq.
Print Assumptions CilClightValidator.validate_union_global_eq.
Print Assumptions CilClightValidator.validate_strlit_global_eq.
Print Assumptions CilClightValidator.validate_strlit_eq.
Print Assumptions CilClightValidator.validate_var_list_eq.
Print Assumptions CilClightValidator.validate_wstrlit_global_eq.
Print Assumptions CilClightValidator.validate_indirect_call_sig_eq.

(* ClightEmbedding (6 theorems) *)
Print Assumptions ClightEmbedding.to_clight_expr_typeof.
Print Assumptions ClightEmbedding.cil_to_clight_expr_typeof.
Print Assumptions ClightEmbedding.ptr_max_unsigned_compcert.
Print Assumptions ClightEmbedding.to_init_data_size_agree.
Print Assumptions ClightEmbedding.to_init_data_list_size_agree.
Print Assumptions ClightEmbedding.to_globvar_extern_array.

(* ValidatorTierASoundness (21 theorems) *)
Print Assumptions ValidatorTierASoundness.validate_strlit_global_sound.
Print Assumptions ValidatorTierASoundness.validate_strlit_sound.
Print Assumptions ValidatorTierASoundness.validate_strlit_expr_eval_sound.
Print Assumptions ValidatorTierASoundness.validate_strlit_implies_global_checked.
Print Assumptions ValidatorTierASoundness.validate_strlit_rejects_non_readonly.
Print Assumptions ValidatorTierASoundness.validate_strlit_rejects_wide.
Print Assumptions ValidatorTierASoundness.validate_strlit_rejects_missing_nul.
Print Assumptions ValidatorTierASoundness.validate_strlit_rejects_payload_mismatch.
Print Assumptions ValidatorTierASoundness.validate_strlit_global_rejects_length_mismatch.
Print Assumptions ValidatorTierASoundness.validate_init_datum_addrof_sound.
Print Assumptions ValidatorTierASoundness.validate_init_datum_rejects_neg_offset.
Print Assumptions ValidatorTierASoundness.validate_init_datum_rejects_oob_offset.
Print Assumptions ValidatorTierASoundness.validate_init_datum_rejects_offset_mismatch.
Print Assumptions ValidatorTierASoundness.validate_extern_array_decl_sound.
Print Assumptions ValidatorTierASoundness.validate_global_checked_rejects_incomplete_array_with_init.
Print Assumptions ValidatorTierASoundness.validate_var_list_rejects_incomplete_array.
Print Assumptions ValidatorTierASoundness.validate_composites_complete_rejects_incomplete_array_field.
Print Assumptions ValidatorTierASoundness.validate_global_checked_alloc_sound_lp64.
Print Assumptions ValidatorTierASoundness.validate_union_global_sound.
Print Assumptions ValidatorTierASoundness.validate_union_global_rejects_wrong_size.
Print Assumptions ValidatorTierASoundness.validate_union_global_rejects_padding_or_value_mismatch.

(* ValidatorSoundness (10 theorems) *)
Print Assumptions ValidatorSoundness.validate_expr_eval_sound.
Print Assumptions ValidatorSoundness.validate_lval_eval_sound.
Print Assumptions ValidatorSoundness.validate_simpl_expr_assign_sound.
Print Assumptions ValidatorSoundness.validate_simpl_expr_return_sound.
Print Assumptions ValidatorSoundness.validate_stmt_core_sound.
Print Assumptions ValidatorSoundness.validate_function_body_sound.
Print Assumptions ValidatorSoundness.c99_binop_i32s_defined.
Print Assumptions ValidatorSoundness.c99_binop_i32u_defined.
Print Assumptions ValidatorSoundness.c99_expr_ub_free_sound.
Print Assumptions ValidatorSoundness.full_stack_ub_freedom_handoff.

(* ValidatorTierBSoundness (23 theorems) *)
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_sound.
Print Assumptions ValidatorTierBSoundness.validate_call_target_eval_sound.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_exec_sound.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_rejects_volatile_l.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_rejects_volatile_r.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_rejects_arity_mismatch.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_rejects_param_mismatch.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_rejects_return_mismatch.
Print Assumptions ValidatorTierBSoundness.validate_indirect_call_sig_rejects_non_function.
Print Assumptions ValidatorTierBSoundness.validate_struct_pass_param_sound.
Print Assumptions ValidatorTierBSoundness.validate_struct_pass_param_rejects_volatile.
Print Assumptions ValidatorTierBSoundness.validate_struct_pass_param_rejects_layout_swap.
Print Assumptions ValidatorTierBSoundness.validate_struct_return_assign_sound.
Print Assumptions ValidatorTierBSoundness.validate_sret_call_target_classify_sound.
Print Assumptions ValidatorTierBSoundness.validate_struct_return_lowering_rejects_missing_res.
Print Assumptions ValidatorTierBSoundness.validate_struct_return_lowering_rejects_nonvoid_clight.
Print Assumptions ValidatorTierBSoundness.validate_wstrlit_global_sound.
Print Assumptions ValidatorTierBSoundness.validate_wstrlit_global_rejects_non_readonly.
Print Assumptions ValidatorTierBSoundness.validate_wstrlit_global_rejects_volatile.
Print Assumptions ValidatorTierBSoundness.find_label_seq_skip_equiv.
Print Assumptions ValidatorTierBSoundness.check_labels_ok_sound.
Print Assumptions ValidatorTierBSoundness.check_labels_ok_rejects_undeclared_goto.
Print Assumptions ValidatorTierBSoundness.validate_fam_struct_complete_sound.

(* CilClightTierBNorm (6 theorems) *)
Print Assumptions CilClightTierBNorm.norm_expr_tierb_clight_sound.
Print Assumptions CilClightTierBNorm.norm_expr_tierb_cil_sound.
Print Assumptions CilClightTierBNorm.norm_stmt_tierb_expr_clight_sound.
Print Assumptions CilClightTierBNorm.norm_stmt_tierb_expr_cil_sound.
Print Assumptions CilClightTierBNorm.norm_voidptr_call_cil_sound.
Print Assumptions CilClightTierBNorm.norm_strip_trailing_void_return_clight_sound.

(* CilClightNestedSc (1 theorem) *)
Print Assumptions CilClightNestedSc.norm_nested_sc_clight_sound.

(* CilClightPreInc (5 theorems) *)
Print Assumptions CilClightPreInc.norm_preinc_clight_sound.
Print Assumptions CilClightPreInc.norm_cil_expr_tierb_sound.
Print Assumptions CilClightPreInc.norm_clight_expr_tierb_sound.
Print Assumptions CilClightPreInc.norm_cil_function_tierb_sound.
Print Assumptions CilClightPreInc.norm_clight_function_tierb_sound.

(* CilClightTierBPolish (6 theorems) *)
Print Assumptions CilClightTierBPolish.norm_tierb_if_fold_clight_sound.
Print Assumptions CilClightTierBPolish.norm_tierb_const_if_clight_sound.
Print Assumptions CilClightTierBPolish.norm_bool_if_cil_sound.
Print Assumptions CilClightTierBPolish.norm_tierb_cil_polish_sound.
Print Assumptions CilClightTierBPolish.norm_cil_function_tierb2_sound.
Print Assumptions CilClightTierBPolish.norm_clight_function_tierb2_sound.

(* CilClightTierBPolish2 (5 theorems) *)
Print Assumptions CilClightTierBPolish2.norm_const_if_cil_sound.
Print Assumptions CilClightTierBPolish2.norm_ptr_add_clight_stmt_sound.
Print Assumptions CilClightTierBPolish2.norm_bool_if_clight_sound.
Print Assumptions CilClightTierBPolish2.norm_cil_function_tierb3_sound.
Print Assumptions CilClightTierBPolish2.norm_clight_function_tierb3_sound.

(* ValidatorTierCExprSound (7 theorems) *)
Print Assumptions ValidatorTierCExprSound.norm_tierc_stmt_expr_cil_sound.
Print Assumptions ValidatorTierCExprSound.norm_tierc_stmt_expr_clight_sound.
Print Assumptions ValidatorTierCExprSound.guardrail_vol_mem_lval_preserved.
Print Assumptions ValidatorTierCExprSound.guardrail_vload_vstore_ty_preserved.
Print Assumptions ValidatorTierCExprSound.guardrail_nonbool_assign_ne0_preserved.
Print Assumptions ValidatorTierCExprSound.guardrail_narrow_neg_signedness_distinct.
Print Assumptions ValidatorTierCExprSound.guardrail_float_zero_and_1ulp_distinct.

(* CilClightTierCCfgInit (27 theorems) *)
Print Assumptions CilClightTierCCfgInit.btype_compat_arr_decay_rejects_volatile_arr.
Print Assumptions CilClightTierCCfgInit.btype_compat_arr_decay_rejects_volatile_ptr.
Print Assumptions CilClightTierCCfgInit.btype_compat_arr_decay_rejects_elem_mismatch.
Print Assumptions CilClightTierCCfgInit.btype_compat_arr_decay_rejects_reverse.
Print Assumptions CilClightTierCCfgInit.norm_tierc_clight_set_inline_refuses_deref.
Print Assumptions CilClightTierCCfgInit.norm_tierc_clight_set_inline_refuses_aliased_var.
Print Assumptions CilClightTierCCfgInit.norm_tierc_clight_set_inline_refuses_written_temp.
Print Assumptions CilClightTierCCfgInit.norm_tierc_clight_set_inline_refuses_live_in_rest.
Print Assumptions CilClightTierCCfgInit.norm_tierc_cil_switch_retres_refuses_no_default.
Print Assumptions CilClightTierCCfgInit.norm_tierc_cil_switch_retres_refuses_fallthrough.
Print Assumptions CilClightTierCCfgInit.norm_tierc_cil_switch_retres_refuses_extra_break.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_after_inf_loop_cil_keeps_break_loop.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_after_inf_loop_clight_keeps_break_loop.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_after_inf_loop_clight_keeps_labeled_dead.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_total_if_refuses_deref.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_total_if_refuses_field.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_total_if_refuses_div_mod_shift.
Print Assumptions CilClightTierCCfgInit.norm_tierc_dead_total_if_refuses_call.
Print Assumptions CilClightTierCCfgInit.norm_tierc_safe_const_if_cil_keeps_deref.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_cil_only_static_rejects_main.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_cil_only_static_rejects_public.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_cil_only_static_rejects_called.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_cil_only_static_rejects_addrof.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_cil_only_static_rejects_global_init_addrof.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_clight_only_static_rejects_main.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_clight_only_static_rejects_public.
Print Assumptions CilClightTierCCfgInit.validate_unreferenced_clight_only_static_rejects_called.

(* ValidatorTierCCfgInitSound (4 theorems) *)
Print Assumptions ValidatorTierCCfgInitSound.validate_unreferenced_cil_only_static_sound.
Print Assumptions ValidatorTierCCfgInitSound.validate_unreferenced_clight_only_static_sound.
Print Assumptions ValidatorTierCCfgInitSound.norm_tierc_cfg_cil_sound.
Print Assumptions ValidatorTierCCfgInitSound.norm_tierc_cfg_clight_sound.

(* CilClightTierC (6 theorems) *)
Print Assumptions CilClightTierC.norm_cil_expr_tierc_sound.
Print Assumptions CilClightTierC.norm_clight_expr_tierc_sound.
Print Assumptions CilClightTierC.validate_function_tierc_uncond_sound.
Print Assumptions CilClightTierC.validate_function_tierc_sound.
Print Assumptions CilClightTierC.validate_program_tierc_sound.
Print Assumptions CilClightTierC.validate_program_tierc_rejects_extra_clight_fn.

(* MultiTuIdExtern (11 theorems) *)
Print Assumptions MultiTuIdExtern.name_eqb_eq.
Print Assumptions MultiTuIdExtern.check_id_bijection_injective.
Print Assumptions MultiTuIdExtern.check_id_bijection_functional.
Print Assumptions MultiTuIdExtern.check_tu_id_agreement_sound.
Print Assumptions MultiTuIdExtern.check_tu_ids_covered_sound.
Print Assumptions MultiTuIdExtern.validate_extern_spec_table_sound.
Print Assumptions MultiTuIdExtern.extern_effect_class_eqb_eq.
Print Assumptions MultiTuIdExtern.stage48_catalogue_wf.
Print Assumptions MultiTuIdExtern.stage48_catalogue_names_unique.
Print Assumptions MultiTuIdExtern.stage48_catalogue_rejects_variadic_and_unsafe.
Print Assumptions MultiTuIdExtern.validate_extern_spec_table_audited_sound.

(* MultiTuLink (9 theorems) *)
Print Assumptions MultiTuLink.sym_sig_eqb_eq.
Print Assumptions MultiTuLink.validate_multi_tu_checks_each_tu.
Print Assumptions MultiTuLink.validate_multi_tu_no_dup_exports.
Print Assumptions MultiTuLink.sym_sig_import_matches_export_spec.
Print Assumptions MultiTuLink.validate_multi_tu_resolves_imports.
Print Assumptions MultiTuLink.validate_multi_tu_compcert_link_list_sound.
Print Assumptions MultiTuLink.validate_multi_tu_whole_program_ub_freedom.
Print Assumptions MultiTuLink.validate_multi_tu_checked_sound.
Print Assumptions MultiTuLink.sym_sig_import_matches_extern_incomplete_array.

(* CilClightExprNorm (12 theorems) *)
Print Assumptions CilClightExprNorm.float_neg_of_bits_xor.
Print Assumptions CilClightExprNorm.float32_neg_of_bits_xor.
Print Assumptions CilClightExprNorm.float_of_bits_z_to_f64.
Print Assumptions CilClightExprNorm.float32_of_bits_z_to_f32.
Print Assumptions CilClightExprNorm.sem_cast_idempotent_scalar.
Print Assumptions CilClightExprNorm.norm_expr_clight_sound.
Print Assumptions CilClightExprNorm.norm_expr_cil_sound.
Print Assumptions CilClightExprNorm.norm_expr_clight_stmt_sound.
Print Assumptions CilClightExprNorm.norm_expr_cil_stmt_sound.
Print Assumptions CilClightExprNorm.norm_cil_function_expr_sound.
Print Assumptions CilClightExprNorm.norm_clight_function_expr_sound.
Print Assumptions CilClightExprNorm.bridge_17_const_cast_preserved.

(* CilClightStmtNorm (14 theorems) *)
Print Assumptions CilClightStmtNorm.norm_expr_w26_clight_sound.
Print Assumptions CilClightStmtNorm.norm_expr_w26_cil_sound.
Print Assumptions CilClightStmtNorm.norm_stmt_expr_w26_clight_sound.
Print Assumptions CilClightStmtNorm.norm_stmt_expr_w26_cil_sound.
Print Assumptions CilClightStmtNorm.norm_dead_after_exit_cil_sound.
Print Assumptions CilClightStmtNorm.norm_dead_after_exit_clight_sound.
Print Assumptions CilClightStmtNorm.norm_forced_id_cast_clight_sound.
Print Assumptions CilClightStmtNorm.norm_chained_assign_clight_sound.
Print Assumptions CilClightStmtNorm.norm_chained_assign_cil_sound.
Print Assumptions CilClightStmtNorm.norm_store_load_const_cil_sound.
Print Assumptions CilClightStmtNorm.norm_dead_unused_temp_cil_sound.
Print Assumptions CilClightStmtNorm.norm_cil_function_stmt_sound.
Print Assumptions CilClightStmtNorm.norm_clight_function_stmt_sound.
Print Assumptions CilClightStmtNorm.bridge_17_const_cast_preserved_w26.

(* CertifiedEvaFloat (22 theorems) *)
Print Assumptions CertifiedEvaFloat.f64_fin_binop_sound.
Print Assumptions CertifiedEvaFloat.f32_fin_binop_sound.
Print Assumptions CertifiedEvaFloat.f64_fin_to_int_sound.
Print Assumptions CertifiedEvaFloat.f64_fin_to_intu_sound.
Print Assumptions CertifiedEvaFloat.f64_fin_to_long_sound.
Print Assumptions CertifiedEvaFloat.f64_fin_to_longu_sound.
Print Assumptions CertifiedEvaFloat.f32_fin_to_int_sound.
Print Assumptions CertifiedEvaFloat.f32_fin_to_intu_sound.
Print Assumptions CertifiedEvaFloat.f32_fin_to_long_sound.
Print Assumptions CertifiedEvaFloat.f32_fin_to_longu_sound.
Print Assumptions CertifiedEvaFloat.bofz_f64_fin_sound.
Print Assumptions CertifiedEvaFloat.bofz_f32_fin_sound.
Print Assumptions CertifiedEvaFloat.f32_to_f64_fin_sound.
Print Assumptions CertifiedEvaFloat.f64_to_f32_fin_sound.
Print Assumptions CertifiedEvaFloat.f64_bits_to_fin_bounds_sound.
Print Assumptions CertifiedEvaFloat.f32_bits_to_fin_bounds_sound.
Print Assumptions CertifiedEvaFloat.f64_fin_cmp_refine_sound.
Print Assumptions CertifiedEvaFloat.f32_fin_cmp_refine_sound.
Print Assumptions CertifiedEvaFloat.f64_fin_cmp_false_neg.
Print Assumptions CertifiedEvaFloat.f32_fin_cmp_false_neg.
Print Assumptions CertifiedEvaFloat.f64_fin_cmp_swap.
Print Assumptions CertifiedEvaFloat.f32_fin_cmp_swap.

(* CertifiedEvaDomain (2 theorems) *)
Print Assumptions CertifiedEvaDomain.av_le_sound.
Print Assumptions CertifiedEvaDomain.ae_le_sound.

(* CertifiedEvaFloatCast (2 theorems) *)
Print Assumptions CertifiedEvaFloatCast.abs_eval_cast_f64_fin_sound.
Print Assumptions CertifiedEvaFloatCast.abs_eval_cast_f32_fin_sound.

(* CertifiedEvaBinopSound (4 theorems) *)
Print Assumptions CertifiedEvaBinopSound.abs_eval_binop_i32s_sound.
Print Assumptions CertifiedEvaBinopSound.abs_eval_binop_i64s_sound.
Print Assumptions CertifiedEvaBinopSound.abs_eval_binop_u64_sound.
Print Assumptions CertifiedEvaBinopSound.abs_eval_cast_sound.

(* CertifiedEvaShiftSound (3 theorems) *)
Print Assumptions CertifiedEvaShiftSound.abs_eval_shift_sound.
Print Assumptions CertifiedEvaShiftSound.sem_binarith_reduce_homog.
Print Assumptions CertifiedEvaShiftSound.abs_eval_int_binop_sound.

(* CertifiedEvaExprSound (1 theorem) *)
Print Assumptions CertifiedEvaExprSound.abs_eval_expr_sound.

(* CertifiedEvaMemSound (3 theorems) *)
Print Assumptions CertifiedEvaMemSound.abs_load_valid_access.
Print Assumptions CertifiedEvaMemSound.abs_store_valid_access.
Print Assumptions CertifiedEvaMemSound.abs_store_preserves_slots.

(* CertifiedEvaChecker (8 theorems) *)
Print Assumptions CertifiedEvaChecker.abs_set_step_sound.
Print Assumptions CertifiedEvaChecker.check_cfg_fixpoint_ext_inductive.
Print Assumptions CertifiedEvaChecker.check_cfg_fixpoint_inductive.
Print Assumptions CertifiedEvaChecker.check_cfg_fixpoint_no_bounds_alarm.
Print Assumptions CertifiedEvaChecker.check_cfg_fixpoint_load_safe.
Print Assumptions CertifiedEvaChecker.check_cfg_fixpoint_store_safe.
Print Assumptions CertifiedEvaChecker.check_cfg_fixpoint_switch_safe.
Print Assumptions CertifiedEvaChecker.check_cfg_module_sound.

(* CertifiedEvaFlowChecker (3 theorems) *)
Print Assumptions CertifiedEvaFlowChecker.check_cfg_fixpoint_flow_inductive.
Print Assumptions CertifiedEvaFlowChecker.check_cfg_fixpoint_flow_sound.
Print Assumptions CertifiedEvaFlowChecker.check_cfg_module_flow_sound.

(* CertifiedEvaRelState (2 theorems) *)
Print Assumptions CertifiedEvaRelState.rel_ptr_expr_aligned_valid_access.
Print Assumptions CertifiedEvaRelState.rel_eval_expr_sound.

(* CertifiedEvaRelTransfer (3 theorems) *)
Print Assumptions CertifiedEvaRelTransfer.ptr_rel_entailed_sound.
Print Assumptions CertifiedEvaRelTransfer.rel_bundle_le_sound.
Print Assumptions CertifiedEvaRelTransfer.rel_transfer_branch_cmp_sound.

(* CertifiedEvaRelTransferSound (4 theorems) *)
Print Assumptions CertifiedEvaRelTransferSound.rel_transfer_set_sound.
Print Assumptions CertifiedEvaRelTransferSound.rel_transfer_load_sound.
Print Assumptions CertifiedEvaRelTransferSound.rel_transfer_store_sound.
Print Assumptions CertifiedEvaRelTransferSound.rel_transfer_alloc_sound.

(* CertifiedEvaListSound (4 theorems) *)
Print Assumptions CertifiedEvaListSound.dlist_ptr_valid_access_sound.
Print Assumptions CertifiedEvaListSound.dlist_load_u32_bounds_sound.
Print Assumptions CertifiedEvaListSound.dlist_state_le_sound.
Print Assumptions CertifiedEvaListSound.dlist_transfer_set_sound.

(* CertifiedEvaListLoadSound (2 theorems) *)
Print Assumptions CertifiedEvaListLoadSound.dlist_transfer_load_sound.
Print Assumptions CertifiedEvaListLoadSound.dlist_transfer_branch_cmp_sound.

(* CertifiedEvaListStoreSound (1 theorem) *)
Print Assumptions CertifiedEvaListStoreSound.dlist_transfer_alloc_sound.

(* CertifiedEvaListStoreMain (1 theorem) *)
Print Assumptions CertifiedEvaListStoreMain.dlist_transfer_store_sound.

(* CertifiedEvaRelCheckerSound (3 theorems) *)
Print Assumptions CertifiedEvaRelCheckerSound.check_cfg_fixpoint_rel_inductive.
Print Assumptions CertifiedEvaRelCheckerSound.check_cfg_fixpoint_rel_sound.
Print Assumptions CertifiedEvaRelCheckerSound.check_cfg_module_rel_sound.

(* CertifiedEvaAllocWitness (2 theorems) *)
Print Assumptions CertifiedEvaAllocWitness.positive_witness_cialloc_checker_accepts.
Print Assumptions CertifiedEvaAllocWitness.positive_witness_cialloc_body_reachable_and_safe.

(* CertifiedEvaLower (25 theorems) *)
Print Assumptions CertifiedEvaLower.z_in_list_b_iff.
Print Assumptions CertifiedEvaLower.var_cfg_id_inj.
Print Assumptions CertifiedEvaLower.tmp_cfg_id_inj.
Print Assumptions CertifiedEvaLower.var_cfg_id_pos.
Print Assumptions CertifiedEvaLower.tmp_cfg_id_pos.
Print Assumptions CertifiedEvaLower.var_tmp_fresh_disjoint.
Print Assumptions CertifiedEvaLower.max_id_func_nonneg.
Print Assumptions CertifiedEvaLower.fresh_tmp_base_ge_2.
Print Assumptions CertifiedEvaLower.collect_addr_taken_expr_sound.
Print Assumptions CertifiedEvaLower.collect_addr_taken_stmt_sound.
Print Assumptions CertifiedEvaLower.collect_mem_vars_sound.
Print Assumptions CertifiedEvaLower.btype_composites_closed_b_sound.
Print Assumptions CertifiedEvaLower.retype_ptr_typeof.
Print Assumptions CertifiedEvaLower.add_byte_offset_typeof.
Print Assumptions CertifiedEvaLower.cast_for_assign_typeof.
Print Assumptions CertifiedEvaLower.emit_loads_app.
Print Assumptions CertifiedEvaLower.emit_loads_mono.
Print Assumptions CertifiedEvaLower.lower_expr_mono.
Print Assumptions CertifiedEvaLower.lower_lval_addr_mono.
Print Assumptions CertifiedEvaLower.lower_expr_loads_fresh.
Print Assumptions CertifiedEvaLower.lower_lval_addr_loads_fresh.
Print Assumptions CertifiedEvaLower.lower_expr_typeof.
Print Assumptions CertifiedEvaLower.lower_lval_addr_typeof.
Print Assumptions CertifiedEvaLower.lower_expr_list_mono.
Print Assumptions CertifiedEvaLower.lower_stmt_mono.

(* CertifiedEvaLowerExprSound (6 theorems) *)
Print Assumptions CertifiedEvaLowerExprSound.retype_ptr_eval_sound.
Print Assumptions CertifiedEvaLowerExprSound.add_byte_offset_eval_sound.
Print Assumptions CertifiedEvaLowerExprSound.cast_for_assign_eval_sound.
Print Assumptions CertifiedEvaLowerExprSound.lower_lval_addr_sound.
Print Assumptions CertifiedEvaLowerExprSound.lower_expr_sound.
Print Assumptions CertifiedEvaLowerExprSound.emit_branch_step_sound.

(* CertifiedEvaLowerWitnesses (15 theorems) *)
Print Assumptions CertifiedEvaLowerWitnesses.refute_lower_drops_branch.
Print Assumptions CertifiedEvaLowerWitnesses.verified_lower_preserves_both_branches.
Print Assumptions CertifiedEvaLowerWitnesses.refute_lower_misses_addr_taken.
Print Assumptions CertifiedEvaLowerWitnesses.verified_lower_tracks_addr_taken.
Print Assumptions CertifiedEvaLowerWitnesses.refute_lower_colliding_temp.
Print Assumptions CertifiedEvaLowerWitnesses.verified_lower_fresh_temp_disjoint.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_loop_ok.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_array_struct_ok.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_switch_ok.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_rejects_asm.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_rejects_goto.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_rejects_break_outside_loop.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_rejects_continue_outside_loop.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_rejects_volatile.
Print Assumptions CertifiedEvaLowerWitnesses.witness_lower_rejects_duplicate_switch_default.

(* CertifiedEvaLowerStmtSound (5 theorems) *)
Print Assumptions CertifiedEvaLowerStmtSound.lower_clight_function_pure.
Print Assumptions CertifiedEvaLowerStmtSound.lower_stmt_exec_sound_defined.
Print Assumptions CertifiedEvaLowerStmtSound.lower_stmt_exec_sound.
Print Assumptions CertifiedEvaLowerStmtSound.lower_and_check_clight_safety_defined.
Print Assumptions CertifiedEvaLowerStmtSound.lower_and_check_clight_safety.

(* NegativeWitnesses (46 theorems) *)
Print Assumptions NegativeWitnesses.refute_naive_machdep_char_signedness.
Print Assumptions NegativeWitnesses.validator_rejects_machdep_char_signedness.
Print Assumptions NegativeWitnesses.refute_naive_implicit_promotion_ternary.
Print Assumptions NegativeWitnesses.validator_rejects_implicit_promotion_ternary.
Print Assumptions NegativeWitnesses.refute_naive_signed_unsigned_div_shr.
Print Assumptions NegativeWitnesses.validator_rejects_signed_unsigned_div_shr.
Print Assumptions NegativeWitnesses.refute_naive_packed_struct_bitfield.
Print Assumptions NegativeWitnesses.validator_rejects_packed_struct_bitfield.
Print Assumptions NegativeWitnesses.refute_naive_volatile_qualifier_drop.
Print Assumptions NegativeWitnesses.validator_rejects_volatile_qualifier_drop.
Print Assumptions NegativeWitnesses.refute_naive_eval_order_side_effect.
Print Assumptions NegativeWitnesses.validator_rejects_eval_order_side_effect.
Print Assumptions NegativeWitnesses.refute_naive_float_signed_zero_rounding.
Print Assumptions NegativeWitnesses.validator_rejects_float_signed_zero_rounding.
Print Assumptions NegativeWitnesses.refute_naive_inline_asm_gnu_ext_goto.
Print Assumptions NegativeWitnesses.validator_rejects_inline_asm_gnu_ext_goto.
Print Assumptions NegativeWitnesses.refute_naive_loop_continue_fold.
Print Assumptions NegativeWitnesses.validator_rejects_loop_continue_fold.
Print Assumptions NegativeWitnesses.refute_naive_cross_arch_signed_char_mismatch.
Print Assumptions NegativeWitnesses.validator_rejects_cross_arch_signed_char_mismatch.
Print Assumptions NegativeWitnesses.refute_naive_multitu_extern_signedness.
Print Assumptions NegativeWitnesses.validator_rejects_multitu_extern_signedness.
Print Assumptions NegativeWitnesses.refute_naive_multitu_struct_layout.
Print Assumptions NegativeWitnesses.validator_rejects_multitu_struct_layout.
Print Assumptions NegativeWitnesses.refute_naive_multitu_dup_strong_symbol.
Print Assumptions NegativeWitnesses.validator_rejects_multitu_dup_strong_symbol.
Print Assumptions NegativeWitnesses.refute_naive_multitu_unresolved_extern.
Print Assumptions NegativeWitnesses.validator_rejects_multitu_unresolved_extern.
Print Assumptions NegativeWitnesses.refute_naive_forged_id_collision.
Print Assumptions NegativeWitnesses.validator_rejects_forged_id_collision.
Print Assumptions NegativeWitnesses.refute_naive_forged_cross_tu_id_drift.
Print Assumptions NegativeWitnesses.validator_rejects_forged_cross_tu_id_drift.
Print Assumptions NegativeWitnesses.refute_naive_forged_extern_contract_mismatch.
Print Assumptions NegativeWitnesses.validator_rejects_forged_extern_contract_mismatch.
Print Assumptions NegativeWitnesses.refute_naive_unaudited_extern_contract.
Print Assumptions NegativeWitnesses.validator_rejects_unaudited_extern_contract.
Print Assumptions NegativeWitnesses.refute_naive_unrecorded_forged_symbol_id.
Print Assumptions NegativeWitnesses.validator_rejects_unrecorded_forged_symbol_id.
Print Assumptions NegativeWitnesses.refute_naive_forged_float_to_int_cast.
Print Assumptions NegativeWitnesses.validator_rejects_forged_float_to_int_cast.
Print Assumptions NegativeWitnesses.refute_naive_forged_rel_off_by_one.
Print Assumptions NegativeWitnesses.validator_rejects_forged_rel_off_by_one.
Print Assumptions NegativeWitnesses.refute_naive_forged_nullable_and_non_cstr.
Print Assumptions NegativeWitnesses.validator_rejects_forged_nullable_and_non_cstr.
Print Assumptions NegativeWitnesses.refute_naive_forged_dlist_sentinel_remove.
Print Assumptions NegativeWitnesses.validator_rejects_forged_dlist_sentinel_remove.
Print Assumptions NegativeWitnesses.refute_naive_tier_a_strlit_invalid.
Print Assumptions NegativeWitnesses.validator_rejects_tier_a_strlit_invalid.
Print Assumptions NegativeWitnesses.refute_naive_tier_a_addrof_offset.
Print Assumptions NegativeWitnesses.validator_rejects_tier_a_addrof_offset.
Print Assumptions NegativeWitnesses.refute_naive_tier_a_incomplete_array.
Print Assumptions NegativeWitnesses.validator_rejects_tier_a_incomplete_array.
Print Assumptions NegativeWitnesses.refute_naive_tier_a_union_init.
Print Assumptions NegativeWitnesses.validator_rejects_tier_a_union_init.
Print Assumptions NegativeWitnesses.refute_naive_tier_a_unlisted_variadic_extern.
Print Assumptions NegativeWitnesses.validator_rejects_tier_a_unlisted_variadic_extern.
Print Assumptions NegativeWitnesses.refute_naive_tier_b_fnptr_sig_mismatch.
Print Assumptions NegativeWitnesses.validator_rejects_tier_b_fnptr_sig_mismatch.
Print Assumptions NegativeWitnesses.refute_naive_tier_b_volatile_fnptr_drop.
Print Assumptions NegativeWitnesses.validator_rejects_tier_b_volatile_fnptr_drop.
Print Assumptions NegativeWitnesses.refute_naive_tier_b_struct_byval_layout_swap.
Print Assumptions NegativeWitnesses.validator_rejects_tier_b_struct_byval_layout_swap.
Print Assumptions NegativeWitnesses.refute_naive_tier_b_struct_byval_volatile_drop.
Print Assumptions NegativeWitnesses.validator_rejects_tier_b_struct_byval_volatile_drop.
Print Assumptions NegativeWitnesses.refute_naive_tier_b_struct_return_res_invalid.
Print Assumptions NegativeWitnesses.validator_rejects_tier_b_struct_return_res_invalid.
Print Assumptions NegativeWitnesses.refute_naive_tier_b_undeclared_goto_label.
Print Assumptions NegativeWitnesses.validator_rejects_tier_b_undeclared_goto_label.

(* NegativeWitnessesTierC (16 theorems) *)
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_vol_lval_strip.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_vol_lval_strip_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_nonbool_ne0_strip.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_nonbool_ne0_strip_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_dead_if_deref.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_dead_if_deref_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_aliased_ksset_inline.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_aliased_ksset_inline_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_referenced_static_helper.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_referenced_static_helper_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_break_loop_trailing_drop.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_break_loop_trailing_drop_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_float_1ulp_tamper.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_float_1ulp_tamper_satisfies_spec.
Print Assumptions NegativeWitnessesTierC.refute_buggy_tierc_dead_ksset_inline.
Print Assumptions NegativeWitnessesTierC.fixed_tierc_dead_ksset_inline_satisfies_spec.

(* CilClightBridgeApi (21 theorems) *)
Print Assumptions CilClightBridgeApi.api_check_machdep_x86_64.
Print Assumptions CilClightBridgeApi.api_check_machdep_aarch64.
Print Assumptions CilClightBridgeApi.api_check_machdep_riscv64.
Print Assumptions CilClightBridgeApi.api_validate_multi_tu_checks_each_tu.
Print Assumptions CilClightBridgeApi.api_validate_type_sound.
Print Assumptions CilClightBridgeApi.api_validate_program_checks_machdep.
Print Assumptions CilClightBridgeApi.api_validate_program_tierc_checks_machdep.
Print Assumptions CilClightBridgeApi.api_validate_program_tierc_rejects_extra_clight_fn.
Print Assumptions CilClightBridgeApi.api_check_id_bijection_injective.
Print Assumptions CilClightBridgeApi.api_validate_multi_tu_checked_checks_each_tu.
Print Assumptions CilClightBridgeApi.api_check_cfg_module_rel_checks_each.
Print Assumptions CilClightBridgeApi.api_collect_addr_taken_stmt_sound.
Print Assumptions CilClightBridgeApi.api_lower_clight_function_entry.
Print Assumptions CilClightBridgeApi.api_validate_strlit_eq.
Print Assumptions CilClightBridgeApi.api_validate_extern_array_decl_eq.
Print Assumptions CilClightBridgeApi.api_validate_union_global_eq.
Print Assumptions CilClightBridgeApi.api_validate_extern_spec_table_audited_sound.
Print Assumptions CilClightBridgeApi.api_validate_wstrlit_global_eq.
Print Assumptions CilClightBridgeApi.api_validate_indirect_call_sig_eq.
Print Assumptions CilClightBridgeApi.api_validate_struct_pass_param_rejects_vol.
Print Assumptions CilClightBridgeApi.api_validate_struct_return_lowering_rejects_nonvoid.

(** ========================================================================= *)
(** OCaml 5.5 extraction (Zarith_shim only; zero Obj.magic / assert false)    *)
(** ========================================================================= *)

Extraction Language OCaml.
Set Extraction Optimize.
Set Extraction Conservative Types.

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
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".

Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Init.Nat.add => "(+)".

(* CIL_CLIGHT_BRIDGE_CORE: 52 exported verified API operations. *)
Extraction "cil_clight_bridge_core_rocq.ml"
  CilClightBridgeApi.api_x86_64_cil_machdep
  CilClightBridgeApi.api_x86_64_compcert_cfg
  CilClightBridgeApi.api_aarch64_cil_machdep
  CilClightBridgeApi.api_aarch64_compcert_cfg
  CilClightBridgeApi.api_riscv64_cil_machdep
  CilClightBridgeApi.api_riscv64_compcert_cfg
  CilClightBridgeApi.api_error_code
  CilClightBridgeApi.api_error_detail
  CilClightBridgeApi.api_check_machdep
  CilClightBridgeApi.api_check_composite_env
  CilClightBridgeApi.api_cil_sizeof
  CilClightBridgeApi.api_cil_alignof
  CilClightBridgeApi.api_validate_type
  CilClightBridgeApi.api_validate_lval
  CilClightBridgeApi.api_validate_expr
  CilClightBridgeApi.api_validate_stmt
  CilClightBridgeApi.api_validate_global
  CilClightBridgeApi.api_validate_function
  CilClightBridgeApi.api_validate_program
  CilClightBridgeApi.api_validate_program_tierc
  CilClightBridgeApi.api_validate_unreferenced_cil_only_static
  CilClightBridgeApi.api_validate_multi_tu
  CilClightBridgeApi.api_check_id_bijection
  CilClightBridgeApi.api_check_tu_id_agreement
  CilClightBridgeApi.api_check_tu_ids_covered
  CilClightBridgeApi.api_validate_extern_spec_table
  CilClightBridgeApi.api_validate_multi_tu_checked
  CilClightBridgeApi.api_norm_cil_body
  CilClightBridgeApi.api_norm_clight_body
  CilClightBridgeApi.api_abs_eval_expr
  CilClightBridgeApi.api_abs_expr_ub_free
  CilClightBridgeApi.api_check_cfg_fixpoint
  CilClightBridgeApi.api_check_cfg_fixpoint_ext
  CilClightBridgeApi.api_check_cfg_module
  CilClightBridgeApi.api_check_cfg_fixpoint_flow
  CilClightBridgeApi.api_check_cfg_module_flow
  CilClightBridgeApi.api_check_cfg_fixpoint_rel
  CilClightBridgeApi.api_check_cfg_module_rel
  CilClightBridgeApi.api_collect_addr_taken_stmt
  CilClightBridgeApi.api_lower_clight_function
  CilClightBridgeApi.api_validate_strlit
  CilClightBridgeApi.api_validate_strlit_list
  CilClightBridgeApi.api_validate_strlit_global
  CilClightBridgeApi.api_validate_extern_array_decl
  CilClightBridgeApi.api_validate_union_global
  CilClightBridgeApi.api_stage48_audited_libc_catalogue
  CilClightBridgeApi.api_lookup_audited_libc_template
  CilClightBridgeApi.api_validate_extern_spec_table_audited
  CilClightBridgeApi.api_validate_indirect_call_sig
  CilClightBridgeApi.api_validate_struct_pass_param
  CilClightBridgeApi.api_validate_struct_return_lowering
  CilClightBridgeApi.api_validate_wstrlit_global.
