From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From KernelStdlibAuxVerified Require
  KsaBase KsaVariadic KsaAnalysisCore KsaAnalysis KsaPrintingCore KsaPrinting
  KsaLibcCore KsaLibcMath KsaLibcPosix KsaLibcSoundnessV18
  NegativeWitnesses KsaApi KsaCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of KernelStdlibAux_core (412 theorems).
    KsaBase (13), KsaVariadic (70), KsaAnalysisCore (12), KsaAnalysis (17),
    KsaPrintingCore (10), KsaPrinting (18), KsaLibcCore (20), KsaLibcMath (52),
    KsaLibcPosix (69), NegativeWitnesses (76), KsaApi (26), KsaCompCertBridge (29). *)
(** ========================================================================= *)

(* KsaBase (13 theorems) *)
Print Assumptions KsaBase.ksa_err_eqb_iff.
Print Assumptions KsaBase.bstring_eqb_iff.
Print Assumptions KsaBase.z_subset_iff.
Print Assumptions KsaBase.frame_sound_mono.
Print Assumptions KsaBase.zone_sub_refl.
Print Assumptions KsaBase.zone_sub_trans.
Print Assumptions KsaBase.zone_sub_app_l.
Print Assumptions KsaBase.zone_sub_app_r.
Print Assumptions KsaBase.c_int_in_range_iff.
Print Assumptions KsaBase.c_int_promote_size_ge_4.
Print Assumptions KsaBase.overlapping_contradictory_behaviors_unsound.
Print Assumptions KsaBase.cfg_path_start_in.
Print Assumptions KsaBase.cfg_path_end_in.

(* KsaVariadic (66 theorems) *)
Print Assumptions KsaVariadic.var_ctype_eqb_iff.
Print Assumptions KsaVariadic.var_fun_sig_eqb_iff.
Print Assumptions KsaVariadic.scanf_arg_dir_covers_c99_writes.
Print Assumptions KsaVariadic.type_scanf_format_sound.
Print Assumptions KsaVariadic.scanf_arg_dir_frame_sound.
Print Assumptions KsaVariadic.scanf_arg_dir_single_c_precise.
Print Assumptions KsaVariadic.scanf_arg_dir_non_vacuous.
Print Assumptions KsaVariadic.scanf_arg_dir_upstream_unsound_brackets.
Print Assumptions KsaVariadic.scanf_arg_dir_upstream_unsound_multichar.
Print Assumptions KsaVariadic.infer_scanf_spec_preserves_pointee_type.
Print Assumptions KsaVariadic.infer_scanf_spec_char_ptr_array.
Print Assumptions KsaVariadic.infer_scanf_spec_f64_size_8.
Print Assumptions KsaVariadic.infer_scanf_spec_never_crashes.
Print Assumptions KsaVariadic.infer_scanf_spec_upstream_unsound_char_ptr.
Print Assumptions KsaVariadic.infer_scanf_spec_upstream_unsound_f64.
Print Assumptions KsaVariadic.static_string_iff_immutable.
Print Assumptions KsaVariadic.static_string_sound_theorem.
Print Assumptions KsaVariadic.static_string_const_control.
Print Assumptions KsaVariadic.static_string_upstream_unsound_mutable.
Print Assumptions KsaVariadic.static_string_upstream_unsound_volatile.
Print Assumptions KsaVariadic.printf_s_precond_sound.
Print Assumptions KsaVariadic.parse_precision_literal_nonneg.
Print Assumptions KsaVariadic.printf_s_precond_non_vacuous.
Print Assumptions KsaVariadic.printf_s_precond_upstream_unsound_null.
Print Assumptions KsaVariadic.printf_s_precond_upstream_unsound_non_nul.
Print Assumptions KsaVariadic.parse_precision_literal_upstream_unsound.
Print Assumptions KsaVariadic.scanf_ensures_init_b_iff.
Print Assumptions KsaVariadic.scanf_ensures_init_sound.
Print Assumptions KsaVariadic.scanf_ensures_init_contract_sound.
Print Assumptions KsaVariadic.scanf_ensures_init_upstream_unsound.
Print Assumptions KsaVariadic.printf_s_precond_plan_sound.
Print Assumptions KsaVariadic.scanf_init_plan_sound.
Print Assumptions KsaVariadic.scanf_init_plan_pct_n_omits.
Print Assumptions KsaVariadic.scanf_init_plan_non_scanf_unconditional.
Print Assumptions KsaVariadic.buffer_get_strict_progress.
Print Assumptions KsaVariadic.buffer_get_oob_nul.
Print Assumptions KsaVariadic.buffer_get_terminates.
Print Assumptions KsaVariadic.buffer_get_non_vacuous_wide.
Print Assumptions KsaVariadic.buffer_get_upstream_stalls_non_ascii.
Print Assumptions KsaVariadic.parse_scanset_requires_closing_bracket.
Print Assumptions KsaVariadic.parse_scanset_unterminated_errors.
Print Assumptions KsaVariadic.parse_scanset_valid_control.
Print Assumptions KsaVariadic.parse_scanset_upstream_swallows_error.
Print Assumptions KsaVariadic.parse_scanf_spec_width_pos.
Print Assumptions KsaVariadic.parse_scanf_spec_non_vacuous.
Print Assumptions KsaVariadic.format_of_ikind_never_crashes.
Print Assumptions KsaVariadic.format_of_ikind_standard_ok.
Print Assumptions KsaVariadic.format_of_ikind_upstream_crashes_int128.
Print Assumptions KsaVariadic.va_start_find_vpar_after_add_vpar.
Print Assumptions KsaVariadic.va_start_find_vpar_type_sound.
Print Assumptions KsaVariadic.va_start_find_vpar_rejects_non_variadic.
Print Assumptions KsaVariadic.va_start_find_vpar_upstream_unsound_ghost.
Print Assumptions KsaVariadic.va_start_find_vpar_upstream_unsound_non_variadic.
Print Assumptions KsaVariadic.type_int_lm_preserves_signedness.
Print Assumptions KsaVariadic.type_int_lm_size_64_for_z_t.
Print Assumptions KsaVariadic.type_int_lm_non_vacuous.
Print Assumptions KsaVariadic.type_int_lm_upstream_unsound_zd.
Print Assumptions KsaVariadic.type_int_lm_upstream_unsound_tu.
Print Assumptions KsaVariadic.funptr_compat_type_equal.
Print Assumptions KsaVariadic.funptr_compat_generic_ok.
Print Assumptions KsaVariadic.funptr_compat_upstream_mismatch_format.
Print Assumptions KsaVariadic.default_arg_promote_idempotent.
Print Assumptions KsaVariadic.default_arg_promote_int_size_ge_4.
Print Assumptions KsaVariadic.default_arg_promote_float_size_ge_8.
Print Assumptions KsaVariadic.default_arg_promote_no_narrow_float.
Print Assumptions KsaVariadic.dispatch_overload_arity_sound.
Print Assumptions KsaVariadic.dispatch_overload_non_vacuous.
Print Assumptions KsaVariadic.printf_frame_sound.
Print Assumptions KsaVariadic.snprintf_frame_sound.
Print Assumptions KsaVariadic.snprintf_zero_cap_frame_sound.

(* KsaAnalysisCore (12 theorems) *)
Print Assumptions KsaAnalysisCore.refute_buggy_destructor_switch_label_move.
Print Assumptions KsaAnalysisCore.fixed_destructor_switch_label_move_satisfies_spec.
Print Assumptions KsaAnalysisCore.refute_buggy_undef_seq_field_addrof.
Print Assumptions KsaAnalysisCore.fixed_undef_seq_field_addrof_satisfies_spec.
Print Assumptions KsaAnalysisCore.undef_seq_no_conflict_order_independent.
Print Assumptions KsaAnalysisCore.refute_buggy_find_offset_bitfield_width.
Print Assumptions KsaAnalysisCore.refute_buggy_find_offset_struct_padding.
Print Assumptions KsaAnalysisCore.fixed_find_offset_bitfield_width_satisfies_spec.
Print Assumptions KsaAnalysisCore.fixed_find_offset_struct_padding_satisfies_spec.
Print Assumptions KsaAnalysisCore.align_up_ge.
Print Assumptions KsaAnalysisCore.align_up_divides.
Print Assumptions KsaAnalysisCore.struct_size_aligned_sound.

(* KsaAnalysis (17 theorems) *)
Print Assumptions KsaAnalysis.refute_buggy_service_graph_single_pass.
Print Assumptions KsaAnalysis.fixed_service_graph_fixpoint_satisfies_spec.
Print Assumptions KsaAnalysis.refute_buggy_exn_flow_rethrow_and_catch_all.
Print Assumptions KsaAnalysis.fixed_exn_flow_dispatch_satisfies_spec.
Print Assumptions KsaAnalysis.refute_buggy_logic_deps_tapp_and_valid.
Print Assumptions KsaAnalysis.fixed_logic_deps_tapp_and_valid_satisfies_spec.
Print Assumptions KsaAnalysis.refute_buggy_logic_deps_empty_loop_and_labels.
Print Assumptions KsaAnalysis.fixed_logic_deps_empty_loop_and_labels_satisfies_spec.
Print Assumptions KsaAnalysis.dataflow2_post_fixpoint_sound.
Print Assumptions KsaAnalysis.dataflow2_check_post_fixpoint_sound.
Print Assumptions KsaAnalysis.dominators_path_containment_sound.
Print Assumptions KsaAnalysis.dominates_refl.
Print Assumptions KsaAnalysis.dominates_trans.
Print Assumptions KsaAnalysis.dom_check_edges_sound.
Print Assumptions KsaAnalysis.filecheck_bool_distinct_uchar.
Print Assumptions KsaAnalysis.filecheck_expr_sound.
Print Assumptions KsaAnalysis.filecheck_stmt_sound.

(* KsaPrintingCore (10 theorems) *)
Print Assumptions KsaPrintingCore.c_stmt_dangling_else_roundtrip.
Print Assumptions KsaPrintingCore.ksa_print_01_upstream_misbinds_else_in_while.
Print Assumptions KsaPrintingCore.ksa_print_01_upstream_runtime_divergence.
Print Assumptions KsaPrintingCore.ksa_print_01_upstream_misbinds_for_and_ghost.
Print Assumptions KsaPrintingCore.lterm_print_parse_preserves_type_and_eval.
Print Assumptions KsaPrintingCore.ksa_print_02_upstream_flips_div_semantics.
Print Assumptions KsaPrintingCore.ksa_print_02_upstream_flips_overloads.
Print Assumptions KsaPrintingCore.ksa_print_02_upstream_drops_bitor_parens.
Print Assumptions KsaPrintingCore.if_goto_elide_preserves_contracts.
Print Assumptions KsaPrintingCore.ksa_print_03_upstream_drops_else_and_then_contracts.

(* KsaPrinting (18 theorems) *)
Print Assumptions KsaPrinting.encode_c_string_roundtrip.
Print Assumptions KsaPrinting.encode_asm_fields_roundtrip.
Print Assumptions KsaPrinting.ksa_print_04_upstream_corrupts_asm_bytes.
Print Assumptions KsaPrinting.ghost_unspec_seq_no_comment_delims.
Print Assumptions KsaPrinting.ghost_unspec_seq_preserves_comment_boundary.
Print Assumptions KsaPrinting.ksa_print_05_upstream_closes_ghost_comment.
Print Assumptions KsaPrinting.acsl_compound_term_always_parseable.
Print Assumptions KsaPrinting.ksa_print_06_upstream_compound_prec_fails.
Print Assumptions KsaPrinting.acsl_label_print_parse_roundtrip.
Print Assumptions KsaPrinting.ksa_print_06_upstream_digit_labels_fail.
Print Assumptions KsaPrinting.acsl_names_preserved.
Print Assumptions KsaPrinting.ksa_print_06_upstream_drops_acsl_names.
Print Assumptions KsaPrinting.attrparam_print_parse_roundtrip.
Print Assumptions KsaPrinting.ksa_print_06_upstream_acons_drops_comma.
Print Assumptions KsaPrinting.c_expr_print_parse_roundtrip.
Print Assumptions KsaPrinting.acsl_pred_print_parse_roundtrip.
Print Assumptions KsaPrinting.c_int_literal_suffix_preserves_kind_and_range.
Print Assumptions KsaPrinting.scope_disambiguation_preserves_outer_binding.

(* KsaLibcCore (20 theorems) *)
Print Assumptions KsaLibcCore.c99_uchar_of_int_range.
Print Assumptions KsaLibcCore.c99_schar_of_int_range.
Print Assumptions KsaLibcCore.c99_uchar_of_schar.
Print Assumptions KsaLibcCore.refute_buggy_memset_memchr_uncast_c.
Print Assumptions KsaLibcCore.fixed_memset_memchr_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_stdio_ftell_ungetc_post.
Print Assumptions KsaLibcCore.fixed_stdio_ftell_ungetc_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_strnlen_neg_nstring.
Print Assumptions KsaLibcCore.fixed_strnlen_nstring_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_strto_errno_endptr.
Print Assumptions KsaLibcCore.fixed_strto_errno_endptr_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_stdlib_string_stdio_missing_assigns.
Print Assumptions KsaLibcCore.fixed_stdlib_string_stdio_assigns_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_wchar_argz_missing_assigns.
Print Assumptions KsaLibcCore.fixed_wchar_argz_assigns_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_libc_c_stubs.
Print Assumptions KsaLibcCore.fixed_libc_c_stubs_satisfies_spec.
Print Assumptions KsaLibcCore.refute_buggy_imaxdiv_renameat_perror_pre.
Print Assumptions KsaLibcCore.fixed_imaxdiv_renameat_perror_satisfies_spec.
Print Assumptions KsaLibcCore.ksa_libc_core_all_8_defects_refuted_and_verified.

(* KsaLibcMath (51 theorems) *)
Print Assumptions KsaLibcMath.fp_class_eqb_iff.
Print Assumptions KsaLibcMath.refute_frexp_check_post_upstream_bits.
Print Assumptions KsaLibcMath.frexp_b64_normal_bits_neg_two.
Print Assumptions KsaLibcMath.frexp_b64_normal_bits_sound.
Print Assumptions KsaLibcMath.b64_neg_bits_match.
Print Assumptions KsaLibcMath.refute_frexp_post_upstream_b64.
Print Assumptions KsaLibcMath.refute_frexp_post_upstream_b32.
Print Assumptions KsaLibcMath.frexp_normalized_mantissa_sound.
Print Assumptions KsaLibcMath.fmod_behaviors_verified_complete_disjoint.
Print Assumptions KsaLibcMath.refute_fmod_behaviors_upstream_nan_zero.
Print Assumptions KsaLibcMath.refute_fmod_behaviors_upstream_inf_nan.
Print Assumptions KsaLibcMath.fmod_contract_verified_sound.
Print Assumptions KsaLibcMath.refute_fmod_contract_upstream_nan_zero.
Print Assumptions KsaLibcMath.refute_fmod_contract_upstream_inf_nan.
Print Assumptions KsaLibcMath.refute_sqrtf_two_exact_upstream_rational.
Print Assumptions KsaLibcMath.no_binary_float_sqrt_two.
Print Assumptions KsaLibcMath.refute_sqrt_post_upstream_b32.
Print Assumptions KsaLibcMath.refute_sqrt_post_upstream_b64.
Print Assumptions KsaLibcMath.sqrt_post_verified_b32_sound.
Print Assumptions KsaLibcMath.sqrt_post_verified_b64_sound.
Print Assumptions KsaLibcMath.refute_sqrtf_two_concrete_b32.
Print Assumptions KsaLibcMath.refute_atan2_assigns_upstream.
Print Assumptions KsaLibcMath.atan2_assigns_verified_sound.
Print Assumptions KsaLibcMath.refute_expf_no_error_guard_upstream.
Print Assumptions KsaLibcMath.expf_no_error_guard_verified_subset.
Print Assumptions KsaLibcMath.refute_expf_lo_up_underflows_flt_min.
Print Assumptions KsaLibcMath.refute_powf_finite_guard_upstream.
Print Assumptions KsaLibcMath.powf_finite_guard_verified_sound.
Print Assumptions KsaLibcMath.refute_powf_ten_40_exceeds_binary32.
Print Assumptions KsaLibcMath.finite_double_verified_w3_equiv.
Print Assumptions KsaLibcMath.finite_double_verified_iff_flocq.
Print Assumptions KsaLibcMath.refute_finite_double_upstream_dbl_max.
Print Assumptions KsaLibcMath.finite_double_upstream_false_on_seven_binades.
Print Assumptions KsaLibcMath.refute_flt64_mant_dig_upstream.
Print Assumptions KsaLibcMath.refute_flt_macro_size_upstream.
Print Assumptions KsaLibcMath.refute_fesetenv_upstream_dfl.
Print Assumptions KsaLibcMath.refute_feupdateenv_upstream_dfl.
Print Assumptions KsaLibcMath.refute_feraiseexcept_assigns_upstream.
Print Assumptions KsaLibcMath.feraiseexcept_assigns_verified_sound.
Print Assumptions KsaLibcMath.fetestexcept_verified_zero.
Print Assumptions KsaLibcMath.fetestexcept_verified_masked.
Print Assumptions KsaLibcMath.refute_fetestexcept_upstream_zero.
Print Assumptions KsaLibcMath.atomic_load_verified_in_range.
Print Assumptions KsaLibcMath.refute_atomic_load_upstream_signed.
Print Assumptions KsaLibcMath.refute_atomic_store_size_upstream.
Print Assumptions KsaLibcMath.atomic_store_size_verified_no_clobber.
Print Assumptions KsaLibcMath.refute_atomic_store_postinc_upstream.
Print Assumptions KsaLibcMath.refute_flag_from_upstream.
Print Assumptions KsaLibcMath.refute_be_cas_upstream_u32.
Print Assumptions KsaLibcMath.be_cas_verified_u32_exact.
Print Assumptions KsaLibcMath.be_cas_verified_u8_u16_exact.
Print Assumptions KsaLibcMath.refute_atomic_fetch_sub_8_upstream.

(* KsaLibcPosix (69 theorems) *)
Print Assumptions KsaLibcPosix.strftime_upstream_unsound_zero_max.
Print Assumptions KsaLibcPosix.strftime_verified_zero_max_ok.
Print Assumptions KsaLibcPosix.strftime_verified_sound.
Print Assumptions KsaLibcPosix.strftime_verified_frame_sound.
Print Assumptions KsaLibcPosix.clock_gettime_upstream_unsound_error_return.
Print Assumptions KsaLibcPosix.clock_gettime_upstream_unsound_cputime_clock.
Print Assumptions KsaLibcPosix.clock_gettime_verified_sound.
Print Assumptions KsaLibcPosix.clock_gettime_verified_frame_sound.
Print Assumptions KsaLibcPosix.timegm_upstream_unsound_pre1970.
Print Assumptions KsaLibcPosix.timegm_localtime_upstream_unsound_errno_frame.
Print Assumptions KsaLibcPosix.timegm_verified_sound.
Print Assumptions KsaLibcPosix.timegm_verified_frame_sound.
Print Assumptions KsaLibcPosix.ctime_r_upstream_unsound_byte1.
Print Assumptions KsaLibcPosix.ctime_r_verified_covers_26_bytes.
Print Assumptions KsaLibcPosix.ctime_r_verified_frame_sound.
Print Assumptions KsaLibcPosix.tzset_upstream_unsound_missing_globals.
Print Assumptions KsaLibcPosix.tzset_verified_frame_sound.
Print Assumptions KsaLibcPosix.setitimer_upstream_unsound_null_old_value.
Print Assumptions KsaLibcPosix.setitimer_verified_sound.
Print Assumptions KsaLibcPosix.setitimer_verified_frame_sound.
Print Assumptions KsaLibcPosix.recvmsg_upstream_unsound_iovlen_bound.
Print Assumptions KsaLibcPosix.recvmsg_verified_sound.
Print Assumptions KsaLibcPosix.accept_upstream_unsound_missing_addrlen.
Print Assumptions KsaLibcPosix.accept_verified_frame_sound.
Print Assumptions KsaLibcPosix.getsockname_upstream_unsound_truncation.
Print Assumptions KsaLibcPosix.getsockname_verified_sound.
Print Assumptions KsaLibcPosix.recv_upstream_unsound_msg_trunc.
Print Assumptions KsaLibcPosix.recv_verified_sound.
Print Assumptions KsaLibcPosix.getaddrinfo_upstream_unsound_eai_noname.
Print Assumptions KsaLibcPosix.getaddrinfo_verified_superset.
Print Assumptions KsaLibcPosix.getaddrinfo_verified_sound.
Print Assumptions KsaLibcPosix.dup_upstream_unsound_lower_fd.
Print Assumptions KsaLibcPosix.dup_verified_sound.
Print Assumptions KsaLibcPosix.dup_verified_frame_sound.
Print Assumptions KsaLibcPosix.getgroups_upstream_unsound_missing_grouplist.
Print Assumptions KsaLibcPosix.getgroups_verified_covers_elements.
Print Assumptions KsaLibcPosix.getgroups_verified_frame_sound.
Print Assumptions KsaLibcPosix.getopt_upstream_unsound_optarg_vs_deref.
Print Assumptions KsaLibcPosix.getopt_verified_frame_sound.
Print Assumptions KsaLibcPosix.getopt_long_upstream_unsound_missing_longind.
Print Assumptions KsaLibcPosix.getopt_long_upstream_unsound_const_longopts.
Print Assumptions KsaLibcPosix.getopt_long_verified_sound.
Print Assumptions KsaLibcPosix.pthread_cond_wait_upstream_unsound_eperm.
Print Assumptions KsaLibcPosix.pthread_cond_wait_upstream_unsound_missing_assigns.
Print Assumptions KsaLibcPosix.pthread_cond_wait_verified_sound.
Print Assumptions KsaLibcPosix.pthread_mutex_lock_upstream_unsound_eownerdead.
Print Assumptions KsaLibcPosix.pthread_mutex_lock_verified_superset.
Print Assumptions KsaLibcPosix.pthread_mutex_lock_verified_sound.
Print Assumptions KsaLibcPosix.pthread_once_upstream_unsound_callback_effects.
Print Assumptions KsaLibcPosix.pthread_once_verified_frame_sound.
Print Assumptions KsaLibcPosix.pthread_sigmask_upstream_unsound_einval.
Print Assumptions KsaLibcPosix.pthread_sigmask_verified_nonneg.
Print Assumptions KsaLibcPosix.pthread_sigmask_verified_sound.
Print Assumptions KsaLibcPosix.pthread_sigmask_verified_posix_only.
Print Assumptions KsaLibcPosix.msgrcv_upstream_unsound_mtext_offset.
Print Assumptions KsaLibcPosix.msgrcv_verified_covers_mtype_and_mtext.
Print Assumptions KsaLibcPosix.msgrcv_verified_frame_sound.
Print Assumptions KsaLibcPosix.utimensat_futimens_upstream_unsound_errno.
Print Assumptions KsaLibcPosix.utimensat_futimens_verified_frame_sound.
Print Assumptions KsaLibcPosix.waitpid_upstream_unsound_wnohang_zero.
Print Assumptions KsaLibcPosix.waitpid_verified_sound.
Print Assumptions KsaLibcPosix.sendfile_upstream_unsound_null_offset.
Print Assumptions KsaLibcPosix.sendfile_verified_sound.
Print Assumptions KsaLibcPosix.sendfile_verified_frame_sound.
Print Assumptions KsaLibcPosix.pselect_upstream_unsound_const_valid.
Print Assumptions KsaLibcPosix.pselect_upstream_unsound_sigmask_assigns.
Print Assumptions KsaLibcPosix.pselect_verified_sound.
Print Assumptions KsaLibcPosix.setrlimit_upstream_unsound_const_rlp_assigns.
Print Assumptions KsaLibcPosix.setrlimit_verified_frame_sound.
Print Assumptions KsaLibcPosix.ksa_libc_posix_all_clusters_refute_upstream.

(* KsaLibcSoundnessV18 (17 theorems) *)
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_44_strlcat.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_44_strlcat_satisfies_spec.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_72_pclose.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_72_pclose_satisfies_spec.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_93_realpath.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_93_realpath_satisfies_spec.
Print Assumptions KsaLibcSoundnessV18.realpath_disjoint_ok_verified_all.
Print Assumptions KsaLibcSoundnessV18.realpath_disjoint_ok_upstream_overlap.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_96_freopen.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_96_freopen_satisfies_spec.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_97_iconv.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_97_iconv_assigns.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_97_iconv_satisfies_spec.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_101_format_length.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_101_format_length_satisfies_spec.
Print Assumptions KsaLibcSoundnessV18.refute_buggy_libc_102_wformat_length.
Print Assumptions KsaLibcSoundnessV18.fixed_libc_102_wformat_length_satisfies_spec.

(* NegativeWitnesses (76 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_ksa_var_01_scanf_assigns.
Print Assumptions NegativeWitnesses.fixed_ksa_var_01_scanf_assigns_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_var_02_static_string.
Print Assumptions NegativeWitnesses.fixed_ksa_var_02_static_string_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_var_03_neg_prec_scanf_init.
Print Assumptions NegativeWitnesses.fixed_ksa_var_03_neg_prec_scanf_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_var_04_buffer_scanset_int128.
Print Assumptions NegativeWitnesses.fixed_ksa_var_04_buffer_scanset_int128_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_var_05_va_start_ghost.
Print Assumptions NegativeWitnesses.fixed_ksa_var_05_va_start_ghost_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_var_06_lm_sign_funptr.
Print Assumptions NegativeWitnesses.fixed_ksa_var_06_lm_sign_funptr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_ana_01_destructor_switch.
Print Assumptions NegativeWitnesses.fixed_ksa_ana_01_destructor_switch_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_ana_02_undef_seq_faddrof.
Print Assumptions NegativeWitnesses.fixed_ksa_ana_02_undef_seq_faddrof_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_ana_03_bit_utils_offset.
Print Assumptions NegativeWitnesses.fixed_ksa_ana_03_bit_utils_offset_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_ana_04_service_graph_fixpoint.
Print Assumptions NegativeWitnesses.fixed_ksa_ana_04_service_graph_fixpoint_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_ana_05_exn_flow_dispatch.
Print Assumptions NegativeWitnesses.fixed_ksa_ana_05_exn_flow_dispatch_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_ana_06_logic_deps_tapp_valid.
Print Assumptions NegativeWitnesses.fixed_ksa_ana_06_logic_deps_tapp_valid_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_print_01_dangling_else_loop.
Print Assumptions NegativeWitnesses.fixed_ksa_print_01_dangling_else_loop_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_print_02_tcast_coercion_prec.
Print Assumptions NegativeWitnesses.fixed_ksa_print_02_tcast_coercion_prec_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_print_03_if_goto_contract.
Print Assumptions NegativeWitnesses.fixed_ksa_print_03_if_goto_contract_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_print_04_asm_c_escape.
Print Assumptions NegativeWitnesses.fixed_ksa_print_04_asm_c_escape_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_print_05_ghost_unspec_comment.
Print Assumptions NegativeWitnesses.fixed_ksa_print_05_ghost_unspec_comment_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_print_06_acsl_parens_labels_attrs.
Print Assumptions NegativeWitnesses.fixed_ksa_print_06_acsl_parens_labels_attrs_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_01_memset_memchr.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_01_memset_memchr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_02_stdio_ftell_ungetc.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_02_stdio_ftell_ungetc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_03_strnlen_nstring.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_03_strnlen_nstring_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_04_strto_errno_endptr.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_04_strto_errno_endptr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_05_stdlib_string_assigns.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_05_stdlib_string_assigns_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_06_wchar_argz_assigns.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_06_wchar_argz_assigns_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_07_libc_c_stubs.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_07_libc_c_stubs_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_libc_core_08_imaxdiv_renameat_perror.
Print Assumptions NegativeWitnesses.fixed_ksa_libc_core_08_imaxdiv_renameat_perror_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_math_01_frexp_abs.
Print Assumptions NegativeWitnesses.fixed_ksa_math_01_frexp_abs_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_math_02_fmod_behaviors.
Print Assumptions NegativeWitnesses.fixed_ksa_math_02_fmod_behaviors_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_math_03_sqrt_exact_eq.
Print Assumptions NegativeWitnesses.fixed_ksa_math_03_sqrt_exact_eq_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_math_04_atan2_expf_powf.
Print Assumptions NegativeWitnesses.fixed_ksa_math_04_atan2_expf_powf_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_math_05_finite_double_float_h.
Print Assumptions NegativeWitnesses.fixed_ksa_math_05_finite_double_float_h_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_fenv_01_fenv_dfl_except.
Print Assumptions NegativeWitnesses.fixed_ksa_fenv_01_fenv_dfl_except_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_atomic_01_stdatomic_builtins.
Print Assumptions NegativeWitnesses.fixed_ksa_atomic_01_stdatomic_builtins_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_posix_01_time_itimer.
Print Assumptions NegativeWitnesses.fixed_ksa_posix_01_time_itimer_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_posix_02_socket_netdb.
Print Assumptions NegativeWitnesses.fixed_ksa_posix_02_socket_netdb_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_posix_03_unistd_getopt.
Print Assumptions NegativeWitnesses.fixed_ksa_posix_03_unistd_getopt_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_posix_04_pthread_signal.
Print Assumptions NegativeWitnesses.fixed_ksa_posix_04_pthread_signal_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ksa_posix_05_msg_stat_wait_select.
Print Assumptions NegativeWitnesses.fixed_ksa_posix_05_msg_stat_wait_select_satisfies_spec.

(* KsaApi (24 theorems) *)
Print Assumptions KsaApi.api_var_scanf_arg_dir_spec.
Print Assumptions KsaApi.api_var_static_string_spec.
Print Assumptions KsaApi.api_var_printf_s_precond_spec.
Print Assumptions KsaApi.api_var_buffer_get_spec.
Print Assumptions KsaApi.api_var_va_start_find_vpar_spec.
Print Assumptions KsaApi.api_var_type_int_lm_spec.
Print Assumptions KsaApi.api_var_printf_s_precond_plan_spec.
Print Assumptions KsaApi.api_var_scanf_init_plan_spec.
Print Assumptions KsaApi.api_ana_expand_destructors_spec.
Print Assumptions KsaApi.api_ana_may_overlap_lval_spec.
Print Assumptions KsaApi.api_ana_find_offset_spec.
Print Assumptions KsaApi.api_ana_service_graph_compute_spec.
Print Assumptions KsaApi.api_ana_exn_dispatch_spec.
Print Assumptions KsaApi.api_ana_logic_deps_pred_spec.
Print Assumptions KsaApi.api_print_c_stmt_spec.
Print Assumptions KsaApi.api_print_lterm_spec.
Print Assumptions KsaApi.api_elide_if_goto_spec.
Print Assumptions KsaApi.api_encode_c_string_spec.
Print Assumptions KsaApi.api_print_acsl_label_spec.
Print Assumptions KsaApi.api_print_c_expr_and_pred_spec.
Print Assumptions KsaApi.api_libc_memset_memchr_spec.
Print Assumptions KsaApi.api_libc_strnlen_spec.
Print Assumptions KsaApi.api_libc_imaxdiv_spec.
Print Assumptions KsaApi.api_math_frexp_and_fmod_spec.
Print Assumptions KsaApi.api_fenv_and_atomic_spec.
Print Assumptions KsaApi.api_posix_contracts_spec.
Print Assumptions KsaApi.api_libc_v18_soundness_spec.

(* KsaCompCertBridge (29 theorems) *)
Print Assumptions KsaCompCertBridge.bridge_c_int_size_compcert_sizeof.
Print Assumptions KsaCompCertBridge.bridge_var_ctype_size_compcert_sizeof.
Print Assumptions KsaCompCertBridge.bridge_c_int_promote_compcert_typeconv.
Print Assumptions KsaCompCertBridge.bridge_default_arg_promote_sem_cast_float.
Print Assumptions KsaCompCertBridge.bridge_default_arg_promote_sem_cast_narrow_int.
Print Assumptions KsaCompCertBridge.bridge_default_arg_promote_int_preserves_val.
Print Assumptions KsaCompCertBridge.bridge_variadic_zd_tu_signedness_int64.
Print Assumptions KsaCompCertBridge.bridge_undef_seq_no_conflict_mem_commute.
Print Assumptions KsaCompCertBridge.bridge_undef_seq_clight_eval_var_invariant.
Print Assumptions KsaCompCertBridge.bridge_undef_seq_clight_bigstep_assign_frame.
Print Assumptions KsaCompCertBridge.bridge_logic_deps_mem_store_noninterference.
Print Assumptions KsaCompCertBridge.bridge_logic_deps_mem_unchanged_on.
Print Assumptions KsaCompCertBridge.bridge_align_up_compcert_alignof_valid_access.
Print Assumptions KsaCompCertBridge.bridge_c_int_alignof_and_struct_layout.
Print Assumptions KsaCompCertBridge.bridge_printing_int_literal_compcert_repr.
Print Assumptions KsaCompCertBridge.bridge_printing_c_string_byte_repr.
Print Assumptions KsaCompCertBridge.bridge_printing_float_bits_roundtrip.
Print Assumptions KsaCompCertBridge.bridge_dangling_else_clight_bigstep.
Print Assumptions KsaCompCertBridge.bridge_memset_memchr_compcert_store_load.
Print Assumptions KsaCompCertBridge.bridge_memset_memcpy_memmove_loadbytes_frame.
Print Assumptions KsaCompCertBridge.bridge_imaxdiv_compcert_int64_divs.
Print Assumptions KsaCompCertBridge.bridge_frexp_compcert_float_cmp.
Print Assumptions KsaCompCertBridge.bridge_sqrt_compcert_float_sqrt.
Print Assumptions KsaCompCertBridge.bridge_finite_double_compcert_to_bits.
Print Assumptions KsaCompCertBridge.bridge_atomic_load_compcert_int.
Print Assumptions KsaCompCertBridge.bridge_be_cas_compcert_memdata.
Print Assumptions KsaCompCertBridge.bridge_posix_msgrcv_ctime_r_strftime_mem_unchanged_on.
Print Assumptions KsaCompCertBridge.bridge_builtin_add_overflow_i32.
Print Assumptions KsaCompCertBridge.bridge_builtin_add_overflow_i64.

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
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo =>
  "Zarith_shim.z_fmod".
Extract Inlined Constant Z.div_eucl =>
  "Zarith_shim.z_fdiv_rem".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl =>
  "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(* KERNEL_STDLIB_AUX_CORE: 217 operations (123 verified + 94 _upstream). *)
Extraction "kernel_stdlib_aux_core_rocq.ml"
  KsaApi.api_zone_mem
  KsaApi.api_c_int_in_range
  KsaApi.api_var_scanf_arg_dir
  KsaApi.api_var_scanf_arg_dir_upstream
  KsaApi.api_var_type_scanf_format
  KsaApi.api_var_infer_scanf_spec
  KsaApi.api_var_infer_scanf_spec_upstream
  KsaApi.api_var_static_string
  KsaApi.api_var_static_string_upstream
  KsaApi.api_var_printf_s_precond
  KsaApi.api_var_printf_s_precond_upstream
  KsaApi.api_var_printf_s_precond_plan
  KsaApi.api_var_parse_precision_literal
  KsaApi.api_var_parse_precision_literal_upstream
  KsaApi.api_var_scanf_ensures_init
  KsaApi.api_var_scanf_ensures_init_upstream
  KsaApi.api_var_scanf_init_plan
  KsaApi.api_var_buffer_get
  KsaApi.api_var_buffer_get_upstream
  KsaApi.api_var_parse_scanset
  KsaApi.api_var_parse_scanset_upstream
  KsaApi.api_var_parse_scanf_spec
  KsaApi.api_var_format_of_ikind
  KsaApi.api_var_format_of_ikind_upstream
  KsaApi.api_var_va_start_find_vpar
  KsaApi.api_var_va_start_find_vpar_upstream
  KsaApi.api_var_type_int_lm
  KsaApi.api_var_type_int_lm_upstream
  KsaApi.api_var_funptr_compat
  KsaApi.api_var_funptr_compat_upstream
  KsaApi.api_var_default_arg_promote
  KsaApi.api_var_dispatch_overload
  KsaApi.api_ana_expand_destructors
  KsaApi.api_ana_expand_destructors_upstream
  KsaApi.api_ana_switch_dispatch
  KsaApi.api_ana_may_overlap_lval
  KsaApi.api_ana_may_overlap_lval_upstream
  KsaApi.api_ana_has_unseq_conflict
  KsaApi.api_ana_has_unseq_conflict_upstream
  KsaApi.api_ana_find_offset
  KsaApi.api_ana_find_offset_upstream
  KsaApi.api_ana_struct_size_aligned
  KsaApi.api_ana_service_graph_compute
  KsaApi.api_ana_service_graph_compute_upstream
  KsaApi.api_ana_exn_dispatch
  KsaApi.api_ana_exn_dispatch_upstream
  KsaApi.api_ana_logic_deps_pred
  KsaApi.api_ana_logic_deps_pred_upstream
  KsaApi.api_ana_loop_annot_target
  KsaApi.api_ana_loop_annot_target_upstream
  KsaApi.api_ana_resolve_contract_label
  KsaApi.api_ana_resolve_contract_label_upstream
  KsaApi.api_ana_filecheck_expr
  KsaApi.api_ana_filecheck_stmt
  KsaApi.api_print_c_stmt
  KsaApi.api_print_c_stmt_upstream
  KsaApi.api_parse_c_stmt
  KsaApi.api_print_lterm
  KsaApi.api_print_lterm_upstream
  KsaApi.api_parse_lterm
  KsaApi.api_eval_lterm
  KsaApi.api_elide_if_goto
  KsaApi.api_elide_if_goto_upstream
  KsaApi.api_encode_c_string
  KsaApi.api_encode_asm_string_upstream
  KsaApi.api_decode_c_string
  KsaApi.api_unspec_seq_open
  KsaApi.api_unspec_seq_open_upstream
  KsaApi.api_scan_ghost_comment
  KsaApi.api_needs_lexpr_inner_parens
  KsaApi.api_needs_lexpr_inner_parens_upstream
  KsaApi.api_print_acsl_label
  KsaApi.api_print_acsl_label_upstream
  KsaApi.api_parse_acsl_label
  KsaApi.api_fold_pand_chain
  KsaApi.api_fold_pand_chain_upstream
  KsaApi.api_print_attrparam
  KsaApi.api_print_attrparam_upstream
  KsaApi.api_parse_attrparam
  KsaApi.api_print_c_expr
  KsaApi.api_parse_c_expr
  KsaApi.api_print_acsl_pred
  KsaApi.api_parse_acsl_pred
  KsaApi.api_libc_memset
  KsaApi.api_libc_memset_post
  KsaApi.api_libc_memset_post_upstream
  KsaApi.api_libc_memchr_idx
  KsaApi.api_libc_memchr_idx_upstream
  KsaApi.api_libc_ftell_post
  KsaApi.api_libc_ftell_post_upstream
  KsaApi.api_libc_ungetc_post
  KsaApi.api_libc_ungetc_post_upstream
  KsaApi.api_libc_fgetpos_post
  KsaApi.api_libc_fgetpos_post_upstream
  KsaApi.api_libc_strnlen
  KsaApi.api_libc_strnlen_upstream
  KsaApi.api_libc_strncat_len
  KsaApi.api_libc_strncat_len_upstream
  KsaApi.api_libc_strtod_assigns
  KsaApi.api_libc_strtod_assigns_upstream
  KsaApi.api_libc_strtol_cannot_convert_post
  KsaApi.api_libc_strtol_cannot_convert_post_upstream
  KsaApi.api_libc5_assigns
  KsaApi.api_libc5_assigns_upstream
  KsaApi.api_libc6_assigns
  KsaApi.api_libc6_assigns_upstream
  KsaApi.api_libc_strcasecmp
  KsaApi.api_libc_strcasecmp_upstream
  KsaApi.api_libc_isblank
  KsaApi.api_libc_isblank_upstream
  KsaApi.api_libc_scanf_exec
  KsaApi.api_libc_scanf_exec_upstream
  KsaApi.api_libc_imaxdiv_pre
  KsaApi.api_libc_imaxdiv_pre_upstream
  KsaApi.api_libc_imaxdiv_exec
  KsaApi.api_libc_renameat_pre
  KsaApi.api_libc_renameat_pre_upstream
  KsaApi.api_libc_perror_pre
  KsaApi.api_libc_perror_pre_upstream
  KsaApi.api_math_f64_classify
  KsaApi.api_math_f32_classify
  KsaApi.api_math_frexp_check_post
  KsaApi.api_math_frexp_check_post_upstream
  KsaApi.api_math_frexp_b64_normal_bits
  KsaApi.api_math_fmod_behaviors
  KsaApi.api_math_fmod_behaviors_upstream
  KsaApi.api_math_sqrt_rounded_post
  KsaApi.api_math_sqrt_exact_eq_upstream
  KsaApi.api_math_atan2_assigns
  KsaApi.api_math_atan2_assigns_upstream
  KsaApi.api_math_expf_no_error_guard
  KsaApi.api_math_expf_no_error_guard_upstream
  KsaApi.api_math_powf_finite_guard
  KsaApi.api_math_powf_finite_guard_upstream
  KsaApi.api_math_finite_double
  KsaApi.api_math_finite_double_upstream
  KsaApi.api_math_float_macro_kind
  KsaApi.api_math_float_macro_kind_upstream
  KsaApi.api_fenv_fesetenv
  KsaApi.api_fenv_fesetenv_upstream
  KsaApi.api_fenv_feupdateenv
  KsaApi.api_fenv_feupdateenv_upstream
  KsaApi.api_fenv_fetestexcept
  KsaApi.api_fenv_fetestexcept_upstream
  KsaApi.api_atomic_load
  KsaApi.api_atomic_load_upstream
  KsaApi.api_atomic_store_size
  KsaApi.api_atomic_store_size_upstream
  KsaApi.api_atomic_store_postinc
  KsaApi.api_atomic_store_postinc_upstream
  KsaApi.api_atomic_be_cas_bytes
  KsaApi.api_atomic_be_cas_bytes_upstream
  KsaApi.api_atomic_be_bytes_to_z
  KsaApi.api_atomic_resolve_gcc_sym
  KsaApi.api_atomic_resolve_gcc_sym_upstream
  KsaApi.api_posix_strftime_post
  KsaApi.api_posix_strftime_post_upstream
  KsaApi.api_posix_clock_gettime_post
  KsaApi.api_posix_clock_gettime_post_upstream
  KsaApi.api_posix_timegm_post
  KsaApi.api_posix_timegm_post_upstream
  KsaApi.api_posix_ctime_r_assigns
  KsaApi.api_posix_ctime_r_assigns_upstream
  KsaApi.api_posix_setitimer_post
  KsaApi.api_posix_setitimer_post_upstream
  KsaApi.api_posix_recvmsg_post
  KsaApi.api_posix_recvmsg_post_upstream
  KsaApi.api_posix_accept_assigns
  KsaApi.api_posix_accept_assigns_upstream
  KsaApi.api_posix_getsockname_post
  KsaApi.api_posix_getsockname_post_upstream
  KsaApi.api_posix_recv_post
  KsaApi.api_posix_recv_post_upstream
  KsaApi.api_posix_getaddrinfo_post
  KsaApi.api_posix_getaddrinfo_post_upstream
  KsaApi.api_posix_dup_post
  KsaApi.api_posix_dup_post_upstream
  KsaApi.api_posix_getgroups_assigns
  KsaApi.api_posix_getgroups_assigns_upstream
  KsaApi.api_posix_getopt_assigns
  KsaApi.api_posix_getopt_assigns_upstream
  KsaApi.api_posix_getopt_long_pre
  KsaApi.api_posix_getopt_long_pre_upstream
  KsaApi.api_posix_pthread_cond_wait_post
  KsaApi.api_posix_pthread_cond_wait_post_upstream
  KsaApi.api_posix_pthread_mutex_lock_post
  KsaApi.api_posix_pthread_mutex_lock_post_upstream
  KsaApi.api_posix_pthread_once_assigns
  KsaApi.api_posix_pthread_once_assigns_upstream
  KsaApi.api_posix_pthread_sigmask_post
  KsaApi.api_posix_pthread_sigmask_post_upstream
  KsaApi.api_posix_msgrcv_assigns
  KsaApi.api_posix_msgrcv_assigns_upstream
  KsaApi.api_posix_utimensat_assigns
  KsaApi.api_posix_utimensat_assigns_upstream
  KsaApi.api_posix_waitpid_post
  KsaApi.api_posix_waitpid_post_upstream
  KsaApi.api_posix_sendfile_post
  KsaApi.api_posix_sendfile_post_upstream
  KsaApi.api_posix_pselect_const_pre
  KsaApi.api_posix_pselect_const_pre_upstream
  KsaApi.api_posix_setrlimit_assigns
  KsaApi.api_posix_setrlimit_assigns_upstream
  KsaApi.api_libc_strlcat_post
  KsaApi.api_libc_strlcat_post_upstream
  KsaApi.api_libc_pclose_assigns
  KsaApi.api_libc_pclose_assigns_upstream
  KsaApi.api_libc_realpath_disjoint_ok
  KsaApi.api_libc_realpath_disjoint_ok_upstream
  KsaApi.api_libc_freopen_post
  KsaApi.api_libc_freopen_post_upstream
  KsaApi.api_libc_iconv_assigns
  KsaApi.api_libc_iconv_assigns_upstream
  KsaApi.api_libc_format_length_reads
  KsaApi.api_libc_format_length_reads_upstream
  KsaApi.api_libc_wformat_length_reads
  KsaApi.api_libc_wformat_length_reads_upstream.
