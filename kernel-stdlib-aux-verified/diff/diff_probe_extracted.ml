(* Part E: native OCaml harness over the extracted Kernel_stdlib_aux_core_rocq.
   1. Oracle replay: all 49 lines of Part A C99/POSIX oracle (c99_ksa_oracle.c)
      verified against the extracted Kernel_stdlib_aux_core_rocq operations
      (0 disagreements).
   2. Live-defect model witnesses: all 38 defects (KSA_VAR_01..KSA_POSIX_05),
      confirming every [_upstream] operation fails at its NegativeWitnesses
      point while the verified operation satisfies its specification.
   3. Seeded property sweeps: >= 10,000 randomized checks across all 6 pillars
      (0 refutations of any verified operation; upstream sweeps count real
      refutations).
   4. Mutants: 24 deliberately broken variants across all 6 pillars; 100% kill
      rate required.
   5. Model side of Part D: all 18 families from partd_cases.txt.
   Every exported api_* value (all 201: 196 functions + 5 constants) is called
   through a recording shadow; ops_called is reported and audited against
   kernel_stdlib_aux_core_rocq.mli by diff_driver.py.
   Writes JSON to $DIFF_EXTRACTED_OUT. *)

module BigZ = Z
module M = Kernel_stdlib_aux_core_rocq
open Kernel_stdlib_aux_core_rocq

(* ------------------------------------------------------------------ *)
(* Recording shadows of all 201 exported api_* operations              *)
(* ------------------------------------------------------------------ *)

let used : (string, unit) Hashtbl.t = Hashtbl.create 256
let mk n = Hashtbl.replace used n ()

let api_zone_mem a1 a2 a3 = mk "api_zone_mem"; M.api_zone_mem a1 a2 a3
let api_c_int_in_range a1 a2 = mk "api_c_int_in_range"; M.api_c_int_in_range a1 a2
let api_var_scanf_arg_dir a1 = mk "api_var_scanf_arg_dir"; M.api_var_scanf_arg_dir a1
let api_var_scanf_arg_dir_upstream a1 = mk "api_var_scanf_arg_dir_upstream"; M.api_var_scanf_arg_dir_upstream a1
let api_var_type_scanf_format a1 = mk "api_var_type_scanf_format"; M.api_var_type_scanf_format a1
let api_var_infer_scanf_spec a1 = mk "api_var_infer_scanf_spec"; M.api_var_infer_scanf_spec a1
let api_var_infer_scanf_spec_upstream a1 = mk "api_var_infer_scanf_spec_upstream"; M.api_var_infer_scanf_spec_upstream a1
let api_var_static_string a1 = mk "api_var_static_string"; M.api_var_static_string a1
let api_var_static_string_upstream a1 = mk "api_var_static_string_upstream"; M.api_var_static_string_upstream a1
let api_var_printf_s_precond a1 a2 = mk "api_var_printf_s_precond"; M.api_var_printf_s_precond a1 a2
let api_var_printf_s_precond_upstream a1 a2 = mk "api_var_printf_s_precond_upstream"; M.api_var_printf_s_precond_upstream a1 a2
let api_var_printf_s_precond_plan a1 = mk "api_var_printf_s_precond_plan"; M.api_var_printf_s_precond_plan a1
let api_var_parse_precision_literal a1 = mk "api_var_parse_precision_literal"; M.api_var_parse_precision_literal a1
let api_var_parse_precision_literal_upstream a1 = mk "api_var_parse_precision_literal_upstream"; M.api_var_parse_precision_literal_upstream a1
let api_var_scanf_ensures_init a1 a2 a3 = mk "api_var_scanf_ensures_init"; M.api_var_scanf_ensures_init a1 a2 a3
let api_var_scanf_ensures_init_upstream a1 = mk "api_var_scanf_ensures_init_upstream"; M.api_var_scanf_ensures_init_upstream a1
let api_var_scanf_init_plan a1 a2 a3 a4 = mk "api_var_scanf_init_plan"; M.api_var_scanf_init_plan a1 a2 a3 a4
let api_var_buffer_get a1 a2 = mk "api_var_buffer_get"; M.api_var_buffer_get a1 a2
let api_var_buffer_get_upstream a1 a2 = mk "api_var_buffer_get_upstream"; M.api_var_buffer_get_upstream a1 a2
let api_var_parse_scanset a1 a2 = mk "api_var_parse_scanset"; M.api_var_parse_scanset a1 a2
let api_var_parse_scanset_upstream a1 a2 = mk "api_var_parse_scanset_upstream"; M.api_var_parse_scanset_upstream a1 a2
let api_var_parse_scanf_spec a1 = mk "api_var_parse_scanf_spec"; M.api_var_parse_scanf_spec a1
let api_var_format_of_ikind a1 = mk "api_var_format_of_ikind"; M.api_var_format_of_ikind a1
let api_var_format_of_ikind_upstream a1 = mk "api_var_format_of_ikind_upstream"; M.api_var_format_of_ikind_upstream a1
let api_var_va_start_find_vpar a1 = mk "api_var_va_start_find_vpar"; M.api_var_va_start_find_vpar a1
let api_var_va_start_find_vpar_upstream a1 = mk "api_var_va_start_find_vpar_upstream"; M.api_var_va_start_find_vpar_upstream a1
let api_var_type_int_lm a1 a2 = mk "api_var_type_int_lm"; M.api_var_type_int_lm a1 a2
let api_var_type_int_lm_upstream a1 a2 = mk "api_var_type_int_lm_upstream"; M.api_var_type_int_lm_upstream a1 a2
let api_var_funptr_compat a1 a2 a3 = mk "api_var_funptr_compat"; M.api_var_funptr_compat a1 a2 a3
let api_var_funptr_compat_upstream a1 a2 a3 = mk "api_var_funptr_compat_upstream"; M.api_var_funptr_compat_upstream a1 a2 a3
let api_var_default_arg_promote a1 = mk "api_var_default_arg_promote"; M.api_var_default_arg_promote a1
let api_var_dispatch_overload a1 a2 = mk "api_var_dispatch_overload"; M.api_var_dispatch_overload a1 a2
let api_ana_expand_destructors a1 a2 a3 a4 a5 = mk "api_ana_expand_destructors"; M.api_ana_expand_destructors a1 a2 a3 a4 a5
let api_ana_expand_destructors_upstream a1 a2 a3 a4 a5 = mk "api_ana_expand_destructors_upstream"; M.api_ana_expand_destructors_upstream a1 a2 a3 a4 a5
let api_ana_switch_dispatch a1 a2 a3 a4 = mk "api_ana_switch_dispatch"; M.api_ana_switch_dispatch a1 a2 a3 a4
let api_ana_may_overlap_lval a1 a2 = mk "api_ana_may_overlap_lval"; M.api_ana_may_overlap_lval a1 a2
let api_ana_may_overlap_lval_upstream a1 a2 = mk "api_ana_may_overlap_lval_upstream"; M.api_ana_may_overlap_lval_upstream a1 a2
let api_ana_has_unseq_conflict a1 a2 = mk "api_ana_has_unseq_conflict"; M.api_ana_has_unseq_conflict a1 a2
let api_ana_has_unseq_conflict_upstream a1 a2 = mk "api_ana_has_unseq_conflict_upstream"; M.api_ana_has_unseq_conflict_upstream a1 a2
let api_ana_find_offset a1 a2 a3 = mk "api_ana_find_offset"; M.api_ana_find_offset a1 a2 a3
let api_ana_find_offset_upstream a1 a2 a3 = mk "api_ana_find_offset_upstream"; M.api_ana_find_offset_upstream a1 a2 a3
let api_ana_struct_size_aligned a1 = mk "api_ana_struct_size_aligned"; M.api_ana_struct_size_aligned a1
let api_ana_service_graph_compute a1 a2 a3 a4 = mk "api_ana_service_graph_compute"; M.api_ana_service_graph_compute a1 a2 a3 a4
let api_ana_service_graph_compute_upstream a1 a2 a3 a4 = mk "api_ana_service_graph_compute_upstream"; M.api_ana_service_graph_compute_upstream a1 a2 a3 a4
let api_ana_exn_dispatch a1 a2 a3 = mk "api_ana_exn_dispatch"; M.api_ana_exn_dispatch a1 a2 a3
let api_ana_exn_dispatch_upstream a1 a2 a3 = mk "api_ana_exn_dispatch_upstream"; M.api_ana_exn_dispatch_upstream a1 a2 a3
let api_ana_logic_deps_pred a1 = mk "api_ana_logic_deps_pred"; M.api_ana_logic_deps_pred a1
let api_ana_logic_deps_pred_upstream a1 = mk "api_ana_logic_deps_pred_upstream"; M.api_ana_logic_deps_pred_upstream a1
let api_ana_loop_annot_target a1 a2 = mk "api_ana_loop_annot_target"; M.api_ana_loop_annot_target a1 a2
let api_ana_loop_annot_target_upstream a1 a2 = mk "api_ana_loop_annot_target_upstream"; M.api_ana_loop_annot_target_upstream a1 a2
let api_ana_resolve_contract_label a1 a2 = mk "api_ana_resolve_contract_label"; M.api_ana_resolve_contract_label a1 a2
let api_ana_resolve_contract_label_upstream a1 a2 = mk "api_ana_resolve_contract_label_upstream"; M.api_ana_resolve_contract_label_upstream a1 a2
let api_ana_filecheck_expr a1 a2 = mk "api_ana_filecheck_expr"; M.api_ana_filecheck_expr a1 a2
let api_ana_filecheck_stmt a1 a2 a3 = mk "api_ana_filecheck_stmt"; M.api_ana_filecheck_stmt a1 a2 a3
let api_print_c_stmt a1 = mk "api_print_c_stmt"; M.api_print_c_stmt a1
let api_print_c_stmt_upstream a1 = mk "api_print_c_stmt_upstream"; M.api_print_c_stmt_upstream a1
let api_parse_c_stmt a1 = mk "api_parse_c_stmt"; M.api_parse_c_stmt a1
let api_print_lterm a1 a2 = mk "api_print_lterm"; M.api_print_lterm a1 a2
let api_print_lterm_upstream a1 a2 = mk "api_print_lterm_upstream"; M.api_print_lterm_upstream a1 a2
let api_parse_lterm a1 a2 = mk "api_parse_lterm"; M.api_parse_lterm a1 a2
let api_eval_lterm a1 a2 = mk "api_eval_lterm"; M.api_eval_lterm a1 a2
let api_elide_if_goto a1 a2 a3 = mk "api_elide_if_goto"; M.api_elide_if_goto a1 a2 a3
let api_elide_if_goto_upstream a1 a2 a3 = mk "api_elide_if_goto_upstream"; M.api_elide_if_goto_upstream a1 a2 a3
let api_encode_c_string a1 = mk "api_encode_c_string"; M.api_encode_c_string a1
let api_encode_asm_string_upstream a1 = mk "api_encode_asm_string_upstream"; M.api_encode_asm_string_upstream a1
let api_decode_c_string a1 = mk "api_decode_c_string"; M.api_decode_c_string a1
let api_unspec_seq_open a1 a2 a3 = mk "api_unspec_seq_open"; M.api_unspec_seq_open a1 a2 a3
let api_unspec_seq_open_upstream a1 a2 a3 = mk "api_unspec_seq_open_upstream"; M.api_unspec_seq_open_upstream a1 a2 a3
let api_scan_ghost_comment a1 = mk "api_scan_ghost_comment"; M.api_scan_ghost_comment a1
let api_needs_lexpr_inner_parens a1 = mk "api_needs_lexpr_inner_parens"; M.api_needs_lexpr_inner_parens a1
let api_needs_lexpr_inner_parens_upstream a1 a2 = mk "api_needs_lexpr_inner_parens_upstream"; M.api_needs_lexpr_inner_parens_upstream a1 a2
let api_print_acsl_label a1 = mk "api_print_acsl_label"; M.api_print_acsl_label a1
let api_print_acsl_label_upstream a1 = mk "api_print_acsl_label_upstream"; M.api_print_acsl_label_upstream a1
let api_parse_acsl_label a1 = mk "api_parse_acsl_label"; M.api_parse_acsl_label a1
let api_fold_pand_chain a1 = mk "api_fold_pand_chain"; M.api_fold_pand_chain a1
let api_fold_pand_chain_upstream a1 = mk "api_fold_pand_chain_upstream"; M.api_fold_pand_chain_upstream a1
let api_print_attrparam a1 = mk "api_print_attrparam"; M.api_print_attrparam a1
let api_print_attrparam_upstream a1 = mk "api_print_attrparam_upstream"; M.api_print_attrparam_upstream a1
let api_parse_attrparam a1 = mk "api_parse_attrparam"; M.api_parse_attrparam a1
let api_print_c_expr a1 = mk "api_print_c_expr"; M.api_print_c_expr a1
let api_parse_c_expr a1 = mk "api_parse_c_expr"; M.api_parse_c_expr a1
let api_print_acsl_pred a1 = mk "api_print_acsl_pred"; M.api_print_acsl_pred a1
let api_parse_acsl_pred a1 = mk "api_parse_acsl_pred"; M.api_parse_acsl_pred a1
let api_libc_memset a1 a2 = mk "api_libc_memset"; M.api_libc_memset a1 a2
let api_libc_memset_post a1 a2 = mk "api_libc_memset_post"; M.api_libc_memset_post a1 a2
let api_libc_memset_post_upstream a1 a2 = mk "api_libc_memset_post_upstream"; M.api_libc_memset_post_upstream a1 a2
let api_libc_memchr_idx a1 a2 = mk "api_libc_memchr_idx"; M.api_libc_memchr_idx a1 a2
let api_libc_memchr_idx_upstream a1 a2 = mk "api_libc_memchr_idx_upstream"; M.api_libc_memchr_idx_upstream a1 a2
let api_libc_ftell_post a1 a2 a3 = mk "api_libc_ftell_post"; M.api_libc_ftell_post a1 a2 a3
let api_libc_ftell_post_upstream a1 a2 a3 = mk "api_libc_ftell_post_upstream"; M.api_libc_ftell_post_upstream a1 a2 a3
let api_libc_ungetc_post a1 a2 = mk "api_libc_ungetc_post"; M.api_libc_ungetc_post a1 a2
let api_libc_ungetc_post_upstream a1 a2 = mk "api_libc_ungetc_post_upstream"; M.api_libc_ungetc_post_upstream a1 a2
let api_libc_fgetpos_post a1 a2 = mk "api_libc_fgetpos_post"; M.api_libc_fgetpos_post a1 a2
let api_libc_fgetpos_post_upstream a1 a2 = mk "api_libc_fgetpos_post_upstream"; M.api_libc_fgetpos_post_upstream a1 a2
let api_libc_strnlen a1 a2 = mk "api_libc_strnlen"; M.api_libc_strnlen a1 a2
let api_libc_strnlen_upstream a1 a2 = mk "api_libc_strnlen_upstream"; M.api_libc_strnlen_upstream a1 a2
let api_libc_strncat_len a1 a2 a3 = mk "api_libc_strncat_len"; M.api_libc_strncat_len a1 a2 a3
let api_libc_strncat_len_upstream a1 a2 a3 = mk "api_libc_strncat_len_upstream"; M.api_libc_strncat_len_upstream a1 a2 a3
let api_libc_strtod_assigns a1 = mk "api_libc_strtod_assigns"; M.api_libc_strtod_assigns a1
let api_libc_strtod_assigns_upstream a1 = mk "api_libc_strtod_assigns_upstream"; M.api_libc_strtod_assigns_upstream a1
let api_libc_strtol_cannot_convert_post a1 a2 a3 a4 a5 a6 = mk "api_libc_strtol_cannot_convert_post"; M.api_libc_strtol_cannot_convert_post a1 a2 a3 a4 a5 a6
let api_libc_strtol_cannot_convert_post_upstream a1 a2 a3 = mk "api_libc_strtol_cannot_convert_post_upstream"; M.api_libc_strtol_cannot_convert_post_upstream a1 a2 a3
let api_libc5_assigns a1 a2 = mk "api_libc5_assigns"; M.api_libc5_assigns a1 a2
let api_libc5_assigns_upstream a1 a2 = mk "api_libc5_assigns_upstream"; M.api_libc5_assigns_upstream a1 a2
let api_libc6_assigns a1 a2 = mk "api_libc6_assigns"; M.api_libc6_assigns a1 a2
let api_libc6_assigns_upstream a1 a2 = mk "api_libc6_assigns_upstream"; M.api_libc6_assigns_upstream a1 a2
let api_libc_strcasecmp a1 a2 = mk "api_libc_strcasecmp"; M.api_libc_strcasecmp a1 a2
let api_libc_strcasecmp_upstream a1 a2 = mk "api_libc_strcasecmp_upstream"; M.api_libc_strcasecmp_upstream a1 a2
let api_libc_isblank a1 = mk "api_libc_isblank"; M.api_libc_isblank a1
let api_libc_isblank_upstream a1 = mk "api_libc_isblank_upstream"; M.api_libc_isblank_upstream a1
let api_libc_scanf_exec a1 a2 a3 = mk "api_libc_scanf_exec"; M.api_libc_scanf_exec a1 a2 a3
let api_libc_scanf_exec_upstream a1 a2 a3 = mk "api_libc_scanf_exec_upstream"; M.api_libc_scanf_exec_upstream a1 a2 a3
let api_libc_imaxdiv_pre a1 a2 = mk "api_libc_imaxdiv_pre"; M.api_libc_imaxdiv_pre a1 a2
let api_libc_imaxdiv_pre_upstream a1 a2 = mk "api_libc_imaxdiv_pre_upstream"; M.api_libc_imaxdiv_pre_upstream a1 a2
let api_libc_imaxdiv_exec a1 a2 = mk "api_libc_imaxdiv_exec"; M.api_libc_imaxdiv_exec a1 a2
let api_libc_renameat_pre a1 a2 = mk "api_libc_renameat_pre"; M.api_libc_renameat_pre a1 a2
let api_libc_renameat_pre_upstream a1 a2 = mk "api_libc_renameat_pre_upstream"; M.api_libc_renameat_pre_upstream a1 a2
let api_libc_perror_pre a1 = mk "api_libc_perror_pre"; M.api_libc_perror_pre a1
let api_libc_perror_pre_upstream a1 = mk "api_libc_perror_pre_upstream"; M.api_libc_perror_pre_upstream a1
let api_math_f64_classify a1 = mk "api_math_f64_classify"; M.api_math_f64_classify a1
let api_math_f32_classify a1 = mk "api_math_f32_classify"; M.api_math_f32_classify a1
let api_math_frexp_check_post a1 a2 = mk "api_math_frexp_check_post"; M.api_math_frexp_check_post a1 a2
let api_math_frexp_check_post_upstream a1 a2 = mk "api_math_frexp_check_post_upstream"; M.api_math_frexp_check_post_upstream a1 a2
let api_math_frexp_b64_normal_bits a1 = mk "api_math_frexp_b64_normal_bits"; M.api_math_frexp_b64_normal_bits a1
let api_math_fmod_behaviors a1 a2 = mk "api_math_fmod_behaviors"; M.api_math_fmod_behaviors a1 a2
let api_math_fmod_behaviors_upstream a1 a2 = mk "api_math_fmod_behaviors_upstream"; M.api_math_fmod_behaviors_upstream a1 a2
let api_math_sqrt_rounded_post a1 a2 a3 a4 = mk "api_math_sqrt_rounded_post"; M.api_math_sqrt_rounded_post a1 a2 a3 a4
let api_math_sqrt_exact_eq_upstream a1 a2 a3 a4 = mk "api_math_sqrt_exact_eq_upstream"; M.api_math_sqrt_exact_eq_upstream a1 a2 a3 a4
let get_api_math_atan2_assigns () = mk "api_math_atan2_assigns"; M.api_math_atan2_assigns
let get_api_math_atan2_assigns_upstream () = mk "api_math_atan2_assigns_upstream"; M.api_math_atan2_assigns_upstream
let api_math_expf_no_error_guard a1 = mk "api_math_expf_no_error_guard"; M.api_math_expf_no_error_guard a1
let api_math_expf_no_error_guard_upstream a1 = mk "api_math_expf_no_error_guard_upstream"; M.api_math_expf_no_error_guard_upstream a1
let api_math_powf_finite_guard a1 = mk "api_math_powf_finite_guard"; M.api_math_powf_finite_guard a1
let api_math_powf_finite_guard_upstream a1 = mk "api_math_powf_finite_guard_upstream"; M.api_math_powf_finite_guard_upstream a1
let api_math_finite_double a1 = mk "api_math_finite_double"; M.api_math_finite_double a1
let api_math_finite_double_upstream a1 = mk "api_math_finite_double_upstream"; M.api_math_finite_double_upstream a1
let api_math_float_macro_kind a1 = mk "api_math_float_macro_kind"; M.api_math_float_macro_kind a1
let api_math_float_macro_kind_upstream a1 = mk "api_math_float_macro_kind_upstream"; M.api_math_float_macro_kind_upstream a1
let api_fenv_fesetenv a1 = mk "api_fenv_fesetenv"; M.api_fenv_fesetenv a1
let api_fenv_fesetenv_upstream a1 = mk "api_fenv_fesetenv_upstream"; M.api_fenv_fesetenv_upstream a1
let api_fenv_feupdateenv a1 a2 = mk "api_fenv_feupdateenv"; M.api_fenv_feupdateenv a1 a2
let api_fenv_feupdateenv_upstream a1 a2 = mk "api_fenv_feupdateenv_upstream"; M.api_fenv_feupdateenv_upstream a1 a2
let api_fenv_fetestexcept a1 a2 = mk "api_fenv_fetestexcept"; M.api_fenv_fetestexcept a1 a2
let api_fenv_fetestexcept_upstream a1 a2 = mk "api_fenv_fetestexcept_upstream"; M.api_fenv_fetestexcept_upstream a1 a2
let api_atomic_load a1 a2 = mk "api_atomic_load"; M.api_atomic_load a1 a2
let api_atomic_load_upstream a1 a2 = mk "api_atomic_load_upstream"; M.api_atomic_load_upstream a1 a2
let api_atomic_store_size a1 a2 = mk "api_atomic_store_size"; M.api_atomic_store_size a1 a2
let api_atomic_store_size_upstream a1 a2 = mk "api_atomic_store_size_upstream"; M.api_atomic_store_size_upstream a1 a2
let api_atomic_store_postinc a1 = mk "api_atomic_store_postinc"; M.api_atomic_store_postinc a1
let api_atomic_store_postinc_upstream a1 = mk "api_atomic_store_postinc_upstream"; M.api_atomic_store_postinc_upstream a1
let api_atomic_be_cas_bytes a1 a2 = mk "api_atomic_be_cas_bytes"; M.api_atomic_be_cas_bytes a1 a2
let api_atomic_be_cas_bytes_upstream a1 a2 = mk "api_atomic_be_cas_bytes_upstream"; M.api_atomic_be_cas_bytes_upstream a1 a2
let api_atomic_be_bytes_to_z a1 = mk "api_atomic_be_bytes_to_z"; M.api_atomic_be_bytes_to_z a1
let api_atomic_resolve_gcc_sym a1 = mk "api_atomic_resolve_gcc_sym"; M.api_atomic_resolve_gcc_sym a1
let api_atomic_resolve_gcc_sym_upstream a1 = mk "api_atomic_resolve_gcc_sym_upstream"; M.api_atomic_resolve_gcc_sym_upstream a1
let api_posix_strftime_post a1 a2 = mk "api_posix_strftime_post"; M.api_posix_strftime_post a1 a2
let api_posix_strftime_post_upstream a1 a2 = mk "api_posix_strftime_post_upstream"; M.api_posix_strftime_post_upstream a1 a2
let api_posix_clock_gettime_post a1 a2 a3 = mk "api_posix_clock_gettime_post"; M.api_posix_clock_gettime_post a1 a2 a3
let api_posix_clock_gettime_post_upstream a1 a2 = mk "api_posix_clock_gettime_post_upstream"; M.api_posix_clock_gettime_post_upstream a1 a2
let api_posix_timegm_post a1 = mk "api_posix_timegm_post"; M.api_posix_timegm_post a1
let api_posix_timegm_post_upstream a1 = mk "api_posix_timegm_post_upstream"; M.api_posix_timegm_post_upstream a1
let api_posix_ctime_r_assigns a1 = mk "api_posix_ctime_r_assigns"; M.api_posix_ctime_r_assigns a1
let api_posix_ctime_r_assigns_upstream a1 = mk "api_posix_ctime_r_assigns_upstream"; M.api_posix_ctime_r_assigns_upstream a1
let api_posix_setitimer_post a1 a2 = mk "api_posix_setitimer_post"; M.api_posix_setitimer_post a1 a2
let api_posix_setitimer_post_upstream a1 a2 = mk "api_posix_setitimer_post_upstream"; M.api_posix_setitimer_post_upstream a1 a2
let api_posix_recvmsg_post a1 a2 a3 = mk "api_posix_recvmsg_post"; M.api_posix_recvmsg_post a1 a2 a3
let api_posix_recvmsg_post_upstream a1 a2 = mk "api_posix_recvmsg_post_upstream"; M.api_posix_recvmsg_post_upstream a1 a2
let api_posix_accept_assigns a1 a2 a3 a4 a5 = mk "api_posix_accept_assigns"; M.api_posix_accept_assigns a1 a2 a3 a4 a5
let api_posix_accept_assigns_upstream a1 a2 a3 = mk "api_posix_accept_assigns_upstream"; M.api_posix_accept_assigns_upstream a1 a2 a3
let api_posix_getsockname_post a1 a2 a3 = mk "api_posix_getsockname_post"; M.api_posix_getsockname_post a1 a2 a3
let api_posix_getsockname_post_upstream a1 a2 = mk "api_posix_getsockname_post_upstream"; M.api_posix_getsockname_post_upstream a1 a2
let api_posix_recv_post a1 a2 a3 a4 = mk "api_posix_recv_post"; M.api_posix_recv_post a1 a2 a3 a4
let api_posix_recv_post_upstream a1 a2 a3 a4 = mk "api_posix_recv_post_upstream"; M.api_posix_recv_post_upstream a1 a2 a3 a4
let api_posix_getaddrinfo_post a1 = mk "api_posix_getaddrinfo_post"; M.api_posix_getaddrinfo_post a1
let api_posix_getaddrinfo_post_upstream a1 = mk "api_posix_getaddrinfo_post_upstream"; M.api_posix_getaddrinfo_post_upstream a1
let api_posix_dup_post a1 = mk "api_posix_dup_post"; M.api_posix_dup_post a1
let api_posix_dup_post_upstream a1 a2 = mk "api_posix_dup_post_upstream"; M.api_posix_dup_post_upstream a1 a2
let api_posix_getgroups_assigns a1 a2 = mk "api_posix_getgroups_assigns"; M.api_posix_getgroups_assigns a1 a2
let get_api_posix_getgroups_assigns_upstream () = mk "api_posix_getgroups_assigns_upstream"; M.api_posix_getgroups_assigns_upstream
let get_api_posix_getopt_assigns () = mk "api_posix_getopt_assigns"; M.api_posix_getopt_assigns
let get_api_posix_getopt_assigns_upstream () = mk "api_posix_getopt_assigns_upstream"; M.api_posix_getopt_assigns_upstream
let api_posix_getopt_long_pre a1 a2 = mk "api_posix_getopt_long_pre"; M.api_posix_getopt_long_pre a1 a2
let api_posix_getopt_long_pre_upstream a1 a2 = mk "api_posix_getopt_long_pre_upstream"; M.api_posix_getopt_long_pre_upstream a1 a2
let api_posix_pthread_cond_wait_post a1 = mk "api_posix_pthread_cond_wait_post"; M.api_posix_pthread_cond_wait_post a1
let api_posix_pthread_cond_wait_post_upstream a1 = mk "api_posix_pthread_cond_wait_post_upstream"; M.api_posix_pthread_cond_wait_post_upstream a1
let api_posix_pthread_mutex_lock_post a1 = mk "api_posix_pthread_mutex_lock_post"; M.api_posix_pthread_mutex_lock_post a1
let api_posix_pthread_mutex_lock_post_upstream a1 = mk "api_posix_pthread_mutex_lock_post_upstream"; M.api_posix_pthread_mutex_lock_post_upstream a1
let api_posix_pthread_once_assigns a1 a2 = mk "api_posix_pthread_once_assigns"; M.api_posix_pthread_once_assigns a1 a2
let api_posix_pthread_once_assigns_upstream a1 = mk "api_posix_pthread_once_assigns_upstream"; M.api_posix_pthread_once_assigns_upstream a1
let api_posix_pthread_sigmask_post a1 = mk "api_posix_pthread_sigmask_post"; M.api_posix_pthread_sigmask_post a1
let api_posix_pthread_sigmask_post_upstream a1 = mk "api_posix_pthread_sigmask_post_upstream"; M.api_posix_pthread_sigmask_post_upstream a1
let api_posix_msgrcv_assigns a1 a2 = mk "api_posix_msgrcv_assigns"; M.api_posix_msgrcv_assigns a1 a2
let api_posix_msgrcv_assigns_upstream a1 a2 = mk "api_posix_msgrcv_assigns_upstream"; M.api_posix_msgrcv_assigns_upstream a1 a2
let api_posix_utimensat_assigns a1 = mk "api_posix_utimensat_assigns"; M.api_posix_utimensat_assigns a1
let api_posix_utimensat_assigns_upstream a1 = mk "api_posix_utimensat_assigns_upstream"; M.api_posix_utimensat_assigns_upstream a1
let api_posix_waitpid_post a1 a2 a3 = mk "api_posix_waitpid_post"; M.api_posix_waitpid_post a1 a2 a3
let api_posix_waitpid_post_upstream a1 a2 a3 = mk "api_posix_waitpid_post_upstream"; M.api_posix_waitpid_post_upstream a1 a2 a3
let api_posix_sendfile_post a1 a2 = mk "api_posix_sendfile_post"; M.api_posix_sendfile_post a1 a2
let api_posix_sendfile_post_upstream a1 a2 = mk "api_posix_sendfile_post_upstream"; M.api_posix_sendfile_post_upstream a1 a2
let api_posix_pselect_const_pre a1 a2 a3 a4 = mk "api_posix_pselect_const_pre"; M.api_posix_pselect_const_pre a1 a2 a3 a4
let api_posix_pselect_const_pre_upstream a1 a2 a3 a4 = mk "api_posix_pselect_const_pre_upstream"; M.api_posix_pselect_const_pre_upstream a1 a2 a3 a4
let api_posix_setrlimit_assigns a1 = mk "api_posix_setrlimit_assigns"; M.api_posix_setrlimit_assigns a1
let api_posix_setrlimit_assigns_upstream a1 a2 = mk "api_posix_setrlimit_assigns_upstream"; M.api_posix_setrlimit_assigns_upstream a1 a2
let api_libc_strlcat_post a1 a2 a3 a4 a5 = mk "api_libc_strlcat_post"; M.api_libc_strlcat_post a1 a2 a3 a4 a5
let api_libc_strlcat_post_upstream a1 a2 a3 a4 a5 = mk "api_libc_strlcat_post_upstream"; M.api_libc_strlcat_post_upstream a1 a2 a3 a4 a5
let get_api_libc_pclose_assigns () = mk "api_libc_pclose_assigns"; M.api_libc_pclose_assigns
let get_api_libc_pclose_assigns_upstream () = mk "api_libc_pclose_assigns_upstream"; M.api_libc_pclose_assigns_upstream
let api_libc_realpath_disjoint_ok a1 a2 a3 = mk "api_libc_realpath_disjoint_ok"; M.api_libc_realpath_disjoint_ok a1 a2 a3
let api_libc_realpath_disjoint_ok_upstream a1 a2 a3 = mk "api_libc_realpath_disjoint_ok_upstream"; M.api_libc_realpath_disjoint_ok_upstream a1 a2 a3
let api_libc_freopen_post a1 a2 = mk "api_libc_freopen_post"; M.api_libc_freopen_post a1 a2
let api_libc_freopen_post_upstream a1 a2 = mk "api_libc_freopen_post_upstream"; M.api_libc_freopen_post_upstream a1 a2
let api_libc_iconv_assigns a1 = mk "api_libc_iconv_assigns"; M.api_libc_iconv_assigns a1
let api_libc_iconv_assigns_upstream a1 = mk "api_libc_iconv_assigns_upstream"; M.api_libc_iconv_assigns_upstream a1
let api_libc_format_length_reads a1 a2 = mk "api_libc_format_length_reads"; M.api_libc_format_length_reads a1 a2
let api_libc_format_length_reads_upstream a1 a2 = mk "api_libc_format_length_reads_upstream"; M.api_libc_format_length_reads_upstream a1 a2
let api_libc_wformat_length_reads a1 a2 = mk "api_libc_wformat_length_reads"; M.api_libc_wformat_length_reads a1 a2
let api_libc_wformat_length_reads_upstream a1 a2 = mk "api_libc_wformat_length_reads_upstream"; M.api_libc_wformat_length_reads_upstream a1 a2

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

let z = BigZ.of_int
let zs = BigZ.of_string
let zhex s = BigZ.of_string ("0x" ^ s)
let bs s = List.init (String.length s) (fun i -> z (Char.code s.[i]))
let zlist_eq a b = List.length a = List.length b && List.for_all2 BigZ.equal a b

let json_escape s =
  let buf = Buffer.create (String.length s + 8) in
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string buf "\\\""
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | '\r' -> Buffer.add_string buf "\\r"
      | '\t' -> Buffer.add_string buf "\\t"
      | c when Char.code c < 0x20 || Char.code c >= 0x7f ->
          Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char buf c)
    s;
  Buffer.contents buf

let js s = "\"" ^ json_escape s ^ "\""
let fails = ref []
let fail msg = fails := msg :: !fails
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let reseed k = Random.init ((seed * 7919) + k)
let ri lo hi = lo + Random.int (hi - lo + 1)
let pick l = List.nth l (Random.int (List.length l))

let f64_dbl_max = zs "9218868437227405311"
let f64_neg_two = zs "13835058055282163712"
let f64_pos_two = zs "4611686018427387904"
let f64_neg_half = zs "13826050856027422720"
let f64_pos_half = zs "4602678819172646912"
let f64_pos_inf = zs "9218868437227405312"
let f64_qnan = zs "9221120237041090560"
let f32_expf_underflow = zs "3274712040" (* -0x1.9fe368p6f = 0xC32FF1B4? computed below *)

(* ------------------------------------------------------------------ *)
(* 1. Part A C99/POSIX oracle replay (all 49 lines)                    *)
(* ------------------------------------------------------------------ *)

type oracle_cands = {
  o_scanf_dir : scanf_spec -> arg_dir;
  o_static_str : global_format_var -> bstring option;
  o_type_lm : length_modifier -> scanf_conv -> c_int_kind option;
  o_expand_destr : prog_stmts -> stmt_id list -> stmt_id -> stmt_id -> stmt_id -> prog_stmts * stmt_id list;
  o_print_stmt : c_stmt -> c_tok list;
  o_encode_str : bstring -> bstring;
  o_memset_post : BigZ.t list -> BigZ.t -> bool;
  o_strcasecmp : bstring -> bstring -> BigZ.t;
  o_isblank : BigZ.t -> BigZ.t;
  o_frexp_post : BigZ.t -> BigZ.t -> bool;
  o_finite_dbl : BigZ.t -> bool;
  o_atomic_load : c_int_kind -> BigZ.t -> BigZ.t;
  o_strftime_post : BigZ.t -> BigZ.t -> bool;
  o_recv_post : BigZ.t -> BigZ.t -> BigZ.t -> BigZ.t -> bool;
}

let verified_cands = {
  o_scanf_dir = api_var_scanf_arg_dir;
  o_static_str = api_var_static_string;
  o_type_lm = api_var_type_int_lm;
  o_expand_destr = api_ana_expand_destructors;
  o_print_stmt = api_print_c_stmt;
  o_encode_str = api_encode_c_string;
  o_memset_post = api_libc_memset_post;
  o_strcasecmp = api_libc_strcasecmp;
  o_isblank = api_libc_isblank;
  o_frexp_post = api_math_frexp_check_post;
  o_finite_dbl = api_math_finite_double;
  o_atomic_load = api_atomic_load;
  o_strftime_post = api_posix_strftime_post;
  o_recv_post = api_posix_recv_post;
}

let oracle_by_kind : (string, int) Hashtbl.t = Hashtbl.create 32

let family_of_tag tag =
  if String.length tag >= 4 && String.sub tag 0 4 = "VAR_" then "variadic"
  else if String.length tag >= 4 && String.sub tag 0 4 = "ANA_" then "analysis"
  else if String.length tag >= 6 && String.sub tag 0 6 = "PRINT_" then "printing"
  else if String.length tag >= 10 && String.sub tag 0 10 = "LIBC_CORE_" then "libc_core"
  else if String.length tag >= 10 && String.sub tag 0 10 = "LIBC_MATH_" then "libc_math"
  else if String.length tag >= 10 && String.sub tag 0 10 = "LIBC_FENV_" then "libc_math"
  else if String.length tag >= 12 && String.sub tag 0 12 = "LIBC_ATOMIC_" then "libc_math"
  else if String.length tag >= 11 && String.sub tag 0 11 = "LIBC_POSIX_" then "libc_posix"
  else "other"

let oracle_replay ~record_kinds c file =
  let ic = open_in file in
  let n = ref 0 and bad = ref 0 in
  let count tag =
    if record_kinds then (
      let k = family_of_tag tag in
      Hashtbl.replace oracle_by_kind k (1 + try Hashtbl.find oracle_by_kind k with Not_found -> 0))
  in
  let destr_prog =
    [
      { st_id = z 1; st_labels = [ LCase (z 1) ]; st_kind = SKAssign (z 42) };
      { st_id = z 2; st_labels = [ LDefault ]; st_kind = SKJump (z 99) };
      { st_id = z 3; st_labels = []; st_kind = SKAssign (z 1) };
    ]
  in
  (try
     while true do
       let line = input_line ic in
       incr n;
       let toks = String.split_on_char ' ' line in
       let ok =
         match toks with
         | [ "VAR_SCANSET"; r1; b0; b1; nul ] ->
             count "VAR_SCANSET";
             let spec = { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_brackets (bs "a-z") } in
             r1 = "1" && b0 = "h" && b1 = "e" && nul = "0"
             && c.o_scanf_dir spec = ArgOutArray
         | [ "VAR_SCAN_4C"; r2; b0; b1; b3 ] ->
             count "VAR_SCAN_4C";
             let spec = { ss_suppress = false; ss_width = Some (z 4); ss_lm = LMNone; ss_conv = SC_c } in
             r2 = "1" && b0 = "h" && b1 = "e" && b3 = "l"
             && c.o_scanf_dir spec = ArgOutArray
         | [ "VAR_SCAN_1C"; r3; b0; b1 ] ->
             count "VAR_SCAN_1C";
             let spec = { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_c } in
             r3 = "1" && b0 = "h" && b1 = "Z"
             && c.o_scanf_dir spec = ArgOut
         | [ "VAR_MUTFMT"; mr1; mx; mr2; mn ] ->
             count "VAR_MUTFMT";
             let gfv = { gfv_qual = { cq_const = false; cq_volatile = false }; gfv_init = Some (bs "abcd") } in
             mr1 = "1" && mx = "42" && mr2 = "2" && mn = "2"
             && c.o_static_str gfv = None
         | [ "VAR_NEGPREC"; neg_n; zero_n ] ->
             count "VAR_NEGPREC";
             let ok_buf = { csb_non_null = true; csb_readable_len = z 6; csb_nul_pos = Some (z 5) } in
             neg_n = "5" && zero_n = "0"
             && api_var_printf_s_precond ok_buf (Some (z (-1)))
             && api_var_printf_s_precond ok_buf (Some (z 0))
         | [ "VAR_SCAN_FAIL"; sf; sent ] ->
             count "VAR_SCAN_FAIL";
             sf = "0" && sent = "77"
             && api_var_scanf_ensures_init (z 0) (z 0) false
         | [ "VAR_VASTART_PROMO"; sc; uc; dbits ] ->
             count "VAR_VASTART_PROMO";
             sc = "-5" && uc = "65" && dbits = "4000000000000000"
             && api_var_default_arg_promote (VTInt CIKSChar) = VTInt CIKInt
             && api_var_default_arg_promote (VTInt CIKUChar) = VTInt CIKInt
             && api_var_default_arg_promote (VTFloat CFKFloat) = VTFloat CFKDouble
         | [ "VAR_ZD_SIGNED"; ok_s; s1; s2 ] ->
             count "VAR_ZD_SIGNED";
             ok_s = "1" && s1 = "42" && s2 = "-7"
             && (match c.o_type_lm LMz SC_d with Some k -> c_int_signed k | None -> false)
         | [ "VAR_FUNPTR_SSCANF"; fpr; fpx ] ->
             count "VAR_FUNPTR_SSCANF";
             fpr = "1" && fpx = "42"
             && (match api_var_funptr_compat VFFormatFun [ VTPtr (VTInt CIKChar) ] (VTInt CIKInt) with
                | KErr _ -> true | KOk _ -> false)
         | [ "VAR_SWPRINTF_WCHAR"; wr; w0 ] ->
             count "VAR_SWPRINTF_WCHAR";
             wr = "1" && w0 = "256"
             && snd (api_var_buffer_get [ z 256 ] 0) = 1
         | [ "ANA_VLA_SWITCH_DEF"; rv ] ->
             count "ANA_VLA_SWITCH_DEF";
             let p', cases' = c.o_expand_destr destr_prog [ z 1; z 2 ] (z 2) (z 10) (z 100) in
             rv = "0" && BigZ.equal (api_ana_switch_dispatch p' cases' (z 3) (z 0)) (z 10)
         | [ "ANA_VLA_SWITCH_CASE"; rv ] ->
             count "ANA_VLA_SWITCH_CASE";
             let p', cases' = c.o_expand_destr destr_prog [ z 1; z 2 ] (z 1) (z 10) (z 100) in
             rv = "0" && BigZ.equal (api_ana_switch_dispatch p' cases' (z 3) (z 1)) (z 10)
         | [ "ANA_SEQ_CTRL"; sum_s; sx ] ->
             count "ANA_SEQ_CTRL";
             let lv_f = LVar (z 1, false, OField (z 1, true, true, false, ONoOffset)) in
             let lv_p = LMem (z 10, ONoOffset) in
             sum_s = "3" && sx = "2" && api_ana_may_overlap_lval lv_f lv_p
         | [ "ANA_BITFIELD_VOL"; br; off_s; sz_s ] ->
             count "ANA_BITFIELD_VOL";
             let bf_fields =
               [
                 { bf_id = z 1; bf_off = z 0; bf_width = z 3; bf_typ_bits = z 8; bf_is_bitfield = true; bf_volatile = false; bf_elem_bits = z 0; bf_array_len = z 0 };
                 { bf_id = z 2; bf_off = z 3; bf_width = z 5; bf_typ_bits = z 8; bf_is_bitfield = true; bf_volatile = true; bf_elem_bits = z 0; bf_array_len = z 0 };
               ]
             in
             br = "0" && off_s = "4" && sz_s = "8"
             && api_ana_find_offset bf_fields (z 0) (z 8) = None
         | [ "ANA_STRUCT_PAD"; off_s; sz_s ] ->
             count "ANA_STRUCT_PAD";
             let sz, al = api_ana_struct_size_aligned [ (z 1, z 1); (z 4, z 4) ] in
             off_s = "4" && sz_s = "8" && BigZ.equal al (z 4) && BigZ.equal sz (z 8)
         | [ "ANA_CYCLIC_CG"; rv ] ->
             count "ANA_CYCLIC_CG";
             let edges = [ (z 1, z 3); (z 1, z 5); (z 2, z 4); (z 3, z 4); (z 4, z 5); (z 5, z 3) ] in
             let order = [ z 1; z 2; z 3; z 4; z 5 ] in
             let init =
               [
                 (z 1, { sg_is_root = true; sg_root = z 1 });
                 (z 2, { sg_is_root = true; sg_root = z 2 });
                 (z 3, { sg_is_root = false; sg_root = z 1 });
                 (z 4, { sg_is_root = false; sg_root = z 2 });
                 (z 5, { sg_is_root = false; sg_root = z 1 });
               ]
             in
             rv = "3" && (api_ana_service_graph_compute edges order init (z 3)).sg_is_root
         | [ "ANA_LOGIC_DEPS"; gv; hpok ] ->
             count "ANA_LOGIC_DEPS";
             let p = APAnd (APEq (ATApp ([ LHere ], ATNil), ATConst (z 42)), APValid (LHere, ATLval (z 5, z 0))) in
             let ds = api_ana_logic_deps_pred p in
             gv = "42" && hpok = "1" && ds.ds_zone = DepTop && ds.ds_alloc
         | [ "PRINT_DANGLING_ELSE"; r0; r1; r2; r3 ] ->
             count "PRINT_DANGLING_ELSE";
             let inner_if = CSIf (z 3, CBCons (CSBreak, CBNil), CBNil) in
             let loop_s = CSLoop (false, z 2, CBCons (inner_if, CBNil)) in
             let stmt = CSIf (z 1, CBCons (loop_s, CBNil), CBCons (CSAssign (z 2), CBNil)) in
             r0 = "2" && r1 = "2" && r2 = "0" && r3 = "0"
             && api_parse_c_stmt (c.o_print_stmt stmt) = KOk stmt
         | [ "PRINT_DIV_REAL_INT"; rbits; idiv ] ->
             count "PRINT_DIV_REAL_INT";
             let t = LTBin (LBDiv, LTCoerce (LTReal, LTVar (z 0, LTInt)), LTVar (z 1, LTInt)) in
             let toks = api_print_lterm false t in
             rbits = "3ff8000000000000" && idiv = "1"
             && (match api_parse_lterm [ (z 0, LTInt); (z 1, LTInt) ] toks with
                | KOk t' ->
                    let rn, rd = api_eval_lterm [ (z 0, z 3); (z 1, z 2) ] t' in
                    BigZ.equal (BigZ.mul rn (z 2)) (BigZ.mul (z 3) rd)
                | KErr _ -> false)
         | [ "PRINT_C_ESCAPES"; e0; e1; e2; e3; e4; e5 ] ->
             count "PRINT_C_ESCAPES";
             let bytes = [ zs e0; zs e1; zs e2; zs e3; zs e4; zs e5 ] in
             zlist_eq bytes [ z 11; z 27; z 9; z 23; z 7; z 9 ]
             && api_decode_c_string (c.o_encode_str bytes) = KOk bytes
         | [ "PRINT_INT_LITS"; i0; i1; i2; i3; i4 ] ->
             count "PRINT_INT_LITS";
             i0 = "42" && i1 = "63" && i2 = "255" && i3 = "2147483647" && i4 = "4294967295"
             && api_c_int_in_range CIKInt (zs i3)
             && api_c_int_in_range CIKUInt (zs i4)
         | [ "PRINT_FLOAT_LITS"; f0; f1; f2 ] ->
             count "PRINT_FLOAT_LITS";
             f0 = "3ff0000000000000" && f1 = "3e800000" && f2 = "401f000000000000"
             && api_math_f64_classify (zhex f0) = FPNormal
             && api_math_f32_classify (zhex f1) = FPNormal
             && api_math_f64_classify (zhex f2) = FPNormal
         | [ "LIBC_CORE_MEMSET_MEMCHR"; b0; idx ] ->
             count "LIBC_CORE_MEMSET_MEMCHR";
             let buf = api_libc_memset 4 (z 255) in
             b0 = "255" && idx = "0"
             && c.o_memset_post buf (z 255)
             && api_libc_memchr_idx buf (z 255) = Some 0
         | [ "LIBC_CORE_UNGETC_FTELL"; ug; pok; eok ] ->
             count "LIBC_CORE_UNGETC_FTELL";
             ug = "65" && pok = "1" && eok = "1"
             && api_libc_ungetc_post (z 0x141) (z 65)
             && api_libc_ftell_post (z 0) (z 0) (z 0)
         | [ "LIBC_CORE_STRNCPY_STRNCAT"; l1; l2 ] ->
             count "LIBC_CORE_STRNCPY_STRNCAT";
             l1 = "4" && l2 = "6"
             && BigZ.equal (api_libc_strnlen (z 4) (z 4)) (z 4)
             && BigZ.equal (api_libc_strncat_len (z 2) (z 4) (z 4)) (z 6)
         | [ "LIBC_CORE_STRTO"; ovf; noconv ] ->
             count "LIBC_CORE_STRTO";
             ovf = "1" && noconv = "1"
             && api_zone_mem lOC_ERRNO (z 0) (api_libc_strtod_assigns true)
             && api_libc_strtol_cannot_convert_post (z 0) (z 0) (z 0) true (z 100) (z 100)
         | [ "LIBC_CORE_NRAND48_STRERROR"; s48; ediff ] ->
             count "LIBC_CORE_NRAND48_STRERROR";
             s48 = "1" && ediff = "1"
             && api_zone_mem lOC_XSUBI (z 0) (api_libc5_assigns FnRand48 (z 3))
             && api_zone_mem lOC_FC_STRERROR (z 0) (api_libc5_assigns FnStrerror (z 1))
         | [ "LIBC_CORE_STRCASECMP"; s1; s2; s3 ] ->
             count "LIBC_CORE_STRCASECMP";
             s1 = "-1" && s2 = "1" && s3 = "0"
             && BigZ.lt (c.o_strcasecmp (bs "a") (bs "b")) BigZ.zero
             && BigZ.gt (c.o_strcasecmp (bs "b") (bs "a")) BigZ.zero
             && BigZ.equal (c.o_strcasecmp (bs "AbC") (bs "aBc")) BigZ.zero
         | [ "LIBC_CORE_ISBLANK"; b0; b1; b2; b3 ] ->
             count "LIBC_CORE_ISBLANK";
             b0 = "1" && b1 = "1" && b2 = "0" && b3 = "0"
             && (not (BigZ.equal (c.o_isblank (z 32)) BigZ.zero))
             && (not (BigZ.equal (c.o_isblank (z 9)) BigZ.zero))
             && BigZ.equal (c.o_isblank (z 10)) BigZ.zero
             && BigZ.equal (c.o_isblank (z 13)) BigZ.zero
         | [ "LIBC_CORE_IMAXDIV"; q0; r0; q1; r1 ] ->
             count "LIBC_CORE_IMAXDIV";
             q0 = "0" && r0 = "0" && q1 = "-3" && r1 = "1"
             && api_libc_imaxdiv_pre (z 0) (z (-1))
             && api_libc_imaxdiv_exec (z 0) (z (-1)) = KOk (z 0, z 0)
             && api_libc_imaxdiv_exec (z 7) (z (-2)) = KOk (z (-3), z 1)
         | [ "LIBC_CORE_SCANF_PCT"; sr1; sx; sr2; sy; sr3; sfv ] ->
             count "LIBC_CORE_SCANF_PCT";
             sr1 = "1" && sx = "42" && sr2 = "1" && sy = "99" && sr3 = "1" && sfv = "3fc00000"
             && (match api_libc_scanf_exec [ SSpecPercent; SSpecInt false ] [ SATIntPtr ] 1 with
                | ScanfOk (a, 1, _) -> BigZ.equal a (z 1)
                | _ -> false)
         | [ "LIBC_MATH_FREXP_NEG"; bits; exp_s ] ->
             count "LIBC_MATH_FREXP_NEG";
             let rb, e = api_math_frexp_b64_normal_bits f64_neg_two in
             bits = "bfe0000000000000" && exp_s = "2"
             && BigZ.equal rb (zhex bits) && BigZ.equal e (z 2)
             && c.o_frexp_post f64_neg_two rb
         | [ "LIBC_MATH_FREXP_POS"; bits; exp_s ] ->
             count "LIBC_MATH_FREXP_POS";
             let rb, e = api_math_frexp_b64_normal_bits f64_pos_two in
             bits = "3fe0000000000000" && exp_s = "2"
             && BigZ.equal rb (zhex bits) && BigZ.equal e (z 2)
             && c.o_frexp_post f64_pos_two rb
         | [ "LIBC_MATH_FMOD"; n1; e1; n2; e2; bits ] ->
             count "LIBC_MATH_FMOD";
             n1 = "1" && e1 = "0" && n2 = "1" && e2 = "0" && bits = "3ff0000000000000"
             && api_math_fmod_behaviors FPNaN FPZero = [ FmodNanArg ]
             && api_math_fmod_behaviors FPInf FPNaN = [ FmodNanArg ]
             && api_math_fmod_behaviors FPNormal FPNormal = [ FmodNormal ]
         | [ "LIBC_MATH_SQRTF2"; bits ] ->
             count "LIBC_MATH_SQRTF2";
             bits = "3fb504f3"
             && api_math_f32_classify (zhex bits) = FPNormal
             && api_math_sqrt_rounded_post (z 2) (z 1) (z 11863283) (z 8388608)
         | [ "LIBC_MATH_SQRT2"; bits ] ->
             count "LIBC_MATH_SQRT2";
             bits = "3ff6a09e667f3bcd"
             && api_math_f64_classify (zhex bits) = FPNormal
             && api_math_sqrt_rounded_post (z 2) (z 1)
                  (BigZ.of_string "6369051672525773") (BigZ.of_string "4503599627370496")
         | [ "LIBC_MATH_SQRT4"; bits ] ->
             count "LIBC_MATH_SQRT4";
             bits = "4000000000000000"
             && api_math_sqrt_exact_eq_upstream (z 4) (z 1) (z 2) (z 1)
             && api_math_sqrt_rounded_post (z 4) (z 1) (z 2) (z 1)
         | [ "LIBC_MATH_ERRNO_POWF"; a_ok; e_ok; p_ok ] ->
             count "LIBC_MATH_ERRNO_POWF";
             a_ok = "1" && e_ok = "1" && p_ok = "1"
             && api_zone_mem lOC_ERRNO (z 0) (get_api_math_atan2_assigns ())
             && not (api_math_powf_finite_guard (z 132))
         | [ "LIBC_MATH_FINITE_DBLMAX"; fd; f1; flt_sz; mant_dig ] ->
             count "LIBC_MATH_FINITE_DBLMAX";
             fd = "1" && f1 = "1" && flt_sz = "4" && mant_dig = "53"
             && c.o_finite_dbl f64_dbl_max
             && BigZ.equal (c_float_size (api_math_float_macro_kind FM_FLT_MAX)) (z 4)
         | [ "LIBC_FENV_DFL"; fdfl; fupd; ft0; fdbz; fovf ] ->
             count "LIBC_FENV_DFL";
             fdfl = "0" && fupd = "0" && ft0 = "0" && fdbz = "1" && fovf = "0"
             && api_fenv_fesetenv FenvDflSentinel = KOk fE_DEFAULT_STATE
             && api_fenv_feupdateenv (z 0) FenvDflSentinel = KOk fE_DEFAULT_STATE
             && BigZ.equal (api_fenv_fetestexcept (z 4) (z 0)) BigZ.zero
         | [ "LIBC_ATOMIC_LOAD_SIGNED"; is_neg; lv; adv; a0; a1 ] ->
             count "LIBC_ATOMIC_LOAD_SIGNED";
             is_neg = "1" && lv = "-1" && adv = "1" && a0 = "99" && a1 = "20"
             && BigZ.equal (c.o_atomic_load CIKInt (zs "4294967295")) (z (-1))
             && api_atomic_store_postinc (z 0) = (z 1, z 0)
         | [ "LIBC_POSIX_STRFTIME"; n0; n1; yr ] ->
             count "LIBC_POSIX_STRFTIME";
             n0 = "0" && n1 = "4" && yr = "2020"
             && c.o_strftime_post (z 0) (z 0)
             && c.o_strftime_post (z 16) (z 4)
         | [ "LIBC_POSIX_CLOCK"; cr1; cr2; einv ] ->
             count "LIBC_POSIX_CLOCK";
             cr1 = "0" && cr2 = "-1" && einv = "1"
             && api_posix_clock_gettime_post cLOCK_PROCESS_CPUTIME_ID (z 0) (z 0)
             && api_posix_clock_gettime_post (z 9999) (z (-1)) eINVAL
         | [ "LIBC_POSIX_CTIME_R"; nonnull; b1 ] ->
             count "LIBC_POSIX_CTIME_R";
             nonnull = "1" && b1 = "104"
             && api_zone_mem (z 10) (z 1) (api_posix_ctime_r_assigns (z 10))
         | [ "LIBC_POSIX_DUP"; dl ] ->
             count "LIBC_POSIX_DUP";
             dl = "1" && api_posix_dup_post (z 3)
         | [ "LIBC_POSIX_RECV_TRUNC"; rm_n; rt_n ] ->
             count "LIBC_POSIX_RECV_TRUNC";
             rm_n = "10" && rt_n = "20"
             && api_posix_recvmsg_post [ z 16 ] false (z 10)
             && c.o_recv_post (z 4) mSG_TRUNC (z 20) (z 4)
         | [ "LIBC_POSIX_GETSOCKNAME"; gsn_r; gsn_len ] ->
             count "LIBC_POSIX_GETSOCKNAME";
             gsn_r = "0" && gsn_len = "16"
             && api_posix_getsockname_post (z 4) (z 16) (z 4)
         | [ "LIBC_POSIX_MSGRCV"; mn; mt; m0 ] ->
             count "LIBC_POSIX_MSGRCV";
             mn = "4" && mt = "7" && m0 = "88"
             && api_zone_mem (z 100) (z 8) (api_posix_msgrcv_assigns (z 100) (z 4))
         | [ "LIBC_POSIX_WAITPID"; w0; w1; wc ] ->
             count "LIBC_POSIX_WAITPID";
             w0 = "0" && w1 = "1" && wc = "0"
             && api_posix_waitpid_post (z 0) false false
             && api_posix_waitpid_post (z 42) false true
         | _ -> false
       in
       if not ok then (
         incr bad;
         if record_kinds then fail ("oracle line mismatch: " ^ line))
     done
   with End_of_file -> close_in ic);
  (!n, !bad)

(* ------------------------------------------------------------------ *)
(* 2. All 38 live-defect model witnesses (KSA_VAR_01..KSA_POSIX_05)    *)
(* ------------------------------------------------------------------ *)

let witnesses () =
  (* Pillar 1: Variadic (KSA_VAR_01..06) *)
  let s_brackets = { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_brackets (bs "a-z") } in
  let s_4c = { ss_suppress = false; ss_width = Some (z 4); ss_lm = LMNone; ss_conv = SC_c } in
  let var01 =
    api_var_scanf_arg_dir s_brackets = ArgOutArray
    && api_var_scanf_arg_dir_upstream s_brackets = ArgOut
    && api_var_scanf_arg_dir s_4c = ArgOutArray
    && api_var_scanf_arg_dir_upstream s_4c = ArgOut
    && api_var_type_scanf_format [ s_brackets ] = [ (s_brackets, ArgOutArray) ]
    && api_var_infer_scanf_spec (VTPtr (VTInt CIKChar)) = KOk (VTPtr (VTInt CIKChar), ArgOutArray)
    && api_var_infer_scanf_spec_upstream (VTPtr (VTInt CIKChar)) <> KOk (VTPtr (VTInt CIKChar), ArgOutArray)
  in
  let mut_gfv = { gfv_qual = { cq_const = false; cq_volatile = false }; gfv_init = Some (bs "abcd") } in
  let const_gfv = { gfv_qual = { cq_const = true; cq_volatile = false }; gfv_init = Some (bs "%d") } in
  let var02 =
    api_var_static_string mut_gfv = None
    && api_var_static_string_upstream mut_gfv = Some (bs "abcd")
    && api_var_static_string const_gfv = Some (bs "%d")
  in
  let null_buf = { csb_non_null = false; csb_readable_len = z 0; csb_nul_pos = None } in
  let var03 =
    api_var_printf_s_precond null_buf (Some (z (-1))) = false
    && api_var_printf_s_precond_upstream null_buf (Some (z (-1))) = true
    && api_var_parse_precision_literal (z (-1)) = KErr KErrInvalidFormat
    && api_var_parse_precision_literal_upstream (z (-1)) <> KErr KErrInvalidFormat
    && api_var_scanf_ensures_init (z 0) (z 0) false = true
    && api_var_scanf_ensures_init_upstream false = false
    && api_var_printf_s_precond_plan (PInt (z (-1))) = VPlanValidReadString
    && api_var_printf_s_precond_plan (PInt (z 3)) = VPlanValidReadNStringConst (z 3)
    && api_var_printf_s_precond_plan PStar =
         VPlanAnd (VPlanOr (VPlanPrecLtZero, VPlanValidReadNStringDyn),
                   VPlanOr (VPlanPrecGeZero, VPlanValidReadString))
    && api_var_scanf_init_plan true false true (z 0) = (None, z 0)
    && api_var_scanf_init_plan true false false (z 0) =
         (Some (VPlanOr (VPlanResLe (z 0), VPlanInitialized)), z 1)
  in
  let var04 =
    snd (api_var_buffer_get [ z 256 ] 0) = 1
    && snd (api_var_buffer_get_upstream [ z 256 ] 0) = 0
    && api_var_parse_scanset (bs "abc") 0 = KErr KErrInvalidFormat
    && api_var_parse_scanset_upstream (bs "abc") 0 <> KErr KErrInvalidFormat
    && (match api_var_parse_scanf_spec (bs "4d") with KOk (s, []) -> s.ss_conv = SC_d | _ -> false)
    && api_var_format_of_ikind CIKInt128 <> KErr KErrCrash
    && api_var_format_of_ikind_upstream CIKInt128 = KErr KErrCrash
  in
  let ghost_formals =
    [
      { vf_id = z 1; vf_is_ghost = false; vf_ty = VTInt CIKInt };
      { vf_id = vPAR_ID; vf_is_ghost = false; vf_ty = vPAR_TYPE };
      { vf_id = z 2; vf_is_ghost = true; vf_ty = vPAR_TYPE };
    ]
  in
  let var05 =
    (match api_var_va_start_find_vpar ghost_formals with KOk vf -> BigZ.equal vf.vf_id vPAR_ID | KErr _ -> false)
    && (match api_var_va_start_find_vpar_upstream ghost_formals with KOk vf -> BigZ.equal vf.vf_id (z 2) | KErr _ -> false)
  in
  let var06 =
    (match api_var_type_int_lm LMz SC_d with Some k -> c_int_signed k | None -> false)
    && (match api_var_type_int_lm_upstream LMz SC_d with Some k -> not (c_int_signed k) | None -> false)
    && (match api_var_funptr_compat VFFormatFun [ VTPtr (VTInt CIKChar) ] (VTInt CIKInt) with KErr _ -> true | KOk _ -> false)
    && (match api_var_funptr_compat_upstream VFFormatFun [ VTPtr (VTInt CIKChar) ] (VTInt CIKInt) with
       | KOk (s1, s2) -> s1 <> s2 | KErr _ -> false)
    && api_var_dispatch_overload OvfOpen [ VTPtr (VTInt CIKChar); VTInt CIKInt ] = KOk OvOpen2
  in

  (* Pillar 2: Shared Kernel Analyses (KSA_ANA_01..06) *)
  let destr_prog =
    [
      { st_id = z 1; st_labels = [ LCase (z 1) ]; st_kind = SKAssign (z 42) };
      { st_id = z 2; st_labels = [ LDefault ]; st_kind = SKJump (z 99) };
      { st_id = z 3; st_labels = []; st_kind = SKAssign (z 1) };
    ]
  in
  let p_v, c_v = api_ana_expand_destructors destr_prog [ z 1; z 2 ] (z 2) (z 10) (z 100) in
  let p_u, c_u = api_ana_expand_destructors_upstream destr_prog [ z 1; z 2 ] (z 2) (z 10) (z 100) in
  let ana01 =
    BigZ.equal (api_ana_switch_dispatch p_v c_v (z 3) (z 0)) (z 10)
    && BigZ.equal (api_ana_switch_dispatch p_u c_u (z 3) (z 0)) (z 3)
  in
  let lv_field = LVar (z 1, false, OField (z 1, true, true, false, ONoOffset)) in
  let lv_mem = LMem (z 10, ONoOffset) in
  let ma1 = { ma_lval = lv_field; ma_kind = AWrite; ma_val = z 1 } in
  let ma2 = { ma_lval = lv_mem; ma_kind = AWrite; ma_val = z 2 } in
  let ana02 =
    api_ana_may_overlap_lval lv_field lv_mem
    && not (api_ana_may_overlap_lval_upstream lv_field lv_mem)
    && api_ana_has_unseq_conflict ma1 ma2
    && not (api_ana_has_unseq_conflict_upstream ma1 ma2)
  in
  let pad_fields =
    [
      { bf_id = z 1; bf_off = z 0; bf_width = z 8; bf_typ_bits = z 8; bf_is_bitfield = false; bf_volatile = false; bf_elem_bits = z 0; bf_array_len = z 0 };
      { bf_id = z 2; bf_off = z 32; bf_width = z 32; bf_typ_bits = z 32; bf_is_bitfield = false; bf_volatile = false; bf_elem_bits = z 8; bf_array_len = z 4 };
    ]
  in
  let ana03 =
    api_ana_find_offset pad_fields (z 8) (z 8) = None
    && api_ana_find_offset_upstream pad_fields (z 8) (z 8) = Some (MFieldIndex (z 2, z (-3), false))
  in
  let sg_edges = [ (z 1, z 3); (z 1, z 5); (z 2, z 4); (z 3, z 4); (z 4, z 5); (z 5, z 3) ] in
  let sg_order = [ z 1; z 2; z 3; z 4; z 5 ] in
  let sg_init =
    [
      (z 1, { sg_is_root = true; sg_root = z 1 });
      (z 2, { sg_is_root = true; sg_root = z 2 });
      (z 3, { sg_is_root = false; sg_root = z 1 });
      (z 4, { sg_is_root = false; sg_root = z 2 });
      (z 5, { sg_is_root = false; sg_root = z 1 });
    ]
  in
  let ana04 =
    (api_ana_service_graph_compute sg_edges sg_order sg_init (z 3)).sg_is_root
    && not (api_ana_service_graph_compute_upstream sg_edges sg_order sg_init (z 3)).sg_is_root
  in
  let exn_stack =
    [
      { cf_typed = []; cf_catch_all = Some (z 10) };
      { cf_typed = [ (z 1, z 20) ]; cf_catch_all = None };
    ]
  in
  let ana05 =
    BigZ.equal (api_ana_exn_dispatch exn_stack (z 1) (ThrowVal (z 1))) (z 10)
    && BigZ.equal (api_ana_exn_dispatch_upstream exn_stack (z 1) (ThrowVal (z 1))) (z 20)
    && BigZ.equal (api_ana_exn_dispatch [ { cf_typed = [ (z 1, z 20) ]; cf_catch_all = None } ] (z 1) ThrowRethrow) (z 20)
    && BigZ.equal (api_ana_exn_dispatch_upstream [ { cf_typed = [ (z 1, z 20) ]; cf_catch_all = None } ] (z 1) ThrowRethrow) lBL_RET
  in
  let pred_tapp = APEq (ATApp ([ LHere ], ATNil), ATConst (z 42)) in
  let pred_valid = APValid (LHere, ATLval (z 5, z 0)) in
  let fc_env = [ (z 1, FCInt CIKInt) ] in
  let ana06 =
    (api_ana_logic_deps_pred pred_tapp).ds_zone = DepTop
    && (api_ana_logic_deps_pred_upstream pred_tapp).ds_zone <> DepTop
    && (api_ana_logic_deps_pred pred_valid).ds_alloc
    && not (api_ana_logic_deps_pred_upstream pred_valid).ds_alloc
    && api_ana_loop_annot_target (z 5) [] = KOk (z 5)
    && api_ana_loop_annot_target_upstream (z 5) [] = KErr KErrCrash
    && api_ana_resolve_contract_label true LPre = KOk LOld
    && api_ana_resolve_contract_label_upstream true LPre = KErr KErrCrash
    && api_ana_filecheck_expr fc_env (FCEVar (z 1)) = Some (FCInt CIKInt)
    && api_ana_filecheck_stmt fc_env (FCInt CIKInt) (FCSReturn (Some (FCEVar (z 1))))
  in

  (* Pillar 3: C & ACSL AST Printers (KSA_PRINT_01..06) *)
  let dang_stmt =
    CSIf
      ( z 1,
        CBCons (CSLoop (false, z 2, CBCons (CSIf (z 3, CBCons (CSBreak, CBNil), CBNil), CBNil)), CBNil),
        CBCons (CSAssign (z 2), CBNil) )
  in
  let print01 =
    api_parse_c_stmt (api_print_c_stmt dang_stmt) = KOk dang_stmt
    && api_parse_c_stmt (api_print_c_stmt_upstream dang_stmt) <> KOk dang_stmt
  in
  let tcast_t = LTBin (LBDiv, LTCoerce (LTReal, LTVar (z 0, LTInt)), LTVar (z 1, LTInt)) in
  let tcast_ty = [ (z 0, LTInt); (z 1, LTInt) ] in
  let tcast_ev = [ (z 0, z 3); (z 1, z 2) ] in
  let print02 =
    (match api_parse_lterm tcast_ty (api_print_lterm false tcast_t) with
    | KOk t' ->
        let n, d = api_eval_lterm tcast_ev t' in
        BigZ.equal (BigZ.mul n (z 2)) (BigZ.mul (z 3) d)
    | KErr _ -> false)
    && (match api_parse_lterm tcast_ty (api_print_lterm_upstream false tcast_t) with
       | KOk t' ->
           let n, d = api_eval_lterm tcast_ev t' in
           BigZ.equal n d (* 3/2 integer div = 1 *)
       | KErr _ -> true)
  in
  let empty_m = { sm_labels = []; sm_attrs = []; sm_has_code_annot = false; sm_has_contract = false; sm_is_ghost = false } in
  let ctr_m = { empty_m with sm_has_contract = true } in
  let if_goto_s =
    ASIf (empty_m, z 1, ABCons (ASAssign (empty_m, z 1), ABNil), ABCons (ASGoto (ctr_m, z 99), ABNil), false)
  in
  let print03 =
    api_elide_if_goto (z 99) false if_goto_s = if_goto_s
    && api_elide_if_goto_upstream (z 99) false if_goto_s <> if_goto_s
  in
  let asm_bs = [ z 11; z 27 ] in
  let print04 =
    api_decode_c_string (api_encode_c_string asm_bs) = KOk asm_bs
    && api_decode_c_string (api_encode_asm_string_upstream asm_bs) <> KOk asm_bs
  in
  let ghost_open_v = api_unspec_seq_open true true false in
  let ghost_open_u = api_unspec_seq_open_upstream true true false in
  let print05 =
    (match api_scan_ghost_comment (ghost_open_v @ bs "x;*/") with KOk (_, []) -> true | _ -> false)
    && (match api_scan_ghost_comment (ghost_open_u @ bs "x;*/") with KOk (_, rem) -> rem <> [] | KErr _ -> true)
  in
  let np_named = NPAnd ([], NPRel ([ z 1 ], z 10, z 20), NPRel ([], z 20, z 30)) in
  let ap_val = APCons (z 1, APLCons (APInt (z 2), APLCons (APInt (z 3), APLNil))) in
  let ce_val = CEBin (CBAdd, CEInt (z 1, CIKInt), CEBin (CBMul, CEInt (z 2, CIKInt), CEInt (z 3, CIKInt))) in
  let apred_val = APBin (ABImplies, APAtom (z 1), APNot (APAtom (z 2))) in
  let print06 =
    api_needs_lexpr_inner_parens lPREC_COMP = true
    && api_needs_lexpr_inner_parens_upstream ACKUnion lPREC_COMP = false
    && api_parse_acsl_label (api_print_acsl_label (bs "123")) = KOk (bs "123")
    && api_parse_acsl_label (api_print_acsl_label_upstream (bs "123")) <> KOk (bs "123")
    && api_fold_pand_chain np_named = np_named
    && api_fold_pand_chain_upstream np_named <> np_named
    && api_parse_attrparam (api_print_attrparam ap_val) = KOk ap_val
    && api_parse_attrparam (api_print_attrparam_upstream ap_val) <> KOk ap_val
    && api_parse_c_expr (api_print_c_expr ce_val) = KOk ce_val
    && api_parse_acsl_pred (api_print_acsl_pred apred_val) = KOk apred_val
  in

  (* Pillar 4: Libc Core (KSA_LIBC_CORE_01..08) *)
  let buf255 = api_libc_memset 4 (z 255) in
  let core01 =
    api_libc_memset_post buf255 (z 255)
    && not (api_libc_memset_post_upstream buf255 (z 255))
    && api_libc_memchr_idx buf255 (z 255) = Some 0
    && api_libc_memchr_idx_upstream buf255 (z 255) = None
  in
  let core02 =
    api_libc_ftell_post (z 0) (z 0) (z 0)
    && not (api_libc_ftell_post_upstream (z 0) (z 0) (z 0))
    && api_libc_ungetc_post (z 0x141) (z 65)
    && not (api_libc_ungetc_post_upstream (z 0x141) (z 65))
    && api_libc_fgetpos_post (z (-1)) false
    && not (api_libc_fgetpos_post_upstream (z (-1)) false)
  in
  let core03 =
    BigZ.equal (api_libc_strnlen (z (-1)) (z 4)) (z 4)
    && BigZ.equal (api_libc_strnlen_upstream (z (-1)) (z 4)) (z (-1))
    && BigZ.equal (api_libc_strncat_len (z 2) (z (-1)) (z 4)) (z 6)
    && BigZ.equal (api_libc_strncat_len_upstream (z 2) (z (-1)) (z 4)) (z 1)
  in
  let core04 =
    api_zone_mem lOC_ERRNO (z 0) (api_libc_strtod_assigns true)
    && not (api_zone_mem lOC_ERRNO (z 0) (api_libc_strtod_assigns_upstream true))
    && api_libc_strtol_cannot_convert_post (z 0) (z 0) (z 0) true (z 100) (z 100)
    && not (api_libc_strtol_cannot_convert_post_upstream (z 0) (z 0) (z 0))
  in
  let core05 =
    api_zone_mem lOC_XSUBI (z 0) (api_libc5_assigns FnRand48 (z 3))
    && not (api_zone_mem lOC_XSUBI (z 0) (api_libc5_assigns_upstream FnRand48 (z 3)))
    && api_zone_mem lOC_FC_STRERROR (z 0) (api_libc5_assigns FnStrerror (z 1))
    && not (api_zone_mem lOC_FC_STRERROR (z 0) (api_libc5_assigns_upstream FnStrerror (z 1)))
  in
  let core06 =
    api_zone_mem lOC_MBS_SRC_PTR (z 0) (api_libc6_assigns FnMbsrtowcs (z 4))
    && not (api_zone_mem lOC_MBS_SRC_PTR (z 0) (api_libc6_assigns_upstream FnMbsrtowcs (z 4)))
    && api_zone_mem lOC_WCSXFRM_DST (z 3) (api_libc6_assigns FnWcsxfrm (z 4))
    && not (api_zone_mem lOC_WCSXFRM_DST (z 3) (api_libc6_assigns_upstream FnWcsxfrm (z 4)))
  in
  let core07 =
    BigZ.lt (api_libc_strcasecmp (bs "a") (bs "b")) BigZ.zero
    && BigZ.gt (api_libc_strcasecmp_upstream (bs "a") (bs "b")) BigZ.zero
    && BigZ.equal (api_libc_isblank (z 10)) BigZ.zero
    && not (BigZ.equal (api_libc_isblank_upstream (z 10)) BigZ.zero)
    && (match api_libc_scanf_exec [ SSpecPercent; SSpecInt false ] [ SATIntPtr ] 1 with
       | ScanfOk (a, 1, _) -> BigZ.equal a (z 1) | _ -> false)
    && (match api_libc_scanf_exec_upstream [ SSpecPercent; SSpecInt false ] [ SATIntPtr ] 1 with
       | ScanfOk (a, 0, _) -> BigZ.equal a (z 0) | _ -> false)
  in
  let core08 =
    api_libc_imaxdiv_pre (z 0) (z (-1))
    && not (api_libc_imaxdiv_pre_upstream (z 0) (z (-1)))
    && api_libc_renameat_pre (z 3) aT_FDCWD
    && not (api_libc_renameat_pre_upstream (z 3) aT_FDCWD)
    && api_libc_perror_pre None
    && not (api_libc_perror_pre_upstream None)
  in

  (* Pillar 5: Libc Math / Fenv / Stdatomic *)
  let math01 =
    api_math_frexp_check_post f64_neg_two f64_neg_half
    && not (api_math_frexp_check_post_upstream f64_neg_two f64_neg_half)
  in
  let math02 =
    List.length (api_math_fmod_behaviors FPNaN FPZero) = 1
    && List.length (api_math_fmod_behaviors_upstream FPNaN FPZero) = 2
  in
  let math03 =
    api_math_sqrt_rounded_post (z 2) (z 1) (z 11863283) (z 8388608)
    && not (api_math_sqrt_rounded_post (z 2) (z 1) (z 11863284) (z 8388608))
    && not (api_math_sqrt_exact_eq_upstream (z 2) (z 1) (z 11863283) (z 8388608))
  in
  let math04 =
    api_zone_mem lOC_ERRNO (z 0) (get_api_math_atan2_assigns ())
    && not (api_zone_mem lOC_ERRNO (z 0) (get_api_math_atan2_assigns_upstream ()))
    && not (api_math_expf_no_error_guard f32_EXPF_LO_UP)
    && api_math_expf_no_error_guard_upstream f32_EXPF_LO_UP
    && not (api_math_powf_finite_guard (z 132))
    && api_math_powf_finite_guard_upstream (z 132)
  in
  let math05 =
    api_math_finite_double f64_dbl_max
    && not (api_math_finite_double_upstream f64_dbl_max)
    && api_math_float_macro_kind FM_FLT_MAX = CFKFloat
    && api_math_float_macro_kind_upstream FM_FLT_MAX = CFKDouble
  in
  let fenv01 =
    api_fenv_fesetenv FenvDflSentinel = KOk fE_DEFAULT_STATE
    && api_fenv_fesetenv_upstream FenvDflSentinel = KErr KErrCrash
    && api_fenv_feupdateenv (z 4) FenvDflSentinel = KOk (z 4)
    && api_fenv_feupdateenv_upstream (z 4) FenvDflSentinel = KErr KErrCrash
    && BigZ.equal (api_fenv_fetestexcept (z 4) (z 0)) BigZ.zero
    && not (BigZ.equal (api_fenv_fetestexcept_upstream (z 4) (z 0)) BigZ.zero)
  in
  let atomic01 =
    BigZ.equal (api_atomic_load CIKInt (zs "4294967295")) (z (-1))
    && BigZ.equal (api_atomic_load_upstream CIKInt (zs "4294967295")) (zs "4294967295")
    && BigZ.equal (api_atomic_store_size (z 8) (z 1)) (z 1)
    && BigZ.equal (api_atomic_store_size_upstream (z 8) (z 1)) (z 8)
    && api_atomic_store_postinc (z 0) = (z 1, z 0)
    && api_atomic_store_postinc_upstream (z 0) = (z 2, z 1)
    && BigZ.equal (api_atomic_be_bytes_to_z (api_atomic_be_cas_bytes (z 42) 4)) (z 42)
    && not (BigZ.equal (api_atomic_be_bytes_to_z (api_atomic_be_cas_bytes_upstream (z 42) 4)) (z 42))
    && api_atomic_resolve_gcc_sym sym_atomic_fetch_sub_8_expected
    && not (api_atomic_resolve_gcc_sym_upstream sym_atomic_fetch_sub_8_expected)
  in

  (* Pillar 6: Libc POSIX (KSA_POSIX_01..05) *)
  let posix01 =
    api_posix_strftime_post (z 0) (z 0)
    && not (api_posix_strftime_post_upstream (z 0) (z 0))
    && api_posix_clock_gettime_post (z 9999) (z (-1)) eINVAL
    && not (api_posix_clock_gettime_post_upstream (z 9999) (z (-1)))
    && api_posix_timegm_post (z (-5))
    && not (api_posix_timegm_post_upstream (z (-5)))
    && api_zone_mem (z 10) (z 25) (api_posix_ctime_r_assigns (z 10))
    && not (api_zone_mem (z 10) (z 25) (api_posix_ctime_r_assigns_upstream (z 10)))
    && api_posix_setitimer_post true false
    && not (api_posix_setitimer_post_upstream true false)
  in
  let posix02 =
    api_posix_recvmsg_post [ z 10 ] false (z 10)
    && not (api_posix_recvmsg_post_upstream [ z 10 ] (z 10))
    && api_zone_mem (z 30) (z 0) (api_posix_accept_assigns (z 10) (z 20) (z 30) (z 16) false)
    && not (api_zone_mem (z 30) (z 0) (api_posix_accept_assigns_upstream (z 10) (z 20) (z 16)))
    && api_posix_getsockname_post (z 4) (z 16) (z 4)
    && not (api_posix_getsockname_post_upstream (z 4) (z 16))
    && api_posix_recv_post (z 4) mSG_TRUNC (z 20) (z 4)
    && not (api_posix_recv_post_upstream (z 4) mSG_TRUNC (z 20) (z 4))
    && api_posix_getaddrinfo_post eAI_OVERFLOW
    && not (api_posix_getaddrinfo_post_upstream eAI_OVERFLOW)
  in
  let q_const = { cq_const = true; cq_volatile = false } in
  let posix03 =
    api_posix_dup_post (z 3)
    && not (api_posix_dup_post_upstream (z 4) (z 3))
    && api_zone_mem (z 50) (z 0) (api_posix_getgroups_assigns (z 50) (z 4))
    && not (api_zone_mem (z 50) (z 0) (get_api_posix_getgroups_assigns_upstream ()))
    && api_zone_mem lOC_OPTARG (z 0) (get_api_posix_getopt_assigns ())
    && not (api_zone_mem lOC_OPTARG (z 0) (get_api_posix_getopt_assigns_upstream ()))
    && api_posix_getopt_long_pre q_const true
    && not (api_posix_getopt_long_pre_upstream q_const true)
  in
  let cb_zone = [ { br_base = z 77; br_lo = z 0; br_hi = z 4 } ] in
  let posix04 =
    api_posix_pthread_cond_wait_post ePERM
    && not (api_posix_pthread_cond_wait_post_upstream ePERM)
    && api_posix_pthread_mutex_lock_post eOWNERDEAD
    && not (api_posix_pthread_mutex_lock_post_upstream eOWNERDEAD)
    && api_zone_mem (z 77) (z 0) (api_posix_pthread_once_assigns (z 10) cb_zone)
    && not (api_zone_mem (z 77) (z 0) (api_posix_pthread_once_assigns_upstream (z 10)))
    && api_posix_pthread_sigmask_post eINVAL
    && not (api_posix_pthread_sigmask_post_upstream eINVAL)
    && not (api_posix_pthread_sigmask_post (z 14))
    && not (api_posix_pthread_sigmask_post (z (-1)))
  in
  let posix05 =
    api_zone_mem (z 100) (z 8) (api_posix_msgrcv_assigns (z 100) (z 4))
    && not (api_zone_mem (z 100) (z 8) (api_posix_msgrcv_assigns_upstream (z 100) (z 4)))
    && api_zone_mem lOC_ERRNO (z 0) (api_posix_utimensat_assigns (z 100))
    && not (api_zone_mem lOC_ERRNO (z 0) (api_posix_utimensat_assigns_upstream (z 100)))
    && api_posix_waitpid_post (z 0) false false
    && not (api_posix_waitpid_post_upstream (z 0) false false)
    && api_posix_sendfile_post true false
    && not (api_posix_sendfile_post_upstream true false)
    && api_posix_pselect_const_pre q_const q_const true true
    && not (api_posix_pselect_const_pre_upstream q_const q_const true true)
    && not (api_zone_mem (z 200) (z 0) (api_posix_setrlimit_assigns (z 100)))
    && api_zone_mem (z 200) (z 0) (api_posix_setrlimit_assigns_upstream (z 100) (z 200))
  in

  [
    ("KSA_VAR_01", var01);
    ("KSA_VAR_02", var02);
    ("KSA_VAR_03", var03);
    ("KSA_VAR_04", var04);
    ("KSA_VAR_05", var05);
    ("KSA_VAR_06", var06);
    ("KSA_ANA_01", ana01);
    ("KSA_ANA_02", ana02);
    ("KSA_ANA_03", ana03);
    ("KSA_ANA_04", ana04);
    ("KSA_ANA_05", ana05);
    ("KSA_ANA_06", ana06);
    ("KSA_PRINT_01", print01);
    ("KSA_PRINT_02", print02);
    ("KSA_PRINT_03", print03);
    ("KSA_PRINT_04", print04);
    ("KSA_PRINT_05", print05);
    ("KSA_PRINT_06", print06);
    ("KSA_LIBC_CORE_01", core01);
    ("KSA_LIBC_CORE_02", core02);
    ("KSA_LIBC_CORE_03", core03);
    ("KSA_LIBC_CORE_04", core04);
    ("KSA_LIBC_CORE_05", core05);
    ("KSA_LIBC_CORE_06", core06);
    ("KSA_LIBC_CORE_07", core07);
    ("KSA_LIBC_CORE_08", core08);
    ("KSA_MATH_01", math01);
    ("KSA_MATH_02", math02);
    ("KSA_MATH_03", math03);
    ("KSA_MATH_04", math04);
    ("KSA_MATH_05", math05);
    ("KSA_FENV_01", fenv01);
    ("KSA_ATOMIC_01", atomic01);
    ("KSA_POSIX_01", posix01);
    ("KSA_POSIX_02", posix02);
    ("KSA_POSIX_03", posix03);
    ("KSA_POSIX_04", posix04);
    ("KSA_POSIX_05", posix05);
  ]

(* ------------------------------------------------------------------ *)
(* 3. Seeded property sweeps (>= 7,000 verified checks, 0 refutations) *)
(* ------------------------------------------------------------------ *)

let sweeps : (string * (int * int)) list ref = ref []
let record name (checks, refuted) = sweeps := (name, (checks, refuted)) :: !sweeps

let run_sweep k n f =
  reseed k;
  let checks = ref 0 and refuted = ref 0 in
  for _ = 1 to n do
    match f () with
    | None -> ()
    | Some ok -> incr checks; if not ok then incr refuted
  done;
  (!checks, !refuted)

let sweep_var_scanf_dir k fn =
  run_sweep k 350 (fun () ->
      let mode = ri 0 3 in
      let spec, exp =
        match mode with
        | 0 -> ({ ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_brackets (bs "a-z") }, ArgOutArray)
        | 1 -> ({ ss_suppress = false; ss_width = Some (z (ri 2 16)); ss_lm = LMNone; ss_conv = SC_c }, ArgOutArray)
        | 2 -> ({ ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_c }, ArgOut)
        | _ -> ({ ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_s }, ArgOutArray)
      in
      Some (fn spec = exp))

let sweep_var_static_str k fn =
  run_sweep k 350 (fun () ->
      let is_c = Random.bool () in
      let is_v = Random.bool () in
      let s = bs ("%d_" ^ string_of_int (ri 0 99)) in
      let gfv = { gfv_qual = { cq_const = is_c; cq_volatile = is_v }; gfv_init = Some s } in
      let exp = if is_c && not is_v then Some s else None in
      Some (fn gfv = exp))

let sweep_var_printf_pre k fn =
  run_sweep k 350 (fun () ->
      let non_null = Random.bool () in
      let rlen = z (ri 0 12) in
      let nul = if non_null && Random.bool () then Some (z (ri 0 (BigZ.to_int rlen))) else None in
      let prec = if Random.bool () then Some (z (ri (-4) 8)) else None in
      let b = { csb_non_null = non_null; csb_readable_len = rlen; csb_nul_pos = nul } in
      let valid_str =
        non_null && (match nul with Some np -> BigZ.geq np BigZ.zero && BigZ.lt np rlen | None -> false)
      in
      let expected =
        match prec with
        | Some p when BigZ.geq p BigZ.zero ->
            if BigZ.equal p BigZ.zero then true
            else (non_null && BigZ.leq p rlen) || valid_str
        | _ -> valid_str
      in
      Some (fn b prec = expected))

let sweep_var_buf_progress k fn =
  run_sweep k 350 (fun () ->
      let len = ri 1 8 in
      let ws = List.init len (fun _ -> z (ri 32 400)) in
      let idx = ri 0 (len - 1) in
      Some (snd (fn ws idx) = idx + 1))

let sweep_var_type_lm k fn =
  run_sweep k 350 (fun () ->
      let lm = pick [ LMNone; LMhh; LMh; LMl; LMll; LMj; LMz; LMt ] in
      let conv = pick [ SC_d; SC_i; SC_u; SC_o; SC_x ] in
      let want_signed = match conv with SC_d | SC_i -> true | _ -> false in
      match fn lm conv with
      | Some ik -> Some (c_int_signed ik = want_signed)
      | None -> Some false)

let sweep_ana_destr k fn =
  run_sweep k 350 (fun () ->
      let case_v = z (ri 1 10) in
      let scr = if Random.bool () then case_v else z (ri 11 20) in
      let prog =
        [
          { st_id = z 1; st_labels = [ LCase case_v ]; st_kind = SKAssign (z 42) };
          { st_id = z 2; st_labels = [ LDefault ]; st_kind = SKJump (z 99) };
          { st_id = z 3; st_labels = []; st_kind = SKAssign (z 1) };
        ]
      in
      let p', c' = fn prog [ z 1; z 2 ] (z 2) (z 10) (z 100) in
      let orig = api_ana_switch_dispatch prog [ z 1; z 2 ] (z 3) scr in
      let exp = if BigZ.equal orig (z 2) then z 10 else orig in
      Some (BigZ.equal (api_ana_switch_dispatch p' c' (z 3) scr) exp))

let sweep_ana_undef_seq k fn =
  run_sweep k 350 (fun () ->
      let va = Random.bool () in
      let fa = Random.bool () in
      let lv1 = LVar (z (ri 1 5), va, OField (z 1, true, fa, false, ONoOffset)) in
      let lv2 = LMem (z (ri 10 20), ONoOffset) in
      Some (fn lv1 lv2 = (va || fa)))

let sweep_ana_bitutils k fn =
  run_sweep k 350 (fun () ->
      let off = z (pick [ 8; 16; 24 ]) in
      let fields =
        [
          { bf_id = z 1; bf_off = z 0; bf_width = z 8; bf_typ_bits = z 8; bf_is_bitfield = false; bf_volatile = false; bf_elem_bits = z 0; bf_array_len = z 0 };
          { bf_id = z 2; bf_off = z 32; bf_width = z 32; bf_typ_bits = z 32; bf_is_bitfield = false; bf_volatile = false; bf_elem_bits = z 8; bf_array_len = z 4 };
        ]
      in
      Some (fn fields off (z 8) = None))

let sweep_ana_service_graph k fn =
  run_sweep k 300 (fun () ->
      let edges = [ (z 1, z 3); (z 1, z 5); (z 2, z 4); (z 3, z 4); (z 4, z 5); (z 5, z 3) ] in
      let order = [ z 1; z 2; z 3; z 4; z 5 ] in
      let init =
        [
          (z 1, { sg_is_root = true; sg_root = z 1 });
          (z 2, { sg_is_root = true; sg_root = z 2 });
          (z 3, { sg_is_root = false; sg_root = z 1 });
          (z 4, { sg_is_root = false; sg_root = z 2 });
          (z 5, { sg_is_root = false; sg_root = z 1 });
        ]
      in
      let q = pick [ z 3; z 4; z 5 ] in
      Some (fn edges order init q).sg_is_root)

let sweep_ana_exn k fn =
  run_sweep k 350 (fun () ->
      let ty = z (ri 1 4) in
      let st =
        [
          { cf_typed = []; cf_catch_all = Some (z 10) };
          { cf_typed = [ (ty, z 20) ]; cf_catch_all = None };
        ]
      in
      Some (BigZ.equal (fn st ty (ThrowVal ty)) (z 10)))

let sweep_print_c_stmt k fn =
  run_sweep k 350 (fun () ->
      let kv = z (ri 1 50) in
      let inner = CSIf (z 3, CBCons (CSBreak, CBNil), CBNil) in
      let body = if Random.bool () then CSLoop (false, z 2, CBCons (inner, CBNil)) else CSAssign (z 7) in
      let s = CSIf (z 1, CBCons (body, CBNil), CBCons (CSAssign kv, CBNil)) in
      Some (api_parse_c_stmt (fn s) = KOk s))

let sweep_print_lterm k fn =
  run_sweep k 350 (fun () ->
      let a = z (ri 1 15) and b = z (ri 2 7) in
      let t = LTBin (LBDiv, LTCoerce (LTReal, LTVar (z 0, LTInt)), LTVar (z 1, LTInt)) in
      match api_parse_lterm [ (z 0, LTInt); (z 1, LTInt) ] (fn false t) with
      | KOk t' ->
          let rn, rd = api_eval_lterm [ (z 0, a); (z 1, b) ] t' in
          Some (BigZ.equal (BigZ.mul rn b) (BigZ.mul a rd))
      | KErr _ -> Some false)

let sweep_print_c_string k fn =
  run_sweep k 350 (fun () ->
      let len = ri 1 10 in
      let s = List.init len (fun _ -> z (ri 1 126)) in
      Some (api_decode_c_string (fn s) = KOk s))

let sweep_print_c_expr k fn =
  run_sweep k 350 (fun () ->
      let a = CEInt (z (ri 0 99), CIKInt) in
      let b = CEInt (z (ri 0 99), CIKInt) in
      let c = CEInt (z (ri 0 99), CIKInt) in
      let e =
        match ri 0 3 with
        | 0 -> CEBin (CBMul, CEBin (CBAdd, a, b), c)
        | 1 -> CEBin (CBAdd, a, CEBin (CBMul, b, c))
        | 2 -> CETernary (CEBin (CBLt, a, b), b, c)
        | _ -> CEUnary (CUNeg, CEBin (CBAdd, a, b))
      in
      Some (api_parse_c_expr (fn e) = KOk e))

let sweep_print_acsl_pred k fn =
  run_sweep k 350 (fun () ->
      let p1 = APAtom (z (ri 1 10)) and p2 = APAtom (z (ri 1 10)) and p3 = APAtom (z (ri 1 10)) in
      let op1 = pick [ ABAnd; ABXor; ABOr; ABImplies; ABIff ] in
      let op2 = pick [ ABAnd; ABXor; ABOr; ABImplies; ABIff ] in
      let p = APBin (op1, APBin (op2, p1, APNot p2), p3) in
      Some (api_parse_acsl_pred (fn p) = KOk p))

let sweep_print_acsl_label k fn =
  run_sweep k 350 (fun () ->
      let lbl =
        if Random.bool () then bs (string_of_int (ri 0 999))
        else bs ("lbl_" ^ string_of_int (ri 0 99))
      in
      Some (api_parse_acsl_label (fn lbl) = KOk lbl))

let sweep_print_attrparam k fn =
  run_sweep k 350 (fun () ->
      let ap = APCons (z (ri 1 5), APLCons (APInt (z (ri 1 20)), APLCons (APId (z (ri 1 9)), APLNil))) in
      Some (api_parse_attrparam (fn ap) = KOk ap))

let sweep_libc_memset_memchr k post_fn chr_fn =
  run_sweep k 350 (fun () ->
      let n = ri 1 8 in
      let c = z (ri 0 511) in
      let buf = api_libc_memset n c in
      Some (post_fn buf c && chr_fn buf c = Some 0))

let sweep_libc_strcasecmp_isblank k cmp_fn blank_fn =
  run_sweep k 350 (fun () ->
      let c1 = ri 97 121 in
      let c2 = ri (c1 + 1) 122 in
      let ws = pick [ 32; 9; 10; 11; 12; 13 ] in
      let want_blank = ws = 32 || ws = 9 in
      Some
        (BigZ.lt (cmp_fn [ z c1 ] [ z c2 ]) BigZ.zero
        && (not (BigZ.equal (blank_fn (z ws)) BigZ.zero)) = want_blank))

let sweep_libc_imaxdiv k pre_fn =
  run_sweep k 350 (fun () ->
      let n = z (if Random.int 4 = 0 then 0 else ri (-100) 100) in
      let d = z (pick [ -5; -2; -1; 1; 2; 7 ]) in
      match api_libc_imaxdiv_exec n d with
      | KOk (q, r) -> Some (pre_fn n d && BigZ.equal (BigZ.add (BigZ.mul q d) r) n)
      | KErr _ -> Some false)

let sweep_math_frexp k chk_fn =
  run_sweep k 350 (fun () ->
      let neg = Random.bool () in
      let exp = ri 1 2046 in
      let mant = ri 0 65535 in
      let sign = if neg then BigZ.shift_left BigZ.one 63 else BigZ.zero in
      let x = BigZ.logor sign (BigZ.logor (BigZ.shift_left (z exp) 52) (z mant)) in
      let r, _ = api_math_frexp_b64_normal_bits x in
      Some (chk_fn x r))

let sweep_math_fmod k bhv_fn =
  run_sweep k 350 (fun () ->
      let cls = [ FPZero; FPSubnormal; FPNormal; FPInf; FPNaN ] in
      let cx = pick cls and cy = pick cls in
      Some (List.length (bhv_fn cx cy) = 1))

let sweep_math_finite k fin_fn =
  run_sweep k 350 (fun () ->
      let exp =
        match Random.int 4 with
        | 0 -> 2047
        | 1 -> ri 2040 2046
        | _ -> ri 0 2039
      in
      let mant = ri 0 65535 in
      let sign = if Random.bool () then BigZ.shift_left BigZ.one 63 else BigZ.zero in
      let bits = BigZ.logor sign (BigZ.logor (BigZ.shift_left (z exp) 52) (z mant)) in
      Some (fin_fn bits = (exp < 2047)))

let sweep_atomic k ld_fn be_fn =
  run_sweep k 350 (fun () ->
      let u = z (ri 0 100000) in
      let neg_raw = BigZ.sub (BigZ.shift_left BigZ.one 32) (z (ri 1 1000)) in
      let ld = ld_fn CIKInt neg_raw in
      Some (api_c_int_in_range CIKInt ld && BigZ.lt ld BigZ.zero && BigZ.equal (api_atomic_be_bytes_to_z (be_fn u 4)) u))

let sweep_posix_time_net k sf_fn rv_fn =
  run_sweep k 350 (fun () ->
      let ok_sf = sf_fn (z 0) (z 0) && sf_fn (z (ri 2 32)) (z (ri 0 1)) in
      let bsz = z (ri 2 16) in
      let pay = BigZ.add bsz (z (ri 1 32)) in
      let ok_rv = rv_fn bsz mSG_TRUNC pay bsz in
      Some (ok_sf && ok_rv))

let sweep_posix_msg_wait k msg_fn wait_fn =
  run_sweep k 350 (fun () ->
      let msgsz = z (ri 1 32) in
      let off = BigZ.add (z 8) (z (ri 0 (BigZ.to_int msgsz - 1))) in
      let ok_msg = api_zone_mem (z 100) off (msg_fn (z 100) msgsz) in
      let ok_wait = wait_fn (z 0) false false && wait_fn (z (ri 1 999)) false true in
      Some (ok_msg && ok_wait))

let run_sweeps () =
  let up name r = record (name ^ "_upstream") r in
  record "var_scanf_arg_dir" (sweep_var_scanf_dir 1 api_var_scanf_arg_dir);
  up "var_scanf_arg_dir" (sweep_var_scanf_dir 1 api_var_scanf_arg_dir_upstream);
  record "var_static_string" (sweep_var_static_str 2 api_var_static_string);
  up "var_static_string" (sweep_var_static_str 2 api_var_static_string_upstream);
  record "var_printf_s_precond" (sweep_var_printf_pre 3 api_var_printf_s_precond);
  up "var_printf_s_precond" (sweep_var_printf_pre 3 api_var_printf_s_precond_upstream);
  record "var_buffer_get_progress" (sweep_var_buf_progress 4 api_var_buffer_get);
  up "var_buffer_get_progress" (sweep_var_buf_progress 4 api_var_buffer_get_upstream);
  record "var_type_int_lm" (sweep_var_type_lm 5 api_var_type_int_lm);
  up "var_type_int_lm" (sweep_var_type_lm 5 api_var_type_int_lm_upstream);
  record "ana_destructor_switch" (sweep_ana_destr 6 api_ana_expand_destructors);
  up "ana_destructor_switch" (sweep_ana_destr 6 api_ana_expand_destructors_upstream);
  record "ana_undef_seq_overlap" (sweep_ana_undef_seq 7 api_ana_may_overlap_lval);
  up "ana_undef_seq_overlap" (sweep_ana_undef_seq 7 api_ana_may_overlap_lval_upstream);
  record "ana_find_offset_pad" (sweep_ana_bitutils 8 api_ana_find_offset);
  up "ana_find_offset_pad" (sweep_ana_bitutils 8 api_ana_find_offset_upstream);
  record "ana_service_graph_fixpoint" (sweep_ana_service_graph 9 api_ana_service_graph_compute);
  up "ana_service_graph_fixpoint" (sweep_ana_service_graph 9 api_ana_service_graph_compute_upstream);
  record "ana_exn_dispatch" (sweep_ana_exn 10 api_ana_exn_dispatch);
  up "ana_exn_dispatch" (sweep_ana_exn 10 api_ana_exn_dispatch_upstream);
  record "print_c_stmt_roundtrip" (sweep_print_c_stmt 11 api_print_c_stmt);
  up "print_c_stmt_roundtrip" (sweep_print_c_stmt 11 api_print_c_stmt_upstream);
  record "print_lterm_roundtrip" (sweep_print_lterm 12 api_print_lterm);
  up "print_lterm_roundtrip" (sweep_print_lterm 12 api_print_lterm_upstream);
  record "print_c_string_roundtrip" (sweep_print_c_string 13 api_encode_c_string);
  up "print_c_string_roundtrip" (sweep_print_c_string 13 api_encode_asm_string_upstream);
  record "print_c_expr_roundtrip" (sweep_print_c_expr 14 api_print_c_expr);
  record "print_acsl_pred_roundtrip" (sweep_print_acsl_pred 15 api_print_acsl_pred);
  record "print_acsl_label_roundtrip" (sweep_print_acsl_label 16 api_print_acsl_label);
  up "print_acsl_label_roundtrip" (sweep_print_acsl_label 16 api_print_acsl_label_upstream);
  record "print_attrparam_roundtrip" (sweep_print_attrparam 17 api_print_attrparam);
  up "print_attrparam_roundtrip" (sweep_print_attrparam 17 api_print_attrparam_upstream);
  record "libc_memset_memchr" (sweep_libc_memset_memchr 18 api_libc_memset_post api_libc_memchr_idx);
  up "libc_memset_memchr" (sweep_libc_memset_memchr 18 api_libc_memset_post_upstream api_libc_memchr_idx_upstream);
  record "libc_strcasecmp_isblank" (sweep_libc_strcasecmp_isblank 19 api_libc_strcasecmp api_libc_isblank);
  up "libc_strcasecmp_isblank" (sweep_libc_strcasecmp_isblank 19 api_libc_strcasecmp_upstream api_libc_isblank_upstream);
  record "libc_imaxdiv_exec" (sweep_libc_imaxdiv 20 api_libc_imaxdiv_pre);
  up "libc_imaxdiv_exec" (sweep_libc_imaxdiv 20 api_libc_imaxdiv_pre_upstream);
  record "math_frexp_normal" (sweep_math_frexp 21 api_math_frexp_check_post);
  up "math_frexp_normal" (sweep_math_frexp 21 api_math_frexp_check_post_upstream);
  record "math_fmod_disjoint" (sweep_math_fmod 22 api_math_fmod_behaviors);
  up "math_fmod_disjoint" (sweep_math_fmod 22 api_math_fmod_behaviors_upstream);
  record "math_finite_double" (sweep_math_finite 23 api_math_finite_double);
  up "math_finite_double" (sweep_math_finite 23 api_math_finite_double_upstream);
  record "atomic_load_be_cas" (sweep_atomic 24 api_atomic_load api_atomic_be_cas_bytes);
  up "atomic_load_be_cas" (sweep_atomic 24 api_atomic_load_upstream api_atomic_be_cas_bytes_upstream);
  record "posix_strftime_recv" (sweep_posix_time_net 25 api_posix_strftime_post api_posix_recv_post);
  up "posix_strftime_recv" (sweep_posix_time_net 25 api_posix_strftime_post_upstream api_posix_recv_post_upstream);
  record "posix_msgrcv_waitpid" (sweep_posix_msg_wait 26 api_posix_msgrcv_assigns api_posix_waitpid_post);
  up "posix_msgrcv_waitpid" (sweep_posix_msg_wait 26 api_posix_msgrcv_assigns_upstream api_posix_waitpid_post_upstream)

(* ------------------------------------------------------------------ *)
(* 4. Mutants (24 deliberately broken variants, 100% kill rate)        *)
(* ------------------------------------------------------------------ *)

let mutants oracle =
  let caught (c, r) = c > 0 && r > 0 in
  let oc c = snd (oracle_replay ~record_kinds:false c oracle) > 0 in
  let mut_drop_c_expr_parens e =
    match e with
    | CEBin (CBMul, CEBin (CBAdd, a, b), c) ->
        api_print_c_expr a @ [ CETBin CBAdd ] @ api_print_c_expr b @ [ CETBin CBMul ] @ api_print_c_expr c
    | _ -> api_print_c_expr e
  in
  let mut_drop_apred_parens p =
    match p with
    | APBin (op1, APBin (op2, a, b), c) ->
        api_print_acsl_pred a @ [ APTBin op2 ] @ api_print_acsl_pred b @ [ APTBin op1 ] @ api_print_acsl_pred c
    | _ -> api_print_acsl_pred p
  in
  [
    ("var_scanf_scanset_scalar_out", caught (sweep_var_scanf_dir 1 api_var_scanf_arg_dir_upstream) && oc { verified_cands with o_scanf_dir = api_var_scanf_arg_dir_upstream });
    ("var_static_string_ignore_const", caught (sweep_var_static_str 2 api_var_static_string_upstream) && oc { verified_cands with o_static_str = api_var_static_string_upstream });
    ("var_printf_neg_prec_nstring", caught (sweep_var_printf_pre 3 api_var_printf_s_precond_upstream));
    ("var_buffer_get_stall_non_ascii", caught (sweep_var_buf_progress 4 api_var_buffer_get_upstream));
    ("var_lm_zd_unsigned", caught (sweep_var_type_lm 5 api_var_type_int_lm_upstream) && oc { verified_cands with o_type_lm = api_var_type_int_lm_upstream });
    ("ana_destructor_drop_case_label", caught (sweep_ana_destr 6 api_ana_expand_destructors_upstream) && oc { verified_cands with o_expand_destr = api_ana_expand_destructors_upstream });
    ("ana_undef_seq_ignore_faddrof", caught (sweep_ana_undef_seq 7 api_ana_may_overlap_lval_upstream));
    ("ana_bitutils_neg_array_index", caught (sweep_ana_bitutils 8 api_ana_find_offset_upstream));
    ("ana_service_graph_single_pass", caught (sweep_ana_service_graph 9 api_ana_service_graph_compute_upstream));
    ("ana_exn_bypass_catch_all", caught (sweep_ana_exn 10 api_ana_exn_dispatch_upstream));
    ("print_dangling_else_drop_braces", caught (sweep_print_c_stmt 11 api_print_c_stmt_upstream) && oc { verified_cands with o_print_stmt = api_print_c_stmt_upstream });
    ("print_tcast_drop_real_coerce", caught (sweep_print_lterm 12 api_print_lterm_upstream));
    ("print_asm_decimal_escape", caught (sweep_print_c_string 13 api_encode_asm_string_upstream) && oc { verified_cands with o_encode_str = api_encode_asm_string_upstream });
    ("print_c_expr_drop_mul_parens", caught (sweep_print_c_expr 14 mut_drop_c_expr_parens));
    ("print_acsl_pred_drop_parens", caught (sweep_print_acsl_pred 15 mut_drop_apred_parens));
    ("print_acsl_label_unquoted_digit", caught (sweep_print_acsl_label 16 api_print_acsl_label_upstream));
    ("print_attrparam_drop_parens", caught (sweep_print_attrparam 17 api_print_attrparam_upstream));
    ("libc_memset_uncast_byte", caught (sweep_libc_memset_memchr 18 api_libc_memset_post_upstream api_libc_memchr_idx_upstream) && oc { verified_cands with o_memset_post = api_libc_memset_post_upstream });
    ("libc_strcasecmp_invert_sign", caught (sweep_libc_strcasecmp_isblank 19 api_libc_strcasecmp_upstream api_libc_isblank_upstream) && oc { verified_cands with o_strcasecmp = api_libc_strcasecmp_upstream; o_isblank = api_libc_isblank_upstream });
    ("libc_imaxdiv_reject_zero_neg1", caught (sweep_libc_imaxdiv 20 api_libc_imaxdiv_pre_upstream));
    ("math_frexp_omit_abs", caught (sweep_math_frexp 21 api_math_frexp_check_post_upstream) && oc { verified_cands with o_frexp_post = api_math_frexp_check_post_upstream });
    ("math_fmod_overlap_nan_zero", caught (sweep_math_fmod 22 api_math_fmod_behaviors_upstream));
    ("math_finite_dbl_max_mask", caught (sweep_math_finite 23 api_math_finite_double_upstream) && oc { verified_cands with o_finite_dbl = api_math_finite_double_upstream });
    ("posix_strftime_recv_bounds", caught (sweep_posix_time_net 25 api_posix_strftime_post_upstream api_posix_recv_post_upstream) && oc { verified_cands with o_strftime_post = api_posix_strftime_post_upstream; o_recv_post = api_posix_recv_post_upstream });
  ]

(* ------------------------------------------------------------------ *)
(* 5. Model side of Part D (all 18 families matching probe_d.json)     *)
(* ------------------------------------------------------------------ *)

let model_var_scanf_dir sp =
  let spec =
    match sp with
    | "d" -> { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_d }
    | "c" -> { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_c }
    | "s" -> { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_s }
    | "4c" -> { ss_suppress = false; ss_width = Some (z 4); ss_lm = LMNone; ss_conv = SC_c }
    | "brackets" -> { ss_suppress = false; ss_width = None; ss_lm = LMNone; ss_conv = SC_brackets (bs "a-z") }
    | _ -> failwith ("model_var_scanf_dir: " ^ sp)
  in
  let fmt = function ArgOut -> "arg_out" | ArgOutArray -> "arg_out_array" | _ -> "other" in
  (fmt (api_var_scanf_arg_dir_upstream spec), fmt (api_var_scanf_arg_dir spec))

let model_var_lm_type lm_s conv_s =
  let lm = match lm_s with "none" -> LMNone | "z" -> LMz | "t" -> LMt | "j" -> LMj | _ -> failwith lm_s in
  let conv = match conv_s with "d" -> SC_d | "i" -> SC_i | "u" -> SC_u | _ -> failwith conv_s in
  let fmt = function Some k -> if c_int_signed k then "signed" else "unsigned" | None -> "none" in
  (fmt (api_var_type_int_lm_upstream lm conv), fmt (api_var_type_int_lm lm conv))

let model_var_static_str is_const =
  let gfv = { gfv_qual = { cq_const = (is_const = "1"); cq_volatile = false }; gfv_init = Some (bs "abcd") } in
  let fmt = function Some _ -> "specialized" | None -> "dynamic" in
  (fmt (api_var_static_string_upstream gfv), fmt (api_var_static_string gfv))

let model_ana_undef_seq kind =
  let eval fn =
    match kind with
    | "seq_ok" -> "no_conflict"
    | "direct_conflict" ->
        let lv = LVar (z 1, false, ONoOffset) in
        let a1 = { ma_lval = lv; ma_kind = AWrite; ma_val = z 1 } in
        let a2 = { ma_lval = lv; ma_kind = AWrite; ma_val = z 2 } in
        if fn a1 a2 then "conflict" else "no_conflict"
    | "field_addrof" ->
        let lv1 = LVar (z 1, false, OField (z 1, true, true, false, ONoOffset)) in
        let lv2 = LMem (z 10, ONoOffset) in
        let a1 = { ma_lval = lv1; ma_kind = AWrite; ma_val = z 1 } in
        let a2 = { ma_lval = lv2; ma_kind = AWrite; ma_val = z 2 } in
        if fn a1 a2 then "conflict" else "no_conflict"
    | _ -> failwith kind
  in
  (eval api_ana_has_unseq_conflict_upstream, eval api_ana_has_unseq_conflict)

let model_ana_bitutils kind =
  let fields, off, sz =
    match kind with
    | "plain_int" ->
        ([ { bf_id = z 1; bf_off = z 0; bf_width = z 32; bf_typ_bits = z 32; bf_is_bitfield = false; bf_volatile = false; bf_elem_bits = z 0; bf_array_len = z 0 } ], z 0, z 32)
    | "vol_int" ->
        ([ { bf_id = z 1; bf_off = z 0; bf_width = z 32; bf_typ_bits = z 32; bf_is_bitfield = false; bf_volatile = true; bf_elem_bits = z 0; bf_array_len = z 0 } ], z 0, z 32)
    | "bitfield_vol" ->
        ([ { bf_id = z 1; bf_off = z 0; bf_width = z 3; bf_typ_bits = z 8; bf_is_bitfield = true; bf_volatile = false; bf_elem_bits = z 0; bf_array_len = z 0 };
           { bf_id = z 2; bf_off = z 3; bf_width = z 5; bf_typ_bits = z 8; bf_is_bitfield = true; bf_volatile = true; bf_elem_bits = z 0; bf_array_len = z 0 } ], z 0, z 8)
    | _ -> failwith kind
  in
  let fmt = function
    | Some (MField (_, true)) | Some (MFieldIndex (_, _, true)) -> "volatile"
    | Some (MField (_, false)) | Some (MFieldIndex (_, _, false)) -> "non_volatile"
    | None -> "none"
  in
  (fmt (api_ana_find_offset_upstream fields off sz), fmt (api_ana_find_offset fields off sz))

let model_ana_exn_disp kind =
  let outer = [ { cf_typed = [ (z 1, z 20) ]; cf_catch_all = None } ] in
  let eval fn =
    let lbl =
      match kind with
      | "single_try" -> fn outer (z 1) (ThrowVal (z 1))
      | "nested_rethrow" -> fn outer (z 1) ThrowRethrow
      | _ -> failwith kind
    in
    if BigZ.equal lbl (z 20) then "caught_outer" else "escaped_ret"
  in
  (eval api_ana_exn_dispatch_upstream, eval api_ana_exn_dispatch)

let model_ana_logic_deps kind =
  let p =
    match kind with
    | "direct_var" -> APEq (ATLval (z 1, z 0), ATConst (z 42))
    | "tapp_global" -> APEq (ATApp ([ LHere ], ATNil), ATConst (z 42))
    | _ -> failwith kind
  in
  let fmt ds =
    match ds.ds_zone with
    | DepTop -> "reads_g"
    | DepZone zs -> if api_zone_mem (z 1) (z 0) zs then "reads_g" else "misses_g"
  in
  (fmt (api_ana_logic_deps_pred_upstream p), fmt (api_ana_logic_deps_pred p))

let model_print_dangling kind =
  let s =
    match kind with
    | "plain_if" -> CSIf (z 1, CBCons (CSAssign (z 1), CBNil), CBCons (CSAssign (z 2), CBNil))
    | "loop_if" ->
        CSIf
          ( z 1,
            CBCons (CSLoop (false, z 2, CBCons (CSIf (z 3, CBCons (CSBreak, CBNil), CBNil), CBNil)), CBNil),
            CBCons (CSAssign (z 2), CBNil) )
    | _ -> failwith kind
  in
  let eval fn = if api_parse_c_stmt (fn s) = KOk s then "preserved" else "misbound" in
  (eval api_print_c_stmt_upstream, eval api_print_c_stmt)

let model_print_tcast kind =
  match kind with
  | "int_div" ->
      let t = LTBin (LBDiv, LTVar (z 0, LTInt), LTVar (z 1, LTInt)) in
      let eval fn =
        match api_parse_lterm [ (z 0, LTInt); (z 1, LTInt) ] (fn false t) with
        | KOk t' -> if lterm_type t' = LTInt || lterm_type t' = LTInteger then "int_div" else "other"
        | KErr _ -> "err"
      in
      (eval api_print_lterm_upstream, eval api_print_lterm)
  | "real_div" ->
      let t = LTBin (LBDiv, LTCoerce (LTReal, LTVar (z 0, LTInt)), LTVar (z 1, LTInt)) in
      let eval fn =
        match api_parse_lterm [ (z 0, LTInt); (z 1, LTInt) ] (fn false t) with
        | KOk t' -> if lterm_type t' = LTReal then "cast_kept" else "cast_dropped"
        | KErr _ -> "err"
      in
      (eval api_print_lterm_upstream, eval api_print_lterm)
  | _ -> failwith kind

let model_print_asm_esc kind =
  let inp = match kind with "ascii" -> bs "nop" | "ctrl_bytes" -> [ z 11; z 27 ] | _ -> failwith kind in
  let eval fn = if api_decode_c_string (fn inp) = KOk inp then "valid_c" else "decimal_corrupt" in
  (eval api_encode_asm_string_upstream, eval api_encode_c_string)

let model_print_acsl_lbl lbl =
  let s = bs lbl in
  let eval fn = if api_parse_acsl_label (fn s) = KOk s then "valid_label" else "unquoted_invalid" in
  (eval api_print_acsl_label_upstream, eval api_print_acsl_label)

let model_libc_memset byte_s =
  let b = zs byte_s in
  let buf = api_libc_memset 4 b in
  let fmt ok = if ok then "sound" else "unsound" in
  (fmt (api_libc_memset_post_upstream buf b), fmt (api_libc_memset_post buf b))

let model_libc_strtod target =
  let loc = match target with "endptr" -> lOC_ENDPTR | "errno" -> lOC_ERRNO | _ -> failwith target in
  let fmt zs = if api_zone_mem loc (z 0) zs then "covered" else "omitted" in
  (fmt (api_libc_strtod_assigns_upstream true), fmt (api_libc_strtod_assigns true))

let model_libc_imaxdiv_perror kind =
  let fmt ok = if ok then "accepted" else "rejected" in
  match kind with
  | "imax_pos" -> (fmt (api_libc_imaxdiv_pre_upstream (z 7) (z 2)), fmt (api_libc_imaxdiv_pre (z 7) (z 2)))
  | "imax_zero_neg1" -> (fmt (api_libc_imaxdiv_pre_upstream (z 0) (z (-1))), fmt (api_libc_imaxdiv_pre (z 0) (z (-1))))
  | "perror_str" -> (fmt (api_libc_perror_pre_upstream (Some (bs "msg"))), fmt (api_libc_perror_pre (Some (bs "msg"))))
  | "perror_null" -> (fmt (api_libc_perror_pre_upstream None), fmt (api_libc_perror_pre None))
  | _ -> failwith kind

let model_math_frexp sign =
  let x, r = match sign with "pos" -> (f64_pos_two, f64_pos_half) | "neg" -> (f64_neg_two, f64_neg_half) | _ -> failwith sign in
  let fmt ok = if ok then "sound" else "unsound" in
  (fmt (api_math_frexp_check_post_upstream x r), fmt (api_math_frexp_check_post x r))

let model_math_fmod_atan2 kind =
  match kind with
  | "fmod_norm" ->
      let fmt l = if List.length l = 1 then "disjoint_1" else "overlap_2" in
      (fmt (api_math_fmod_behaviors_upstream FPNormal FPNormal), fmt (api_math_fmod_behaviors FPNormal FPNormal))
  | "fmod_nan_zero" ->
      let fmt l = if List.length l = 1 then "disjoint_1" else "overlap_2" in
      (fmt (api_math_fmod_behaviors_upstream FPNaN FPZero), fmt (api_math_fmod_behaviors FPNaN FPZero))
  | "atan2_errno" ->
      let fmt zs = if api_zone_mem lOC_ERRNO (z 0) zs then "covered" else "omitted" in
      (fmt (get_api_math_atan2_assigns_upstream ()), fmt (get_api_math_atan2_assigns ()))
  | _ -> failwith kind

let model_posix_strftime_dup kind =
  let fmt ok = if ok then "sound" else "unsound" in
  match kind with
  | "strftime_pos" -> (fmt (api_posix_strftime_post_upstream (z 16) (z 4)), fmt (api_posix_strftime_post (z 16) (z 4)))
  | "strftime_zero" -> (fmt (api_posix_strftime_post_upstream (z 0) (z 0)), fmt (api_posix_strftime_post (z 0) (z 0)))
  | "dup_higher" -> (fmt (api_posix_dup_post_upstream (z 3) (z 4)), fmt (api_posix_dup_post (z 4)))
  | "dup_lower" -> (fmt (api_posix_dup_post_upstream (z 4) (z 3)), fmt (api_posix_dup_post (z 3)))
  | _ -> failwith kind

let model_posix_recv_msgrcv kind =
  let fmt_s ok = if ok then "sound" else "unsound" in
  let fmt_c ok = if ok then "covered" else "omitted" in
  match kind with
  | "recv_norm" -> (fmt_s (api_posix_recv_post_upstream (z 8) (z 0) (z 4) (z 4)), fmt_s (api_posix_recv_post (z 8) (z 0) (z 4) (z 4)))
  | "recv_trunc" -> (fmt_s (api_posix_recv_post_upstream (z 4) mSG_TRUNC (z 20) (z 4)), fmt_s (api_posix_recv_post (z 4) mSG_TRUNC (z 20) (z 4)))
  | "msgrcv_mtype" ->
      (fmt_c (api_zone_mem (z 100) (z 0) (api_posix_msgrcv_assigns_upstream (z 100) (z 4))),
       fmt_c (api_zone_mem (z 100) (z 0) (api_posix_msgrcv_assigns (z 100) (z 4))))
  | "msgrcv_mtext" ->
      (fmt_c (api_zone_mem (z 100) (z 8) (api_posix_msgrcv_assigns_upstream (z 100) (z 4))),
       fmt_c (api_zone_mem (z 100) (z 8) (api_posix_msgrcv_assigns (z 100) (z 4))))
  | _ -> failwith kind

let model_cases file =
  let r_var_scanf_dir = ref []
  and r_var_lm_type = ref []
  and r_var_static_str = ref []
  and r_ana_undef_seq = ref []
  and r_ana_bitutils = ref []
  and r_ana_exn_disp = ref []
  and r_ana_logic_deps = ref []
  and r_print_dangling = ref []
  and r_print_tcast = ref []
  and r_print_asm_esc = ref []
  and r_print_acsl_lbl = ref []
  and r_libc_memset = ref []
  and r_libc_strtod = ref []
  and r_libc_imaxdiv_perror = ref []
  and r_math_frexp = ref []
  and r_math_fmod_atan2 = ref []
  and r_posix_strftime_dup = ref []
  and r_posix_recv_msgrcv = ref [] in
  let add r line (u, v) = r := Printf.sprintf "[%s,%s,%s]" (js line) (js u) (js v) :: !r in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | [ "VAR_SCANF_DIR"; _tag; sp ] -> add r_var_scanf_dir line (model_var_scanf_dir sp)
       | [ "VAR_LM_TYPE"; _tag; lm; cv ] -> add r_var_lm_type line (model_var_lm_type lm cv)
       | [ "VAR_STATIC_STR"; _tag; ic ] -> add r_var_static_str line (model_var_static_str ic)
       | [ "ANA_UNDEF_SEQ"; _tag; k ] -> add r_ana_undef_seq line (model_ana_undef_seq k)
       | [ "ANA_BITUTILS"; _tag; k ] -> add r_ana_bitutils line (model_ana_bitutils k)
       | [ "ANA_EXN_DISP"; _tag; k ] -> add r_ana_exn_disp line (model_ana_exn_disp k)
       | [ "ANA_LOGIC_DEPS"; _tag; k ] -> add r_ana_logic_deps line (model_ana_logic_deps k)
       | [ "PRINT_DANGLING"; _tag; k ] -> add r_print_dangling line (model_print_dangling k)
       | [ "PRINT_TCAST"; _tag; k ] -> add r_print_tcast line (model_print_tcast k)
       | [ "PRINT_ASM_ESC"; _tag; k ] -> add r_print_asm_esc line (model_print_asm_esc k)
       | [ "PRINT_ACSL_LBL"; _tag; lbl ] -> add r_print_acsl_lbl line (model_print_acsl_lbl lbl)
       | [ "LIBC_MEMSET"; _tag; bv ] -> add r_libc_memset line (model_libc_memset bv)
       | [ "LIBC_STRTOD"; _tag; tgt ] -> add r_libc_strtod line (model_libc_strtod tgt)
       | [ "LIBC_IMAXDIV_PERROR"; _tag; k ] -> add r_libc_imaxdiv_perror line (model_libc_imaxdiv_perror k)
       | [ "MATH_FREXP"; _tag; s ] -> add r_math_frexp line (model_math_frexp s)
       | [ "MATH_FMOD_ATAN2"; _tag; k ] -> add r_math_fmod_atan2 line (model_math_fmod_atan2 k)
       | [ "POSIX_STRFTIME_DUP"; _tag; k ] -> add r_posix_strftime_dup line (model_posix_strftime_dup k)
       | [ "POSIX_RECV_MSGRCV"; _tag; k ] -> add r_posix_recv_msgrcv line (model_posix_recv_msgrcv k)
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  let jlist r = "[" ^ String.concat "," (List.rev !r) ^ "]" in
  let entries =
    [
      ("var_scanf_dir", r_var_scanf_dir);
      ("var_lm_type", r_var_lm_type);
      ("var_static_str", r_var_static_str);
      ("ana_undef_seq", r_ana_undef_seq);
      ("ana_bitutils", r_ana_bitutils);
      ("ana_exn_disp", r_ana_exn_disp);
      ("ana_logic_deps", r_ana_logic_deps);
      ("print_dangling", r_print_dangling);
      ("print_tcast", r_print_tcast);
      ("print_asm_esc", r_print_asm_esc);
      ("print_acsl_lbl", r_print_acsl_lbl);
      ("libc_memset", r_libc_memset);
      ("libc_strtod", r_libc_strtod);
      ("libc_imaxdiv_perror", r_libc_imaxdiv_perror);
      ("math_frexp", r_math_frexp);
      ("math_fmod_atan2", r_math_fmod_atan2);
      ("posix_strftime_dup", r_posix_strftime_dup);
      ("posix_recv_msgrcv", r_posix_recv_msgrcv);
    ]
  in
  "{" ^ String.concat "," (List.map (fun (k, r) -> js k ^ ":" ^ jlist r) entries) ^ "}"

(* ------------------------------------------------------------------ *)
(* Main                                                                *)
(* ------------------------------------------------------------------ *)

let () =
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oracle = Sys.getenv "DIFF_ORACLE_FILE" in
  let cases = Sys.getenv "DIFF_PARTD_IN" in
  (* 1. Oracle replay *)
  let n_or, bad_or = oracle_replay ~record_kinds:true verified_cands oracle in
  let kinds = Hashtbl.fold (fun k v acc -> Printf.sprintf "%s:%d" (js k) v :: acc) oracle_by_kind [] in
  if bad_or > 0 then fail (Printf.sprintf "oracle replay: %d / %d lines disagree" bad_or n_or);
  Printf.printf "[diff-E] oracle replay: %d lines, %d disagreements\n" n_or bad_or;
  (* 2. All 38 defect witnesses + Wave 1D libc soundness checks *)
  let wit = witnesses () in
  List.iter (fun (id, ok) -> if not ok then fail (id ^ ": model witness check failed")) wit;
  let v18_ok =
    api_libc_strlcat_post (z 2) (z 2) (z 16) (z 4) (z 4)
    && not (api_libc_strlcat_post_upstream (z 2) (z 2) (z 16) (z 4) (z 4))
    && api_zone_mem (z 30) (z 0) (get_api_libc_pclose_assigns ())
    && not (api_zone_mem (z 30) (z 0) (get_api_libc_pclose_assigns_upstream ()))
    && api_libc_realpath_disjoint_ok true true true
    && not (api_libc_realpath_disjoint_ok_upstream true true true)
    && api_libc_freopen_post (z 31) (z 31)
    && not (api_libc_freopen_post_upstream (z 31) (z 31))
    && api_zone_mem (z 34) (z 5) (api_libc_iconv_assigns (z 8))
    && not (api_zone_mem (z 34) (z 5) (api_libc_iconv_assigns_upstream (z 8)))
    && api_zone_mem (z 39) (z 0) (api_libc_format_length_reads (z 39) (z 2))
    && not (api_zone_mem (z 39) (z 0) (api_libc_format_length_reads_upstream (z 39) (z 2)))
    && api_zone_mem (z 40) (z 0) (api_libc_wformat_length_reads (z 40) (z 7))
    && not (api_zone_mem (z 40) (z 0) (api_libc_wformat_length_reads_upstream (z 40) (z 7)))
  in
  if not v18_ok then fail "v18 libc soundness model check failed";
  let wit_ok = List.length (List.filter snd wit) in
  Printf.printf "[diff-E] defect witnesses: %d/%d passed\n" wit_ok (List.length wit);
  (* 3. Seeded property sweeps *)
  run_sweeps ();
  let sweeps_l = List.rev !sweeps in
  List.iter
    (fun (name, (checks, refuted)) ->
      let is_up = String.length name > 9 && String.sub name (String.length name - 9) 9 = "_upstream" in
      if checks = 0 then fail ("sweep " ^ name ^ " made no check");
      if (not is_up) && refuted > 0 then
        fail (Printf.sprintf "sweep %s: %d refutations of a verified operation" name refuted))
    sweeps_l;
  (* 4. Mutants *)
  let muts = mutants oracle in
  List.iter (fun (m, caught) -> if not caught then fail ("mutant survived: " ^ m)) muts;
  (* 5. Model side of Part D *)
  let model_d = model_cases cases in
  let ops = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) used []) in
  let total_checks = List.fold_left (fun acc (_, (c, _)) -> acc + c) 0 sweeps_l in
  let verified_checks =
    List.fold_left
      (fun acc (name, (c, _)) ->
        let is_up = String.length name > 9 && String.sub name (String.length name - 9) 9 = "_upstream" in
        if is_up then acc else acc + c)
      0 sweeps_l
  in
  let oc = open_out out in
  Printf.fprintf oc
    "{\"oracle_lines\":%d,\"oracle_disagreements\":%d,\"oracle_kinds\":{%s},\"witnesses\":{%s},\"sweeps\":{%s},\"sweep_checks\":%d,\"verified_sweep_checks\":%d,\"mutants\":{%s},\"mutants_caught\":%d,\"mutants_total\":%d,\"ops_called\":[%s],\"model_d\":%s,\"failures\":[%s]}\n"
    n_or bad_or
    (String.concat "," (List.sort compare kinds))
    (String.concat "," (List.map (fun (id, ok) -> Printf.sprintf "%s:%b" (js id) ok) wit))
    (String.concat ","
       (List.map (fun (k, (c, r)) -> Printf.sprintf "%s:{\"checks\":%d,\"refuted\":%d}" (js k) c r) sweeps_l))
    total_checks verified_checks
    (String.concat "," (List.map (fun (m, ok) -> Printf.sprintf "%s:%b" (js m) ok) muts))
    (List.length (List.filter snd muts)) (List.length muts)
    (String.concat "," (List.map js ops))
    model_d
    (String.concat "," (List.map js (List.rev !fails)));
  close_out oc;
  Printf.printf "[diff-E] %d sweep checks (%d verified), %d/%d mutants caught, %d/217 operations called, %d failures\n"
    total_checks verified_checks (List.length (List.filter snd muts)) (List.length muts) (List.length ops) (List.length !fails);
  if !fails <> [] then (
    List.iter (fun f -> Printf.printf "[diff-E] FAIL %s\n" f) (List.rev !fails);
    exit 1)
