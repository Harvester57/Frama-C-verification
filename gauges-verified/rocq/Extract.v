From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From GaugesVerified Require Import
  GaugesTypes GaugesBounds GaugesLattice GaugesTransfer GaugesCexp GaugesApi GaugesCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: 100% of the top-level theorems of the gauges files.         *)
(** GaugesTypes (0), GaugesBounds (122), GaugesLattice (48), GaugesTransfer (40), GaugesCexp (25), GaugesApi (29), GaugesCompCertBridge (73), NegativeWitnesses (42) *)
(** = 379 theorems.
    Classes: every theorem of the types, bounds, lattice, transfer and API
    files and the pure [Integers] theorems of the bridge must print
    "Closed under the global context"; bridge theorems over [Values],
    [Cop] and [Clight.eval_expr] may only use the 4 standard Stdlib.Reals
    axioms; bridge theorems over [ClightBigstep.exec_stmt] may additionally
    use CompCert's own [Events.external_functions_sem] and
    [Events.inline_assembly_sem]. *)
(** ========================================================================= *)

(* GaugesTypes (0 theorems) *)

(* GaugesBounds (120 theorems) *)
Print Assumptions GaugesBounds.gb_zero_sound.
Print Assumptions GaugesBounds.gb_zero_wf.
Print Assumptions GaugesBounds.gb_zero_inv.
Print Assumptions GaugesBounds.gb_singleton_sound.
Print Assumptions GaugesBounds.gb_singleton_wf.
Print Assumptions GaugesBounds.gb_singleton_inv.
Print Assumptions GaugesBounds.gb_equal_eq.
Print Assumptions GaugesBounds.gb_equal_refl.
Print Assumptions GaugesBounds.gb_is_included_sound.
Print Assumptions GaugesBounds.gb_add_sound.
Print Assumptions GaugesBounds.gb_add_wf.
Print Assumptions GaugesBounds.gb_neg_sound.
Print Assumptions GaugesBounds.gb_neg_wf.
Print Assumptions GaugesBounds.gb_mul_ct_sound.
Print Assumptions GaugesBounds.gb_mul_ct_wf.
Print Assumptions GaugesBounds.gb_join_sound_l.
Print Assumptions GaugesBounds.gb_join_sound_r.
Print Assumptions GaugesBounds.gb_join_wf.
Print Assumptions GaugesBounds.gb_mul_sound.
Print Assumptions GaugesBounds.gb_mul_wf.
Print Assumptions GaugesBounds.gb_narrow_sound.
Print Assumptions GaugesBounds.gb_narrow_wf_nb_r.
Print Assumptions GaugesBounds.gb_narrow_wf.
Print Assumptions GaugesBounds.gb_to_itv_wf.
Print Assumptions GaugesBounds.gb_to_itv_sound.
Print Assumptions GaugesBounds.gb_from_itv_sound.
Print Assumptions GaugesBounds.gb_from_itv_wf.
Print Assumptions GaugesBounds.gb_inject_range_sound_l.
Print Assumptions GaugesBounds.gb_inject_range_sound_r.
Print Assumptions GaugesBounds.gb_inject_range_wf.
Print Assumptions GaugesBounds.gb_inject_range_wf_nb.
Print Assumptions GaugesBounds.gb_singleton_wf_nb.
Print Assumptions GaugesBounds.gb_enlarge_sound_i.
Print Assumptions GaugesBounds.gb_enlarge_sound.
Print Assumptions GaugesBounds.gb_enlarge_wf.
Print Assumptions GaugesBounds.gb_enlarge_wf_nb.
Print Assumptions GaugesBounds.gb_succ_sound.
Print Assumptions GaugesBounds.gb_succ_wf.
Print Assumptions GaugesBounds.gb_succ_wf_nb.
Print Assumptions GaugesBounds.gb_join_wf_nb.
Print Assumptions GaugesBounds.gb_delta_wf.
Print Assumptions GaugesBounds.gb_delta_sound.
Print Assumptions GaugesBounds.gb_delta_not_pointwise.
Print Assumptions GaugesBounds.gb_widen_sound_l.
Print Assumptions GaugesBounds.gb_widen_sound_r.
Print Assumptions GaugesBounds.gb_widen_wf.
Print Assumptions GaugesBounds.in_scaled_zero.
Print Assumptions GaugesBounds.in_scaled_zero_inv.
Print Assumptions GaugesBounds.in_scaled_add.
Print Assumptions GaugesBounds.in_scaled_neg.
Print Assumptions GaugesBounds.in_scaled_mul_ct.
Print Assumptions GaugesBounds.in_scaled_mono.
Print Assumptions GaugesBounds.in_scaled_included.
Print Assumptions GaugesBounds.in_scaled_gb_mul.
Print Assumptions GaugesBounds.in_scaled_gb_mul_nb.
Print Assumptions GaugesBounds.in_scaled_succ.
Print Assumptions GaugesBounds.in_scaled_0.
Print Assumptions GaugesBounds.gb_backward_nb_sound.
Print Assumptions GaugesBounds.gv_of_int_wf.
Print Assumptions GaugesBounds.gv_of_int_sound.
Print Assumptions GaugesBounds.gv_add_wf.
Print Assumptions GaugesBounds.gv_add_sound.
Print Assumptions GaugesBounds.gv_neg_wf.
Print Assumptions GaugesBounds.gv_neg_sound.
Print Assumptions GaugesBounds.gv_scale_wf.
Print Assumptions GaugesBounds.gv_scale_sound.
Print Assumptions GaugesBounds.gv_shift_wf.
Print Assumptions GaugesBounds.gv_shift_sound.
Print Assumptions GaugesBounds.gv_project_int_sound.
Print Assumptions GaugesBounds.gauge_ct_wf.
Print Assumptions GaugesBounds.gauge_ct_sound.
Print Assumptions GaugesBounds.gauge_add_wf.
Print Assumptions GaugesBounds.gauge_add_sound.
Print Assumptions GaugesBounds.gauge_neg_wf.
Print Assumptions GaugesBounds.gauge_neg_sound.
Print Assumptions GaugesBounds.gauge_mul_ct_wf.
Print Assumptions GaugesBounds.gauge_mul_ct_sound.
Print Assumptions GaugesBounds.gauge_mul_wf.
Print Assumptions GaugesBounds.gauge_mul_sound.
Print Assumptions GaugesBounds.gauge_sub_wf.
Print Assumptions GaugesBounds.gauge_sub_sound.
Print Assumptions GaugesBounds.g_extract_gauge_wf.
Print Assumptions GaugesBounds.g_extract_gauge_sound.
Print Assumptions GaugesBounds.g_eval_gauge_wf.
Print Assumptions GaugesBounds.g_eval_gauge_sound.
Print Assumptions GaugesBounds.g_store_gauge_wf.
Print Assumptions GaugesBounds.g_store_gauge_sound.
Print Assumptions GaugesBounds.g_kill_base_wf.
Print Assumptions GaugesBounds.g_kill_base_sound_gen.
Print Assumptions GaugesBounds.g_kill_base_sound.
Print Assumptions GaugesBounds.g_kill_pset_wf.
Print Assumptions GaugesBounds.g_kill_pset_sound.
Print Assumptions GaugesBounds.g_top_wf.
Print Assumptions GaugesBounds.g_top_sound.
Print Assumptions GaugesBounds.gv_join_same_wf.
Print Assumptions GaugesBounds.gv_join_same_sound_l.
Print Assumptions GaugesBounds.gv_join_same_sound_r.
Print Assumptions GaugesBounds.mv_join_same_wf.
Print Assumptions GaugesBounds.gv_widen_wf.
Print Assumptions GaugesBounds.gv_widen_sound_l.
Print Assumptions GaugesBounds.gv_widen_sound_r.
Print Assumptions GaugesBounds.mv_widen_wf.
Print Assumptions GaugesBounds.gv_is_included_sound.
Print Assumptions GaugesBounds.mv_is_included_spec.
Print Assumptions GaugesBounds.mv_equal_spec.
Print Assumptions GaugesBounds.mc_get_join.
Print Assumptions GaugesBounds.mc_get_widen.
Print Assumptions GaugesBounds.mc_join_wf.
Print Assumptions GaugesBounds.mc_widen_wf.
Print Assumptions GaugesBounds.mc_is_included_spec.
Print Assumptions GaugesBounds.mc_get_restrict.
Print Assumptions GaugesBounds.mc_restrict_wf.
Print Assumptions GaugesBounds.delta_mv_wf.
Print Assumptions GaugesBounds.gv_minus_bounds_wf.
Print Assumptions GaugesBounds.gv_minus_bounds_sound.
Print Assumptions GaugesBounds.gv_minus1_wf.
Print Assumptions GaugesBounds.gv_minus1_sound.
Print Assumptions GaugesBounds.gv_minus1_step.
Print Assumptions GaugesBounds.mv_minus_mc_wf.
Print Assumptions GaugesBounds.gv_forget1_wf.
Print Assumptions GaugesBounds.gv_forget1_sound.
Print Assumptions GaugesBounds.mv_forget_wf.

(* GaugesLattice (42 theorems) *)
Print Assumptions GaugesLattice.gs_le_sound.
Print Assumptions GaugesLattice.g_enter_loop_wf.
Print Assumptions GaugesLattice.g_enter_loop_sound.
Print Assumptions GaugesLattice.g_inc_wf.
Print Assumptions GaugesLattice.g_inc_sound.
Print Assumptions GaugesLattice.g_leave_loop_wf.
Print Assumptions GaugesLattice.g_leave_loop_sound.
Print Assumptions GaugesLattice.g_kill_bases_wf.
Print Assumptions GaugesLattice.g_kill_bases_sound.
Print Assumptions GaugesLattice.remove_coeffs_wf.
Print Assumptions GaugesLattice.join_iterations_sound.
Print Assumptions GaugesLattice.g_join_wf.
Print Assumptions GaugesLattice.g_join_sound_l.
Print Assumptions GaugesLattice.g_join_sound_r.
Print Assumptions GaugesLattice.g_is_included_sound.
Print Assumptions GaugesLattice.g_narrow_wf.
Print Assumptions GaugesLattice.g_narrow_sound.
Print Assumptions GaugesLattice.g_widen_wf.
Print Assumptions GaugesLattice.g_widen_sound_l.
Print Assumptions GaugesLattice.g_widen_sound_r.
Print Assumptions GaugesLattice.g_widen_gen_wf.
Print Assumptions GaugesLattice.g_widen_gen_sound_l.
Print Assumptions GaugesLattice.g_widen_gen_sound_r.
Print Assumptions GaugesLattice.g_join_upstream_unsound.
Print Assumptions GaugesLattice.g_widen_upstream_unsound.
Print Assumptions GaugesLattice.cex_join_fixed.
Print Assumptions GaugesLattice.g_enter_loop_ids.
Print Assumptions GaugesLattice.g_enter_loop_nodup.
Print Assumptions GaugesLattice.g_inc_ids.
Print Assumptions GaugesLattice.g_inc_nodup.
Print Assumptions GaugesLattice.g_leave_loop_ids.
Print Assumptions GaugesLattice.g_leave_loop_nodup.
Print Assumptions GaugesLattice.g_kill_bases_ids.
Print Assumptions GaugesLattice.g_kill_bases_nodup.
Print Assumptions GaugesLattice.g_narrow_ids.
Print Assumptions GaugesLattice.g_narrow_nodup.
Print Assumptions GaugesLattice.g_join_gen_ids.
Print Assumptions GaugesLattice.g_join_ids.
Print Assumptions GaugesLattice.g_join_nodup.
Print Assumptions GaugesLattice.g_widen_gen_ids.
Print Assumptions GaugesLattice.g_widen_ids.
Print Assumptions GaugesLattice.g_widen_nodup.
Print Assumptions GaugesLattice.g_inc_hc_eq.
Print Assumptions GaugesLattice.g_leave_loop_hc_eq.
Print Assumptions GaugesLattice.g_kill_bases_hc_eq.
Print Assumptions GaugesLattice.g_join_hc_eq.
Print Assumptions GaugesLattice.g_is_included_hc_eq.
Print Assumptions GaugesLattice.g_widen_hc_eq.

(* GaugesTransfer (37 theorems) *)
Print Assumptions GaugesTransfer.g_translate_exp_wf.
Print Assumptions GaugesTransfer.g_translate_exp_sound.
Print Assumptions GaugesTransfer.g_kill_list_wf.
Print Assumptions GaugesTransfer.g_kill_list_sound.
Print Assumptions GaugesTransfer.g_assign_wf.
Print Assumptions GaugesTransfer.g_assign_var_sound.
Print Assumptions GaugesTransfer.g_assign_sound.
Print Assumptions GaugesTransfer.g_assign_incr_sound.
Print Assumptions GaugesTransfer.g_assign_decr_sound.
Print Assumptions GaugesTransfer.g_eval_var_wf.
Print Assumptions GaugesTransfer.g_eval_var_sound.
Print Assumptions GaugesTransfer.g_backward_loop_sound.
Print Assumptions GaugesTransfer.g_assume_sound.
Print Assumptions GaugesTransfer.g_assume_loop_ids.
Print Assumptions GaugesTransfer.g_store_gauge_ct_total.
Print Assumptions GaugesTransfer.g_bind_arg_wf.
Print Assumptions GaugesTransfer.g_bind_arg_sound.
Print Assumptions GaugesTransfer.g_bind_arg_none_sound.
Print Assumptions GaugesTransfer.g_bind_args_wf.
Print Assumptions GaugesTransfer.g_bind_args_sound.
Print Assumptions GaugesTransfer.g_start_call_wf.
Print Assumptions GaugesTransfer.g_start_call_sound.
Print Assumptions GaugesTransfer.g_translate_exp_upstream_cast_unsound.
Print Assumptions GaugesTransfer.g_translate_exp_upstream_ptr_arith_unsound.
Print Assumptions GaugesTransfer.g_translate_exp_upstream_truncation_unsound.
Print Assumptions GaugesTransfer.g_coeffs_truncated_dense.
Print Assumptions GaugesTransfer.g_gauge_from_state_upstream_dense.
Print Assumptions GaugesTransfer.g_backward_loop_duplicate_ids_unsound.
Print Assumptions GaugesTransfer.g_translate_exp_store_total.
Print Assumptions GaugesTransfer.g_assign_var_store.
Print Assumptions GaugesTransfer.g_store_gauge_loop_ids.
Print Assumptions GaugesTransfer.g_kill_list_loop_ids.
Print Assumptions GaugesTransfer.g_assign_gen_loop_ids.
Print Assumptions GaugesTransfer.g_assign_loop_ids.
Print Assumptions GaugesTransfer.g_bind_arg_loop_ids.
Print Assumptions GaugesTransfer.g_bind_args_loop_ids.
Print Assumptions GaugesTransfer.g_start_call_loops.
Print Assumptions GaugesTransfer.g_kill_list_hc_eq.
Print Assumptions GaugesTransfer.g_assign_hc_eq.
Print Assumptions GaugesTransfer.g_start_call_hc_eq.

(* GaugesApi (18 theorems) *)
Print Assumptions GaugesApi.api_empty_sound.
Print Assumptions GaugesApi.api_translate_exp_sound.
Print Assumptions GaugesApi.api_assign_sound.
Print Assumptions GaugesApi.api_kill_list_sound.
Print Assumptions GaugesApi.api_eval_var_sound.
Print Assumptions GaugesApi.api_backward_loop_sound.
Print Assumptions GaugesApi.api_assume_sound.
Print Assumptions GaugesApi.api_start_call_sound.
Print Assumptions GaugesApi.api_enter_loop_sound.
Print Assumptions GaugesApi.api_inc_sound.
Print Assumptions GaugesApi.api_leave_loop_sound.
Print Assumptions GaugesApi.api_join_sound.
Print Assumptions GaugesApi.api_is_included_sound.
Print Assumptions GaugesApi.api_widen_sound.
Print Assumptions GaugesApi.api_narrow_sound.
Print Assumptions GaugesApi.api_kill_bases_sound.
Print Assumptions GaugesApi.api_join_upstream_unsound.
Print Assumptions GaugesApi.api_widen_upstream_unsound.
Print Assumptions GaugesApi.api_gauges_enter_loop_checked_sound.
Print Assumptions GaugesApi.api_gauges_leave_loop_checked_sound.
Print Assumptions GaugesApi.api_gauges_translate_cexp_sound.
Print Assumptions GaugesApi.api_gauges_assign_cexp_sound.
Print Assumptions GaugesApi.api_gauges_is_included_checked_hc_sound.
Print Assumptions GaugesApi.api_gauges_join_checked_hc_sound.
Print Assumptions GaugesApi.api_gauges_widen_checked_hc_sound.
Print Assumptions GaugesApi.api_gauges_inc_checked_hc_sound.
Print Assumptions GaugesApi.api_gauges_leave_loop_checked_hc_sound.
Print Assumptions GaugesApi.api_gauges_kill_pset_checked_hc_sound.
Print Assumptions GaugesApi.api_gauges_assign_cexp_hc_sound.

(* GaugesCexp (25 theorems) *)
Print Assumptions GaugesCexp.canon_amap_find.
Print Assumptions GaugesCexp.canon_gstate_wf.
Print Assumptions GaugesCexp.canon_gstate_sound.
Print Assumptions GaugesCexp.lower_gauge_cexp_wf.
Print Assumptions GaugesCexp.gauges_enter_loop_checked_wf.
Print Assumptions GaugesCexp.gauges_enter_loop_checked_sound.
Print Assumptions GaugesCexp.gauges_leave_loop_checked_wf.
Print Assumptions GaugesCexp.gauges_leave_loop_checked_sound.
Print Assumptions GaugesCexp.gauges_inc_checked_wf.
Print Assumptions GaugesCexp.gauges_inc_checked_sound.
Print Assumptions GaugesCexp.gauges_join_checked_sound.
Print Assumptions GaugesCexp.gauges_widen_checked_sound.
Print Assumptions GaugesCexp.gauges_is_included_checked_sound.
Print Assumptions GaugesCexp.gauges_translate_cexp_sound.
Print Assumptions GaugesCexp.gauges_assign_cexp_sound.
Print Assumptions GaugesCexp.gauges_assume_checked_sound.
Print Assumptions GaugesCexp.gauges_is_included_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_join_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_widen_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_inc_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_leave_loop_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_kill_bases_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_kill_pset_checked_hc_sound.
Print Assumptions GaugesCexp.gauges_start_call_checked_hc_eq.
Print Assumptions GaugesCexp.gauges_assign_cexp_hc_eq.

(* GaugesCompCertBridge (73 theorems) *)
Print Assumptions GaugesCompCertBridge.bridge_int_add_wrap.
Print Assumptions GaugesCompCertBridge.bridge_int_sub_wrap.
Print Assumptions GaugesCompCertBridge.bridge_int_mul_wrap.
Print Assumptions GaugesCompCertBridge.bridge_int_neg_wrap.
Print Assumptions GaugesCompCertBridge.bridge_int_mul_const_wrap.
Print Assumptions GaugesCompCertBridge.bridge_int_add_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_int_sub_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_int_mul_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_int_neg_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_int_mul_const_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_long_add_wrap.
Print Assumptions GaugesCompCertBridge.bridge_long_sub_wrap.
Print Assumptions GaugesCompCertBridge.bridge_long_mul_wrap.
Print Assumptions GaugesCompCertBridge.bridge_long_neg_wrap.
Print Assumptions GaugesCompCertBridge.bridge_long_mul_const_wrap.
Print Assumptions GaugesCompCertBridge.bridge_long_add_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_long_sub_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_long_mul_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_long_neg_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_long_mul_const_no_overflow.
Print Assumptions GaugesCompCertBridge.bridge_int_sign_ext_cast.
Print Assumptions GaugesCompCertBridge.bridge_int_zero_ext_cast.
Print Assumptions GaugesCompCertBridge.bridge_int_reinterpret_cast.
Print Assumptions GaugesCompCertBridge.bridge_long_reinterpret_cast.
Print Assumptions GaugesCompCertBridge.bridge_long_of_int_cast.
Print Assumptions GaugesCompCertBridge.bridge_int_of_long_cast.
Print Assumptions GaugesCompCertBridge.bridge_long_sign_ext_cast.
Print Assumptions GaugesCompCertBridge.bridge_long_zero_ext_cast.
Print Assumptions GaugesCompCertBridge.bridge_sem_binop_sound.
Print Assumptions GaugesCompCertBridge.bridge_sem_neg_sound.
Print Assumptions GaugesCompCertBridge.bridge_cast_int_int_sound.
Print Assumptions GaugesCompCertBridge.bridge_sem_cast_sound.
Print Assumptions GaugesCompCertBridge.bridge_sem_lt_sound.
Print Assumptions GaugesCompCertBridge.bridge_gamma_empty.
Print Assumptions GaugesCompCertBridge.bridge_enter_loop_sound.
Print Assumptions GaugesCompCertBridge.bridge_inc_sound.
Print Assumptions GaugesCompCertBridge.bridge_leave_loop_sound.
Print Assumptions GaugesCompCertBridge.bridge_join_sound_l.
Print Assumptions GaugesCompCertBridge.bridge_join_sound_r.
Print Assumptions GaugesCompCertBridge.bridge_widen_sound_l.
Print Assumptions GaugesCompCertBridge.bridge_widen_sound_r.
Print Assumptions GaugesCompCertBridge.bridge_is_included_sound.
Print Assumptions GaugesCompCertBridge.bridge_bind_arg_sound.
Print Assumptions GaugesCompCertBridge.bridge_eval_var_sound.
Print Assumptions GaugesCompCertBridge.bridge_assume_sound.
Print Assumptions GaugesCompCertBridge.bridge_no_alarm_wrap.
Print Assumptions GaugesCompCertBridge.bridge_eval_expr_gexp_sem.
Print Assumptions GaugesCompCertBridge.bridge_translate_exp_sound.
Print Assumptions GaugesCompCertBridge.bridge_translate_exp_wrap_sound.
Print Assumptions GaugesCompCertBridge.bridge_expr_defined_sound.
Print Assumptions GaugesCompCertBridge.bridge_sset_sound.
Print Assumptions GaugesCompCertBridge.bridge_sset_wrap_sound.
Print Assumptions GaugesCompCertBridge.bridge_sset_kill_sound.
Print Assumptions GaugesCompCertBridge.bridge_stmt_skip.
Print Assumptions GaugesCompCertBridge.bridge_stmt_break.
Print Assumptions GaugesCompCertBridge.bridge_stmt_continue.
Print Assumptions GaugesCompCertBridge.bridge_stmt_seq.
Print Assumptions GaugesCompCertBridge.bridge_stmt_ifthenelse.
Print Assumptions GaugesCompCertBridge.bridge_stmt_sset.
Print Assumptions GaugesCompCertBridge.bridge_stmt_sset_kill.
Print Assumptions GaugesCompCertBridge.bridge_guard_lt_sound.
Print Assumptions GaugesCompCertBridge.bridge_sloop_exit.
Print Assumptions GaugesCompCertBridge.bridge_sloop_sound.
Print Assumptions GaugesCompCertBridge.bridge_sloop_skip_sound.
Print Assumptions GaugesCompCertBridge.bridge_loop_entry_sound.
Print Assumptions GaugesCompCertBridge.bridge_stmt_sloop.
Print Assumptions GaugesCompCertBridge.bridge_wf_gstate_b_sound.
Print Assumptions GaugesCompCertBridge.bridge_counted_body_sound.
Print Assumptions GaugesCompCertBridge.bridge_affine_readout.
Print Assumptions GaugesCompCertBridge.bridge_example_a_exit_interval.
Print Assumptions GaugesCompCertBridge.bridge_example_a_sound.
Print Assumptions GaugesCompCertBridge.bridge_example_b_exit_interval.
Print Assumptions GaugesCompCertBridge.bridge_example_b_sound.

(* NegativeWitnesses (42 theorems) *)
From GaugesVerified Require NegativeWitnesses.
Print Assumptions NegativeWitnesses.refute_join_iterations_swap.
Print Assumptions NegativeWitnesses.refute_join_iterations_swap_widen.
Print Assumptions NegativeWitnesses.fixed_join_iterations_swap_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_join_iterations_swap_widen_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_join_iterations_swap_instance.
Print Assumptions NegativeWitnesses.companion_join_iterations_swap_single_loop_instance.
Print Assumptions NegativeWitnesses.companion_messy_join_empty_outside_gamma.
Print Assumptions NegativeWitnesses.refute_messy_join.
Print Assumptions NegativeWitnesses.fixed_messy_join_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_messy_join_none_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_messy_join_is_included_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_messy_join_instance.
Print Assumptions NegativeWitnesses.companion_messy_join_top_keeps_stack.
Print Assumptions NegativeWitnesses.refute_pointer_narrow_cast.
Print Assumptions NegativeWitnesses.fixed_pointer_narrow_cast_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_pointer_narrow_cast_instance.
Print Assumptions NegativeWitnesses.refute_pointer_narrow_cast_assign.
Print Assumptions NegativeWitnesses.fixed_pointer_narrow_cast_assign_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_absolute_pointer_wrap.
Print Assumptions NegativeWitnesses.fixed_absolute_pointer_wrap_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_absolute_pointer_wrap_instance.
Print Assumptions NegativeWitnesses.refute_gauge_from_state_truncation.
Print Assumptions NegativeWitnesses.fixed_gauge_from_state_truncation_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_gauge_from_state_truncation_dense.
Print Assumptions NegativeWitnesses.companion_gauge_from_state_truncation_store_dense.
Print Assumptions NegativeWitnesses.refute_backward_loop_distinct_ids.
Print Assumptions NegativeWitnesses.fixed_backward_loop_distinct_ids_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_backward_loop_distinct_ids_preserved.
Print Assumptions NegativeWitnesses.refute_bounds_delta_not_pointwise.
Print Assumptions NegativeWitnesses.fixed_bounds_delta_not_pointwise_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_bounds_delta_not_pointwise_difference.
Print Assumptions NegativeWitnesses.refute_store_gauge_precise_coeff.
Print Assumptions NegativeWitnesses.fixed_store_gauge_precise_coeff_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_store_gauge_precise_coeff_instance.
Print Assumptions NegativeWitnesses.refute_empty_loop_stack_inc.
Print Assumptions NegativeWitnesses.refute_empty_loop_stack_leave.
Print Assumptions NegativeWitnesses.fixed_empty_loop_stack_inc_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_empty_loop_stack_leave_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_empty_loop_stack_in_loop.
Print Assumptions NegativeWitnesses.refute_mul_ct_zero_imprecise.
Print Assumptions NegativeWitnesses.fixed_mul_ct_zero_imprecise_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_mul_ct_zero_imprecise_instance.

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
Extract Inlined Constant Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.gcdn => "(fun _ a b -> Zarith_shim.z_gcd a b)".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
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
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant BinPos.Pos.succ_double_mask => "(fun x -> x)".
Extract Inlined Constant BinPos.Pos.double_mask => "(fun x -> x)".
Extract Inlined Constant BinPos.Pos.double_pred_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ_double_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.double_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.double_pred_mask => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.sqrtrem => "(fun a -> (a, a))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".

(* GAUGES_CORE: 125 operations. *)
Extraction "gauges_core_rocq.ml"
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
  GaugesApi.api_gauges_assign_cexp_hc.
