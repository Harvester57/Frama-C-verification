From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From EvaInfraVerified Require
  EvaAstSpec EvaAutomata EvalTypWiden ResultsQueries BuiltinsDispatch
  EvaInfraApi EvaInfraCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of EvaInfra_core (107 theorems).     *)
(** EvaAstSpec (12), EvaAutomata (10), EvalTypWiden (13), ResultsQueries (11),*)
(** BuiltinsDispatch (10), EvaInfraApi (3), EvaInfraCompCertBridge (18),      *)
(** NegativeWitnesses (30).                                                   *)
(** ========================================================================= *)

(* EvaAstSpec (12 theorems) *)
Print Assumptions EvaAstSpec.unroll_typ_idempotent.
Print Assumptions EvaAstSpec.remove_qualifiers_idempotent.
Print Assumptions EvaAstSpec.invert_relation_involutive.
Print Assumptions EvaAstSpec.build_field_handles_typedef.
Print Assumptions EvaAstSpec.build_lval_wf_typ.
Print Assumptions EvaAstSpec.exp_eqb_preserves_typ_wf.
Print Assumptions EvaAstSpec.normalize_condition_float_rel_sound.
Print Assumptions EvaAstSpec.eval_float_rel_eq_ne_invert.
Print Assumptions EvaAstSpec.const_fold_land_lor_preserves_int_typ.
Print Assumptions EvaAstSpec.const_fold_land_lor_sound_bool.
Print Assumptions EvaAstSpec.deps_of_exp_noninterference.
Print Assumptions EvaAstSpec.height_exp_nonneg.

(* EvaAutomata (10 theorems) *)
Print Assumptions EvaAutomata.wto_priority_loop_head_strict.
Print Assumptions EvaAutomata.wto_priority_bounds.
Print Assumptions EvaAutomata.loop_stmt_on_loop_head.
Print Assumptions EvaAutomata.is_back_edge_iff_head_in_index.
Print Assumptions EvaAutomata.wto_index_diff_self_empty.
Print Assumptions EvaAutomata.wto_index_diff_enter_child.
Print Assumptions EvaAutomata.wto_index_diff_leave_parent.
Print Assumptions EvaAutomata.cfg_reach_trans.
Print Assumptions EvaAutomata.scope_enter_leave_roundtrip.
Print Assumptions EvaAutomata.run_scope_app.

(* EvalTypWiden (13 theorems) *)
Print Assumptions EvalTypWiden.ik_attrs_range_wf.
Print Assumptions EvalTypWiden.range_lower_le_upper.
Print Assumptions EvalTypWiden.range_inclusion_sound.
Print Assumptions EvalTypWiden.range_inclusion_refl.
Print Assumptions EvalTypWiden.range_inclusion_trans.
Print Assumptions EvalTypWiden.need_cast_refl.
Print Assumptions EvalTypWiden.need_cast_ptr_align_sound.
Print Assumptions EvalTypWiden.need_cast_int_to_ptr_required.
Print Assumptions EvalTypWiden.compatible_functions_non_fun_safe.
Print Assumptions EvalTypWiden.next_upper_threshold_ge.
Print Assumptions EvalTypWiden.dynamic_bases_total_on_top.
Print Assumptions EvalTypWiden.split_codec_roundtrip.
Print Assumptions EvalTypWiden.get_flow_annot_preserves_order.

(* ResultsQueries (11 theorems) *)
Print Assumptions ResultsQueries.res_empty_reachable_duality.
Print Assumptions ResultsQueries.res_top_not_empty.
Print Assumptions ResultsQueries.res_cvalue_reachable_not_empty.
Print Assumptions ResultsQueries.res_by_callstack_cvalue_empty.
Print Assumptions ResultsQueries.res_is_bottom_consolidated_iff.
Print Assumptions ResultsQueries.callee_verified_filters_under_arity.
Print Assumptions ResultsQueries.eva_results_roundtrip_preserves_consolidated.
Print Assumptions ResultsQueries.eva_results_roundtrip_never_promotes_dead.
Print Assumptions ResultsQueries.red_is_red_finds_kglobal_at_entry.
Print Assumptions ResultsQueries.red_is_red_finds_added_stmt.
Print Assumptions ResultsQueries.backward_location_aggregate_preserves_padded.

(* BuiltinsDispatch (10 theorems) *)
Print Assumptions BuiltinsDispatch.inconsistent_builtin_typ_typedef_match.
Print Assumptions BuiltinsDispatch.inconsistent_builtin_typ_rejects_non_fun.
Print Assumptions BuiltinsDispatch.dispatch_args_ignores_extra_on_non_variadic.
Print Assumptions BuiltinsDispatch.process_result_preserves_clobbered.
Print Assumptions BuiltinsDispatch.process_result_no_bottom_states.
Print Assumptions BuiltinsDispatch.frama_c_assert_never_crashes.
Print Assumptions BuiltinsDispatch.frama_c_assert_bottom_not_true.
Print Assumptions BuiltinsDispatch.frama_c_assert_scalar_sound.
Print Assumptions BuiltinsDispatch.abstract_cardinal_pos_on_nonempty.
Print Assumptions BuiltinsDispatch.abstract_min_le_max.

(* EvaInfraApi (3 theorems) *)
Print Assumptions EvaInfraApi.api_invert_relation_involutive.
Print Assumptions EvaInfraApi.api_verified_vs_upstream_clobbered.
Print Assumptions EvaInfraApi.api_verified_assert_never_crashes.

(* EvaInfraCompCertBridge (18 theorems) *)
Print Assumptions EvaInfraCompCertBridge.compcert_float_eq_ne_invert.
Print Assumptions EvaInfraCompCertBridge.compcert_nan_lt_not_ge.
Print Assumptions EvaInfraCompCertBridge.compcert_witness_single_vs_double_bits.
Print Assumptions EvaInfraCompCertBridge.compcert_int64_to_f32_double_rounding_differs.
Print Assumptions EvaInfraCompCertBridge.compcert_int32_signed_bounds.
Print Assumptions EvaInfraCompCertBridge.compcert_int32_unsigned_bounds.
Print Assumptions EvaInfraCompCertBridge.compcert_int64_signed_bounds.
Print Assumptions EvaInfraCompCertBridge.compcert_int64_unsigned_bounds.
Print Assumptions EvaInfraCompCertBridge.compcert_int_signed_in_range32.
Print Assumptions EvaInfraCompCertBridge.compcert_int64_unsigned_in_range64.
Print Assumptions EvaInfraCompCertBridge.compcert_bool_range_contains_cop_bool.
Print Assumptions EvaInfraCompCertBridge.compcert_need_cast_preserves_ptrofs_align.
Print Assumptions EvaInfraCompCertBridge.compcert_clight_const_int_eval.
Print Assumptions EvaInfraCompCertBridge.compcert_clight_const_add_eval.
Print Assumptions EvaInfraCompCertBridge.compcert_clight_lval_var_load.
Print Assumptions EvaInfraCompCertBridge.compcert_clight_sseq_cfg_reach.
Print Assumptions EvaInfraCompCertBridge.compcert_clight_sifthenelse_cfg_reach.
Print Assumptions EvaInfraCompCertBridge.compcert_mem_free_revokes_local_perm.

(* NegativeWitnesses (30 theorems) *)
Print Assumptions NegativeWitnesses.refute_normalize_condition_nan.
Print Assumptions NegativeWitnesses.fixed_normalize_condition_nan_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_const_fold_land_and_double_round.
Print Assumptions NegativeWitnesses.companion_const_fold_land_and_double_round_wrong_value.
Print Assumptions NegativeWitnesses.fixed_const_fold_land_and_double_round_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_build_field_typedef_crash.
Print Assumptions NegativeWitnesses.fixed_build_field_typedef_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_eval_typ_need_cast_pointer_alarms.
Print Assumptions NegativeWitnesses.fixed_eval_typ_need_cast_pointer_alarms_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_eval_typ_bitfield_and_funptr_crash.
Print Assumptions NegativeWitnesses.fixed_eval_typ_bitfield_and_funptr_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_widen_dynamic_top_crash.
Print Assumptions NegativeWitnesses.fixed_widen_dynamic_top_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_eva_annotations_cases_collision.
Print Assumptions NegativeWitnesses.fixed_eva_annotations_cases_collision_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_cvalue_queries_backward_aggregate_padding.
Print Assumptions NegativeWitnesses.fixed_cvalue_queries_backward_aggregate_padding_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_eva_results_roundtrip_dead_to_valid.
Print Assumptions NegativeWitnesses.fixed_eva_results_roundtrip_dead_to_valid_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_results_queries_bottom_empty_top_callee.
Print Assumptions NegativeWitnesses.fixed_results_queries_bottom_empty_top_callee_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_red_statuses_kglobal_and_at_label.
Print Assumptions NegativeWitnesses.fixed_red_statuses_kglobal_and_at_label_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_builtins_result_drops_clobbered.
Print Assumptions NegativeWitnesses.fixed_builtins_result_drops_clobbered_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_builtins_typedef_fn_and_extra_args.
Print Assumptions NegativeWitnesses.fixed_builtins_typedef_fn_and_extra_args_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_builtins_misc_assert_struct.
Print Assumptions NegativeWitnesses.companion_builtins_misc_assert_struct_uninit_true.
Print Assumptions NegativeWitnesses.fixed_builtins_misc_assert_struct_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
(** ========================================================================= *)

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
Extract Inlined Constant Z.odd => "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even => "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "Zarith_shim.z_sub".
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
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Z.to_pos => "(fun x -> x)".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even => "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> x)".

(* EVA_INFRA_CORE: 63 operations. *)
Extraction "eva_infra_core_rocq.ml"
  EvaInfraApi.api_rel_of_code
  EvaInfraApi.api_rel_to_code
  EvaInfraApi.api_invert_relation
  EvaInfraApi.api_eval_norm_float_cond_upstream
  EvaInfraApi.api_eval_norm_float_cond
  EvaInfraApi.api_const_fold_land_val_upstream
  EvaInfraApi.api_const_fold_land_val
  EvaInfraApi.api_int_to_f32_double_upstream
  EvaInfraApi.api_int_to_f32_single
  EvaInfraApi.api_build_field_typedef_upstream
  EvaInfraApi.api_build_field_typedef
  EvaInfraApi.api_build_lval_const_typ_match_upstream
  EvaInfraApi.api_build_lval_const_typ_match
  EvaInfraApi.api_wto_priority_upstream
  EvaInfraApi.api_wto_priority
  EvaInfraApi.api_is_back_edge
  EvaInfraApi.api_wto_index_diff
  EvaInfraApi.api_loop_stmt
  EvaInfraApi.api_range_lower_bound_opt
  EvaInfraApi.api_range_upper_bound_opt
  EvaInfraApi.api_range_inclusion
  EvaInfraApi.api_ik_attrs_range_upstream
  EvaInfraApi.api_ik_attrs_range
  EvaInfraApi.api_need_cast_ptr_upstream
  EvaInfraApi.api_need_cast_ptr
  EvaInfraApi.api_need_cast_ulong_to_ptr_upstream
  EvaInfraApi.api_need_cast_ulong_to_ptr
  EvaInfraApi.api_compatible_functions_nonfun_safe
  EvaInfraApi.api_insert_sorted_z
  EvaInfraApi.api_next_upper_threshold
  EvaInfraApi.api_dynamic_bases_top_upstream
  EvaInfraApi.api_dynamic_bases_top
  EvaInfraApi.api_split_roundtrip_str0_is_cases_upstream
  EvaInfraApi.api_split_roundtrip_str0_is_cases
  EvaInfraApi.api_res_top_is_empty_upstream
  EvaInfraApi.api_res_top_is_empty
  EvaInfraApi.api_res_cvalue_is_empty_upstream
  EvaInfraApi.api_res_cvalue_is_empty
  EvaInfraApi.api_res_by_callstack_cvalue_upstream
  EvaInfraApi.api_res_by_callstack_cvalue
  EvaInfraApi.api_res_eval_bot_is_bottom_upstream
  EvaInfraApi.api_res_eval_bot_is_bottom
  EvaInfraApi.api_res_callee_upstream
  EvaInfraApi.api_res_callee
  EvaInfraApi.api_eva_results_preserves_dead_upstream
  EvaInfraApi.api_eva_results_preserves_dead
  EvaInfraApi.api_red_kglobal_is_red_upstream
  EvaInfraApi.api_red_kglobal_is_red
  EvaInfraApi.api_backward_padded_struct_upstream
  EvaInfraApi.api_backward_padded_struct
  EvaInfraApi.api_inconsistent_typedef_fn_upstream
  EvaInfraApi.api_inconsistent_typedef_fn
  EvaInfraApi.api_dispatch_extra_args_ok_upstream
  EvaInfraApi.api_dispatch_extra_args_ok
  EvaInfraApi.api_result_preserves_clobbered_upstream
  EvaInfraApi.api_result_preserves_clobbered
  EvaInfraApi.api_assert_verdict_code
  EvaInfraApi.api_assert_arg_of_code
  EvaInfraApi.api_frama_c_assert_upstream
  EvaInfraApi.api_frama_c_assert
  EvaInfraApi.api_abstract_cardinal_range
  EvaInfraApi.api_abstract_min_range
  EvaInfraApi.api_abstract_max_range.
