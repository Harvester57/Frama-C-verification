From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From EacslVerified Require
  EacslTypes EacslTyping EacslMemory EacslTranslate EacslFloat EacslApi
  EacslCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of Eacsl_core (184 theorems).
    EacslTypes (13), EacslTyping (11), EacslMemory (23), EacslTranslate (26), EacslFloat (24), EacslApi (9), EacslCompCertBridge (43), NegativeWitnesses (35). *)
(** ========================================================================= *)

(* EacslTypes (13 theorems) *)
Print Assumptions EacslTypes.forall_iter_true_spec.
Print Assumptions EacslTypes.forall_iter_false_spec.
Print Assumptions EacslTypes.exists_iter_true_spec.
Print Assumptions EacslTypes.exists_iter_false_spec.
Print Assumptions EacslTypes.q_count_empty.
Print Assumptions EacslTypes.forall_empty_range_true.
Print Assumptions EacslTypes.exists_empty_range_false.
Print Assumptions EacslTypes.sem_empty_range_holds.
Print Assumptions EacslTypes.sem_initialized_empty_any_address.
Print Assumptions EacslTypes.implication_guard_defined.
Print Assumptions EacslTypes.conditional_term_guard_defined.
Print Assumptions EacslTypes.eval_binop_div_trunc.
Print Assumptions EacslTypes.valid_implies_valid_read.

(* EacslTyping (11 theorems) *)
Print Assumptions EacslTyping.interval_of_term_sound.
Print Assumptions EacslTyping.machine_eval_exact.
Print Assumptions EacslTyping.type_of_term_no_overflow.
Print Assumptions EacslTyping.type_of_term_cases.
Print Assumptions EacslTyping.type_of_itv_sound.
Print Assumptions EacslTyping.quantif_guard_types_ok.
Print Assumptions EacslTyping.counter_holds_exit_value.
Print Assumptions EacslTyping.range_size_types_ok.
Print Assumptions EacslTyping.range_size_itv_sound.
Print Assumptions EacslTyping.real_binop_translation_total.
Print Assumptions EacslTyping.rem_type_no_div_overflow.

(* EacslMemory (23 theorems) *)
Print Assumptions EacslMemory.rac_valid_correct.
Print Assumptions EacslMemory.rac_valid_read_correct.
Print Assumptions EacslMemory.rac_initialized_correct.
Print Assumptions EacslMemory.rac_initialized_upstream_nonempty.
Print Assumptions EacslMemory.base_offset_length_consistent.
Print Assumptions EacslMemory.base_addr_same_block.
Print Assumptions EacslMemory.alloc_valid.
Print Assumptions EacslMemory.calloc_initialized.
Print Assumptions EacslMemory.malloc_uninitialized.
Print Assumptions EacslMemory.free_invalidates.
Print Assumptions EacslMemory.freeable_is_heap_base.
Print Assumptions EacslMemory.malloc_freeable.
Print Assumptions EacslMemory.stack_not_freeable.
Print Assumptions EacslMemory.interior_not_freeable.
Print Assumptions EacslMemory.separated_sym.
Print Assumptions EacslMemory.separated_empty.
Print Assumptions EacslMemory.separated_sound.
Print Assumptions EacslMemory.slice_preserves_tracked_queries.
Print Assumptions EacslMemory.t_alloc_clock_monotone.
Print Assumptions EacslMemory.t_alloc_valid.
Print Assumptions EacslMemory.temporal_detects_reuse.
Print Assumptions EacslMemory.t_free_dangles.
Print Assumptions EacslMemory.shadow_bytewise_always_defined.

(* EacslTranslate (26 theorems) *)
Print Assumptions EacslTranslate.tr_correct.
Print Assumptions EacslTranslate.tr_term_correct.
Print Assumptions EacslTranslate.tr_pred_correct.
Print Assumptions EacslTranslate.rac_sound.
Print Assumptions EacslTranslate.rac_complete.
Print Assumptions EacslTranslate.rac_no_false_alarm.
Print Assumptions EacslTranslate.rac_undefined_aborts.
Print Assumptions EacslTranslate.rac_no_ub.
Print Assumptions EacslTranslate.rac_regs_no_ub.
Print Assumptions EacslTranslate.tr_term_never_ub.
Print Assumptions EacslTranslate.tr_typed_correct.
Print Assumptions EacslTranslate.tr_term_typed_no_overflow.
Print Assumptions EacslTranslate.rac_typed_sound.
Print Assumptions EacslTranslate.rac_typed_complete.
Print Assumptions EacslTranslate.rac_typed_no_false_alarm.
Print Assumptions EacslTranslate.rac_typed_undefined_aborts.
Print Assumptions EacslTranslate.rac_typed_no_ub.
Print Assumptions EacslTranslate.machine_overflow_ub_vs_typed.
Print Assumptions EacslTranslate.tr_forall_typed_correct.
Print Assumptions EacslTranslate.tr_mem_typed_correct.
Print Assumptions EacslTranslate.gmp_init_verified_total.
Print Assumptions EacslTranslate.gmp_init_verified_agrees.
Print Assumptions EacslTranslate.extract_exists_ast_equiv.
Print Assumptions EacslTranslate.tr_exists_ast_sound.
Print Assumptions EacslTranslate.exists_goal_correct.
Print Assumptions EacslTranslate.exists_goal_single_conjunct.

(* EacslFloat (24 theorems) *)
Print Assumptions EacslFloat.bf_to_Q_exact.
Print Assumptions EacslFloat.is_finite_q_spec.
Print Assumptions EacslFloat.is_nan_not_finite.
Print Assumptions EacslFloat.q_eq_sound.
Print Assumptions EacslFloat.q_lt_sound.
Print Assumptions EacslFloat.signed_zero_real_equal.
Print Assumptions EacslFloat.signed_zero_bits_differ.
Print Assumptions EacslFloat.nan_has_no_real_value.
Print Assumptions EacslFloat.q_trunc_exact.
Print Assumptions EacslFloat.float_trunc_exact.
Print Assumptions EacslFloat.emit_literal_exact.
Print Assumptions EacslFloat.emit_literal_cmp_sound.
Print Assumptions EacslFloat.f64_0_1f_value.
Print Assumptions EacslFloat.print_g12_0_1f.
Print Assumptions EacslFloat.eval_scaled_q_exact.
Print Assumptions EacslFloat.parse_0_1.
Print Assumptions EacslFloat.parse_1e_minus_5.
Print Assumptions EacslFloat.parse_hex_0x1_8p_minus_1.
Print Assumptions EacslFloat.parse_0_1L_rejected.
Print Assumptions EacslFloat.q_to_bf_correct.
Print Assumptions EacslFloat.q_to_f64_correct.
Print Assumptions EacslFloat.q_to_f32_correct.
Print Assumptions EacslFloat.double_rounding_differs.
Print Assumptions EacslFloat.q_cast_decision_single_no_double_round.

(* EacslApi (9 theorems) *)
Print Assumptions EacslApi.api_rac_exec_never_ub.
Print Assumptions EacslApi.api_rac_exec_sound.
Print Assumptions EacslApi.api_rac_exec_typed_never_ub.
Print Assumptions EacslApi.api_rac_exec_typed_sound.
Print Assumptions EacslApi.api_rac_initialized_matches_sem.
Print Assumptions EacslApi.api_rac_valid_matches_sem.
Print Assumptions EacslApi.api_emit_literal_identity.
Print Assumptions EacslApi.api_parse_real_constant_0_1L_suffixed.
Print Assumptions EacslApi.api_q_cast_decision_f32_f64.

(* EacslCompCertBridge (43 theorems) *)
Print Assumptions EacslCompCertBridge.bridge_in_cint_int32.
Print Assumptions EacslCompCertBridge.bridge_in_cint_int64.
Print Assumptions EacslCompCertBridge.bridge_wrap_uint32.
Print Assumptions EacslCompCertBridge.bridge_wrap_sint32.
Print Assumptions EacslCompCertBridge.bridge_add_exact.
Print Assumptions EacslCompCertBridge.bridge_sub_exact.
Print Assumptions EacslCompCertBridge.bridge_mul_exact.
Print Assumptions EacslCompCertBridge.bridge_divs_mods_exact.
Print Assumptions EacslCompCertBridge.bridge_machine_add_int32.
Print Assumptions EacslCompCertBridge.bridge_sem_div_mod_overflow_undefined.
Print Assumptions EacslCompCertBridge.bridge_sem_div_mod_defined.
Print Assumptions EacslCompCertBridge.bridge_rem_type_sem_mod_defined.
Print Assumptions EacslCompCertBridge.bridge_sem_shl_in_range.
Print Assumptions EacslCompCertBridge.bridge_sem_shl_out_of_range.
Print Assumptions EacslCompCertBridge.bridge_wrap_uint64.
Print Assumptions EacslCompCertBridge.bridge_wrap_sint64.
Print Assumptions EacslCompCertBridge.bridge_int64_arith_exact.
Print Assumptions EacslCompCertBridge.bridge_sem_div_mod64_overflow_undefined.
Print Assumptions EacslCompCertBridge.bridge_sem_div_mod64_defined.
Print Assumptions EacslCompCertBridge.bridge_machine_eval_cop_int32.
Print Assumptions EacslCompCertBridge.bridge_machine_eval_cop_int64.
Print Assumptions EacslCompCertBridge.bridge_type_of_term_cop.
Print Assumptions EacslCompCertBridge.bridge_c_feq_float_cmp.
Print Assumptions EacslCompCertBridge.bridge_b2r_f64.
Print Assumptions EacslCompCertBridge.bridge_float_literal_upstream_bits.
Print Assumptions EacslCompCertBridge.bridge_float_literal_upstream_cmp.
Print Assumptions EacslCompCertBridge.bridge_mem_refines_empty.
Print Assumptions EacslCompCertBridge.bridge_mem_refines_queries.
Print Assumptions EacslCompCertBridge.bridge_mem_refines_load_valid.
Print Assumptions EacslCompCertBridge.bridge_mem_refines_alloc.
Print Assumptions EacslCompCertBridge.bridge_mem_refines_free.
Print Assumptions EacslCompCertBridge.bridge_mem_refines_store_load.
Print Assumptions EacslCompCertBridge.bridge_encode_val_int32_defined.
Print Assumptions EacslCompCertBridge.bridge_empty_range_vacuous.
Print Assumptions EacslCompCertBridge.bridge_empty_range_upstream_disagrees.
Print Assumptions EacslCompCertBridge.bridge_misaligned_word_access.
Print Assumptions EacslCompCertBridge.bridge_aligned_word_access_alloc.
Print Assumptions EacslCompCertBridge.bridge_exec_guarded_div_zero.
Print Assumptions EacslCompCertBridge.bridge_unguarded_div_zero_stuck.
Print Assumptions EacslCompCertBridge.bridge_exec_guarded_deref_null.
Print Assumptions EacslCompCertBridge.bridge_registered_deref_null_stuck.
Print Assumptions EacslCompCertBridge.bridge_exec_empty_quantifier_loop.
Print Assumptions EacslCompCertBridge.bridge_exec_nonempty_quantifier_loop.

(* NegativeWitnesses (35 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_float_literal_trunc.
Print Assumptions NegativeWitnesses.fixed_float_literal_trunc_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_float_literal_trunc_false_pass.
Print Assumptions NegativeWitnesses.companion_float_literal_trunc_pi.
Print Assumptions NegativeWitnesses.refute_buggy_initialized_empty_range.
Print Assumptions NegativeWitnesses.fixed_initialized_empty_range_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_initialized_empty_range_false_pass.
Print Assumptions NegativeWitnesses.refute_buggy_tif_register_unguarded.
Print Assumptions NegativeWitnesses.fixed_tif_register_unguarded_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_tif_register_unguarded_true_assertion_ub.
Print Assumptions NegativeWitnesses.refute_buggy_range_size_stale_n2.
Print Assumptions NegativeWitnesses.fixed_range_size_stale_n2_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_range_size_stale_n2_types.
Print Assumptions NegativeWitnesses.companion_range_size_stale_n2_int_variable.
Print Assumptions NegativeWitnesses.refute_buggy_quantif_guard_stale_bound.
Print Assumptions NegativeWitnesses.fixed_quantif_guard_stale_bound_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_quantif_guard_stale_bound_true_assertion.
Print Assumptions NegativeWitnesses.companion_quantif_guard_stale_bound_controls.
Print Assumptions NegativeWitnesses.refute_buggy_real_cast_arith_crash.
Print Assumptions NegativeWitnesses.fixed_real_cast_arith_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_real_cast_arith_crash_real_operand.
Print Assumptions NegativeWitnesses.refute_buggy_ull_bitfield_gmp_crash.
Print Assumptions NegativeWitnesses.fixed_ull_bitfield_gmp_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_rem_int_min_overflow.
Print Assumptions NegativeWitnesses.fixed_rem_int_min_overflow_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_rem_int_min_overflow_machine.
Print Assumptions NegativeWitnesses.refute_buggy_runtime_shadow_misaligned.
Print Assumptions NegativeWitnesses.fixed_runtime_shadow_misaligned_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_exists_conjunct_dropped.
Print Assumptions NegativeWitnesses.fixed_exists_conjunct_dropped_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_exists_conjunct_dropped_false_pass.
Print Assumptions NegativeWitnesses.refute_buggy_real_const_notation.
Print Assumptions NegativeWitnesses.fixed_real_const_notation_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_rational_cast_double_rounding.
Print Assumptions NegativeWitnesses.fixed_rational_cast_double_rounding_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives (semantically faithful)  *)
(** ========================================================================= *)

Extraction Language OCaml.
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

(* EACSL_CORE: 74 operations (58 verified + 16 _upstream). *)
Extraction "eacsl_core_rocq.ml"
  EacslApi.api_cint_min
  EacslApi.api_cint_max
  EacslApi.api_in_cint
  EacslApi.api_wrap
  EacslApi.api_eval_binop
  EacslApi.api_c_div_overflow
  EacslApi.api_itv_add
  EacslApi.api_itv_sub
  EacslApi.api_itv_mul
  EacslApi.api_itv_quot
  EacslApi.api_itv_shl
  EacslApi.api_itv_shr
  EacslApi.api_type_of_itv
  EacslApi.api_interval_of_term
  EacslApi.api_type_of_term
  EacslApi.api_machine_eval
  EacslApi.api_rem_type
  EacslApi.api_rem_type_upstream
  EacslApi.api_quantif_guard_ok
  EacslApi.api_quantif_guard_ok_upstream
  EacslApi.api_range_size_ok
  EacslApi.api_range_size_ok_upstream
  EacslApi.api_arith_translates
  EacslApi.api_arith_translates_upstream
  EacslApi.api_gmp_init_ok
  EacslApi.api_gmp_init_ok_upstream
  EacslApi.api_eval_term
  EacslApi.api_eval_pred
  EacslApi.api_rac_exec
  EacslApi.api_rac_exec_typed
  EacslApi.api_rac_exec_regs_upstream
  EacslApi.api_rac_exec_init_upstream
  EacslApi.api_rac_forall
  EacslApi.api_rac_forall_upstream
  EacslApi.api_rac_valid_range
  EacslApi.api_rac_valid_range_upstream
  EacslApi.api_rac_exists_conj
  EacslApi.api_rac_exists_conj_upstream
  EacslApi.api_rac_exists_ast
  EacslApi.api_rac_exists_ast_upstream
  EacslApi.api_sem_valid
  EacslApi.api_sem_valid_read
  EacslApi.api_sem_initialized
  EacslApi.api_rac_valid
  EacslApi.api_rac_valid_read
  EacslApi.api_rac_initialized
  EacslApi.api_rac_initialized_upstream
  EacslApi.api_base_addr
  EacslApi.api_offset
  EacslApi.api_block_length
  EacslApi.api_freeable
  EacslApi.api_separated
  EacslApi.api_clamp_size
  EacslApi.api_slice_valid
  EacslApi.api_temporal_reuse
  EacslApi.api_shadow_access_ok
  EacslApi.api_shadow_access_ok_upstream
  EacslApi.api_f64_to_q
  EacslApi.api_f32_to_q
  EacslApi.api_f64_eq_real
  EacslApi.api_f64_lt_real
  EacslApi.api_f64_is_finite
  EacslApi.api_f64_is_nan
  EacslApi.api_q_trunc
  EacslApi.api_print_g12
  EacslApi.api_emit_literal
  EacslApi.api_emit_literal_upstream
  EacslApi.api_c_feq
  EacslApi.api_parse_real_constant
  EacslApi.api_parse_real_constant_upstream
  EacslApi.api_q_to_f64
  EacslApi.api_q_to_f32
  EacslApi.api_q_to_f32_double_round_upstream
  EacslApi.api_q_cast_decision.
