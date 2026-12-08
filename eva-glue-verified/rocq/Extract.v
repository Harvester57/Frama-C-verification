(** * Extract: axiom audit and OCaml extraction of EvaGlue_core

    Every [Theorem] and [Corollary] of every file is audited by a
    [Print Assumptions] directive (checked by verify.sh gate 3); the
    [api_*] operations of [EvaGlueApi] are extracted to
    [eva_glue_core_rocq.ml] with Zarith integers ([zarith_shim.ml],
    byte-identical to fval-verified). *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From EvaGlueVerified Require
  EvaGlueTypes EvaAlarmset EvaEvalMonad EvaEqualityCoop EvaParameters DropinAdapters
  EvaGlueApi EvaGlueCompCertBridge NegativeWitnesses.
Import EvaGlueApi.

(* AUDIT_BEGIN *)
Print Assumptions EvaAlarmset.find_union.
Print Assumptions EvaAlarmset.find_inter.
Print Assumptions EvaAlarmset.all_sound.
Print Assumptions EvaAlarmset.none_sound_iff.
Print Assumptions EvaAlarmset.union_sound.
Print Assumptions EvaAlarmset.inter_sound.
Print Assumptions EvaAlarmset.combine_sound.
Print Assumptions EvaAlarmset.inter_consistent.
Print Assumptions EvaAlarmset.combine_consistent.
Print Assumptions EvaAlarmset.inter_none_absorbs.
Print Assumptions EvaAlarmset.inter_none_false_inconsistent.
Print Assumptions EvaAlarmset.inter_all_neutral.
Print Assumptions EvaAlarmset.inter_all_defined.
Print Assumptions EvaAlarmset.combine_none_all.
Print Assumptions EvaEvalMonad.bind_sound.
Print Assumptions EvaEvalMonad.product_sound.
Print Assumptions EvaEvalMonad.inter_list_sound.
Print Assumptions EvaEvalMonad.inter_list_consistent.
Print Assumptions EvaEvalMonad.close_deref_sound.
Print Assumptions EvaEvalMonad.combine_sound_on.
Print Assumptions EvaEvalMonad.emitted_expr_sound.
Print Assumptions EvaEvalMonad.emitted_lval_sound.
Print Assumptions EvaEvalMonad.indeterminate_copy_sound.
Print Assumptions EvaEqualityCoop.cv_lval_sound.
Print Assumptions EvaEqualityCoop.eq_coop_fixed_sound.
Print Assumptions EvaEqualityCoop.eq_coop_fixed_read_spec.
Print Assumptions EvaEqualityCoop.eq_coop_upstream_suppresses.
Print Assumptions EvaEqualityCoop.eq_coop_upstream_unsound.
Print Assumptions EvaParameters.defaults_enable_signed_overflow_not_unsigned.
Print Assumptions EvaParameters.precision_disjoint_from_correctness.
Print Assumptions EvaParameters.vprec_set_keeps_user.
Print Assumptions EvaParameters.prec_set_user_kept_iff.
Print Assumptions EvaParameters.precision_enables_equality_domain.
Print Assumptions EvaParameters.precision_below_2_no_equality.
Print Assumptions EvaParameters.fixed_coop_all_domains_sound.
Print Assumptions EvaParameters.upstream_coop_unsound_with_equality.
Print Assumptions DropinAdapters.view_of_bits_sound.
Print Assumptions DropinAdapters.intern_injective.
Print Assumptions DropinAdapters.intern_null_zero.
Print Assumptions DropinAdapters.intern_positive.
Print Assumptions DropinAdapters.float_key_injective.
Print Assumptions DropinAdapters.float_key_signed_zero.
Print Assumptions DropinAdapters.bit_to_byte_sound.
Print Assumptions DropinAdapters.bitfield_bytes_covered.
Print Assumptions DropinAdapters.over_sound.
Print Assumptions DropinAdapters.under_sound.
Print Assumptions DropinAdapters.sign_read_uncovered_top.
Print Assumptions DropinAdapters.covers_base_requirements.
Print Assumptions DropinAdapters.fast_incl_sound.
Print Assumptions DropinAdapters.fast_join_sound.
Print Assumptions DropinAdapters.fast_incl_agrees.
Print Assumptions DropinAdapters.int_itv_bijection.
Print Assumptions DropinAdapters.fval_bijection.
Print Assumptions DropinAdapters.hull_sound.
Print Assumptions DropinAdapters.hull_loses_zero_freedom.
Print Assumptions DropinAdapters.stub_restores_mode.
Print Assumptions DropinAdapters.stub_runs_in_requested_mode.
Print Assumptions EvaGlueCompCertBridge.bridge_alloc_valid.
Print Assumptions EvaGlueCompCertBridge.bridge_free_invalidates.
Print Assumptions EvaGlueCompCertBridge.bridge_cmp_live_defined.
Print Assumptions EvaGlueCompCertBridge.bridge_cmp_dangling_undefined.
Print Assumptions EvaGlueCompCertBridge.bridge_exec_cmp_live.
Print Assumptions EvaGlueCompCertBridge.bridge_exec_cmp_dangling_stuck.
Print Assumptions EvaGlueCompCertBridge.bridge_free_list_invalidates.
Print Assumptions EvaGlueCompCertBridge.bridge_alloc_step_matches.
Print Assumptions EvaGlueCompCertBridge.bridge_free_step_matches.
Print Assumptions EvaGlueCompCertBridge.bridge_freed_block_dangling.
Print Assumptions EvaGlueCompCertBridge.bridge_eq_coop_fixed_preserves_freed_alarm.
Print Assumptions EvaGlueCompCertBridge.bridge_eq_coop_upstream_suppresses_freed_alarm.
Print Assumptions EvaGlueCompCertBridge.bridge_free_list_preserves_freed_alarm.
Print Assumptions EvaGlueCompCertBridge.bridge_witness_free_states.
Print Assumptions NegativeWitnesses.refute_buggy_eq_coop_eval_alarmset_none.
Print Assumptions NegativeWitnesses.refute_buggy_eq_coop_eval_read_p.
Print Assumptions NegativeWitnesses.fixed_eq_coop_eval_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_eq_coop_eval_preserves_alarms.
Print Assumptions NegativeWitnesses.refute_buggy_eq_coop_scope.
Print Assumptions NegativeWitnesses.fixed_eq_coop_scope_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_eq_coop_free_maybe.
Print Assumptions NegativeWitnesses.fixed_eq_coop_free_maybe_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_precision_enables_equality.
Print Assumptions NegativeWitnesses.fixed_precision_enables_equality_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_precision_overrides_user_option.
Print Assumptions NegativeWitnesses.refute_buggy_precision_overrides_user_option_domains.
Print Assumptions NegativeWitnesses.fixed_precision_overrides_user_option_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_shift_lhs_message_direction.
Print Assumptions NegativeWitnesses.fixed_shift_lhs_message_direction_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_help_unknown_option.
Print Assumptions NegativeWitnesses.fixed_help_unknown_option_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_eq_coop_compound_atom.
Print Assumptions NegativeWitnesses.fixed_eq_coop_compound_atom_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_eq_coop_inconsistent_bottom.
Print Assumptions NegativeWitnesses.companion_eq_coop_inconsistent_bottom_dead.
Print Assumptions NegativeWitnesses.fixed_eq_coop_inconsistent_bottom_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_hull_zero_test.
Print Assumptions NegativeWitnesses.fixed_hull_zero_test_satisfies_spec.
(* AUDIT_END *)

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

Extraction "eva_glue_core_rocq.ml"
  api_none api_all api_find api_set api_singleton api_is_empty api_union api_inter api_combine
  api_status_join api_status_inter api_dangling api_uninit api_close_deref api_copy_flags
  api_product_alarms api_emitted_expr api_emitted_lval api_exec_c api_run_c api_run_eq api_dangb
  api_cv_status api_in_class api_eq_coop api_eq_coop_upstream api_read_alarms
  api_read_alarms_upstream api_kernel_defaults api_kind_enabled api_precision_domains
  api_slevel_of_precision api_prec_set api_prec_set_upstream api_user_set api_user_set_upstream
  api_lhs_shift_msg api_lhs_shift_msg_upstream api_help_refers api_help_refers_upstream
  api_registered api_view_of_bits api_intern api_empty_itab api_byte_itv api_over api_under
  api_covers_base api_hull api_int_itv_to_core api_int_itv_of_core api_fval_to api_fval_of
  api_stub_mode.
