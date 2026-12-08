(* Extract: Print Assumptions audit of every Theorem of WpBackend_core
   and extraction of its API (WpBackendApi) to
   extracted/wp_backend_core_rocq.{ml,mli}. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNativeString.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From WpBackendVerified Require
  WbSequent WbTactics WbTacticsInt WbWhy3Export WbProofStatus WbCfg WbPipeline
  NegativeWitnesses WpBackendApi WpBackendCompCertBridge.
Import WpBackendApi.

(* ------------------------------------------------------------------ *)
(* Axiom audit: one directive per Theorem of every WpBackend_core file. *)
(* ------------------------------------------------------------------ *)

(* AUDIT_BEGIN *)
Print Assumptions WbSequent.local_sound_tactical_sound.
Print Assumptions WbSequent.term_eqb_eq_mut.
Print Assumptions WbSequent.term_eqb_eq.
Print Assumptions WbSequent.teval_meq_mut.
Print Assumptions WbSequent.forallb_ext_in.
Print Assumptions WbSequent.existsb_ext_in.
Print Assumptions WbSequent.meq_upd.
Print Assumptions WbSequent.feval_meq.
Print Assumptions WbSequent.meq_upd_upd_same.
Print Assumptions WbSequent.meq_upd_swap.
Print Assumptions WbSequent.teval_upd_mut.
Print Assumptions WbSequent.teval_upd.
Print Assumptions WbSequent.feval_upd.
Print Assumptions WbSequent.tsubst_eval_mut.
Print Assumptions WbSequent.tsubst_eval.
Print Assumptions WbSequent.fsubst_eval.
Print Assumptions WbSequent.ssubst_eval_mut.
Print Assumptions WbSequent.ssubst_seq_eval.
Print Assumptions WbSequent.sequent_subst_refutes.
Print Assumptions WbSequent.q_top_eval.
Print Assumptions WbSequent.ssize_pos.
Print Assumptions WbSequent.q_top_at.
Print Assumptions WbSequent.rep_weaken_mut.
Print Assumptions WbSequent.q_rep_weaken.
Print Assumptions WbSequent.ins_weaken_mut.
Print Assumptions WbSequent.q_ins_weaken.
Print Assumptions WbTactics.lookup_top_eval.
Print Assumptions WbTactics.refutes_split.
Print Assumptions WbTactics.tac_rewrite_local_sound.
Print Assumptions WbTactics.tac_absurd_local_sound.
Print Assumptions WbTactics.tac_contrapose_local_sound.
Print Assumptions WbTactics.tac_absurd_goal_local_sound.
Print Assumptions WbTactics.tac_choice_local_sound.
Print Assumptions WbTactics.q_top_some_at.
Print Assumptions WbTactics.tac_rewrite_agrees_top.
Print Assumptions WbTactics.tac_absurd_agrees_top.
Print Assumptions WbTactics.tac_contrapose_agrees_top.
Print Assumptions WbTactics.tac_split_branch_local_sound.
Print Assumptions WbTactics.tac_cut_local_sound.
Print Assumptions WbTactics.tac_cut_cases_local_sound.
Print Assumptions WbTactics.tac_clear_local_sound.
Print Assumptions WbTactics.forallb_impl.
Print Assumptions WbTactics.forallb_existsb.
Print Assumptions WbTactics.split_forall_if_step_ok.
Print Assumptions WbTactics.split_forall_if_local_gen.
Print Assumptions WbTactics.tac_split_forall_if_local_sound.
Print Assumptions WbTactics.tac_split_forall_if_upstream_local_sound_ne.
Print Assumptions WbTactics.rep_strengthen_mut.
Print Assumptions WbTactics.q_rep_strengthen.
Print Assumptions WbTactics.forallb_and2.
Print Assumptions WbTactics.split_forall_if_step_back.
Print Assumptions WbTactics.tac_split_forall_if_complete.
Print Assumptions WbTacticsInt.testbit_small_false.
Print Assumptions WbTacticsInt.testbit_band_true.
Print Assumptions WbTacticsInt.tac_bittest_local_sound.
Print Assumptions WbTacticsInt.bits_conj_eval.
Print Assumptions WbTacticsInt.bits_conj_refl.
Print Assumptions WbTacticsInt.mask_upstream_small.
Print Assumptions WbTacticsInt.mask_upstream_62.
Print Assumptions WbTacticsInt.testbit_neg_pow62.
Print Assumptions WbTacticsInt.mask_exact_cover.
Print Assumptions WbTacticsInt.mask_upstream_cover.
Print Assumptions WbTacticsInt.bitwised_eq.
Print Assumptions WbTacticsInt.range_form_eval.
Print Assumptions WbTacticsInt.bitwised_core_local.
Print Assumptions WbTacticsInt.tac_bitwised_local_sound.
Print Assumptions WbTacticsInt.tac_bitwised_upstream_local_sound.
Print Assumptions WbTacticsInt.bitwised_mask_wraps.
Print Assumptions WbTacticsInt.guarded_rewrite_local.
Print Assumptions WbTacticsInt.tac_shift_local_sound.
Print Assumptions WbTacticsInt.rem_pow2_land.
Print Assumptions WbTacticsInt.tac_modmask_local_sound.
Print Assumptions WbTacticsInt.tac_array_local_sound.
Print Assumptions WbWhy3Export.nat2str_inj.
Print Assumptions WbWhy3Export.no_quote_app_inv.
Print Assumptions WbWhy3Export.no_quote_not_app.
Print Assumptions WbWhy3Export.print_fixed_inj.
Print Assumptions WbWhy3Export.print_fixed_not_typevar.
Print Assumptions WbWhy3Export.existsb_all_false.
Print Assumptions WbWhy3Export.existsb_names_false.
Print Assumptions WbWhy3Export.import_fixed_total.
Print Assumptions WbWhy3Export.import_upstream_distinct_basenames_ok.
Print Assumptions WbWhy3Export.in_lib_In.
Print Assumptions WbWhy3Export.cc_trigger_wterm_ok.
Print Assumptions WbWhy3Export.cc_trigger_fixed_total.
Print Assumptions WbWhy3Export.export_triggers_fixed_total.
Print Assumptions WbWhy3Export.export_triggers_fixed_scoped.
Print Assumptions WbWhy3Export.lsym_eqb_eq.
Print Assumptions WbWhy3Export.lsym_eqb_refl.
Print Assumptions WbWhy3Export.index_of_some_in.
Print Assumptions WbWhy3Export.index_of_in_some.
Print Assumptions WbWhy3Export.index_of_not_in.
Print Assumptions WbWhy3Export.index_of_inj.
Print Assumptions WbWhy3Export.group_in.
Print Assumptions WbWhy3Export.group_not_in.
Print Assumptions WbWhy3Export.group_same.
Print Assumptions WbWhy3Export.logic_wid_inj.
Print Assumptions WbWhy3Export.logic_wid_unregistered_distinct.
Print Assumptions WbWhy3Export.print_fixed_names_distinct.
Print Assumptions WbWhy3Export.assoc_str_unique.
Print Assumptions WbWhy3Export.export_call_fixed_spec.
Print Assumptions WbWhy3Export.export_call_unregistered_none.
Print Assumptions WbWhy3Export.span_app.
Print Assumptions WbWhy3Export.split_frac_hex_render.
Print Assumptions WbWhy3Export.split_frac_dec_render.
Print Assumptions WbWhy3Export.sign_of_digit.
Print Assumptions WbWhy3Export.sign_of_exp.
Print Assumptions WbWhy3Export.hex_sfx_ok.
Print Assumptions WbWhy3Export.hex_sfx_not_dec.
Print Assumptions WbWhy3Export.parse_hex_spec.
Print Assumptions WbWhy3Export.parse_fixed_prefix.
Print Assumptions WbWhy3Export.parse_fixed_hex_spec.
Print Assumptions WbWhy3Export.parse_fixed_dec_spec.
Print Assumptions WbWhy3Export.parse_fixed_rejects_malformed.
Print Assumptions WbWhy3Export.hex_lit_text.
Print Assumptions WbWhy3Export.hex_lit_value.
Print Assumptions WbWhy3Export.parse_upstream_hex_lit.
Print Assumptions WbWhy3Export.parse_fixed_hex_lit.
Print Assumptions WbProofStatus.status_fixed_sound.
Print Assumptions WbProofStatus.status_fixed_complete.
Print Assumptions WbProofStatus.status_fixed_single.
Print Assumptions WbProofStatus.status_fixed_single_iff.
Print Assumptions WbProofStatus.bhv_goals_sound.
Print Assumptions WbProofStatus.bhv_upstream_valid.
Print Assumptions WbProofStatus.bhv_fails_in_B.
Print Assumptions WbProofStatus.bhv_fixed_unknown.
Print Assumptions WbProofStatus.skip_ws_nonws.
Print Assumptions WbProofStatus.pstr_plain.
Print Assumptions WbProofStatus.span_digits_app.
Print Assumptions WbProofStatus.pnum_delim.
Print Assumptions WbProofStatus.pnum_int_wf.
Print Assumptions WbProofStatus.pnum_wf.
Print Assumptions WbProofStatus.render_json_nonempty.
Print Assumptions WbProofStatus.render_json_head_safe.
Print Assumptions WbProofStatus.wf_jnum_head.
Print Assumptions WbProofStatus.pv_render_strong.
Print Assumptions WbProofStatus.parse_json_roundtrip.
Print Assumptions WbProofStatus.parse_json_rejects_malformed.
Print Assumptions WbProofStatus.parse_json_wp_features.
Print Assumptions WbProofStatus.load_fixed_total.
Print Assumptions WbProofStatus.load_fixed_agrees.
Print Assumptions WbProofStatus.load_fixed_agrees_total.
Print Assumptions WbProofStatus.script_bad_crashes.
Print Assumptions WbProofStatus.script_ctl_falls_back.
Print Assumptions WbProofStatus.script_bad_fixed.
Print Assumptions WbProofStatus.script_array_parses.
Print Assumptions WbCfg.succ_upstream_agrees.
Print Assumptions WbCfg.mem_In.
Print Assumptions WbCfg.add_new_app.
Print Assumptions WbCfg.add_new_keep.
Print Assumptions WbCfg.add_new_mem.
Print Assumptions WbCfg.closure_closed.
Print Assumptions WbCfg.reachable_sound.
Print Assumptions WbCfg.add_new_in_inv.
Print Assumptions WbCfg.NoDup_snoc.
Print Assumptions WbCfg.add_new_nodup.
Print Assumptions WbCfg.add_new_incl_lt.
Print Assumptions WbCfg.closure_in_path.
Print Assumptions WbCfg.closure_terminates_bounded.
Print Assumptions WbCfg.dead_fixed_complete.
Print Assumptions WbCfg.dead_fixed_sound.
Print Assumptions WbCfg.g_asm_reaches_L.
Print Assumptions WbCfg.g_asm_upstream_dead.
Print Assumptions WbCfg.g_asm_fixed_live.
Print Assumptions WbCfg.frontier_in.
Print Assumptions WbCfg.frontier_out.
Print Assumptions WbCfg.pathn_prefix.
Print Assumptions WbCfg.terminates_fixed_sound.
Print Assumptions WbCfg.terminates_fixed_complete.
Print Assumptions WbCfg.g_spin_upstream_terminates.
Print Assumptions WbCfg.g_spin_diverges.
Print Assumptions WbCfg.g_spin_fixed_rejects.
Print Assumptions WbCfg.g_line_fixed_terminates.
Print Assumptions WbCfg.run_ctor_other.
Print Assumptions WbCfg.run_ctors_other.
Print Assumptions WbCfg.init_hyp_fixed_sound.
Print Assumptions WbCfg.init_hyp_fixed_iff.
Print Assumptions WbCfg.ctor_upstream_assumes_x.
Print Assumptions WbCfg.ctor_x_at_main.
Print Assumptions WbCfg.ctor_fixed_drops_x.
Print Assumptions WbPipeline.lookup_key.
Print Assumptions WbPipeline.key_eqb_eq.
Print Assumptions WbPipeline.get_result_valid_sound.
Print Assumptions WbPipeline.promote_timeout_retry.
Print Assumptions WbPipeline.promote_invalid_rerun.
Print Assumptions WbPipeline.exec_writes_other.
Print Assumptions WbPipeline.assigns_frame.
Print Assumptions WbPipeline.call_havoc_sound.
Print Assumptions WbPipeline.havoc_any_sound.
Print Assumptions WbPipeline.final_valid_sound.
Print Assumptions WbPipeline.dead_by_assert_false_sound.
Print Assumptions WbPipeline.dead_fixed_asserts_hold.
Print Assumptions NegativeWitnesses.sq_rw_step.
Print Assumptions NegativeWitnesses.sq_rw_sub_holds.
Print Assumptions NegativeWitnesses.sq_rw_refuted.
Print Assumptions NegativeWitnesses.sq_ab_step.
Print Assumptions NegativeWitnesses.sq_cp_step.
Print Assumptions NegativeWitnesses.hs_ab_sub_holds.
Print Assumptions NegativeWitnesses.sq_ab_refuted.
Print Assumptions NegativeWitnesses.unsound_of.
Print Assumptions NegativeWitnesses.refute_buggy_tac_nested_step_global_rewrite.
Print Assumptions NegativeWitnesses.refute_buggy_tac_nested_step_global_absurd.
Print Assumptions NegativeWitnesses.refute_buggy_tac_nested_step_global_contrapose.
Print Assumptions NegativeWitnesses.fixed_tac_nested_step_global_satisfies_spec.
Print Assumptions NegativeWitnesses.sq_split_step.
Print Assumptions NegativeWitnesses.sq_split_holds.
Print Assumptions NegativeWitnesses.sq_split_sub_refuted.
Print Assumptions NegativeWitnesses.refute_buggy_tac_split_forall_if.
Print Assumptions NegativeWitnesses.fixed_tac_split_forall_if_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_overload_collision.
Print Assumptions NegativeWitnesses.fixed_logic_overload_collision_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_why3_builtin_theory_clash.
Print Assumptions NegativeWitnesses.fixed_why3_builtin_theory_clash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_why3_trigger_set_typo.
Print Assumptions NegativeWitnesses.fixed_why3_trigger_set_typo_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_why3_trigger_unbound_var.
Print Assumptions NegativeWitnesses.fixed_why3_trigger_unbound_var_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_hex_literal.
Print Assumptions NegativeWitnesses.fixed_cfloat_hex_literal_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_multi_behavior_shared_proof.
Print Assumptions NegativeWitnesses.fixed_multi_behavior_shared_proof_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_session_script_json_crash.
Print Assumptions NegativeWitnesses.fixed_session_script_json_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfg_asm_goto_edges.
Print Assumptions NegativeWitnesses.fixed_cfg_asm_goto_edges_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfg_goto_cycle_terminates.
Print Assumptions NegativeWitnesses.fixed_cfg_goto_cycle_terminates_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfg_init_constructor.
Print Assumptions NegativeWitnesses.fixed_cfg_init_constructor_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_bitwised_mask_wrap_sound.
Print Assumptions WpBackendApi.api_refutes_spec.
Print Assumptions WpBackendApi.api_local_check_spec.
Print Assumptions WpBackendApi.local_check_of.
Print Assumptions WpBackendApi.api_tac_rewrite_spec.
Print Assumptions WpBackendApi.api_tac_absurd_spec.
Print Assumptions WpBackendApi.api_tac_contrapose_spec.
Print Assumptions WpBackendApi.api_tac_split_forall_if_spec.
Print Assumptions WpBackendApi.api_tac_bitwised_spec.
Print Assumptions WpBackendApi.api_tac_shift_spec.
Print Assumptions WpBackendApi.api_tac_modmask_spec.
Print Assumptions WpBackendApi.api_tac_bittest_spec.
Print Assumptions WpBackendApi.api_tac_array_spec.
Print Assumptions WpBackendApi.api_tac_cut_spec.
Print Assumptions WpBackendApi.api_tac_clear_spec.
Print Assumptions WpBackendApi.api_tac_choice_spec.
Print Assumptions WpBackendApi.api_tac_split_branch_spec.
Print Assumptions WpBackendApi.api_tac_absurd_goal_spec.
Print Assumptions WpBackendApi.db_of_no_quote.
Print Assumptions WpBackendApi.db_of_in.
Print Assumptions WpBackendApi.api_why3_name_spec.
Print Assumptions WpBackendApi.api_defs_spec.
Print Assumptions WpBackendApi.api_export_call_spec.
Print Assumptions WpBackendApi.api_import_spec.
Print Assumptions WpBackendApi.api_export_triggers_spec.
Print Assumptions WpBackendApi.api_parse_literal_spec.
Print Assumptions WpBackendApi.api_status_spec.
Print Assumptions WpBackendApi.api_load_script_spec.
Print Assumptions WpBackendApi.api_parse_json_spec.
Print Assumptions WpBackendApi.api_dead_spec.
Print Assumptions WpBackendApi.api_terminates_spec.
Print Assumptions WpBackendApi.api_run_ctors_spec.
Print Assumptions WpBackendApi.api_init_hyp_spec.
Print Assumptions WpBackendApi.api_cache_get_spec.
Print Assumptions WpBackendApi.api_exec_writes_spec.
Print Assumptions WpBackendApi.api_assigns_ok_spec.
Print Assumptions WpBackendCompCertBridge.bridge_and.
Print Assumptions WpBackendCompCertBridge.bridge_teval_land.
Print Assumptions WpBackendCompCertBridge.pow2_le_31.
Print Assumptions WpBackendCompCertBridge.bridge_shru.
Print Assumptions WpBackendCompCertBridge.bridge_tac_shift_lsr.
Print Assumptions WpBackendCompCertBridge.bridge_tac_shift_lsl.
Print Assumptions WpBackendCompCertBridge.bridge_modu_pow2.
Print Assumptions WpBackendCompCertBridge.bridge_testbit.
Print Assumptions WpBackendCompCertBridge.bridge_feval_bit.
Print Assumptions WpBackendCompCertBridge.bridge_sem_and_teval.
Print Assumptions WpBackendCompCertBridge.bridge_array_at_inhabited.
Print Assumptions WpBackendCompCertBridge.bridge_array_store.
Print Assumptions WpBackendCompCertBridge.f_spin_find_label.
Print Assumptions WpBackendCompCertBridge.bridge_goto_step.
Print Assumptions WpBackendCompCertBridge.bridge_goto_spin_forever.
Print Assumptions WpBackendCompCertBridge.bridge_loop_execinf.
(* AUDIT_END *)

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction Blacklist Z Zarith_shim Float_shim Int32 Int64 String List Char Ascii.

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
  "(fun fO fS n -> if n <= 0 then fO () else fS (n - 1))".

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
Extract Inlined Constant Init.Nat.add => "(fun a b -> Stdlib.max 0 a + Stdlib.max 0 b)".
Extract Inlined Constant Init.Nat.sub => "(fun a b -> Stdlib.max 0 (Stdlib.max 0 a - Stdlib.max 0 b))".
Extract Inlined Constant Init.Nat.mul => "(fun a b -> Stdlib.max 0 a * Stdlib.max 0 b)".
Extract Inlined Constant Init.Nat.eqb => "(fun a b -> Stdlib.max 0 a = Stdlib.max 0 b)".
Extract Inlined Constant Init.Nat.leb => "(fun a b -> Stdlib.max 0 a <= Stdlib.max 0 b)".
Extract Inlined Constant Init.Nat.ltb => "(fun a b -> Stdlib.max 0 a < Stdlib.max 0 b)".
Extract Inlined Constant Init.Nat.max => "(fun a b -> Stdlib.max (Stdlib.max 0 a) (Stdlib.max 0 b))".
Extract Inlined Constant Init.Nat.min => "(fun a b -> Stdlib.min (Stdlib.max 0 a) (Stdlib.max 0 b))".
Extract Inlined Constant Z.of_nat => "(fun n -> let rec go k = if k <= 0 then Zarith_shim.z_zero else if k = 1 then Zarith_shim.z_one else if k land 1 = 0 then Zarith_shim.z_double (go (k lsr 1)) else Zarith_shim.z_succ_double (go (k lsr 1)) in go n)".
Extract Inlined Constant BinPos.Pos.of_succ_nat => "(fun n -> let rec go k = if k <= 1 then Zarith_shim.z_one else if k land 1 = 0 then Zarith_shim.z_double (go (k lsr 1)) else Zarith_shim.z_succ_double (go (k lsr 1)) in go (Stdlib.max 0 n + 1))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.of_succ_nat => "(fun n -> let rec go k = if k <= 1 then Zarith_shim.z_one else if k land 1 = 0 then Zarith_shim.z_double (go (k lsr 1)) else Zarith_shim.z_succ_double (go (k lsr 1)) in go (Stdlib.max 0 n + 1))".

(* WP_BACKEND_CORE: 47 operations (32 verified + 15 _upstream). *)
Extraction "wp_backend_core_rocq.ml"
  api_refutes
  api_local_check
  api_tac_rewrite
  api_tac_rewrite_upstream
  api_tac_absurd
  api_tac_absurd_upstream
  api_tac_contrapose
  api_tac_contrapose_upstream
  api_tac_split_forall_if
  api_tac_split_forall_if_upstream
  api_tac_bitwised
  api_tac_bitwised_upstream
  api_tac_shift
  api_tac_modmask
  api_tac_bittest
  api_tac_array
  api_tac_cut
  api_tac_clear
  api_tac_choice
  api_tac_split_branch
  api_tac_absurd_goal
  api_defs
  api_why3_name
  api_why3_name_upstream
  api_export_call
  api_export_call_upstream
  api_import
  api_import_upstream
  api_export_triggers
  api_export_triggers_upstream
  api_parse_literal
  api_parse_literal_upstream
  api_status
  api_status_upstream
  api_load_script
  api_load_script_upstream
  api_parse_json
  api_dead
  api_dead_upstream
  api_terminates
  api_terminates_upstream
  api_init_hyp
  api_init_hyp_upstream
  api_run_ctors
  api_cache_get
  api_assigns_ok
  api_exec_writes.
