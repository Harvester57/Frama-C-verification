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
Print Assumptions WbTactics.tac_rewrite_local_sound.
Print Assumptions WbTactics.tac_absurd_local_sound.
Print Assumptions WbTactics.tac_contrapose_local_sound.
Print Assumptions WbTactics.tac_absurd_goal_local_sound.
Print Assumptions WbTactics.tac_choice_local_sound.
Print Assumptions WbTactics.tac_rewrite_agrees_top.
Print Assumptions WbTactics.tac_absurd_agrees_top.
Print Assumptions WbTactics.tac_contrapose_agrees_top.
Print Assumptions WbTactics.tac_split_branch_local_sound.
Print Assumptions WbTactics.tac_cut_local_sound.
Print Assumptions WbTactics.tac_cut_cases_local_sound.
Print Assumptions WbTactics.tac_clear_local_sound.
Print Assumptions WbTactics.tac_split_forall_if_local_sound.
Print Assumptions WbTactics.tac_split_forall_if_upstream_local_sound_ne.
Print Assumptions WbTactics.tac_split_forall_if_complete.
Print Assumptions WbTacticsInt.tac_bittest_local_sound.
Print Assumptions WbTacticsInt.tac_bitwised_local_sound.
Print Assumptions WbTacticsInt.tac_bitwised_upstream_local_sound.
Print Assumptions WbTacticsInt.bitwised_mask_wraps.
Print Assumptions WbTacticsInt.tac_shift_local_sound.
Print Assumptions WbTacticsInt.tac_modmask_local_sound.
Print Assumptions WbTacticsInt.tac_array_local_sound.
Print Assumptions WbWhy3Export.print_fixed_inj.
Print Assumptions WbWhy3Export.import_fixed_total.
Print Assumptions WbWhy3Export.export_triggers_fixed_total.
Print Assumptions WbWhy3Export.export_triggers_fixed_scoped.
Print Assumptions WbWhy3Export.print_fixed_names_distinct.
Print Assumptions WbWhy3Export.export_call_fixed_spec.
Print Assumptions WbWhy3Export.parse_hex_spec.
Print Assumptions WbWhy3Export.parse_fixed_hex_spec.
Print Assumptions WbWhy3Export.parse_upstream_hex_lit.
Print Assumptions WbWhy3Export.parse_fixed_hex_lit.
Print Assumptions WbProofStatus.status_fixed_sound.
Print Assumptions WbProofStatus.status_fixed_complete.
Print Assumptions WbProofStatus.status_fixed_single.
Print Assumptions WbProofStatus.load_fixed_total.
Print Assumptions WbProofStatus.load_fixed_agrees.
Print Assumptions WbProofStatus.load_fixed_agrees_total.
Print Assumptions WbCfg.succ_upstream_agrees.
Print Assumptions WbCfg.reachable_sound.
Print Assumptions WbCfg.dead_fixed_sound.
Print Assumptions WbCfg.terminates_fixed_sound.
Print Assumptions WbCfg.init_hyp_fixed_sound.
Print Assumptions WbPipeline.get_result_valid_sound.
Print Assumptions WbPipeline.promote_timeout_retry.
Print Assumptions WbPipeline.promote_invalid_rerun.
Print Assumptions WbPipeline.assigns_frame.
Print Assumptions WbPipeline.call_havoc_sound.
Print Assumptions WbPipeline.havoc_any_sound.
Print Assumptions WbPipeline.final_valid_sound.
Print Assumptions WbPipeline.dead_by_assert_false_sound.
Print Assumptions NegativeWitnesses.refute_buggy_tac_nested_step_global_rewrite.
Print Assumptions NegativeWitnesses.refute_buggy_tac_nested_step_global_absurd.
Print Assumptions NegativeWitnesses.refute_buggy_tac_nested_step_global_contrapose.
Print Assumptions NegativeWitnesses.fixed_tac_nested_step_global_satisfies_spec.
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
Print Assumptions WpBackendApi.api_why3_name_spec.
Print Assumptions WpBackendApi.api_export_call_spec.
Print Assumptions WpBackendApi.api_import_spec.
Print Assumptions WpBackendApi.api_export_triggers_spec.
Print Assumptions WpBackendApi.api_parse_literal_spec.
Print Assumptions WpBackendApi.api_status_spec.
Print Assumptions WpBackendApi.api_load_script_spec.
Print Assumptions WpBackendApi.api_parse_json_spec.
Print Assumptions WpBackendApi.api_dead_spec.
Print Assumptions WpBackendApi.api_terminates_spec.
Print Assumptions WpBackendApi.api_init_hyp_spec.
Print Assumptions WpBackendApi.api_cache_get_spec.
Print Assumptions WpBackendApi.api_assigns_ok_spec.
Print Assumptions WpBackendCompCertBridge.bridge_and.
Print Assumptions WpBackendCompCertBridge.bridge_teval_land.
Print Assumptions WpBackendCompCertBridge.bridge_shru.
Print Assumptions WpBackendCompCertBridge.bridge_tac_shift_lsr.
Print Assumptions WpBackendCompCertBridge.bridge_modu_pow2.
Print Assumptions WpBackendCompCertBridge.bridge_testbit.
Print Assumptions WpBackendCompCertBridge.bridge_feval_bit.
Print Assumptions WpBackendCompCertBridge.bridge_sem_and.
Print Assumptions WpBackendCompCertBridge.bridge_val_and.
Print Assumptions WpBackendCompCertBridge.bridge_array_store.
Print Assumptions WpBackendCompCertBridge.bridge_goto_step.
Print Assumptions WpBackendCompCertBridge.bridge_goto_spin_forever.
Print Assumptions WpBackendCompCertBridge.bridge_goto_spin_cfg.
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
