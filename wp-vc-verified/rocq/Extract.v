From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From WpVcVerified Require
  WpVcTypes WpSem WpLabelsLogic WpCfgCalculus WpConditions WpTacticals
  NegativeWitnesses WpVcApi WpVcCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem of every WpVc_core file.            *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions WpVcTypes.psat_lab_ext.
Print Assumptions WpSem.exec_nolabels_le.
Print Assumptions WpSem.exec_le_other.
Print Assumptions WpLabelsLogic.psat_ctx_ext.
Print Assumptions WpLabelsLogic.prelabel_sound.
Print Assumptions WpLabelsLogic.norm_at_sound.
Print Assumptions WpLabelsLogic.norm_post_snap_sound.
Print Assumptions WpLabelsLogic.norm_here_nested_unsound.
Print Assumptions WpLabelsLogic.tflat_sound.
Print Assumptions WpLabelsLogic.tformals_sound.
Print Assumptions WpLabelsLogic.compile_asg_sound.
Print Assumptions WpLabelsLogic.swrites_frame.
Print Assumptions WpLabelsLogic.assigns_complete_sound.
Print Assumptions WpCfgCalculus.wp_sound_mut.
Print Assumptions WpCfgCalculus.wp_sound.
Print Assumptions WpCfgCalculus.wp_sound_function.
Print Assumptions WpConditions.letify_sound.
Print Assumptions WpConditions.simp_sound.
Print Assumptions WpConditions.clean_sound.
Print Assumptions WpConditions.filter_sound.
Print Assumptions WpConditions.split_goal_sound.
Print Assumptions WpConditions.split_branch_sound.
Print Assumptions WpTacticals.tac_cut_sound.
Print Assumptions WpTacticals.tac_clear_sound.
Print Assumptions WpTacticals.tac_split_sound.
Print Assumptions WpTacticals.tac_nf_xor_sound.
Print Assumptions WpTacticals.tac_range_sound.
Print Assumptions WpTacticals.tac_induction_sound.
Print Assumptions WpTacticals.tac_rewrite_sound.
Print Assumptions WpTacticals.tac_shift_left_sound.
Print Assumptions WpTacticals.tac_shift_right_sound.
Print Assumptions WpTacticals.tac_modmask_sound.
Print Assumptions WpTacticals.tac_overflow_sound.
Print Assumptions WpTacticals.tac_congruence_sound.
Print Assumptions WpTacticals.tac_compute_ite_sound.
Print Assumptions WpTacticals.tac_separated_sound.
Print Assumptions WpTacticals.tac_filter_sound.
Print Assumptions WpTacticals.tac_lemma_sound.
Print Assumptions NegativeWitnesses.fixed_guarded_assigns_havoc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_guarded_assigns_havoc.
Print Assumptions NegativeWitnesses.fixed_indirect_call_dead_exit_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_indirect_call_dead_exit.
Print Assumptions NegativeWitnesses.fixed_switch_case_int64_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_switch_case_int64_crash.
Print Assumptions NegativeWitnesses.companion_switch_case_int64_crash_select.
Print Assumptions NegativeWitnesses.fixed_filter_branch_condition_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_filter_branch_condition.
Print Assumptions NegativeWitnesses.fixed_rec_logic_label_permutation_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_rec_logic_label_permutation.
Print Assumptions NegativeWitnesses.fixed_tac_overflow_lower_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_overflow_lower.
Print Assumptions NegativeWitnesses.fixed_tac_congruence_div_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_congruence_div.
Print Assumptions NegativeWitnesses.fixed_tac_compute_if_split_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_compute_if_split.
Print Assumptions NegativeWitnesses.fixed_tac_split_xor_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_split_xor.
Print Assumptions NegativeWitnesses.fixed_tac_cnf_xor_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_cnf_xor.
Print Assumptions NegativeWitnesses.fixed_tac_separated_empty_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_separated_empty.
Print Assumptions NegativeWitnesses.fixed_tac_lemma_circular_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_lemma_circular.
Print Assumptions NegativeWitnesses.refute_buggy_norm_here_nested.
Print Assumptions NegativeWitnesses.fixed_norm_here_nested_satisfies_spec.
Print Assumptions WpVcApi.seq_holds_spec.
Print Assumptions WpVcApi.seq_holds_refutes.
Print Assumptions WpVcApi.tactic_refuted_at_sound.
Print Assumptions WpVcApi.pdec_spec.
Print Assumptions WpVcApi.vc_at_spec.
Print Assumptions WpVcCompCertBridge.bridge_divs.
Print Assumptions WpVcCompCertBridge.bridge_mods.
Print Assumptions WpVcCompCertBridge.bridge_sem_div.
Print Assumptions WpVcCompCertBridge.bridge_sem_mod.
Print Assumptions WpVcCompCertBridge.bridge_sem_div_zero.
Print Assumptions WpVcCompCertBridge.bridge_wrap_int32.
Print Assumptions WpVcCompCertBridge.bridge_wrap_int8.
Print Assumptions WpVcCompCertBridge.bridge_overflow_lower_witness.
Print Assumptions WpVcCompCertBridge.bridge_congruence_witness.
Print Assumptions WpVcCompCertBridge.bridge_body_writes_unframed.
Print Assumptions WpVcCompCertBridge.bridge_switch_case_int64.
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

(* WP_VC_CORE: 65 operations. *)
Set Extraction Output Directory ".".
Extraction "wp_vc_core_rocq.ml"
  WpVcApi.api_genv_of_list
  WpVcApi.api_mem_of_list
  WpVcApi.api_mem_read
  WpVcApi.api_fenv_of_list
  WpVcApi.api_eval
  WpVcApi.api_binop
  WpVcApi.api_norm_label
  WpVcApi.api_norm_label_here
  WpVcApi.api_prelabel_norm
  WpVcApi.api_compile_asg
  WpVcApi.api_tflat
  WpVcApi.api_tformals
  WpVcApi.api_wp
  WpVcApi.api_fvc
  WpVcApi.api_wf
  WpVcApi.api_pqf
  WpVcApi.api_pdec
  WpVcApi.api_vc_at
  WpVcApi.api_wf_fd
  WpVcApi.api_swrites
  WpVcApi.api_call_alocs
  WpVcApi.api_select
  WpVcApi.api_frame
  WpVcApi.api_frame_upstream
  WpVcApi.api_dead_exit
  WpVcApi.api_dead_exit_upstream
  WpVcApi.api_case_values
  WpVcApi.api_case_values_upstream
  WpVcApi.api_sig
  WpVcApi.api_sig_upstream
  WpVcApi.api_fdec
  WpVcApi.api_seq_holds
  WpVcApi.api_seq_qf
  WpVcApi.api_letify
  WpVcApi.api_simp
  WpVcApi.api_clean_var
  WpVcApi.api_filter_var
  WpVcApi.api_filter_var_upstream
  WpVcApi.api_split_goal
  WpVcApi.api_split_branch
  WpVcApi.api_tac_cut
  WpVcApi.api_tac_clear
  WpVcApi.api_tac_split
  WpVcApi.api_tac_split_upstream
  WpVcApi.api_tac_nf_xor
  WpVcApi.api_tac_nf_xor_upstream
  WpVcApi.api_tac_range
  WpVcApi.api_tac_induction
  WpVcApi.api_tac_rewrite
  WpVcApi.api_tac_shift_left
  WpVcApi.api_tac_shift_right
  WpVcApi.api_tac_modmask
  WpVcApi.api_tac_overflow
  WpVcApi.api_tac_overflow_upstream
  WpVcApi.api_tac_congruence
  WpVcApi.api_tac_congruence_upstream
  WpVcApi.api_tac_compute_ite
  WpVcApi.api_tac_compute_ite_upstream
  WpVcApi.api_tac_separated
  WpVcApi.api_tac_separated_upstream
  WpVcApi.api_tac_filter_var
  WpVcApi.api_tac_filter_var_upstream
  WpVcApi.api_tac_lemma
  WpVcApi.api_tac_lemma_upstream
  WpVcApi.api_refuted_at.
