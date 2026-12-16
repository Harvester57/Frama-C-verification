From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From GaugesTermVerified Require
  TermTypes TermWTO TermApi TermCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: 100% of top-level theorems and lemmas across all 5 files     *)
(** (110 theorems + 93 lemmas = 203 statements). *)
(** Classes: every statement in TermTypes, TermWTO, TermApi, and              *)
(** NegativeWitnesses must print "Closed under the global context";           *)
(** TermCompCertBridge statements over CompCert Smallstep/Clight/ClightBigstep*)
(** may only use the 4 standard Stdlib.Reals axioms and CompCert's            *)
(** Events.external_functions_sem / Events.inline_assembly_sem.               *)
(** ========================================================================= *)

(* TermTypes (19 theorems, 54 lemmas = 73 statements) *)
Print Assumptions TermTypes.mem_Z_iff.
Print Assumptions TermTypes.mem_Z_false_iff.
Print Assumptions TermTypes.no_dup_Z_iff.
Print Assumptions TermTypes.dedup_Z_in_iff.
Print Assumptions TermTypes.dedup_Z_NoDup.
Print Assumptions TermTypes.unknown_reason_eqb_refl.
Print Assumptions TermTypes.unknown_reason_eqb_eq.
Print Assumptions TermTypes.unknown_reason_eqb_spec.
Print Assumptions TermTypes.term_verdict_eqb_refl.
Print Assumptions TermTypes.term_verdict_eqb_eq.
Print Assumptions TermTypes.term_verdict_eqb_spec.
Print Assumptions TermTypes.tv_leb_iff.
Print Assumptions TermTypes.tv_le_refl.
Print Assumptions TermTypes.tv_le_trans.
Print Assumptions TermTypes.tv_le_sound.
Print Assumptions TermTypes.tv_join_ub_l.
Print Assumptions TermTypes.tv_join_ub_r.
Print Assumptions TermTypes.tv_join_lub.
Print Assumptions TermTypes.tv_join_sound_l.
Print Assumptions TermTypes.tv_join_sound_r.
Print Assumptions TermTypes.tv_join_comm_gamma.
Print Assumptions TermTypes.tv_join_assoc_gamma.
Print Assumptions TermTypes.wto_elem_ind'.
Print Assumptions TermTypes.wto_heads_app.
Print Assumptions TermTypes.wto_all_sids_app.
Print Assumptions TermTypes.wto_has_head_iff.
Print Assumptions TermTypes.wto_heads_in_iff.
Print Assumptions TermTypes.wto_no_dup_heads_NoDup.
Print Assumptions TermTypes.wto_comp_head_mem.
Print Assumptions TermTypes.wto_comp_body_heads_mem.
Print Assumptions TermTypes.wto_depth_comp_lt.
Print Assumptions TermTypes.wto_elem_heads_subset_sids.
Print Assumptions TermTypes.wto_heads_subset_sids.
Print Assumptions TermTypes.extract_iter_upper_bound_nonneg.
Print Assumptions TermTypes.extract_iter_upper_bound_sound.
Print Assumptions TermTypes.find_loop_iter_exists_lam.
Print Assumptions TermTypes.find_loop_iter_lam_sound.
Print Assumptions TermTypes.extract_loop_bound_nonneg.
Print Assumptions TermTypes.extract_loop_bound_sound.
Print Assumptions TermTypes.extract_loop_bound_lam_le.
Print Assumptions TermTypes.merge_observed_bound_nonneg.
Print Assumptions TermTypes.merge_observed_bound_sound_l.
Print Assumptions TermTypes.merge_observed_bound_sound_r.
Print Assumptions TermTypes.merge_bound_list_nonneg.
Print Assumptions TermTypes.merge_bound_list_sound.
Print Assumptions TermTypes.classify_recursive_never_terminates.
Print Assumptions TermTypes.classify_nonterm_precedes_bound.
Print Assumptions TermTypes.classify_overflow_taint_never_terminates.
Print Assumptions TermTypes.classify_terminates_implies_guards.
Print Assumptions TermTypes.classify_loop_verdict_sound.
Print Assumptions TermTypes.cg_has_edge_iff.
Print Assumptions TermTypes.cg_nodes_NoDup.
Print Assumptions TermTypes.cg_in_raw_nodes_entry.
Print Assumptions TermTypes.cg_has_edge_in_nodes_l.
Print Assumptions TermTypes.cg_has_edge_in_nodes_r.
Print Assumptions TermTypes.cg_path_plus_in_nodes_l.
Print Assumptions TermTypes.cg_verify_ranks_sound.
Print Assumptions TermTypes.cg_verify_ranks_path_strict.
Print Assumptions TermTypes.cg_verify_ranks_no_cycle.
Print Assumptions TermTypes.cg_is_recursive_node_iff.
Print Assumptions TermTypes.rank_lookup_app_some.
Print Assumptions TermTypes.rank_lookup_app_none.
Print Assumptions TermTypes.rank_lookup_map_const_in.
Print Assumptions TermTypes.rank_lookup_map_const_notin.
Print Assumptions TermTypes.cg_peel_step_preserves_inv.
Print Assumptions TermTypes.cg_peel_loop_preserves_inv.
Print Assumptions TermTypes.cg_leaf_peel_rank_strict.
Print Assumptions TermTypes.cg_leaf_peel_path_strict.
Print Assumptions TermTypes.cg_ranked_cannot_reach_cycle.
Print Assumptions TermTypes.cg_reaches_cycle_in_recursive_nodes.
Print Assumptions TermTypes.cg_is_acyclic_no_cycle.
Print Assumptions TermTypes.cg_is_acyclic_no_self_loop.
Print Assumptions TermTypes.cg_recursive_nodes_catches_mutual_rec.

(* TermWTO (25 theorems, 30 lemmas = 55 statements) *)
Print Assumptions TermWTO.wf_inverse_image.
Print Assumptions TermWTO.wf_incl.
Print Assumptions TermWTO.wf_no_infinite_chain.
Print Assumptions TermWTO.wto_counters_valid_length.
Print Assumptions TermWTO.wto_counters_valid_bounds.
Print Assumptions TermWTO.wto_counters_valid_nth.
Print Assumptions TermWTO.lex_remaining_length.
Print Assumptions TermWTO.lex_nat_lt_length.
Print Assumptions TermWTO.wf_lex_nat_fixed.
Print Assumptions TermWTO.wto_counter_step_lex_remaining.
Print Assumptions TermWTO.wto_max_steps_pos.
Print Assumptions TermWTO.wto_bounded_steps_finite.
Print Assumptions TermWTO.wto_step_rank_decreases.
Print Assumptions TermWTO.wto_bounded_counters_wf.
Print Assumptions TermWTO.wto_no_infinite_trace.
Print Assumptions TermWTO.wto_max_steps_Z_pos.
Print Assumptions TermWTO.wto_step_rank_Z_nonneg.
Print Assumptions TermWTO.wto_max_steps_Z_eq.
Print Assumptions TermWTO.wto_step_rank_Z_eq.
Print Assumptions TermWTO.wto_step_rank_Z_lt_max.
Print Assumptions TermWTO.wto_step_rank_Z_decreases.
Print Assumptions TermWTO.wf_lex_nat_pair.
Print Assumptions TermWTO.interproc_step_measure_decreases.
Print Assumptions TermWTO.interproc_ranks_term.
Print Assumptions TermWTO.interproc_acyclic_term.
Print Assumptions TermWTO.interproc_no_infinite_trace.
Print Assumptions TermWTO.interproc_ranked_step_preserves.
Print Assumptions TermWTO.interproc_ranked_no_infinite_trace.
Print Assumptions TermWTO.wto_is_well_formed_iff.
Print Assumptions TermWTO.subseq_Z_in.
Print Assumptions TermWTO.subseq_Z_NoDup.
Print Assumptions TermWTO.subseq_Z_app.
Print Assumptions TermWTO.subseq_Z_flat_map.
Print Assumptions TermWTO.wto_elem_heads_subseq_sids.
Print Assumptions TermWTO.wto_heads_subseq_sids.
Print Assumptions TermWTO.wto_is_well_formed_no_dup_heads.
Print Assumptions TermWTO.sum_terminates_opt_nonneg.
Print Assumptions TermWTO.sum_terminates_opt_forall.
Print Assumptions TermWTO.sum_terminates_opt_complete.
Print Assumptions TermWTO.has_nonterm_iff.
Print Assumptions TermWTO.sum_terminates_opt_sound.
Print Assumptions TermWTO.nonterm_in_seq_diverges.
Print Assumptions TermWTO.combine_verdicts_all_terminates_iff.
Print Assumptions TermWTO.combine_verdicts_all_sound.
Print Assumptions TermWTO.eval_function_verdict_terminates_iff.
Print Assumptions TermWTO.eval_function_verdict_terminates_all.
Print Assumptions TermWTO.eval_function_verdict_recursive_unknown.
Print Assumptions TermWTO.eval_function_verdict_empty.
Print Assumptions TermWTO.eval_function_verdict_sound.
Print Assumptions TermWTO.emit_loop_variant_some_iff.
Print Assumptions TermWTO.emit_loop_variant_nonneg.
Print Assumptions TermWTO.emit_loop_variant_decreases.
Print Assumptions TermWTO.emit_loop_variant_strict_mono.
Print Assumptions TermWTO.emit_loop_variant_wf.
Print Assumptions TermWTO.emit_loop_variant_step_wf.

(* TermApi (26 theorems, 0 lemmas = 26 statements) *)
Print Assumptions TermApi.api_term_extract_iter_bound_nonneg.
Print Assumptions TermApi.api_term_extract_iter_bound_sound.
Print Assumptions TermApi.api_term_extract_loop_bound_nonneg.
Print Assumptions TermApi.api_term_extract_loop_bound_sound.
Print Assumptions TermApi.api_term_extract_loop_bound_lam_le.
Print Assumptions TermApi.api_term_merge_bound_nonneg.
Print Assumptions TermApi.api_term_merge_bound_sound_l.
Print Assumptions TermApi.api_term_merge_bound_sound_r.
Print Assumptions TermApi.api_term_classify_loop_guards.
Print Assumptions TermApi.api_term_classify_loop_sound.
Print Assumptions TermApi.api_term_join_verdict_sound_l.
Print Assumptions TermApi.api_term_join_verdict_sound_r.
Print Assumptions TermApi.api_term_verdict_is_terminates_iff.
Print Assumptions TermApi.api_term_verdict_bound_iff.
Print Assumptions TermApi.api_term_wto_heads_in_iff.
Print Assumptions TermApi.api_term_wto_is_well_formed_sound.
Print Assumptions TermApi.api_term_cg_is_acyclic_no_cycle.
Print Assumptions TermApi.api_term_cg_is_acyclic_interproc_wf.
Print Assumptions TermApi.api_term_cg_recursive_nodes_sound.
Print Assumptions TermApi.api_term_cg_recursive_nodes_mutual.
Print Assumptions TermApi.api_term_eval_function_terminates_iff.
Print Assumptions TermApi.api_term_eval_function_sound.
Print Assumptions TermApi.api_term_emit_loop_variant_sound.
Print Assumptions TermApi.api_term_wto_step_rank_decreases.
Print Assumptions TermApi.api_term_wto_step_rank_lt_max.
Print Assumptions TermApi.api_term_wto_max_steps_pos.

(* TermCompCertBridge (22 theorems, 3 lemmas = 25 statements) *)
Print Assumptions TermCompCertBridge.smallstep_inv_wf_no_forever_silent.
Print Assumptions TermCompCertBridge.smallstep_wf_no_forever_silent.
Print Assumptions TermCompCertBridge.smallstep_nat_no_forever_silent.
Print Assumptions TermCompCertBridge.smallstep_inv_wf_no_forever_silent_N.
Print Assumptions TermCompCertBridge.smallstep_inv_wf_no_forever.
Print Assumptions TermCompCertBridge.smallstep_no_forever_N.
Print Assumptions TermCompCertBridge.clight_step2_wf_no_forever_silent.
Print Assumptions TermCompCertBridge.clight_semantics2_wf_no_forever_silent.
Print Assumptions TermCompCertBridge.clight_step1_wf_no_forever_silent.
Print Assumptions TermCompCertBridge.clight_semantics1_wf_no_forever_silent.
Print Assumptions TermCompCertBridge.clight_gauges_extract_bound_sound.
Print Assumptions TermCompCertBridge.clight_gauges_bridge_gamma_bound.
Print Assumptions TermCompCertBridge.clight_gauges_affine_temp_bounded.
Print Assumptions TermCompCertBridge.clight_loop_variant_sound.
Print Assumptions TermCompCertBridge.clight_gauges_variant_bridge.
Print Assumptions TermCompCertBridge.wf_lex_nat_triple.
Print Assumptions TermCompCertBridge.clight_term_measure_decreases.
Print Assumptions TermCompCertBridge.clight_gauges_bounded_no_forever.
Print Assumptions TermCompCertBridge.clight_semantics2_gauges_bounded_no_forever.
Print Assumptions TermCompCertBridge.clight_gauges_ranked_no_forever.
Print Assumptions TermCompCertBridge.clight_exa_exb_term_verdicts.
Print Assumptions TermCompCertBridge.clight_exa_bigstep_variant_sound.
Print Assumptions TermCompCertBridge.sem_cmp_olt_i32.
Print Assumptions TermCompCertBridge.concrete_sloop_terminates_aux.
Print Assumptions TermCompCertBridge.clight_concrete_sloop_terminates.

(* NegativeWitnesses (18 theorems, 6 lemmas = 24 statements) *)
Print Assumptions NegativeWitnesses.w1_unbounded_ii_gamma.
Print Assumptions NegativeWitnesses.refute_buggy_wrapping_u32_counter.
Print Assumptions NegativeWitnesses.fixed_unbounded_z_counter_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_w1_while_true_instance.
Print Assumptions NegativeWitnesses.forall2_map_verdict.
Print Assumptions NegativeWitnesses.refute_buggy_ignore_backgoto.
Print Assumptions NegativeWitnesses.fixed_wto_backgoto_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_w2_backgoto_instance.
Print Assumptions NegativeWitnesses.w3_mutual_cg_has_cycle.
Print Assumptions NegativeWitnesses.refute_buggy_missing_mutual_rec_scc.
Print Assumptions NegativeWitnesses.fixed_scc_acyclicity_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_w3_mutual_rec_instance.
Print Assumptions NegativeWitnesses.refute_buggy_bound_before_nonterm.
Print Assumptions NegativeWitnesses.fixed_nonterm_first_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_w4_phase0_nonterm_and_break.
Print Assumptions NegativeWitnesses.w5_valid_10.
Print Assumptions NegativeWitnesses.w5_valid_01.
Print Assumptions NegativeWitnesses.w5_buggy_trace_steps.
Print Assumptions NegativeWitnesses.refute_buggy_inner_resets_outer.
Print Assumptions NegativeWitnesses.fixed_wto_nested_counter_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_w5_outer_reset_rejected.
Print Assumptions NegativeWitnesses.refute_buggy_nondivisible_neq_step.
Print Assumptions NegativeWitnesses.fixed_divisibility_neq_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_w6_nondivisible_never_hits.

(** ========================================================================= *)
(** Native OCaml 5.5.2 + Zarith extraction directives (exact match with       *)
(** gauges-verified/rocq/Extract.v; integer-only domain, no float shim).      *)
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
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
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
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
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

(* GAUGES_TERM_CORE: the 14 Frama-C-facing TermApi operations called live by
   verified_termination.ml. The differential harness links
   gauges_term_diff_rocq.ml, extracted by ExtractDiff.v under the same
   directives. *)
Extraction "gauges_term_core_rocq.ml"
  TermApi.api_term_extract_iter_bound
  TermApi.api_term_extract_loop_bound
  TermApi.api_term_merge_bound
  TermApi.api_term_classify_loop
  TermApi.api_term_join_verdict
  TermApi.api_term_verdict_is_terminates
  TermApi.api_term_verdict_bound
  TermApi.api_term_wto_heads
  TermApi.api_term_wto_is_well_formed
  TermApi.api_term_cg_is_acyclic
  TermApi.api_term_cg_recursive_nodes
  TermApi.api_term_eval_function
  TermApi.api_term_emit_loop_variant
  TermApi.api_term_wto_max_steps.
