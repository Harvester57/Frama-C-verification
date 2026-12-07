From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import IvalUnified.
From EngineVerified Require EngineApi.
From PartitioningVerified Require PartitionTypes PartitionStore WtoIterator LoopUnroll PartitionApi PartitionCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level [Theorem] of every partitioning-verified     *)
(** file.  Three classes: [Closed under the global context]; the 4            *)
(** [Stdlib.Reals] axioms; those plus CompCert's own                          *)
(** [Events.external_functions_sem] and [Events.inline_assembly_sem].         *)
(** ========================================================================= *)

(* PartitionTypes.v (10 theorems) *)
Print Assumptions PartitionTypes.part_key_compare_eq.
Print Assumptions PartitionTypes.part_key_compare_refl.
Print Assumptions PartitionTypes.part_key_compare_antisym.
Print Assumptions PartitionTypes.part_key_compare_trans.
Print Assumptions PartitionTypes.part_key_eqb_spec.
Print Assumptions PartitionTypes.part_key_ltb_irrefl.
Print Assumptions PartitionTypes.part_key_ltb_trans.
Print Assumptions PartitionTypes.gamma_pstore_as_gen.
Print Assumptions PartitionTypes.gamma_pflow_as_gen.
Print Assumptions PartitionTypes.wto_elem_size_pos.

(* PartitionStore.v (62 theorems) *)
Print Assumptions PartitionStore.pstore_empty_wf.
Print Assumptions PartitionStore.pstore_singleton_wf.
Print Assumptions PartitionStore.pstore_top_wf.
Print Assumptions PartitionStore.pstore_top_sound.
Print Assumptions PartitionStore.pstore_add_wf.
Print Assumptions PartitionStore.pstore_add_sound.
Print Assumptions PartitionStore.pstore_join_wf.
Print Assumptions PartitionStore.pstore_join_sound.
Print Assumptions PartitionStore.pstore_widen_wf.
Print Assumptions PartitionStore.pstore_widen_sound.
Print Assumptions PartitionStore.pstore_narrow_wf.
Print Assumptions PartitionStore.pstore_is_included_sound.
Print Assumptions PartitionStore.pstore_collapse_wf.
Print Assumptions PartitionStore.pstore_collapse_sound.
Print Assumptions PartitionStore.pstore_enforce_slevel_wf.
Print Assumptions PartitionStore.pstore_enforce_slevel_sound.
Print Assumptions PartitionStore.pstore_enforce_slevel_card.
Print Assumptions PartitionStore.pflow_empty_wf.
Print Assumptions PartitionStore.pflow_singleton_wf.
Print Assumptions PartitionStore.pflow_singleton_sound.
Print Assumptions PartitionStore.pflow_top_wf.
Print Assumptions PartitionStore.pflow_top_sound.
Print Assumptions PartitionStore.pflow_add_wf.
Print Assumptions PartitionStore.pflow_add_sound.
Print Assumptions PartitionStore.pflow_union_wf.
Print Assumptions PartitionStore.pflow_union_sound.
Print Assumptions PartitionStore.pflow_widen_wf.
Print Assumptions PartitionStore.pflow_widen_sound.
Print Assumptions PartitionStore.pflow_narrow_wf.
Print Assumptions PartitionStore.pflow_is_included_sound.
Print Assumptions PartitionStore.pflow_collapse_wf.
Print Assumptions PartitionStore.pflow_collapse_sound.
Print Assumptions PartitionStore.pflow_enforce_slevel_wf.
Print Assumptions PartitionStore.pflow_enforce_slevel_sound.
Print Assumptions PartitionStore.pflow_enforce_slevel_card.
Print Assumptions PartitionStore.pflow_remap_wf.
Print Assumptions PartitionStore.pflow_remap_sound.
Print Assumptions PartitionStore.pflow_split_branch_sound.
Print Assumptions PartitionStore.pflow_merge_split_sound.
Print Assumptions PartitionStore.pflow_merge_all_sound.
Print Assumptions PartitionStore.pflow_merge_after_loop_sound.
Print Assumptions PartitionStore.pflow_ration_wf.
Print Assumptions PartitionStore.pflow_ration_sound.
Print Assumptions PartitionStore.pflow_split_values_wf.
Print Assumptions PartitionStore.pflow_split_values_sound.
Print Assumptions PartitionStore.pflow_tag_return_wf.
Print Assumptions PartitionStore.pflow_tag_return_sound.
Print Assumptions PartitionStore.flow_to_store_wf.
Print Assumptions PartitionStore.flow_to_store_sound.
Print Assumptions PartitionStore.store_to_flow_wf.
Print Assumptions PartitionStore.store_to_flow_sound.
Print Assumptions PartitionStore.pout_bottom_wf.
Print Assumptions PartitionStore.pout_top_wf.
Print Assumptions PartitionStore.pout_top_sound.
Print Assumptions PartitionStore.pout_join_wf.
Print Assumptions PartitionStore.pout_join_sound.
Print Assumptions PartitionStore.pflow_transfer_wf.
Print Assumptions PartitionStore.pflow_transfer_sound.
Print Assumptions PartitionStore.pstore_sanitize_wf.
Print Assumptions PartitionStore.pstore_sanitize_sound.
Print Assumptions PartitionStore.pflow_sanitize_wf.
Print Assumptions PartitionStore.pflow_sanitize_sound.

(* WtoIterator.v (15 theorems) *)
Print Assumptions WtoIterator.should_widen_before_delay.
Print Assumptions WtoIterator.should_widen_at_delay.
Print Assumptions WtoIterator.should_widen_periodic.
Print Assumptions WtoIterator.wto_fixpoint_post.
Print Assumptions WtoIterator.wto_fixpoint_wf.
Print Assumptions WtoIterator.wto_fixpoint_init.
Print Assumptions WtoIterator.wto_fixpoint_step.
Print Assumptions WtoIterator.wto_fixpoint_iter_sound.
Print Assumptions WtoIterator.wto_delay_period_sound.
Print Assumptions WtoIterator.wto_fixpoint_store_wf.
Print Assumptions WtoIterator.wto_fixpoint_store_init.
Print Assumptions WtoIterator.wto_fixpoint_store_step.
Print Assumptions WtoIterator.wto_eval_elem_wf.
Print Assumptions WtoIterator.wto_eval_list_wf.
Print Assumptions WtoIterator.wto_nested_component_sound.

(* LoopUnroll.v (13 theorems) *)
Print Assumptions LoopUnroll.no_wraparound_b_sound.
Print Assumptions LoopUnroll.trip_count_exact_lt.
Print Assumptions LoopUnroll.trip_count_exact_le.
Print Assumptions LoopUnroll.trip_count_exact_gt.
Print Assumptions LoopUnroll.trip_count_exact_ge.
Print Assumptions LoopUnroll.trip_count_exact_ne.
Print Assumptions LoopUnroll.trip_count_exact.
Print Assumptions LoopUnroll.auto_loop_unroll_safe.
Print Assumptions LoopUnroll.auto_loop_unroll_rejects_volatile.
Print Assumptions LoopUnroll.auto_loop_unroll_rejects_alias.
Print Assumptions LoopUnroll.auto_loop_unroll_rejects_wraparound.
Print Assumptions LoopUnroll.unroll_loop_abstract_wf.
Print Assumptions LoopUnroll.unroll_loop_abstract_sound.

(* PartitionApi.v (15 theorems) *)
Print Assumptions PartitionApi.pflow_branch_split_wf.
Print Assumptions PartitionApi.pflow_branch_split_sound.
Print Assumptions PartitionApi.ptransfer_stmt_g_wf.
Print Assumptions PartitionApi.ptransfer_stmt_wf.
Print Assumptions PartitionApi.panalyze_stmt_wf.
Print Assumptions PartitionApi.pflow_split_on_expr_wf.
Print Assumptions PartitionApi.ptransfer_part_stmt_wf.
Print Assumptions PartitionApi.api_p_actx_wf.
Print Assumptions PartitionApi.api_p_init_flow_wf.
Print Assumptions PartitionApi.api_p_init_store_wf.
Print Assumptions PartitionApi.api_p_analyze_wf.
Print Assumptions PartitionApi.api_p_analyze_part_wf.
Print Assumptions PartitionApi.api_p_flow_enforce_slevel_sound.
Print Assumptions PartitionApi.api_p_wto_fixpoint_flow_wf.
Print Assumptions PartitionApi.api_p_wto_fixpoint_flow_init.

(* PartitionCompCertBridge.v (35 theorems) *)
Print Assumptions PartitionCompCertBridge.gamma_pstore_clight_intro.
Print Assumptions PartitionCompCertBridge.gamma_pflow_clight_intro.
Print Assumptions PartitionCompCertBridge.gamma_pstore_clight_collapse.
Print Assumptions PartitionCompCertBridge.gamma_pflow_clight_collapse.
Print Assumptions PartitionCompCertBridge.pstore_slevel_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_slevel_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_split_branch_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_branch_split_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_merge_split_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_merge_all_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_merge_after_loop_clight_sound.
Print Assumptions PartitionCompCertBridge.pstore_join_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_union_clight_sound.
Print Assumptions PartitionCompCertBridge.pstore_widen_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_widen_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_ration_clight_sound.
Print Assumptions PartitionCompCertBridge.pflow_tag_return_clight_sound.
Print Assumptions PartitionCompCertBridge.flow_to_store_clight_sound.
Print Assumptions PartitionCompCertBridge.exec_loop_unroll_clight_sound.
Print Assumptions PartitionCompCertBridge.exec_loop_auto_unroll_clight_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_transfer_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_normal_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_break_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_continue_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_return_sound.
Print Assumptions PartitionCompCertBridge.exec_stmt_partitioned_bottom_unreachable.
Print Assumptions PartitionCompCertBridge.api_p_analyze_clight_sound.
Print Assumptions PartitionCompCertBridge.wto_loop_head_clight_sound.
Print Assumptions PartitionCompCertBridge.ptransfer_stmt_only_true_alarm_free.
Print Assumptions PartitionCompCertBridge.partitioned_zero_alarm_safety.
Print Assumptions PartitionCompCertBridge.partitioned_zero_alarm_safety_none.
Print Assumptions PartitionCompCertBridge.partitioned_Sset_no_alarm_defined.
Print Assumptions PartitionCompCertBridge.partitioned_Sassign_no_alarm_progress.
Print Assumptions PartitionCompCertBridge.partitioned_clight_loop_nonvacuity_witness.

(* NegativeWitnesses.v (12 theorems) *)
Print Assumptions NegativeWitnesses.buggy_hierarchical_convergence_stale_index_witness.
Print Assumptions NegativeWitnesses.refute_buggy_hierarchical_convergence_stale_index.
Print Assumptions NegativeWitnesses.fixed_hierarchical_convergence_stale_index_satisfies_spec.
Print Assumptions NegativeWitnesses.buggy_skip_annot_loop_head_witness.
Print Assumptions NegativeWitnesses.refute_buggy_skip_annot_loop_head_never_widens.
Print Assumptions NegativeWitnesses.fixed_skip_annot_loop_head_never_widens_satisfies_spec.
Print Assumptions NegativeWitnesses.buggy_find_next_branches_cycle_diverges_all_fuel.
Print Assumptions NegativeWitnesses.refute_buggy_find_next_branches_cycle_diverge.
Print Assumptions NegativeWitnesses.fixed_find_next_branches_cycle_diverge_satisfies_spec.
Print Assumptions NegativeWitnesses.buggy_widen_hint_non_c_lval_crash_witness.
Print Assumptions NegativeWitnesses.refute_buggy_widen_hint_non_c_lval_crash.
Print Assumptions NegativeWitnesses.fixed_widen_hint_non_c_lval_crash_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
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
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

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
Extract Inlined Constant Init.Nat.sub => "(fun a b -> let r = a - b in if r < 0 then 0 else r)".
Extract Inlined Constant Init.Nat.max => "Stdlib.max".
Extract Inlined Constant Init.Nat.leb => "(<=)".
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.eqb => "(=)".
Extract Inlined Constant Init.Nat.modulo => "(fun a b -> if b = 0 then a else a mod b)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".

Extract Inductive BinarySingleNaN.mode => "Float_shim.rmode"
  [ "Float_shim.NE"
    "Float_shim.ZR"
    "Float_shim.DN"
    "Float_shim.UP"
    "Float_shim.NA" ].

Extract Inductive FvalFloat.int_round_mode => "int"
  [ "0" "1" "2" "3" ]
  "(fun fFl fCe fTr fRd m -> if m = 0 then fFl () else if m = 1 then fCe () else if m = 2 then fTr () else fRd ())".

Extract Inlined Constant FvalFloat.flt_zero => "(fun _ _ -> Float_shim.f_zero)".
Extract Inlined Constant FvalFloat.flt_inf => "(fun _ _ -> Float_shim.f_inf)".
Extract Inlined Constant FvalFloat.flt_nan => "(fun _ _ -> Float_shim.f_nan)".
Extract Inlined Constant FvalFloat.flt_max_fin => "Float_shim.f_max_fin".
Extract Inlined Constant FvalFloat.flt_min_sub => "Float_shim.f_min_sub".
Extract Inlined Constant FvalFloat.flt_is_nan => "(fun _ _ -> Float_shim.f_is_nan)".
Extract Inlined Constant FvalFloat.flt_is_inf => "(fun _ _ -> Float_shim.f_is_inf)".
Extract Inlined Constant FvalFloat.flt_is_finite => "(fun _ _ -> Float_shim.f_is_finite)".
Extract Inlined Constant FvalFloat.flt_sign => "(fun _ _ -> Float_shim.f_sign)".
Extract Inlined Constant FvalFloat.flt_total_compare => "(fun _ _ -> Float_shim.f_total_compare)".
Extract Inlined Constant FvalFloat.flt_ieee_compare => "(fun _ _ -> Float_shim.f_ieee_compare)".
Extract Inlined Constant FvalFloat.flt_neg => "(fun _ _ -> Float_shim.f_neg)".
Extract Inlined Constant FvalFloat.flt_abs => "(fun _ _ -> Float_shim.f_abs)".
Extract Inlined Constant FvalFloat.flt_next => "Float_shim.f_next".
Extract Inlined Constant FvalFloat.flt_prev => "Float_shim.f_prev".
Extract Inlined Constant FvalFloat.flt_add => "Float_shim.f_add".
Extract Inlined Constant FvalFloat.flt_sub => "Float_shim.f_sub".
Extract Inlined Constant FvalFloat.flt_mul => "Float_shim.f_mul".
Extract Inlined Constant FvalFloat.flt_div => "Float_shim.f_div".
Extract Inlined Constant FvalFloat.flt_sqrt => "Float_shim.f_sqrt".
Extract Inlined Constant FvalFloat.flt_round_integral =>
  "(fun _ _ rm x -> if rm = 0 then Float_shim.f_floor x else if rm = 1 then Float_shim.f_ceil x else if rm = 2 then Float_shim.f_trunc x else Float_shim.f_round x)".
Extract Inlined Constant FvalFloat.flt_floor => "(fun _ _ -> Float_shim.f_floor)".
Extract Inlined Constant FvalFloat.flt_ceil => "(fun _ _ -> Float_shim.f_ceil)".
Extract Inlined Constant FvalFloat.flt_trunc => "(fun _ _ -> Float_shim.f_trunc)".
Extract Inlined Constant FvalFloat.flt_round => "(fun _ _ -> Float_shim.f_round)".
Extract Inlined Constant FvalFloat.flt_conv => "Float_shim.f_conv".
Extract Inlined Constant FvalFloat.flt_of_Z => "Float_shim.f_of_Z".
Extract Inlined Constant FvalFloat.flt_trunc_to_Z => "(fun _ _ -> Float_shim.f_trunc_to_Z)".

Extract Inlined Constant IvalUnified.flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt32_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 32 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int32.shift_left 1l i else 0l in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int32.logor acc bit) in Int32.float_of_bits (go 0 b 0l))".
Extract Inlined Constant IvalUnified.flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt64_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 64 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int64.shift_left 1L i else 0L in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int64.logor acc bit) in Int64.float_of_bits (go 0 b 0L))".
Extract Inlined Constant IvalUnified.flt_floor_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_floor x))".
Extract Inlined Constant IvalUnified.flt_ceil_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_ceil x))".

Extract Inlined Constant Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> if Zarith_shim.z_eqb a Zarith_shim.z_one then a else Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.iter =>
  "(let rec pos_iter f x n = Zarith_shim.z_pos_case (fun q -> f (pos_iter f (pos_iter f x q) q)) (fun q -> pos_iter f (pos_iter f x q) q) (fun () -> f x) n in pos_iter)".
Extract Inlined Constant BinPos.Pos.size =>
  "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".

Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun (s, m, e) -> let x = Stdlib.ldexp (Q.to_float (Q.of_bigint m)) (Q.to_int (Q.of_bigint e)) in if s then Stdlib.Float.neg x else x)" ]
  "(fun _ _ _ _ _ -> Float_shim.f_nan)".

Extraction "partitioning_core_rocq.ml"
  (* mini-AST translators *)
  EngineApi.mini_type_to_clight
  EngineApi.mini_expr_to_clight
  EngineApi.mini_stmt_to_clight
  (* 61 api_p_* values (60 operations + api_p_exported_ops) *)
  PartitionApi.api_p_policy
  PartitionApi.api_p_actx
  PartitionApi.api_p_sanitize_flow
  PartitionApi.api_p_sanitize_store
  PartitionApi.api_p_init_flow
  PartitionApi.api_p_init_store
  PartitionApi.api_p_flow_empty
  PartitionApi.api_p_flow_top
  PartitionApi.api_p_store_empty
  PartitionApi.api_p_store_top
  PartitionApi.api_p_store_add
  PartitionApi.api_p_store_join
  PartitionApi.api_p_store_widen
  PartitionApi.api_p_store_narrow
  PartitionApi.api_p_store_is_included
  PartitionApi.api_p_store_collapse
  PartitionApi.api_p_store_enforce_slevel
  PartitionApi.api_p_store_card
  PartitionApi.api_p_store_is_empty
  PartitionApi.api_p_flow_add
  PartitionApi.api_p_flow_union
  PartitionApi.api_p_flow_widen
  PartitionApi.api_p_flow_narrow
  PartitionApi.api_p_flow_is_included
  PartitionApi.api_p_flow_collapse
  PartitionApi.api_p_flow_enforce_slevel
  PartitionApi.api_p_flow_ration
  PartitionApi.api_p_flow_split_branch
  PartitionApi.api_p_flow_split_on_expr
  PartitionApi.api_p_flow_merge_split
  PartitionApi.api_p_flow_merge_all
  PartitionApi.api_p_flow_merge_after_loop
  PartitionApi.api_p_flow_tag_return
  PartitionApi.api_p_flow_card
  PartitionApi.api_p_flow_is_empty
  PartitionApi.api_p_flow_to_store
  PartitionApi.api_p_store_to_flow
  PartitionApi.api_p_auto_loop_unroll
  PartitionApi.api_p_compute_trip_count
  PartitionApi.api_p_no_wraparound
  PartitionApi.api_p_should_widen
  PartitionApi.api_p_wto_fixpoint_flow
  PartitionApi.api_p_wto_eval
  PartitionApi.api_p_transfer_stmt
  PartitionApi.api_p_analyze
  PartitionApi.api_p_analyze_part
  PartitionApi.api_p_out_normal
  PartitionApi.api_p_out_break
  PartitionApi.api_p_out_continue
  PartitionApi.api_p_out_return
  PartitionApi.api_p_out_alarms
  PartitionApi.api_p_obs_flow_temp
  PartitionApi.api_p_obs_flow_buckets_temp
  PartitionApi.api_p_obs_flow_cell
  PartitionApi.api_p_key_empty
  PartitionApi.api_p_as_is_empty
  PartitionApi.api_p_as_only_true
  PartitionApi.api_p_as_find
  PartitionApi.api_p_alarm_key
  PartitionApi.api_p_alarm_list
  PartitionApi.api_p_exported_ops.
