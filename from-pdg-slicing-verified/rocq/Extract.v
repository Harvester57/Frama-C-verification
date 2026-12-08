From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From FromPdgSlicingVerified Require
  FpsBase FpsFrom FpsFromProof FpsPdg FpsSlicing FpsImpactScope
  NegativeWitnesses FromPdgSlicingApi FromPdgSlicingCompCertBridge.
Import FromPdgSlicingApi.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem of every FromPdgSlicing_core file. *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions FpsBase.eval_expr_noninterference.
Print Assumptions FpsFrom.fm_compose_bottom_l.
Print Assumptions FpsFrom.fm_compose_bottom_r.
Print Assumptions FpsFrom.fm_substitute_bot.
Print Assumptions FpsFrom.callwise_indirect_no_formal_leak.
Print Assumptions FpsFrom.callwise_nonterm_is_bottom.
Print Assumptions FpsFromProof.from_sound_gen.
Print Assumptions FpsFromProof.from_sound.
Print Assumptions FpsPdg.cfg_succs_preds_sym.
Print Assumptions FpsPdg.postdom_sound.
Print Assumptions FpsPdg.pdg_ctrl_sound.
Print Assumptions FpsPdg.pdg_state_bottom_le.
Print Assumptions FpsPdg.pdg_partial_array_init_covers_all.
Print Assumptions FpsPdg.pdg_slice_closed.
Print Assumptions FpsPdg.pdg_impact_sound.
Print Assumptions FpsPdg.pdg_data_addr_sound.
Print Assumptions FpsPdg.pdg_spec_ret_uses_pre_state.
Print Assumptions FpsPdg.pdg_block_after_sees_body_write.
Print Assumptions FpsPdg.pdg_sig_merge_preserves_implicit.
Print Assumptions FpsSlicing.mark_make_predicates.
Print Assumptions FpsSlicing.mark_lattice_laws.
Print Assumptions FpsSlicing.missing_output_sound.
Print Assumptions FpsSlicing.slice_sound.
Print Assumptions FpsSlicing.call_param_prune_sound.
Print Assumptions FpsSlicing.sparecode_sound.
Print Assumptions FpsImpactScope.impact_enters_callee_ctrl.
Print Assumptions FpsImpactScope.impact_add_todo_preserves_zones.
Print Assumptions FpsImpactScope.impact_downward_inimpl_sound.
Print Assumptions FpsImpactScope.impact_call_out_nonterm_safe.
Print Assumptions FpsImpactScope.impact_sound.
Print Assumptions FpsImpactScope.bw_scope_no_modif_swallow.
Print Assumptions FpsImpactScope.datascope_rm_asserts_sound.
Print Assumptions FpsImpactScope.zones_sound.
Print Assumptions FpsImpactScope.zones_compound_init_preserves_elem0.
Print Assumptions FpsImpactScope.defs_sound.
Print Assumptions NegativeWitnesses.refute_buggy_from_array_compound_init.
Print Assumptions NegativeWitnesses.fixed_from_array_compound_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_from_proto_overlap.
Print Assumptions NegativeWitnesses.fixed_from_proto_overlap_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_from_recursion_empty.
Print Assumptions NegativeWitnesses.fixed_from_recursion_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_volatile_strong_update.
Print Assumptions NegativeWitnesses.fixed_volatile_update_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_callwise_indirect_nonterm.
Print Assumptions NegativeWitnesses.fixed_callwise_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_pdg_nested_loop_postdom.
Print Assumptions NegativeWitnesses.fixed_pdg_nested_loop_postdom_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_pdg_partial_array_init.
Print Assumptions NegativeWitnesses.fixed_pdg_partial_array_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_pdg_indirect_call_ctrl.
Print Assumptions NegativeWitnesses.fixed_pdg_indirect_call_ctrl_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_pdg_spec_ret_poststate.
Print Assumptions NegativeWitnesses.fixed_pdg_spec_ret_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_pdg_block_after_state.
Print Assumptions NegativeWitnesses.fixed_pdg_block_after_state_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_pdg_signature_merge.
Print Assumptions NegativeWitnesses.fixed_pdg_signature_merge_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_sparecode_sig_mutation.
Print Assumptions NegativeWitnesses.fixed_sparecode_sig_preservation_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_sparecode_annot_spec_nonterm.
Print Assumptions NegativeWitnesses.fixed_sparecode_preservation_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_slicing_acsl_inimpl.
Print Assumptions NegativeWitnesses.fixed_slicing_inimpl_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_slicing_rd_postcond_api.
Print Assumptions NegativeWitnesses.fixed_slicing_rd_postcond_api_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_impact_callee_ctrl.
Print Assumptions NegativeWitnesses.fixed_impact_callee_ctrl_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_impact_implicit_down.
Print Assumptions NegativeWitnesses.fixed_impact_implicit_down_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_impact_zone_overwrite.
Print Assumptions NegativeWitnesses.fixed_impact_zone_join_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_datascope_rm_asserts.
Print Assumptions NegativeWitnesses.fixed_datascope_rm_asserts_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_scope_bw_zones_defs.
Print Assumptions NegativeWitnesses.fixed_scope_bw_zones_defs_satisfies_spec.
Print Assumptions FromPdgSlicingApi.api_from_stmt_spec.
Print Assumptions FromPdgSlicingApi.api_from_algebra_spec.
Print Assumptions FromPdgSlicingApi.api_pdg_spec.
Print Assumptions FromPdgSlicingApi.api_slice_stmt_spec.
Print Assumptions FromPdgSlicingApi.api_mark_spec.
Print Assumptions FromPdgSlicingApi.api_impact_outputs_spec.
Print Assumptions FromPdgSlicingApi.api_datascope_rm_asserts_spec.
Print Assumptions FromPdgSlicingApi.api_defs_ascend_spec.
Print Assumptions FromPdgSlicingCompCertBridge.compcert_from_noninterference.
Print Assumptions FromPdgSlicingCompCertBridge.compcert_slice_preserves_exec.
Print Assumptions FromPdgSlicingCompCertBridge.compcert_impact_sound.
Print Assumptions FromPdgSlicingCompCertBridge.compcert_mem_store_disjoint_load.
(* AUDIT_END *)

Extraction Language OCaml.
Set Extraction Output Directory ".".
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

(* FROM_PDG_SLICING_CORE: 75 operations (47 verified + 28 _upstream). *)
Extraction "from_pdg_slicing_core_rocq.ml"
  api_eval_expr
  api_exec_stmt
  api_from_stmt
  api_from_dep_zone
  api_from_array_init
  api_from_prototype
  api_from_compose
  api_from_substitute
  api_from_bind
  api_from_recursive
  api_callwise_indirect_merge
  api_callwise_return
  api_cfg_preds
  api_pdom_compute
  api_ctrl_dpd
  api_pdg_state_merge
  api_pdg_write_range
  api_pdg_backward_slice
  api_pdg_forward_impact
  api_pdg_call_ctrl_edges
  api_pdg_spec_ret_deps
  api_pdg_nodes_at_stmt
  api_pdg_sig_merge
  api_mark_make
  api_mark_is_data
  api_mark_is_addr
  api_mark_merge
  api_mark_minus
  api_slice_stmt
  api_needed_vars
  api_prune_call_params
  api_prune_globals
  api_sparecode_annot_visible
  api_slicing_propagate_inimpl
  api_slice_rd_zone
  api_postcond_visible
  api_impact_filter
  api_impact_add_todo
  api_impact_downward_inimpl
  api_impact_call_out
  api_impact_outputs
  api_datascope_transfer
  api_datascope_rm_asserts
  api_zones_compound_init
  api_zones_process_call
  api_zones_combine
  api_defs_ascend
  api_from_array_init_upstream
  api_from_prototype_upstream
  api_from_recursive_upstream
  api_from_bind_upstream
  api_callwise_indirect_merge_upstream
  api_callwise_return_upstream
  api_cfg_preds_upstream
  api_pdg_init_upstream
  api_pdg_call_ctrl_edges_upstream
  api_pdg_spec_ret_deps_upstream
  api_pdg_nodes_at_stmt_upstream
  api_pdg_sig_merge_upstream
  api_prune_call_params_upstream
  api_sparecode_annot_visible_upstream
  api_slicing_propagate_inimpl_upstream
  api_slice_rd_zone_upstream
  api_postcond_visible_upstream
  api_mark_is_data_upstream
  api_mark_is_addr_upstream
  api_impact_filter_upstream
  api_impact_downward_inimpl_upstream
  api_impact_add_todo_upstream
  api_impact_call_out_upstream
  api_datascope_rm_asserts_upstream
  api_datascope_bw_transfer_upstream
  api_zones_compound_init_upstream
  api_zones_process_call_upstream
  api_zones_combine_upstream.
