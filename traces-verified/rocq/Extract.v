From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From TracesVerified Require Import
  TracesTypes TracesGraph TracesDomain TracesApi.
From TracesVerified Require TracesCompCertBridge.
From TracesVerified Require NegativeWitnesses.

(* TracesTypes.v (9 theorems) *)
Print Assumptions TracesTypes.trace_event_eqb_spec.
Print Assumptions TracesTypes.trace_event_eqb_refl.
Print Assumptions TracesTypes.transition_eqb_spec.
Print Assumptions TracesTypes.transition_eqb_refl.
Print Assumptions TracesTypes.edge_eqb_spec.
Print Assumptions TracesTypes.edge_eqb_refl.
Print Assumptions TracesTypes.edge_mem_In.
Print Assumptions TracesTypes.loops_eqb_spec.
Print Assumptions TracesTypes.trace_state_eqb_spec.
(* TracesGraph.v (33 theorems) *)
Print Assumptions TracesGraph.graph_add_edge_In.
Print Assumptions TracesGraph.graph_join_In.
Print Assumptions TracesGraph.graph_diff_In.
Print Assumptions TracesGraph.graph_is_included_spec.
Print Assumptions TracesGraph.graph_is_included_refl.
Print Assumptions TracesGraph.graph_is_included_trans.
Print Assumptions TracesGraph.graph_is_included_join_l.
Print Assumptions TracesGraph.graph_is_included_join_r.
Print Assumptions TracesGraph.graph_shift_In.
Print Assumptions TracesGraph.graph_prune_included.
Print Assumptions TracesGraph.graph_path_app.
Print Assumptions TracesGraph.graph_path_mono.
Print Assumptions TracesGraph.graph_path_empty_inv.
Print Assumptions TracesGraph.graph_path_add_edge.
Print Assumptions TracesGraph.graph_path_join_l.
Print Assumptions TracesGraph.graph_path_join_r.
Print Assumptions TracesGraph.graph_is_included_sound.
Print Assumptions TracesGraph.graph_path_shift.
Print Assumptions TracesGraph.graph_epsilon_path_refl.
Print Assumptions TracesGraph.graph_epsilon_path_sound.
Print Assumptions TracesGraph.graph_epsilon_path_edge.
Print Assumptions TracesGraph.join_path_sound_l.
Print Assumptions TracesGraph.join_path_sound_r.
Print Assumptions TracesGraph.loops_is_included_refl.
Print Assumptions TracesGraph.loops_is_included_sound.
Print Assumptions TracesGraph.loops_join_sound_l.
Print Assumptions TracesGraph.loops_join_sound_r.
Print Assumptions TracesGraph.loops_add_event_sound.
Print Assumptions TracesGraph.loops_add_loop_trans_sound.
Print Assumptions TracesGraph.loops_append_subgraph_sound.
Print Assumptions TracesGraph.trace_accept_graph_sound.
Print Assumptions TracesGraph.trace_accept_loops_sound.
Print Assumptions TracesGraph.trace_accept_state_sound.
(* TracesDomain.v (51 theorems) *)
Print Assumptions TracesDomain.traces_bottom_empty.
Print Assumptions TracesDomain.traces_top_universal.
Print Assumptions TracesDomain.traces_empty_nil.
Print Assumptions TracesDomain.traces_is_included_refl.
Print Assumptions TracesDomain.traces_is_included_bottom.
Print Assumptions TracesDomain.traces_is_included_top.
Print Assumptions TracesDomain.traces_is_included_sound.
Print Assumptions TracesDomain.traces_join_sound_l.
Print Assumptions TracesDomain.traces_join_sound_r.
Print Assumptions TracesDomain.traces_widen_sound_l.
Print Assumptions TracesDomain.traces_widen_sound_r.
Print Assumptions TracesDomain.traces_narrow_sound.
Print Assumptions TracesDomain.traces_narrow_le_l.
Print Assumptions TracesDomain.traces_add_event_sound.
Print Assumptions TracesDomain.traces_add_event_preserves_declared.
Print Assumptions TracesDomain.traces_assign_sound.
Print Assumptions TracesDomain.traces_assume_sound.
Print Assumptions TracesDomain.traces_leave_scope_sound.
Print Assumptions TracesDomain.traces_enter_scope_local_sound.
Print Assumptions TracesDomain.traces_enter_scope_meta_sound.
Print Assumptions TracesDomain.traces_logic_assign_sound.
Print Assumptions TracesDomain.traces_init_var_sound.
Print Assumptions TracesDomain.traces_builtin_sound.
Print Assumptions TracesDomain.traces_spec_sound.
Print Assumptions TracesDomain.traces_start_call_def_sound.
Print Assumptions TracesDomain.traces_start_call_decl_sound.
Print Assumptions TracesDomain.traces_finalize_call_def_sound.
Print Assumptions TracesDomain.traces_finalize_call_decl_sound.
Print Assumptions TracesDomain.traces_enter_loop_sound.
Print Assumptions TracesDomain.traces_incr_loop_counter_sound.
Print Assumptions TracesDomain.traces_leave_loop_sound.
Print Assumptions TracesDomain.traces_relate_empty.
Print Assumptions TracesDomain.traces_filter_sound.
Print Assumptions TracesDomain.traces_reuse_sound.
Print Assumptions TracesDomain.traces_join_preserves_declared.
Print Assumptions TracesDomain.traces_widen_preserves_declared.
Print Assumptions TracesDomain.traces_enter_scope_preserves_declared.
Print Assumptions TracesDomain.traces_start_call_def_preserves_declared.
Print Assumptions TracesDomain.traces_finalize_call_preserves_declared.
Print Assumptions TracesDomain.traces_enter_loop_preserves_declared.
Print Assumptions TracesDomain.traces_incr_loop_counter_preserves_declared.
Print Assumptions TracesDomain.traces_leave_loop_preserves_declared.
Print Assumptions TracesDomain.traces_widen_bounded_sound_l.
Print Assumptions TracesDomain.traces_widen_bounded_sound_r.
Print Assumptions TracesDomain.traces_widen_bounded_depth.
Print Assumptions TracesDomain.traces_start_call_safe_def_sound.
Print Assumptions TracesDomain.traces_start_call_safe_spec_fallback_sound.
Print Assumptions TracesDomain.traces_post_analysis_no_crash.
Print Assumptions TracesDomain.traces_assume_opt_sound.
Print Assumptions TracesDomain.traces_overwrite_join_sound_l.
Print Assumptions TracesDomain.traces_overwrite_join_sound_r.
(* TracesApi.v (12 theorems) *)
Print Assumptions TracesApi.api_accepts_trace_sound.
Print Assumptions TracesApi.api_is_included_sound.
Print Assumptions TracesApi.api_join_sound_l.
Print Assumptions TracesApi.api_join_sound_r.
Print Assumptions TracesApi.api_widen_sound_l.
Print Assumptions TracesApi.api_widen_sound_r.
Print Assumptions TracesApi.api_narrow_sound.
Print Assumptions TracesApi.api_assign_sound.
Print Assumptions TracesApi.api_assume_sound.
Print Assumptions TracesApi.api_enter_loop_sound.
Print Assumptions TracesApi.api_incr_loop_counter_sound.
Print Assumptions TracesApi.api_leave_loop_sound.
(* TracesCompCertBridge.v (30 theorems) *)
Print Assumptions TracesCompCertBridge.exec_stmt_tr_implies_exec_stmt.
Print Assumptions TracesCompCertBridge.exec_sloop_tr_implies_exec_stmt.
Print Assumptions TracesCompCertBridge.eval_funcall_tr_implies_eval_funcall.
Print Assumptions TracesCompCertBridge.exec_stmt_implies_exists_tr.
Print Assumptions TracesCompCertBridge.eval_funcall_implies_exists_tr.
Print Assumptions TracesCompCertBridge.bridge_stmt_weaken.
Print Assumptions TracesCompCertBridge.bridge_stmt_sskip.
Print Assumptions TracesCompCertBridge.bridge_stmt_sbreak.
Print Assumptions TracesCompCertBridge.bridge_stmt_scontinue.
Print Assumptions TracesCompCertBridge.bridge_stmt_sreturn_none.
Print Assumptions TracesCompCertBridge.bridge_stmt_sreturn_some.
Print Assumptions TracesCompCertBridge.bridge_stmt_sset.
Print Assumptions TracesCompCertBridge.bridge_stmt_sassign.
Print Assumptions TracesCompCertBridge.bridge_stmt_sbuiltin.
Print Assumptions TracesCompCertBridge.bridge_stmt_ssequence.
Print Assumptions TracesCompCertBridge.bridge_stmt_sifthenelse_true.
Print Assumptions TracesCompCertBridge.bridge_stmt_sifthenelse_false.
Print Assumptions TracesCompCertBridge.bridge_stmt_sifthenelse_join.
Print Assumptions TracesCompCertBridge.bridge_stmt_sloop_sound.
Print Assumptions TracesCompCertBridge.bridge_sloop_unroll_then_widen_sound.
Print Assumptions TracesCompCertBridge.bridge_sloop_open_loop_cycle_sound.
Print Assumptions TracesCompCertBridge.bridge_eval_funcall_internal_sound.
Print Assumptions TracesCompCertBridge.bridge_scall_internal_sound.
Print Assumptions TracesCompCertBridge.bridge_scall_external_sound.
Print Assumptions TracesCompCertBridge.bridge_eval_funcall_recursive_sound.
Print Assumptions TracesCompCertBridge.bridge_memexec_call_replay_sound.
Print Assumptions TracesCompCertBridge.bridge_memexec_scall_replay_sound.
Print Assumptions TracesCompCertBridge.bridge_example_branch_join_sound.
Print Assumptions TracesCompCertBridge.bridge_example_sloop_arbitrary_iters_sound.
Print Assumptions TracesCompCertBridge.bridge_example_scall_and_memexec_sound.
(* NegativeWitnesses.v (37 theorems) *)
Print Assumptions NegativeWitnesses.refute_traces_base_is_included_drops_branch.
Print Assumptions NegativeWitnesses.fixed_traces_base_is_included_drops_branch_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_is_included_top_false.
Print Assumptions NegativeWitnesses.fixed_traces_is_included_top_false_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_unroll_open_join_corrupts_trace.
Print Assumptions NegativeWitnesses.fixed_traces_unroll_open_join_corrupts_trace_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_join_not_same_origin_crash.
Print Assumptions NegativeWitnesses.fixed_traces_join_not_same_origin_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_unify_loop_rec_divergence.
Print Assumptions NegativeWitnesses.fixed_traces_unify_loop_rec_divergence_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_rec_call_scope_shadowing.
Print Assumptions NegativeWitnesses.fixed_traces_rec_call_scope_shadowing_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_traces_rec_call_scope_shadowing_def_order_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_copy_edges_empty_exit_not_found.
Print Assumptions NegativeWitnesses.fixed_traces_copy_edges_empty_exit_not_found_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_top_loop_ops_crash.
Print Assumptions NegativeWitnesses.refute_traces_top_loop_ops_crash_enter_loop.
Print Assumptions NegativeWitnesses.fixed_traces_top_loop_ops_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_traces_top_loop_ops_crash_enter_loop_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_post_analysis_bottom_top_crash.
Print Assumptions NegativeWitnesses.fixed_traces_post_analysis_bottom_top_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_backward_epsilon_path.
Print Assumptions NegativeWitnesses.fixed_traces_backward_epsilon_path_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_join_openloop_diff_start.
Print Assumptions NegativeWitnesses.fixed_traces_join_openloop_diff_start_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_assume_none_pos.
Print Assumptions NegativeWitnesses.fixed_traces_assume_none_pos_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_overwrite_ignores_by.
Print Assumptions NegativeWitnesses.fixed_traces_overwrite_ignores_by_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_join_call_declared_fatal.
Print Assumptions NegativeWitnesses.fixed_traces_join_call_declared_fatal_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_incr_loop_counter_missing_backedge.
Print Assumptions NegativeWitnesses.fixed_traces_incr_loop_counter_missing_backedge_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_narrow_grows_above_first_arg.
Print Assumptions NegativeWitnesses.fixed_traces_narrow_grows_above_first_arg_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_traces_epsilon_path_msg_conflation.
Print Assumptions NegativeWitnesses.fixed_traces_epsilon_path_msg_conflation_satisfies_spec.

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

Extraction "traces_core_rocq.ml"
  TracesApi.api_node_start
  TracesApi.api_node_dumb
  TracesApi.api_msg_join
  TracesApi.api_msg_enter_loop
  TracesApi.api_msg_leave_loop
  TracesApi.api_msg_start_call
  TracesApi.api_msg_finalize_call
  TracesApi.api_msg_init_var
  TracesApi.api_msg_init_var_type
  TracesApi.api_msg_logic_assign
  TracesApi.api_msg_builtin
  TracesApi.api_msg_spec
  TracesApi.api_ev_assign
  TracesApi.api_ev_assume
  TracesApi.api_ev_enter_scope
  TracesApi.api_ev_leave_scope
  TracesApi.api_ev_call_declared
  TracesApi.api_ev_msg
  TracesApi.api_sk_global
  TracesApi.api_sk_formal
  TracesApi.api_sk_local
  TracesApi.api_sk_result
  TracesApi.api_tr_event
  TracesApi.api_tr_eps
  TracesApi.api_tr_loop
  TracesApi.api_lbase
  TracesApi.api_lopen_loop
  TracesApi.api_lunroll_loop
  TracesApi.api_mk_graph_state
  TracesApi.api_event_eqb
  TracesApi.api_transition_eqb
  TracesApi.api_edge_eqb
  TracesApi.api_loops_eqb
  TracesApi.api_state_eqb
  TracesApi.api_is_bottom
  TracesApi.api_is_top
  TracesApi.api_is_declared_call
  TracesApi.api_state_start
  TracesApi.api_state_loops
  TracesApi.api_state_globals
  TracesApi.api_state_main_formals
  TracesApi.api_loops_current_node
  TracesApi.api_loops_current_graph
  TracesApi.api_graph_empty
  TracesApi.api_graph_singleton
  TracesApi.api_graph_add_edge
  TracesApi.api_graph_join
  TracesApi.api_graph_diff
  TracesApi.api_graph_is_included
  TracesApi.api_graph_succs
  TracesApi.api_graph_is_empty
  TracesApi.api_graph_max_node
  TracesApi.api_graph_shift
  TracesApi.api_graph_epsilon_path
  TracesApi.api_graph_reachable_nodes
  TracesApi.api_graph_prune
  TracesApi.api_join_path
  TracesApi.api_accepts_graph
  TracesApi.api_accepts_loops
  TracesApi.api_accepts_trace
  TracesApi.api_bottom
  TracesApi.api_top
  TracesApi.api_empty
  TracesApi.api_is_included
  TracesApi.api_join
  TracesApi.api_widen
  TracesApi.api_narrow
  TracesApi.api_add_event
  TracesApi.api_assign
  TracesApi.api_assume
  TracesApi.api_enter_scope
  TracesApi.api_leave_scope
  TracesApi.api_logic_assign
  TracesApi.api_init_var
  TracesApi.api_init_var_type
  TracesApi.api_builtin
  TracesApi.api_spec
  TracesApi.api_start_call
  TracesApi.api_finalize_call
  TracesApi.api_enter_loop
  TracesApi.api_incr_loop_counter
  TracesApi.api_leave_loop
  TracesApi.api_bs_bottom
  TracesApi.api_bs_fin
  TracesApi.api_bs_top
  TracesApi.api_relate
  TracesApi.api_filter
  TracesApi.api_reuse
  TracesApi.api_overwrite
  TracesApi.api_graph_epsilon_path_upstream
  TracesApi.api_loops_is_included_upstream
  TracesApi.api_is_included_upstream
  TracesApi.api_loops_join_upstream
  TracesApi.api_join_upstream
  TracesApi.api_widen_upstream
  TracesApi.api_narrow_upstream
  TracesApi.api_incr_loop_counter_upstream
  TracesApi.api_leave_loop_upstream
  TracesApi.api_enter_loop_upstream
  TracesApi.api_reuse_upstream
  TracesApi.api_state_loop_depth
  TracesApi.api_widen_bounded
  TracesApi.api_widen_unify_upstream
  TracesApi.api_start_call_safe
  TracesApi.api_start_call_upstream
  TracesApi.api_post_analysis
  TracesApi.api_post_analysis_upstream
  TracesApi.api_assume_opt
  TracesApi.api_assume_upstream
  TracesApi.api_overwrite_join
  TracesApi.api_overwrite_upstream.
