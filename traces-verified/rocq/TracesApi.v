(* TracesApi.v: Clean OCaml-extractable API entrypoints for the verified
   Frama-C 34.0~beta Eva Traces abstract domain (Traces_core_rocq). *)

From Stdlib Require Import Bool List ZArith.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From TracesVerified Require Import TracesTypes TracesGraph TracesDomain.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Constants and constructors                                              *)
(* -------------------------------------------------------------------------- *)

Definition api_node_start : node := node_start.
Definition api_node_dumb : node := node_dumb.

Definition api_msg_join : Z := msg_join.
Definition api_msg_enter_loop : Z := msg_enter_loop.
Definition api_msg_leave_loop : Z := msg_leave_loop.
Definition api_msg_start_call : Z := msg_start_call.
Definition api_msg_finalize_call : Z := msg_finalize_call.
Definition api_msg_init_var : Z := msg_init_var.
Definition api_msg_init_var_type : Z := msg_init_var_type.
Definition api_msg_logic_assign : Z := msg_logic_assign.
Definition api_msg_builtin : Z := msg_builtin.
Definition api_msg_spec : Z := msg_spec.

Definition api_ev_assign (ki lv ty e : Z) : trace_event :=
  EvAssign ki lv ty e.
Definition api_ev_assume (sid e : Z) (pos : bool) : trace_event :=
  EvAssume sid e pos.
Definition api_ev_enter_scope (kf : Z) (vars : list Z) : trace_event :=
  EvEnterScope kf vars.
Definition api_ev_leave_scope (kf : Z) (vars : list Z) : trace_event :=
  EvLeaveScope kf vars.
Definition api_ev_call_declared (kf : Z) (args : list Z) (ret : option Z) : trace_event :=
  EvCallDeclared kf args ret.
Definition api_ev_msg (m : Z) : trace_event :=
  EvMsg m.

Definition api_sk_global : scope_kind := SkGlobal.
Definition api_sk_formal (kf : Z) (is_main : bool) : scope_kind := SkFormal kf is_main.
Definition api_sk_local (kf : Z) : scope_kind := SkLocal kf.
Definition api_sk_result (kf : Z) : scope_kind := SkResult kf.

Definition api_tr_event (ev : trace_event) : transition := TrEvent ev.
Definition api_tr_eps : transition := TrEps.
Definition api_tr_loop (sid : Z) (s : node) (body : graph) : transition := TrLoop sid s body.

Definition api_lbase (c : node) (g : graph) : loops := LBase c g.
Definition api_lopen_loop (sid : Z) (s : node) (last : graph)
  (c : node) (g : graph) (outer : loops) : loops :=
  LOpenLoop sid s last c g outer.
Definition api_lunroll_loop (sid : Z) (outer : loops) : loops :=
  LUnrollLoop sid outer.

Definition api_mk_graph_state (start : node) (ls : loops) (nxt : node)
  (call_decl : bool) (globs formals : list Z) : trace_state :=
  TsGraph (mk_trace_record start ls nxt call_decl globs formals).

(* -------------------------------------------------------------------------- *)
(* 2. Decidable equality and state inspection                                 *)
(* -------------------------------------------------------------------------- *)

Definition api_event_eqb : trace_event -> trace_event -> bool := trace_event_eqb.
Definition api_transition_eqb : transition -> transition -> bool := transition_eqb.
Definition api_edge_eqb : graph_edge -> graph_edge -> bool := edge_eqb.
Definition api_loops_eqb : loops -> loops -> bool := loops_eqb.
Definition api_state_eqb : trace_state -> trace_state -> bool := trace_state_eqb.

Definition api_is_bottom (s : trace_state) : bool :=
  match s with TsBottom => true | _ => false end.

Definition api_is_top (s : trace_state) : bool :=
  match s with TsTop => true | _ => false end.

Definition api_is_declared_call : trace_state -> bool := is_declared_call.

Definition api_state_start (s : trace_state) : option node :=
  match s with TsGraph r => Some (tr_start r) | _ => None end.

Definition api_state_loops (s : trace_state) : option loops :=
  match s with TsGraph r => Some (tr_current r) | _ => None end.

Definition api_state_globals (s : trace_state) : list Z :=
  match s with TsGraph r => tr_globals r | _ => [] end.

Definition api_state_main_formals (s : trace_state) : list Z :=
  match s with TsGraph r => tr_main_formals r | _ => [] end.

Definition api_loops_current_node (ls : loops) : node := fst (loops_get_current ls).
Definition api_loops_current_graph (ls : loops) : graph := snd (loops_get_current ls).

(* -------------------------------------------------------------------------- *)
(* 3. Graph operations and executable trace acceptance                        *)
(* -------------------------------------------------------------------------- *)

Definition api_graph_empty : graph := graph_empty.
Definition api_graph_singleton : node -> transition -> node -> graph := graph_singleton.
Definition api_graph_add_edge : node -> transition -> node -> graph -> graph := graph_add_edge.
Definition api_graph_join : graph -> graph -> graph := graph_join.
Definition api_graph_diff : graph -> graph -> graph := graph_diff.
Definition api_graph_is_included : graph -> graph -> bool := graph_is_included.
Definition api_graph_succs : node -> graph -> list graph_edge := graph_succs.
Definition api_graph_is_empty : graph -> bool := graph_is_empty.
Definition api_graph_max_node : graph -> node := graph_max_node.
Definition api_graph_shift : Z -> graph -> graph := graph_shift.
Definition api_graph_epsilon_path : node -> node -> graph -> bool := graph_epsilon_path.
Definition api_graph_reachable_nodes : node -> graph -> list node := graph_reachable_nodes.
Definition api_graph_prune : node -> graph -> graph := graph_prune.
Definition api_join_path : node -> graph -> node -> node -> node * graph * node := join_path.

Definition api_accepts_graph : nat -> graph -> node -> node -> concrete_trace -> bool :=
  trace_accept_graph.
Definition api_accepts_loops : nat -> node -> loops -> concrete_trace -> bool :=
  trace_accept_loops.
Definition api_accepts_trace : nat -> trace_state -> concrete_trace -> bool :=
  trace_accept_state.

(* -------------------------------------------------------------------------- *)
(* 4. Verified lattice and Eva domain transfer functions                      *)
(* -------------------------------------------------------------------------- *)

Definition api_bottom : trace_state := traces_bottom.
Definition api_top : trace_state := traces_top.
Definition api_empty : trace_state := traces_empty.

Definition api_is_included : trace_state -> trace_state -> bool := traces_is_included.
Definition api_join : trace_state -> trace_state -> trace_state := traces_join.
Definition api_widen : bool -> Z -> trace_state -> trace_state -> trace_state := traces_widen.
Definition api_narrow : trace_state -> trace_state -> trace_state := traces_narrow.

Definition api_add_event : trace_event -> trace_state -> trace_state := traces_add_event.
Definition api_assign : Z -> Z -> Z -> Z -> trace_state -> trace_state := traces_assign.
Definition api_assume : Z -> Z -> bool -> trace_state -> trace_state := traces_assume.
Definition api_enter_scope : scope_kind -> list Z -> trace_state -> trace_state :=
  traces_enter_scope.
Definition api_leave_scope : Z -> list Z -> trace_state -> trace_state := traces_leave_scope.
Definition api_logic_assign : trace_state -> trace_state := traces_logic_assign.
Definition api_init_var : trace_state -> trace_state := traces_init_var.
Definition api_init_var_type : trace_state -> trace_state := traces_init_var_type.
Definition api_builtin : trace_state -> trace_state := traces_builtin.
Definition api_spec : trace_state -> trace_state := traces_spec.

Definition api_start_call :
  bool -> Z -> Z -> list call_arg -> option Z -> bool -> trace_state -> trace_state :=
  traces_start_call.
Definition api_finalize_call :
  Z -> bool -> trace_state -> trace_state -> trace_state :=
  traces_finalize_call.

Definition api_enter_loop : bool -> Z -> trace_state -> trace_state := traces_enter_loop.
Definition api_incr_loop_counter : Z -> trace_state -> trace_state :=
  traces_incr_loop_counter.
Definition api_leave_loop : Z -> trace_state -> trace_state := traces_leave_loop.

Definition api_bs_bottom : ModelTypes.base_set := CvalTypes.BSFin [].
Definition api_bs_fin (bs : list Z) : ModelTypes.base_set := CvalTypes.BSFin bs.
Definition api_bs_top : ModelTypes.base_set := CvalTypes.BSTop.

Definition api_relate : ModelTypes.base_set -> trace_state -> ModelTypes.base_set :=
  traces_relate.
Definition api_filter : ModelTypes.base_set -> trace_state -> trace_state :=
  traces_filter.
Definition api_reuse : ModelTypes.base_set -> trace_state -> trace_state -> trace_state :=
  traces_reuse.
Definition api_overwrite : ModelTypes.base_set -> trace_state -> trace_state -> trace_state :=
  traces_overwrite.

(* -------------------------------------------------------------------------- *)
(* 5. Faithful _upstream defect models for differential testing               *)
(* -------------------------------------------------------------------------- *)

Definition api_graph_epsilon_path_upstream : node -> node -> graph -> bool :=
  graph_epsilon_path_upstream.
Definition api_loops_is_included_upstream : loops -> loops -> bool :=
  loops_is_included_upstream.
Definition api_is_included_upstream : trace_state -> trace_state -> bool :=
  traces_is_included_upstream.
Definition api_loops_join_upstream : node -> loops -> loops -> option (loops * node) :=
  loops_join_upstream.
Definition api_join_upstream : trace_state -> trace_state -> option trace_state :=
  traces_join_upstream.
Definition api_widen_upstream : bool -> Z -> trace_state -> trace_state -> option trace_state :=
  traces_widen_upstream.
Definition api_narrow_upstream : trace_state -> trace_state -> trace_state :=
  traces_narrow_upstream.
Definition api_incr_loop_counter_upstream : trace_state -> option trace_state :=
  traces_incr_loop_counter_upstream.
Definition api_leave_loop_upstream : Z -> trace_state -> option trace_state :=
  traces_leave_loop_upstream.
Definition api_enter_loop_upstream : bool -> Z -> trace_state -> trace_state :=
  traces_enter_loop_upstream.
Definition api_reuse_upstream :
  ModelTypes.base_set -> trace_state -> trace_state -> trace_state :=
  traces_reuse_upstream.

Definition api_state_loop_depth : trace_state -> nat := state_loop_depth.
Definition api_widen_bounded :
  nat -> bool -> Z -> trace_state -> trace_state -> trace_state :=
  traces_widen_bounded.
Definition api_widen_unify_upstream : Z -> trace_state -> trace_state -> trace_state :=
  traces_widen_unify_upstream.
Definition api_start_call_safe :
  bool -> Z -> Z -> list call_arg -> option Z -> bool -> trace_state -> trace_state :=
  traces_start_call_safe.
Definition api_start_call_upstream :
  bool -> Z -> Z -> list call_arg -> option Z -> bool -> trace_state -> trace_state :=
  traces_start_call_upstream.
Definition api_post_analysis : bool -> trace_state -> post_analysis_result :=
  traces_post_analysis.
Definition api_post_analysis_upstream : bool -> trace_state -> post_analysis_result :=
  traces_post_analysis_upstream.
Definition api_assume_opt : option Z -> Z -> bool -> trace_state -> trace_state :=
  traces_assume_opt.
Definition api_assume_upstream : option Z -> Z -> bool -> trace_state -> option trace_state :=
  traces_assume_upstream.
Definition api_overwrite_join :
  ModelTypes.base_set -> trace_state -> trace_state -> trace_state :=
  traces_overwrite_join.
Definition api_overwrite_upstream :
  ModelTypes.base_set -> trace_state -> trace_state -> trace_state :=
  traces_overwrite_upstream.

(* -------------------------------------------------------------------------- *)
(* 6. API-level soundness wrapper theorems                                    *)
(* -------------------------------------------------------------------------- *)

Theorem api_accepts_trace_sound : forall fuel s tr,
  api_accepts_trace fuel s tr = true ->
  gamma_trace s tr.
Proof.
  exact trace_accept_state_sound.
Qed.

Theorem api_is_included_sound : forall s1 s2 tr,
  api_is_included s1 s2 = true ->
  gamma_trace s1 tr ->
  gamma_trace s2 tr.
Proof.
  exact traces_is_included_sound.
Qed.

Theorem api_join_sound_l : forall s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace (api_join s1 s2) tr.
Proof.
  exact traces_join_sound_l.
Qed.

Theorem api_join_sound_r : forall s1 s2 tr,
  gamma_trace s2 tr ->
  gamma_trace (api_join s1 s2) tr.
Proof.
  exact traces_join_sound_r.
Qed.

Theorem api_widen_sound_l : forall m sid s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace (api_widen m sid s1 s2) tr.
Proof.
  exact traces_widen_sound_l.
Qed.

Theorem api_widen_sound_r : forall m sid s1 s2 tr,
  gamma_trace s2 tr ->
  gamma_trace (api_widen m sid s1 s2) tr.
Proof.
  exact traces_widen_sound_r.
Qed.

Theorem api_narrow_sound : forall s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace s2 tr ->
  gamma_trace (api_narrow s1 s2) tr.
Proof.
  exact traces_narrow_sound.
Qed.

Theorem api_assign_sound : forall ki lv ty e s tr,
  api_is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (api_assign ki lv ty e s) (tr ++ [EvAssign ki lv ty e]).
Proof.
  exact traces_assign_sound.
Qed.

Theorem api_assume_sound : forall sid e pos s tr,
  api_is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (api_assume sid e pos s) (tr ++ [EvAssume sid e pos]).
Proof.
  exact traces_assume_sound.
Qed.

Theorem api_enter_loop_sound : forall m sid s tr,
  api_is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (api_enter_loop m sid s) (tr ++ [EvMsg msg_enter_loop]).
Proof.
  exact traces_enter_loop_sound.
Qed.

Theorem api_incr_loop_counter_sound : forall sid s tr,
  gamma_trace s tr ->
  gamma_trace (api_incr_loop_counter sid s) tr.
Proof.
  exact traces_incr_loop_counter_sound.
Qed.

Theorem api_leave_loop_sound : forall sid s tr,
  api_is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (api_leave_loop sid s) (tr ++ [EvMsg msg_leave_loop]).
Proof.
  exact traces_leave_loop_sound.
Qed.
