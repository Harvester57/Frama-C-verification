(* NegativeWitnesses.v: Formal refutation (negated specification) and fixed
   specification-satisfaction theorems for all 10 confirmed live defects
   (GH #72-#81, class=bug) and 7 verified latent/design defects (class=design)
   in Frama-C 34.0~beta Eva Traces domain (traces_domain.ml). Zero CompCert
   parameters; 100% closed under the global context. *)

From Stdlib Require Import Bool List ZArith Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From TracesVerified Require Import TracesTypes TracesGraph TracesDomain.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* Helper concrete witness states, traces, and inversion lemmas               *)
(* -------------------------------------------------------------------------- *)

Definition w_ev_a : trace_event := EvAssign 1 10 1 100.
Definition w_ev_b : trace_event := EvAssign 2 20 1 200.
Definition w_ev_c : trace_event := EvMsg msg_logic_assign.

Definition w_g_a : graph := [(0, TrEvent w_ev_a, 1)].
Definition w_g_b : graph := [(0, TrEvent w_ev_b, 1)].

Definition w_st_a : trace_state :=
  TsGraph (mk_trace_record 0 (LBase 1 w_g_a) 2 false [] []).

Definition w_st_b : trace_state :=
  TsGraph (mk_trace_record 0 (LBase 1 w_g_b) 2 false [] []).

Lemma path_single_event_inv : forall a ev0 b u v tr,
  graph_path [(a, TrEvent ev0, b)] u v tr ->
  (u = v /\ tr = []) \/
  (u = a /\ exists tr', tr = ev0 :: tr' /\ graph_path [(a, TrEvent ev0, b)] b v tr').
Proof.
  intros a ev0 b u v tr Hp.
  inversion Hp; subst.
  - left. split; reflexivity.
  - destruct H as [Heq | []]. inversion Heq; subst.
    right. split; [reflexivity | exists tr0; split; [reflexivity | exact H0]].
  - destruct H as [Heq | []]. inversion Heq.
  - destruct H as [Heq | []]. inversion Heq.
Qed.

(* ========================================================================== *)
(* PART I: 10 CONFIRMED LIVE DEFECTS (GH #72 - #81, class=bug)                *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 1. GH #72 *)
(*
  WITNESS stem=traces_base_is_included_drops_branch class=bug lines=traces_domain.ml:357-358,700-701 diff=traces_base_is_included_drops_branch
*)
(* Upstream Loops.is_included (Base(c1, g1)) (Base(c2, g2)) checks only
   epsilon_path c1 c2 g2 and ignores graph inclusion g1 <= g2, causing
   Traces.join to return c2 and silently drop traces in g1 \ g2. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_base_is_included_drops_branch :
  ~ (forall s1 s2 tr,
       traces_is_included_upstream s1 s2 = true ->
       gamma_trace s1 tr ->
       gamma_trace s2 tr).
Proof.
  intro Hspec.
  assert (Hinc : traces_is_included_upstream w_st_a w_st_b = true) by reflexivity.
  assert (Hga : gamma_trace w_st_a [w_ev_a]).
  { simpl. eapply GP_StepEvent; [left; reflexivity | apply GP_Refl]. }
  pose proof (Hspec w_st_a w_st_b [w_ev_a] Hinc Hga) as Hgb.
  simpl in Hgb.
  apply path_single_event_inv in Hgb as [[? ?] | [_ [tr' [Heq _]]]]; discriminate.
Qed.

Theorem fixed_traces_base_is_included_drops_branch_satisfies_spec :
  forall s1 s2 tr,
    traces_is_included s1 s2 = true ->
    gamma_trace s1 tr ->
    gamma_trace s2 tr.
Proof.
  exact traces_is_included_sound.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. GH #73 *)
(*
  WITNESS stem=traces_is_included_top_false class=bug lines=traces_domain.ml:542,674-681,352-358 diff=traces_is_included_top_false
*)
(* Upstream represents top as Base(Node.dumb=-1, empty) and Traces.is_included
   lacks a top check, so is_included empty top evaluates to false. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_is_included_top_false :
  ~ (forall s, traces_is_included_upstream s traces_top = true).
Proof.
  intro Hspec.
  specialize (Hspec traces_empty).
  compute in Hspec. discriminate.
Qed.

Theorem fixed_traces_is_included_top_false_satisfies_spec :
  forall s, traces_is_included s traces_top = true.
Proof.
  exact traces_is_included_top.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. GH #74 *)
(*
  WITNESS stem=traces_unroll_open_join_corrupts_trace class=bug lines=traces_domain.ml:376-377,504-509 diff=traces_unroll_open_join_corrupts_trace
*)
(* Upstream join_loops (OpenLoop(sid,s,last,c,g,l1)) (UnrollLoop(sid,l2))
   keeps OpenLoop without connecting s to c in g, dropping UnrollLoop traces
   (and forcing them through OpenLoop's current-iteration body). *)
(* -------------------------------------------------------------------------- *)

Definition w_loop_s1 : trace_state :=
  TsGraph (mk_trace_record 0
    (LOpenLoop 7 10 graph_empty 11 [(10, TrEvent w_ev_a, 11)] (LBase 0 graph_empty))
    12 false [] []).

Definition w_unroll_l2 : trace_state :=
  TsGraph (mk_trace_record 0
    (LUnrollLoop 7 (LBase 0 graph_empty))
    5 false [] []).

Theorem refute_traces_unroll_open_join_corrupts_trace :
  ~ (forall s1 s2 tr,
       gamma_trace s2 tr ->
       exists s', traces_join_upstream s1 s2 = Some s' /\ gamma_trace s' tr).
Proof.
  intro Hspec.
  assert (Hg2 : gamma_trace w_unroll_l2 []).
  { simpl. apply GP_Refl. }
  destruct (Hspec w_loop_s1 w_unroll_l2 [] Hg2) as [s' [Hj Hgs']].
  compute in Hj. inversion Hj; subst.
  simpl in Hgs'.
  destruct Hgs' as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
  apply graph_path_empty_inv in Hout as [_ Hout']. subst tr_out.
  apply graph_path_empty_inv in Hlp as [_ Hlp']. subst tr_loop.
  simpl in Heq. subst tr_cur.
  apply path_single_event_inv in Hcur as [[? ?] | [_ [tr' [Heq1 _]]]]; discriminate.
Qed.

Theorem fixed_traces_unroll_open_join_corrupts_trace_satisfies_spec :
  forall s1 s2 tr,
    gamma_trace s2 tr ->
    gamma_trace (traces_join s1 s2) tr.
Proof.
  exact traces_join_sound_r.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. GH #75 *)
(*
  WITNESS stem=traces_join_not_same_origin_crash class=bug lines=traces_domain.ml:541,643,683-687,703,1257-1266 diff=traces_join_not_same_origin_crash
*)
(* Upstream Traces.join crashes with assert false on not_same_origin when
   joining states with distinct origin metadata / ref allocations. *)
(* -------------------------------------------------------------------------- *)

Definition w_diff_globals : trace_state :=
  TsGraph (mk_trace_record 0 (LBase 2 [(0, TrEvent w_ev_b, 2)]) 3 false [99] []).

Theorem refute_traces_join_not_same_origin_crash :
  ~ (forall s1 s2, exists s', traces_join_upstream s1 s2 = Some s').
Proof.
  intro Hspec.
  destruct (Hspec w_st_a w_diff_globals) as [s' Hj].
  compute in Hj. discriminate.
Qed.

Theorem fixed_traces_join_not_same_origin_crash_satisfies_spec :
  forall s1 s2 tr,
    gamma_trace s1 tr ->
    gamma_trace (traces_join s1 s2) tr.
Proof.
  exact traces_join_sound_l.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. GH #76 *)
(*
  WITNESS stem=traces_unify_loop_rec_divergence class=bug lines=traces_domain.ml:757-768,1223-1229,1243-1249 diff=traces_unify_loop_rec_divergence
*)
(* Under -eva-traces-unify-loop + recursion, loop bodies embed TrLoop into
   last_{k+1} without bound while widen never widens last, diverging forever. *)
(* -------------------------------------------------------------------------- *)

Lemma transition_loop_depth_loop : forall sid s g,
  transition_loop_depth (TrLoop sid s g) = S (graph_loop_depth g).
Proof.
  intros sid s g. simpl. f_equal.
Qed.

Fixpoint nest_loop_graph (k : nat) : graph :=
  match k with
  | O => []
  | S k' => [(10, TrLoop 7 10 (nest_loop_graph k'), 11)]
  end.

Lemma nest_loop_graph_depth : forall k, graph_loop_depth (nest_loop_graph k) = k.
Proof.
  induction k as [|k' IH]; [reflexivity|].
  change (Nat.max (transition_loop_depth (TrLoop 7 10 (nest_loop_graph k'))) 0%nat = S k').
  rewrite transition_loop_depth_loop, IH. lia.
Qed.

Definition nest_loop_state (k : nat) : trace_state :=
  TsGraph (mk_trace_record 0
    (LOpenLoop 7 10 (nest_loop_graph k) 10 graph_empty (LBase 0 graph_empty))
    12 false [] []).

Lemma graph_loop_depth_In_le : forall u tr v g,
  In (u, tr, v) g ->
  (transition_loop_depth tr <= graph_loop_depth g)%nat.
Proof.
  intros u tr v g. induction g as [|[[u' tr'] v'] rest IH]; simpl; intro Hin.
  - contradiction.
  - destruct Hin as [Heq | Hrest].
    + inversion Heq; subst. lia.
    + specialize (IH Hrest). lia.
Qed.

Lemma graph_loop_depth_add_edge : forall u tr v g,
  graph_loop_depth (graph_add_edge u tr v g) =
  Nat.max (transition_loop_depth tr) (graph_loop_depth g).
Proof.
  intros u tr v g. unfold graph_add_edge.
  destruct (edge_mem (u, tr, v) g) eqn:Hm.
  - apply edge_mem_In in Hm. apply graph_loop_depth_In_le in Hm. lia.
  - reflexivity.
Qed.

Theorem refute_traces_unify_loop_rec_divergence :
  ~ (exists max_d : nat,
       forall s1 s2,
         (state_loop_depth (traces_widen_unify_upstream 7 s1 s2) <= max_d)%nat).
Proof.
  intros [max_d Hbd].
  specialize (Hbd traces_empty (nest_loop_state max_d)).
  unfold traces_widen_unify_upstream, nest_loop_state, state_loop_depth in Hbd.
  cbn [tr_current loops_loop_depth Z.eqb Pos.eqb] in Hbd.
  rewrite graph_loop_depth_add_edge, transition_loop_depth_loop, nest_loop_graph_depth in Hbd.
  lia.
Qed.

Theorem fixed_traces_unify_loop_rec_divergence_satisfies_spec :
  forall max_d m sid s1 s2,
    (state_loop_depth (traces_widen_bounded max_d m sid s1 s2) <= max_d)%nat.
Proof.
  exact traces_widen_bounded_depth.
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. GH #77 *)
(*
  WITNESS stem=traces_rec_call_scope_shadowing class=bug lines=traces_domain.ml:1140-1154,951-965 diff=traces_rec_call_scope_shadowing
*)
(* Upstream start_call ignores recursive depth-limit spec fallback (treating
   it as a defined call) and emits EnterScope before Assign, shadowing caller
   formals on recursive calls. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_rec_call_scope_shadowing :
  ~ (forall kf ki args ret s tr,
       is_declared_call s = false ->
       gamma_trace s tr ->
       gamma_trace (traces_start_call_upstream true kf ki args ret true s)
         (tr ++ start_call_decl_events kf args ret)).
Proof.
  intro Hspec.
  specialize (Hspec 42 9 [(1, 1, 1)] None traces_empty [] eq_refl traces_empty_nil).
  compute in Hspec.
  inversion Hspec; subst;
    match goal with
    | Hin : In _ _ |- _ =>
        repeat destruct Hin as [Heq | Hin]; try discriminate; try contradiction
    end.
Qed.

Theorem fixed_traces_rec_call_scope_shadowing_satisfies_spec :
  forall is_def kf ki args ret s tr,
    is_declared_call s = false ->
    gamma_trace s tr ->
    gamma_trace (traces_start_call_safe is_def kf ki args ret true s)
      (tr ++ start_call_decl_events kf args ret).
Proof.
  exact traces_start_call_safe_spec_fallback_sound.
Qed.

Theorem fixed_traces_rec_call_scope_shadowing_def_order_satisfies_spec :
  forall kf ki args ret s tr,
    is_declared_call s = false ->
    gamma_trace s tr ->
    gamma_trace (traces_start_call_safe true kf ki args ret false s)
      (tr ++ start_call_safe_def_events ki kf args).
Proof.
  exact traces_start_call_safe_def_sound.
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. GH #78 *)
(*
  WITNESS stem=traces_copy_edges_empty_exit_not_found class=bug lines=traces_domain.ml:646-672,1253 diff=traces_copy_edges_empty_exit_not_found
*)
(* Upstream copy_edges never binds the loop start node [s] in [cache], so
   leaving an OpenLoop whose current node equals [s] raises Not_found. *)
(* -------------------------------------------------------------------------- *)

Definition w_empty_open_loop : trace_state :=
  TsGraph (mk_trace_record 0
    (LOpenLoop 7 10 graph_empty 10 graph_empty (LBase 0 graph_empty))
    11 false [] []).

Theorem refute_traces_copy_edges_empty_exit_not_found :
  ~ (forall sid s,
       s <> TsBottom ->
       exists s', traces_leave_loop_upstream sid s = Some s').
Proof.
  intro Hspec.
  assert (Hnb : w_empty_open_loop <> TsBottom) by discriminate.
  destruct (Hspec 7 w_empty_open_loop Hnb) as [s' Hres].
  compute in Hres. discriminate.
Qed.

Theorem fixed_traces_copy_edges_empty_exit_not_found_satisfies_spec :
  forall sid s tr,
    is_declared_call s = false ->
    gamma_trace s tr ->
    gamma_trace (traces_leave_loop sid s) (tr ++ [EvMsg msg_leave_loop]).
Proof.
  exact traces_leave_loop_sound.
Qed.

(* -------------------------------------------------------------------------- *)
(* 8. GH #79 *)
(*
  WITNESS stem=traces_top_loop_ops_crash class=bug lines=traces_domain.ml:757-768,1210-1255 diff=traces_top_loop_ops_crash
*)
(* Upstream enter_loop corrupts Top, and incr_loop_counter / leave_loop /
   widen crash (Assert_failure) on Top, Base, or mismatched loop stmt. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_top_loop_ops_crash :
  ~ (forall m sid s1 s2 tr,
       gamma_trace s1 tr ->
       exists s', traces_widen_upstream m sid s1 s2 = Some s' /\ gamma_trace s' tr).
Proof.
  intro Hspec.
  destruct (Hspec true 7 traces_empty traces_top [] traces_empty_nil) as [s' [Hw _]].
  compute in Hw. discriminate.
Qed.

Theorem refute_traces_top_loop_ops_crash_enter_loop :
  ~ (forall m sid tr,
       gamma_trace (traces_enter_loop_upstream m sid traces_top) tr).
Proof.
  intro Hspec.
  specialize (Hspec true 7 []).
  simpl in Hspec.
  apply graph_path_empty_inv in Hspec as [Heq _].
  discriminate.
Qed.

Theorem fixed_traces_top_loop_ops_crash_satisfies_spec :
  forall m sid s1 s2 tr,
    gamma_trace s1 tr ->
    gamma_trace (traces_widen m sid s1 s2) tr.
Proof.
  exact traces_widen_sound_l.
Qed.

Theorem fixed_traces_top_loop_ops_crash_enter_loop_satisfies_spec :
  forall m sid tr,
    gamma_trace (traces_enter_loop m sid traces_top) tr.
Proof.
  intros m sid tr. simpl. exact I.
Qed.

(* -------------------------------------------------------------------------- *)
(* 9. GH #80 *)
(*
  WITNESS stem=traces_post_analysis_bottom_top_crash class=bug lines=traces_domain.ml:1288-1299 diff=traces_post_analysis_bottom_top_crash
*)
(* Upstream post_analysis aborts with Self.failure (exit 4) when exporting
   DOT or project on Bottom, Top, or open loops. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_post_analysis_bottom_top_crash :
  ~ (forall want s, traces_post_analysis_upstream want s <> PaFatalCrash).
Proof.
  intro Hspec.
  apply (Hspec true traces_bottom). reflexivity.
Qed.

Theorem fixed_traces_post_analysis_bottom_top_crash_satisfies_spec :
  forall want s, traces_post_analysis want s <> PaFatalCrash.
Proof.
  exact traces_post_analysis_no_crash.
Qed.

(* -------------------------------------------------------------------------- *)
(* 10. GH #81 *)
(*
  WITNESS stem=traces_backward_epsilon_path class=bug lines=traces_domain.ml:278-290,646-672 diff=traces_backward_epsilon_path
*)
(* Upstream Graph.epsilon_path guards recursion with u <= v, returning false
   even on direct 1-hop join edges u -> v with u > v created by copy_edges. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_backward_epsilon_path :
  ~ (forall u v g,
       In (u, TrEps, v) g ->
       graph_epsilon_path_upstream u v g = true).
Proof.
  intro Hspec.
  assert (Hin : In (83, TrEps, 80) [(83, TrEps, 80)]) by (left; reflexivity).
  specialize (Hspec 83 80 [(83, TrEps, 80)] Hin).
  compute in Hspec. discriminate.
Qed.

Theorem fixed_traces_backward_epsilon_path_satisfies_spec :
  forall u v g,
    In (u, TrEps, v) g ->
    graph_epsilon_path u v g = true.
Proof.
  exact graph_epsilon_path_edge.
Qed.

(* ========================================================================== *)
(* PART II: VERIFIED LATENT / DESIGN DEFECTS (class=design, diff=none)        *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 11. *)
(*
  WITNESS stem=traces_join_openloop_diff_start class=design lines=traces_domain.ml:484-489 diff=none
*)
(* Upstream join_loops on two OpenLoops with s1 <> s2 arbitrarily keeps s1
   and discards (s2, last2, c2, g2), violating join upper-bound soundness. *)
(* -------------------------------------------------------------------------- *)

Definition w_loop_s2 : trace_state :=
  TsGraph (mk_trace_record 0
    (LOpenLoop 7 20 graph_empty 21 [(20, TrEvent w_ev_b, 21)] (LBase 0 graph_empty))
    22 false [] []).

Theorem refute_traces_join_openloop_diff_start :
  ~ (forall s1 s2 tr,
       gamma_trace s2 tr ->
       exists s', traces_join_upstream s1 s2 = Some s' /\ gamma_trace s' tr).
Proof.
  intro Hspec.
  assert (Hg2 : gamma_trace w_loop_s2 [w_ev_b]).
  { simpl. exists [], [], [w_ev_b]. repeat split.
    - apply GP_Refl.
    - apply GP_Refl.
    - eapply GP_StepEvent; [left; reflexivity | apply GP_Refl]. }
  destruct (Hspec w_loop_s1 w_loop_s2 [w_ev_b] Hg2) as [s' [Hj Hgs']].
  compute in Hj. inversion Hj; subst.
  simpl in Hgs'.
  destruct Hgs' as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
  apply graph_path_empty_inv in Hout as [_ Hout']. subst tr_out.
  apply graph_path_empty_inv in Hlp as [_ Hlp']. subst tr_loop.
  simpl in Heq. subst tr_cur.
  apply path_single_event_inv in Hcur as [[? ?] | [_ [tr' [Heq1 _]]]]; discriminate.
Qed.

Theorem fixed_traces_join_openloop_diff_start_satisfies_spec :
  forall s1 s2 tr,
    gamma_trace s2 tr ->
    gamma_trace (traces_join s1 s2) tr.
Proof.
  exact traces_join_sound_r.
Qed.

(* -------------------------------------------------------------------------- *)
(* 12. *)
(*
  WITNESS stem=traces_assume_none_pos class=design lines=traces_domain.ml:1137 diff=none
*)
(* Upstream assume calls Position.stmt pos |> Option.get, crashing when pos
   has no statement (None). *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_assume_none_pos :
  ~ (forall osid e pos s, exists s', traces_assume_upstream osid e pos s = Some s').
Proof.
  intro Hspec.
  destruct (Hspec None 1 true traces_empty) as [s' Hres].
  compute in Hres. discriminate.
Qed.

Theorem fixed_traces_assume_none_pos_satisfies_spec :
  forall osid e pos s tr,
    is_declared_call s = false ->
    gamma_trace s tr ->
    gamma_trace (traces_assume_opt osid e pos s)
      (tr ++ [EvAssume (match osid with Some sid => sid | None => -1 end) e pos]).
Proof.
  exact traces_assume_opt_sound.
Qed.

(* -------------------------------------------------------------------------- *)
(* 13. *)
(*
  WITNESS stem=traces_overwrite_ignores_by class=design lines=traces_domain.ml:1271 diff=none
*)
(* Upstream overwrite _ ~on:state ~by:_ = state ignores interference traces
   in [by]. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_overwrite_ignores_by :
  ~ (forall bases on_s by_s tr,
       gamma_trace by_s tr ->
       gamma_trace (traces_overwrite_upstream bases on_s by_s) tr).
Proof.
  intro Hspec.
  assert (Hgb : gamma_trace w_st_b [w_ev_b]).
  { simpl. eapply GP_StepEvent; [left; reflexivity | apply GP_Refl]. }
  pose proof (Hspec (CvalTypes.BSFin []) w_st_a w_st_b [w_ev_b] Hgb) as Hga.
  simpl in Hga.
  apply path_single_event_inv in Hga as [[? ?] | [_ [tr' [Heq _]]]]; discriminate.
Qed.

Theorem fixed_traces_overwrite_ignores_by_satisfies_spec :
  forall bases on_s by_s tr,
    gamma_trace by_s tr ->
    gamma_trace (traces_overwrite_join bases on_s by_s) tr.
Proof.
  exact traces_overwrite_join_sound_r.
Qed.

(* -------------------------------------------------------------------------- *)
(* 14. *)
(*
  WITNESS stem=traces_join_call_declared_fatal class=design lines=traces_domain.ml:692-695 diff=none
*)
(* Upstream Traces.join aborts with Self.fatal when call_declared_function
   differs between the two joined states. *)
(* -------------------------------------------------------------------------- *)

Definition w_decl_true : trace_state :=
  TsGraph (mk_trace_record 0 (LBase 0 graph_empty) 1 true [] []).

Theorem refute_traces_join_call_declared_fatal :
  ~ (forall s1 s2, exists s', traces_join_upstream s1 s2 = Some s').
Proof.
  intro Hspec.
  destruct (Hspec traces_empty w_decl_true) as [s' Hj].
  compute in Hj. discriminate.
Qed.

Theorem fixed_traces_join_call_declared_fatal_satisfies_spec :
  forall s1 s2 tr,
    gamma_trace s1 tr ->
    gamma_trace (traces_join s1 s2) tr.
Proof.
  exact traces_join_sound_l.
Qed.

(* -------------------------------------------------------------------------- *)
(* 15. *)
(*
  WITNESS stem=traces_incr_loop_counter_missing_backedge class=design lines=traces_domain.ml:1217-1234 diff=none
*)
(* Upstream incr_loop_counter merges g into last without adding a back-edge
   from current node c to loop start s, failing to close iteration cycles. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_incr_loop_counter_missing_backedge :
  ~ (forall s tr,
       gamma_trace s tr ->
       exists s', traces_incr_loop_counter_upstream s = Some s' /\ gamma_trace s' tr).
Proof.
  intro Hspec.
  assert (Hg : gamma_trace w_loop_s1 [w_ev_a]).
  { simpl. exists [], [], [w_ev_a]. repeat split.
    - apply GP_Refl.
    - apply GP_Refl.
    - eapply GP_StepEvent; [left; reflexivity | apply GP_Refl]. }
  destruct (Hspec w_loop_s1 [w_ev_a] Hg) as [s' [Hi Hgs']].
  compute in Hi. inversion Hi; subst.
  simpl in Hgs'.
  destruct Hgs' as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
  apply graph_path_empty_inv in Hout as [_ Hout']. subst tr_out.
  apply graph_path_empty_inv in Hcur as [_ Hcur']. subst tr_cur.
  rewrite app_nil_r in Heq. simpl in Heq. subst tr_loop.
  apply path_single_event_inv in Hlp as [[? ?] | [_ [tr' [Heq1 Hnext]]]]; [discriminate|].
  inversion Heq1; subst tr'.
  apply path_single_event_inv in Hnext as [[? ?] | [? _]]; discriminate.
Qed.

Theorem fixed_traces_incr_loop_counter_missing_backedge_satisfies_spec :
  forall sid s tr,
    gamma_trace s tr ->
    gamma_trace (traces_incr_loop_counter sid s) tr.
Proof.
  exact traces_incr_loop_counter_sound.
Qed.

(* -------------------------------------------------------------------------- *)
(* 16. *)
(*
  WITNESS stem=traces_narrow_grows_above_first_arg class=design lines=traces_domain.ml:770 diff=none
*)
(* Upstream narrow _c1 c2 = c2 ignores c1 and can return a state strictly
   larger than c1, breaking descending chain soundness. *)
(* -------------------------------------------------------------------------- *)

Theorem refute_traces_narrow_grows_above_first_arg :
  ~ (forall s1 s2,
       traces_is_included (traces_narrow_upstream s1 s2) s1 = true).
Proof.
  intro Hspec.
  specialize (Hspec traces_empty traces_top).
  compute in Hspec. discriminate.
Qed.

Theorem fixed_traces_narrow_grows_above_first_arg_satisfies_spec :
  forall s1 s2,
    traces_is_included (traces_narrow s1 s2) s1 = true.
Proof.
  exact traces_narrow_le_l.
Qed.

(* -------------------------------------------------------------------------- *)
(* 17. *)
(*
  WITNESS stem=traces_epsilon_path_msg_conflation class=design lines=traces_domain.ml:286 diff=none
*)
(* Upstream Graph.epsilon_path treats all observable Msg transitions
   (start_call, finalize_call, logic_assign, init_var) as silent epsilon
   steps. *)
(* -------------------------------------------------------------------------- *)

Definition w_g_msg : graph := [(0, TrEvent w_ev_c, 1)].

Theorem refute_traces_epsilon_path_msg_conflation :
  ~ (forall u v g,
       graph_epsilon_path_upstream u v g = true ->
       graph_path g u v []).
Proof.
  intro Hspec.
  assert (He : graph_epsilon_path_upstream 0 1 w_g_msg = true) by reflexivity.
  pose proof (Hspec 0 1 w_g_msg He) as Hp.
  apply path_single_event_inv in Hp as [[? ?] | [_ [tr' [Heq1 _]]]]; discriminate.
Qed.

Theorem fixed_traces_epsilon_path_msg_conflation_satisfies_spec :
  forall u v g,
    graph_epsilon_path u v g = true ->
    graph_path g u v [].
Proof.
  exact graph_epsilon_path_sound.
Qed.
