From Stdlib Require Import ZArith Lia Bool List Arith.
From GaugesVerified Require Import GaugesTypes GaugesCexp.
From GaugesTermVerified Require Import TermTypes TermWTO.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Non-dependent OCaml-facing API facade and top-level soundness wrappers    *)
(** for GaugesTerm_core. Every [api_term_*] entry point is designed for       *)
(** clean Zarith extraction with zero [Obj.magic], zero [assert false], and   *)
(** 100% live consumption by [verified_termination.ml].                       *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Non-dependent API definitions                                          *)
(** ------------------------------------------------------------------------- *)

Definition api_term_extract_iter_bound (ii : iter_info) : option Z :=
  extract_iter_upper_bound ii.

Definition api_term_extract_loop_bound (l : loop_id) (gs : gstate_ext) : option Z :=
  extract_loop_bound l gs.

Definition api_term_merge_bound (b1 b2 : option Z) : option Z :=
  merge_observed_bound b1 b2.

Definition api_term_classify_loop
    (is_rec_or_partial head_reachable all_exits_unreachable overflow_tainted : bool)
    (bound : option Z) (fallback : unknown_reason) : term_verdict :=
  classify_loop_verdict
    is_rec_or_partial head_reachable all_exits_unreachable overflow_tainted
    bound fallback.

Definition api_term_join_verdict (v1 v2 : term_verdict) : term_verdict :=
  tv_join v1 v2.

Definition api_term_verdict_is_terminates (v : term_verdict) : bool :=
  tv_is_terminates v.

Definition api_term_verdict_bound (v : term_verdict) : option Z :=
  tv_bound_opt v.

Definition api_term_wto_heads (p : wto_partition) : list loop_id :=
  wto_heads p.

Definition api_term_wto_is_well_formed (p : wto_partition) : bool :=
  wto_is_well_formed p.

Definition api_term_cg_is_acyclic (g : cg_graph) : bool :=
  cg_is_acyclic g.

Definition api_term_cg_recursive_nodes (g : cg_graph) : list fn_id :=
  cg_recursive_nodes g.

Definition api_term_eval_function
    (is_rec_or_partial : bool)
    (loop_vs callee_vs : list term_verdict) : term_verdict :=
  eval_function_verdict is_rec_or_partial loop_vs callee_vs.

Definition api_term_emit_loop_variant
    (l : loop_id) (v : term_verdict) : option variant_expr :=
  emit_loop_variant l v.

Definition api_term_wto_step_rank (bounds c : list Z) : Z :=
  wto_step_rank_Z bounds c.

Definition api_term_wto_max_steps (bounds : list Z) : Z :=
  wto_max_steps_Z bounds.

(** ------------------------------------------------------------------------- *)
(** 2. Top-level soundness wrapper theorems (all closed under global context) *)
(** ------------------------------------------------------------------------- *)

Theorem api_term_extract_iter_bound_nonneg : forall ii m,
  api_term_extract_iter_bound ii = Some m -> 0 <= m.
Proof.
  exact extract_iter_upper_bound_nonneg.
Qed.

Theorem api_term_extract_iter_bound_sound : forall ii m lam,
  api_term_extract_iter_bound ii = Some m ->
  gamma_lam ii lam ->
  0 <= lam <= m.
Proof.
  exact extract_iter_upper_bound_sound.
Qed.

Theorem api_term_extract_loop_bound_nonneg : forall l gs m,
  api_term_extract_loop_bound l gs = Some m -> 0 <= m.
Proof.
  exact extract_loop_bound_nonneg.
Qed.

Theorem api_term_extract_loop_bound_sound : forall l gs cs m,
  api_term_extract_loop_bound l gs = Some m ->
  gamma_gstate_ext gs cs ->
  match gs with
  | GSTop => False
  | GSVal s =>
      exists lam, find_loop_lam l (gs_loops s) (gc_lams cs) = Some lam /\ 0 <= lam <= m
  end.
Proof.
  exact extract_loop_bound_sound.
Qed.

Theorem api_term_extract_loop_bound_lam_le : forall l s cs m lam,
  api_term_extract_loop_bound l (GSVal s) = Some m ->
  gamma_gstate_ext (GSVal s) cs ->
  find_loop_lam l (gs_loops s) (gc_lams cs) = Some lam ->
  0 <= lam <= m.
Proof.
  exact extract_loop_bound_lam_le.
Qed.

Theorem api_term_merge_bound_nonneg : forall b1 b2 m,
  api_term_merge_bound b1 b2 = Some m -> 0 <= m.
Proof.
  exact merge_observed_bound_nonneg.
Qed.

Theorem api_term_merge_bound_sound_l : forall b1 b2 m k,
  api_term_merge_bound b1 b2 = Some m ->
  match b1 with Some m1 => 0 <= k <= m1 | None => False end ->
  0 <= k <= m.
Proof.
  exact merge_observed_bound_sound_l.
Qed.

Theorem api_term_merge_bound_sound_r : forall b1 b2 m k,
  api_term_merge_bound b1 b2 = Some m ->
  match b2 with Some m2 => 0 <= k <= m2 | None => False end ->
  0 <= k <= m.
Proof.
  exact merge_observed_bound_sound_r.
Qed.

Theorem api_term_classify_loop_guards :
  forall is_rec head_r exits_unr ovf bound fb m,
    api_term_classify_loop is_rec head_r exits_unr ovf bound fb = TV_Terminates m ->
    is_rec = false /\
    ~(head_r = true /\ exits_unr = true) /\
    ovf = false /\
    bound = Some m /\
    0 <= m.
Proof.
  exact classify_terminates_implies_guards.
Qed.

Theorem api_term_classify_loop_sound :
  forall is_rec_or_partial head_reachable all_exits_unreachable overflow_tainted
         bound fallback steps,
    (head_reachable = true -> all_exits_unreachable = true -> steps = None) ->
    (is_rec_or_partial = false ->
     ~(head_reachable = true /\ all_exits_unreachable = true) ->
     overflow_tainted = false ->
     forall m, bound = Some m -> 0 <= m ->
       match steps with Some k => 0 <= k <= m | None => False end) ->
    gamma_verdict
      (api_term_classify_loop is_rec_or_partial head_reachable
         all_exits_unreachable overflow_tainted bound fallback)
      steps.
Proof.
  exact classify_loop_verdict_sound.
Qed.

Theorem api_term_join_verdict_sound_l : forall v1 v2 steps,
  gamma_verdict v1 steps -> gamma_verdict (api_term_join_verdict v1 v2) steps.
Proof.
  exact tv_join_sound_l.
Qed.

Theorem api_term_join_verdict_sound_r : forall v1 v2 steps,
  gamma_verdict v2 steps -> gamma_verdict (api_term_join_verdict v1 v2) steps.
Proof.
  exact tv_join_sound_r.
Qed.

Theorem api_term_verdict_is_terminates_iff : forall v,
  api_term_verdict_is_terminates v = true <-> exists m, v = TV_Terminates m.
Proof.
  destruct v as [m | r |]; simpl; split; intro H.
  - exists m. reflexivity.
  - reflexivity.
  - discriminate.
  - destruct H as [m0 Heq]. discriminate.
  - discriminate.
  - destruct H as [m0 Heq]. discriminate.
Qed.

Theorem api_term_verdict_bound_iff : forall v m,
  api_term_verdict_bound v = Some m <-> v = TV_Terminates m.
Proof.
  destruct v as [m0 | r |]; intro m; simpl; split; intro H; try discriminate.
  - inversion H; reflexivity.
  - inversion H; reflexivity.
Qed.

Theorem api_term_wto_heads_in_iff : forall h p,
  In h (api_term_wto_heads p) <-> exists e, In e p /\ In h (wto_elem_heads e).
Proof.
  exact wto_heads_in_iff.
Qed.

Theorem api_term_wto_is_well_formed_sound : forall p,
  api_term_wto_is_well_formed p = true ->
  NoDup (wto_all_sids p) /\ NoDup (api_term_wto_heads p).
Proof.
  intros p Hwf. split.
  - apply wto_is_well_formed_iff. exact Hwf.
  - apply wto_no_dup_heads_NoDup. apply wto_is_well_formed_no_dup_heads. exact Hwf.
Qed.

Theorem api_term_cg_is_acyclic_no_cycle : forall g,
  api_term_cg_is_acyclic g = true -> ~ cg_has_cycle g.
Proof.
  exact cg_is_acyclic_no_cycle.
Qed.

Theorem api_term_cg_is_acyclic_interproc_wf : forall g bounds_of,
  api_term_cg_is_acyclic g = true ->
  well_founded (fun s' s => interproc_step g bounds_of s s').
Proof.
  exact interproc_acyclic_term.
Qed.

Theorem api_term_cg_recursive_nodes_sound : forall g u,
  cg_reaches_cycle g u -> In u (api_term_cg_recursive_nodes g).
Proof.
  exact cg_reaches_cycle_in_recursive_nodes.
Qed.

Theorem api_term_cg_recursive_nodes_mutual : forall g u v,
  cg_has_edge g u v ->
  cg_has_edge g v u ->
  In u (api_term_cg_recursive_nodes g) /\
  In v (api_term_cg_recursive_nodes g) /\
  api_term_cg_is_acyclic g = false.
Proof.
  exact cg_recursive_nodes_catches_mutual_rec.
Qed.

Theorem api_term_eval_function_terminates_iff : forall is_rec loop_vs callee_vs M,
  api_term_eval_function is_rec loop_vs callee_vs = TV_Terminates M <->
  is_rec = false /\ sum_terminates_opt (loop_vs ++ callee_vs) = Some M.
Proof.
  exact eval_function_verdict_terminates_iff.
Qed.

Theorem api_term_eval_function_sound : forall is_rec loop_vs callee_vs loop_ss callee_ss,
  Forall2 gamma_verdict loop_vs loop_ss ->
  Forall2 gamma_verdict callee_vs callee_ss ->
  gamma_verdict
    (api_term_eval_function is_rec loop_vs callee_vs)
    (seq_total_steps (loop_ss ++ callee_ss)).
Proof.
  exact eval_function_verdict_sound.
Qed.

Theorem api_term_emit_loop_variant_sound : forall l v ve,
  api_term_emit_loop_variant l v = Some ve ->
  exists m,
    v = TV_Terminates m /\
    0 <= m /\
    (forall k, 0 <= k <= m -> 0 <= eval_variant ve k) /\
    (forall k, eval_variant ve (k + 1) < eval_variant ve k) /\
    well_founded (fun k' k => 0 <= eval_variant ve k' /\ eval_variant ve k' < eval_variant ve k).
Proof.
  intros l v ve Hemit.
  apply emit_loop_variant_some_iff in Hemit.
  destruct Hemit as [m [Hv [Hm0 Hve]]].
  exists m.
  split; [exact Hv | split; [exact Hm0 | split; [| split]]].
  - intros k Hk. subst ve. simpl. lia.
  - intro k. exact (emit_loop_variant_decreases ve k).
  - exact (emit_loop_variant_wf ve).
Qed.

Theorem api_term_wto_step_rank_decreases : forall bounds c c',
  wto_counter_step bounds c c' ->
  0 <= api_term_wto_step_rank bounds c' < api_term_wto_step_rank bounds c.
Proof.
  exact wto_step_rank_Z_decreases.
Qed.

Theorem api_term_wto_step_rank_lt_max : forall bounds c,
  wto_counters_valid bounds c ->
  0 <= api_term_wto_step_rank bounds c < api_term_wto_max_steps bounds.
Proof.
  exact wto_step_rank_Z_lt_max.
Qed.

Theorem api_term_wto_max_steps_pos : forall bounds,
  1 <= api_term_wto_max_steps bounds.
Proof.
  exact wto_max_steps_Z_pos.
Qed.
