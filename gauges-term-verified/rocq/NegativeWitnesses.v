(** * NegativeWitnesses: Termination Soundness Traps Refuted Against
    GaugesTerm_core

    This module provides six concrete negative/positive witness pairs
    (W1 through W6) demonstrating classic loop- and interprocedural-termination
    soundness bugs, each refuted against a shared specification predicate and
    paired with the corresponding soundness theorem for [GaugesTerm_core].

    Every theorem and lemma in this file is closed under the global context
    (pure Rocq over [TermTypes], [TermWTO], [TermApi], and [GaugesTypes];
    no CompCert or Reals imports).

    Catalogue:
    - W1 [wrapping_u32_counter]: 32-bit unsigned counter wraparound vs.
      unbounded [Z] counter extraction ([api_term_extract_iter_bound]).
    - W2 [ignore_backgoto]: ignoring backward-goto / irreducible WTO heads vs.
      evaluating all [api_term_wto_heads] via [api_term_eval_function].
    - W3 [missing_mutual_rec_scc]: checking only direct self-loops vs. full
      callgraph acyclicity ([api_term_cg_is_acyclic] / [api_term_cg_recursive_nodes]).
    - W4 [bound_before_nonterm]: checking [gb_hi] before [Nonterm] and
      [overflow_tainted] (Phase 0 [i != 1000; i += 3] discovery) vs.
      Nonterm-first classification ([api_term_classify_loop]).
    - W5 [inner_resets_outer]: allowing an inner loop step to reset an
      enclosing outer counter vs. [TermWTO.wto_counter_step] outer preservation.
    - W6 [nondivisible_neq_step]: unsound [floor((n - i0) / step)] bound for
      [i != n] without exact divisibility vs. divisibility-guarded bound. *)

From Stdlib Require Import ZArith Lia Bool List Arith.
From GaugesVerified Require Import GaugesTypes.
From GaugesTermVerified Require Import TermTypes TermWTO TermApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** W1: 32-bit unsigned wrapping counter vs. unbounded [Z] counter            *)
(** ========================================================================= *)

(** Trap W1:
    A buggy termination analyzer stores or truncates ghost iteration counters
    modulo [2^32].  Because every 32-bit unsigned value satisfies
    [v <= 2^32 - 1], it falsely claims that an unbounded loop counter
    ([MultipleIterations (mk_gb (Some 0) None) am_empty], e.g. [while (1)])
    is bounded by [2^32 - 1 = 4294967295] and therefore terminates.
    [GaugesTerm_core] works over mathematical unbounded [Z]:
    [api_term_extract_iter_bound] returns [None] when [gb_hi = None], so
    [api_term_classify_loop] returns [TV_Unknown]. *)

Definition u32_mod : Z := 4294967296.
Definition u32_max : Z := 4294967295.

Definition buggy_extract_iter_bound_u32 (ii : iter_info) : option Z :=
  match extract_iter_upper_bound ii with
  | Some m => Some (Z.modulo m u32_mod)
  | None => Some u32_max
  end.

Definition w1_counter_sound_spec (ext : iter_info -> option Z) : Prop :=
  (forall ii m lam, ext ii = Some m -> gamma_lam ii lam -> 0 <= lam <= m) /\
  (forall ii,
     (forall k, 0 <= k -> gamma_lam ii k) ->
     gamma_verdict
       (api_term_classify_loop false true false false (ext ii) UR_NonAffine)
       None).

Definition w1_unbounded_ii : iter_info :=
  MultipleIterations (mk_gb (Some 0) None) am_empty.

Lemma w1_unbounded_ii_gamma : forall k, 0 <= k -> gamma_lam w1_unbounded_ii k.
Proof.
  intros k Hk.
  unfold w1_unbounded_ii, gamma_lam, gamma_gb, nb_of.
  simpl. split; [exact Hk | split; [exact Hk | exact I]].
Qed.

Theorem refute_buggy_wrapping_u32_counter :
  ~ w1_counter_sound_spec buggy_extract_iter_bound_u32.
Proof.
  intros [Hbound _].
  assert (Hext : buggy_extract_iter_bound_u32 w1_unbounded_ii = Some u32_max)
    by reflexivity.
  assert (Hlam : gamma_lam w1_unbounded_ii u32_mod).
  { apply w1_unbounded_ii_gamma. unfold u32_mod. lia. }
  specialize (Hbound w1_unbounded_ii u32_max u32_mod Hext Hlam).
  unfold u32_mod, u32_max in Hbound. lia.
Qed.

Theorem fixed_unbounded_z_counter_satisfies_spec :
  w1_counter_sound_spec api_term_extract_iter_bound.
Proof.
  split.
  - intros ii m lam Hext Hlam.
    exact (api_term_extract_iter_bound_sound ii m lam Hext Hlam).
  - intros ii Hall.
    destruct (api_term_extract_iter_bound ii) as [m |] eqn:Hext.
    + exfalso.
      pose proof (api_term_extract_iter_bound_nonneg ii m Hext) as Hm0.
      assert (Hlam : gamma_lam ii (m + 1)) by (apply Hall; lia).
      pose proof (api_term_extract_iter_bound_sound ii m (m + 1) Hext Hlam) as Hle.
      lia.
    + simpl. exact I.
Qed.

Theorem companion_w1_while_true_instance :
  buggy_extract_iter_bound_u32 w1_unbounded_ii = Some u32_max /\
  api_term_classify_loop false true false false
    (buggy_extract_iter_bound_u32 w1_unbounded_ii) UR_NonAffine = TV_Terminates u32_max /\
  ~ gamma_verdict (TV_Terminates u32_max) None /\
  api_term_extract_iter_bound w1_unbounded_ii = None /\
  api_term_classify_loop false true false false
    (api_term_extract_iter_bound w1_unbounded_ii) UR_NonAffine = TV_Unknown UR_NonAffine /\
  gamma_verdict (TV_Unknown UR_NonAffine) None.
Proof.
  repeat split; try reflexivity; try exact I.
  intro H. exact H.
Qed.

(** ========================================================================= *)
(** W2: Ignoring backward [goto] / irreducible WTO heads                      *)
(** ========================================================================= *)

(** Trap W2:
    A buggy analyzer checks only structured CIL [Loop] statements
    ([cil_loops]), ignoring backward-[goto] WTO component heads such as
    [WtoComp 42 [WtoNode 43]].  When a function contains no structured [Loop]
    but diverges in a backward-[goto] cycle, the buggy analyzer evaluates
    [eval_function_verdict false [] [] = TV_Terminates 0].
    [GaugesTerm_core] evaluates over ALL heads in [api_term_wto_heads p],
    so every WTO component head must be proved terminating. *)

Definition w2_wto_fn_sound_spec
    (eval_fn : wto_partition -> list loop_id -> (loop_id -> term_verdict) -> term_verdict)
    : Prop :=
  forall p cil_loops verdict_of steps_of,
    (forall h, In h (api_term_wto_heads p) -> gamma_verdict (verdict_of h) (steps_of h)) ->
    gamma_verdict
      (eval_fn p cil_loops verdict_of)
      (seq_total_steps (map steps_of (api_term_wto_heads p))).

Definition buggy_eval_fn_cil_only
    (_ : wto_partition) (cil_loops : list loop_id) (verdict_of : loop_id -> term_verdict)
    : term_verdict :=
  eval_function_verdict false (map verdict_of cil_loops) [].

Definition fixed_eval_fn_wto
    (p : wto_partition) (_ : list loop_id) (verdict_of : loop_id -> term_verdict)
    : term_verdict :=
  api_term_eval_function false (map verdict_of (api_term_wto_heads p)) [].

Definition w2_backgoto_wto : wto_partition :=
  [WtoComp 42 [WtoNode 43]].

Lemma forall2_map_verdict : forall (hs : list loop_id)
    (verdict_of : loop_id -> term_verdict) (steps_of : loop_id -> option Z),
  (forall h, In h hs -> gamma_verdict (verdict_of h) (steps_of h)) ->
  Forall2 gamma_verdict (map verdict_of hs) (map steps_of hs).
Proof.
  intros hs verdict_of steps_of Hall.
  induction hs as [| h rest IH]; simpl.
  - constructor.
  - constructor.
    + apply Hall. left. reflexivity.
    + apply IH. intros h' Hin. apply Hall. right. exact Hin.
Qed.

Theorem refute_buggy_ignore_backgoto :
  ~ w2_wto_fn_sound_spec buggy_eval_fn_cil_only.
Proof.
  intro Hspec.
  specialize (Hspec w2_backgoto_wto [] (fun _ => TV_NonTerm) (fun _ => None)).
  assert (Hgamma :
    forall h, In h (api_term_wto_heads w2_backgoto_wto) ->
      gamma_verdict TV_NonTerm None).
  { intros h _. exact I. }
  specialize (Hspec Hgamma).
  simpl in Hspec. exact Hspec.
Qed.

Theorem fixed_wto_backgoto_satisfies_spec :
  w2_wto_fn_sound_spec fixed_eval_fn_wto.
Proof.
  intros p cil_loops verdict_of steps_of Hall.
  unfold fixed_eval_fn_wto.
  pose proof (api_term_eval_function_sound false
    (map verdict_of (api_term_wto_heads p)) []
    (map steps_of (api_term_wto_heads p)) []
    (forall2_map_verdict (api_term_wto_heads p) verdict_of steps_of Hall)
    (Forall2_nil gamma_verdict)) as Hsnd.
  rewrite app_nil_r in Hsnd.
  exact Hsnd.
Qed.

Theorem companion_w2_backgoto_instance :
  api_term_wto_heads w2_backgoto_wto = [42] /\
  buggy_eval_fn_cil_only w2_backgoto_wto [] (fun _ => TV_NonTerm) = TV_Terminates 0 /\
  fixed_eval_fn_wto w2_backgoto_wto [] (fun _ => TV_NonTerm) = TV_NonTerm /\
  forall m, fixed_eval_fn_wto w2_backgoto_wto [] (fun _ => TV_NonTerm) <> TV_Terminates m.
Proof.
  repeat split; try reflexivity.
  intros m H. discriminate H.
Qed.

(** ========================================================================= *)
(** W3: Missing mutual-recursion SCC check                                    *)
(** ========================================================================= *)

(** Trap W3:
    A buggy recursion detector checks only for direct self-loops ([u -> u]).
    It accepts the mutually recursive callgraph [[(1, [2]); (2, [1])]] as
    acyclic, letting a function verdict claim [TV_Terminates].
    [GaugesTerm_core] computes topological leaf peeling: [api_term_cg_is_acyclic]
    returns [false], [api_term_cg_recursive_nodes] flags both [1] and [2],
    and [api_term_eval_function] refuses to return [TV_Terminates]. *)

Definition w3_acyclicity_sound_spec (is_acyclic : cg_graph -> bool) : Prop :=
  forall g, is_acyclic g = true -> ~ cg_has_cycle g.

Definition buggy_cg_no_self_loops (g : cg_graph) : bool :=
  forallb (fun entry => negb (mem_Z (fst entry) (snd entry))) g.

Definition w3_mutual_cg : cg_graph :=
  [(1, [2]); (2, [1])].

Lemma w3_mutual_cg_has_cycle : cg_has_cycle w3_mutual_cg.
Proof.
  exists 1.
  eapply CG_Trans with (v := 2).
  - unfold cg_has_edge, w3_mutual_cg. simpl. left. reflexivity.
  - apply CG_Step. unfold cg_has_edge, w3_mutual_cg. simpl. left. reflexivity.
Qed.

Theorem refute_buggy_missing_mutual_rec_scc :
  ~ w3_acyclicity_sound_spec buggy_cg_no_self_loops.
Proof.
  intro Hspec.
  apply (Hspec w3_mutual_cg eq_refl).
  exact w3_mutual_cg_has_cycle.
Qed.

Theorem fixed_scc_acyclicity_satisfies_spec :
  w3_acyclicity_sound_spec api_term_cg_is_acyclic.
Proof.
  exact api_term_cg_is_acyclic_no_cycle.
Qed.

Theorem companion_w3_mutual_rec_instance :
  buggy_cg_no_self_loops w3_mutual_cg = true /\
  api_term_cg_is_acyclic w3_mutual_cg = false /\
  In 1 (api_term_cg_recursive_nodes w3_mutual_cg) /\
  In 2 (api_term_cg_recursive_nodes w3_mutual_cg) /\
  api_term_eval_function (cg_is_recursive_node w3_mutual_cg 1) [] [] =
    TV_Unknown UR_Recursive /\
  forall m,
    api_term_eval_function (cg_is_recursive_node w3_mutual_cg 1) [] [] <>
      TV_Terminates m.
Proof.
  assert (H12 : cg_has_edge w3_mutual_cg 1 2)
    by (unfold cg_has_edge, w3_mutual_cg; simpl; left; reflexivity).
  assert (H21 : cg_has_edge w3_mutual_cg 2 1)
    by (unfold cg_has_edge, w3_mutual_cg; simpl; left; reflexivity).
  destruct (api_term_cg_recursive_nodes_mutual w3_mutual_cg 1 2 H12 H21)
    as [Hin1 [Hin2 Hacyc]].
  assert (Hrec1 : cg_is_recursive_node w3_mutual_cg 1 = true).
  { apply cg_is_recursive_node_iff. exact Hin1. }
  split; [reflexivity |].
  split; [exact Hacyc |].
  split; [exact Hin1 |].
  split; [exact Hin2 |].
  split; [rewrite Hrec1; reflexivity |].
  intros m H. rewrite Hrec1 in H. discriminate H.
Qed.

(** ========================================================================= *)
(** W4: Checking [gb_hi] before [Nonterm] and [overflow_tainted]              *)
(** ========================================================================= *)

(** Trap W4 (Phase 0 discovery):
    On [for (int i = 0; i != 1000; i += 3)], signed-overflow truncation in Eva
    produces a finite gauge upper bound [gb_hi = Some 715827881] even though
    all loop exits are unreachable ([head_reachable = true],
    [all_exits_unreachable = true]) and the loop is overflow-tainted.
    A buggy classifier checking [bound = Some m] first falsely returns
    [TV_Terminates 715827881].
    [api_term_classify_loop] checks recursion, then [Nonterm], then
    [overflow_tainted], returning [TV_NonTerm] when all exits are unreachable
    and [TV_Unknown UR_OverflowTainted] when an exit is reachable via [break]. *)

Definition w4_loop_classifier_sound_spec
    (cls : bool -> bool -> bool -> bool -> option Z -> unknown_reason -> term_verdict)
    : Prop :=
  forall is_rec head_r exits_unr ovf bound fb steps,
    (head_r = true -> exits_unr = true -> steps = None) ->
    (is_rec = false ->
     ~(head_r = true /\ exits_unr = true) ->
     ovf = false ->
     forall m, bound = Some m -> 0 <= m ->
       match steps with Some k => 0 <= k <= m | None => False end) ->
    gamma_verdict (cls is_rec head_r exits_unr ovf bound fb) steps.

Definition buggy_classify_bound_first
    (is_rec head_r exits_unr ovf : bool) (bound : option Z) (fb : unknown_reason)
    : term_verdict :=
  match bound with
  | Some m =>
      if Z.leb 0 m then TV_Terminates m
      else classify_loop_verdict is_rec head_r exits_unr ovf bound fb
  | None => classify_loop_verdict is_rec head_r exits_unr ovf bound fb
  end.

Definition w4_phase0_bound : Z := 715827881.

Theorem refute_buggy_bound_before_nonterm :
  ~ w4_loop_classifier_sound_spec buggy_classify_bound_first.
Proof.
  intro Hspec.
  specialize (Hspec false true true true (Some w4_phase0_bound) UR_OverflowTainted None).
  assert (Hnt : true = true -> true = true -> (@None Z) = None)
    by (intros _ _; reflexivity).
  assert (Hbd : false = false -> ~(true = true /\ true = true) -> true = false ->
    forall m, Some w4_phase0_bound = Some m -> 0 <= m -> False)
    by (intros _ _ Htf; discriminate Htf).
  specialize (Hspec Hnt Hbd).
  unfold buggy_classify_bound_first, w4_phase0_bound in Hspec.
  vm_compute in Hspec. exact Hspec.
Qed.

Theorem fixed_nonterm_first_satisfies_spec :
  w4_loop_classifier_sound_spec api_term_classify_loop.
Proof.
  exact api_term_classify_loop_sound.
Qed.

Theorem companion_w4_phase0_nonterm_and_break :
  buggy_classify_bound_first false true true true (Some w4_phase0_bound) UR_OverflowTainted =
    TV_Terminates w4_phase0_bound /\
  api_term_classify_loop false true true true (Some w4_phase0_bound) UR_OverflowTainted =
    TV_NonTerm /\
  api_term_classify_loop false true false true (Some w4_phase0_bound) UR_OverflowTainted =
    TV_Unknown UR_OverflowTainted.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** ========================================================================= *)
(** W5: Inner loop resetting enclosing outer counter                          *)
(** ========================================================================= *)

(** Trap W5:
    In nested WTO loops, an inner loop step may advance its own counter while
    resetting inner-most counters, but MUST NOT reset any enclosing outer
    counter.  A buggy transition relation omitting outer-counter preservation
    admits the alternating cycle [[1; 0] -> [0; 1] -> [1; 0] -> ...] under
    valid bounds [[1; 1]], refuting termination.
    [TermWTO.wto_counter_step] enforces outer-counter preservation and admits
    no infinite trace ([wto_no_infinite_trace]). *)

Definition w5_counter_step_wf_spec
    (step_rel : list Z -> list Z -> list Z -> Prop) : Prop :=
  forall bounds,
    ~ exists tr : nat -> list Z, forall n, step_rel bounds (tr n) (tr (S n)).

Definition buggy_wto_step_no_outer_preserve (bounds c c' : list Z) : Prop :=
  wto_counters_valid bounds c /\
  wto_counters_valid bounds c' /\
  exists idx m k k',
    nth_error bounds idx = Some m /\
    nth_error c idx = Some k /\
    nth_error c' idx = Some k' /\
    k < k'.

Definition w5_bounds : list Z := [1; 1].

Definition w5_cycle_trace (n : nat) : list Z :=
  if Nat.even n then [1; 0] else [0; 1].

Lemma w5_valid_10 : wto_counters_valid w5_bounds [1; 0].
Proof.
  unfold w5_bounds, wto_counters_valid.
  constructor; [lia | constructor; [lia | constructor]].
Qed.

Lemma w5_valid_01 : wto_counters_valid w5_bounds [0; 1].
Proof.
  unfold w5_bounds, wto_counters_valid.
  constructor; [lia | constructor; [lia | constructor]].
Qed.

Lemma w5_buggy_trace_steps : forall n,
  buggy_wto_step_no_outer_preserve w5_bounds (w5_cycle_trace n) (w5_cycle_trace (S n)).
Proof.
  intro n. unfold w5_cycle_trace.
  rewrite Nat.even_succ.
  destruct (Nat.even n) eqn:Hev.
  - assert (Hodd : Nat.odd n = false).
    { unfold Nat.odd. rewrite Hev. reflexivity. }
    rewrite Hodd.
    split; [exact w5_valid_10 | split; [exact w5_valid_01 |]].
    exists 1%nat, 1, 0, 1. simpl. repeat split; try reflexivity; lia.
  - assert (Hodd : Nat.odd n = true).
    { unfold Nat.odd. rewrite Hev. reflexivity. }
    rewrite Hodd.
    split; [exact w5_valid_01 | split; [exact w5_valid_10 |]].
    exists 0%nat, 1, 0, 1. simpl. repeat split; try reflexivity; lia.
Qed.

Theorem refute_buggy_inner_resets_outer :
  ~ w5_counter_step_wf_spec buggy_wto_step_no_outer_preserve.
Proof.
  intro Hspec.
  apply (Hspec w5_bounds).
  exists w5_cycle_trace.
  exact w5_buggy_trace_steps.
Qed.

Theorem fixed_wto_nested_counter_satisfies_spec :
  w5_counter_step_wf_spec wto_counter_step.
Proof.
  exact wto_no_infinite_trace.
Qed.

Theorem companion_w5_outer_reset_rejected :
  ~ wto_counter_step w5_bounds [1; 0] [0; 1].
Proof.
  intros [_ [_ [idx [m [k [k' [Hb [Hc [Hc' [Hlt Hout]]]]]]]]]].
  destruct idx as [| [| idx'']].
  - simpl in Hc, Hc'. inversion Hc; inversion Hc'; subst. lia.
  - specialize (Hout 0%nat (Nat.lt_0_succ 0%nat)). simpl in Hout. discriminate Hout.
  - unfold w5_bounds in Hb. simpl in Hb. destruct idx''; discriminate Hb.
Qed.

(** ========================================================================= *)
(** W6: Unsound [!=] step bound without exact divisibility                    *)
(** ========================================================================= *)

(** Trap W6:
    For a disequality-guarded loop [for (i = i0; i != n; i += step)] with
    [step > 0] and [i0 <= n], a buggy syntactic bound formula
    [floor((n - i0) / step)] ignores exact divisibility.  On
    [i0 = 0, step = 2, n = 11], it predicts termination in [5] iterations,
    even though [0 + 2 * k <> 11] for every [k : Z] so the loop skips [11]
    and never exits.  Requiring [(n - i0) mod step = 0] rejects the
    non-divisible loop and soundly certifies divisible ones. *)

Definition w6_neq_bound_sound_spec (bound_fn : Z -> Z -> Z -> option Z) : Prop :=
  forall i0 step n m,
    0 < step ->
    i0 <= n ->
    bound_fn i0 step n = Some m ->
    0 <= m /\
    i0 + step * m = n /\
    (forall k, 0 <= k < m -> i0 + step * k <> n).

Definition buggy_neq_bound_floor (i0 step n : Z) : option Z :=
  if andb (Z.ltb 0 step) (Z.leb i0 n)
  then Some (Z.div (n - i0) step)
  else None.

Definition fixed_neq_bound_divisible (i0 step n : Z) : option Z :=
  if andb (andb (Z.ltb 0 step) (Z.leb i0 n)) (Z.eqb (Z.modulo (n - i0) step) 0)
  then Some (Z.div (n - i0) step)
  else None.

Theorem refute_buggy_nondivisible_neq_step :
  ~ w6_neq_bound_sound_spec buggy_neq_bound_floor.
Proof.
  intro Hspec.
  assert (Hstep : 0 < 2) by lia.
  assert (Hle : 0 <= 11) by lia.
  assert (Hres : buggy_neq_bound_floor 0 2 11 = Some 5)
    by (vm_compute; reflexivity).
  destruct (Hspec 0 2 11 5 Hstep Hle Hres) as [_ [Heq _]].
  lia.
Qed.

Theorem fixed_divisibility_neq_satisfies_spec :
  w6_neq_bound_sound_spec fixed_neq_bound_divisible.
Proof.
  intros i0 step n m Hstep Hle Hres.
  unfold fixed_neq_bound_divisible in Hres.
  destruct (0 <? step) eqn:Hs; [| discriminate].
  destruct (i0 <=? n) eqn:Hn; [| discriminate].
  destruct ((n - i0) mod step =? 0) eqn:Hmod; [| discriminate].
  simpl in Hres. inversion Hres; subst m.
  apply Z.eqb_eq in Hmod.
  pose proof (Z.div_mod (n - i0) step ltac:(lia)) as Hdm.
  rewrite Hmod in Hdm.
  assert (Hm0 : 0 <= (n - i0) / step) by (apply Z.div_pos; lia).
  split; [exact Hm0 | split; [lia |]].
  intros k Hk Hhit.
  assert (Hlt : step * k < step * ((n - i0) / step)) by nia.
  lia.
Qed.

Theorem companion_w6_nondivisible_never_hits :
  (forall k : Z, 0 + 2 * k <> 11) /\
  fixed_neq_bound_divisible 0 2 11 = None /\
  fixed_neq_bound_divisible 0 2 10 = Some 5 /\
  api_term_classify_loop false true false false
    (fixed_neq_bound_divisible 0 2 11) UR_UnreducedGuard =
    TV_Unknown UR_UnreducedGuard /\
  api_term_classify_loop false true false false
    (fixed_neq_bound_divisible 0 2 10) UR_UnreducedGuard =
    TV_Terminates 5.
Proof.
  repeat split; try (vm_compute; reflexivity).
  intros k Hk. lia.
Qed.
