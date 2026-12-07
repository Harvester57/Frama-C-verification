(** * NegativeWitnesses: machine-checked refutations of the 4 live Frama-C
    34.0~beta Eva partitioning/WTO/widen-hint defects (#68..#71), paired with
    universal soundness proofs for the corrected operations.

    Every theorem in this file is [Closed under the global context].

    WITNESS bug_hierarchical_convergence_stale_index diff=bug_hierarchical_convergence_stale_index
    WITNESS bug_skip_annot_loop_head_never_widens diff=bug_skip_annot_loop_head_never_widens
    WITNESS bug_find_next_branches_cycle_diverge diff=bug_find_next_branches_cycle_diverge
    WITNESS bug_widen_hint_non_c_lval_crash diff=bug_widen_hint_non_c_lval_crash

    Defects (reproduced offline in framac-analysis:latest, Frama-C 34.0~beta):
      1. [bug_hierarchical_convergence_stale_index] (PART-01, GitHub #68,
         soundness): [trace_partitioning.ml:168-171,247-273] and
         [iterator.ml:466-491,573-604]. Under [-eva-hierarchical-convergence],
         [reset_store] removes [Key.exceed_rationing] entries from
         [store_partition] without clearing [store_index]. When outer
         iteration 2 re-encounters a state already present in [store_index],
         [Index.add] suppresses propagation to successor statements, leaving
         their stores empty (dead code, false [Valid] assertion, corrupted
         [Inout]/[Mem_exec] summary).
      2. [bug_skip_annot_loop_head_never_widens] (PART-02, GitHub #69,
         non-termination): [partitioning_parameters.ml:243-255] and
         [trace_partitioning.ml:240-242,315]. On a [Skip] statement carrying
         a partitioning annotation ([//@ merge x;], [//@ split x;]),
         [flow_actions_v] sets [store_results = false] and [Ration (max_int,
         false)]. When a [goto]-loop WTO head is that [Skip], every iteration
         receives a fresh [Some (k, 0)] stamp, [Key.exceed_rationing] stays
         [false], and widening never triggers.
      3. [bug_find_next_branches_cycle_diverge] (PART-03, GitHub #70,
         non-termination): [partitioning_parameters.ml:146-159].
         [find_next_branches] for [//@ split \cases;] follows single-successor
         edges without a visited set, diverging on any 1-successor cycle
         ([while (1);]).
      4. [bug_widen_hint_non_c_lval_crash] (PART-04, GitHub #71, crash):
         [widen_hints_ext.ml:88-123] (line 101). [widen_hint_terms_of_terms]
         catches [Invalid_hint] but leaves [Logic_to_c.No_conversion] uncaught
         when a [widen_hints] lvalue mentions a logic constant or function. *)

From Stdlib Require Import ZArith List Bool Lia.
From PartitioningVerified Require Import PartitionTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: [bug_hierarchical_convergence_stale_index] (PART-01, GitHub #68)  *)
(** ========================================================================= *)

(** Abstract model of a vertex store [(store_partition, store_index)] at a
    nested-loop statement [u1] and its successor [u2] (e.g., [if (i == 0) g = 42;]). *)
Record hc_vertex : Type := mk_hc_vertex {
  hcv_partition : list Z;
  hcv_index : list Z
}.

Record hc_cfg : Type := mk_hc_cfg {
  hc_u1 : hc_vertex;
  hc_u2 : hc_vertex
}.

Fixpoint z_mem (x : Z) (xs : list Z) : bool :=
  match xs with
  | [] => false
  | y :: r => if Z.eqb x y then true else z_mem x r
  end.

Definition z_add_unique (x : Z) (xs : list Z) : list Z :=
  if z_mem x xs then xs else x :: xs.

(** [Trace_partitioning.join] + [Index.add]: propagates [s] from [u1] to [u2]
    only if [s] is NOT already in [u1.store_index]. *)
Definition hc_join_propagate (s : Z) (cfg : hc_cfg) : hc_cfg :=
  let v1 := hc_u1 cfg in
  let v2 := hc_u2 cfg in
  let p1' := z_add_unique s (hcv_partition v1) in
  if z_mem s (hcv_index v1) then
    mk_hc_cfg (mk_hc_vertex p1' (hcv_index v1)) v2
  else
    let i1' := s :: hcv_index v1 in
    let p2' := z_add_unique s (hcv_partition v2) in
    let i2' := z_add_unique s (hcv_index v2) in
    mk_hc_cfg (mk_hc_vertex p1' i1') (mk_hc_vertex p2' i2').

(** Buggy [Trace_partitioning.reset_store] (trace_partitioning.ml:168-171):
    wipes [store_partition] (dropping [exceed_rationing] buckets) while
    leaving [store_index] stale! *)
Definition fc_reset_store_buggy (v : hc_vertex) : hc_vertex :=
  mk_hc_vertex [] (hcv_index v).

Definition fc_reset_component_buggy (cfg : hc_cfg) : hc_cfg :=
  mk_hc_cfg (fc_reset_store_buggy (hc_u1 cfg))
            (fc_reset_store_buggy (hc_u2 cfg)).

(** Verified [reset_store]: clears [store_index] together with
    [store_partition] so re-entering outer states are re-propagated. *)
Definition fixed_reset_store (v : hc_vertex) : hc_vertex :=
  mk_hc_vertex [] [].

Definition fixed_reset_component (cfg : hc_cfg) : hc_cfg :=
  mk_hc_cfg (fixed_reset_store (hc_u1 cfg))
            (fixed_reset_store (hc_u2 cfg)).

(** Two outer-loop iterations: iter 1 enters [s0], hierarchical convergence
    resets the inner component, iter 2 re-enters [s0]. *)
Definition hc_two_outer_iters (reset_fn : hc_cfg -> hc_cfg) (s0 : Z) : hc_cfg :=
  let empty_cfg := mk_hc_cfg (mk_hc_vertex [] []) (mk_hc_vertex [] []) in
  let after_iter1 := hc_join_propagate s0 empty_cfg in
  let after_reset := reset_fn after_iter1 in
  hc_join_propagate s0 after_reset.

(** Specification: after outer iteration 2 re-enters [s0], successor [u2]
    must retain [s0] in [store_partition] (reachable statement is not marked
    dead / [Bottom]). *)
Definition hc_propagation_spec (reset_fn : hc_cfg -> hc_cfg) : Prop :=
  forall s0, In s0 (hcv_partition (hc_u2 (hc_two_outer_iters reset_fn s0))).

Theorem buggy_hierarchical_convergence_stale_index_witness :
  hcv_partition (hc_u2 (hc_two_outer_iters fc_reset_component_buggy 42)) = [].
Proof. reflexivity. Qed.

Theorem refute_buggy_hierarchical_convergence_stale_index :
  ~ hc_propagation_spec fc_reset_component_buggy.
Proof.
  intro H. specialize (H 42).
  rewrite buggy_hierarchical_convergence_stale_index_witness in H.
  contradiction.
Qed.

Theorem fixed_hierarchical_convergence_stale_index_satisfies_spec :
  hc_propagation_spec fixed_reset_component.
Proof.
  intro s0. unfold hc_two_outer_iters, fixed_reset_component, fixed_reset_store,
    hc_join_propagate, z_add_unique. simpl. left. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 2: [bug_skip_annot_loop_head_never_widens] (PART-02, GitHub #69)     *)
(** ========================================================================= *)

(** Model of [Partition.Flow.transfer_keys (Ration ...)] at a WTO loop head:
    given rationing budget [limit] and iteration counter [n], returns the
    key stamp assigned to iteration [n]. *)
Definition fc_skip_head_ration_buggy (max_int : Z) (n : nat) : part_key :=
  if Z.ltb (Z.of_nat n) max_int
  then key_set_ration (Some (Z.of_nat n, 0)) part_key_empty
  else key_set_ration None part_key_empty.

(** Verified WTO head rationing: enforces the configured finite [slevel]
    budget regardless of whether the head statement is a [Skip] with an
    annotation. *)
Definition fixed_wto_head_ration (slevel : nat) (n : nat) : part_key :=
  if Nat.ltb n slevel
  then key_set_ration (Some (Z.of_nat n, 0)) part_key_empty
  else key_set_ration None part_key_empty.

(** Specification: with [slevel = 0] (no unrolling/rationing budget), a WTO
    loop head must mark iteration [0] as [key_exceed_rationing = true] so
    widening can trigger on back-edges. *)
Definition wto_head_widens_within_budget (ration_fn : nat -> part_key)
  (budget : nat) : Prop :=
  forall n, (budget <= n)%nat -> key_exceed_rationing (ration_fn n) = true.

Definition ocaml_max_int_63 : Z := 4611686018427387903.

Theorem buggy_skip_annot_loop_head_witness :
  key_exceed_rationing (fc_skip_head_ration_buggy ocaml_max_int_63 0%nat) = false /\
  key_exceed_rationing (fc_skip_head_ration_buggy ocaml_max_int_63 3300%nat) = false.
Proof. split; reflexivity. Qed.

Theorem refute_buggy_skip_annot_loop_head_never_widens :
  ~ wto_head_widens_within_budget (fc_skip_head_ration_buggy ocaml_max_int_63) 0%nat.
Proof.
  intro H. specialize (H 0%nat ltac:(lia)).
  destruct buggy_skip_annot_loop_head_witness as [H0 _].
  congruence.
Qed.

Theorem fixed_skip_annot_loop_head_never_widens_satisfies_spec :
  forall budget,
    wto_head_widens_within_budget (fixed_wto_head_ration budget) budget.
Proof.
  intros budget n Hle. unfold fixed_wto_head_ration.
  destruct (Nat.ltb_spec n budget); [lia | reflexivity].
Qed.

(** ========================================================================= *)
(** Part 3: [bug_find_next_branches_cycle_diverge] (PART-03, GitHub #70)      *)
(** ========================================================================= *)

(** Fuel-bounded model of [Partitioning_parameters.find_next_branches]
    (partitioning_parameters.ml:146-159): follows single-successor vertices
    without tracking visited nodes; returns [None] on fuel exhaustion
    (non-termination). *)
Fixpoint fc_find_next_branches_buggy (succs : Z -> list Z) (fuel : nat)
  (v : Z) : option (list Z) :=
  match fuel with
  | O => None
  | S k =>
      match succs v with
      | [] => Some []
      | [v'] => fc_find_next_branches_buggy succs k v'
      | _ :: _ :: _ => Some (succs v)
      end
  end.

(** Verified visited-set-guarded traversal: checks [z_mem v visited] before
    stepping, guaranteeing termination on every finite cycle. *)
Fixpoint fixed_find_next_branches_aux (succs : Z -> list Z) (visited : list Z)
  (fuel : nat) (v : Z) : option (list Z) :=
  if z_mem v visited then Some []
  else
    match fuel with
    | O => None
    | S k =>
        match succs v with
        | [] => Some []
        | [v'] => fixed_find_next_branches_aux succs (v :: visited) k v'
        | _ :: _ :: _ => Some (succs v)
        end
    end.

Definition fixed_find_next_branches (succs : Z -> list Z) (fuel : nat)
  (v : Z) : option (list Z) :=
  fixed_find_next_branches_aux succs [] fuel v.

(** Minimal self-loop CFG ([//@ split \cases; while (1);]): vertex 0 has
    single successor [0]. *)
Definition self_loop_cfg (v : Z) : list Z := [v].

Definition branches_terminates_on (fn : (Z -> list Z) -> nat -> Z -> option (list Z))
  (g : Z -> list Z) (v : Z) : Prop :=
  exists fuel res, fn g fuel v = Some res.

Theorem buggy_find_next_branches_cycle_diverges_all_fuel : forall fuel v,
  fc_find_next_branches_buggy self_loop_cfg fuel v = None.
Proof.
  induction fuel as [| k IH]; intro v; simpl; [reflexivity | apply IH].
Qed.

Theorem refute_buggy_find_next_branches_cycle_diverge :
  ~ branches_terminates_on fc_find_next_branches_buggy self_loop_cfg 0.
Proof.
  intros (fuel & res & H).
  rewrite buggy_find_next_branches_cycle_diverges_all_fuel in H.
  discriminate.
Qed.

Theorem fixed_find_next_branches_cycle_diverge_satisfies_spec :
  forall v, branches_terminates_on fixed_find_next_branches self_loop_cfg v.
Proof.
  intro v. exists 1%nat, [].
  unfold fixed_find_next_branches, self_loop_cfg. simpl.
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 4: [bug_widen_hint_non_c_lval_crash] (PART-04, GitHub #71)           *)
(** ========================================================================= *)

(** Model of ACSL [widen_hints] lvalue terms handled by
    [Widen_hints_ext.widen_hint_terms_of_terms] (widen_hints_ext.ml:88-123). *)
Inductive hint_lval : Type :=
| HLVar (var_id : Z)
| HLArrayC (arr_id : Z) (c_idx : Z)
| HLArrayLogicConst (arr_id : Z) (logic_id : Z)
| HLInvalidTerm.

Inductive hint_parse_result : Type :=
| HPOk (var_id : Z) (thresholds : list Z)
| HPIgnored
| HPUncaughtNoConversion.

(** Buggy upstream model: catches [Invalid_hint] (returning [HPIgnored])
    but leaves [Logic_to_c.No_conversion] uncaught on [HLArrayLogicConst]. *)
Definition fc_parse_widen_hint_buggy (lv : hint_lval) (th : list Z)
  : hint_parse_result :=
  match lv with
  | HLVar v => HPOk v th
  | HLArrayC a _ => HPOk a th
  | HLArrayLogicConst _ _ => HPUncaughtNoConversion
  | HLInvalidTerm => HPIgnored
  end.

(** Verified total widen-hint parser: catches both invalid hints and
    non-C logic lvalues cleanly (never raises an uncaught exception). *)
Definition fixed_parse_widen_hint (lv : hint_lval) (th : list Z)
  : hint_parse_result :=
  match lv with
  | HLVar v => HPOk v th
  | HLArrayC a _ => HPOk a th
  | HLArrayLogicConst _ _ => HPIgnored
  | HLInvalidTerm => HPIgnored
  end.

Definition widen_hint_parser_no_crash
  (parser : hint_lval -> list Z -> hint_parse_result) : Prop :=
  forall lv th, parser lv th <> HPUncaughtNoConversion.

Theorem buggy_widen_hint_non_c_lval_crash_witness :
  fc_parse_widen_hint_buggy (HLArrayLogicConst 1 5) [5] = HPUncaughtNoConversion.
Proof. reflexivity. Qed.

Theorem refute_buggy_widen_hint_non_c_lval_crash :
  ~ widen_hint_parser_no_crash fc_parse_widen_hint_buggy.
Proof.
  intro H. specialize (H (HLArrayLogicConst 1 5) [5]).
  apply H. reflexivity.
Qed.

Theorem fixed_widen_hint_non_c_lval_crash_satisfies_spec :
  widen_hint_parser_no_crash fixed_parse_widen_hint.
Proof.
  intros [v | a i | a l | ] th; simpl; discriminate.
Qed.
