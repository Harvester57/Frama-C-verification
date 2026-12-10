(** * EvaGapEngineDomains: Unmodeled Eva Engine, Domain, and Builtin
      Subsystems (Area 2b).

    Formalizes and proves soundness for:
    - [plugins/eva/src/engine/transfer_specification.ml] (callee spec assigns)
    - [plugins/eva/src/engine/function_calls.ml] (call analysis status lattice)
    - [plugins/eva/src/engine/recursion.ml] (recursion depth guard & var copy)
    - [plugins/eva/src/engine/signal.ml] (asynchronous signal state merge)
    - [plugins/eva/src/engine/{inout_access,transfer_inout}.ml] and
      [plugins/eva/src/domains/inout_domain.ml] (over/sure/operational inout)
    - [plugins/eva/src/domains/simple_memory.ml] (top-default base-value map)
    - [plugins/eva/src/domains/hcexprs.ml] (canonical hash-consed exprs)
    - [plugins/eva/src/domains/cvalue/builtins_split.ml] (state splitting)
    - [plugins/eva/src/domains/cvalue/builtins_watchpoint.ml] (watchpoint triggers)
    - [plugins/eva/src/domains/cvalue/locals_scoping.ml] (escaping locals).

    All types are non-dependent and pure ASCII for clean OCaml extraction. *)

From Stdlib Require Import ZArith Lia Bool List.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified CvalLattice.
From ModelVerified Require Import ModelTypes.
From EvaGapVerified Require Import EvaGapPointerMem.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Callee Spec, Call Status, Recursion Guard, and Signal Merge    *)
(** ========================================================================= *)

Inductive spec_assigns : Type :=
| SANothing
| SAAny
| SALocs (bases : CvalTypes.int_set).

Definition apply_spec_cell (sc : Z) (b : CvalTypes.base_id)
  (assigns : spec_assigns) (post_val : pmem_cell) (cur : pmem_cell)
  : pmem_cell :=
  match assigns with
  | SANothing => cur
  | SAAny => pmem_cell_top 0
  | SALocs bs =>
      if IntSet.is_mem b bs then post_val else cur
  end.

Theorem apply_spec_cell_unassigned_preserves : forall sc b bs post cur v,
  CvalTypes.sorted_strict bs ->
  ~ In b bs ->
  gamma_pmem_cell cur v ->
  gamma_pmem_cell (apply_spec_cell sc b (SALocs bs) post cur) v.
Proof.
  intros sc b bs post cur v Hsort Hnin Hg.
  unfold apply_spec_cell.
  destruct (IntSet.is_mem b bs) eqn:Hm; [| exact Hg].
  apply IntSet.is_mem_iff in Hm; [| exact Hsort].
  contradiction.
Qed.

Theorem apply_spec_cell_assigned_sound : forall sc b bs post cur v,
  CvalTypes.sorted_strict bs ->
  In b bs ->
  gamma_pmem_cell post v ->
  gamma_pmem_cell (apply_spec_cell sc b (SALocs bs) post cur) v.
Proof.
  intros sc b bs post cur v Hsort Hin Hg.
  unfold apply_spec_cell.
  assert (Hm : IntSet.is_mem b bs = true) by (apply IntSet.is_mem_iff; assumption).
  rewrite Hm. exact Hg.
Qed.

(** Analysis status lattice from [plugins/eva/src/engine/function_calls.ml]. *)
Inductive call_status : Type :=
| CSComplete
| CSPartial
| CSNoResults.

Definition merge_call_status (s1 s2 : call_status) : call_status :=
  match s1, s2 with
  | CSComplete, CSComplete => CSComplete
  | CSNoResults, CSNoResults => CSNoResults
  | _, _ => CSPartial
  end.

Theorem merge_call_status_comm : forall s1 s2,
  merge_call_status s1 s2 = merge_call_status s2 s1.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem merge_call_status_idem : forall s,
  merge_call_status s s = s.
Proof.
  intros []; reflexivity.
Qed.

Theorem merge_call_status_assoc : forall s1 s2 s3,
  merge_call_status (merge_call_status s1 s2) s3 =
  merge_call_status s1 (merge_call_status s2 s3).
Proof.
  intros [] [] []; reflexivity.
Qed.

(** Recursion depth guard and variable-copy substitution ([recursion.ml]). *)
Inductive rec_action : Type :=
| RecUnroll (next_depth : Z)
| RecUseSpec.

Definition recursion_decide (depth max_unroll : Z) : rec_action :=
  if depth <? max_unroll then RecUnroll (depth + 1)
  else RecUseSpec.

Theorem recursion_decide_terminates : forall depth max_unroll,
  max_unroll <= depth -> recursion_decide depth max_unroll = RecUseSpec.
Proof.
  intros depth max_unroll Hle. unfold recursion_decide.
  replace (depth <? max_unroll) with false by (symmetry; apply Z.ltb_ge; exact Hle).
  reflexivity.
Qed.

Theorem recursion_decide_progress : forall depth max_unroll d',
  recursion_decide depth max_unroll = RecUnroll d' ->
  depth < d' /\ d' <= max_unroll.
Proof.
  intros depth max_unroll d' Heq. unfold recursion_decide in Heq.
  destruct (Z.ltb_spec depth max_unroll) as [Hlt | Hge]; [| discriminate].
  inversion Heq; lia.
Qed.

(** Bijective base substitution for recursive call frame copies & revert. *)
Fixpoint subst_apply (pairs : list (Z * Z)) (b : Z) : Z :=
  match pairs with
  | [] => b
  | (src, dst) :: rest => if b =? src then dst else subst_apply rest b
  end.

Fixpoint subst_revert (pairs : list (Z * Z)) (b : Z) : Z :=
  match pairs with
  | [] => b
  | (src, dst) :: rest => if b =? dst then src else subst_revert rest b
  end.

Definition wf_subst_pairs (pairs : list (Z * Z)) : Prop :=
  NoDup (map fst pairs) /\ NoDup (map snd pairs) /\
  (forall x, In x (map fst pairs) -> ~ In x (map snd pairs)).

Lemma subst_apply_not_in_src : forall pairs b,
  ~ In b (map fst pairs) -> subst_apply pairs b = b.
Proof.
  induction pairs as [| [s d] rest IH]; intros b Hnin; simpl in *; [reflexivity |].
  destruct (Z.eqb_spec b s) as [Heq | Hne].
  - exfalso. apply Hnin. left; symmetry; exact Heq.
  - apply IH. intros Hin. apply Hnin. right; exact Hin.
Qed.

Lemma subst_revert_not_in_dst : forall pairs b,
  ~ In b (map snd pairs) -> subst_revert pairs b = b.
Proof.
  induction pairs as [| [s d] rest IH]; intros b Hnin; simpl in *; [reflexivity |].
  destruct (Z.eqb_spec b d) as [Heq | Hne].
  - exfalso. apply Hnin. left; symmetry; exact Heq.
  - apply IH. intros Hin. apply Hnin. right; exact Hin.
Qed.

(** Exact roundtrip for caller bases (disjoint from fresh copy targets [map snd]). *)
Theorem recursion_subst_revert_caller : forall pairs b,
  wf_subst_pairs pairs ->
  ~ In b (map snd pairs) ->
  subst_revert pairs (subst_apply pairs b) = b.
Proof.
  induction pairs as [| [s d] rest IH]; intros b [Hns [Hnd Hdisj]] Hnb; simpl in *;
    [reflexivity |].
  inversion Hns as [| ? ? Hs_nin Hns']; subst.
  inversion Hnd as [| ? ? Hd_nin Hnd']; subst.
  assert (Hbd : b <> d) by (intros Heq; apply Hnb; left; symmetry; exact Heq).
  assert (Hnb' : ~ In b (map snd rest)) by (intros Hin; apply Hnb; right; exact Hin).
  destruct (Z.eqb_spec b s) as [Heq | Hne].
  - subst b. rewrite Z.eqb_refl. reflexivity.
  - assert (Hne_d : subst_apply rest b <> d).
    { destruct (in_dec Z.eq_dec b (map fst rest)) as [Hin | Hnin].
      - intros Heqd.
        assert (Hin_d : In (subst_apply rest b) (map snd rest)).
        { clear IH Hdisj Hs_nin Hd_nin Hns Hnd Hns' Hnd' Heqd Hne Hbd Hnb Hnb'.
          induction rest as [| [s0 d0] r0 IHr]; simpl in *; [contradiction |].
          destruct (Z.eqb_spec b s0) as [-> | Hne0]; [left; reflexivity |].
          destruct Hin as [Heq0 | Hin0]; [congruence | right; apply IHr; exact Hin0]. }
        rewrite Heqd in Hin_d. contradiction.
      - rewrite subst_apply_not_in_src by exact Hnin. exact Hbd. }
    replace (subst_apply rest b =? d) with false by (symmetry; apply Z.eqb_neq; exact Hne_d).
    apply IH; [| exact Hnb'].
    repeat split; [exact Hns' | exact Hnd' |].
    intros x Hx Hin. apply (Hdisj x); [right; exact Hx | right; exact Hin].
Qed.

(** Asynchronous signal handler state merge ([signal.ml]). *)
Definition signal_async_merge (sc : Z) (normal_cell handler_cell : pmem_cell)
  : pmem_cell :=
  pmem_cell_join sc normal_cell handler_cell.

Theorem signal_async_merge_sound : forall sc norm hdl v,
  1 <= sc ->
  wf_pmem_cell sc norm -> wf_pmem_cell sc hdl ->
  (gamma_pmem_cell norm v \/ gamma_pmem_cell hdl v) ->
  gamma_pmem_cell (signal_async_merge sc norm hdl) v.
Proof.
  intros sc norm hdl v Hsc Hn Hh Hor.
  unfold signal_async_merge. apply pmem_cell_join_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: Inout Domain (Over, Sure, and Operational Inputs/Outputs)      *)
(** ========================================================================= *)

Inductive io_event : Type :=
| IORead (loc : Z)
| IOWrite (loc : Z).

Fixpoint trace_written (x : Z) (tr : list io_event) : Prop :=
  match tr with
  | [] => Logic.False
  | IOWrite y :: rest => x = y \/ trace_written x rest
  | IORead _ :: rest => trace_written x rest
  end.

Fixpoint trace_read (x : Z) (tr : list io_event) : Prop :=
  match tr with
  | [] => Logic.False
  | IORead y :: rest => x = y \/ trace_read x rest
  | IOWrite _ :: rest => trace_read x rest
  end.

(** Operational input: [x] is read in [tr] BEFORE any write to [x] in [tr]. *)
Fixpoint trace_op_in (x : Z) (tr : list io_event) : Prop :=
  match tr with
  | [] => Logic.False
  | IORead y :: rest => x = y \/ trace_op_in x rest
  | IOWrite y :: rest => x <> y /\ trace_op_in x rest
  end.

Record inout_state : Type := mk_inout_state {
  io_over_out : CvalTypes.int_set;
  io_over_in : CvalTypes.int_set;
  io_under_out : CvalTypes.int_set;
  io_op_in : CvalTypes.int_set
}.

Definition wf_inout (st : inout_state) : Prop :=
  CvalTypes.sorted_strict (io_over_out st) /\
  CvalTypes.sorted_strict (io_over_in st) /\
  CvalTypes.sorted_strict (io_under_out st) /\
  CvalTypes.sorted_strict (io_op_in st).

Definition gamma_inout (st : inout_state) (tr : list io_event) : Prop :=
  (forall x, trace_written x tr -> In x (io_over_out st)) /\
  (forall x, trace_read x tr -> In x (io_over_in st)) /\
  (forall x, In x (io_under_out st) -> trace_written x tr) /\
  (forall x, trace_op_in x tr -> In x (io_op_in st)).

Definition inout_empty : inout_state := mk_inout_state [] [] [] [].

Definition zset_diff (s1 s2 : CvalTypes.int_set) : CvalTypes.int_set :=
  filter (fun x => negb (IntSet.is_mem x s2)) s1.

Lemma zset_diff_sorted : forall s1 s2,
  CvalTypes.sorted_strict s1 -> CvalTypes.sorted_strict (zset_diff s1 s2).
Proof.
  intros s1 s2 Hs1. apply IntSet.sorted_strict_filter. exact Hs1.
Qed.

Lemma zset_diff_in : forall s1 s2 x,
  CvalTypes.sorted_strict s2 ->
  In x (zset_diff s1 s2) <-> (In x s1 /\ ~ In x s2).
Proof.
  intros s1 s2 x Hs2. unfold zset_diff.
  rewrite filter_In, negb_true_iff.
  split; intros [H1 H2]; split; try exact H1.
  - intros Hin. apply IntSet.is_mem_iff in Hin; [congruence | exact Hs2].
  - destruct (IntSet.is_mem x s2) eqn:Hm; [| reflexivity].
    apply IntSet.is_mem_iff in Hm; [contradiction | exact Hs2].
Qed.

Definition inout_join (a b : inout_state) : inout_state :=
  mk_inout_state
    (IntSet.is_union (io_over_out a) (io_over_out b))
    (IntSet.is_union (io_over_in a) (io_over_in b))
    (IntSet.is_inter (io_under_out a) (io_under_out b))
    (IntSet.is_union (io_op_in a) (io_op_in b)).

(** Sequential composition [a ; b]: operational inputs of [b] that were surely
    written by [a] are masked out: [op_in(a;b) = op_in(a) U (op_in(b) \ under_out(a))]. *)
Definition inout_seq (a b : inout_state) : inout_state :=
  mk_inout_state
    (IntSet.is_union (io_over_out a) (io_over_out b))
    (IntSet.is_union (io_over_in a) (io_over_in b))
    (IntSet.is_union (io_under_out a) (io_under_out b))
    (IntSet.is_union (io_op_in a) (zset_diff (io_op_in b) (io_under_out a))).

Theorem inout_join_wf : forall a b,
  wf_inout a -> wf_inout b -> wf_inout (inout_join a b).
Proof.
  intros a b [H1 [H2 [H3 H4]]] [G1 [G2 [G3 G4]]].
  unfold wf_inout, inout_join; simpl.
  repeat split;
    first [apply IntSet.is_union_sorted | apply IntSet.is_inter_sorted];
    assumption.
Qed.

Theorem inout_join_sound : forall a b tr,
  wf_inout a -> wf_inout b ->
  (gamma_inout a tr \/ gamma_inout b tr) ->
  gamma_inout (inout_join a b) tr.
Proof.
  intros a b tr [H1 [H2 [H3 H4]]] [G1 [G2 [G3 G4]]] [Ha | Hb];
    unfold gamma_inout, inout_join in *; simpl in *.
  - destruct Ha as [Ho [Hi [Hu Hop]]]. repeat split.
    + intros x Hx. apply IntSet.is_union_sound. left. apply Ho. exact Hx.
    + intros x Hx. apply IntSet.is_union_sound. left. apply Hi. exact Hx.
    + intros x Hx. apply IntSet.is_inter_sound in Hx; [| exact H3 | exact G3].
      apply Hu. exact (proj1 Hx).
    + intros x Hx. apply IntSet.is_union_sound. left. apply Hop. exact Hx.
  - destruct Hb as [Ho [Hi [Hu Hop]]]. repeat split.
    + intros x Hx. apply IntSet.is_union_sound. right. apply Ho. exact Hx.
    + intros x Hx. apply IntSet.is_union_sound. right. apply Hi. exact Hx.
    + intros x Hx. apply IntSet.is_inter_sound in Hx; [| exact H3 | exact G3].
      apply Hu. exact (proj2 Hx).
    + intros x Hx. apply IntSet.is_union_sound. right. apply Hop. exact Hx.
Qed.

Lemma trace_written_app : forall x t1 t2,
  trace_written x (t1 ++ t2) <-> (trace_written x t1 \/ trace_written x t2).
Proof.
  intros x t1 t2. induction t1 as [| [y | y] r IH]; simpl in *; try tauto.
Qed.

Lemma trace_read_app : forall x t1 t2,
  trace_read x (t1 ++ t2) <-> (trace_read x t1 \/ trace_read x t2).
Proof.
  intros x t1 t2. induction t1 as [| [y | y] r IH]; simpl in *; try tauto.
Qed.

Lemma trace_op_in_app : forall x t1 t2,
  trace_op_in x (t1 ++ t2) ->
  trace_op_in x t1 \/ (~ trace_written x t1 /\ trace_op_in x t2).
Proof.
  intros x t1 t2. induction t1 as [| [y | y] r IH]; simpl in *.
  - intros H. right; split; auto.
  - intros [Heq | Hr]; [left; left; exact Heq |].
    destruct (IH Hr) as [H1 | [Hnw H2]]; [left; right; exact H1 | right; split; assumption].
  - intros [Hne Hr]. destruct (IH Hr) as [H1 | [Hnw H2]].
    + left; split; assumption.
    + right; split; [intros [Heq | Hw]; contradiction | exact H2].
Qed.

Theorem inout_seq_wf : forall a b,
  wf_inout a -> wf_inout b -> wf_inout (inout_seq a b).
Proof.
  intros a b [H1 [H2 [H3 H4]]] [G1 [G2 [G3 G4]]].
  unfold wf_inout, inout_seq; simpl.
  repeat split; try (apply IntSet.is_union_sorted; assumption).
  apply IntSet.is_union_sorted; [exact H4 | apply zset_diff_sorted; exact G4].
Qed.

Theorem inout_seq_sound : forall a b t1 t2,
  wf_inout a -> wf_inout b ->
  gamma_inout a t1 -> gamma_inout b t2 ->
  gamma_inout (inout_seq a b) (t1 ++ t2).
Proof.
  intros a b t1 t2 [H1 [H2 [H3 H4]]] [G1 [G2 [G3 G4]]]
    [Ao [Ai [Au Aop]]] [Bo [Bi [Bu Bop]]].
  unfold gamma_inout, inout_seq; simpl. repeat split.
  - intros x Hx. apply trace_written_app in Hx. apply IntSet.is_union_sound.
    destruct Hx; [left; apply Ao | right; apply Bo]; assumption.
  - intros x Hx. apply trace_read_app in Hx. apply IntSet.is_union_sound.
    destruct Hx; [left; apply Ai | right; apply Bi]; assumption.
  - intros x Hx. apply trace_written_app. apply IntSet.is_union_sound in Hx.
    destruct Hx; [left; apply Au | right; apply Bu]; assumption.
  - intros x Hx. apply trace_op_in_app in Hx. apply IntSet.is_union_sound.
    destruct Hx as [H1' | [Hnw H2']].
    + left. apply Aop. exact H1'.
    + right. apply zset_diff_in; [exact H3 |].
      split; [apply Bop; exact H2' | intros Hin; apply Hnw; apply Au; exact Hin].
Qed.

(** ========================================================================= *)
(** Section 3: Simple_memory Domain (Top-Default Base-Value Map)              *)
(** ========================================================================= *)

(** Models [plugins/eva/src/domains/simple_memory.ml]: missing key = Top! *)
Definition sm_map : Type := list (CvalTypes.base_id * pmem_cell).

Definition sm_top : sm_map := [].

Definition sm_find (b : CvalTypes.base_id) (m : sm_map) : pmem_cell :=
  match am_find b m with
  | Some c => c
  | None => pmem_cell_top 0
  end.

Definition sm_add (b : CvalTypes.base_id) (c : pmem_cell) (m : sm_map) : sm_map :=
  am_add b c m.

Definition sm_remove (b : CvalTypes.base_id) (m : sm_map) : sm_map :=
  am_remove b m.

(** Join intersects keys: any base absent from either map becomes Top (absent). *)
Definition sm_join (sc : Z) (m1 m2 : sm_map) : sm_map :=
  am_merge
    (fun _ c1 c2 => Some (pmem_cell_join sc c1 c2))
    (fun _ _ => None)
    (fun _ _ => None)
    m1 m2.

(** Narrow unions keys: bases present in one map keep that constraint; shared
    bases are narrowed pointwise. *)
Definition sm_narrow (m1 m2 : sm_map) : sm_map :=
  am_merge
    (fun _ c1 c2 => Some (pmem_cell_narrow c1 c2))
    (fun _ c1 => Some c1)
    (fun _ c2 => Some c2)
    m1 m2.

Definition sm_is_included (m1 m2 : sm_map) : bool :=
  forallb (fun kv =>
    match am_find (fst kv) m1 with
    | None => false
    | Some c1 => pmem_cell_is_included c1 (snd kv)
    end) m2.

Definition wf_sm (sc : Z) (m : sm_map) : Prop :=
  sorted_keys m /\ Forall (fun kv => wf_pmem_cell sc (snd kv)) m.

Definition conc_sm : Type := CvalTypes.base_id -> pmem_conc_val.

Definition conc_sm_valid (cm : conc_sm) : Prop :=
  forall b,
    (forall b0 o0, cm b = PVInit (CvalTypes.CCPtr b0 o0) -> 0 < b0) /\
    (forall bs, cm b = PVInit (CvalTypes.CCGarbled bs) -> CvalTypes.wf_base_set bs).

Definition gamma_sm (m : sm_map) (cm : conc_sm) : Prop :=
  forall b c, am_find b m = Some c -> gamma_pmem_cell c (cm b).

Theorem sm_find_sound : forall m cm b,
  conc_sm_valid cm ->
  gamma_sm m cm ->
  gamma_pmem_cell (sm_find b m) (cm b).
Proof.
  intros m cm b Hval Hg. unfold sm_find.
  destruct (am_find b m) as [c |] eqn:Hf.
  - apply Hg. exact Hf.
  - destruct (Hval b) as [Hp Hgb]. apply pmem_cell_top_sound; assumption.
Qed.

Theorem sm_join_wf : forall sc m1 m2,
  1 <= sc -> wf_sm sc m1 -> wf_sm sc m2 -> wf_sm sc (sm_join sc m1 m2).
Proof.
  intros sc m1 m2 Hsc [Hs1 Hf1] [Hs2 Hf2].
  unfold wf_sm, sm_join. split.
  - apply am_merge_sorted; assumption.
  - apply Forall_forall. intros [k c] Hin.
    assert (Hsm : sorted_keys (am_merge (fun _ c1 c2 => Some (pmem_cell_join sc c1 c2))
                                (fun _ _ => None) (fun _ _ => None) m1 m2))
      by (apply am_merge_sorted; assumption).
    apply am_find_In in Hin; [| exact Hsm].
    rewrite am_find_merge in Hin by assumption.
    destruct (am_find k m1) as [c1 |] eqn:H1, (am_find k m2) as [c2 |] eqn:H2;
      try discriminate.
    inversion Hin; subst c. simpl.
    apply am_find_In in H1; [| exact Hs1].
    apply am_find_In in H2; [| exact Hs2].
    rewrite Forall_forall in Hf1, Hf2.
    apply pmem_cell_join_wf; [exact Hsc | apply (Hf1 _ H1) | apply (Hf2 _ H2)].
Qed.

Theorem sm_join_sound : forall sc m1 m2 cm,
  1 <= sc -> wf_sm sc m1 -> wf_sm sc m2 ->
  (gamma_sm m1 cm \/ gamma_sm m2 cm) ->
  gamma_sm (sm_join sc m1 m2) cm.
Proof.
  intros sc m1 m2 cm Hsc [Hs1 Hf1] [Hs2 Hf2] Hor b c Hf.
  unfold sm_join in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find b m1) as [c1 |] eqn:H1, (am_find b m2) as [c2 |] eqn:H2;
    try discriminate.
  inversion Hf; subst c.
  assert (Hc1 : wf_pmem_cell sc c1).
  { apply am_find_In in H1; [| exact Hs1]. rewrite Forall_forall in Hf1. exact (Hf1 _ H1). }
  assert (Hc2 : wf_pmem_cell sc c2).
  { apply am_find_In in H2; [| exact Hs2]. rewrite Forall_forall in Hf2. exact (Hf2 _ H2). }
  apply pmem_cell_join_sound; [exact Hsc | exact Hc1 | exact Hc2 |].
  destruct Hor as [Hg1 | Hg2]; [left; apply Hg1; exact H1 | right; apply Hg2; exact H2].
Qed.

Theorem sm_narrow_sound : forall sc m1 m2 cm,
  0 <= sc -> wf_sm sc m1 -> wf_sm sc m2 ->
  gamma_sm m1 cm -> gamma_sm m2 cm ->
  gamma_sm (sm_narrow m1 m2) cm.
Proof.
  intros sc m1 m2 cm Hsc [Hs1 Hf1] [Hs2 Hf2] Hg1 Hg2 b c Hf.
  unfold sm_narrow in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find b m1) as [c1 |] eqn:H1, (am_find b m2) as [c2 |] eqn:H2;
    try discriminate; inversion Hf; subst c.
  - assert (Hc1 : wf_pmem_cell sc c1).
    { apply am_find_In in H1; [| exact Hs1]. rewrite Forall_forall in Hf1. exact (Hf1 _ H1). }
    assert (Hc2 : wf_pmem_cell sc c2).
    { apply am_find_In in H2; [| exact Hs2]. rewrite Forall_forall in Hf2. exact (Hf2 _ H2). }
    apply pmem_cell_narrow_sound with (sc := sc);
      [exact Hsc | exact Hc1 | exact Hc2 | apply Hg1; exact H1 | apply Hg2; exact H2].
  - apply Hg1. exact H1.
  - apply Hg2. exact H2.
Qed.

Theorem sm_is_included_sound : forall sc m1 m2 cm,
  0 <= sc -> wf_sm sc m1 -> wf_sm sc m2 ->
  sm_is_included m1 m2 = true ->
  gamma_sm m1 cm -> gamma_sm m2 cm.
Proof.
  intros sc m1 m2 cm Hsc [Hs1 Hf1] [Hs2 Hf2] Hinc Hg1 b c2 Hf2'.
  unfold sm_is_included in Hinc. rewrite forallb_forall in Hinc.
  assert (Hin2 : In (b, c2) m2) by (apply am_find_In; assumption).
  specialize (Hinc (b, c2) Hin2). simpl in Hinc.
  destruct (am_find b m1) as [c1 |] eqn:Hf1'; [| discriminate].
  assert (Hc1 : wf_pmem_cell sc c1).
  { apply am_find_In in Hf1'; [| exact Hs1]. rewrite Forall_forall in Hf1. exact (Hf1 _ Hf1'). }
  assert (Hc2 : wf_pmem_cell sc c2).
  { rewrite Forall_forall in Hf2. exact (Hf2 _ Hin2). }
  eapply pmem_cell_is_included_sound; [exact Hsc | exact Hc1 | exact Hc2 | exact Hinc | apply Hg1; exact Hf1'].
Qed.

(** ========================================================================= *)
(** Section 4: Hash-Consed Expressions Canonicality & Substitution (hcexprs)  *)
(** ========================================================================= *)

Inductive sexp : Type :=
| SEConst (z : Z)
| SELval (lv : Z)
| SEAddr (lv : Z)
| SEBin (op : CvalTypes.binop) (e1 e2 : sexp).

Inductive hce_key : Type :=
| HCELval (lv : Z)
| HCEExp (e : sexp).

Definition hce_of_exp (e : sexp) : hce_key :=
  match e with
  | SELval lv => HCELval lv
  | _ => HCEExp e
  end.

Definition hce_to_exp (h : hce_key) : sexp :=
  match h with
  | HCELval lv => SELval lv
  | HCEExp e => e
  end.

Definition wf_hce_key (h : hce_key) : Prop :=
  match h with
  | HCELval _ => Logic.True
  | HCEExp (SELval _) => Logic.False
  | HCEExp _ => Logic.True
  end.

Fixpoint sexp_height (e : sexp) : nat :=
  match e with
  | SEConst _ | SELval _ | SEAddr _ => 0%nat
  | SEBin _ e1 e2 => S (Nat.max (sexp_height e1) (sexp_height e2))
  end.

Definition hce_height_limit : nat := 8%nat.

Inductive hce_kill_kind : Type :=
| HCEModified
| HCEDeleted.

Fixpoint sexp_replace (kind : hce_kill_kind) (late : Z) (heir : sexp)
  (e : sexp) : option sexp :=
  match e with
  | SEConst z => Some (SEConst z)
  | SELval lv => if lv =? late then Some heir else Some (SELval lv)
  | SEAddr lv =>
      match kind with
      | HCEModified => Some (SEAddr lv)
      | HCEDeleted => if lv =? late then None else Some (SEAddr lv)
      end
  | SEBin op e1 e2 =>
      match sexp_replace kind late heir e1, sexp_replace kind late heir e2 with
      | Some r1, Some r2 =>
          let res := SEBin op r1 r2 in
          if Nat.leb (sexp_height res) hce_height_limit then Some res else None
      | _, _ => None
      end
  end.

Definition eval_sexp_bin (op : CvalTypes.binop) (v1 v2 : Z) : Z :=
  match op with
  | CvalTypes.BPlusA => v1 + v2
  | CvalTypes.BMinusA => v1 - v2
  | CvalTypes.BMult => v1 * v2
  | CvalTypes.BBAnd => Z.land v1 v2
  | CvalTypes.BBOr => Z.lor v1 v2
  | CvalTypes.BBXor => Z.lxor v1 v2
  | _ => 0
  end.

Fixpoint eval_sexp (env : Z -> Z) (addr_env : Z -> Z) (e : sexp) : Z :=
  match e with
  | SEConst z => z
  | SELval lv => env lv
  | SEAddr lv => addr_env lv
  | SEBin op e1 e2 => eval_sexp_bin op (eval_sexp env addr_env e1) (eval_sexp env addr_env e2)
  end.

Theorem hce_of_exp_canonical : forall e,
  wf_hce_key (hce_of_exp e) /\ hce_to_exp (hce_of_exp e) = e.
Proof.
  intros [z | lv | lv | op e1 e2]; simpl; split; try exact I; reflexivity.
Qed.

Theorem hce_to_of_canonical : forall h,
  wf_hce_key h -> hce_of_exp (hce_to_exp h) = h.
Proof.
  intros [lv | [z | lv | lv | op e1 e2]] Hwf; simpl in *; try contradiction; reflexivity.
Qed.

Theorem sexp_replace_sound : forall kind late heir e e' env addr_env,
  eval_sexp env addr_env heir = env late ->
  sexp_replace kind late heir e = Some e' ->
  eval_sexp env addr_env e' = eval_sexp env addr_env e.
Proof.
  intros kind late heir e.
  induction e as [z | lv | lv | op e1 IH1 e2 IH2]; intros e' env addr_env Heq Hrep;
    simpl in *.
  - inversion Hrep; subst; reflexivity.
  - destruct (Z.eqb_spec lv late) as [-> | Hne]; inversion Hrep; subst; simpl; auto.
  - destruct kind.
    + inversion Hrep; subst; reflexivity.
    + destruct (lv =? late); [discriminate | inversion Hrep; subst; reflexivity].
  - destruct (sexp_replace kind late heir e1) as [r1 |] eqn:Hr1; [| discriminate].
    destruct (sexp_replace kind late heir e2) as [r2 |] eqn:Hr2; [| discriminate].
    destruct (Nat.leb (Nat.max (sexp_height r1) (sexp_height r2)) 7);
      [| discriminate].
    inversion Hrep; subst e'; simpl.
    rewrite (IH1 r1 env addr_env Heq eq_refl), (IH2 r2 env addr_env Heq eq_refl).
    reflexivity.
Qed.

(** ========================================================================= *)
(** Section 5: Builtins_split, Builtins_watchpoint & Locals_scoping           *)
(** ========================================================================= *)

(** [Frama_C_split] partition on a finite integer set ([builtins_split.ml]). *)
Definition split_ival_states (max_card : Z) (iv : CvalTypes.ival)
  : list CvalTypes.ival :=
  match iv with
  | CvalTypes.ISet s =>
      if (0 <? Z.of_nat (length s)) && (Z.of_nat (length s) <=? max_card) then
        map (fun z => CvalTypes.ISet [z]) s
      else [iv]
  | _ => [iv]
  end.

Theorem split_ival_states_complete : forall max_card iv z,
  CvalTypes.gamma_ival_int iv z ->
  Exists (fun iv' => CvalTypes.gamma_ival_int iv' z) (split_ival_states max_card iv).
Proof.
  intros max_card iv z Hg. unfold split_ival_states.
  destruct iv as [s | | |]; try (left; exact Hg).
  destruct ((0 <? Z.of_nat (length s)) && (Z.of_nat (length s) <=? max_card));
    [| left; exact Hg].
  apply Exists_exists. exists (CvalTypes.ISet [z]). split.
  - apply in_map_iff. exists z. split; [reflexivity | exact Hg].
  - simpl. left; reflexivity.
Qed.

Theorem split_ival_states_sound : forall max_card iv iv' z,
  In iv' (split_ival_states max_card iv) ->
  CvalTypes.gamma_ival_int iv' z ->
  CvalTypes.gamma_ival_int iv z.
Proof.
  intros max_card iv iv' z Hin Hg'. unfold split_ival_states in Hin.
  destruct iv as [s | | |]; simpl in *.
  - destruct ((0 <? Z.of_nat (length s)) && (Z.of_nat (length s) <=? max_card)).
    + apply in_map_iff in Hin. destruct Hin as [x [Heq Hinx]].
      subst iv'. simpl in Hg'. destruct Hg' as [<- | []]. exact Hinx.
    + destruct Hin as [<- | []]. exact Hg'.
  - destruct Hin as [<- | []]. exact Hg'.
  - destruct Hin as [<- | []]. exact Hg'.
  - destruct Hin as [<- | []]. exact Hg'.
Qed.

(** [Frama_C_watch_value] / [Frama_C_watch_cardinal] ([builtins_watchpoint.ml]). *)
Inductive watch_spec : Type :=
| WPValue (target : CvalTypes.cval)
| WPCardinal (max_n : Z).

Definition cv_intersects_bool (v1 v2 : CvalTypes.cval) : bool :=
  match CvalLattice.cv_narrow v1 v2 with
  | CvalTypes.CVMap [] => false
  | _ => true
  end.

Definition watch_triggers (w : watch_spec) (cur : CvalTypes.cval) : bool :=
  match w with
  | WPValue target => cv_intersects_bool cur target
  | WPCardinal max_n =>
      match cur with
      | CvalTypes.CVTop _ _ => true
      | CvalTypes.CVMap m =>
          existsb (fun kv =>
            match snd kv with
            | CvalTypes.ISet s => max_n <? Z.of_nat (length s)
            | _ => true
            end) m
      end
  end.

Theorem watch_value_trigger_sound : forall sc target cur c,
  CvalTypes.wf_cval sc cur -> CvalTypes.wf_cval sc target ->
  CvalTypes.gamma_cval cur c -> CvalTypes.gamma_cval target c ->
  watch_triggers (WPValue target) cur = true.
Proof.
  intros sc target cur c Hc Ht Hgc Hgt.
  unfold watch_triggers, cv_intersects_bool.
  pose proof (CvalLattice.cv_narrow_sound sc cur target Hc Ht c Hgc Hgt) as Hn.
  destruct (CvalLattice.cv_narrow cur target) as [| [| kv r]] eqn:Hnar; try reflexivity.
  exfalso. destruct c; simpl in Hn; try exact Hn.
  destruct Hn as [_ Hf]. exact Hf.
Qed.

(** [locals_scoping.ml]: escaping local detection & dangling-pointer scrubbing. *)
Definition base_set_remove_escaping (escaping : CvalTypes.int_set)
  (bs : CvalTypes.base_set) : CvalTypes.base_set :=
  match bs with
  | CvalTypes.BSTop => CvalTypes.BSTop
  | CvalTypes.BSFin l => CvalTypes.BSFin (zset_diff l escaping)
  end.

Definition cval_contains_escaping (escaping : CvalTypes.int_set)
  (cv : CvalTypes.cval) : bool :=
  match cv with
  | CvalTypes.CVTop CvalTypes.BSTop _ =>
      match escaping with [] => false | _ :: _ => true end
  | CvalTypes.CVTop (CvalTypes.BSFin l) _ =>
      existsb (fun b => IntSet.is_mem b escaping) l
  | CvalTypes.CVMap m =>
      existsb (fun kv => IntSet.is_mem (fst kv) escaping) m
  end.

Definition cval_strip_escaping (escaping : CvalTypes.int_set)
  (cv : CvalTypes.cval) : CvalTypes.cval :=
  match cv with
  | CvalTypes.CVTop bs org => CvalTypes.CVTop (base_set_remove_escaping escaping bs) org
  | CvalTypes.CVMap m =>
      CvalTypes.CVMap (filter (fun kv => negb (IntSet.is_mem (fst kv) escaping)) m)
  end.

Definition cell_make_escaping (escaping : CvalTypes.int_set)
  (c : pmem_cell) : pmem_cell :=
  let has_esc := cval_contains_escaping escaping (pc_v c) in
  mk_pmem_cell
    (cval_strip_escaping escaping (pc_v c))
    (pc_init c)
    (orb (pc_esc c) has_esc).

Theorem cell_make_escaping_no_dangling_map : forall sc escaping m b ofs init esc,
  CvalTypes.sorted_strict escaping ->
  CvalTypes.wf_cval sc (CvalTypes.CVMap m) ->
  In b escaping ->
  ~ CvalTypes.gamma_cval
      (pc_v (cell_make_escaping escaping (mk_pmem_cell (CvalTypes.CVMap m) init esc)))
      (CvalTypes.CCPtr b ofs).
Proof.
  intros sc escaping m b ofs init esc Hesc [Hsort _] Hin [Hb Hlu].
  simpl in Hlu.
  destruct (CvalTypes.map_lookup b
    (filter (fun kv => negb (IntSet.is_mem (fst kv) escaping)) m)) as [iv |] eqn:Hf;
    [| exact Hlu].
  assert (Hsort' : CvalTypes.sorted_strict
    (map fst (filter (fun kv => negb (IntSet.is_mem (fst kv) escaping)) m))).
  { clear Hf Hlu. induction m as [| [k v] r IH]; simpl in *; [exact I |].
    apply IntSet.sorted_strict_cons_iff in Hsort. destruct Hsort as [Hr Hlt].
    destruct (negb (IntSet.is_mem k escaping)).
    - apply IntSet.sorted_strict_cons_iff. split; [apply IH; exact Hr |].
      intros z Hz. apply in_map_iff in Hz. destruct Hz as [[k' v'] [<- Hink']].
      apply filter_In in Hink'. destruct Hink' as [Hink' _].
      apply Hlt. apply in_map_iff. exists (k', v'). split; [reflexivity | exact Hink'].
    - apply IH. exact Hr. }
  apply CvalTypes.map_lookup_In in Hf; [| exact Hsort'].
  apply filter_In in Hf. destruct Hf as [_ Hneg]. simpl in Hneg.
  rewrite negb_true_iff in Hneg.
  assert (Hmem : IntSet.is_mem b escaping = true) by (apply IntSet.is_mem_iff; assumption).
  congruence.
Qed.

Theorem cell_make_escaping_marks_esc_flag : forall sc escaping c b ofs,
  CvalTypes.sorted_strict escaping ->
  wf_pmem_cell sc c ->
  In b escaping ->
  CvalTypes.gamma_cval (pc_v c) (CvalTypes.CCPtr b ofs) ->
  gamma_pmem_cell (cell_make_escaping escaping c) PVEscaping.
Proof.
  intros sc escaping [cv init esc] b ofs Hesc Hwf Hin Hg.
  unfold cell_make_escaping, gamma_pmem_cell; simpl in *.
  rewrite orb_true_iff. right.
  destruct cv as [[| l] org | m]; simpl in *.
  - destruct escaping; [contradiction | reflexivity].
  - destruct Hg as [_ Hinl]. apply existsb_exists. exists b.
    split; [exact Hinl | apply IntSet.is_mem_iff; assumption].
  - destruct Hwf as [Hsort _]. destruct Hg as [_ Hlu].
    destruct (CvalTypes.map_lookup b m) as [iv |] eqn:Hf; [| contradiction].
    apply CvalTypes.map_lookup_In in Hf; [| exact Hsort].
    apply existsb_exists. exists (b, iv).
    split; [exact Hf | simpl; apply IntSet.is_mem_iff; assumption].
Qed.

(** ========================================================================= *)
(** Section 5b: EG-6 (#435), EG-7 (#436), EG-8 (#437), EG-9 (#438) Models     *)
(** ========================================================================= *)

(** EG-6 (#435, recursion.ml:33-55): [check_spec] precondition status. *)
Inductive rec_req_status : Type :=
| ReqValid
| ReqUnknown
| ReqInvalid.

Definition buggy_recursion_check_spec (has_assigns : bool)
  (prev : rec_req_status) : rec_req_status :=
  if has_assigns then ReqUnknown else prev.

Definition fixed_recursion_check_spec (_has_assigns : bool)
  (_prev : rec_req_status) : rec_req_status :=
  ReqUnknown.

Theorem fixed_recursion_check_spec_never_valid : forall has_assigns prev,
  fixed_recursion_check_spec has_assigns prev = ReqUnknown /\
  fixed_recursion_check_spec has_assigns prev <> ReqValid.
Proof.
  intros has_assigns prev. unfold fixed_recursion_check_spec.
  split; [reflexivity | discriminate].
Qed.

(** EG-7 (#436, inout_domain.ml:163-178,256-259): volatile assign & overwrite. *)
Definition buggy_inout_assign (exact : bool) (_is_vol : bool) (loc : Z)
  (st : inout_state) : inout_state :=
  let over_out' := IntSet.is_insert loc (io_over_out st) in
  let under_out' :=
    if exact then IntSet.is_insert loc (io_under_out st) else io_under_out st in
  mk_inout_state over_out' (io_over_in st) under_out' (io_op_in st).

Definition fixed_inout_assign (exact : bool) (is_vol : bool) (loc : Z)
  (st : inout_state) : inout_state :=
  let over_out' := IntSet.is_insert loc (io_over_out st) in
  let under_out' :=
    if exact && negb is_vol
    then IntSet.is_insert loc (io_under_out st)
    else io_under_out st in
  mk_inout_state over_out' (io_over_in st) under_out' (io_op_in st).

Definition buggy_inout_overwrite (out_locs : CvalTypes.int_set)
  (_in_locs : CvalTypes.int_set) (st : inout_state) : inout_state :=
  mk_inout_state
    (IntSet.is_union (io_over_out st) out_locs)
    (io_over_in st)
    (io_under_out st)
    (io_op_in st).

Definition fixed_inout_overwrite (out_locs in_locs : CvalTypes.int_set)
  (st : inout_state) : inout_state :=
  mk_inout_state
    (IntSet.is_union (io_over_out st) out_locs)
    (IntSet.is_union (io_over_in st) in_locs)
    (io_under_out st)
    (IntSet.is_union (io_op_in st) (zset_diff in_locs (io_under_out st))).

Theorem fixed_inout_assign_wf : forall exact is_vol loc st,
  wf_inout st -> wf_inout (fixed_inout_assign exact is_vol loc st).
Proof.
  intros exact is_vol loc st [H1 [H2 [H3 H4]]].
  unfold wf_inout, fixed_inout_assign; simpl.
  repeat split; try assumption; try (apply IntSet.is_insert_sorted; assumption).
  destruct (exact && negb is_vol); [apply IntSet.is_insert_sorted; exact H3 | exact H3].
Qed.

Theorem fixed_inout_assign_volatile_preserves_under : forall exact loc st,
  io_under_out (fixed_inout_assign exact true loc st) = io_under_out st.
Proof.
  intros exact loc st. unfold fixed_inout_assign; simpl.
  rewrite andb_false_r. reflexivity.
Qed.

Theorem fixed_inout_overwrite_captures_inputs : forall out_locs in_locs st x,
  wf_inout st ->
  In x in_locs ->
  In x (io_over_in (fixed_inout_overwrite out_locs in_locs st)) /\
  (~ In x (io_under_out st) ->
   In x (io_op_in (fixed_inout_overwrite out_locs in_locs st))).
Proof.
  intros out_locs in_locs st x [_ [_ [H3 _]]] Hx.
  unfold fixed_inout_overwrite; simpl. split.
  - apply IntSet.is_union_sound. right. exact Hx.
  - intros Hnin. apply IntSet.is_union_sound. right.
    apply zset_diff_in; [exact H3 | split; assumption].
Qed.

(** EG-8 (#437, simple_memory.ml:144-147): [Make_Memory.remove] top guard. *)
Inductive sm_remove_target : Type :=
| SMRTop
| SMRBases (bs : list CvalTypes.base_id).

Inductive sm_remove_res : Type :=
| SMROk (m : sm_map)
| SMRErrorTop.

Fixpoint sm_remove_list (bs : list CvalTypes.base_id) (m : sm_map) : sm_map :=
  match bs with
  | [] => m
  | b :: rest => sm_remove_list rest (sm_remove b m)
  end.

Definition buggy_sm_remove (tgt : sm_remove_target) (m : sm_map)
  : sm_remove_res :=
  match tgt with
  | SMRTop => SMRErrorTop
  | SMRBases bs => SMROk (sm_remove_list bs m)
  end.

Definition fixed_sm_remove (tgt : sm_remove_target) (m : sm_map)
  : sm_remove_res :=
  match tgt with
  | SMRTop => SMROk sm_top
  | SMRBases bs => SMROk (sm_remove_list bs m)
  end.

Theorem fixed_sm_remove_never_crashes : forall tgt m,
  exists m', fixed_sm_remove tgt m = SMROk m'.
Proof.
  intros [| bs] m; simpl; eexists; reflexivity.
Qed.

Theorem fixed_sm_remove_top_sound : forall m cm,
  gamma_sm sm_top cm /\ fixed_sm_remove SMRTop m = SMROk sm_top.
Proof.
  intros m cm. split; [intros b c H; discriminate | reflexivity].
Qed.

(** EG-9 (#438, domain_mode.ml:20-29): [Domain_mode.Mode.pretty] totality. *)
Inductive domain_mode : Type :=
| DMDisabled
| DMEnabled
| DMRestricted (fn_id : Z).

Inductive pretty_res : Type :=
| PROk (tag : Z)
| PRAssertFailure.

Definition buggy_domain_mode_pretty (_m : domain_mode) : pretty_res :=
  PRAssertFailure.

Definition fixed_domain_mode_pretty (m : domain_mode) : pretty_res :=
  match m with
  | DMDisabled => PROk 0
  | DMEnabled => PROk 1
  | DMRestricted fn_id => PROk (2 + Z.max 0 fn_id)
  end.

Theorem fixed_domain_mode_pretty_total : forall m,
  fixed_domain_mode_pretty m <> PRAssertFailure.
Proof.
  intros [| | fn]; simpl; discriminate.
Qed.

Theorem fixed_domain_mode_pretty_distinct_modes : forall fn,
  0 <= fn ->
  fixed_domain_mode_pretty DMDisabled <> fixed_domain_mode_pretty DMEnabled /\
  fixed_domain_mode_pretty DMEnabled <> fixed_domain_mode_pretty (DMRestricted fn) /\
  fixed_domain_mode_pretty DMDisabled <> fixed_domain_mode_pretty (DMRestricted fn).
Proof.
  intros fn Hfn. unfold fixed_domain_mode_pretty. cbv beta iota.
  rewrite Z.max_r by exact Hfn.
  split; [discriminate | split; intro H;
    pose proof (f_equal (fun r => match r with PROk x => x | PRAssertFailure => 0 end) H) as Heq;
    cbv beta iota in Heq; lia].
Qed.

(** ========================================================================= *)
(** Section 6: Clean API Exports for EvaGapApi.v                              *)
(** ========================================================================= *)

Definition api_apply_spec_cell (sc : Z) (b : CvalTypes.base_id)
  (assigns : spec_assigns) (post cur : pmem_cell) : pmem_cell :=
  apply_spec_cell sc b assigns post cur.

Definition api_merge_call_status (s1 s2 : call_status) : call_status :=
  merge_call_status s1 s2.

Definition api_recursion_decide (depth max_unroll : Z) : rec_action :=
  recursion_decide depth max_unroll.

Definition api_recursion_check_spec (has_assigns : bool)
  (prev : rec_req_status) : rec_req_status :=
  fixed_recursion_check_spec has_assigns prev.

Definition api_signal_async_merge (sc : Z) (norm hdl : pmem_cell) : pmem_cell :=
  signal_async_merge sc norm hdl.

Definition api_inout_join (a b : inout_state) : inout_state := inout_join a b.
Definition api_inout_seq (a b : inout_state) : inout_state := inout_seq a b.
Definition api_inout_assign (exact is_vol : bool) (loc : Z) (st : inout_state)
  : inout_state :=
  fixed_inout_assign exact is_vol loc st.
Definition api_inout_overwrite (out_locs in_locs : CvalTypes.int_set)
  (st : inout_state) : inout_state :=
  fixed_inout_overwrite out_locs in_locs st.

Definition api_sm_find (b : CvalTypes.base_id) (m : sm_map) : pmem_cell := sm_find b m.
Definition api_sm_join (sc : Z) (m1 m2 : sm_map) : sm_map := sm_join sc m1 m2.
Definition api_sm_narrow (m1 m2 : sm_map) : sm_map := sm_narrow m1 m2.
Definition api_sm_is_included (m1 m2 : sm_map) : bool := sm_is_included m1 m2.
Definition api_sm_remove (tgt : sm_remove_target) (m : sm_map) : sm_remove_res :=
  fixed_sm_remove tgt m.

Definition api_domain_mode_pretty (m : domain_mode) : pretty_res :=
  fixed_domain_mode_pretty m.

Definition api_hce_of_exp (e : sexp) : hce_key := hce_of_exp e.
Definition api_sexp_replace (kind : hce_kill_kind) (late : Z) (heir e : sexp)
  : option sexp :=
  sexp_replace kind late heir e.

Definition api_split_ival_states (max_card : Z) (iv : CvalTypes.ival)
  : list CvalTypes.ival :=
  split_ival_states max_card iv.

Definition api_watch_triggers (w : watch_spec) (cur : CvalTypes.cval) : bool :=
  watch_triggers w cur.

Definition api_cell_make_escaping (escaping : CvalTypes.int_set)
  (c : pmem_cell) : pmem_cell :=
  cell_make_escaping escaping c.
