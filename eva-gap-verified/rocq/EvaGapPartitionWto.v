(** * EvaGapPartitionWto: Formalization and soundness proofs for Area 3 of EvaGap_core.

    Covers remaining unmodeled Eva partitioning, widening, and CFG automata internals
    from upstream Frama-C 35.0~~dev:
    - [plugins/eva/src/partitioning/auto_loop_unroll.ml]: automatic loop unroll bound
      and exit-condition soundness, plus trace-completeness of unrolled+merged execution.
    - [plugins/eva/src/partitioning/split_return.ml]: return-value partitioning
      completeness and exact key isolation.
    - [plugins/eva/src/partitioning/per_stmt_slevel.ml] and
      [plugins/eva/src/partitioning/path_partitioning_heuristic.ml]:
      per-statement slevel stack discipline, budgeted partition merging, and
      heuristic split/merge trace preservation.
    - [plugins/eva/src/partitioning/basic_analysis/basic_{locations,access,analysis}.ml]:
      lightweight pointer-target and memory-access pre-analysis soundness.
    - [plugins/eva/src/ast/eva_automata.ml]: Bourdoncle WTO/SCC structural soundness
      (every directed cycle contains a WTO head, back-edges target enclosing heads,
      and stabilized components yield a global post-fixpoint).
    - [plugins/eva/src/utils/widen.ml]: widening hint accumulation monotonicity,
      threshold over-approximation, and finite-step stabilization bound.

    All theorems in this module are strictly axiom-free (Closed under the global context). *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Auto Loop Unroll Soundness (auto_loop_unroll.ml)               *)
(** ========================================================================= *)

(** Concrete loop trace step: each iteration increments the counter by some
    [delta] satisfying [d_lo <= delta <= d_hi]. *)
Fixpoint apply_deltas (v0 : Z) (ds : list Z) : Z :=
  match ds with
  | [] => v0
  | d :: tl => apply_deltas (v0 + d) tl
  end.

Lemma apply_deltas_app : forall v0 ds1 ds2,
  apply_deltas v0 (ds1 ++ ds2) = apply_deltas (apply_deltas v0 ds1) ds2.
Proof.
  intros v0 ds1. revert v0.
  induction ds1 as [| d tl IH]; intros v0 ds2; simpl; [reflexivity | apply IH].
Qed.

Lemma apply_deltas_lower_bound : forall v0 ds d_lo,
  (forall d, In d ds -> d_lo <= d) ->
  v0 + Z.of_nat (length ds) * d_lo <= apply_deltas v0 ds.
Proof.
  intros v0 ds d_lo. revert v0.
  induction ds as [| d tl IH]; intros v0 Hall.
  - simpl. lia.
  - assert (Hd : d_lo <= d) by (apply Hall; left; reflexivity).
    assert (Htl : forall x, In x tl -> d_lo <= x) by (intros x Hx; apply Hall; right; exact Hx).
    specialize (IH (v0 + d) Htl).
    change (apply_deltas v0 (d :: tl)) with (apply_deltas (v0 + d) tl).
    change (length (d :: tl)) with (S (length tl)).
    rewrite Nat2Z.inj_succ. nia.
Qed.

Lemma apply_deltas_upper_bound : forall v0 ds d_hi,
  (forall d, In d ds -> d <= d_hi) ->
  apply_deltas v0 ds <= v0 + Z.of_nat (length ds) * d_hi.
Proof.
  intros v0 ds d_hi. revert v0.
  induction ds as [| d tl IH]; intros v0 Hall.
  - simpl. lia.
  - assert (Hd : d <= d_hi) by (apply Hall; left; reflexivity).
    assert (Htl : forall x, In x tl -> x <= d_hi) by (intros x Hx; apply Hall; right; exact Hx).
    specialize (IH (v0 + d) Htl).
    change (apply_deltas v0 (d :: tl)) with (apply_deltas (v0 + d) tl).
    change (length (d :: tl)) with (S (length tl)).
    rewrite Nat2Z.inj_succ. nia.
Qed.

(** Ceiling division for positive denominator [d > 0] and non-negative [n >= 0]. *)
Definition ceil_div_pos (n d : Z) : Z :=
  if n <=? 0 then 0 else (n + d - 1) / d.

Lemma ceil_div_pos_nonneg : forall n d,
  0 < d -> 0 <= ceil_div_pos n d.
Proof.
  intros n d Hd. unfold ceil_div_pos.
  destruct (n <=? 0) eqn:Hn; [lia |].
  apply Z.leb_gt in Hn.
  apply Z.div_pos; lia.
Qed.

Lemma ceil_div_pos_ge : forall n d,
  0 < d -> n <= ceil_div_pos n d * d.
Proof.
  intros n d Hd. unfold ceil_div_pos.
  destruct (n <=? 0) eqn:Hn.
  - apply Z.leb_le in Hn. lia.
  - apply Z.leb_gt in Hn.
    pose proof (Z.div_mod (n + d - 1) d ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (n + d - 1) d Hd) as Hmb.
    nia.
Qed.

(** Computes a sound upper bound [k <= max_unroll] on the number of iterations
    before a counter starting in [[init_lo, init_hi]] with per-iteration delta
    in [[d_lo, d_hi]] satisfies a monotone exit threshold:
    - [exit_ge = true]: loop exits once counter [>= exit_bound] (requires [d_lo > 0]).
    - [exit_ge = false]: loop exits once counter [<= exit_bound] (requires [d_hi < 0]).
    Returns [None] if delta can be 0 or the bound exceeds [max_unroll]. *)
Definition auto_unroll_bound
  (init_lo init_hi d_lo d_hi exit_bound : Z)
  (exit_ge : bool) (max_unroll : Z) : option Z :=
  if (max_unroll <? 0) || (init_hi <? init_lo) || (d_hi <? d_lo) then None
  else if exit_ge then
    if d_lo <=? 0 then None
    else
      let k := ceil_div_pos (exit_bound - init_lo) d_lo in
      if k <=? max_unroll then Some k else None
  else
    if 0 <=? d_hi then None
    else
      let k := ceil_div_pos (init_hi - exit_bound) (- d_hi) in
      if k <=? max_unroll then Some k else None.

Theorem auto_unroll_zero_delta_rejected :
  forall init_lo init_hi d_lo d_hi exit_bound exit_ge max_unroll,
  d_lo <= 0 -> 0 <= d_hi ->
  auto_unroll_bound init_lo init_hi d_lo d_hi exit_bound exit_ge max_unroll = None.
Proof.
  intros init_lo init_hi d_lo d_hi exit_bound exit_ge max_unroll Hlo Hhi.
  unfold auto_unroll_bound.
  destruct ((max_unroll <? 0) || (init_hi <? init_lo) || (d_hi <? d_lo)); [reflexivity |].
  destruct exit_ge.
  - assert (H1 : (d_lo <=? 0) = true) by (apply Z.leb_le; lia).
    rewrite H1. reflexivity.
  - assert (H2 : (0 <=? d_hi) = true) by (apply Z.leb_le; lia).
    rewrite H2. reflexivity.
Qed.

Theorem auto_unroll_pos_bound_sound :
  forall init_lo init_hi d_lo d_hi exit_bound max_unroll k,
  auto_unroll_bound init_lo init_hi d_lo d_hi exit_bound true max_unroll = Some k ->
  0 <= k /\ k <= max_unroll /\
  forall v0 ds,
    init_lo <= v0 <= init_hi ->
    (forall d, In d ds -> d_lo <= d <= d_hi) ->
    Z.of_nat (length ds) = k ->
    exit_bound <= apply_deltas v0 ds.
Proof.
  intros init_lo init_hi d_lo d_hi exit_bound max_unroll k Hres.
  unfold auto_unroll_bound in Hres.
  destruct ((max_unroll <? 0) || (init_hi <? init_lo) || (d_hi <? d_lo)) eqn:Hbad;
    [discriminate |].
  destruct (d_lo <=? 0) eqn:Hdlo; [discriminate |].
  apply Z.leb_gt in Hdlo.
  destruct (ceil_div_pos (exit_bound - init_lo) d_lo <=? max_unroll) eqn:Hle;
    [| discriminate].
  inversion Hres; subst; clear Hres.
  apply Z.leb_le in Hle.
  pose proof (ceil_div_pos_nonneg (exit_bound - init_lo) d_lo Hdlo) as Hk0.
  pose proof (ceil_div_pos_ge (exit_bound - init_lo) d_lo Hdlo) as Hkge.
  repeat split; try lia.
  intros v0 ds [Hvlo Hvhi] Hds Hlen.
  pose proof (apply_deltas_lower_bound v0 ds d_lo (fun d Hd => proj1 (Hds d Hd))) as Hlb.
  rewrite Hlen in Hlb. lia.
Qed.

Theorem auto_unroll_neg_bound_sound :
  forall init_lo init_hi d_lo d_hi exit_bound max_unroll k,
  auto_unroll_bound init_lo init_hi d_lo d_hi exit_bound false max_unroll = Some k ->
  0 <= k /\ k <= max_unroll /\
  forall v0 ds,
    init_lo <= v0 <= init_hi ->
    (forall d, In d ds -> d_lo <= d <= d_hi) ->
    Z.of_nat (length ds) = k ->
    apply_deltas v0 ds <= exit_bound.
Proof.
  intros init_lo init_hi d_lo d_hi exit_bound max_unroll k Hres.
  unfold auto_unroll_bound in Hres.
  destruct ((max_unroll <? 0) || (init_hi <? init_lo) || (d_hi <? d_lo)) eqn:Hbad;
    [discriminate |].
  destruct (0 <=? d_hi) eqn:Hdhi; [discriminate |].
  apply Z.leb_gt in Hdhi.
  destruct (ceil_div_pos (init_hi - exit_bound) (- d_hi) <=? max_unroll) eqn:Hle;
    [| discriminate].
  inversion Hres; subst; clear Hres.
  apply Z.leb_le in Hle.
  assert (Hneg : 0 < - d_hi) by lia.
  pose proof (ceil_div_pos_nonneg (init_hi - exit_bound) (- d_hi) Hneg) as Hk0.
  pose proof (ceil_div_pos_ge (init_hi - exit_bound) (- d_hi) Hneg) as Hkge.
  repeat split; try lia.
  intros v0 ds [Hvlo Hvhi] Hds Hlen.
  pose proof (apply_deltas_upper_bound v0 ds d_hi (fun d Hd => proj2 (Hds d Hd))) as Hub.
  rewrite Hlen in Hub. nia.
Qed.

(** Trace-completeness of unrolled+merged partitioning: for any unroll limit
    [k : nat], every concrete iteration index [n : nat] maps into either an
    exact unrolled bucket [UnrollExact n] (with [n < k]) or the merged tail
    bucket [UnrollTail k] (with [k <= n]). No trace is ever dropped. *)
Inductive unroll_bucket : Type :=
| UnrollExact : nat -> unroll_bucket
| UnrollTail : nat -> unroll_bucket.

Definition assign_unroll_bucket (k n : nat) : unroll_bucket :=
  if Nat.ltb n k then UnrollExact n else UnrollTail k.

Definition gamma_unroll_bucket (b : unroll_bucket) (n : nat) : Prop :=
  match b with
  | UnrollExact i => n = i
  | UnrollTail k => (k <= n)%nat
  end.

Theorem auto_unroll_trace_completeness : forall k n,
  gamma_unroll_bucket (assign_unroll_bucket k n) n.
Proof.
  intros k n. unfold assign_unroll_bucket, gamma_unroll_bucket.
  destruct (Nat.ltb n k) eqn:Hlt.
  - reflexivity.
  - apply Nat.ltb_ge in Hlt. exact Hlt.
Qed.

(** ========================================================================= *)
(** Section 2: Split-Return Value Partitioning Completeness (split_return.ml) *)
(** ========================================================================= *)

Inductive split_return_mode : Type :=
| SRNone : split_return_mode
| SRFull : split_return_mode
| SRValues : list Z -> split_return_mode.

Inductive split_bucket : Type :=
| SBExact : Z -> split_bucket
| SBOther : list Z -> split_bucket
| SBAll : split_bucket.

Definition gamma_split_bucket (b : split_bucket) (v : Z) : Prop :=
  match b with
  | SBExact k => v = k
  | SBOther ks => ~ In v ks
  | SBAll => True
  end.

Fixpoint z_in_list (v : Z) (ks : list Z) : bool :=
  match ks with
  | [] => false
  | k :: tl => if Z.eqb v k then true else z_in_list v tl
  end.

Lemma z_in_list_iff : forall v ks,
  z_in_list v ks = true <-> In v ks.
Proof.
  intros v ks. induction ks as [| k tl IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (Z.eqb_spec v k) as [-> | Hneq].
    + split; [intros _; left; reflexivity | intros _; reflexivity].
    + rewrite IH. split; [intros Hin; right; exact Hin | intros [Heq | Hin]; [congruence | exact Hin]].
Qed.

Definition split_return_classify (mode : split_return_mode) (v : Z) : split_bucket :=
  match mode with
  | SRNone => SBAll
  | SRFull => SBExact v
  | SRValues ks => if z_in_list v ks then SBExact v else SBOther ks
  end.

Theorem split_return_classify_complete : forall mode v,
  gamma_split_bucket (split_return_classify mode v) v.
Proof.
  intros mode v. destruct mode as [| | ks]; simpl.
  - exact I.
  - reflexivity.
  - destruct (z_in_list v ks) eqn:Hin; simpl.
    + reflexivity.
    + intro Hcontra. apply z_in_list_iff in Hcontra. congruence.
Qed.

(** Abstract interval splitting for return values: produces singleton buckets for
    each key in [ks] that lies inside [[lo, hi]], plus a residual bucket covering
    all remaining values in [[lo, hi]]. *)
Record z_itv : Type := mk_z_itv {
  zi_lo : Z;
  zi_hi : Z;
}.

Definition gamma_z_itv (i : z_itv) (v : Z) : Prop :=
  zi_lo i <= v <= zi_hi i.

Fixpoint split_return_extract_keys (lo hi : Z) (ks : list Z) : list z_itv :=
  match ks with
  | [] => []
  | k :: tl =>
      if (lo <=? k) && (k <=? hi)
      then mk_z_itv k k :: split_return_extract_keys lo hi tl
      else split_return_extract_keys lo hi tl
  end.

Definition split_return_abstract (mode : split_return_mode) (i : z_itv) : list z_itv :=
  if zi_hi i <? zi_lo i then []
  else
    match mode with
    | SRNone => [i]
    | SRFull => [i]
    | SRValues ks => i :: split_return_extract_keys (zi_lo i) (zi_hi i) ks
    end.

Theorem split_return_abstract_complete : forall mode i v,
  gamma_z_itv i v ->
  exists b, In b (split_return_abstract mode i) /\ gamma_z_itv b v.
Proof.
  intros mode [lo hi] v [Hlo Hhi]. unfold split_return_abstract; simpl in *.
  assert (Hok : (hi <? lo) = false) by (apply Z.ltb_ge; lia).
  rewrite Hok.
  destruct mode as [| | ks]; exists (mk_z_itv lo hi); split; simpl;
    try (left; reflexivity); unfold gamma_z_itv; simpl; lia.
Qed.

Lemma split_return_extract_keys_mem : forall lo hi ks k,
  In k ks -> lo <= k <= hi ->
  In (mk_z_itv k k) (split_return_extract_keys lo hi ks).
Proof.
  intros lo hi ks k. induction ks as [| x tl IH]; simpl; [intros [] |].
  intros [-> | Hin] [Hlo Hhi].
  - assert (H1 : (lo <=? k) = true) by (apply Z.leb_le; exact Hlo).
    assert (H2 : (k <=? hi) = true) by (apply Z.leb_le; exact Hhi).
    rewrite H1, H2; simpl. left; reflexivity.
  - destruct ((lo <=? x) && (x <=? hi)); [right |]; apply IH; auto.
Qed.

Theorem split_return_keys_isolated : forall ks i k,
  zi_lo i <= zi_hi i ->
  In k ks ->
  gamma_z_itv i k ->
  In (mk_z_itv k k) (split_return_abstract (SRValues ks) i).
Proof.
  intros ks [lo hi] k Hwf Hin Hgam. unfold split_return_abstract; simpl in *.
  assert (Hok : (hi <? lo) = false) by (apply Z.ltb_ge; lia).
  rewrite Hok. right. apply split_return_extract_keys_mem; assumption.
Qed.

(** ========================================================================= *)
(** Section 3: Per-Stmt Slevel & Path-Partitioning Heuristic Soundness        *)
(** (per_stmt_slevel.ml, path_partitioning_heuristic.ml)                      *)
(** ========================================================================= *)

Inductive slevel_dir : Type :=
| SDNone : slevel_dir
| SDMerge : slevel_dir
| SDLocal : Z -> slevel_dir
| SDFull : Z -> slevel_dir
| SDDefault : slevel_dir.

Definition slevel_step (st : list Z) (d : slevel_dir) : option (list Z * Z * bool) :=
  match d with
  | SDNone =>
      match st with
      | [] => None
      | cur :: _ => Some (st, cur, false)
      end
  | SDMerge =>
      match st with
      | [] => None
      | cur :: _ => Some (st, cur, true)
      end
  | SDLocal n =>
      if n <? 0 then None else Some (n :: st, n, false)
  | SDFull cap =>
      if cap <? 0 then None else Some (cap :: st, cap, false)
  | SDDefault =>
      match st with
      | [] => None
      | [_] => None
      | _ :: cur :: tl => Some (cur :: tl, cur, false)
      end
  end.

Theorem slevel_balanced_push_pop : forall st n,
  0 <= n ->
  st <> [] ->
  match slevel_step st (SDLocal n) with
  | Some (st1, eff1, m1) =>
      eff1 = n /\ m1 = false /\
      match slevel_step st1 SDDefault with
      | Some (st2, eff2, m2) =>
          st2 = st /\ m2 = false /\
          match st with
          | [] => False
          | cur :: _ => eff2 = cur
          end
      | None => False
      end
  | None => False
  end.
Proof.
  intros st n Hn Hne. destruct st as [| cur tl]; [contradiction |].
  unfold slevel_step.
  assert (Hneg : (n <? 0) = false) by (apply Z.ltb_ge; exact Hn).
  rewrite Hneg. repeat split; reflexivity.
Qed.

Theorem slevel_underflow_detected : forall base_slevel,
  slevel_step [base_slevel] SDDefault = None.
Proof.
  intro base_slevel. reflexivity.
Qed.

(** Budgeted trace-partition insertion over an abstract interval store:
    when the store has fewer than [cap] entries, keep the new state separate;
    otherwise merge it via [z_itv_join] into the head bucket (or make it the
    sole bucket when [cap = 0]). *)
Definition z_itv_join (a b : z_itv) : z_itv :=
  mk_z_itv (Z.min (zi_lo a) (zi_lo b)) (Z.max (zi_hi a) (zi_hi b)).

Lemma z_itv_join_sound_l : forall a b v,
  gamma_z_itv a v -> gamma_z_itv (z_itv_join a b) v.
Proof.
  intros [la ha] [lb hb] v [Hl Hh]. unfold z_itv_join, gamma_z_itv in *; simpl in *. lia.
Qed.

Lemma z_itv_join_sound_r : forall a b v,
  gamma_z_itv b v -> gamma_z_itv (z_itv_join a b) v.
Proof.
  intros [la ha] [lb hb] v [Hl Hh]. unfold z_itv_join, gamma_z_itv in *; simpl in *. lia.
Qed.

Definition gamma_partition (ps : list z_itv) (v : Z) : Prop :=
  exists a, In a ps /\ gamma_z_itv a v.

Definition partition_insert_budgeted (cap : nat) (ps : list z_itv) (a : z_itv) : list z_itv :=
  if Nat.ltb (length ps) cap then a :: ps
  else
    match ps with
    | [] => [a]
    | hd :: tl => z_itv_join hd a :: tl
    end.

Theorem partition_budget_never_drops_trace : forall cap ps a v,
  (gamma_partition ps v \/ gamma_z_itv a v) ->
  gamma_partition (partition_insert_budgeted cap ps a) v.
Proof.
  intros cap ps a v Hor. unfold partition_insert_budgeted.
  destruct (Nat.ltb (length ps) cap).
  - destruct Hor as [[x [Hin Hgam]] | Hgam].
    + exists x; split; [right; exact Hin | exact Hgam].
    + exists a; split; [left; reflexivity | exact Hgam].
  - destruct ps as [| hd tl].
    + destruct Hor as [[x [[] _]] | Hgam].
      exists a; split; [left; reflexivity | exact Hgam].
    + destruct Hor as [[x [[<- | Hin] Hgam]] | Hgam].
      * exists (z_itv_join hd a); split;
          [left; reflexivity | apply z_itv_join_sound_l; exact Hgam].
      * exists x; split; [right; exact Hin | exact Hgam].
      * exists (z_itv_join hd a); split;
          [left; reflexivity | apply z_itv_join_sound_r; exact Hgam].
Qed.

Theorem partition_budget_respects_cap : forall cap ps a,
  (1 <= cap)%nat ->
  (length ps <= cap)%nat ->
  (length (partition_insert_budgeted cap ps a) <= cap)%nat.
Proof.
  intros cap ps a Hcap Hlen. unfold partition_insert_budgeted.
  destruct (Nat.ltb (length ps) cap) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. simpl. lia.
  - destruct ps; simpl in *; lia.
Qed.

(** Path-partitioning heuristic decision: [keep_separate = true] preserves both
    abstract states, [false] merges them. Sound for EVERY heuristic choice. *)
Definition pph_apply_decision (keep_separate : bool) (a1 a2 : z_itv) : list z_itv :=
  if keep_separate then [a1; a2] else [z_itv_join a1 a2].

Theorem pph_heuristic_sound : forall keep_separate a1 a2 v,
  (gamma_z_itv a1 v \/ gamma_z_itv a2 v) ->
  gamma_partition (pph_apply_decision keep_separate a1 a2) v.
Proof.
  intros keep_separate a1 a2 v Hor. unfold pph_apply_decision.
  destruct keep_separate.
  - destruct Hor as [H1 | H2].
    + exists a1; split; [left; reflexivity | exact H1].
    + exists a2; split; [right; left; reflexivity | exact H2].
  - exists (z_itv_join a1 a2); split; [left; reflexivity |].
    destruct Hor as [H1 | H2];
      [apply z_itv_join_sound_l | apply z_itv_join_sound_r]; exact ltac:(assumption).
Qed.

(** ========================================================================= *)
(** Section 4: Basic Pre-Analysis Soundness (basic_locations/access/analysis) *)
(** ========================================================================= *)

Inductive basic_loc : Type :=
| BLVar : Z -> basic_loc
| BLHeap : Z -> basic_loc
| BLInputMem : basic_loc.

Definition basic_loc_eqb (x y : basic_loc) : bool :=
  match x, y with
  | BLVar a, BLVar b => Z.eqb a b
  | BLHeap a, BLHeap b => Z.eqb a b
  | BLInputMem, BLInputMem => true
  | _, _ => false
  end.

Lemma basic_loc_eqb_spec : forall x y,
  basic_loc_eqb x y = true <-> x = y.
Proof.
  intros [a | a | ] [b | b | ]; simpl;
    try (split; [discriminate | discriminate]);
    try (split; [intros _; reflexivity | intros _; reflexivity]);
    (rewrite Z.eqb_eq; split; [intro H; subst; reflexivity | intro H; inversion H; reflexivity]).
Qed.

Fixpoint bl_mem (x : basic_loc) (l : list basic_loc) : bool :=
  match l with
  | [] => false
  | y :: tl => if basic_loc_eqb x y then true else bl_mem x tl
  end.

Lemma bl_mem_iff : forall x l,
  bl_mem x l = true <-> In x l.
Proof.
  intros x l. induction l as [| y tl IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (basic_loc_eqb x y) eqn:Heq.
    + apply basic_loc_eqb_spec in Heq; subst.
      split; [intros _; left; reflexivity | intros _; reflexivity].
    + rewrite IH. split; [intros Hin; right; exact Hin |].
      intros [-> | Hin]; [| exact Hin].
      pose proof (proj2 (basic_loc_eqb_spec x x) eq_refl) as Hrr. congruence.
Qed.

Definition bl_union (l1 l2 : list basic_loc) : list basic_loc :=
  l1 ++ l2.

Lemma bl_union_iff : forall x l1 l2,
  In x (bl_union l1 l2) <-> In x l1 \/ In x l2.
Proof.
  intros x l1 l2. unfold bl_union. apply in_app_iff.
Qed.

Definition bl_subset (l1 l2 : list basic_loc) : bool :=
  forallb (fun x => bl_mem x l2) l1.

Lemma bl_subset_spec : forall l1 l2,
  bl_subset l1 l2 = true <-> (forall x, In x l1 -> In x l2).
Proof.
  intros l1 l2. unfold bl_subset. rewrite forallb_forall.
  split; intros H x Hx; apply bl_mem_iff; apply H; exact Hx.
Qed.

(** Pointer-target map: association list from [basic_loc] to target sets. *)
Definition pt_map : Type := list (basic_loc * list basic_loc).

Fixpoint pt_lookup (k : basic_loc) (m : pt_map) : list basic_loc :=
  match m with
  | [] => []
  | (k', vs) :: tl => if basic_loc_eqb k k' then vs else pt_lookup k tl
  end.

Fixpoint pt_set (k : basic_loc) (vs : list basic_loc) (m : pt_map) : pt_map :=
  match m with
  | [] => [(k, vs)]
  | (k', vs') :: tl =>
      if basic_loc_eqb k k' then (k, vs) :: tl
      else (k', vs') :: pt_set k vs tl
  end.

Lemma pt_lookup_set_same : forall k vs m,
  pt_lookup k (pt_set k vs m) = vs.
Proof.
  intros k vs m. induction m as [| [k' vs'] tl IH]; simpl.
  - rewrite (proj2 (basic_loc_eqb_spec k k) eq_refl). reflexivity.
  - destruct (basic_loc_eqb k k') eqn:Heq; simpl.
    + rewrite (proj2 (basic_loc_eqb_spec k k) eq_refl). reflexivity.
    + rewrite Heq. exact IH.
Qed.

Lemma pt_lookup_set_other : forall k1 k2 vs m,
  k1 <> k2 ->
  pt_lookup k1 (pt_set k2 vs m) = pt_lookup k1 m.
Proof.
  intros k1 k2 vs m Hneq. induction m as [| [k' vs'] tl IH]; simpl.
  - destruct (basic_loc_eqb k1 k2) eqn:Heq; [| reflexivity].
    apply basic_loc_eqb_spec in Heq; contradiction.
  - destruct (basic_loc_eqb k2 k') eqn:Heq2; simpl.
    + apply basic_loc_eqb_spec in Heq2; subst k'.
      destruct (basic_loc_eqb k1 k2) eqn:Heq1; [| reflexivity].
      apply basic_loc_eqb_spec in Heq1; contradiction.
    + destruct (basic_loc_eqb k1 k') eqn:Heq1; [reflexivity | exact IH].
Qed.

(** Pointwise join of two pointer-target maps. *)
Fixpoint pt_join (m1 m2 : pt_map) : pt_map :=
  match m1 with
  | [] => m2
  | (k, vs) :: tl =>
      let rest := pt_join tl m2 in
      pt_set k (bl_union vs (pt_lookup k rest)) rest
  end.

Theorem pt_join_sound_r : forall m1 m2 k x,
  In x (pt_lookup k m2) ->
  In x (pt_lookup k (pt_join m1 m2)).
Proof.
  intros m1. induction m1 as [| [k' vs] tl IH]; intros m2 k x Hin; simpl.
  - exact Hin.
  - destruct (basic_loc_eqb k k') eqn:Heq.
    + apply basic_loc_eqb_spec in Heq; subst k'.
      rewrite pt_lookup_set_same.
      apply bl_union_iff. right. apply IH. exact Hin.
    + assert (Hneq : k <> k') by (intro H; subst; rewrite (proj2 (basic_loc_eqb_spec k' k') eq_refl) in Heq; discriminate).
      rewrite pt_lookup_set_other; [| exact Hneq].
      apply IH. exact Hin.
Qed.

Theorem pt_join_sound_l : forall m1 m2 k x,
  In x (pt_lookup k m1) ->
  In x (pt_lookup k (pt_join m1 m2)).
Proof.
  intros m1. induction m1 as [| [k' vs] tl IH]; intros m2 k x Hin; simpl in *.
  - contradiction.
  - destruct (basic_loc_eqb k k') eqn:Heq.
    + apply basic_loc_eqb_spec in Heq; subst k'.
      rewrite pt_lookup_set_same.
      apply bl_union_iff. left. exact Hin.
    + assert (Hneq : k <> k') by (intro H; subst; rewrite (proj2 (basic_loc_eqb_spec k' k') eq_refl) in Heq; discriminate).
      rewrite pt_lookup_set_other; [| exact Hneq].
      apply IH. exact Hin.
Qed.

(** Inclusion check matching [PtrTargets.widen] in [basic_analysis.ml]. *)
Definition pt_included (m_sub m_sup : pt_map) : bool :=
  forallb (fun kv => bl_subset (snd kv) (pt_lookup (fst kv) m_sup)) m_sub.

(** Checks if [m2] is already included in [m1] (fixpoint reached). *)
Definition pt_widen_is_fixpoint (m1 m2 : pt_map) : bool :=
  pt_included m2 m1.

Theorem pt_included_sound : forall m_sub m_sup,
  pt_included m_sub m_sup = true ->
  forall k x, In x (pt_lookup k m_sub) -> In x (pt_lookup k m_sup).
Proof.
  intros m_sub m_sup Hinc.
  unfold pt_included in Hinc. rewrite forallb_forall in Hinc.
  induction m_sub as [| [k' vs] tl IH]; intros k x Hin; simpl in *.
  - contradiction.
  - destruct (basic_loc_eqb k k') eqn:Heq.
    + apply basic_loc_eqb_spec in Heq; subst k'.
      specialize (Hinc (k, vs) (or_introl eq_refl)). simpl in Hinc.
      exact (proj1 (bl_subset_spec _ _) Hinc x Hin).
    + apply IH; [| exact Hin].
      intros kv Hkv. apply Hinc. right. exact Hkv.
Qed.

(** Assignment transfer matching [PtrTargets.do_assignment] in [basic_analysis.ml]. *)
Definition pt_do_assignment
  (alloc_stmt : option Z) (weak_update : bool)
  (target_locs : list basic_loc) (ml : basic_loc) (pt : pt_map) : pt_map :=
  let base_targets :=
    match ml, weak_update with
    | BLVar _, false => target_locs
    | _, _ => bl_union target_locs (pt_lookup ml pt)
    end in
  let final_targets :=
    match alloc_stmt with
    | None => base_targets
    | Some sid => BLHeap sid :: base_targets
    end in
  pt_set ml final_targets pt.

Theorem pt_do_assignment_contains_targets : forall alloc weak targets ml pt x,
  In x targets ->
  In x (pt_lookup ml (pt_do_assignment alloc weak targets ml pt)).
Proof.
  intros alloc weak targets ml pt x Hin.
  unfold pt_do_assignment. rewrite pt_lookup_set_same.
  destruct alloc as [sid |]; [right |];
    destruct ml, weak; try exact Hin; apply bl_union_iff; left; exact Hin.
Qed.

Theorem pt_do_assignment_weak_preserves_old : forall alloc weak targets ml pt x,
  (weak = true \/ match ml with BLVar _ => False | _ => True end) ->
  In x (pt_lookup ml pt) ->
  In x (pt_lookup ml (pt_do_assignment alloc weak targets ml pt)).
Proof.
  intros alloc weak targets ml pt x Hweak Hin.
  unfold pt_do_assignment. rewrite pt_lookup_set_same.
  destruct alloc as [sid |]; [right |];
    destruct ml, weak;
    try (apply bl_union_iff; right; exact Hin);
    destruct Hweak as [H1 | H2]; try discriminate; contradiction.
Qed.

Theorem pt_do_assignment_alloc_included : forall sid weak targets ml pt,
  In (BLHeap sid) (pt_lookup ml (pt_do_assignment (Some sid) weak targets ml pt)).
Proof.
  intros sid weak targets ml pt.
  unfold pt_do_assignment. rewrite pt_lookup_set_same. left. reflexivity.
Qed.

(** Bounded transitive pointer-target closure matching [Basic_locations.recursive_locs]. *)
Fixpoint pt_step_locs (pt : pt_map) (locs : list basic_loc) : list basic_loc :=
  match locs with
  | [] => []
  | ml :: tl => bl_union (pt_lookup ml pt) (pt_step_locs pt tl)
  end.

Fixpoint recursive_locs_fuel (fuel : nat) (pt : pt_map) (locs : list basic_loc) : list basic_loc :=
  match fuel with
  | O => locs
  | S fuel' => recursive_locs_fuel fuel' pt (bl_union locs (pt_step_locs pt locs))
  end.

Theorem recursive_locs_contains_init : forall fuel pt locs x,
  In x locs ->
  In x (recursive_locs_fuel fuel pt locs).
Proof.
  intro fuel. induction fuel as [| f IH]; intros pt locs x Hin; simpl.
  - exact Hin.
  - apply IH. apply bl_union_iff. left. exact Hin.
Qed.

Lemma pt_step_locs_sound : forall pt locs ml x,
  In ml locs -> In x (pt_lookup ml pt) -> In x (pt_step_locs pt locs).
Proof.
  intros pt locs ml x. induction locs as [| h tl IH]; simpl; [intros [] |].
  intros [-> | Hin] Hx; apply bl_union_iff.
  - left; exact Hx.
  - right; apply IH; assumption.
Qed.

Theorem recursive_locs_one_step_sound : forall fuel pt locs ml x,
  In ml locs -> In x (pt_lookup ml pt) ->
  In x (recursive_locs_fuel (S fuel) pt locs).
Proof.
  intros fuel pt locs ml x Hin Hx. simpl.
  apply recursive_locs_contains_init.
  apply bl_union_iff. right. apply pt_step_locs_sound with (ml := ml); assumption.
Qed.

(** Edge memory accesses matching [Basic_access.mem_access]. *)
Inductive basic_access : Type :=
| BAReads : basic_loc -> basic_access
| BAWritesTo : basic_loc -> bool -> basic_access.

Definition basic_edge_accesses
  (written : list basic_loc) (partial : bool) (read : list basic_loc) : list basic_access :=
  map (fun ml => BAWritesTo ml partial) written ++ map BAReads read.

Theorem basic_edge_accesses_write_complete : forall written partial read ml,
  In ml written ->
  In (BAWritesTo ml partial) (basic_edge_accesses written partial read).
Proof.
  intros written partial read ml Hin. unfold basic_edge_accesses.
  apply in_or_app. left. apply (in_map (fun m => BAWritesTo m partial) written ml Hin).
Qed.

Theorem basic_edge_accesses_read_complete : forall written partial read ml,
  In ml read ->
  In (BAReads ml) (basic_edge_accesses written partial read).
Proof.
  intros written partial read ml Hin. unfold basic_edge_accesses.
  apply in_or_app. right. apply in_map. exact Hin.
Qed.

(** ========================================================================= *)
(** Section 5: Bourdoncle WTO / SCC Structural Soundness (eva_automata.ml)    *)
(** ========================================================================= *)

(** Priority function matching [Eva_automata.wto_priority]. *)
Inductive eva_vertex_kind : Type :=
| EVLoopHead : eva_vertex_kind
| EVStmtStart : eva_vertex_kind
| EVInternal : eva_vertex_kind.

Definition eva_wto_priority (k : eva_vertex_kind) : Z :=
  match k with
  | EVLoopHead => 1
  | EVStmtStart => 1
  | EVInternal => 0
  end.

Theorem eva_wto_priority_bounded : forall k,
  0 <= eva_wto_priority k <= 1.
Proof.
  intros []; simpl; lia.
Qed.

Theorem eva_wto_priority_loop_head_maximal : forall k,
  eva_wto_priority k <= eva_wto_priority EVLoopHead.
Proof.
  intros []; simpl; lia.
Qed.

(** Bourdoncle Weak Topological Ordering (WTO) tree structure. *)
Unset Elimination Schemes.
Inductive wto_elem : Type :=
| WNode : Z -> wto_elem
| WComp : Z -> list wto_elem -> wto_elem.
Set Elimination Schemes.

Definition wto : Type := list wto_elem.

Fixpoint wto_elem_flatten (e : wto_elem) : list Z :=
  match e with
  | WNode v => [v]
  | WComp h body => h :: flat_map wto_elem_flatten body
  end.

Definition wto_flatten (w : wto) : list Z :=
  flat_map wto_elem_flatten w.

Fixpoint wto_elem_heads (e : wto_elem) : list Z :=
  match e with
  | WNode _ => []
  | WComp h body => h :: flat_map wto_elem_heads body
  end.

Definition wto_heads (w : wto) : list Z :=
  flat_map wto_elem_heads w.

(** Computes the enclosing WTO head stack for a target vertex [v], matching
    [Eva_automata.build_wto_index] (innermost head first). *)
Fixpoint wto_elem_index (acc : list Z) (target : Z) (e : wto_elem) : option (list Z) :=
  match e with
  | WNode v => if Z.eqb v target then Some acc else None
  | WComp h body =>
      let acc' := h :: acc in
      if Z.eqb h target then Some acc'
      else
        (fix find_in (l : list wto_elem) : option (list Z) :=
           match l with
           | [] => None
           | x :: xs =>
               match wto_elem_index acc' target x with
               | Some idx => Some idx
               | None => find_in xs
               end
           end) body
  end.

Fixpoint wto_index_of (w : wto) (target : Z) : option (list Z) :=
  match w with
  | [] => None
  | e :: es =>
      match wto_elem_index [] target e with
      | Some idx => Some idx
      | None => wto_index_of es target
      end
  end.

Lemma wto_elem_index_in_heads : forall target e acc idx h,
  wto_elem_index acc target e = Some idx ->
  In h idx ->
  In h acc \/ In h (wto_elem_heads e).
Proof.
  intro target.
  fix IH 1.
  intros [v | hd body] acc idx h Hres Hin; simpl in *.
  - destruct (Z.eqb v target); [| discriminate].
    inversion Hres; subst. left; exact Hin.
  - destruct (Z.eqb hd target) eqn:Hhd.
    + inversion Hres; subst.
      destruct Hin as [-> | Hacc]; [right; left; reflexivity | left; exact Hacc].
    + induction body as [| b bs IHb]; [discriminate |].
      destruct (wto_elem_index (hd :: acc) target b) as [idx' |] eqn:Hb.
      * inversion Hres; subst idx'.
        destruct (IH b (hd :: acc) idx h Hb Hin) as [[-> | Hacc] | Hhead].
        -- right; left; reflexivity.
        -- left; exact Hacc.
        -- right; right. apply in_or_app. left; exact Hhead.
      * destruct (IHb Hres) as [Hacc | [-> | Hbs]].
        -- left; exact Hacc.
        -- right; left; reflexivity.
        -- right; right. apply in_or_app. right; exact Hbs.
Qed.

Theorem wto_index_contains_only_heads : forall w target idx h,
  wto_index_of w target = Some idx ->
  In h idx ->
  In h (wto_heads w).
Proof.
  intros w target idx h. induction w as [| e es IH]; simpl; [discriminate |].
  destruct (wto_elem_index [] target e) as [idx' |] eqn:He.
  - intros Hres Hin. inversion Hres; subst idx'.
    destruct (wto_elem_index_in_heads target e [] idx h He Hin) as [[] | Hhd].
    apply in_or_app. left; exact Hhd.
  - intros Hres Hin. apply in_or_app. right. apply IH; assumption.
Qed.

(** Position of vertex [v] in a flattened list [l] (0-indexed). *)
Fixpoint list_pos (v : Z) (l : list Z) : option nat :=
  match l with
  | [] => None
  | x :: tl =>
      if Z.eqb x v then Some 0%nat
      else
        match list_pos v tl with
        | Some n => Some (S n)
        | None => None
        end
  end.

Lemma list_pos_in : forall v l,
  In v l -> exists p, list_pos v l = Some p.
Proof.
  intros v l. induction l as [| x tl IH]; simpl; [intros [] |].
  intros [-> | Hin].
  - rewrite Z.eqb_refl. exists 0%nat; reflexivity.
  - destruct (Z.eqb x v).
    + exists 0%nat; reflexivity.
    + destruct (IH Hin) as [p Hp]. rewrite Hp. exists (S p); reflexivity.
Qed.

Lemma list_pos_some_in : forall v l p,
  list_pos v l = Some p -> In v l.
Proof.
  intros v l. induction l as [| x tl IH]; intros p Hp; simpl in *; [discriminate |].
  destruct (Z.eqb_spec x v) as [-> | Hneq].
  - left; reflexivity.
  - destruct (list_pos v tl) as [p' |] eqn:Htl; [| discriminate].
    right. exact (IH p' eq_refl).
Qed.

(** Bourdoncle WTO well-formedness over a directed graph [edges]:
    1. Every vertex in [wto_flatten w] is unique.
    2. For every edge [(u, v)] in [edges] whose endpoints lie in [w], whenever
       [pos(v) <= pos(u)] (a feedback / back-edge), [v] lies in [wto_index_of w u]
       (and therefore [v] is a WTO head enclosing [u]). *)
Definition wf_bourdoncle_wto (edges : list (Z * Z)) (w : wto) : Prop :=
  NoDup (wto_flatten w) /\
  forall u v pu pv,
    In (u, v) edges ->
    list_pos u (wto_flatten w) = Some pu ->
    list_pos v (wto_flatten w) = Some pv ->
    (pv <= pu)%nat ->
    exists idx, wto_index_of w u = Some idx /\ In v idx.

Theorem wto_back_edge_targets_head : forall edges w u v pu pv,
  wf_bourdoncle_wto edges w ->
  In (u, v) edges ->
  list_pos u (wto_flatten w) = Some pu ->
  list_pos v (wto_flatten w) = Some pv ->
  (pv <= pu)%nat ->
  In v (wto_heads w).
Proof.
  intros edges w u v pu pv [_ Hback] Hedge Hpu Hpv Hle.
  destruct (Hback u v pu pv Hedge Hpu Hpv Hle) as [idx [Hidx Hin]].
  eapply wto_index_contains_only_heads; eassumption.
Qed.

(** Directed path predicate: [is_cycle_edges edges vs] holds when every consecutive
    pair in [vs] (wrapping around from the last element back to the head) is a
    directed edge in [edges]. *)
Fixpoint chain_edges (edges : list (Z * Z)) (u : Z) (rest : list Z) (last_target : Z) : Prop :=
  match rest with
  | [] => In (u, last_target) edges
  | v :: tl => In (u, v) edges /\ chain_edges edges v tl last_target
  end.

Definition is_directed_cycle (edges : list (Z * Z)) (cyc : list Z) : Prop :=
  match cyc with
  | [] => False
  | v0 :: rest => chain_edges edges v0 rest v0
  end.

(** Helper: every vertex in a non-empty cycle has an incoming edge from another
    vertex in the cycle. *)
Lemma chain_edges_has_pred : forall edges u rest t x,
  chain_edges edges u rest t ->
  In x (rest ++ [t]) ->
  exists p, In p (u :: rest) /\ In (p, x) edges.
Proof.
  intros edges u rest. revert u.
  induction rest as [| v tl IH]; intros u t x Hch Hin; simpl in *.
  - destruct Hin as [<- | []].
    exists u; split; [left; reflexivity | exact Hch].
  - destruct Hch as [Huv Hrest].
    destruct Hin as [<- | Hin'].
    + exists u; split; [left; reflexivity | exact Huv].
    + destruct (IH v t x Hrest Hin') as [p [Hp Hedge]].
      exists p; split; [right; exact Hp | exact Hedge].
Qed.

Lemma cycle_every_vertex_has_pred : forall edges cyc x,
  is_directed_cycle edges cyc ->
  In x cyc ->
  exists p, In p cyc /\ In (p, x) edges.
Proof.
  intros edges cyc x Hcyc Hin.
  destruct cyc as [| v0 rest]; [contradiction |].
  simpl in Hcyc.
  assert (Hin' : In x (rest ++ [v0])).
  { destruct Hin as [<- | Hrest].
    - apply in_or_app. right; left; reflexivity.
    - apply in_or_app. left; exact Hrest. }
  exact (chain_edges_has_pred edges v0 rest v0 x Hcyc Hin').
Qed.

(** Helper: find a minimum-position vertex in a non-empty list of vertices in [w]. *)
Lemma exists_min_pos_vertex : forall (l : list Z) (flat : list Z),
  l <> [] ->
  (forall v, In v l -> In v flat) ->
  exists v pv,
    In v l /\
    list_pos v flat = Some pv /\
    forall u pu, In u l -> list_pos u flat = Some pu -> (pv <= pu)%nat.
Proof.
  intros l flat. induction l as [| a tl IH]; intros Hne Hall; [contradiction |].
  destruct (list_pos_in a flat (Hall a (or_introl eq_refl))) as [pa Hpa].
  destruct tl as [| b tl'].
  - exists a, pa; repeat split; [left; reflexivity | exact Hpa |].
    intros u pu [<- | []] Hpu. rewrite Hpa in Hpu. inversion Hpu; lia.
  - assert (Hne' : b :: tl' <> []) by discriminate.
    assert (Hall' : forall v, In v (b :: tl') -> In v flat)
      by (intros v Hv; apply Hall; right; exact Hv).
    destruct (IH Hne' Hall') as [m [pm [Hm [Hpm Hmin]]]].
    destruct (Nat.le_gt_cases pa pm) as [Hle | Hgt].
    + exists a, pa; repeat split; [left; reflexivity | exact Hpa |].
      intros u pu [<- | Hin] Hpu.
      * rewrite Hpa in Hpu. inversion Hpu; lia.
      * specialize (Hmin u pu Hin Hpu). lia.
    + exists m, pm; repeat split; [right; exact Hm | exact Hpm |].
      intros u pu [<- | Hin] Hpu.
      * rewrite Hpa in Hpu. inversion Hpu; lia.
      * exact (Hmin u pu Hin Hpu).
Qed.

(** Fundamental Bourdoncle Theorem: every directed cycle in a graph with a
    valid Bourdoncle WTO contains at least one WTO component head! *)
Theorem wto_every_cycle_contains_head : forall edges w cyc,
  wf_bourdoncle_wto edges w ->
  is_directed_cycle edges cyc ->
  (forall v, In v cyc -> In v (wto_flatten w)) ->
  exists h, In h cyc /\ In h (wto_heads w).
Proof.
  intros edges w cyc Hwf Hcyc Hinw.
  assert (Hne : cyc <> []) by (destruct cyc; [contradiction | discriminate]).
  destruct (exists_min_pos_vertex cyc (wto_flatten w) Hne Hinw)
    as [h [ph [Hh [Hph Hmin]]]].
  destruct (cycle_every_vertex_has_pred edges cyc h Hcyc Hh)
    as [p [Hp Hedge]].
  destruct (list_pos_in p (wto_flatten w) (Hinw p Hp)) as [pp Hpp].
  assert (Hle : (ph <= pp)%nat) by (apply (Hmin p pp Hp Hpp)).
  exists h; split; [exact Hh |].
  eapply wto_back_edge_targets_head; eassumption.
Qed.

(** Global post-fixpoint soundness of WTO-ordered iteration:
    Given an abstract domain ordered by [le : A -> A -> Prop] and edge transfer
    [step : Z -> Z -> A -> A], if every forward edge [(u, v)] with [pos(u) < pos(v)]
    is satisfied AND every feedback edge [(u, v)] targeting a WTO head [v] is
    stabilized (satisfied), then the valuation [val] is a global post-fixpoint
    across ALL edges whose endpoints lie in the WTO. *)
Theorem wto_stabilization_implies_post_fixpoint :
  forall (A : Type) (le : A -> A -> Prop) (step : Z -> Z -> A -> A)
         (edges : list (Z * Z)) (w : wto) (val : Z -> A),
  wf_bourdoncle_wto edges w ->
  (forall u v pu pv,
     In (u, v) edges ->
     list_pos u (wto_flatten w) = Some pu ->
     list_pos v (wto_flatten w) = Some pv ->
     (pu < pv)%nat ->
     le (step u v (val u)) (val v)) ->
  (forall u v,
     In (u, v) edges ->
     In v (wto_heads w) ->
     le (step u v (val u)) (val v)) ->
  forall u v,
    In (u, v) edges ->
    In u (wto_flatten w) ->
    In v (wto_flatten w) ->
    le (step u v (val u)) (val v).
Proof.
  intros A le step edges w val Hwf Hfwd Hhead u v Hedge Hu Hv.
  destruct (list_pos_in u (wto_flatten w) Hu) as [pu Hpu].
  destruct (list_pos_in v (wto_flatten w) Hv) as [pv Hpv].
  destruct (Nat.lt_ge_cases pu pv) as [Hlt | Hge].
  - eapply Hfwd; eassumption.
  - apply Hhead; [exact Hedge |].
    eapply wto_back_edge_targets_head; eassumption.
Qed.

(** ========================================================================= *)
(** Section 6: Widen Visitor Hint Monotonicity & Stabilization (widen.ml)     *)
(** ========================================================================= *)

Definition widen_hints : Type := list Z.

Definition wh_join (h1 h2 : widen_hints) : widen_hints := h1 ++ h2.

Theorem widen_hints_join_monotone_l : forall h1 h2 t,
  In t h1 -> In t (wh_join h1 h2).
Proof.
  intros h1 h2 t Hin. unfold wh_join. apply in_or_app. left; exact Hin.
Qed.

Theorem widen_hints_join_monotone_r : forall h1 h2 t,
  In t h2 -> In t (wh_join h1 h2).
Proof.
  intros h1 h2 t Hin. unfold wh_join. apply in_or_app. right; exact Hin.
Qed.

(** Finds the smallest threshold [t] in [hints] satisfying [new_hi <= t], or
    [None] (representing [+infinity]) if no such threshold exists. *)
Fixpoint find_upper_hint (hints : widen_hints) (new_hi : Z) : option Z :=
  match hints with
  | [] => None
  | t :: tl =>
      let rest := find_upper_hint tl new_hi in
      if new_hi <=? t then
        match rest with
        | None => Some t
        | Some r => Some (Z.min t r)
        end
      else rest
  end.

Lemma find_upper_hint_spec : forall hints new_hi h,
  find_upper_hint hints new_hi = Some h ->
  In h hints /\ new_hi <= h.
Proof.
  intros hints new_hi. induction hints as [| t tl IH]; intros h Hres; simpl in *.
  - discriminate.
  - destruct (new_hi <=? t) eqn:Hle.
    + apply Z.leb_le in Hle.
      destruct (find_upper_hint tl new_hi) as [r |] eqn:Hrest.
      * inversion Hres; subst h.
        destruct (IH r eq_refl) as [Hin Hr].
        destruct (Z.min_spec t r) as [[_ Hmin] | [_ Hmin]]; rewrite Hmin.
        -- split; [left; reflexivity | exact Hle].
        -- split; [right; exact Hin | exact Hr].
      * inversion Hres; subst h. split; [left; reflexivity | exact Hle].
    + destruct (IH h Hres) as [Hin Hh].
      split; [right; exact Hin | exact Hh].
Qed.

Lemma find_upper_hint_minimal : forall hints new_hi h t,
  find_upper_hint hints new_hi = Some h ->
  In t hints -> new_hi <= t -> h <= t.
Proof.
  intros hints new_hi. induction hints as [| a tl IH]; intros h t Hres Hin Hnt; simpl in *.
  - contradiction.
  - destruct (new_hi <=? a) eqn:Hle.
    + apply Z.leb_le in Hle.
      destruct (find_upper_hint tl new_hi) as [r |] eqn:Hrest.
      * inversion Hres; subst h.
        destruct Hin as [<- | Htl]; [lia |].
        specialize (IH r t eq_refl Htl Hnt). lia.
      * inversion Hres; subst h.
        destruct Hin as [<- | Htl]; [lia |].
        exfalso.
        clear IH Hres Hle.
        revert Hrest Htl.
        induction tl as [| x xs IHxs]; intros Hrest Htl; [contradiction |].
        simpl in Hrest. destruct Htl as [<- | Hxs].
        -- assert (Ht : (new_hi <=? x) = true) by (apply Z.leb_le; exact Hnt).
           rewrite Ht in Hrest. destruct (find_upper_hint xs new_hi); discriminate.
        -- destruct (new_hi <=? x).
           ++ destruct (find_upper_hint xs new_hi); discriminate.
           ++ apply IHxs; assumption.
    + destruct Hin as [<- | Htl].
      * apply Z.leb_gt in Hle. lia.
      * eapply IH; eassumption.
Qed.

(** Widening of an upper bound with finite hint set [hints]:
    - If [new_hi <= old_hi], keep [Some old_hi] (stabilized).
    - If [old_hi < new_hi], jump to [find_upper_hint hints new_hi] (or [None] = [+inf]). *)
Definition widen_upper_with_hints
  (hints : widen_hints) (old_hi new_hi : Z) : option Z :=
  if new_hi <=? old_hi then Some old_hi
  else find_upper_hint hints new_hi.

Theorem widen_upper_sound : forall hints old_hi new_hi h,
  widen_upper_with_hints hints old_hi new_hi = Some h ->
  old_hi <= h /\ new_hi <= h.
Proof.
  intros hints old_hi new_hi h Hres. unfold widen_upper_with_hints in Hres.
  destruct (new_hi <=? old_hi) eqn:Hle.
  - apply Z.leb_le in Hle. inversion Hres; subst. lia.
  - apply Z.leb_gt in Hle.
    destruct (find_upper_hint_spec hints new_hi h Hres) as [_ Hnh].
    lia.
Qed.

Theorem widen_upper_strict_progress : forall hints old_hi new_hi h,
  old_hi < new_hi ->
  widen_upper_with_hints hints old_hi new_hi = Some h ->
  old_hi < h /\ In h hints.
Proof.
  intros hints old_hi new_hi h Hlt Hres. unfold widen_upper_with_hints in Hres.
  assert (Hle : (new_hi <=? old_hi) = false) by (apply Z.leb_gt; exact Hlt).
  rewrite Hle in Hres.
  destruct (find_upper_hint_spec hints new_hi h Hres) as [Hin Hnh].
  split; [lia | exact Hin].
Qed.

(** Helper: a strictly increasing chain of Z values drawn from a finite list
    [hints] has length at most [length hints]. *)
Fixpoint strictly_increasing (xs : list Z) : Prop :=
  match xs with
  | [] => True
  | [_] => True
  | a :: ((b :: _) as tl) => a < b /\ strictly_increasing tl
  end.

Lemma strictly_increasing_head_lt_all : forall a tl x,
  strictly_increasing (a :: tl) -> In x tl -> a < x.
Proof.
  intros a tl. revert a.
  induction tl as [| b tl' IH]; intros a x Hinc Hin; simpl in *; [contradiction |].
  destruct Hinc as [Hab Hinc'].
  destruct Hin as [<- | Htl']; [exact Hab |].
  specialize (IH b x Hinc' Htl'). lia.
Qed.

Lemma strictly_increasing_nodup : forall xs,
  strictly_increasing xs -> NoDup xs.
Proof.
  induction xs as [| a tl IH]; intros Hinc.
  - constructor.
  - constructor.
    + intro Hin. pose proof (strictly_increasing_head_lt_all a tl a Hinc Hin). lia.
    + apply IH. destruct tl; [exact I | exact (proj2 Hinc)].
Qed.

Theorem widen_finite_hints_chain_bounded : forall hints chain,
  strictly_increasing chain ->
  (forall x, In x chain -> In x hints) ->
  (length chain <= length hints)%nat.
Proof.
  intros hints chain Hinc Hsub.
  apply NoDup_incl_length.
  - apply strictly_increasing_nodup. exact Hinc.
  - exact Hsub.
Qed.
