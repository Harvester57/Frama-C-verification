(** * LoopUnroll: automatic loop-bound inference and bounded loop unrolling
    soundness for [Partitioning_core].

    Mirrors Frama-C 34.0~beta's [partitioning/auto_loop_unroll.ml] and
    loop-unrolling semantics:
    - Section 1: integer range / wraparound guards ([int_min_val], [int_max_val],
      [no_wraparound_b]) and monotonicity proof across iteration sequences;
    - Section 2: syntactic/semantic trip-count inference ([compute_trip_count],
      [auto_loop_unroll]) with exactness and precondition rejection theorems
      (volatile counters, aliasing/clobber, inner-loop modification, wraparound);
    - Section 3: generic [k]-step partitioned loop unrolling composed with
      [WtoIterator.wto_fixpoint_flow] ([unroll_loop_abstract]), proved sound
      for every unroll count [k] and every concrete iteration count [n]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.cfrontend Require Import ClightBigstep.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes TransferStmt.
From PartitioningVerified Require Import PartitionTypes PartitionStore WtoIterator.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: C integer ranges and wraparound-free iteration sequences       *)
(** ========================================================================= *)

Definition int_min_val (bits : Z) (signed : bool) : Z :=
  if signed then - (Z.pow 2 (bits - 1)) else 0.

Definition int_max_val (bits : Z) (signed : bool) : Z :=
  if signed then Z.pow 2 (bits - 1) - 1 else Z.pow 2 bits - 1.

Definition in_int_range (bits : Z) (signed : bool) (x : Z) : bool :=
  Z.leb (int_min_val bits signed) x && Z.leb x (int_max_val bits signed).

Lemma in_int_range_iff : forall bits signed x,
  in_int_range bits signed x = true <->
  int_min_val bits signed <= x <= int_max_val bits signed.
Proof.
  intros bits signed x. unfold in_int_range.
  rewrite andb_true_iff, !Z.leb_le. reflexivity.
Qed.

Definition counter_at (init step : Z) (i : nat) : Z :=
  init + Z.of_nat i * step.

(** Executable wraparound check: checking the endpoints [0] and [k] suffices
    because [i -> init + i * step] is affine (monotonic in [i]). *)
Definition no_wraparound_b (bits : Z) (signed : bool) (init step : Z)
  (k : nat) : bool :=
  Z.leb 1 bits &&
  in_int_range bits signed init &&
  in_int_range bits signed (counter_at init step k).

Theorem no_wraparound_b_sound : forall bits signed init step k,
  no_wraparound_b bits signed init step k = true ->
  forall i, (i <= k)%nat ->
    int_min_val bits signed <= counter_at init step i <= int_max_val bits signed.
Proof.
  intros bits signed init step k H i Hle.
  unfold no_wraparound_b in H.
  apply andb_true_iff in H. destruct H as [H Hk].
  apply andb_true_iff in H. destruct H as [_ H0].
  apply in_int_range_iff in H0. apply in_int_range_iff in Hk.
  unfold counter_at in *.
  assert (Hi : 0 <= Z.of_nat i <= Z.of_nat k) by lia.
  destruct (Z_le_gt_dec 0 step) as [Hpos | Hneg].
  - assert (H1 : 0 <= Z.of_nat i * step) by nia.
    assert (H2 : Z.of_nat i * step <= Z.of_nat k * step) by nia.
    lia.
  - assert (H1 : Z.of_nat k * step <= Z.of_nat i * step) by nia.
    assert (H2 : Z.of_nat i * step <= 0) by nia.
    lia.
Qed.

(** ========================================================================= *)
(** Section 2: Trip-count inference ([auto_loop_unroll]) & exactness proofs   *)
(** ========================================================================= *)

Definition loop_cond_holds (cmp : cmp_dir) (x bound : Z) : bool :=
  match cmp with
  | CmpLt => Z.ltb x bound
  | CmpLe => Z.leb x bound
  | CmpGt => Z.gtb x bound
  | CmpGe => Z.geb x bound
  | CmpNe => negb (Z.eqb x bound)
  end.

Definition safe_unroll_precond_b (spec : loop_bound_spec) : bool :=
  negb (lbs_is_volatile spec) &&
  negb (lbs_may_alias spec) &&
  negb (lbs_inner_modified spec) &&
  Z.leb 1 (lbs_bits spec) &&
  negb (Z.eqb (lbs_step spec) 0).

(** Exact closed-form trip count for affine integer loops.
    Returns [None] whenever the step direction opposes the guard or [CmpNe]
    would overshoot [bound] (preventing unsound unrolling of wrapping or
    non-terminating loops). *)
Definition compute_trip_count (spec : loop_bound_spec) : option nat :=
  let init := lbs_init spec in
  let bound := lbs_bound spec in
  let step := lbs_step spec in
  match lbs_cmp spec with
  | CmpLt =>
      if Z.ltb 0 step then
        if Z.leb bound init then Some 0%nat
        else Some (Z.to_nat ((bound - init + step - 1) / step))
      else None
  | CmpLe =>
      if Z.ltb 0 step then
        if Z.ltb bound init then Some 0%nat
        else Some (Z.to_nat ((bound - init + step) / step))
      else None
  | CmpGt =>
      if Z.ltb step 0 then
        let s := - step in
        if Z.leb init bound then Some 0%nat
        else Some (Z.to_nat ((init - bound + s - 1) / s))
      else None
  | CmpGe =>
      if Z.ltb step 0 then
        let s := - step in
        if Z.ltb init bound then Some 0%nat
        else Some (Z.to_nat ((init - bound + s) / s))
      else None
  | CmpNe =>
      if Z.eqb init bound then Some 0%nat
      else if Z.ltb 0 step && Z.ltb init bound && Z.eqb ((bound - init) mod step) 0
           then Some (Z.to_nat ((bound - init) / step))
      else if Z.ltb step 0 && Z.ltb bound init && Z.eqb ((init - bound) mod (- step)) 0
           then Some (Z.to_nat ((init - bound) / (- step)))
      else None
  end.

(** [-eva-auto-loop-unroll] decision procedure: returns [UDUnroll k] only
    when all safety preconditions pass, trip count [k <= limit], and zero
    wraparound occurs along [0..k]. *)
Definition auto_loop_unroll (spec : loop_bound_spec) (limit : nat)
  : unroll_decision :=
  if safe_unroll_precond_b spec then
    match compute_trip_count spec with
    | Some k =>
        if Nat.eqb (k - limit) 0%nat &&
           no_wraparound_b (lbs_bits spec) (lbs_signed spec)
             (lbs_init spec) (lbs_step spec) k
        then UDUnroll k
        else UDNoUnroll
    | None => UDNoUnroll
    end
  else UDNoUnroll.

(** Arithmetic helper for ceiling division [(d + s - 1) / s]. *)
Lemma ceil_div_exact : forall d s,
  0 < d -> 0 < s ->
  let k := (d + s - 1) / s in
  0 <= k /\ (k - 1) * s < d /\ d <= k * s.
Proof.
  intros d s Hd Hs k. unfold k.
  pose proof (Z.div_mod (d + s - 1) s ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (d + s - 1) s Hs) as Hmod.
  assert (Hq : 0 <= (d + s - 1) / s) by (apply Z.div_pos; lia).
  nia.
Qed.

Theorem trip_count_exact_lt : forall spec k,
  lbs_cmp spec = CmpLt ->
  compute_trip_count spec = Some k ->
  (forall i, (i < k)%nat ->
     loop_cond_holds CmpLt (counter_at (lbs_init spec) (lbs_step spec) i) (lbs_bound spec) = true) /\
  loop_cond_holds CmpLt (counter_at (lbs_init spec) (lbs_step spec) k) (lbs_bound spec) = false.
Proof.
  intros spec k Hcmp Hc. unfold compute_trip_count in Hc. rewrite Hcmp in Hc.
  destruct (Z.ltb_spec 0 (lbs_step spec)) as [Hs | Hs]; [| discriminate].
  destruct (Z.leb_spec (lbs_bound spec) (lbs_init spec)) as [Hle | Hgt].
  - inversion Hc; subst k. split; [intros i Hi; lia |].
    unfold loop_cond_holds, counter_at. apply Z.ltb_ge. lia.
  - inversion Hc; subst k.
    pose proof (ceil_div_exact (lbs_bound spec - lbs_init spec) (lbs_step spec)
                  ltac:(lia) Hs) as (Hk0 & Hk1 & Hk2).
    set (q := (lbs_bound spec - lbs_init spec + lbs_step spec - 1) / lbs_step spec) in *.
    assert (Hqnat : Z.of_nat (Z.to_nat q) = q) by (apply Z2Nat.id; exact Hk0).
    split.
    + intros i Hi. unfold loop_cond_holds, counter_at. apply Z.ltb_lt.
      assert (Hile : Z.of_nat i <= q - 1) by lia.
      nia.
    + unfold loop_cond_holds, counter_at. apply Z.ltb_ge. rewrite Hqnat. nia.
Qed.

Theorem trip_count_exact_le : forall spec k,
  lbs_cmp spec = CmpLe ->
  compute_trip_count spec = Some k ->
  (forall i, (i < k)%nat ->
     loop_cond_holds CmpLe (counter_at (lbs_init spec) (lbs_step spec) i) (lbs_bound spec) = true) /\
  loop_cond_holds CmpLe (counter_at (lbs_init spec) (lbs_step spec) k) (lbs_bound spec) = false.
Proof.
  intros spec k Hcmp Hc. unfold compute_trip_count in Hc. rewrite Hcmp in Hc.
  destruct (Z.ltb_spec 0 (lbs_step spec)) as [Hs | Hs]; [| discriminate].
  destruct (Z.ltb_spec (lbs_bound spec) (lbs_init spec)) as [Hlt | Hge].
  - inversion Hc; subst k. split; [intros i Hi; lia |].
    unfold loop_cond_holds, counter_at. apply Z.leb_gt. lia.
  - inversion Hc; subst k.
    pose proof (ceil_div_exact (lbs_bound spec - lbs_init spec + 1) (lbs_step spec)
                  ltac:(lia) Hs) as (Hk0 & Hk1 & Hk2).
    replace (lbs_bound spec - lbs_init spec + 1 + lbs_step spec - 1)
      with (lbs_bound spec - lbs_init spec + lbs_step spec) in * by lia.
    set (q := (lbs_bound spec - lbs_init spec + lbs_step spec) / lbs_step spec) in *.
    assert (Hqnat : Z.of_nat (Z.to_nat q) = q) by (apply Z2Nat.id; exact Hk0).
    split.
    + intros i Hi. unfold loop_cond_holds, counter_at. apply Z.leb_le.
      assert (Hile : Z.of_nat i <= q - 1) by lia.
      nia.
    + unfold loop_cond_holds, counter_at. apply Z.leb_gt. rewrite Hqnat. nia.
Qed.

Theorem trip_count_exact_gt : forall spec k,
  lbs_cmp spec = CmpGt ->
  compute_trip_count spec = Some k ->
  (forall i, (i < k)%nat ->
     loop_cond_holds CmpGt (counter_at (lbs_init spec) (lbs_step spec) i) (lbs_bound spec) = true) /\
  loop_cond_holds CmpGt (counter_at (lbs_init spec) (lbs_step spec) k) (lbs_bound spec) = false.
Proof.
  intros spec k Hcmp Hc. unfold compute_trip_count in Hc. rewrite Hcmp in Hc.
  destruct (Z.ltb_spec (lbs_step spec) 0) as [Hs | Hs]; [| discriminate].
  destruct (Z.leb_spec (lbs_init spec) (lbs_bound spec)) as [Hle | Hgt].
  - inversion Hc; subst k. split; [intros i Hi; lia |].
    unfold loop_cond_holds, counter_at. rewrite Z.gtb_ltb. apply Z.ltb_ge. lia.
  - inversion Hc; subst k.
    pose proof (ceil_div_exact (lbs_init spec - lbs_bound spec) (- lbs_step spec)
                  ltac:(lia) ltac:(lia)) as (Hk0 & Hk1 & Hk2).
    set (q := (lbs_init spec - lbs_bound spec + - lbs_step spec - 1) / - lbs_step spec) in *.
    assert (Hqnat : Z.of_nat (Z.to_nat q) = q) by (apply Z2Nat.id; exact Hk0).
    split.
    + intros i Hi. unfold loop_cond_holds, counter_at. rewrite Z.gtb_ltb. apply Z.ltb_lt.
      assert (Hile : Z.of_nat i <= q - 1) by lia.
      nia.
    + unfold loop_cond_holds, counter_at. rewrite Z.gtb_ltb. apply Z.ltb_ge.
      rewrite Hqnat. nia.
Qed.

Theorem trip_count_exact_ge : forall spec k,
  lbs_cmp spec = CmpGe ->
  compute_trip_count spec = Some k ->
  (forall i, (i < k)%nat ->
     loop_cond_holds CmpGe (counter_at (lbs_init spec) (lbs_step spec) i) (lbs_bound spec) = true) /\
  loop_cond_holds CmpGe (counter_at (lbs_init spec) (lbs_step spec) k) (lbs_bound spec) = false.
Proof.
  intros spec k Hcmp Hc. unfold compute_trip_count in Hc. rewrite Hcmp in Hc.
  destruct (Z.ltb_spec (lbs_step spec) 0) as [Hs | Hs]; [| discriminate].
  destruct (Z.ltb_spec (lbs_init spec) (lbs_bound spec)) as [Hlt | Hge].
  - inversion Hc; subst k. split; [intros i Hi; lia |].
    unfold loop_cond_holds, counter_at. rewrite Z.geb_leb. apply Z.leb_gt. lia.
  - inversion Hc; subst k.
    pose proof (ceil_div_exact (lbs_init spec - lbs_bound spec + 1) (- lbs_step spec)
                  ltac:(lia) ltac:(lia)) as (Hk0 & Hk1 & Hk2).
    replace (lbs_init spec - lbs_bound spec + 1 + - lbs_step spec - 1)
      with (lbs_init spec - lbs_bound spec + - lbs_step spec) in * by lia.
    set (q := (lbs_init spec - lbs_bound spec + - lbs_step spec) / - lbs_step spec) in *.
    assert (Hqnat : Z.of_nat (Z.to_nat q) = q) by (apply Z2Nat.id; exact Hk0).
    split.
    + intros i Hi. unfold loop_cond_holds, counter_at. rewrite Z.geb_leb. apply Z.leb_le.
      assert (Hile : Z.of_nat i <= q - 1) by lia.
      nia.
    + unfold loop_cond_holds, counter_at. rewrite Z.geb_leb. apply Z.leb_gt.
      rewrite Hqnat. nia.
Qed.

Theorem trip_count_exact_ne : forall spec k,
  lbs_cmp spec = CmpNe ->
  compute_trip_count spec = Some k ->
  (forall i, (i < k)%nat ->
     loop_cond_holds CmpNe (counter_at (lbs_init spec) (lbs_step spec) i) (lbs_bound spec) = true) /\
  loop_cond_holds CmpNe (counter_at (lbs_init spec) (lbs_step spec) k) (lbs_bound spec) = false.
Proof.
  intros spec k Hcmp Hc. unfold compute_trip_count in Hc. rewrite Hcmp in Hc.
  destruct (Z.eqb_spec (lbs_init spec) (lbs_bound spec)) as [Heq | Hneq].
  - inversion Hc; subst k. split; [intros i Hi; lia |].
    unfold loop_cond_holds, counter_at. rewrite Z.mul_0_l, Z.add_0_r, Heq, Z.eqb_refl. reflexivity.
  - destruct (Z.ltb 0 (lbs_step spec) && Z.ltb (lbs_init spec) (lbs_bound spec) &&
              Z.eqb ((lbs_bound spec - lbs_init spec) mod (lbs_step spec)) 0) eqn:Ep.
    + inversion Hc; subst k.
      apply andb_true_iff in Ep. destruct Ep as [Ep Hmod].
      apply andb_true_iff in Ep. destruct Ep as [Hs Hlt].
      apply Z.ltb_lt in Hs. apply Z.ltb_lt in Hlt. apply Z.eqb_eq in Hmod.
      pose proof (Z.div_mod (lbs_bound spec - lbs_init spec) (lbs_step spec) ltac:(lia)) as Hdm.
      rewrite Hmod, Z.add_0_r in Hdm.
      set (q := (lbs_bound spec - lbs_init spec) / lbs_step spec) in *.
      assert (Hq0 : 0 <= q) by (apply Z.div_pos; lia).
      assert (Hqnat : Z.of_nat (Z.to_nat q) = q) by (apply Z2Nat.id; exact Hq0).
      split.
      * intros i Hi. unfold loop_cond_holds, counter_at.
        apply negb_true_iff. apply Z.eqb_neq. nia.
      * unfold loop_cond_holds, counter_at. apply negb_false_iff. apply Z.eqb_eq.
        rewrite Hqnat. nia.
    + destruct (Z.ltb (lbs_step spec) 0 && Z.ltb (lbs_bound spec) (lbs_init spec) &&
                Z.eqb ((lbs_init spec - lbs_bound spec) mod (- lbs_step spec)) 0) eqn:En;
        [| discriminate].
      inversion Hc; subst k.
      apply andb_true_iff in En. destruct En as [En Hmod].
      apply andb_true_iff in En. destruct En as [Hs Hlt].
      apply Z.ltb_lt in Hs. apply Z.ltb_lt in Hlt. apply Z.eqb_eq in Hmod.
      pose proof (Z.div_mod (lbs_init spec - lbs_bound spec) (- lbs_step spec) ltac:(lia)) as Hdm.
      rewrite Hmod, Z.add_0_r in Hdm.
      set (q := (lbs_init spec - lbs_bound spec) / (- lbs_step spec)) in *.
      assert (Hq0 : 0 <= q) by (apply Z.div_pos; lia).
      assert (Hqnat : Z.of_nat (Z.to_nat q) = q) by (apply Z2Nat.id; exact Hq0).
      split.
      * intros i Hi. unfold loop_cond_holds, counter_at.
        apply negb_true_iff. apply Z.eqb_neq. nia.
      * unfold loop_cond_holds, counter_at. apply negb_false_iff. apply Z.eqb_eq.
        rewrite Hqnat. nia.
Qed.

Theorem trip_count_exact : forall spec k,
  compute_trip_count spec = Some k ->
  (forall i, (i < k)%nat ->
     loop_cond_holds (lbs_cmp spec) (counter_at (lbs_init spec) (lbs_step spec) i)
       (lbs_bound spec) = true) /\
  loop_cond_holds (lbs_cmp spec) (counter_at (lbs_init spec) (lbs_step spec) k)
    (lbs_bound spec) = false.
Proof.
  intros spec k Hc. destruct (lbs_cmp spec) eqn:Ec.
  - exact (trip_count_exact_lt spec k Ec Hc).
  - exact (trip_count_exact_le spec k Ec Hc).
  - exact (trip_count_exact_gt spec k Ec Hc).
  - exact (trip_count_exact_ge spec k Ec Hc).
  - exact (trip_count_exact_ne spec k Ec Hc).
Qed.

(** End-to-end safety theorem for [auto_loop_unroll]. *)
Theorem auto_loop_unroll_safe : forall spec limit k,
  auto_loop_unroll spec limit = UDUnroll k ->
  (k <= limit)%nat /\
  lbs_is_volatile spec = false /\
  lbs_may_alias spec = false /\
  lbs_inner_modified spec = false /\
  (forall i, (i <= k)%nat ->
     int_min_val (lbs_bits spec) (lbs_signed spec) <=
     counter_at (lbs_init spec) (lbs_step spec) i <=
     int_max_val (lbs_bits spec) (lbs_signed spec)) /\
  (forall i, (i < k)%nat ->
     loop_cond_holds (lbs_cmp spec) (counter_at (lbs_init spec) (lbs_step spec) i)
       (lbs_bound spec) = true) /\
  loop_cond_holds (lbs_cmp spec) (counter_at (lbs_init spec) (lbs_step spec) k)
    (lbs_bound spec) = false.
Proof.
  intros spec limit k H. unfold auto_loop_unroll in H.
  destruct (safe_unroll_precond_b spec) eqn:Ep; [| discriminate].
  destruct (compute_trip_count spec) as [k' |] eqn:Ec; [| discriminate].
  destruct (Nat.eqb (k' - limit) 0%nat &&
            no_wraparound_b (lbs_bits spec) (lbs_signed spec)
              (lbs_init spec) (lbs_step spec) k') eqn:Ew; [| discriminate].
  inversion H; subst k'.
  unfold safe_unroll_precond_b in Ep.
  rewrite !andb_true_iff in Ep. destruct Ep as ((((Hv & Ha) & Hi) & _) & _).
  apply negb_true_iff in Hv. apply negb_true_iff in Ha. apply negb_true_iff in Hi.
  apply andb_true_iff in Ew. destruct Ew as [Hlim Hnw].
  apply Nat.eqb_eq in Hlim. assert (Hle : (k <= limit)%nat) by lia.
  destruct (trip_count_exact spec k Ec) as [Hlt Hexit].
  split; [exact Hle |].
  split; [exact Hv |].
  split; [exact Ha |].
  split; [exact Hi |].
  split; [apply no_wraparound_b_sound; exact Hnw |].
  split; [exact Hlt | exact Hexit].
Qed.

Theorem auto_loop_unroll_rejects_volatile : forall spec limit,
  lbs_is_volatile spec = true -> auto_loop_unroll spec limit = UDNoUnroll.
Proof.
  intros spec limit Hv. unfold auto_loop_unroll, safe_unroll_precond_b.
  rewrite Hv. reflexivity.
Qed.

Theorem auto_loop_unroll_rejects_alias : forall spec limit,
  lbs_may_alias spec = true -> auto_loop_unroll spec limit = UDNoUnroll.
Proof.
  intros spec limit Ha. unfold auto_loop_unroll, safe_unroll_precond_b.
  rewrite Ha, andb_false_r. reflexivity.
Qed.

Theorem auto_loop_unroll_rejects_wraparound : forall spec limit k,
  compute_trip_count spec = Some k ->
  in_int_range (lbs_bits spec) (lbs_signed spec) (counter_at (lbs_init spec) (lbs_step spec) k) = false ->
  auto_loop_unroll spec limit = UDNoUnroll.
Proof.
  intros spec limit k Hc Hw. unfold auto_loop_unroll.
  destruct (safe_unroll_precond_b spec); [| reflexivity].
  rewrite Hc. unfold no_wraparound_b. rewrite Hw, !andb_false_r. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Bounded [k]-step unrolling + WTO residual loop combinator      *)
(** ========================================================================= *)

(** Result of unrolling [k] iterations of a loop:
    - [ur_residual]: partitioned flow still at the loop head after [k] steps;
    - [ur_break]: accumulated break-exit flow from iterations [0 .. k-1];
    - [ur_return]: accumulated return-exit flow from iterations [0 .. k-1];
    - [ur_alarms]: accumulated alarms from iterations [0 .. k-1]. *)
Record unroll_res : Type := mk_unroll_res {
  ur_residual : pflow;
  ur_break : pflow;
  ur_return : pflow;
  ur_alarms : alarmset
}.

(** Unroll [k] iterations of [iter_body : pflow -> pout] (where [po_normal]
    carries states looping back to the loop head, [po_break] carries loop
    exits, and [po_return] carries function returns). *)
Fixpoint unroll_prefix (ax : actx) (slevel : nat) (loop_id : Z)
  (iter_body : pflow -> pout) (k : nat) (cur : pflow) : unroll_res :=
  match k with
  | O => mk_unroll_res cur pflow_empty pflow_empty (pf_alarms cur)
  | S k' =>
      if pflow_is_empty cur then
        mk_unroll_res pflow_empty pflow_empty pflow_empty (pf_alarms cur)
      else
        let o := iter_body cur in
        let back :=
          pflow_enforce_slevel ax slevel
            (pflow_incr_loop ax loop_id (po_normal o)) in
        let rest := unroll_prefix ax slevel loop_id iter_body k' back in
        mk_unroll_res
          (ur_residual rest)
          (pflow_union ax (po_break o) (ur_break rest))
          (pflow_union ax (po_return o) (ur_return rest))
          (ts_as_join (pf_alarms cur) (ts_as_join (po_alarms o) (ur_alarms rest)))
  end.

(** Complete unroll + WTO residual loop combinator:
    1. Enter loop key scope ([pflow_enter_loop]) with unroll limit [unroll_k];
    2. Unroll [unroll_k] iterations via [unroll_prefix];
    3. If residual head is non-empty, stabilize via [wto_fixpoint_flow] and
       collect residual break/return exits;
    4. Optionally apply [pflow_merge_after_loop] on normal exit. *)
Definition unroll_loop_abstract (ax : actx) (pol : part_policy) (loop_id : Z)
  (unroll_k : nat) (dyn_hints : pflow -> list Z) (iter_body : pflow -> pout)
  (entry : pflow) : pout :=
  let slevel := pp_slevel pol in
  let entered :=
    pflow_enforce_slevel ax slevel
      (pflow_enter_loop ax loop_id (Z.of_nat unroll_k) entry) in
  let ur := unroll_prefix ax slevel loop_id iter_body unroll_k entered in
  let res_head := ur_residual ur in
  let inv :=
    if pflow_is_empty res_head then pflow_empty
    else wto_fixpoint_flow ax slevel (pp_widen pol) dyn_hints
           (fun f => po_normal (iter_body f)) res_head in
  let res_out :=
    if pflow_is_empty inv then pout_bottom else iter_body inv in
  let raw_exit := pflow_union ax (ur_break ur) (po_break res_out) in
  let final_exit :=
    if pp_merge_after_loop pol
    then pflow_merge_after_loop ax loop_id raw_exit
    else raw_exit in
  let final_ret := pflow_union ax (ur_return ur) (po_return res_out) in
  let final_alarms :=
    ts_as_join (ur_alarms ur) (ts_as_join (pf_alarms inv) (po_alarms res_out)) in
  mk_pout final_exit pflow_empty pflow_empty final_ret final_alarms.

Lemma pflow_is_empty_no_gamma : forall ax pf c,
  pflow_is_empty pf = true -> ~ gamma_pflow ax pf c.
Proof.
  intros ax [bs al] c He (k & st & Hin & _).
  unfold pflow_is_empty in He. destruct bs; [contradiction | discriminate].
Qed.

Lemma unroll_prefix_wf : forall ax slevel loop_id iter_body k cur,
  (forall f, wf_pflow ax f -> wf_pout ax (iter_body f)) ->
  wf_pflow ax cur ->
  let r := unroll_prefix ax slevel loop_id iter_body k cur in
  wf_pflow ax (ur_residual r) /\
  wf_pflow ax (ur_break r) /\
  wf_pflow ax (ur_return r) /\
  wf_alarmset (ur_alarms r).
Proof.
  intros ax slevel loop_id iter_body k.
  induction k as [| k' IH]; intros cur Hbody Wcur; cbn [unroll_prefix].
  - split; [exact Wcur |]. split; [apply pflow_empty_wf |].
    split; [apply pflow_empty_wf | exact (proj2 Wcur)].
  - destruct (pflow_is_empty cur).
    + split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf |].
      split; [apply pflow_empty_wf | exact (proj2 Wcur)].
    + destruct (Hbody cur Wcur) as (Wn & Wb & _ & Wr & Wa).
      assert (Wback : wf_pflow ax (pflow_enforce_slevel ax slevel
                                     (pflow_incr_loop ax loop_id (po_normal (iter_body cur))))).
      { apply pflow_enforce_slevel_wf. apply pflow_remap_wf. exact Wn. }
      destruct (IH _ Hbody Wback) as (Rres & Rbrk & Rret & Ral).
      split; [exact Rres |].
      split; [apply pflow_union_wf; assumption |].
      split; [apply pflow_union_wf; assumption |].
      apply ts_as_join_wf; [exact (proj2 Wcur) | apply ts_as_join_wf; assumption].
Qed.

Theorem unroll_loop_abstract_wf : forall ax pol loop_id unroll_k dyn_hints iter_body entry,
  (forall f, wf_pflow ax f -> wf_pout ax (iter_body f)) ->
  wf_pflow ax entry ->
  wf_pout ax (unroll_loop_abstract ax pol loop_id unroll_k dyn_hints iter_body entry).
Proof.
  intros ax pol loop_id unroll_k dyn_hints iter_body entry Hbody Went.
  unfold unroll_loop_abstract.
  assert (Wenter : wf_pflow ax
    (pflow_enforce_slevel ax (pp_slevel pol)
       (pflow_enter_loop ax loop_id (Z.of_nat unroll_k) entry))).
  { apply pflow_enforce_slevel_wf. apply pflow_remap_wf. exact Went. }
  destruct (unroll_prefix_wf ax (pp_slevel pol) loop_id iter_body unroll_k _ Hbody Wenter)
    as (Wres & Wbrk & Wret & Wal).
  set (ur := unroll_prefix ax (pp_slevel pol) loop_id iter_body unroll_k
               (pflow_enforce_slevel ax (pp_slevel pol)
                  (pflow_enter_loop ax loop_id (Z.of_nat unroll_k) entry))) in *.
  assert (Winv : wf_pflow ax
    (if pflow_is_empty (ur_residual ur) then pflow_empty
     else wto_fixpoint_flow ax (pp_slevel pol) (pp_widen pol) dyn_hints
            (fun f => po_normal (iter_body f)) (ur_residual ur))).
  { destruct (pflow_is_empty (ur_residual ur)); [apply pflow_empty_wf |].
    apply wto_fixpoint_wf; [exact Wres | intros f Wf; exact (proj1 (Hbody f Wf))]. }
  set (inv := if pflow_is_empty (ur_residual ur) then pflow_empty
              else wto_fixpoint_flow ax (pp_slevel pol) (pp_widen pol) dyn_hints
                     (fun f => po_normal (iter_body f)) (ur_residual ur)) in *.
  assert (Wrout : wf_pout ax (if pflow_is_empty inv then pout_bottom else iter_body inv)).
  { destruct (pflow_is_empty inv); [apply pout_bottom_wf | apply Hbody; exact Winv]. }
  destruct Wrout as (_ & Wrb & _ & Wrr & Wra).
  split.
  - destruct (pp_merge_after_loop pol);
      [apply pflow_remap_wf |]; apply pflow_union_wf; assumption.
  - split; [apply pflow_empty_wf |].
    split; [apply pflow_empty_wf |].
    split; [apply pflow_union_wf; assumption |].
    apply ts_as_join_wf; [exact Wal | apply ts_as_join_wf; [exact (proj2 Winv) | exact Wra]].
Qed.

(** Generic concrete loop trace: [n] back-edge steps [R_next], followed by an
    exiting step [R_exit] producing outcome [out] ([Out_break] or [Out_return]). *)
Lemma unroll_prefix_sound_exit :
  forall ax slevel loop_id iter_body R_next R_exit k cur n c c' out,
    (forall f, wf_pflow ax f -> wf_pout ax (iter_body f)) ->
    (forall f a b, wf_pflow ax f -> gamma_pflow ax f a -> R_next a b ->
       gamma_pflow ax (po_normal (iter_body f)) b) ->
    (forall f a b o, wf_pflow ax f -> gamma_pflow ax f a -> R_exit a b o ->
       gamma_pout ax (iter_body f) o b) ->
    wf_pflow ax cur ->
    gamma_pflow ax cur c ->
    (exists c_mid, ts_iter R_next n c c_mid /\ R_exit c_mid c' out) ->
    (out = Out_break \/ exists v, out = Out_return v) ->
    let r := unroll_prefix ax slevel loop_id iter_body k cur in
    ((n < k)%nat ->
     match out with
     | Out_break => gamma_pflow ax (ur_break r) c'
     | Out_return _ => gamma_pflow ax (ur_return r) c'
     | _ => True
     end) /\
    ((k <= n)%nat ->
     exists c_k,
       gamma_pflow ax (ur_residual r) c_k /\
       exists c_mid, ts_iter R_next (n - k)%nat c_k c_mid /\ R_exit c_mid c' out).
Proof.
  intros ax slevel loop_id iter_body R_next R_exit k.
  induction k as [| k' IH]; intros cur n c c' out Hwf Hnext Hexit Wcur Gcur Hex Hout.
  - cbn [unroll_prefix]. split.
    + intros Hlt. lia.
    + intros _. exists c. split; [exact Gcur |].
      replace (n - 0)%nat with n by lia. exact Hex.
  - cbn [unroll_prefix].
    destruct (pflow_is_empty cur) eqn:Eemp.
    + exfalso. exact (pflow_is_empty_no_gamma _ _ _ Eemp Gcur).
    + destruct (Hwf cur Wcur) as (Wn & Wb & _ & Wr & Wa).
      set (back := pflow_enforce_slevel ax slevel
                     (pflow_incr_loop ax loop_id (po_normal (iter_body cur)))).
      assert (Wback : wf_pflow ax back)
        by (unfold back; apply pflow_enforce_slevel_wf; apply pflow_remap_wf; exact Wn).
      destruct (unroll_prefix_wf ax slevel loop_id iter_body k' back Hwf Wback)
        as (Wres & Wub & Wur & _).
      destruct n as [| n'].
      * (* n = 0: exit happens on this unrolled iteration *)
        destruct Hex as (c_mid & Hit & Hx).
        inversion Hit; subst c_mid.
        pose proof (Hexit cur c c' out Wcur Gcur Hx) as Gout.
        split.
        -- intros _. destruct Hout as [Eb | [v Er]]; subst out.
           ++ apply pflow_union_sound; [exact Wb | exact Wub | left; exact Gout].
           ++ apply pflow_union_sound; [exact Wr | exact Wur | left; exact Gout].
        -- intros Hle. lia.
      * (* n = S n': take one R_next step and recurse on k' *)
        destruct Hex as (c_mid & Hit & Hx).
        (* peel the first step off ts_iter R_next (S n') c c_mid *)
        assert (Hpeel : exists c1, R_next c c1 /\ ts_iter R_next n' c1 c_mid).
        { clear - Hit.
          assert (Hgen : forall m a b, ts_iter R_next (S m) a b ->
                    exists a1, R_next a a1 /\ ts_iter R_next m a1 b).
          { induction m as [| m' IHm]; intros a b H.
            - inversion H; subst. inversion H1; subst.
              exists b. split; [exact H2 | constructor].
            - inversion H; subst. destruct (IHm _ _ H1) as (a1 & Ha1 & Hrest).
              exists a1. split; [exact Ha1 | econstructor; eassumption]. }
          exact (Hgen n' c c_mid Hit). }
        destruct Hpeel as (c1 & Hstep1 & Hrest).
        assert (Gback : gamma_pflow ax back c1).
        { unfold back. apply pflow_enforce_slevel_sound; [apply pflow_remap_wf; exact Wn |].
          apply pflow_remap_sound; [exact Wn |].
          eapply Hnext; eassumption. }
        destruct (IH back n' c1 c' out Hwf Hnext Hexit Wback Gback
                    (ex_intro _ c_mid (conj Hrest Hx)) Hout) as [IHlt IHge].
        split.
        -- intros Hlt. specialize (IHlt ltac:(lia)).
           destruct Hout as [Eb | [v Er]]; subst out.
           ++ apply pflow_union_sound; [exact Wb | exact Wub | right; exact IHlt].
           ++ apply pflow_union_sound; [exact Wr | exact Wur | right; exact IHlt].
        -- intros Hle. replace (S n' - S k')%nat with (n' - k')%nat by lia.
           apply IHge. lia.
Qed.

(** Main loop-unrolling soundness theorem: for ANY unroll count [unroll_k]
    and ANY finite number [n] of concrete iterations ending in [Out_break]
    (mapped to [Out_normal] of the loop) or [Out_return v], the final
    concrete state belongs to [gamma_pout] of [unroll_loop_abstract]. *)
Theorem unroll_loop_abstract_sound :
  forall ax pol loop_id unroll_k dyn_hints iter_body R_next R_exit entry n c c' out,
    (forall f, wf_pflow ax f -> wf_pout ax (iter_body f)) ->
    (forall f a b, wf_pflow ax f -> gamma_pflow ax f a -> R_next a b ->
       gamma_pflow ax (po_normal (iter_body f)) b) ->
    (forall f a b o, wf_pflow ax f -> gamma_pflow ax f a -> R_exit a b o ->
       gamma_pout ax (iter_body f) o b) ->
    wf_pflow ax entry ->
    gamma_pflow ax entry c ->
    (exists c_mid, ts_iter R_next n c c_mid /\ R_exit c_mid c' out) ->
    (out = Out_break \/ exists v, out = Out_return v) ->
    let loop_out :=
      match out with
      | Out_break => Out_normal
      | _ => out
      end in
    gamma_pout ax
      (unroll_loop_abstract ax pol loop_id unroll_k dyn_hints iter_body entry)
      loop_out c'.
Proof.
  intros ax pol loop_id unroll_k dyn_hints iter_body R_next R_exit entry n c c' out
    Hwf Hnext Hexit Went Gent Hex Hout.
  unfold unroll_loop_abstract.
  set (entered := pflow_enforce_slevel ax (pp_slevel pol)
                    (pflow_enter_loop ax loop_id (Z.of_nat unroll_k) entry)).
  assert (Wenter : wf_pflow ax entered)
    by (unfold entered; apply pflow_enforce_slevel_wf; apply pflow_remap_wf; exact Went).
  assert (Genter : gamma_pflow ax entered c).
  { unfold entered. apply pflow_enforce_slevel_sound; [apply pflow_remap_wf; exact Went |].
    apply pflow_remap_sound; assumption. }
  destruct (unroll_prefix_wf ax (pp_slevel pol) loop_id iter_body unroll_k entered Hwf Wenter)
    as (Wres & Wub & Wur & _).
  destruct (unroll_prefix_sound_exit ax (pp_slevel pol) loop_id iter_body R_next R_exit
              unroll_k entered n c c' out Hwf Hnext Hexit Wenter Genter Hex Hout)
    as [Hlt Hge].
  set (ur := unroll_prefix ax (pp_slevel pol) loop_id iter_body unroll_k entered) in *.
  set (inv := if pflow_is_empty (ur_residual ur) then pflow_empty
              else wto_fixpoint_flow ax (pp_slevel pol) (pp_widen pol) dyn_hints
                     (fun f => po_normal (iter_body f)) (ur_residual ur)).
  assert (Winv : wf_pflow ax inv).
  { unfold inv. destruct (pflow_is_empty (ur_residual ur)); [apply pflow_empty_wf |].
    apply wto_fixpoint_wf; [exact Wres | intros f Wf; exact (proj1 (Hwf f Wf))]. }
  set (res_out := if pflow_is_empty inv then pout_bottom else iter_body inv).
  assert (Wrout : wf_pout ax res_out).
  { unfold res_out. destruct (pflow_is_empty inv); [apply pout_bottom_wf | apply Hwf; exact Winv]. }
  destruct Wrout as (_ & Wrb & _ & Wrr & _).
  destruct (Nat.lt_ge_cases n unroll_k) as [Hnlt | Hnge].
  - specialize (Hlt Hnlt).
    destruct Hout as [Eb | [v Er]]; subst out; unfold gamma_pout; simpl.
    + destruct (pp_merge_after_loop pol).
      * apply pflow_remap_sound; [apply pflow_union_wf; assumption |].
        apply pflow_union_sound; [exact Wub | exact Wrb | left; exact Hlt].
      * apply pflow_union_sound; [exact Wub | exact Wrb | left; exact Hlt].
    + apply pflow_union_sound; [exact Wur | exact Wrr | left; exact Hlt].
  - destruct (Hge Hnge) as (c_k & Gck & c_mid & Hrem & Hx).
    assert (Hne_res : pflow_is_empty (ur_residual ur) = false).
    { destruct (pflow_is_empty (ur_residual ur)) eqn:E; [| reflexivity].
      exfalso. exact (pflow_is_empty_no_gamma _ _ _ E Gck). }
    assert (Gmid : gamma_pflow ax inv c_mid).
    { unfold inv. rewrite Hne_res.
      eapply wto_fixpoint_iter_sound;
        [exact Wres | intros f Wf; exact (proj1 (Hwf f Wf)) | exact Hnext | exact Gck | exact Hrem]. }
    assert (Hne_inv : pflow_is_empty inv = false).
    { destruct (pflow_is_empty inv) eqn:E; [| reflexivity].
      exfalso. exact (pflow_is_empty_no_gamma _ _ _ E Gmid). }
    assert (Gres : gamma_pout ax res_out out c').
    { unfold res_out. rewrite Hne_inv. eapply Hexit; eassumption. }
    destruct Hout as [Eb | [v Er]]; subst out; unfold gamma_pout in *; simpl in *.
    + destruct (pp_merge_after_loop pol).
      * apply pflow_remap_sound; [apply pflow_union_wf; assumption |].
        apply pflow_union_sound; [exact Wub | exact Wrb | right; exact Gres].
      * apply pflow_union_sound; [exact Wub | exact Wrb | right; exact Gres].
    + apply pflow_union_sound; [exact Wur | exact Wrr | right; exact Gres].
Qed.
