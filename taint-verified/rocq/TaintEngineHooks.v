(** * TaintEngineHooks: verified decisions for the Eva engine drop-in hooks

    Two taint defects of Frama-C live in Eva's engine rather than in the taint
    domain, so a leaf domain plugin cannot fix them.  This module proves the
    two decisions that the engine patch of
    [dropin-integration/engine_patch/] delegates to the extracted core.

    - GitHub #34 ([bug_taint_memexec_acsl_taint_dropped]): [mem_exec.ml]
      computes the bases of a cached call from C [Inout] only.  A base whose
      taint is written by an ACSL [taint]/[untaint] annotation of the callee
      is neither a cache-key base nor an output base, so a cache hit keeps
      the caller's taint for it.  The fix extends both base sets with the
      logic-written bases ([memexec_extend_bases]); under the frame condition
      "the call changes nothing outside C outputs and logic-written bases",
      the core [mt_reuse] is sound ([mt_reuse_extended_sound]).

    - GitHub #48 ([bug_taint_slevel_one_sided_branch_drops_taint]): under
      trace partitioning the two traces of a one-sided tainted test are kept
      apart past its post-dominator, where each trace closes the tainted
      scope separately.  The fix makes the engine join all partitions of a
      statement as soon as the statement closes the tainted scope of one of
      them ([partitions_must_merge]).  Where no partition closes a scope the
      filter keeps every tainted scope open ([ts_scope_kept_if_not_closing]),
      so partitions only need merging there; the merged assignment is sound
      for every pair of executions related by any partition or by the join
      ([ts_partition_merge_assign_sound]). *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes TaintState TaintDomain.

Import ListNotations.

(** ========================================================================= *)
(** Section 1 (#34): Mem_exec bases extended with logic-written bases        *)
(** ========================================================================= *)

(** [c_bases] are the bases computed by [mem_exec.ml] from C [Inout]
    (cache-key bases or output bases); [logic_written] are the bases whose
    taint was written by an ACSL annotation during the call (including its
    callees).  The engine uses the result both as cache-key bases and as
    output bases. *)
Definition memexec_extend_bases (c_bases logic_written : list base_id) : list base_id :=
  c_bases ++ List.filter (fun b => negb (base_in_list c_bases b)) logic_written.

Theorem memexec_extend_bases_spec : forall c_bases logic_written b,
  In b (memexec_extend_bases c_bases logic_written) <->
  In b c_bases \/ In b logic_written.
Proof.
  intros c w b. unfold memexec_extend_bases. rewrite in_app_iff, filter_In.
  split.
  - intros [H | [H _]]; [left | right]; exact H.
  - intros [H | H]; [left; exact H |].
    destruct (base_in_list c b) eqn:E.
    + left. unfold base_in_list in E. apply existsb_eqb_iff in E. exact E.
    + right. split; [exact H | reflexivity].
Qed.

(** Every logic-written base is both a cache-key base and an output base:
    the cache only matches when the caller's taint on it agrees, and a cache
    hit copies the callee's taint for it. *)
Theorem memexec_extend_bases_keeps_logic_written : forall c_bases logic_written b,
  In b logic_written -> In b (memexec_extend_bases c_bases logic_written).
Proof.
  intros c w b H. apply memexec_extend_bases_spec. right. exact H.
Qed.

Theorem memexec_extend_bases_keeps_c_bases : forall c_bases logic_written b,
  In b c_bases -> In b (memexec_extend_bases c_bases logic_written).
Proof.
  intros c w b H. apply memexec_extend_bases_spec. left. exact H.
Qed.

(** Filtering the callee's output state on the extended bases keeps the
    taint (data and control) of every logic-written base. *)
Theorem ts_filter_memexec_extended_keeps_taint : forall c_bases logic_written st b p,
  wf_single st -> In b logic_written ->
  (gamma_zone (ts_data st) b p ->
   gamma_zone (ts_data (ts_filter_memexec (memexec_extend_bases c_bases logic_written) st)) b p) /\
  (gamma_zone (ts_control st) b p ->
   gamma_zone (ts_control (ts_filter_memexec (memexec_extend_bases c_bases logic_written) st)) b p).
Proof.
  intros c w st b p (Hd & Hc & _) Hw.
  assert (Hk : base_in_list (memexec_extend_bases c w) b = true).
  { unfold base_in_list. apply existsb_eqb_iff.
    apply memexec_extend_bases_keeps_logic_written. exact Hw. }
  split; intros G; simpl; apply z_filter_base_sound; assumption.
Qed.

(** Soundness of a Mem_exec cache hit with the extended output bases: if
    the call leaves every bit outside its C outputs and its logic-written
    bases unchanged in both executions, [mt_reuse] on the extended bases
    over-approximates the taint after the call. *)
Theorem mt_reuse_extended_sound : forall Val env ns c_out logic_written cur_in prev_out
  (m1_in m2_in m1_out m2_out : base_id -> Z -> Val) cd,
  wf_multi cur_in -> wf_multi prev_out ->
  gamma_multi_rel env ns cur_in m1_in m2_in cd ->
  gamma_multi_rel env ns prev_out m1_out m2_out false ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ In b c_out -> ~ In b logic_written ->
     m1_out b p = m1_in b p /\ m2_out b p = m2_in b p) ->
  gamma_multi_rel env ns
    (mt_reuse (memexec_extend_bases c_out logic_written) cur_in prev_out)
    m1_out m2_out cd.
Proof.
  intros Val env ns c w cur_in prev_out m1_in m2_in m1_out m2_out cd
    H1 H2 Hin Hout Hframe.
  eapply mt_reuse_sound; [exact H1 | exact H2 | exact Hin | exact Hout |].
  intros b p Hb Hr Hn. apply Hframe; try assumption.
  - intros Hc. apply Hn. apply memexec_extend_bases_keeps_c_bases. exact Hc.
  - intros Hl. apply Hn. apply memexec_extend_bases_keeps_logic_written. exact Hl.
Qed.

(** ========================================================================= *)
(** Section 2 (#48): merging partitions where a tainted scope closes         *)
(** ========================================================================= *)

(** [cur] closes a tainted scope of [assumes] when it post-dominates one of
    its active tainted assume statements: [ts_filter_assumes] drops it. *)
Definition ss_scope_closes_at (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (assumes : stmt_set) : bool :=
  existsb (fun s => postdom cur s) assumes.

Definition ts_scope_closes_at (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (st : single_taint_state) : bool :=
  ss_scope_closes_at postdom cur (ts_assumes st).

Definition mt_scope_closes_at (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (st : multi_taint_state) : bool :=
  match st with
  | MTTop => false
  | MTMap m => existsb (fun kv => ts_scope_closes_at postdom cur (snd kv)) m
  end.

(** Engine decision: the partitions reaching [cur] must be joined before the
    transfer of [cur] iff [cur] closes a tainted scope in one of them. *)
Definition partitions_must_merge (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (partitions : list stmt_set) : bool :=
  existsb (ss_scope_closes_at postdom cur) partitions.

(** Join of all partitions, and the assignment of the post-dominator on it. *)
Definition ts_merge_partitions (partitions : list single_taint_state) : single_taint_state :=
  fold_right ts_join ts_empty partitions.

Definition ts_partition_merge_assign (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (lv : lval_info) (exp_deps : deps)
  (partitions : list single_taint_state) : single_taint_state :=
  ts_assign postdom cur lv exp_deps (ts_merge_partitions partitions).

Theorem ss_scope_closes_at_false_iff : forall postdom cur assumes,
  ss_scope_closes_at postdom cur assumes = false <->
  (forall s, In s assumes -> postdom cur s = false).
Proof.
  intros postdom cur a. unfold ss_scope_closes_at. split.
  - intros H s Hs. destruct (postdom cur s) eqn:E; [| reflexivity].
    assert (Ht : existsb (fun s0 => postdom cur s0) a = true)
      by (apply existsb_exists; exists s; split; assumption).
    congruence.
  - intros H. destruct (existsb (fun s => postdom cur s) a) eqn:E; [| reflexivity].
    apply existsb_exists in E. destruct E as [s [Hs Hp]].
    rewrite (H s Hs) in Hp. discriminate.
Qed.

(** Where [cur] closes no tainted scope, filtering keeps the state in a
    tainted scope: partitions need no merge there. *)
Theorem ts_scope_kept_if_not_closing : forall postdom cur st,
  wf_single st ->
  ts_scope_closes_at postdom cur st = false ->
  ts_is_in_tainted_scope st = true ->
  ts_is_in_tainted_scope (ts_filter_assumes postdom cur st) = true.
Proof.
  intros postdom cur st Hwf Hnc Hsc.
  apply ts_filter_assumes_active; [exact Hwf |].
  unfold ts_is_in_tainted_scope in Hsc. apply orb_true_iff in Hsc.
  destruct Hsc as [Htc | Hne]; [left; exact Htc | right].
  destruct (ts_assumes st) as [| s rest] eqn:Ea; [discriminate |].
  exists s. split; [left; reflexivity |].
  unfold ts_scope_closes_at in Hnc. rewrite Ea in Hnc.
  apply (proj1 (ss_scope_closes_at_false_iff postdom cur (s :: rest)) Hnc).
  left. reflexivity.
Qed.

(** Conversely, a statement where some partition leaves its tainted scope is
    a statement where the engine merges. *)
Theorem partitions_must_merge_if_scope_closed : forall postdom cur sts st,
  In st sts -> wf_single st ->
  ts_is_in_tainted_scope st = true ->
  ts_is_in_tainted_scope (ts_filter_assumes postdom cur st) = false ->
  partitions_must_merge postdom cur (map ts_assumes sts) = true.
Proof.
  intros postdom cur sts st Hin Hwf Hsc Hclosed.
  destruct (ts_scope_closes_at postdom cur st) eqn:E.
  - unfold partitions_must_merge. apply existsb_exists.
    exists (ts_assumes st). split; [apply in_map; exact Hin | exact E].
  - rewrite (ts_scope_kept_if_not_closing postdom cur st Hwf E Hsc) in Hclosed.
    discriminate.
Qed.

Theorem ts_merge_partitions_wf : forall sts,
  Forall wf_single sts -> wf_single (ts_merge_partitions sts).
Proof.
  induction sts as [| t rest IH]; intros Hall; simpl.
  - exact ts_empty_wf.
  - inversion Hall; subst. apply ts_join_wf; [assumption | apply IH; assumption].
Qed.

(** The join of the partitions relates every pair related by one of them. *)
Theorem ts_merge_partitions_sound : forall Val env sts st (m1 m2 : base_id -> Z -> Val) cd,
  Forall wf_single sts -> In st sts ->
  gamma_single_rel env st m1 m2 cd ->
  gamma_single_rel env (ts_merge_partitions sts) m1 m2 cd.
Proof.
  intros Val env sts. induction sts as [| t rest IH];
    intros st m1 m2 cd Hall Hin Hg; [destruct Hin |].
  inversion Hall; subst. simpl. destruct Hin as [-> | Hin].
  - apply ts_join_sound_l; [assumption | apply ts_merge_partitions_wf; assumption | exact Hg].
  - apply ts_join_sound_r; [assumption | apply ts_merge_partitions_wf; assumption |].
    eapply IH; eassumption.
Qed.

(** Filtering active assumes keeps a relation whose control divergence is
    witnessed by a tainted call or a non-post-dominated assume. *)
Lemma ts_filter_assumes_sound : forall Val env postdom cur st (m1 m2 : base_id -> Z -> Val) cd,
  wf_single st ->
  gamma_single_rel env st m1 m2 cd ->
  (cd = true ->
   ts_tainted_call st = true \/
   exists s, In s (ts_assumes st) /\ postdom cur s = false) ->
  gamma_single_rel env (ts_filter_assumes postdom cur st) m1 m2 cd.
Proof.
  intros Val env postdom cur st m1 m2 cd Hwf [Hmem _] Hact.
  split; [exact Hmem |].
  intros Hc. apply ts_filter_assumes_active; [exact Hwf | exact (Hact Hc)].
Qed.

(** Soundness of the merged post-dominator assignment (weak update, as in
    [ts_slevel_postdom_fixed]): every pair of executions related by the join
    of the partitions, in particular by any single partition, is related
    after the assignment. *)
Theorem ts_partition_merge_assign_sound : forall Val env postdom cur lv exp_deps sts
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  Forall wf_single sts -> wf_lval_info lv -> wf_deps exp_deps ->
  lv_is_singleton lv = false ->
  gamma_single_rel env (ts_merge_partitions sts) m1 m2 cd ->
  (cd = true ->
   ts_tainted_call (ts_merge_partitions sts) = true \/
   exists s, In s (ts_assumes (ts_merge_partitions sts)) /\ postdom cur s = false) ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_zone (lv_data lv) b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> in_range env b' p' ->
          (gamma_zone (lv_indirect lv) b' p' \/
           gamma_zone (deps_data exp_deps) b' p' \/
           gamma_zone (deps_indirect exp_deps) b' p') ->
          m1 b' p' = m2 b' p') ->
       m1' b p = m2' b p))) ->
  gamma_single_rel env (ts_partition_merge_assign postdom cur lv exp_deps sts) m1' m2' cd.
Proof.
  intros Val env postdom cur lv exp_deps sts m1 m2 m1' m2' cd
    Hall Hlv Hwd Hweak Hg Hact Hsem.
  unfold ts_partition_merge_assign, ts_assign.
  pose proof (ts_merge_partitions_wf sts Hall) as Hwm.
  eapply ts_assign_aux_weak_sound;
    [apply ts_filter_assumes_wf; exact Hwm | exact Hlv | exact Hwd | exact Hweak | | exact Hsem].
  apply ts_filter_assumes_sound; [exact Hwm | exact Hg | exact Hact].
Qed.

(** Strong-update counterpart: a merged state may still write a singleton
    lvalue (same target in every partition). *)
Theorem ts_partition_merge_assign_strong_sound : forall Val env postdom cur lv exp_deps sts
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  Forall wf_single sts -> wf_lval_info lv -> wf_deps exp_deps ->
  lv_is_singleton lv = true ->
  gamma_single_rel env (ts_merge_partitions sts) m1 m2 cd ->
  (cd = true ->
   ts_tainted_call (ts_merge_partitions sts) = true \/
   exists s, In s (ts_assumes (ts_merge_partitions sts)) /\ postdom cur s = false) ->
  (forall b p, 0 <= b -> in_range env b p ->
     if zone_memb (lv_data lv) b p then
       (cd = false ->
        (forall b' p', 0 <= b' -> in_range env b' p' ->
           (gamma_zone (lv_indirect lv) b' p' \/
            gamma_zone (deps_data exp_deps) b' p' \/
            gamma_zone (deps_indirect exp_deps) b' p') ->
           m1 b' p' = m2 b' p') ->
        m1' b p = m2' b p)
     else
       m1' b p = m1 b p /\ m2' b p = m2 b p) ->
  gamma_single_rel env (ts_partition_merge_assign postdom cur lv exp_deps sts) m1' m2' cd.
Proof.
  intros Val env postdom cur lv exp_deps sts m1 m2 m1' m2' cd
    Hall Hlv Hwd Hsing Hg Hact Hsem.
  unfold ts_partition_merge_assign, ts_assign.
  pose proof (ts_merge_partitions_wf sts Hall) as Hwm.
  eapply ts_assign_aux_strong_sound;
    [apply ts_filter_assumes_wf; exact Hwm | exact Hlv | exact Hwd | exact Hsing | | exact Hsem].
  apply ts_filter_assumes_sound; [exact Hwm | exact Hg | exact Hact].
Qed.

(** The fixed #48 model [ts_slevel_postdom_fixed] is the merged assignment of
    the two partitions with the joined target. *)
Theorem ts_slevel_postdom_fixed_is_merge : forall postdom cur lv_f lv_t exp_deps st_f st_t,
  ts_slevel_postdom_fixed postdom cur lv_f lv_t exp_deps st_f st_t =
  ts_assign postdom cur
    (mk_lval_info (z_join (lv_data lv_f) (lv_data lv_t))
                  (z_join (lv_indirect lv_f) (lv_indirect lv_t)) false)
    exp_deps (ts_join st_f st_t).
Proof. reflexivity. Qed.
