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
From HptmapVerified Require Import HptTree HptTreeOps HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes TaintState TaintDomain.

Import ListNotations.
Open Scope Z_scope.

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
  (gamma_tzone (ts_data st) b p ->
   gamma_tzone (ts_data (ts_filter_memexec (memexec_extend_bases c_bases logic_written) st)) b p) /\
  (gamma_tzone (ts_control st) b p ->
   gamma_tzone (ts_control (ts_filter_memexec (memexec_extend_bases c_bases logic_written) st)) b p).
Proof.
  intros c w st b p (Hd & Hc & _) Hw.
  assert (Hk : base_in_list (memexec_extend_bases c w) b = true).
  { unfold base_in_list. apply existsb_eqb_iff.
    apply memexec_extend_bases_keeps_logic_written. exact Hw. }
  split; intros G; simpl; apply tz_filter_base_sound; assumption.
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

Lemma tz_filter_base_iff : forall fb z b p,
  wf_tzone z -> fb b = true ->
  (gamma_tzone (tz_filter_base fb z) b p <-> gamma_tzone z b p).
Proof.
  intros fb z b p Hwf Hfb. split.
  - destruct z as [[| l] o | m]; simpl in *; [intro Hg; exact Hg | |].
    + apply wf_bs_fin_iff in Hwf as [S _]. intro Hg.
      apply ls_filter_in in Hg; [exact (proj2 Hg) | exact S].
    + destruct Hwf as [Hm _].
      rewrite pt_find_filter_hc by ((intro; reflexivity) || exact Hm).
      destruct (pt_find b m) as [s |] eqn:E; [rewrite Hfb |]; intro Hg; exact Hg.
  - apply tz_filter_base_sound; assumption.
Qed.

(** Cache-key extension invariant (#34): if two caller input states agree
    after filtering on [memexec_extend_bases c_in logic_written], then they
    agree bit-for-bit on data and control taint for every base in [c_in] or
    [logic_written]. *)
Theorem ts_filter_memexec_extended_key_agree : forall c_in logic_written cur_in prev_in b p,
  wf_single cur_in -> wf_single prev_in ->
  ts_filter_memexec (memexec_extend_bases c_in logic_written) cur_in =
  ts_filter_memexec (memexec_extend_bases c_in logic_written) prev_in ->
  (In b c_in \/ In b logic_written) ->
  (gamma_tzone (ts_data cur_in) b p <-> gamma_tzone (ts_data prev_in) b p) /\
  (gamma_tzone (ts_control cur_in) b p <-> gamma_tzone (ts_control prev_in) b p).
Proof.
  intros c w cur prev b p (Hd1 & Hc1 & _) (Hd2 & Hc2 & _) Heq Hin.
  assert (Hk : base_in_list (memexec_extend_bases c w) b = true).
  { unfold base_in_list. apply existsb_eqb_iff.
    apply memexec_extend_bases_spec. exact Hin. }
  assert (Heq_d : ts_data (ts_filter_memexec (memexec_extend_bases c w) cur) =
                  ts_data (ts_filter_memexec (memexec_extend_bases c w) prev)).
  { rewrite Heq. reflexivity. }
  assert (Heq_c : ts_control (ts_filter_memexec (memexec_extend_bases c w) cur) =
                  ts_control (ts_filter_memexec (memexec_extend_bases c w) prev)).
  { rewrite Heq. reflexivity. }
  simpl in Heq_d, Heq_c.
  split.
  - rewrite <- (tz_filter_base_iff (fun b0 => base_in_list (memexec_extend_bases c w) b0) (ts_data cur) b p Hd1 Hk).
    rewrite <- (tz_filter_base_iff (fun b0 => base_in_list (memexec_extend_bases c w) b0) (ts_data prev) b p Hd2 Hk).
    rewrite Heq_d. reflexivity.
  - rewrite <- (tz_filter_base_iff (fun b0 => base_in_list (memexec_extend_bases c w) b0) (ts_control cur) b p Hc1 Hk).
    rewrite <- (tz_filter_base_iff (fun b0 => base_in_list (memexec_extend_bases c w) b0) (ts_control prev) b p Hc2 Hk).
    rewrite Heq_c. reflexivity.
Qed.

(** Partial-write preservation on logic-written bases (e34_partial_array shape):
    when [cur_in] and [prev_in] agree on the extended cache key
    [memexec_extend_bases c_in logic_written] and [prev_out] preserves
    [prev_in]'s taint on non-overwritten bit [(b, p)] of [b \in logic_written],
    [ts_reuse_memexec] on the extended output bases preserves [cur_in]'s taint
    on [(b, p)]. *)
Theorem ts_reuse_extended_key_preserves_partial_taint :
  forall c_in c_out logic_written cur_in prev_in prev_out b p,
  wf_single cur_in -> wf_single prev_in -> wf_single prev_out ->
  ts_filter_memexec (memexec_extend_bases c_in logic_written) cur_in =
  ts_filter_memexec (memexec_extend_bases c_in logic_written) prev_in ->
  In b logic_written ->
  (gamma_tzone (ts_data prev_in) b p -> gamma_tzone (ts_data prev_out) b p) ->
  (gamma_tzone (ts_control prev_in) b p -> gamma_tzone (ts_control prev_out) b p) ->
  (gamma_tzone (ts_data cur_in) b p ->
   gamma_tzone (ts_data (ts_reuse_memexec (memexec_extend_bases c_out logic_written) cur_in prev_out)) b p) /\
  (gamma_tzone (ts_control cur_in) b p ->
   gamma_tzone (ts_control (ts_reuse_memexec (memexec_extend_bases c_out logic_written) cur_in prev_out)) b p).
Proof.
  intros c_in c_out w cur_in prev_in prev_out b p Hc Hp Ho Hkey Hw Hpres_d Hpres_c.
  destruct (ts_filter_memexec_extended_key_agree c_in w cur_in prev_in b p Hc Hp Hkey (or_intror Hw))
    as [Hgd Hgc].
  pose proof (ts_remove_bases_wf (memexec_extend_bases c_out w) cur_in Hc) as (Hkd & Hkc & _).
  destruct Ho as (Hod & Hoc & _).
  split; intros G; simpl; apply tz_join_sound; try assumption; right.
  - apply Hpres_d. apply Hgd. exact G.
  - apply Hpres_c. apply Hgc. exact G.
Qed.

(** Relational concretization restricted to a set of cache-key bases. *)
Definition gamma_single_rel_on {Val : Type} (env : model_env) (bases : list base_id)
  (st : single_taint_state) (m1 m2 : base_id -> Z -> Val) (ctrl_diff : bool) : Prop :=
  (forall b p, 0 <= b -> in_range env b p -> In b bases ->
     ~ gamma_tzone (ts_data st) b p ->
     ~ gamma_tzone (ts_control st) b p ->
     m1 b p = m2 b p) /\
  (ctrl_diff = true -> ts_is_in_tainted_scope st = true).

Definition gamma_multi_rel_on {Val : Type} (env : model_env) (ns : taint_ns) (bases : list base_id)
  (st : multi_taint_state) (m1 m2 : base_id -> Z -> Val) (ctrl_diff : bool) : Prop :=
  match st with
  | MTTop => True
  | MTMap m => gamma_single_rel_on env bases (mt_find_or_empty ns m) m1 m2 ctrl_diff
  end.

(** Full relational soundness of Mem_exec cache-key extension (#34):
    if [cur_in] and [prev_in] match on [memexec_extend_bases c_in logic_written],
    and the cached callee summary [prev_out] is sound for every input pair
    conforming to [prev_in] on [c_in \/ logic_written], then reusing [prev_out]
    with [memexec_extend_bases c_out logic_written] is sound for [cur_in]. *)
Theorem mt_reuse_extended_key_sound :
  forall Val env ns c_in c_out logic_written cur_in prev_in prev_out
    (m1_in m2_in m1_out m2_out : base_id -> Z -> Val) cd,
  wf_multi cur_in -> wf_multi prev_in -> wf_multi prev_out ->
  mt_filter (memexec_extend_bases c_in logic_written) cur_in =
  mt_filter (memexec_extend_bases c_in logic_written) prev_in ->
  gamma_multi_rel env ns cur_in m1_in m2_in cd ->
  (gamma_multi_rel_on env ns (memexec_extend_bases c_in logic_written) prev_in m1_in m2_in cd ->
   gamma_multi_rel env ns prev_out m1_out m2_out false) ->
  (forall b p, 0 <= b -> in_range env b p ->
     ~ In b c_out -> ~ In b logic_written ->
     m1_out b p = m1_in b p /\ m2_out b p = m2_in b p) ->
  gamma_multi_rel env ns
    (mt_reuse (memexec_extend_bases c_out logic_written) cur_in prev_out)
    m1_out m2_out cd.
Proof.
  intros Val env ns c_in c_out w cur_in prev_in prev_out m1_in m2_in m1_out m2_out cd
    Hcur Hprev Hout Hkey Hin Hcallee Hframe.
  eapply mt_reuse_extended_sound; [exact Hcur | exact Hout | exact Hin | | exact Hframe].
  apply Hcallee.
  destruct cur_in as [| m_c], prev_in as [| m_p]; simpl in *; try discriminate; try exact I.
  injection Hkey as Hm.
  assert (Hf : pt_find ns (pt_map (ts_filter_memexec (memexec_extend_bases c_in w)) m_c) =
               pt_find ns (pt_map (ts_filter_memexec (memexec_extend_bases c_in w)) m_p)).
  { rewrite Hm. reflexivity. }
  rewrite !pt_find_map in Hf.
  unfold mt_find_or_empty in *.
  destruct Hcur as [_ Hwf_c], Hprev as [_ Hwf_p].
  destruct (pt_find ns m_c) as [st_c |] eqn:Ec, (pt_find ns m_p) as [st_p |] eqn:Ep;
    try (simpl in Hf; discriminate).
  - assert (Hst : ts_filter_memexec (memexec_extend_bases c_in w) st_c =
                  ts_filter_memexec (memexec_extend_bases c_in w) st_p).
    { exact (f_equal (fun o => match o with Some x => x | None => ts_empty end) Hf). }
    destruct Hin as [Hmem Hcd]. split.
    + intros b p Hb Hr Hinb Hnd Hnc.
      apply memexec_extend_bases_spec in Hinb.
      destruct (ts_filter_memexec_extended_key_agree c_in w st_c st_p b p
                  (proj2 (Hwf_c ns st_c Ec)) (proj2 (Hwf_p ns st_p Ep)) Hst Hinb) as [Hgd Hgc].
      apply Hmem; try assumption; intro H; [apply Hnd; apply Hgd | apply Hnc; apply Hgc]; exact H.
    + intro Hc. specialize (Hcd Hc).
      assert (Ha : ts_assumes (ts_filter_memexec (memexec_extend_bases c_in w) st_c) =
                   ts_assumes (ts_filter_memexec (memexec_extend_bases c_in w) st_p))
        by (rewrite Hst; reflexivity).
      assert (Ht : ts_tainted_call (ts_filter_memexec (memexec_extend_bases c_in w) st_c) =
                   ts_tainted_call (ts_filter_memexec (memexec_extend_bases c_in w) st_p))
        by (rewrite Hst; reflexivity).
      simpl in Ha, Ht. unfold ts_is_in_tainted_scope in *.
      rewrite <- Ha, <- Ht. exact Hcd.
  - destruct Hin as [Hmem Hcd]. split; [intros b p Hb Hr _ Hnd Hnc; apply Hmem; assumption | exact Hcd].
Qed.

(** Negative witness (#34, e34_partial_array shape): an unextended cache key
    [c_in = []] falsely matches a caller with [a[0]] tainted against a cached
    call where [a] was untainted and the callee only tainted [a[1]] via ACSL.
    Reusing [prev_out] then wipes [a[0]]'s taint, whereas the extended cache
    key [memexec_extend_bases [] [1]] rejects the false match. *)
Theorem memexec_unextended_key_partial_array_unsound :
  let env : model_env := fun b =>
    if b =? 1 then mk_base_info BKGlobal (VKnown 0 63) false
    else mk_base_info BKGlobal VInvalid false in
  let prev_in := ts_empty in
  let prev_out := mk_single_taint (tz_inject 1 (IItvList [(32, 63)])) tz_bottom ss_empty false in
  let cur_in := mk_single_taint (tz_inject 1 (IItvList [(0, 31)])) tz_bottom ss_empty false in
  let reused := ts_reuse_memexec (memexec_extend_bases [] [1]) cur_in prev_out in
  let m1 : base_id -> Z -> Z := fun _ _ => 0 in
  let m2 : base_id -> Z -> Z := fun b p => if (b =? 1) && (p =? 0) then 1 else 0 in
  ts_filter_memexec [] cur_in = ts_filter_memexec [] prev_in /\
  tzone_memb (ts_data reused) 1 0 = false /\
  ~ gamma_single_rel env reused m1 m2 false /\
  ts_filter_memexec (memexec_extend_bases [] [1]) cur_in <>
  ts_filter_memexec (memexec_extend_bases [] [1]) prev_in.
Proof.
  intros env prev_in prev_out cur_in reused m1 m2.
  split; [| split; [| split]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros [Hmem _].
    assert (Heq : m1 1 0 = m2 1 0).
    { apply (Hmem 1 0);
        [lia
        | exists 64; split; [vm_compute; reflexivity | lia]
        | intro Hg; vm_compute in Hg; destruct Hg as [[Hgt _] | []]; exact (Hgt eq_refl)
        | intro Hg; vm_compute in Hg; exact Hg]. }
    vm_compute in Heq. discriminate.
  - intro H.
    apply (f_equal (fun st => tzone_memb (ts_data st) 1 0)) in H.
    vm_compute in H. discriminate.
Qed.

(** ========================================================================= *)
(** Section 2 (#48): merging partitions where a tainted scope closes         *)
(** ========================================================================= *)

(** [cur] closes a tainted scope of [assumes] when it post-dominates one of
    its active tainted assume statements: [ts_filter_assumes] drops it. *)
Definition ss_scope_closes_at_list (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (assumes : list stmt_id) : bool :=
  existsb (fun s => postdom cur s) assumes.

Definition ss_scope_closes_at (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (assumes : stmt_set) : bool :=
  ss_scope_closes_at_list postdom cur (ss_elements assumes).

Definition ts_scope_closes_at (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (st : single_taint_state) : bool :=
  ss_scope_closes_at postdom cur (ts_assumes st).

Definition mt_scope_closes_at (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (st : multi_taint_state) : bool :=
  match st with
  | MTTop => false
  | MTMap m => existsb (fun kv => ts_scope_closes_at postdom cur (snd kv)) (pt_to_list m)
  end.

(** Engine decision: the partitions reaching [cur] must be joined before the
    transfer of [cur] iff [cur] closes a tainted scope in one of them.
    Takes [list (list stmt_id)] so the Frama-C engine hook ABI is unchanged. *)
Definition partitions_must_merge (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (partitions : list (list stmt_id)) : bool :=
  existsb (ss_scope_closes_at_list postdom cur) partitions.

(** Join of all partitions, and the assignment of the post-dominator on it. *)
Definition ts_merge_partitions (partitions : list single_taint_state) : single_taint_state :=
  fold_right ts_join ts_empty partitions.

Definition ts_partition_merge_assign (postdom : stmt_id -> stmt_id -> bool)
  (cur : stmt_id) (lv : lval_info) (exp_deps : deps)
  (partitions : list single_taint_state) : single_taint_state :=
  ts_assign postdom cur lv exp_deps (ts_merge_partitions partitions).

Theorem ss_scope_closes_at_false_iff : forall postdom cur assumes,
  wf_stmt_set assumes ->
  (ss_scope_closes_at postdom cur assumes = false <->
   (forall s, ss_mem s assumes = true -> postdom cur s = false)).
Proof.
  intros postdom cur a Hwa. unfold ss_scope_closes_at, ss_scope_closes_at_list. split.
  - intros H s Hs. destruct (postdom cur s) eqn:E; [| reflexivity].
    assert (Ht : existsb (fun s0 => postdom cur s0) (ss_elements a) = true).
    { apply existsb_exists. exists s. split; [apply (ss_mem_spec s a Hwa); exact Hs | exact E]. }
    congruence.
  - intros H. destruct (existsb (fun s => postdom cur s) (ss_elements a)) eqn:E; [| reflexivity].
    apply existsb_exists in E as [s [Hs Hp]].
    apply (ss_mem_spec s a Hwa) in Hs. rewrite (H s Hs) in Hp. discriminate.
Qed.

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
  apply negb_true_iff in Hne.
  destruct Hwf as (_ & _ & Ha).
  apply (ss_nonempty_inhabited _ Ha) in Hne as [s Hs].
  exists s. split; [exact Hs |].
  unfold ts_scope_closes_at in Hnc.
  exact (proj1 (ss_scope_closes_at_false_iff postdom cur _ Ha) Hnc s Hs).
Qed.

Theorem partitions_must_merge_if_scope_closed : forall postdom cur sts st,
  In st sts -> wf_single st ->
  ts_is_in_tainted_scope st = true ->
  ts_is_in_tainted_scope (ts_filter_assumes postdom cur st) = false ->
  partitions_must_merge postdom cur (map (fun t => ss_elements (ts_assumes t)) sts) = true.
Proof.
  intros postdom cur sts st Hin Hwf Hsc Hclosed.
  destruct (ts_scope_closes_at postdom cur st) eqn:E.
  - unfold partitions_must_merge. apply existsb_exists.
    exists (ss_elements (ts_assumes st)). split; [apply (in_map (fun t => ss_elements (ts_assumes t))); exact Hin | exact E].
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
   exists s, ss_mem s (ts_assumes st) = true /\ postdom cur s = false) ->
  gamma_single_rel env (ts_filter_assumes postdom cur st) m1 m2 cd.
Proof.
  intros Val env postdom cur st m1 m2 cd Hwf [Hmem _] Hact.
  split; [exact Hmem |].
  intros Hc. apply ts_filter_assumes_active; [exact Hwf | exact (Hact Hc)].
Qed.

Theorem ts_partition_merge_assign_sound : forall Val env postdom cur lv exp_deps sts
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  Forall wf_single sts -> wf_lval_info lv -> wf_deps exp_deps ->
  lv_is_singleton lv = false ->
  gamma_single_rel env (ts_merge_partitions sts) m1 m2 cd ->
  (cd = true ->
   ts_tainted_call (ts_merge_partitions sts) = true \/
   exists s, ss_mem s (ts_assumes (ts_merge_partitions sts)) = true /\ postdom cur s = false) ->
  (forall b p, 0 <= b -> in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_tzone (lv_data lv) b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> in_range env b' p' ->
          (gamma_tzone (lv_indirect lv) b' p' \/
           gamma_tzone (deps_data exp_deps) b' p' \/
           gamma_tzone (deps_indirect exp_deps) b' p') ->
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

Theorem ts_partition_merge_assign_strong_sound : forall Val env postdom cur lv exp_deps sts
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  Forall wf_single sts -> wf_lval_info lv -> wf_deps exp_deps ->
  lv_is_singleton lv = true ->
  gamma_single_rel env (ts_merge_partitions sts) m1 m2 cd ->
  (cd = true ->
   ts_tainted_call (ts_merge_partitions sts) = true \/
   exists s, ss_mem s (ts_assumes (ts_merge_partitions sts)) = true /\ postdom cur s = false) ->
  (forall b p, 0 <= b -> in_range env b p ->
     if tzone_memb (lv_data lv) b p then
       (cd = false ->
        (forall b' p', 0 <= b' -> in_range env b' p' ->
           (gamma_tzone (lv_indirect lv) b' p' \/
            gamma_tzone (deps_data exp_deps) b' p' \/
            gamma_tzone (deps_indirect exp_deps) b' p') ->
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

Theorem partitions_must_merge_conservative_true : forall postdom cur partitions p s,
  In p partitions -> In s p -> postdom cur s = true ->
  partitions_must_merge postdom cur partitions = true.
Proof.
  intros postdom cur partitions p s Hp Hs Ht.
  unfold partitions_must_merge, ss_scope_closes_at_list.
  apply existsb_exists. exists p. split; [exact Hp |].
  apply existsb_exists. exists s. split; [exact Hs | exact Ht].
Qed.

Theorem ts_slevel_postdom_fixed_is_merge : forall postdom cur lv_f lv_t exp_deps st_f st_t,
  ts_slevel_postdom_fixed postdom cur lv_f lv_t exp_deps st_f st_t =
  ts_assign postdom cur
    (mk_lval_info (tz_join (lv_data lv_f) (lv_data lv_t))
                  (tz_join (lv_indirect lv_f) (lv_indirect lv_t)) false)
    exp_deps (ts_join st_f st_t).
Proof. reflexivity. Qed.
