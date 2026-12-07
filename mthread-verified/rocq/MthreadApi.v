(** * MthreadApi: extracted OCaml API facade and upstream bug models for [Mthread_core].

    Exports all verified [Mthread_core] operations under the [api_*] prefix
    using non-dependent types for clean Zarith OCaml extraction (zero
    [Obj.magic], zero [assert false], zero [==], zero mutable state), together
    with faithful [api_*_upstream] models of the 9 confirmed Frama-C 34.0~beta
    soundness defects (#95-#103) and 2 design witnesses for formal refutation
    in [NegativeWitnesses.v] and Part E differential contrast. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MthreadVerified Require Import MthreadTypes LocksetDomain Interferences MthreadFixpoint.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Sorted sets, trilean, multiplicity, and status operations      *)
(** ========================================================================= *)

Definition api_zset_empty : zset := zset_empty.
Definition api_zset_singleton (x : Z) : zset := zset_singleton x.
Definition api_zset_add (x : Z) (s : zset) : zset := zset_add x s.
Definition api_zset_remove (x : Z) (s : zset) : zset := zset_remove x s.
Definition api_zset_union (s1 s2 : zset) : zset := zset_union s1 s2.
Definition api_zset_inter (s1 s2 : zset) : zset := zset_inter s1 s2.
Definition api_zset_memb (x : Z) (s : zset) : bool := zset_memb x s.
Definition api_zset_disjoint (s1 s2 : zset) : bool := zset_disjoint s1 s2.
Definition api_zset_subset (s1 s2 : zset) : bool := zset_subset s1 s2.
Definition api_zset_eqb (s1 s2 : zset) : bool := zset_eqb s1 s2.

Definition api_tri_true : trilean := TTrue.
Definition api_tri_false : trilean := TFalse.
Definition api_tri_unknown : trilean := TUnknown.
Definition api_tri_eqb (a b : trilean) : bool := tri_eqb a b.
Definition api_tri_leb (a b : trilean) : bool := tri_leb a b.
Definition api_tri_join (a b : trilean) : trilean := tri_join a b.
Definition api_tri_maybe_true (a : trilean) : bool := tri_maybe_true a.
Definition api_tri_maybe_false (a : trilean) : bool := tri_maybe_false a.

Definition api_mult_unique : thread_mult := MUnique.
Definition api_mult_replicated : thread_mult := MReplicated.
Definition api_mult_join (m1 m2 : thread_mult) : thread_mult := mult_join m1 m2.
Definition api_mult_is_replicated (m : thread_mult) : bool := mult_is_replicated m.

Definition api_ts_default : thread_status := ts_default.
Definition api_ts_top : thread_status := ts_top.
Definition api_ts_make (r c : trilean) (m : thread_mult) : thread_status := mk_tstatus r c m.
Definition api_ts_join (s1 s2 : thread_status) : thread_status := ts_join s1 s2.
Definition api_ts_leb (s1 s2 : thread_status) : bool := ts_leb s1 s2.

Definition api_ms_locked : mutex_status := MLocked.
Definition api_ms_unlocked : mutex_status := MUnlocked.
Definition api_ms_join (a b : mutex_status) : mutex_status := ms_join a b.
Definition api_ms_leb (a b : mutex_status) : bool := ms_leb a b.

(** ========================================================================= *)
(** Section 2: Abstract values, memory, and [MemoryZone] access footprints    *)
(** ========================================================================= *)

Definition api_aval_top : aval := ATop.
Definition api_aval_bot : aval := aval_bot.
Definition api_aval_singleton (v : Z) : aval := aval_singleton v.
Definition api_aval_join (a1 a2 : aval) : aval := aval_join a1 a2.
Definition api_aval_widen (cap : nat) (a1 a2 : aval) : aval := aval_widen cap a1 a2.
Definition api_aval_is_included (a1 a2 : aval) : bool := aval_is_included a1 a2.

Definition api_mem_top : abs_mem := MTop.
Definition api_mem_empty : abs_mem := MMap [].
Definition api_mem_get (b : base_id) (am : abs_mem) : aval := am_get b am.
Definition api_mem_set (b : base_id) (v : aval) (am : abs_mem) : abs_mem := am_set b v am.
Definition api_mem_join (am1 am2 : abs_mem) : abs_mem := am_join am1 am2.
Definition api_mem_widen (cap : nat) (am1 am2 : abs_mem) : abs_mem := am_widen cap am1 am2.
Definition api_mem_is_included (am1 am2 : abs_mem) : bool := am_is_included am1 am2.
Definition api_mem_overwrite (bs : zset) (on_m by_m : abs_mem) : abs_mem := am_overwrite_bases bs on_m by_m.
Definition api_mem_project (bs : zset) (am : abs_mem) : abs_mem := am_project_bases bs am.

Definition api_zone_bottom : zone := z_bottom.
Definition api_zone_top : zone := z_top.
Definition api_zone_base (b : base_id) : zone := z_inject b itv_top.
Definition api_zone_join (z1 z2 : zone) : zone := z_join z1 z2.
Definition api_zone_is_included (z1 z2 : zone) : bool := z_is_included z1 z2.

Definition api_access_bottom : access_fp := access_bottom.
Definition api_access_make (r w : zone) : access_fp := mk_access r w.
Definition api_access_join (a1 a2 : access_fp) : access_fp := access_join a1 a2.
Definition api_access_write_bases (sh : zset) (a : access_fp) : zset := access_write_bases sh a.

(** ========================================================================= *)
(** Section 3: [LocksetDomain] registers, domain state, and protection        *)
(** ========================================================================= *)

Definition api_tr_top : thread_reg := tr_top.
Definition api_tr_register (t : thread_id) (tr : thread_reg) : thread_reg := tr_register_one t tr.
Definition api_tr_start (keys : option zset) (tr : thread_reg) : thread_reg := tr_start keys tr.
Definition api_tr_suspend (keys : option zset) (tr : thread_reg) : thread_reg := tr_suspend keys tr.
Definition api_tr_cancel (keys : option zset) (tr : thread_reg) : thread_reg := tr_cancel keys tr.
Definition api_tr_join (tr1 tr2 : thread_reg) : thread_reg := tr_join tr1 tr2.
Definition api_tr_is_included (tr1 tr2 : thread_reg) : bool := tr_is_included tr1 tr2.
Definition api_tr_status (t : thread_id) (tr : thread_reg) : thread_status := tr_status t tr.

Definition api_mr_top : mutex_reg := mr_top.
Definition api_mr_register (m : mutex_id) (mr : mutex_reg) : mutex_reg := mr_register_one m mr.
Definition api_mr_lock (keys : option zset) (mr : mutex_reg) : mutex_reg := mr_lock keys mr.
Definition api_mr_unlock (keys : option zset) (mr : mutex_reg) : mutex_reg := mr_unlock keys mr.
Definition api_mr_join (mr1 mr2 : mutex_reg) : mutex_reg := mr_join mr1 mr2.
Definition api_mr_is_included (mr1 mr2 : mutex_reg) : bool := mr_is_included mr1 mr2.
Definition api_mr_locked (mr : mutex_reg) : zset := mr_locked_mutexes mr.

Definition api_mt_top : mt_domain_state := mt_top.
Definition api_mt_default : mt_domain_state := mt_default.
Definition api_mt_empty (isrs : list thread_id) : mt_domain_state := mt_empty isrs.
Definition api_mt_make (tr : thread_reg) (mr : mutex_reg) (ret : aval) (res : res_map) : mt_domain_state :=
  mk_mt_state tr mr ret res.
Definition api_mt_join (s1 s2 : mt_domain_state) : mt_domain_state := mt_join s1 s2.
Definition api_mt_widen (cap : nat) (s1 s2 : mt_domain_state) : mt_domain_state := mt_widen cap s1 s2.
Definition api_mt_narrow (s1 s2 : mt_domain_state) : mt_domain_state := mt_narrow s1 s2.
Definition api_mt_is_included (s1 s2 : mt_domain_state) : bool := mt_is_included s1 s2.
Definition api_mt_locked (s : mt_domain_state) : zset := mt_locked_mutexes s.
Definition api_mt_filter_memexec (bs : zset) (s : mt_domain_state) : mt_domain_state := mt_filter_memexec bs s.
Definition api_mt_reuse_memexec (bs : zset) (ci po : mt_domain_state) : mt_domain_state := mt_reuse_memexec bs ci po.

Definition api_locksets_protect (l1 l2 : zset) : bool := locksets_protect l1 l2.
Definition api_cfg_locks_pre (locks_before _locks_after : zset) : zset := locks_before.

(** ========================================================================= *)
(** Section 4: Interferences, shared bases, and fixpoint operations           *)
(** ========================================================================= *)

Definition api_interf_make (m : abs_mem) (lks : zset) (acc : access_fp) : interference :=
  mk_interf m lks acc.
Definition api_interf_is_included (l r : interference) : bool := interf_is_included l r.
Definition api_interf_join (l r : interference) : interference := interf_join l r.
Definition api_interf_widen (cap : nat) (l r : interference) : interference := interf_widen cap l r.
Definition api_by_pos_add_and_widen (d p cap : nat) (pos : pos_id) (i : interference) (m : by_pos_map) : by_pos_map :=
  by_pos_add_and_widen d p cap pos i m.

Definition api_itbl_make (entries : list (thread_id * interference)) (sh : zset) : interf_table :=
  mk_itbl entries sh.
Definition api_can_thread_interfere (cur other : thread_id) (tr : thread_reg) : bool :=
  can_thread_interfere cur other tr.
Definition api_applicable (cur : thread_id) (st : mt_domain_state) (tbl : interf_table) : option interference :=
  applicable_interferences cur st tbl.
Definition api_inject (cur : thread_id) (st : mt_domain_state) (tbl : interf_table) (mem : abs_mem) : abs_mem :=
  inject_interferences cur st tbl mem.
Definition api_inject_after_change (cur : thread_id) (st : mt_domain_state) (tbl : interf_table)
  (acc : access_fp) (mem : abs_mem) : abs_mem :=
  inject_after_change cur st tbl acc mem.
Definition api_inject_after_unlock (cur : thread_id) (st : mt_domain_state) (tbl : interf_table) (mem : abs_mem) : abs_mem :=
  inject_after_unlock cur st tbl mem.

Definition api_tba_make (th : thread_id) (rs ws : zset) : thread_base_access :=
  mk_tb_access th rs ws.
Definition api_compute_shared_bases (tr : thread_reg) (accs : list thread_base_access) : zset :=
  compute_shared_bases tr accs.
Definition api_write_summary_widen (cap : nat) (old_w new_w : abs_mem) : abs_mem :=
  mt_write_summary_widen cap old_w new_w.
Definition api_fixpoint_inject_iter (fuel : nat) (cur : thread_id) (st : mt_domain_state)
  (tbl : interf_table) (mem : abs_mem) : abs_mem :=
  fixpoint_inject_iter fuel cur st tbl mem.

(** ========================================================================= *)
(** Section 5: Faithful upstream Frama-C 34.0~beta buggy models (#95-#103)    *)
(** ========================================================================= *)

(** #95 (`mt_register.ml:83-98`): [Make.update] folds a strong update over
    every candidate key in [keys] instead of a weak update. *)
Fixpoint mr_strong_fold_upstream (f : mutex_status -> mutex_status)
  (ks : list mutex_id) (mr : mutex_reg) : mutex_reg :=
  match ks with
  | [] => mr
  | m :: r => mr_strong_fold_upstream f r (am_add m (f (mr_status m mr)) mr)
  end.

Definition api_mr_lock_upstream (keys : option zset) (mr : mutex_reg) : mutex_reg :=
  match keys with
  | None => mr
  | Some ks => mr_strong_fold_upstream (fun _ => MLocked) ks mr
  end.

Fixpoint tr_strong_fold_upstream (f : thread_status -> thread_status)
  (ks : list thread_id) (tr : thread_reg) : thread_reg :=
  match ks with
  | [] => tr
  | t :: r => tr_strong_fold_upstream f r (am_add t (f (tr_status t tr)) tr)
  end.

Definition api_tr_suspend_upstream (keys : option zset) (tr : thread_reg) : thread_reg :=
  match keys with
  | None => tr
  | Some ks => tr_strong_fold_upstream ts_on_suspend ks tr
  end.

(** #96 (`mt_domain.ml:269-270`, `mt_analysis_hooks.ml:676-696`):
    on an invalid/imprecise mutex ID ([None]), [Result.log ~error:(post, top)]
    returns [mr] unchanged, preserving stale [MLocked] entries. *)
Definition api_mr_unlock_upstream (keys : option zset) (mr : mutex_reg) : mutex_reg :=
  match keys with
  | None => mr
  | Some ks => mr_strong_fold_upstream (fun _ => MUnlocked) ks mr
  end.

(** #97 (`interferences.ml:307-318`): unconditionally filters out
    [other_th = cur_th] even when [cur_th] is self-replicated. *)
Definition api_can_thread_interfere_upstream (cur_th other_th : thread_id) (tr : thread_reg) : bool :=
  tri_maybe_true (ts_running (tr_status other_th tr)) && negb (Z.eqb other_th cur_th).

(** #98 (`interferences.ml:42-43`): [Interference.is_included] checks only
    [if_mem], ignoring [acc_write] and [if_locks]. *)
Definition api_interf_is_included_upstream (l r : interference) : bool :=
  am_is_included (if_mem l) (if_mem r).

Definition api_by_pos_add_upstream (delay period cap : nat) (pos : pos_id)
  (i : interference) (m : by_pos_map) : by_pos_map :=
  match am_find pos m with
  | None => am_add pos (mk_pos_entry i delay) m
  | Some prev =>
      if api_interf_is_included_upstream i (pe_interf prev) then m
      else
        let joined := interf_join (pe_interf prev) i in
        match pe_counter prev with
        | S c => am_add pos (mk_pos_entry joined c) m
        | O => am_add pos (mk_pos_entry (interf_widen cap (pe_interf prev) joined) period) m
        end
  end.

(** #99 (`mt_shared_vars.ml:587-591`): drops write-write pairs when
    [write_races_flag = false] (the default). *)
Definition pair_shared_upstream (write_races_flag : bool)
  (a1 a2 : thread_base_access) : zset :=
  if negb (Z.eqb (tba_thread a1) (tba_thread a2)) then
    let rw := zset_union
                (zset_inter (tba_writes a1) (tba_reads a2))
                (zset_inter (tba_writes a2) (tba_reads a1)) in
    if write_races_flag then
      zset_union rw (zset_inter (tba_writes a1) (tba_writes a2))
    else rw
  else zset_empty.

Definition api_compute_shared_bases_upstream (write_races_flag : bool)
  (a1 a2 : thread_base_access) : zset :=
  pair_shared_upstream write_races_flag a1 a2.

(** #100 (`interferences.ml:358`, `mt_shared_vars.ml:46,77`):
    filters out non-global bases ([is_global b = false]) before checking
    whether an access touches shared memory. *)
Definition api_inject_after_change_upstream (is_global : base_id -> bool)
  (cur_th : thread_id) (st : mt_domain_state) (tbl : interf_table)
  (acc : access_fp) (mem : abs_mem) : abs_mem :=
  let acc_g := mk_access (z_filter_base is_global (acc_read acc))
                         (z_filter_base is_global (acc_write acc)) in
  if access_touches_shared (it_shared tbl) acc_g then
    inject_interferences cur_th st tbl mem
  else mem.

(** #101 (`interferences.ml:356-381`, `mt_analysis_hooks.ml:692`):
    unlock does not trigger non-Cvalue domain interference injection because
    [__fc_mthread_shared] is filtered out of [shared_bases]. *)
Definition api_inject_after_unlock_upstream (_cur_th : thread_id)
  (_st_after : mt_domain_state) (_tbl : interf_table) (mem : abs_mem) : abs_mem :=
  mem.

(** #102 (`mt_cfg.ml:832-848`): computes CFG node locked mutexes from
    [state_after] instead of [state_before]. *)
Definition api_cfg_locks_upstream (_locks_before locks_after : zset) : zset :=
  locks_after.

(** #103 (`mt_analysis_hooks.ml:383,445`): singleton-only thread start
    ignores multi-element thread ID sets ([length ks <> 1]), leaving threads
    unstarted. *)
Definition api_tr_start_upstream (keys : option zset) (tr : thread_reg) : thread_reg :=
  match keys with
  | Some [t] => am_add t (ts_on_start (tr_status t tr)) tr
  | _ => tr
  end.

(** Design witness 1 (`mt_register.ml:114-120`): [Mt_register.Mutex.narrow]
    joins statuses on common keys (not a greatest lower bound). *)
Definition api_mr_narrow_upstream (mr1 mr2 : mutex_reg) : mutex_reg :=
  mr_narrow mr1 mr2.

(** Design witness 2 (`mt_domain.ml:183-189`): [Mt_domain.widen] uses
    [BuiltinsResults.join] instead of widening [mt_results]. *)
Definition api_mt_widen_upstream (cap : nat) (s1 s2 : mt_domain_state) : mt_domain_state :=
  mk_mt_state
    (tr_join (mt_threads s1) (mt_threads s2))
    (mr_join (mt_mutexes s1) (mt_mutexes s2))
    (aval_widen cap (mt_return s1) (mt_return s2))
    (rm_join (mt_results s1) (mt_results s2)).

(** ========================================================================= *)
(** Section 6: Exported soundness theorems                                    *)
(** ========================================================================= *)

Theorem api_lockset_mutual_exclusion : forall inst1 inst2 cme mr1 mr2,
  inst1 <> inst2 ->
  wf_mr mr1 -> wf_mr mr2 ->
  gamma_mr inst1 cme mr1 ->
  gamma_mr inst2 cme mr2 ->
  api_zset_disjoint (api_mr_locked mr1) (api_mr_locked mr2) = true.
Proof. exact lockset_mutual_exclusion. Qed.

Theorem api_mr_lock_sound : forall inst cme keys mr m,
  wf_mr mr ->
  gamma_mr inst cme mr ->
  (match keys with None => True | Some ks => In m ks end) ->
  gamma_mr inst (cme_lock cme inst m) (api_mr_lock keys mr).
Proof. exact mr_lock_sound. Qed.

Theorem api_mr_unlock_sound : forall inst cme keys mr m,
  wf_mr mr ->
  gamma_mr inst cme mr ->
  (match keys with None => True | Some ks => In m ks end) ->
  gamma_mr inst (cme_unlock cme m) (api_mr_unlock keys mr).
Proof. exact mr_unlock_sound. Qed.

Theorem api_tr_start_sound : forall cte keys tr t,
  wf_tr tr ->
  gamma_tr cte tr ->
  (match keys with None => True | Some ks => In t ks end) ->
  gamma_tr (cte_start cte t) (api_tr_start keys tr).
Proof. exact tr_start_sound. Qed.

Theorem api_tr_suspend_sound : forall cte keys tr t,
  wf_tr tr ->
  gamma_tr cte tr ->
  (match keys with None => True | Some ks => In t ks end) ->
  gamma_tr (cte_suspend cte t) (api_tr_suspend keys tr).
Proof. exact tr_suspend_sound. Qed.

Theorem api_inject_sound : forall cur_th other_th inst1 inst2 cte cme st tbl mem cm i b p v,
  inst1 <> inst2 ->
  wf_mt_state st -> wf_itbl tbl -> wf_abs_mem mem ->
  gamma_tr cte (mt_threads st) ->
  gamma_mr inst1 cme (mt_mutexes st) ->
  gamma_abs_mem cm mem ->
  ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
   (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
  In (other_th, i) (it_entries tbl) ->
  In b (it_shared tbl) ->
  interf_covers_write cme inst2 b p v i ->
  gamma_abs_mem (conc_mem_write cm b v) (api_inject cur_th st tbl mem).
Proof. exact inject_sound_for_concurrent_write. Qed.

Theorem api_interf_is_included_sound : forall cme inst b p v l r,
  wf_interf l -> wf_interf r ->
  api_interf_is_included l r = true ->
  interf_covers_write cme inst b p v l ->
  interf_covers_write cme inst b p v r.
Proof. exact interf_is_included_sound. Qed.

Theorem api_compute_shared_bases_complete : forall tr accesses a1 a2 b,
  Forall wf_tba accesses ->
  In a1 accesses -> In a2 accesses ->
  (tba_thread a1 <> tba_thread a2 \/ mult_is_replicated (ts_mult (tr_status (tba_thread a1) tr)) = true) ->
  In b (tba_writes a1) ->
  (In b (tba_reads a2) \/ In b (tba_writes a2)) ->
  In b (api_compute_shared_bases tr accesses).
Proof. exact compute_shared_bases_complete. Qed.

Theorem api_mthread_fixpoint_sound : forall S A tbl s0 s,
  is_mt_postfixpoint S A tbl ->
  sys_abs_rel A s0 ->
  conc_steps S s0 s ->
  sys_abs_rel A s.
Proof. exact mthread_fixpoint_sound. Qed.
