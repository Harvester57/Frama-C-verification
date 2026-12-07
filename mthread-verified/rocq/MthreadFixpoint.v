(** * MthreadFixpoint: concrete interleaving semantics and multi-thread fixpoint soundness.

    Formalizes Frama-C 34.0~beta's multi-thread fixpoint loop
    ([mthread/mt_analysis_fixpoint.ml], [engine/analysis.ml:188-243],
    [mthread/mt_memory.ml]):
    - Concrete sequentially-consistent interleaving operational semantics
      ([conc_sys_state], [conc_step], [conc_steps]) over shared memory,
      mutex ownership, and dynamic thread instances (including replicated
      instances of the same abstract [thread_id]);
    - Sound post-fixpoint characterization ([is_mt_postfixpoint]) combining
      [LocksetDomain] transfers and [Interferences.inject_interferences];
    - Global multi-thread fixpoint soundness ([mthread_fixpoint_sound]):
      every concrete state reachable under arbitrary sequential-consistency
      interleavings is over-approximated by any verified post-fixpoint;
    - Monotone write-summary widening ([mt_write_summary_widen]) and
      executable bounded fixpoint iteration ([fixpoint_iter]). *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes MemoryZone.
From MthreadVerified Require Import MthreadTypes LocksetDomain Interferences.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete sequentially-consistent interleaving semantics        *)
(** ========================================================================= *)

Record conc_thread_frame : Type := mk_ctframe {
  cf_inst : inst_id;
  cf_tid : thread_id;
  cf_pc : pos_id;
}.

Record conc_sys_state : Type := mk_csys {
  cs_mem : conc_mem;
  cs_cme : conc_mutex_env;
  cs_threads : list conc_thread_frame;
  cs_canceled : thread_id -> bool;
}.

Fixpoint count_running (tid : thread_id) (ths : list conc_thread_frame) : nat :=
  match ths with
  | [] => 0%nat
  | f :: r =>
      if Z.eqb (cf_tid f) tid then S (count_running tid r)
      else count_running tid r
  end.

Definition sys_cte (s : conc_sys_state) : conc_thread_env :=
  fun t => (count_running t (cs_threads s), cs_canceled s t).

Definition inst_ids_distinct (ths : list conc_thread_frame) : Prop :=
  NoDup (map cf_inst ths).

Lemma count_running_in : forall f ths,
  In f ths -> (1 <= count_running (cf_tid f) ths)%nat.
Proof.
  intros f ths. induction ths as [| h r IH]; intros Hin; [inversion Hin |].
  simpl. destruct Hin as [-> | Hr].
  - rewrite Z.eqb_refl. lia.
  - destruct (Z.eqb (cf_tid h) (cf_tid f)); pose proof (IH Hr); lia.
Qed.

Lemma count_running_two_distinct : forall f1 f2 ths,
  inst_ids_distinct ths ->
  In f1 ths -> In f2 ths ->
  cf_inst f1 <> cf_inst f2 ->
  cf_tid f1 = cf_tid f2 ->
  (2 <= count_running (cf_tid f1) ths)%nat.
Proof.
  intros f1 f2 ths. induction ths as [| h r IH]; intros Hnd H1 H2 Hneq Htid; [inversion H1 |].
  unfold inst_ids_distinct in Hnd. simpl in Hnd.
  inversion Hnd as [| ? ? Hnin Hndr]; subst.
  simpl. destruct H1 as [-> | H1r]; destruct H2 as [-> | H2r].
  - exfalso. apply Hneq. reflexivity.
  - rewrite Z.eqb_refl.
    rewrite Htid. pose proof (count_running_in f2 r H2r) as Hc. lia.
  - rewrite <- Htid, Z.eqb_refl.
    pose proof (count_running_in f1 r H1r) as Hc. lia.
  - pose proof (IH Hndr H1r H2r Hneq Htid) as Hc.
    destruct (Z.eqb (cf_tid h) (cf_tid f1)); lia.
Qed.

Lemma count_running_replace_same_tid : forall ths1 ths2 f f',
  cf_tid f' = cf_tid f ->
  forall t, count_running t (ths1 ++ f' :: ths2) = count_running t (ths1 ++ f :: ths2).
Proof.
  intros ths1 ths2 f f' Htid t. induction ths1 as [| h r IH]; simpl.
  - rewrite Htid. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma inst_ids_distinct_replace : forall ths1 ths2 f f',
  cf_inst f' = cf_inst f ->
  inst_ids_distinct (ths1 ++ f :: ths2) ->
  inst_ids_distinct (ths1 ++ f' :: ths2).
Proof.
  intros ths1 ths2 f f' Hinst Hnd.
  unfold inst_ids_distinct in *.
  rewrite map_app in *. simpl in *. rewrite Hinst. exact Hnd.
Qed.

Lemma count_running_cons_spawn : forall new_f ths t,
  count_running t (new_f :: ths) =
  if Z.eqb t (cf_tid new_f) then S (count_running t ths) else count_running t ths.
Proof.
  intros new_f ths t. simpl.
  destruct (Z.eqb_spec (cf_tid new_f) t) as [-> | Hneq].
  - rewrite Z.eqb_refl. reflexivity.
  - rewrite (proj2 (Z.eqb_neq t (cf_tid new_f)) (fun H => Hneq (eq_sym H))). reflexivity.
Qed.

Inductive conc_action : Type :=
| ActNop
| ActWrite (b : base_id) (p : Z) (v : Z)
| ActLock (m : mutex_id)
| ActUnlock (m : mutex_id)
| ActSpawn (new_inst : inst_id) (new_tid : thread_id) (init_pc : pos_id).

Definition step_spec : Type :=
  thread_id -> pos_id -> conc_mem -> conc_action -> pos_id -> Prop.

Inductive conc_step (S : step_spec) : conc_sys_state -> conc_sys_state -> Prop :=
| CStepNop : forall cm cme ths1 f ths2 canc pc',
    S (cf_tid f) (cf_pc f) cm ActNop pc' ->
    conc_step S
      (mk_csys cm cme (ths1 ++ f :: ths2) canc)
      (mk_csys cm cme (ths1 ++ mk_ctframe (cf_inst f) (cf_tid f) pc' :: ths2) canc)
| CStepWrite : forall cm cme ths1 f ths2 canc b p v pc',
    0 <= b ->
    S (cf_tid f) (cf_pc f) cm (ActWrite b p v) pc' ->
    conc_step S
      (mk_csys cm cme (ths1 ++ f :: ths2) canc)
      (mk_csys (conc_mem_write cm b v) cme
               (ths1 ++ mk_ctframe (cf_inst f) (cf_tid f) pc' :: ths2) canc)
| CStepLock : forall cm cme ths1 f ths2 canc m pc',
    cme m = None ->
    S (cf_tid f) (cf_pc f) cm (ActLock m) pc' ->
    conc_step S
      (mk_csys cm cme (ths1 ++ f :: ths2) canc)
      (mk_csys cm (cme_lock cme (cf_inst f) m)
               (ths1 ++ mk_ctframe (cf_inst f) (cf_tid f) pc' :: ths2) canc)
| CStepUnlock : forall cm cme ths1 f ths2 canc m pc',
    cme m = Some (cf_inst f) ->
    S (cf_tid f) (cf_pc f) cm (ActUnlock m) pc' ->
    conc_step S
      (mk_csys cm cme (ths1 ++ f :: ths2) canc)
      (mk_csys cm (cme_unlock cme m)
               (ths1 ++ mk_ctframe (cf_inst f) (cf_tid f) pc' :: ths2) canc)
| CStepSpawn : forall cm cme ths1 f ths2 canc new_inst new_tid init_pc pc',
    ~ In new_inst (map cf_inst (ths1 ++ f :: ths2)) ->
    S (cf_tid f) (cf_pc f) cm (ActSpawn new_inst new_tid init_pc) pc' ->
    conc_step S
      (mk_csys cm cme (ths1 ++ f :: ths2) canc)
      (mk_csys cm cme
               (mk_ctframe new_inst new_tid init_pc ::
                ths1 ++ mk_ctframe (cf_inst f) (cf_tid f) pc' :: ths2) canc).

Inductive conc_steps (S : step_spec) : conc_sys_state -> conc_sys_state -> Prop :=
| CStepsRefl : forall s, conc_steps S s s
| CStepsTrans : forall s1 s2 s3,
    conc_step S s1 s2 ->
    conc_steps S s2 s3 ->
    conc_steps S s1 s3.

Theorem conc_step_preserves_distinct : forall S s s',
  inst_ids_distinct (cs_threads s) ->
  conc_step S s s' ->
  inst_ids_distinct (cs_threads s').
Proof.
  intros S s s' Hnd Hstep. inversion Hstep; subst; simpl in *.
  - exact (inst_ids_distinct_replace ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl Hnd).
  - exact (inst_ids_distinct_replace ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl Hnd).
  - exact (inst_ids_distinct_replace ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl Hnd).
  - exact (inst_ids_distinct_replace ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl Hnd).
  - unfold inst_ids_distinct in *. simpl. constructor.
    + rewrite map_app in *. simpl in *. exact H.
    + rewrite map_app in *. simpl in *. exact Hnd.
Qed.

(** ========================================================================= *)
(** Section 2: Abstract post-fixpoint invariant and soundness theorem         *)
(** ========================================================================= *)

Definition abs_prog_state : Type :=
  thread_id -> pos_id -> (abs_mem * mt_domain_state).

Definition sys_abs_rel (A : abs_prog_state) (s : conc_sys_state) : Prop :=
  inst_ids_distinct (cs_threads s) /\
  forall f, In f (cs_threads s) ->
    let '(am, mt) := A (cf_tid f) (cf_pc f) in
    gamma_abs_mem (cs_mem s) am /\
    gamma_tr (sys_cte s) (mt_threads mt) /\
    gamma_mr (cf_inst f) (cs_cme s) (mt_mutexes mt).

(** Post-fixpoint conditions capturing a converged verified Mthread analysis:
    1. Every abstract state and interference table entry is well-formed.
    2. Every local transition ([ActNop], [ActWrite], [ActLock], [ActUnlock],
       [ActSpawn]) is soundly over-approximated by [A].
    3. Every write to a base in [it_shared tbl] is registered in [it_entries tbl].
    4. Non-shared bases are thread-private (not constrained by other threads).
    5. Every abstract memory [am] is closed under [inject_interferences].
    6. Spawning a thread updates other threads' thread registers via [tr_start]
       (or keeps them at [Top]/[TUnknown]) and covers the spawned thread's
       initial state. *)
Record is_mt_postfixpoint (S : step_spec) (A : abs_prog_state) (tbl : interf_table) : Prop := {
  pf_wf_itbl : wf_itbl tbl;
  pf_wf_abs : forall tid pc,
    wf_abs_mem (fst (A tid pc)) /\ wf_mt_state (snd (A tid pc));

  pf_nop : forall tid pc cm cme cte inst pc',
    S tid pc cm ActNop pc' ->
    gamma_abs_mem cm (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    gamma_abs_mem cm (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst cme (mt_mutexes (snd (A tid pc')));

  pf_write_local : forall tid pc cm cme cte inst b p v pc',
    0 <= b ->
    S tid pc cm (ActWrite b p v) pc' ->
    gamma_abs_mem cm (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    gamma_abs_mem (conc_mem_write cm b v) (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst cme (mt_mutexes (snd (A tid pc')));

  pf_write_shared_or_private : forall tid pc cm cme inst b p v pc',
    0 <= b ->
    S tid pc cm (ActWrite b p v) pc' ->
    gamma_abs_mem cm (fst (A tid pc)) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    (In b (it_shared tbl) /\
     exists i, In (tid, i) (it_entries tbl) /\
               interf_covers_write cme inst b p v i)
    \/
    (forall tid' pc',
      (tid' <> tid \/ mult_is_replicated (ts_mult (tr_status tid (mt_threads (snd (A tid' pc'))))) = true) ->
      am_get b (fst (A tid' pc')) = ATop);

  pf_inject_closed : forall tid pc,
    am_is_included
      (inject_interferences tid (snd (A tid pc)) tbl (fst (A tid pc)))
      (fst (A tid pc)) = true;

  pf_lock : forall tid pc cm cme cte inst m pc',
    cme m = None ->
    S tid pc cm (ActLock m) pc' ->
    gamma_abs_mem cm (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    gamma_abs_mem cm (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst (cme_lock cme inst m) (mt_mutexes (snd (A tid pc')));

  pf_unlock : forall tid pc cm cme cte inst m pc',
    cme m = Some inst ->
    S tid pc cm (ActUnlock m) pc' ->
    gamma_abs_mem cm (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    gamma_abs_mem cm (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst (cme_unlock cme m) (mt_mutexes (snd (A tid pc')));

  pf_spawn : forall tid pc cm cme cte inst new_inst new_tid init_pc pc',
    S tid pc cm (ActSpawn new_inst new_tid init_pc) pc' ->
    gamma_abs_mem cm (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    (gamma_abs_mem cm (fst (A tid pc')) /\
     gamma_tr (cte_start cte new_tid) (mt_threads (snd (A tid pc'))) /\
     gamma_mr inst cme (mt_mutexes (snd (A tid pc')))) /\
    (gamma_abs_mem cm (fst (A new_tid init_pc)) /\
     gamma_tr (cte_start cte new_tid) (mt_threads (snd (A new_tid init_pc))) /\
     gamma_mr new_inst cme (mt_mutexes (snd (A new_tid init_pc))));

  pf_spawn_other_stable : forall tid pc cte new_tid,
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_tr (cte_start cte new_tid) (mt_threads (snd (A tid pc)));
}.

Lemma gamma_mr_other_lock : forall inst1 inst2 cme m mr,
  inst1 <> inst2 ->
  cme m = None ->
  gamma_mr inst1 cme mr ->
  gamma_mr inst1 (cme_lock cme inst2 m) mr.
Proof.
  intros inst1 inst2 cme m mr Hneq Hnone Hg m' st Hf.
  pose proof (Hg m' st Hf) as Hgm.
  unfold cme_held_by, cme_lock in *.
  destruct (Z.eqb_spec m' m) as [-> | Hneqm].
  - rewrite Hnone in Hgm. destruct st; [discriminate | exact I].
  - exact Hgm.
Qed.

Lemma gamma_mr_other_unlock : forall inst1 inst2 cme m mr,
  inst1 <> inst2 ->
  cme m = Some inst2 ->
  gamma_mr inst1 cme mr ->
  gamma_mr inst1 (cme_unlock cme m) mr.
Proof.
  intros inst1 inst2 cme m mr Hneq Hown Hg m' st Hf.
  pose proof (Hg m' st Hf) as Hgm.
  unfold cme_held_by, cme_unlock in *.
  destruct (Z.eqb_spec m' m) as [-> | Hneqm].
  - rewrite Hown in Hgm. destruct st; [| exact I].
    simpl in Hgm. apply Z.eqb_eq in Hgm. subst. contradiction.
  - exact Hgm.
Qed.

Lemma list_in_replace_cases : forall (A : Type) (l1 l2 : list A) (x y z : A),
  In z (l1 ++ y :: l2) ->
  z = y \/ (In z (l1 ++ x :: l2) /\ (NoDup (l1 ++ x :: l2) -> z <> x)).
Proof.
  intros A l1 l2 x y z Hin. apply in_app_or in Hin.
  destruct Hin as [H1 | [-> | H2]].
  - right. split; [apply in_or_app; left; exact H1 |].
    intros Hnd ->.
    apply NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. left. exact H1.
  - left. reflexivity.
  - right. split; [apply in_or_app; right; right; exact H2 |].
    intros Hnd ->.
    apply NoDup_remove_2 in Hnd. apply Hnd. apply in_or_app. right. exact H2.
Qed.

Lemma in_replace_other_inst_neq : forall ths1 ths2 f f' g,
  inst_ids_distinct (ths1 ++ f :: ths2) ->
  cf_inst f' = cf_inst f ->
  In g (ths1 ++ f' :: ths2) ->
  g = f' \/ (In g (ths1 ++ f :: ths2) /\ cf_inst g <> cf_inst f).
Proof.
  intros ths1 ths2 f f' g Hnd Hinst Hin. apply in_app_or in Hin.
  destruct Hin as [H1 | [-> | H2]].
  - right. split; [apply in_or_app; left; exact H1 |].
    intro Heq. unfold inst_ids_distinct in Hnd.
    rewrite map_app in Hnd. simpl in Hnd.
    apply NoDup_remove_2 in Hnd. apply Hnd.
    rewrite <- Heq. apply in_or_app. left. apply in_map. exact H1.
  - left. reflexivity.
  - right. split; [apply in_or_app; right; right; exact H2 |].
    intro Heq. unfold inst_ids_distinct in Hnd.
    rewrite map_app in Hnd. simpl in Hnd.
    apply NoDup_remove_2 in Hnd. apply Hnd.
    rewrite <- Heq. apply in_or_app. right. apply in_map. exact H2.
Qed.

(** Single-step preservation of [sys_abs_rel] under any verified post-fixpoint. *)
Theorem mthread_step_sound : forall S A tbl s s',
  is_mt_postfixpoint S A tbl ->
  sys_abs_rel A s ->
  conc_step S s s' ->
  sys_abs_rel A s'.
Proof.
  intros S A tbl s s' Hpf [Hnd Hall] Hstep.
  split; [eapply conc_step_preserves_distinct; eauto |].
  inversion Hstep; subst; simpl in *.
  - (* CStepNop *)
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    destruct (in_replace_other_inst_neq ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') g Hnd eq_refl Hin)
      as [-> | [Hgin _]].
    + simpl. pose proof (Hall f Hfin) as Hf.
      destruct (A (cf_tid f) (cf_pc f)) as [am mt] eqn:EA.
      destruct Hf as [Hgm [Hgtr Hgmr]].
      pose proof (pf_nop S A tbl Hpf (cf_tid f) (cf_pc f) cm cme
                    (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) (cf_inst f) pc' H) as Hstep'.
      rewrite EA in Hstep'. simpl in Hstep'.
      destruct (Hstep' Hgm Hgtr Hgmr) as [Hm' [Htr' Hmr']].
      destruct (A (cf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold sys_cte; simpl.
      rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (cf_tid g) (cf_pc g)) as [am mt].
      destruct Hg as [Hgm [Hgtr Hgmr]].
      split; [exact Hgm | split; [| exact Hgmr]].
      intros t st Htf. unfold sys_cte; simpl.
      rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
      exact (Hgtr t st Htf).
  - (* CStepWrite *)
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (Hall f Hfin) as Hf.
    destruct (A (cf_tid f) (cf_pc f)) as [amf mtf] eqn:EAf.
    destruct Hf as [Hgmf [Hgtrf Hgmrf]].
    destruct (in_replace_other_inst_neq ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') g Hnd eq_refl Hin)
      as [-> | [Hgin Hinst_neq]].
    + simpl.
      pose proof (pf_write_local S A tbl Hpf (cf_tid f) (cf_pc f) cm cme
                    (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) (cf_inst f) b p v pc' H H0) as Hwl.
      rewrite EAf in Hwl. simpl in Hwl.
      destruct (Hwl Hgmf Hgtrf Hgmrf) as [Hm' [Htr' Hmr']].
      destruct (A (cf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold sys_cte; simpl.
      rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (cf_tid g) (cf_pc g)) as [amg mtg] eqn:EAg.
      destruct Hg as [Hgmg [Hgtrg Hgmrg]].
      assert (Hwf_g : wf_abs_mem amg /\ wf_mt_state mtg).
      { pose proof (pf_wf_abs S A tbl Hpf (cf_tid g) (cf_pc g)) as Hw. rewrite EAg in Hw. exact Hw. }
      destruct Hwf_g as [Hwamg Hwmtg].
      split; [| split; [| exact Hgmrg]].
      * pose proof (pf_write_shared_or_private S A tbl Hpf (cf_tid f) (cf_pc f) cm cme (cf_inst f) b p v pc' H H0) as Hsp.
        rewrite EAf in Hsp. simpl in Hsp.
        destruct (Hsp Hgmf Hgmrf) as [[Hsh [i [Hiin Hcov]]] | Hpriv].
        -- assert (Hrun : (cf_tid f <> cf_tid g /\ (1 <= fst (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc) (cf_tid f)))%nat) \/
                          (cf_tid f = cf_tid g /\ (2 <= fst (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc) (cf_tid f)))%nat)).
           { destruct (Z.eq_dec (cf_tid f) (cf_tid g)) as [Heqt | Hneqt].
             - right. split; [exact Heqt |]. unfold sys_cte; simpl.
               eapply count_running_two_distinct; eauto.
             - left. split; [exact Hneqt |]. unfold sys_cte; simpl.
               apply count_running_in. exact Hfin. }
           pose proof (inject_sound_for_concurrent_write
                         (cf_tid g) (cf_tid f) (cf_inst g) (cf_inst f)
                         (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) cme
                         mtg tbl amg cm i b p v
                         Hinst_neq Hwmtg (pf_wf_itbl S A tbl Hpf) Hwamg
                         Hgtrg Hgmrg Hgmg Hrun Hiin Hsh Hcov) as Hinj.
           pose proof (pf_inject_closed S A tbl Hpf (cf_tid g) (cf_pc g)) as Hcl.
           rewrite EAg in Hcl. simpl in Hcl.
           eapply am_is_included_sound; [exact Hwamg | exact Hcl | exact Hinj].
        -- intros b' Hb'. unfold conc_mem_write.
           destruct (Z.eqb_spec b' b) as [-> | Hneqb].
           ++ assert (Hcond : cf_tid g <> cf_tid f \/
                              mult_is_replicated (ts_mult (tr_status (cf_tid f) (mt_threads mtg))) = true).
              { destruct (Z.eq_dec (cf_tid g) (cf_tid f)) as [Heqt | Hneqt]; [right | left; exact Hneqt].
                pose proof (gamma_tr_status _ _ (cf_tid f) Hgtrg) as [_ [_ Hmg]].
                unfold sys_cte in Hmg; simpl in Hmg.
                pose proof (count_running_two_distinct f g (ths1 ++ f :: ths2) Hnd Hfin Hgin (fun H => Hinst_neq (eq_sym H)) (eq_sym Heqt)) as Hge2.
                destruct (ts_mult (tr_status (cf_tid f) (mt_threads mtg))); simpl in Hmg; [lia | reflexivity]. }
              pose proof (Hpriv (cf_tid g) (cf_pc g)) as Htop.
              rewrite EAg in Htop. simpl in Htop.
              rewrite (Htop Hcond). exact I.
           ++ exact (Hgmg b' Hb').
      * intros t st Htf. unfold sys_cte; simpl.
        rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
        exact (Hgtrg t st Htf).
  - (* CStepLock *)
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    destruct (in_replace_other_inst_neq ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') g Hnd eq_refl Hin)
      as [-> | [Hgin Hinst_neq]].
    + simpl. pose proof (Hall f Hfin) as Hf.
      destruct (A (cf_tid f) (cf_pc f)) as [am mt] eqn:EA.
      destruct Hf as [Hgm [Hgtr Hgmr]].
      pose proof (pf_lock S A tbl Hpf (cf_tid f) (cf_pc f) cm cme
                    (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) (cf_inst f) m pc' H H0) as Hlk.
      rewrite EA in Hlk. simpl in Hlk.
      destruct (Hlk Hgm Hgtr Hgmr) as [Hm' [Htr' Hmr']].
      destruct (A (cf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold sys_cte; simpl.
      rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (cf_tid g) (cf_pc g)) as [am mt].
      destruct Hg as [Hgm [Hgtr Hgmr]].
      split; [exact Hgm | split].
      * intros t st Htf. unfold sys_cte; simpl.
        rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
        exact (Hgtr t st Htf).
      * eapply gamma_mr_other_lock; eauto.
  - (* CStepUnlock *)
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    destruct (in_replace_other_inst_neq ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') g Hnd eq_refl Hin)
      as [-> | [Hgin Hinst_neq]].
    + simpl. pose proof (Hall f Hfin) as Hf.
      destruct (A (cf_tid f) (cf_pc f)) as [am mt] eqn:EA.
      destruct Hf as [Hgm [Hgtr Hgmr]].
      pose proof (pf_unlock S A tbl Hpf (cf_tid f) (cf_pc f) cm cme
                    (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) (cf_inst f) m pc' H H0) as Hulk.
      rewrite EA in Hulk. simpl in Hulk.
      destruct (Hulk Hgm Hgtr Hgmr) as [Hm' [Htr' Hmr']].
      destruct (A (cf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold sys_cte; simpl.
      rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (cf_tid g) (cf_pc g)) as [am mt].
      destruct Hg as [Hgm [Hgtr Hgmr]].
      split; [exact Hgm | split].
      * intros t st Htf. unfold sys_cte; simpl.
        rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
        exact (Hgtr t st Htf).
      * eapply gamma_mr_other_unlock; eauto.
  - (* CStepSpawn *)
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (Hall f Hfin) as Hf.
    destruct (A (cf_tid f) (cf_pc f)) as [amf mtf] eqn:EAf.
    destruct Hf as [Hgmf [Hgtrf Hgmrf]].
    assert (Hcte_eq : forall t,
      sys_cte (mk_csys cm cme (mk_ctframe new_inst new_tid init_pc :: ths1 ++ mk_ctframe (cf_inst f) (cf_tid f) pc' :: ths2) canc) t =
      cte_start (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) new_tid t).
    { intros t. unfold sys_cte, cte_start; simpl.
      rewrite (count_running_replace_same_tid ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') eq_refl t).
      destruct (Z.eqb_spec new_tid t) as [-> | Hneq].
      - rewrite Z.eqb_refl. reflexivity.
      - rewrite (proj2 (Z.eqb_neq t new_tid) (fun H => Hneq (eq_sym H))). reflexivity. }
    pose proof (pf_spawn S A tbl Hpf (cf_tid f) (cf_pc f) cm cme
                  (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) (cf_inst f) new_inst new_tid init_pc pc' H0) as Hsp.
    rewrite EAf in Hsp. simpl in Hsp.
    destruct (Hsp Hgmf Hgtrf Hgmrf) as [[Hmf' [Htrf' Hmrf']] [Hmn [Htrn Hmrn]]].
    destruct Hin as [<- | Hin'].
    + simpl. destruct (A new_tid init_pc) as [amn mtn]. simpl in *.
      split; [exact Hmn | split; [| exact Hmrn]].
      intros t st Htf. rewrite Hcte_eq. exact (Htrn t st Htf).
    + destruct (in_replace_other_inst_neq ths1 ths2 f (mk_ctframe (cf_inst f) (cf_tid f) pc') g Hnd eq_refl Hin')
        as [-> | [Hgin _]].
      * simpl. destruct (A (cf_tid f) pc') as [am' mt']. simpl in *.
        split; [exact Hmf' | split; [| exact Hmrf']].
        intros t st Htf. rewrite Hcte_eq. exact (Htrf' t st Htf).
      * pose proof (Hall g Hgin) as Hg.
        destruct (A (cf_tid g) (cf_pc g)) as [amg mtg] eqn:EAg.
        destruct Hg as [Hgmg [Hgtrg Hgmrg]].
        split; [exact Hgmg | split; [| exact Hgmrg]].
        intros t st Htf. rewrite Hcte_eq.
        pose proof (pf_spawn_other_stable S A tbl Hpf (cf_tid g) (cf_pc g)
                      (sys_cte (mk_csys cm cme (ths1 ++ f :: ths2) canc)) new_tid) as Hstb.
        rewrite EAg in Hstb. simpl in Hstb.
        exact (Hstb Hgtrg t st Htf).
Qed.

(** Global Multi-Thread Fixpoint Soundness Theorem:
    Every concrete state reachable under arbitrary sequentially-consistent
    interleavings from an initial state satisfying [sys_abs_rel A s0] satisfies
    [sys_abs_rel A s]. *)
Theorem mthread_fixpoint_sound : forall S A tbl s0 s,
  is_mt_postfixpoint S A tbl ->
  sys_abs_rel A s0 ->
  conc_steps S s0 s ->
  sys_abs_rel A s.
Proof.
  intros S A tbl s0 s Hpf H0 Hsteps.
  induction Hsteps as [s | s1 s2 s3 Hstep _ IH]; [exact H0 |].
  apply IH. eapply mthread_step_sound; eauto.
Qed.

(** ========================================================================= *)
(** Section 3: Monotone write-summary widening and bounded fixpoint iterator  *)
(** ========================================================================= *)

(** Monotone write-summary widening (strengthening [mt_analysis_fixpoint.ml:228]):
    joins [old_written] and [new_written] before widening so monotonicity holds
    even when [new_written] is not already above [old_written]. *)
Definition mt_write_summary_widen (cap : nat) (old_written new_written : abs_mem) : abs_mem :=
  am_widen cap old_written (am_join old_written new_written).

Theorem mt_write_summary_widen_wf : forall cap old_w new_w,
  wf_abs_mem old_w -> wf_abs_mem new_w ->
  wf_abs_mem (mt_write_summary_widen cap old_w new_w).
Proof.
  intros cap old_w new_w Ho Hn. unfold mt_write_summary_widen.
  apply am_widen_wf; [exact Ho | apply am_join_wf; assumption].
Qed.

Theorem mt_write_summary_widen_sound_old : forall cap cm old_w new_w,
  wf_abs_mem old_w -> wf_abs_mem new_w ->
  gamma_abs_mem cm old_w ->
  gamma_abs_mem cm (mt_write_summary_widen cap old_w new_w).
Proof.
  intros cap cm old_w new_w Ho Hn Hg. unfold mt_write_summary_widen.
  apply am_widen_sound_l; [exact Ho | apply am_join_wf; assumption | exact Hg].
Qed.

Theorem mt_write_summary_widen_sound_new : forall cap cm old_w new_w,
  wf_abs_mem old_w -> wf_abs_mem new_w ->
  gamma_abs_mem cm new_w ->
  gamma_abs_mem cm (mt_write_summary_widen cap old_w new_w).
Proof.
  intros cap cm old_w new_w Ho Hn Hg. unfold mt_write_summary_widen.
  apply am_widen_sound_r; [exact Ho | apply am_join_wf; assumption |].
  apply am_join_sound_r; assumption.
Qed.

(** Executable bounded fixpoint iterator over an abstract memory state and
    an interference table. *)
Fixpoint fixpoint_inject_iter (fuel : nat) (cur_th : thread_id)
  (st : mt_domain_state) (tbl : interf_table) (mem : abs_mem) : abs_mem :=
  match fuel with
  | O => mem
  | S fuel' =>
      let next := inject_interferences cur_th st tbl mem in
      if am_is_included next mem then mem
      else fixpoint_inject_iter fuel' cur_th st tbl next
  end.

Theorem fixpoint_inject_iter_wf : forall fuel cur_th st tbl mem,
  wf_itbl tbl -> wf_abs_mem mem ->
  wf_abs_mem (fixpoint_inject_iter fuel cur_th st tbl mem).
Proof.
  induction fuel as [| f IH]; intros cur_th st tbl mem Htbl Hmem; simpl; [exact Hmem |].
  destruct (am_is_included (inject_interferences cur_th st tbl mem) mem); [exact Hmem |].
  apply IH; [exact Htbl | apply inject_interferences_wf; assumption].
Qed.

Theorem fixpoint_inject_iter_preserves : forall fuel cur_th st tbl mem cm,
  wf_itbl tbl -> wf_abs_mem mem ->
  gamma_abs_mem cm mem ->
  gamma_abs_mem cm (fixpoint_inject_iter fuel cur_th st tbl mem).
Proof.
  induction fuel as [| f IH]; intros cur_th st tbl mem cm Htbl Hmem Hcm; simpl; [exact Hcm |].
  destruct (am_is_included (inject_interferences cur_th st tbl mem) mem); [exact Hcm |].
  apply IH; [exact Htbl | apply inject_interferences_wf; assumption |].
  apply inject_preserves_current_mem; assumption.
Qed.
