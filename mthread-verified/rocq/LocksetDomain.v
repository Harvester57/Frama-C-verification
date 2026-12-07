(** * LocksetDomain: verified model of [Mt_domain], [Mt_register], and [Mt_mutexes].

    Formalizes Frama-C 34.0~beta Eva's Mthread abstract domain
    ([domains/mthread/mt_domain.ml], [domains/mthread/mt_register.ml],
    [mthread/mt_mutexes.ml]):
    - Thread register ([thread_reg]) tracking running, canceled, and
      multiplicity ([MUnique]/[MReplicated]) status;
    - Must-lock mutex register ([mutex_reg]) tracking surely-locked mutexes;
    - Builtin return-value map ([res_map]) and domain state ([mt_domain_state]);
    - Sound lattice operations ([is_included], [join], [widen], [narrow]);
    - Sound weak-update transfer functions on multi-key mutex/thread sets
      (fixing #95) and sound [Top] fallback on invalid/imprecise IDs
      (fixing #96, #103);
    - Mutual exclusion ([lockset_mutual_exclusion]) and pre-state lockset
      race-protection soundness (fixing #102). *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MthreadVerified Require Import MthreadTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete concurrency environments                              *)
(** ========================================================================= *)

(** Concrete thread environment: for each abstract [thread_id], the pair
    [(running_instances, canceled)]. *)
Definition conc_thread_env : Type := thread_id -> (nat * bool).

(** Concrete mutex environment: maps each [mutex_id] to [Some inst] if
    concrete thread instance [inst] currently holds the mutex, or [None]
    if unlocked.  Single-valuedness enforces mutual exclusion natively. *)
Definition conc_mutex_env : Type := mutex_id -> option inst_id.

Definition cme_held_by (cme : conc_mutex_env) (inst : inst_id) (m : mutex_id) : bool :=
  match cme m with
  | Some owner => Z.eqb owner inst
  | None => false
  end.

Definition cme_lock (cme : conc_mutex_env) (inst : inst_id) (m : mutex_id) : conc_mutex_env :=
  fun m' => if Z.eqb m' m then Some inst else cme m'.

Definition cme_unlock (cme : conc_mutex_env) (m : mutex_id) : conc_mutex_env :=
  fun m' => if Z.eqb m' m then None else cme m'.

Definition cte_start (cte : conc_thread_env) (t : thread_id) : conc_thread_env :=
  fun t' => if Z.eqb t' t then (S (fst (cte t)), snd (cte t)) else cte t'.

Definition cte_suspend (cte : conc_thread_env) (t : thread_id) : conc_thread_env :=
  fun t' => if Z.eqb t' t then (0%nat, snd (cte t)) else cte t'.

Definition cte_cancel (cte : conc_thread_env) (t : thread_id) : conc_thread_env :=
  fun t' => if Z.eqb t' t then (fst (cte t), true) else cte t'.

(** ========================================================================= *)
(** Section 2: Thread register ([Mt_register.Thread])                         *)
(** ========================================================================= *)

Definition thread_reg : Type := list (thread_id * thread_status).

Definition tr_top : thread_reg := [].
Definition tr_empty : thread_reg := [].

Definition wf_tr (tr : thread_reg) : Prop := sorted_keys tr.

Definition tr_find (t : thread_id) (tr : thread_reg) : option thread_status :=
  am_find t tr.

Definition tr_status (t : thread_id) (tr : thread_reg) : thread_status :=
  match tr_find t tr with
  | Some st => st
  | None => ts_top
  end.

Definition gamma_tr (cte : conc_thread_env) (tr : thread_reg) : Prop :=
  forall t st, tr_find t tr = Some st ->
    gamma_tstatus (fst (cte t)) (snd (cte t)) st.

Lemma gamma_tr_status : forall cte tr t,
  gamma_tr cte tr ->
  gamma_tstatus (fst (cte t)) (snd (cte t)) (tr_status t tr).
Proof.
  intros cte tr t Hg. unfold tr_status.
  destruct (tr_find t tr) as [st |] eqn:Ef.
  - exact (Hg t st Ef).
  - unfold gamma_tstatus, ts_top; simpl; repeat split; exact I.
Qed.

Definition tr_is_included (tr1 tr2 : thread_reg) : bool :=
  forallb (fun kv =>
    match tr_find (fst kv) tr1 with
    | None => ts_leb ts_top (snd kv)
    | Some st1 => ts_leb st1 (snd kv)
    end) tr2.

Definition tr_join (tr1 tr2 : thread_reg) : thread_reg :=
  am_merge (fun _ s1 s2 => Some (ts_join s1 s2))
           (fun _ _ => None)
           (fun _ _ => None)
           tr1 tr2.

Definition tr_narrow (tr1 tr2 : thread_reg) : thread_reg :=
  am_merge (fun _ s1 s2 => Some (ts_join s1 s2))
           (fun _ s1 => Some s1)
           (fun _ s2 => Some s2)
           tr1 tr2.

Theorem tr_top_wf : wf_tr tr_top.
Proof. simpl. exact I. Qed.

Theorem tr_top_sound : forall cte, gamma_tr cte tr_top.
Proof. intros cte t st Hf. simpl in Hf. discriminate. Qed.

Theorem tr_join_wf : forall tr1 tr2,
  wf_tr tr1 -> wf_tr tr2 -> wf_tr (tr_join tr1 tr2).
Proof. intros tr1 tr2 H1 H2. apply am_merge_sorted; assumption. Qed.

Theorem tr_narrow_wf : forall tr1 tr2,
  wf_tr tr1 -> wf_tr tr2 -> wf_tr (tr_narrow tr1 tr2).
Proof. intros tr1 tr2 H1 H2. apply am_merge_sorted; assumption. Qed.

Theorem tr_join_sound_l : forall cte tr1 tr2,
  wf_tr tr1 -> wf_tr tr2 ->
  gamma_tr cte tr1 -> gamma_tr cte (tr_join tr1 tr2).
Proof.
  intros cte tr1 tr2 H1 H2 Hg t st Hf.
  unfold tr_find, tr_join in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find t tr1) as [s1 |] eqn:E1;
  destruct (am_find t tr2) as [s2 |] eqn:E2; try discriminate.
  inversion Hf; subst. apply ts_join_sound_l. exact (Hg t s1 E1).
Qed.

Theorem tr_join_sound_r : forall cte tr1 tr2,
  wf_tr tr1 -> wf_tr tr2 ->
  gamma_tr cte tr2 -> gamma_tr cte (tr_join tr1 tr2).
Proof.
  intros cte tr1 tr2 H1 H2 Hg t st Hf.
  unfold tr_find, tr_join in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find t tr1) as [s1 |] eqn:E1;
  destruct (am_find t tr2) as [s2 |] eqn:E2; try discriminate.
  inversion Hf; subst. apply ts_join_sound_r. exact (Hg t s2 E2).
Qed.

Theorem tr_is_included_sound : forall cte tr1 tr2,
  wf_tr tr2 ->
  tr_is_included tr1 tr2 = true ->
  gamma_tr cte tr1 -> gamma_tr cte tr2.
Proof.
  intros cte tr1 tr2 Hw2 Hle Hg t st Hf.
  unfold tr_is_included in Hle. rewrite forallb_forall in Hle.
  apply (am_find_In thread_status t st tr2 Hw2) in Hf.
  pose proof (Hle (t, st) Hf) as Hkv. simpl in Hkv.
  destruct (tr_find t tr1) as [s1 |] eqn:E1.
  - eapply ts_leb_sound; [exact Hkv | exact (Hg t s1 E1)].
  - eapply ts_leb_sound; [exact Hkv | unfold gamma_tstatus, ts_top; simpl; repeat split; exact I].
Qed.

Theorem tr_is_included_refl : forall tr,
  wf_tr tr -> tr_is_included tr tr = true.
Proof.
  intros tr Hw. unfold tr_is_included. rewrite forallb_forall.
  intros [t st] Hin. simpl. unfold tr_find.
  rewrite (proj2 (am_find_In thread_status t st tr Hw) Hin).
  apply ts_leb_refl.
Qed.

Theorem tr_is_included_top : forall tr, tr_is_included tr tr_top = true.
Proof. intros tr. reflexivity. Qed.

(** Verified thread register transfers:
    - Registration marks [MReplicated] if [t] is already registered (#97).
    - Starting marks [MReplicated] if [t] may already be running (#97).
    - Multi-key updates perform a weak update joining pre- and post-status (#95).
    - Invalid or [Top] key sets fall back to [tr_top] (#96, #103). *)

Definition tr_register_one (t : thread_id) (tr : thread_reg) : thread_reg :=
  match tr_find t tr with
  | None => am_add t ts_default tr
  | Some st =>
      am_add t (mk_tstatus (ts_running st) (ts_canceled st) MReplicated) tr
  end.

Fixpoint tr_register_list (ts : list thread_id) (tr : thread_reg) : thread_reg :=
  match ts with
  | [] => tr
  | t :: r => tr_register_list r (tr_register_one t tr)
  end.

Definition ts_on_start (st : thread_status) : thread_status :=
  mk_tstatus TTrue (ts_canceled st)
    (if tri_maybe_true (ts_running st) then MReplicated else ts_mult st).

Definition ts_on_suspend (st : thread_status) : thread_status :=
  mk_tstatus TFalse (ts_canceled st) (ts_mult st).

Definition ts_on_cancel (st : thread_status) : thread_status :=
  mk_tstatus (ts_running st) TTrue (ts_mult st).

Fixpoint tr_weak_update_list (f : thread_status -> thread_status)
  (keys : list thread_id) (tr : thread_reg) : thread_reg :=
  match keys with
  | [] => tr
  | t :: r =>
      let tr' :=
        match tr_find t tr with
        | None => tr
        | Some st => am_add t (ts_join st (f st)) tr
        end
      in tr_weak_update_list f r tr'
  end.

Definition tr_update (f : thread_status -> thread_status)
  (keys : option zset) (tr : thread_reg) : thread_reg :=
  match keys with
  | None => tr_top
  | Some [] => tr_top
  | Some [t] =>
      let st := tr_status t tr in
      am_add t (f st) tr
  | Some ks => tr_weak_update_list f ks tr
  end.

Definition tr_start (keys : option zset) (tr : thread_reg) : thread_reg :=
  tr_update ts_on_start keys tr.

Definition tr_suspend (keys : option zset) (tr : thread_reg) : thread_reg :=
  tr_update ts_on_suspend keys tr.

Definition tr_cancel (keys : option zset) (tr : thread_reg) : thread_reg :=
  tr_update ts_on_cancel keys tr.

Lemma tr_weak_update_list_wf : forall f ks tr,
  wf_tr tr -> wf_tr (tr_weak_update_list f ks tr).
Proof.
  intros f ks. induction ks as [| k r IH]; intros tr Hw; simpl; [exact Hw |].
  apply IH. destruct (tr_find k tr) as [st |]; [apply am_add_sorted; exact Hw | exact Hw].
Qed.

Theorem tr_update_wf : forall f keys tr,
  wf_tr tr -> wf_tr (tr_update f keys tr).
Proof.
  intros f [ks |] tr Hw; [| apply tr_top_wf].
  unfold tr_update. destruct ks as [| k1 [| k2 kr]].
  - apply tr_top_wf.
  - apply am_add_sorted. exact Hw.
  - apply tr_weak_update_list_wf. exact Hw.
Qed.

Lemma tr_weak_update_list_preserves_other : forall f ks tr t,
  wf_tr tr -> ~ In t ks ->
  tr_find t (tr_weak_update_list f ks tr) = tr_find t tr.
Proof.
  intros f ks. induction ks as [| k r IH]; intros tr t Hw Hnin; simpl; [reflexivity |].
  assert (Hneq : t <> k) by (intros ->; apply Hnin; left; reflexivity).
  assert (Hnin' : ~ In t r) by (intros Hin; apply Hnin; right; exact Hin).
  destruct (tr_find k tr) as [st |] eqn:Ek.
  - rewrite IH by (try apply am_add_sorted; assumption).
    unfold tr_find. rewrite am_find_add by exact Hw.
    destruct (Z.eqb_spec k t); [lia | reflexivity].
  - rewrite IH by assumption. reflexivity.
Qed.

Lemma tr_weak_update_list_ge_old : forall cte f ks tr,
  wf_tr tr ->
  gamma_tr cte tr ->
  gamma_tr cte (tr_weak_update_list f ks tr).
Proof.
  intros cte f ks. induction ks as [| k r IH]; intros tr Hw Hg; simpl; [exact Hg |].
  destruct (tr_find k tr) as [st |] eqn:Ek.
  - apply IH; [apply am_add_sorted; exact Hw |].
    intros t st' Hf. unfold tr_find in Hf. rewrite am_find_add in Hf by exact Hw.
    destruct (Z.eqb_spec k t) as [-> | Hneq].
    + inversion Hf; subst. apply ts_join_sound_l. exact (Hg t st Ek).
    + exact (Hg t st' Hf).
  - apply IH; assumption.
Qed.

Lemma tr_weak_update_list_find_in : forall f ks tr k,
  wf_tr tr -> In k ks ->
  forall st',
    tr_find k (tr_weak_update_list f ks tr) = Some st' ->
    exists st, tr_find k tr = Some st /\
               (forall n c, gamma_tstatus n c st -> gamma_tstatus n c st') /\
               (forall n c, gamma_tstatus n c (f st) -> gamma_tstatus n c st').
Proof.
  intros f ks. induction ks as [| h r IH]; intros tr k Hw Hin st' Hf; [inversion Hin |].
  simpl in Hf.
  destruct (Z.eqb_spec k h) as [-> | Hneq].
  - destruct (tr_find h tr) as [sth |] eqn:Eh.
    + set (tr1 := am_add h (ts_join sth (f sth)) tr) in *.
      assert (Hw1 : wf_tr tr1) by (apply am_add_sorted; exact Hw).
      assert (Hfind1 : tr_find h tr1 = Some (ts_join sth (f sth))).
      { unfold tr_find, tr1. rewrite am_find_add by exact Hw. rewrite Z.eqb_refl. reflexivity. }
      destruct (in_dec Z.eq_dec h r) as [Hinr | Hninr].
      * destruct (IH tr1 h Hw1 Hinr st' Hf) as [st1 [H1 [Hge1 _]]].
        rewrite Hfind1 in H1. inversion H1; subst.
        exists sth. split; [reflexivity | split].
        -- intros n c Hg. apply Hge1. apply ts_join_sound_l. exact Hg.
        -- intros n c Hg. apply Hge1. apply ts_join_sound_r. exact Hg.
      * rewrite tr_weak_update_list_preserves_other in Hf by assumption.
        rewrite Hfind1 in Hf. inversion Hf; subst.
        exists sth. split; [reflexivity | split; [intros n c; apply ts_join_sound_l | intros n c; apply ts_join_sound_r]].
    + destruct (in_dec Z.eq_dec h r) as [Hinr | Hninr].
      * destruct (IH tr h Hw Hinr st' Hf) as [st1 [H1 _]].
        rewrite Eh in H1. discriminate.
      * rewrite tr_weak_update_list_preserves_other in Hf by assumption.
        rewrite Eh in Hf. discriminate.
  - destruct Hin as [Heq | Hinr]; [subst; contradiction |].
    destruct (tr_find h tr) as [sth |] eqn:Eh.
    + set (tr1 := am_add h (ts_join sth (f sth)) tr) in *.
      assert (Hw1 : wf_tr tr1) by (apply am_add_sorted; exact Hw).
      destruct (IH tr1 k Hw1 Hinr st' Hf) as [st1 [H1 [Hge1 Hge2]]].
      unfold tr_find, tr1 in H1. rewrite am_find_add in H1 by exact Hw.
      destruct (Z.eqb_spec h k); [lia |].
      exists st1. split; [exact H1 | split; assumption].
    + exact (IH tr k Hw Hinr st' Hf).
Qed.

Theorem tr_start_sound : forall cte keys tr t,
  wf_tr tr ->
  gamma_tr cte tr ->
  (match keys with None => True | Some ks => In t ks end) ->
  gamma_tr (cte_start cte t) (tr_start keys tr).
Proof.
  intros cte [ks |] tr t Hw Hg Hin.
  - unfold tr_start, tr_update. destruct ks as [| k1 [| k2 kr]].
    + inversion Hin.
    + destruct Hin as [-> | []].
      intros t' st' Hf. unfold tr_find in Hf. rewrite am_find_add in Hf by exact Hw.
      unfold cte_start. destruct (Z.eqb_spec t' t) as [-> | Hneq].
      * rewrite Z.eqb_refl in Hf. inversion Hf; subst.
        pose proof (gamma_tr_status cte tr t Hg) as Hst.
        destruct (tr_status t tr) as [r c m] eqn:Est.
        unfold gamma_tstatus, ts_on_start in *; simpl in *.
        destruct Hst as [Hr [Hc Hm]]. repeat split; auto.
        destruct r; simpl in *; auto.
        destruct (fst (cte t)) eqn:Ecnt; [destruct m; simpl; lia | discriminate].
      * rewrite (proj2 (Z.eqb_neq t t') (fun H => Hneq (eq_sym H))) in Hf.
        exact (Hg t' st' Hf).
    + intros t' st' Hf. unfold cte_start.
      destruct (Z.eqb_spec t' t) as [-> | Hneq].
      * destruct (tr_weak_update_list_find_in ts_on_start (k1 :: k2 :: kr) tr t Hw Hin st' Hf)
          as [st [Hst [_ Hgef]]].
        apply Hgef. pose proof (Hg t st Hst) as Hgt.
        destruct st as [r c m]. unfold gamma_tstatus, ts_on_start in *; simpl in *.
        destruct Hgt as [Hr [Hc Hm]]. repeat split; auto.
        destruct r; simpl in *; auto.
        destruct (fst (cte t)) eqn:Ecnt; [destruct m; simpl; lia | discriminate].
      * exact (tr_weak_update_list_ge_old cte ts_on_start (k1 :: k2 :: kr) tr Hw Hg t' st' Hf).
  - apply tr_top_sound.
Qed.

Theorem tr_suspend_sound : forall cte keys tr t,
  wf_tr tr ->
  gamma_tr cte tr ->
  (match keys with None => True | Some ks => In t ks end) ->
  gamma_tr (cte_suspend cte t) (tr_suspend keys tr).
Proof.
  intros cte [ks |] tr t Hw Hg Hin.
  - unfold tr_suspend, tr_update. destruct ks as [| k1 [| k2 kr]].
    + inversion Hin.
    + destruct Hin as [-> | []].
      intros t' st' Hf. unfold tr_find in Hf. rewrite am_find_add in Hf by exact Hw.
      unfold cte_suspend. destruct (Z.eqb_spec t' t) as [-> | Hneq].
      * rewrite Z.eqb_refl in Hf. inversion Hf; subst.
        pose proof (gamma_tr_status cte tr t Hg) as Hst.
        destruct (tr_status t tr) as [r c m].
        unfold gamma_tstatus, ts_on_suspend in *; simpl in *.
        destruct Hst as [Hr [Hc Hm]]. repeat split; auto.
        destruct m; simpl; lia.
      * rewrite (proj2 (Z.eqb_neq t t') (fun H => Hneq (eq_sym H))) in Hf.
        exact (Hg t' st' Hf).
    + intros t' st' Hf. unfold cte_suspend.
      destruct (Z.eqb_spec t' t) as [-> | Hneq].
      * destruct (tr_weak_update_list_find_in ts_on_suspend (k1 :: k2 :: kr) tr t Hw Hin st' Hf)
          as [st [Hst [_ Hgef]]].
        apply Hgef. pose proof (Hg t st Hst) as Hgt.
        destruct st as [r c m]. unfold gamma_tstatus, ts_on_suspend in *; simpl in *.
        destruct Hgt as [Hr [Hc Hm]]. repeat split; auto.
        destruct m; simpl; lia.
      * exact (tr_weak_update_list_ge_old cte ts_on_suspend (k1 :: k2 :: kr) tr Hw Hg t' st' Hf).
  - apply tr_top_sound.
Qed.

Theorem tr_cancel_sound : forall cte keys tr t,
  wf_tr tr ->
  gamma_tr cte tr ->
  (match keys with None => True | Some ks => In t ks end) ->
  gamma_tr (cte_cancel cte t) (tr_cancel keys tr).
Proof.
  intros cte [ks |] tr t Hw Hg Hin.
  - unfold tr_cancel, tr_update. destruct ks as [| k1 [| k2 kr]].
    + inversion Hin.
    + destruct Hin as [-> | []].
      intros t' st' Hf. unfold tr_find in Hf. rewrite am_find_add in Hf by exact Hw.
      unfold cte_cancel. destruct (Z.eqb_spec t' t) as [-> | Hneq].
      * rewrite Z.eqb_refl in Hf. inversion Hf; subst.
        pose proof (gamma_tr_status cte tr t Hg) as Hst.
        destruct (tr_status t tr) as [r c m].
        unfold gamma_tstatus, ts_on_cancel in *; simpl in *.
        destruct Hst as [Hr [Hc Hm]]. repeat split; auto.
      * rewrite (proj2 (Z.eqb_neq t t') (fun H => Hneq (eq_sym H))) in Hf.
        exact (Hg t' st' Hf).
    + intros t' st' Hf. unfold cte_cancel.
      destruct (Z.eqb_spec t' t) as [-> | Hneq].
      * destruct (tr_weak_update_list_find_in ts_on_cancel (k1 :: k2 :: kr) tr t Hw Hin st' Hf)
          as [st [Hst [_ Hgef]]].
        apply Hgef. pose proof (Hg t st Hst) as Hgt.
        destruct st as [r c m]. unfold gamma_tstatus, ts_on_cancel in *; simpl in *.
        destruct Hgt as [Hr [Hc Hm]]. repeat split; auto.
      * exact (tr_weak_update_list_ge_old cte ts_on_cancel (k1 :: k2 :: kr) tr Hw Hg t' st' Hf).
  - apply tr_top_sound.
Qed.

(** ========================================================================= *)
(** Section 3: Mutex register ([Mt_register.Mutex])                           *)
(** ========================================================================= *)

Definition mutex_reg : Type := list (mutex_id * mutex_status).

Definition mr_top : mutex_reg := [].
Definition mr_empty : mutex_reg := [].

Definition wf_mr (mr : mutex_reg) : Prop := sorted_keys mr.

Definition mr_find (m : mutex_id) (mr : mutex_reg) : option mutex_status :=
  am_find m mr.

Definition mr_status (m : mutex_id) (mr : mutex_reg) : mutex_status :=
  match mr_find m mr with
  | Some st => st
  | None => MUnlocked
  end.

Definition gamma_mr (inst : inst_id) (cme : conc_mutex_env) (mr : mutex_reg) : Prop :=
  forall m st, mr_find m mr = Some st ->
    gamma_mstatus (cme_held_by cme inst m) st.

Definition mr_is_included (mr1 mr2 : mutex_reg) : bool :=
  forallb (fun kv =>
    match mr_find (fst kv) mr1 with
    | None => ms_leb MUnlocked (snd kv)
    | Some st1 => ms_leb st1 (snd kv)
    end) mr2.

Definition mr_join (mr1 mr2 : mutex_reg) : mutex_reg :=
  am_merge (fun _ s1 s2 => Some (ms_join s1 s2))
           (fun _ _ => None)
           (fun _ _ => None)
           mr1 mr2.

Definition mr_narrow (mr1 mr2 : mutex_reg) : mutex_reg :=
  am_merge (fun _ s1 s2 => Some (ms_join s1 s2))
           (fun _ s1 => Some s1)
           (fun _ s2 => Some s2)
           mr1 mr2.

Definition mr_locked_mutexes (mr : mutex_reg) : zset :=
  map fst (am_filter (fun _ st => ms_eqb st MLocked) mr).

Theorem mr_top_wf : wf_mr mr_top.
Proof. simpl. exact I. Qed.

Theorem mr_top_sound : forall inst cme, gamma_mr inst cme mr_top.
Proof. intros inst cme m st Hf. simpl in Hf. discriminate. Qed.

Theorem mr_join_wf : forall mr1 mr2,
  wf_mr mr1 -> wf_mr mr2 -> wf_mr (mr_join mr1 mr2).
Proof. intros mr1 mr2 H1 H2. apply am_merge_sorted; assumption. Qed.

Theorem mr_locked_mutexes_wf : forall mr,
  wf_mr mr -> wf_zset (mr_locked_mutexes mr).
Proof. intros mr Hw. unfold wf_zset, mr_locked_mutexes. apply am_filter_sorted. exact Hw. Qed.

Theorem mr_locked_mutexes_in : forall mr m,
  wf_mr mr ->
  (In m (mr_locked_mutexes mr) <-> mr_find m mr = Some MLocked).
Proof.
  intros mr m Hw. unfold mr_locked_mutexes.
  rewrite am_keys_iff by (apply am_filter_sorted; exact Hw).
  split.
  - intros [st Hf]. rewrite am_find_filter in Hf by exact Hw.
    unfold mr_find. destruct (am_find m mr) as [[] |]; simpl in Hf; try discriminate.
    reflexivity.
  - intros Hf. exists MLocked. rewrite am_find_filter by exact Hw.
    unfold mr_find in Hf. rewrite Hf. reflexivity.
Qed.

Theorem mr_join_sound_l : forall inst cme mr1 mr2,
  wf_mr mr1 -> wf_mr mr2 ->
  gamma_mr inst cme mr1 -> gamma_mr inst cme (mr_join mr1 mr2).
Proof.
  intros inst cme mr1 mr2 H1 H2 Hg m st Hf.
  unfold mr_find, mr_join in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find m mr1) as [s1 |] eqn:E1;
  destruct (am_find m mr2) as [s2 |] eqn:E2; try discriminate.
  inversion Hf; subst. apply ms_join_sound_l. exact (Hg m s1 E1).
Qed.

Theorem mr_join_sound_r : forall inst cme mr1 mr2,
  wf_mr mr1 -> wf_mr mr2 ->
  gamma_mr inst cme mr2 -> gamma_mr inst cme (mr_join mr1 mr2).
Proof.
  intros inst cme mr1 mr2 H1 H2 Hg m st Hf.
  unfold mr_find, mr_join in Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find m mr1) as [s1 |] eqn:E1;
  destruct (am_find m mr2) as [s2 |] eqn:E2; try discriminate.
  inversion Hf; subst. apply ms_join_sound_r. exact (Hg m s2 E2).
Qed.

Theorem mr_is_included_sound : forall inst cme mr1 mr2,
  wf_mr mr2 ->
  mr_is_included mr1 mr2 = true ->
  gamma_mr inst cme mr1 -> gamma_mr inst cme mr2.
Proof.
  intros inst cme mr1 mr2 Hw2 Hle Hg m st Hf.
  unfold mr_is_included in Hle. rewrite forallb_forall in Hle.
  apply (am_find_In mutex_status m st mr2 Hw2) in Hf.
  pose proof (Hle (m, st) Hf) as Hkv. simpl in Hkv.
  destruct (mr_find m mr1) as [s1 |] eqn:E1.
  - eapply ms_leb_sound; [exact Hkv | exact (Hg m s1 E1)].
  - destruct st; [discriminate | exact I].
Qed.

(** Verified mutex transfers:
    - Single key: strong update ([MLocked] / [MUnlocked]).
    - Multi-key set: weak update joining pre- and post-status (#95).
    - Invalid/imprecise [None] key set: sound [mr_top] fallback (#96). *)
Fixpoint mr_weak_update_list (f : mutex_status -> mutex_status)
  (keys : list mutex_id) (mr : mutex_reg) : mutex_reg :=
  match keys with
  | [] => mr
  | m :: r =>
      let mr' :=
        match mr_find m mr with
        | None => mr
        | Some st => am_add m (ms_join st (f st)) mr
        end
      in mr_weak_update_list f r mr'
  end.

Definition mr_update (f : mutex_status -> mutex_status)
  (keys : option zset) (mr : mutex_reg) : mutex_reg :=
  match keys with
  | None => mr_top
  | Some [] => mr_top
  | Some [m] => am_add m (f (mr_status m mr)) mr
  | Some ks => mr_weak_update_list f ks mr
  end.

Definition mr_register_one (m : mutex_id) (mr : mutex_reg) : mutex_reg :=
  match mr_find m mr with
  | None => am_add m MUnlocked mr
  | Some _ => mr
  end.

Definition mr_lock (keys : option zset) (mr : mutex_reg) : mutex_reg :=
  mr_update (fun _ => MLocked) keys mr.

Definition mr_unlock (keys : option zset) (mr : mutex_reg) : mutex_reg :=
  mr_update (fun _ => MUnlocked) keys mr.

Lemma mr_weak_update_list_wf : forall f ks mr,
  wf_mr mr -> wf_mr (mr_weak_update_list f ks mr).
Proof.
  intros f ks. induction ks as [| k r IH]; intros mr Hw; simpl; [exact Hw |].
  apply IH. destruct (mr_find k mr); [apply am_add_sorted; exact Hw | exact Hw].
Qed.

Theorem mr_update_wf : forall f keys mr,
  wf_mr mr -> wf_mr (mr_update f keys mr).
Proof.
  intros f [ks |] mr Hw; [| apply mr_top_wf].
  unfold mr_update. destruct ks as [| k1 [| k2 kr]].
  - apply mr_top_wf.
  - apply am_add_sorted. exact Hw.
  - apply mr_weak_update_list_wf. exact Hw.
Qed.

Lemma mr_weak_update_list_preserves_other : forall f ks mr m,
  wf_mr mr -> ~ In m ks ->
  mr_find m (mr_weak_update_list f ks mr) = mr_find m mr.
Proof.
  intros f ks. induction ks as [| k r IH]; intros mr m Hw Hnin; simpl; [reflexivity |].
  assert (Hneq : m <> k) by (intros ->; apply Hnin; left; reflexivity).
  assert (Hnin' : ~ In m r) by (intros Hin; apply Hnin; right; exact Hin).
  destruct (mr_find k mr) as [st |].
  - rewrite IH by (try apply am_add_sorted; assumption).
    unfold mr_find. rewrite am_find_add by exact Hw.
    destruct (Z.eqb_spec k m); [lia | reflexivity].
  - rewrite IH by assumption. reflexivity.
Qed.

Lemma mr_weak_update_list_ge_old : forall inst cme f ks mr,
  wf_mr mr ->
  gamma_mr inst cme mr ->
  gamma_mr inst cme (mr_weak_update_list f ks mr).
Proof.
  intros inst cme f ks. induction ks as [| k r IH]; intros mr Hw Hg; simpl; [exact Hg |].
  destruct (mr_find k mr) as [st |] eqn:Ek.
  - apply IH; [apply am_add_sorted; exact Hw |].
    intros m st' Hf. unfold mr_find in Hf. rewrite am_find_add in Hf by exact Hw.
    destruct (Z.eqb_spec k m) as [-> | Hneq].
    + inversion Hf; subst. apply ms_join_sound_l. exact (Hg m st Ek).
    + exact (Hg m st' Hf).
  - apply IH; assumption.
Qed.

Lemma mr_weak_update_list_find_in : forall f ks mr m,
  wf_mr mr -> In m ks ->
  forall st',
    mr_find m (mr_weak_update_list f ks mr) = Some st' ->
    exists st, mr_find m mr = Some st /\
               (forall h, gamma_mstatus h st -> gamma_mstatus h st') /\
               (forall h, gamma_mstatus h (f st) -> gamma_mstatus h st').
Proof.
  intros f ks. induction ks as [| h r IH]; intros mr m Hw Hin st' Hf; [inversion Hin |].
  simpl in Hf. destruct (Z.eqb_spec m h) as [-> | Hneq].
  - destruct (mr_find h mr) as [sth |] eqn:Eh.
    + set (mr1 := am_add h (ms_join sth (f sth)) mr) in *.
      assert (Hw1 : wf_mr mr1) by (apply am_add_sorted; exact Hw).
      assert (Hfind1 : mr_find h mr1 = Some (ms_join sth (f sth))).
      { unfold mr_find, mr1. rewrite am_find_add by exact Hw. rewrite Z.eqb_refl. reflexivity. }
      destruct (in_dec Z.eq_dec h r) as [Hinr | Hninr].
      * destruct (IH mr1 h Hw1 Hinr st' Hf) as [st1 [H1 [Hge1 _]]].
        rewrite Hfind1 in H1. inversion H1; subst.
        exists sth. split; [reflexivity | split].
        -- intros b Hg. apply Hge1. apply ms_join_sound_l. exact Hg.
        -- intros b Hg. apply Hge1. apply ms_join_sound_r. exact Hg.
      * rewrite mr_weak_update_list_preserves_other in Hf by assumption.
        rewrite Hfind1 in Hf. inversion Hf; subst.
        exists sth. split; [reflexivity | split; [intros b; apply ms_join_sound_l | intros b; apply ms_join_sound_r]].
    + destruct (in_dec Z.eq_dec h r) as [Hinr | Hninr].
      * destruct (IH mr h Hw Hinr st' Hf) as [st1 [H1 _]].
        rewrite Eh in H1. discriminate.
      * rewrite mr_weak_update_list_preserves_other in Hf by assumption.
        rewrite Eh in Hf. discriminate.
  - destruct Hin as [Heq | Hinr]; [subst; contradiction |].
    destruct (mr_find h mr) as [sth |] eqn:Eh.
    + set (mr1 := am_add h (ms_join sth (f sth)) mr) in *.
      assert (Hw1 : wf_mr mr1) by (apply am_add_sorted; exact Hw).
      destruct (IH mr1 m Hw1 Hinr st' Hf) as [st1 [H1 [Hge1 Hge2]]].
      unfold mr_find, mr1 in H1. rewrite am_find_add in H1 by exact Hw.
      destruct (Z.eqb_spec h m); [lia |].
      exists st1. split; [exact H1 | split; assumption].
    + exact (IH mr m Hw Hinr st' Hf).
Qed.

Theorem mr_lock_sound : forall inst cme keys mr m,
  wf_mr mr ->
  gamma_mr inst cme mr ->
  (match keys with None => True | Some ks => In m ks end) ->
  gamma_mr inst (cme_lock cme inst m) (mr_lock keys mr).
Proof.
  intros inst cme [ks |] mr m Hw Hg Hin.
  - unfold mr_lock, mr_update. destruct ks as [| k1 [| k2 kr]].
    + inversion Hin.
    + destruct Hin as [-> | []].
      intros m' st' Hf. unfold mr_find in Hf. rewrite am_find_add in Hf by exact Hw.
      unfold cme_held_by, cme_lock. destruct (Z.eqb_spec m' m) as [-> | Hneq].
      * rewrite Z.eqb_refl in Hf. inversion Hf; subst. simpl. apply Z.eqb_refl.
      * rewrite (proj2 (Z.eqb_neq m m') (fun H => Hneq (eq_sym H))) in Hf.
        exact (Hg m' st' Hf).
    + intros m' st' Hf. unfold cme_held_by, cme_lock.
      destruct (Z.eqb_spec m' m) as [-> | Hneq].
      * destruct (mr_weak_update_list_find_in (fun _ => MLocked) (k1 :: k2 :: kr) mr m Hw Hin st' Hf)
          as [st [_ [_ Hgef]]].
        apply Hgef. simpl. apply Z.eqb_refl.
      * exact (mr_weak_update_list_ge_old inst cme (fun _ => MLocked) (k1 :: k2 :: kr) mr Hw Hg m' st' Hf).
  - apply mr_top_sound.
Qed.

Theorem mr_unlock_sound : forall inst cme keys mr m,
  wf_mr mr ->
  gamma_mr inst cme mr ->
  (match keys with None => True | Some ks => In m ks end) ->
  gamma_mr inst (cme_unlock cme m) (mr_unlock keys mr).
Proof.
  intros inst cme [ks |] mr m Hw Hg Hin.
  - unfold mr_unlock, mr_update. destruct ks as [| k1 [| k2 kr]].
    + inversion Hin.
    + destruct Hin as [-> | []].
      intros m' st' Hf. unfold mr_find in Hf. rewrite am_find_add in Hf by exact Hw.
      unfold cme_held_by, cme_unlock. destruct (Z.eqb_spec m' m) as [-> | Hneq].
      * rewrite Z.eqb_refl in Hf. inversion Hf; subst. exact I.
      * rewrite (proj2 (Z.eqb_neq m m') (fun H => Hneq (eq_sym H))) in Hf.
        exact (Hg m' st' Hf).
    + intros m' st' Hf. unfold cme_held_by, cme_unlock.
      destruct (Z.eqb_spec m' m) as [-> | Hneq].
      * destruct (mr_weak_update_list_find_in (fun _ => MUnlocked) (k1 :: k2 :: kr) mr m Hw Hin st' Hf)
          as [st [_ [_ Hgef]]].
        apply Hgef. exact I.
      * exact (mr_weak_update_list_ge_old inst cme (fun _ => MUnlocked) (k1 :: k2 :: kr) mr Hw Hg m' st' Hf).
  - apply mr_top_sound.
Qed.

(** Fundamental Lockset Mutual Exclusion Theorem:
    Two distinct concrete thread instances [inst1 <> inst2] whose abstract
    mutex registers [mr1], [mr2] both over-approximate the same concrete
    mutex state [cme] MUST have disjoint locked mutex sets.
    Contrapositively: if [zset_disjoint (mr_locked_mutexes mr1) (mr_locked_mutexes mr2) = false],
    the two accesses CANNOT execute simultaneously. *)
Theorem lockset_mutual_exclusion : forall inst1 inst2 cme mr1 mr2,
  inst1 <> inst2 ->
  wf_mr mr1 -> wf_mr mr2 ->
  gamma_mr inst1 cme mr1 ->
  gamma_mr inst2 cme mr2 ->
  zset_disjoint (mr_locked_mutexes mr1) (mr_locked_mutexes mr2) = true.
Proof.
  intros inst1 inst2 cme mr1 mr2 Hneq Hw1 Hw2 Hg1 Hg2.
  apply zset_disjoint_spec; [apply mr_locked_mutexes_wf; exact Hw1
                           | apply mr_locked_mutexes_wf; exact Hw2 |].
  intros m Hm1 Hm2.
  apply mr_locked_mutexes_in in Hm1; [| exact Hw1].
  apply mr_locked_mutexes_in in Hm2; [| exact Hw2].
  pose proof (Hg1 m MLocked Hm1) as Hh1.
  pose proof (Hg2 m MLocked Hm2) as Hh2.
  unfold gamma_mstatus, cme_held_by in Hh1, Hh2.
  destruct (cme m) as [owner |]; [| discriminate].
  apply Z.eqb_eq in Hh1. apply Z.eqb_eq in Hh2. subst. contradiction.
Qed.

(** Pre-state protection check (fixing #102):
    An access evaluated in pre-state [cme] is protected against another access
    evaluated in [cme] iff their pre-state locked mutex sets intersect. *)
Definition locksets_protect (locks1 locks2 : zset) : bool :=
  negb (zset_disjoint locks1 locks2).

Theorem protection_implies_no_simultaneous_race : forall inst1 inst2 cme mr1 mr2,
  inst1 <> inst2 ->
  wf_mr mr1 -> wf_mr mr2 ->
  locksets_protect (mr_locked_mutexes mr1) (mr_locked_mutexes mr2) = true ->
  gamma_mr inst1 cme mr1 ->
  gamma_mr inst2 cme mr2 ->
  False.
Proof.
  intros inst1 inst2 cme mr1 mr2 Hneq Hw1 Hw2 Hprot Hg1 Hg2.
  unfold locksets_protect in Hprot.
  pose proof (lockset_mutual_exclusion inst1 inst2 cme mr1 mr2 Hneq Hw1 Hw2 Hg1 Hg2) as Hdisj.
  rewrite Hdisj in Hprot. discriminate.
Qed.

(** ========================================================================= *)
(** Section 4: Full [Mt_domain] state, lattice, and Mem_exec replay           *)
(** ========================================================================= *)

Definition res_map : Type := list (var_id * aval).

Definition wf_res_map (rm : res_map) : Prop :=
  sorted_keys rm /\ Forall (fun kv => wf_aval (snd kv)) rm.

Definition rm_read (v : var_id) (rm : res_map) : aval :=
  match am_find v rm with
  | Some av => av
  | None => ATop
  end.

Definition rm_join (rm1 rm2 : res_map) : res_map :=
  am_merge (fun _ a1 a2 => Some (aval_join a1 a2))
           (fun _ _ => None)
           (fun _ _ => None)
           rm1 rm2.

Definition rm_widen (cap : nat) (rm1 rm2 : res_map) : res_map :=
  am_merge (fun _ a1 a2 => Some (aval_widen cap a1 a2))
           (fun _ _ => None)
           (fun _ _ => None)
           rm1 rm2.

Definition rm_is_included (rm1 rm2 : res_map) : bool :=
  forallb (fun kv => aval_is_included (rm_read (fst kv) rm1) (snd kv)) rm2.

Record mt_domain_state : Type := mk_mt_state {
  mt_threads : thread_reg;
  mt_mutexes : mutex_reg;
  mt_return : aval;
  mt_results : res_map;
}.

Definition mt_top : mt_domain_state :=
  mk_mt_state tr_top mr_top ATop [].

Definition mt_default : mt_domain_state :=
  mk_mt_state tr_empty mr_empty aval_bot [].

Definition mt_empty (isrs : list thread_id) : mt_domain_state :=
  let tr := tr_start (Some [main_thread_id])
              (tr_register_list (main_thread_id :: isrs) tr_empty) in
  let tr := fold_left (fun acc t => tr_start (Some [t]) acc) isrs tr in
  mk_mt_state tr mr_empty aval_bot [].

Definition wf_mt_state (s : mt_domain_state) : Prop :=
  wf_tr (mt_threads s) /\
  wf_mr (mt_mutexes s) /\
  wf_aval (mt_return s) /\
  wf_res_map (mt_results s).

Definition gamma_mt_state (inst : inst_id) (cte : conc_thread_env)
  (cme : conc_mutex_env) (ce : var_id -> Z) (s : mt_domain_state) : Prop :=
  gamma_tr cte (mt_threads s) /\
  gamma_mr inst cme (mt_mutexes s) /\
  (forall v av, am_find v (mt_results s) = Some av -> gamma_aval (ce v) av).

Definition mt_is_included (s1 s2 : mt_domain_state) : bool :=
  tr_is_included (mt_threads s1) (mt_threads s2) &&
  mr_is_included (mt_mutexes s1) (mt_mutexes s2) &&
  aval_is_included (mt_return s1) (mt_return s2) &&
  rm_is_included (mt_results s1) (mt_results s2).

Definition mt_join (s1 s2 : mt_domain_state) : mt_domain_state :=
  mk_mt_state
    (tr_join (mt_threads s1) (mt_threads s2))
    (mr_join (mt_mutexes s1) (mt_mutexes s2))
    (aval_join (mt_return s1) (mt_return s2))
    (rm_join (mt_results s1) (mt_results s2)).

Definition mt_widen (cap : nat) (s1 s2 : mt_domain_state) : mt_domain_state :=
  mk_mt_state
    (tr_join (mt_threads s1) (mt_threads s2))
    (mr_join (mt_mutexes s1) (mt_mutexes s2))
    (aval_widen cap (mt_return s1) (mt_return s2))
    (rm_widen cap (mt_results s1) (mt_results s2)).

Definition mt_narrow (s1 s2 : mt_domain_state) : mt_domain_state :=
  mk_mt_state
    (tr_narrow (mt_threads s1) (mt_threads s2))
    (mr_narrow (mt_mutexes s1) (mt_mutexes s2))
    (aval_narrow (mt_return s1) (mt_return s2))
    (am_merge (fun _ a1 a2 => Some (aval_narrow a1 a2))
              (fun _ a1 => Some a1)
              (fun _ a2 => Some a2)
              (mt_results s1) (mt_results s2)).

Definition mt_locked_mutexes (s : mt_domain_state) : zset :=
  mr_locked_mutexes (mt_mutexes s).

(** [Domain_builder.Complete] Mem_exec identity filter & reuse. *)
Definition mt_filter_memexec (_bases : zset) (s : mt_domain_state) : mt_domain_state := s.
Definition mt_reuse_memexec (_bases : zset) (_cur_in prev_out : mt_domain_state) : mt_domain_state := prev_out.

Theorem mt_top_wf : wf_mt_state mt_top.
Proof.
  repeat split; try exact I; constructor.
Qed.

Theorem mt_top_sound : forall inst cte cme ce,
  gamma_mt_state inst cte cme ce mt_top.
Proof.
  intros inst cte cme ce. unfold gamma_mt_state, mt_top; simpl.
  split; [exact (tr_top_sound cte) | split; [exact (mr_top_sound inst cme) | intros v av Hf; discriminate]].
Qed.

Theorem mt_join_wf : forall s1 s2,
  wf_mt_state s1 -> wf_mt_state s2 -> wf_mt_state (mt_join s1 s2).
Proof.
  intros [t1 m1 r1 b1] [t2 m2 r2 b2] [Ht1 [Hm1 [Hr1 [Hb1s Hb1a]]]] [Ht2 [Hm2 [Hr2 [Hb2s Hb2a]]]].
  unfold wf_mt_state, mt_join; simpl. repeat split.
  - apply tr_join_wf; assumption.
  - apply mr_join_wf; assumption.
  - apply aval_join_wf; assumption.
  - apply am_merge_sorted; assumption.
  - apply (am_merge_Forall aval aval aval (fun _ v => wf_aval v)); auto.
    + intros k a b c Ea Eb Hfb. inversion Hfb; subst.
      rewrite Forall_forall in Hb1a, Hb2a.
      apply aval_join_wf.
      * exact (Hb1a (k, a) (proj1 (am_find_In aval k a b1 Hb1s) Ea)).
      * exact (Hb2a (k, b) (proj1 (am_find_In aval k b b2 Hb2s) Eb)).
    + intros k a c _ H. discriminate.
    + intros k b c _ H. discriminate.
Qed.

Theorem mt_widen_wf : forall cap s1 s2,
  wf_mt_state s1 -> wf_mt_state s2 -> wf_mt_state (mt_widen cap s1 s2).
Proof.
  intros cap [t1 m1 r1 b1] [t2 m2 r2 b2] [Ht1 [Hm1 [Hr1 [Hb1s Hb1a]]]] [Ht2 [Hm2 [Hr2 [Hb2s Hb2a]]]].
  unfold wf_mt_state, mt_widen; simpl. repeat split.
  - apply tr_join_wf; assumption.
  - apply mr_join_wf; assumption.
  - apply aval_widen_wf; assumption.
  - apply am_merge_sorted; assumption.
  - apply (am_merge_Forall aval aval aval (fun _ v => wf_aval v)); auto.
    + intros k a b c Ea Eb Hfb. inversion Hfb; subst.
      rewrite Forall_forall in Hb1a, Hb2a.
      apply aval_widen_wf.
      * exact (Hb1a (k, a) (proj1 (am_find_In aval k a b1 Hb1s) Ea)).
      * exact (Hb2a (k, b) (proj1 (am_find_In aval k b b2 Hb2s) Eb)).
    + intros k a c _ H. discriminate.
    + intros k b c _ H. discriminate.
Qed.

Theorem mt_join_sound_l : forall inst cte cme ce s1 s2,
  wf_mt_state s1 -> wf_mt_state s2 ->
  gamma_mt_state inst cte cme ce s1 ->
  gamma_mt_state inst cte cme ce (mt_join s1 s2).
Proof.
  intros inst cte cme ce [t1 m1 r1 b1] [t2 m2 r2 b2]
    [Ht1 [Hm1 [_ [Hb1s Hb1a]]]] [Ht2 [Hm2 [_ [Hb2s Hb2a]]]] [Gt1 [Gm1 Gb1]].
  unfold gamma_mt_state, mt_join in *; simpl in *. split; [| split].
  - apply tr_join_sound_l; assumption.
  - apply mr_join_sound_l; assumption.
  - intros v av Hf. unfold rm_join in Hf. rewrite am_find_merge in Hf by assumption.
    destruct (am_find v b1) as [a1 |] eqn:E1;
    destruct (am_find v b2) as [a2 |] eqn:E2; try discriminate.
    inversion Hf; subst. rewrite Forall_forall in Hb1a, Hb2a.
    apply aval_join_sound_l.
    + exact (Hb1a (v, a1) (proj1 (am_find_In aval v a1 b1 Hb1s) E1)).
    + exact (Hb2a (v, a2) (proj1 (am_find_In aval v a2 b2 Hb2s) E2)).
    + exact (Gb1 v a1 E1).
Qed.

Theorem mt_join_sound_r : forall inst cte cme ce s1 s2,
  wf_mt_state s1 -> wf_mt_state s2 ->
  gamma_mt_state inst cte cme ce s2 ->
  gamma_mt_state inst cte cme ce (mt_join s1 s2).
Proof.
  intros inst cte cme ce [t1 m1 r1 b1] [t2 m2 r2 b2]
    [Ht1 [Hm1 [_ [Hb1s Hb1a]]]] [Ht2 [Hm2 [_ [Hb2s Hb2a]]]] [Gt2 [Gm2 Gb2]].
  unfold gamma_mt_state, mt_join in *; simpl in *. split; [| split].
  - apply tr_join_sound_r; assumption.
  - apply mr_join_sound_r; assumption.
  - intros v av Hf. unfold rm_join in Hf. rewrite am_find_merge in Hf by assumption.
    destruct (am_find v b1) as [a1 |] eqn:E1;
    destruct (am_find v b2) as [a2 |] eqn:E2; try discriminate.
    inversion Hf; subst. rewrite Forall_forall in Hb1a, Hb2a.
    apply aval_join_sound_r.
    + exact (Hb1a (v, a1) (proj1 (am_find_In aval v a1 b1 Hb1s) E1)).
    + exact (Hb2a (v, a2) (proj1 (am_find_In aval v a2 b2 Hb2s) E2)).
    + exact (Gb2 v a2 E2).
Qed.

Theorem mt_widen_sound_l : forall cap inst cte cme ce s1 s2,
  wf_mt_state s1 -> wf_mt_state s2 ->
  gamma_mt_state inst cte cme ce s1 ->
  gamma_mt_state inst cte cme ce (mt_widen cap s1 s2).
Proof.
  intros cap inst cte cme ce [t1 m1 r1 b1] [t2 m2 r2 b2]
    [Ht1 [Hm1 [_ [Hb1s Hb1a]]]] [Ht2 [Hm2 [_ [Hb2s Hb2a]]]] [Gt1 [Gm1 Gb1]].
  unfold gamma_mt_state, mt_widen in *; simpl in *. split; [| split].
  - apply tr_join_sound_l; assumption.
  - apply mr_join_sound_l; assumption.
  - intros v av Hf. unfold rm_widen in Hf. rewrite am_find_merge in Hf by assumption.
    destruct (am_find v b1) as [a1 |] eqn:E1;
    destruct (am_find v b2) as [a2 |] eqn:E2; try discriminate.
    inversion Hf; subst. rewrite Forall_forall in Hb1a, Hb2a.
    apply aval_widen_sound_l.
    + exact (Hb1a (v, a1) (proj1 (am_find_In aval v a1 b1 Hb1s) E1)).
    + exact (Hb2a (v, a2) (proj1 (am_find_In aval v a2 b2 Hb2s) E2)).
    + exact (Gb1 v a1 E1).
Qed.

Theorem mt_widen_sound_r : forall cap inst cte cme ce s1 s2,
  wf_mt_state s1 -> wf_mt_state s2 ->
  gamma_mt_state inst cte cme ce s2 ->
  gamma_mt_state inst cte cme ce (mt_widen cap s1 s2).
Proof.
  intros cap inst cte cme ce [t1 m1 r1 b1] [t2 m2 r2 b2]
    [Ht1 [Hm1 [_ [Hb1s Hb1a]]]] [Ht2 [Hm2 [_ [Hb2s Hb2a]]]] [Gt2 [Gm2 Gb2]].
  unfold gamma_mt_state, mt_widen in *; simpl in *. split; [| split].
  - apply tr_join_sound_r; assumption.
  - apply mr_join_sound_r; assumption.
  - intros v av Hf. unfold rm_widen in Hf. rewrite am_find_merge in Hf by assumption.
    destruct (am_find v b1) as [a1 |] eqn:E1;
    destruct (am_find v b2) as [a2 |] eqn:E2; try discriminate.
    inversion Hf; subst. rewrite Forall_forall in Hb1a, Hb2a.
    apply aval_widen_sound_r.
    + exact (Hb1a (v, a1) (proj1 (am_find_In aval v a1 b1 Hb1s) E1)).
    + exact (Hb2a (v, a2) (proj1 (am_find_In aval v a2 b2 Hb2s) E2)).
    + exact (Gb2 v a2 E2).
Qed.

Theorem mt_is_included_sound : forall inst cte cme ce s1 s2,
  wf_mt_state s2 ->
  mt_is_included s1 s2 = true ->
  gamma_mt_state inst cte cme ce s1 ->
  gamma_mt_state inst cte cme ce s2.
Proof.
  intros inst cte cme ce [t1 m1 r1 b1] [t2 m2 r2 b2]
    [Ht2 [Hm2 [_ [Hb2s _]]]] Hle [Gt1 [Gm1 Gb1]].
  unfold mt_is_included in Hle; simpl in Hle.
  apply andb_true_iff in Hle. destruct Hle as [H123 H4].
  apply andb_true_iff in H123. destruct H123 as [H12 H3].
  apply andb_true_iff in H12. destruct H12 as [H1 H2].
  unfold gamma_mt_state in *; simpl in *. split; [| split].
  - eapply tr_is_included_sound; eauto.
  - eapply mr_is_included_sound; eauto.
  - intros v av Hf. unfold rm_is_included in H4. rewrite forallb_forall in H4.
    apply (am_find_In aval v av b2 Hb2s) in Hf.
    pose proof (H4 (v, av) Hf) as Hkv. simpl in Hkv.
    eapply aval_is_included_sound; [exact Hkv |].
    unfold rm_read. destruct (am_find v b1) as [a1 |] eqn:E1.
    + exact (Gb1 v a1 E1).
    + exact I.
Qed.
