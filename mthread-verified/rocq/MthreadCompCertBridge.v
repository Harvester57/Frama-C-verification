(** * MthreadCompCertBridge: [Mthread_core] against upstream CompCert 3.18 [ClightBigstep].

    Direct formal bridge linking [MthreadVerified.{MthreadTypes,LocksetDomain,
    Interferences,MthreadFixpoint}] to upstream [coq-compcert.3.18]
    ([compcert.lib.{Coqlib,Maps,Integers}],
     [compcert.common.{AST,Values,Memdata,Memory,Events,Globalenvs}],
     [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}]), with zero manual
    CompCert mirrors.

    Contents:
    1. Direct correspondence ([clight_mem_abs_rel]) between CompCert [Mem.mem]
       ([Mem.load Mint32], [Mem.store Mint32], [Clight.assign_loc]) and
       [MthreadTypes.abs_mem].
    2. Soundness of [Mem.load], [Mem.store], [Clight.assign_loc], and
       [Interferences.inject_interferences] / [inject_after_unlock] on real
       CompCert [Mem.mem] states (covering both global and escaped stack-local
       CompCert blocks).
    3. Concrete CompCert Clight sequentially-consistent interleaving semantics
       ([clight_mt_state], [clight_mt_step], [clight_mt_steps]) executing real
       [ClightBigstep.exec_stmt] steps alongside mutex lock/unlock and thread
       spawn transitions, with full multi-step soundness
       ([bridge_clight_interleaving_sound]).
    4. Three concrete worked end-to-end CompCert Clight concurrency examples. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From ModelVerified Require Import ModelTypes MemoryZone.
From MthreadVerified Require Import MthreadTypes LocksetDomain Interferences MthreadFixpoint.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert [Mem.mem] correspondence with [MthreadTypes.abs_mem]  *)
(** ========================================================================= *)

(** Concrete CompCert 32-bit integer memory correspondence:
    every positive [base_id] [b > 0] corresponds to CompCert memory block
    [Z.to_pos b] at byte offset [0] ([Mint32]). *)
Definition clight_mem_abs_rel (m : Mem.mem) (am : abs_mem) : Prop :=
  forall b i,
    0 < b ->
    Mem.load Mint32 m (Z.to_pos b) 0 = Some (Vint i) ->
    gamma_aval (Int.signed i) (am_get b am).

Definition clight_mem_to_conc (m : Mem.mem) : conc_mem :=
  fun b =>
    if Z.ltb 0 b then
      match Mem.load Mint32 m (Z.to_pos b) 0 with
      | Some (Vint i) => Int.signed i
      | _ => 0
      end
    else 0.

Lemma clight_mem_abs_rel_top : forall m, clight_mem_abs_rel m MTop.
Proof. intros m b i _ _. exact I. Qed.

Theorem bridge_clight_load_sound : forall m am b i,
  clight_mem_abs_rel m am ->
  0 < b ->
  Mem.load Mint32 m (Z.to_pos b) 0 = Some (Vint i) ->
  gamma_aval (Int.signed i) (am_get b am).
Proof.
  intros m am b i Hrel Hb Hld. exact (Hrel b i Hb Hld).
Qed.

Theorem bridge_clight_mem_join_l : forall m am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  clight_mem_abs_rel m am1 ->
  clight_mem_abs_rel m (am_join am1 am2).
Proof.
  intros m am1 am2 H1 H2 Hrel b i Hb Hld.
  apply am_join_get_sound_l; [exact H1 | exact H2 | exact (Hrel b i Hb Hld)].
Qed.

Theorem bridge_clight_mem_join_r : forall m am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  clight_mem_abs_rel m am2 ->
  clight_mem_abs_rel m (am_join am1 am2).
Proof.
  intros m am1 am2 H1 H2 Hrel b i Hb Hld.
  apply am_join_get_sound_r; [exact H1 | exact H2 | exact (Hrel b i Hb Hld)].
Qed.

Theorem bridge_clight_mem_is_included : forall m am1 am2,
  wf_abs_mem am2 ->
  am_is_included am1 am2 = true ->
  clight_mem_abs_rel m am1 ->
  clight_mem_abs_rel m am2.
Proof.
  intros m am1 am2 Hw2 Hinc Hrel b i Hb Hld.
  pose proof (Hrel b i Hb Hld) as Hg.
  destruct am2 as [| m2]; [exact I |].
  simpl in Hw2. destruct Hw2 as [Hs2 _].
  unfold am_get. destruct (am_find b m2) as [v2 |] eqn:E2; [| exact I].
  destruct am1 as [| m1]; simpl in Hinc; rewrite forallb_forall in Hinc;
    apply (am_find_In aval b v2 m2 Hs2) in E2;
    pose proof (Hinc (b, v2) E2) as Hbi; simpl in Hbi.
  - destruct v2; [exact I | discriminate].
  - exact (aval_is_included_sound (Int.signed i) _ v2 Hbi Hg).
Qed.

Theorem bridge_clight_mem_store_sound : forall m m' am b i av,
  0 < b ->
  wf_abs_mem am ->
  gamma_aval (Int.signed i) av ->
  clight_mem_abs_rel m am ->
  Mem.store Mint32 m (Z.to_pos b) 0 (Vint i) = Some m' ->
  clight_mem_abs_rel m' (am_set b av am).
Proof.
  intros m m' am b i av Hb Hwam Hgv Hrel Hst b' i' Hb' Hld'.
  destruct (Z.eq_dec b' b) as [-> | Hneq].
  - rewrite (Mem.load_store_same Mint32 m (Z.to_pos b) 0 (Vint i) m' Hst) in Hld'.
    simpl in Hld'. inversion Hld'; subst.
    destruct am as [| l].
    + unfold am_set, am_get. destruct (Z.leb_spec 0 b); [| lia].
      simpl. rewrite Z.eqb_refl. exact Hgv.
    + unfold am_set, am_get. destruct (Z.leb_spec 0 b); [| lia].
      destruct Hwam as [Hs _]. rewrite am_find_add by exact Hs.
      rewrite Z.eqb_refl. exact Hgv.
  - assert (Hblk : Z.to_pos b' <> Z.to_pos b).
    { intro Heq. apply Hneq.
      rewrite <- (Z2Pos.id b' Hb'), <- (Z2Pos.id b Hb), Heq. reflexivity. }
    rewrite (Mem.load_store_other Mint32 m (Z.to_pos b) 0 (Vint i) m' Hst Mint32 (Z.to_pos b') 0 (or_introl Hblk)) in Hld'.
    pose proof (Hrel b' i' Hb' Hld') as Hg'.
    destruct am as [| l].
    + unfold am_set, am_get. destruct (Z.leb_spec 0 b); [| exact I].
      simpl. rewrite (proj2 (Z.eqb_neq b b') (fun E => Hneq (eq_sym E))).
      destruct (Z.ltb b' b); exact I.
    + unfold am_set, am_get in *. destruct (Z.leb_spec 0 b); [| lia].
      destruct Hwam as [Hs _]. rewrite am_find_add by exact Hs.
      rewrite (proj2 (Z.eqb_neq b b') (fun E => Hneq (eq_sym E))). exact Hg'.
Qed.

Lemma clight_assign_loc_int32_inv : forall ge m m' b i,
  Clight.assign_loc ge (Tint I32 Signed noattr) m (Z.to_pos b) Ptrofs.zero Full (Vint i) m' ->
  Mem.store Mint32 m (Z.to_pos b) 0 (Vint i) = Some m'.
Proof.
  intros ge m m' b i Hass.
  inversion Hass; subst; simpl in *; try discriminate.
  inversion H; subst. assumption.
Qed.

Theorem bridge_clight_assign_loc_sound : forall ge m m' am b i av,
  0 < b ->
  wf_abs_mem am ->
  gamma_aval (Int.signed i) av ->
  clight_mem_abs_rel m am ->
  Clight.assign_loc ge (Tint I32 Signed noattr) m (Z.to_pos b) Ptrofs.zero Full (Vint i) m' ->
  clight_mem_abs_rel m' (am_set b av am).
Proof.
  intros ge m m' am b i av Hb Hwam Hgv Hrel Hass.
  inversion Hass; subst; simpl in *; try discriminate.
  inversion H; subst.
  eapply bridge_clight_mem_store_sound; eauto.
Qed.

Theorem bridge_clight_store_interference_sound :
  forall cur_th other_th inst1 inst2 cte cme st tbl mem m m' i_ent b p iv,
    inst1 <> inst2 ->
    0 < b ->
    wf_mt_state st -> wf_itbl tbl -> wf_abs_mem mem ->
    gamma_tr cte (mt_threads st) ->
    gamma_mr inst1 cme (mt_mutexes st) ->
    clight_mem_abs_rel m mem ->
    ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
     (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
    In (other_th, i_ent) (it_entries tbl) ->
    In b (it_shared tbl) ->
    interf_covers_write cme inst2 b p (Int.signed iv) i_ent ->
    Mem.store Mint32 m (Z.to_pos b) 0 (Vint iv) = Some m' ->
    clight_mem_abs_rel m' (inject_interferences cur_th st tbl mem).
Proof.
  intros cur_th other_th inst1 inst2 cte cme st tbl mem m m' i_ent b p iv
    Hneq Hb Hwst Htbl Hmem Hgtr Hgmr Hrel Hrun Hin Hsh Hcov Hst.
  destruct (applicable_captures_concurrent_write cur_th other_th inst1 inst2 cte cme st tbl i_ent b p (Int.signed iv)
              Hneq Hwst Htbl Hgtr Hgmr Hrun Hin Hcov) as [app [Eapp [Hwapp Hcapp]]].
  unfold inject_interferences. rewrite Eapp.
  destruct Hwapp as [Hma [_ Haa]]. destruct Htbl as [_ Hwsh].
  assert (Hwov : wf_abs_mem (am_overwrite_bases (access_write_bases (it_shared tbl) (if_access app)) mem (if_mem app)))
    by (apply am_overwrite_bases_wf; assumption).
  intros b' i' Hb' Hld'.
  destruct (Z.eq_dec b' b) as [-> | Hneqb].
  - rewrite (Mem.load_store_same Mint32 m (Z.to_pos b) 0 (Vint iv) m' Hst) in Hld'.
    simpl in Hld'. inversion Hld'; subst.
    apply am_join_get_sound_r; [exact Hmem | exact Hwov |].
    rewrite am_overwrite_bases_get by assumption.
    destruct Hcapp as [_ [Hgv [Hz _]]].
    assert (Hinwb : In b (access_write_bases (it_shared tbl) (if_access app)))
      by (eapply access_write_bases_in; eauto).
    rewrite (proj2 (zset_memb_spec b _) Hinwb). exact Hgv.
  - assert (Hblk : Z.to_pos b' <> Z.to_pos b).
    { intro Heq. apply Hneqb.
      rewrite <- (Z2Pos.id b' Hb'), <- (Z2Pos.id b Hb), Heq. reflexivity. }
    rewrite (Mem.load_store_other Mint32 m (Z.to_pos b) 0 (Vint iv) m' Hst Mint32 (Z.to_pos b') 0 (or_introl Hblk)) in Hld'.
    apply am_join_get_sound_l; [exact Hmem | exact Hwov |].
    exact (Hrel b' i' Hb' Hld').
Qed.

Theorem bridge_clight_unlock_injection_sound :
  forall cur_th other_th inst1 inst2 cte cme st_after tbl mem m m' i_ent b p iv,
    inst1 <> inst2 ->
    0 < b ->
    wf_mt_state st_after -> wf_itbl tbl -> wf_abs_mem mem ->
    gamma_tr cte (mt_threads st_after) ->
    gamma_mr inst1 cme (mt_mutexes st_after) ->
    clight_mem_abs_rel m mem ->
    ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
     (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
    In (other_th, i_ent) (it_entries tbl) ->
    In b (it_shared tbl) ->
    interf_covers_write cme inst2 b p (Int.signed iv) i_ent ->
    Mem.store Mint32 m (Z.to_pos b) 0 (Vint iv) = Some m' ->
    clight_mem_abs_rel m' (inject_after_unlock cur_th st_after tbl mem).
Proof.
  intros. unfold inject_after_unlock.
  eapply bridge_clight_store_interference_sound; eauto.
Qed.

(** ========================================================================= *)
(** Section 2: CompCert [ClightBigstep] statement & interleaving bridge       *)
(** ========================================================================= *)

Theorem bridge_clight_mutual_exclusion : forall inst1 inst2 cme mr1 mr2,
  inst1 <> inst2 ->
  wf_mr mr1 -> wf_mr mr2 ->
  gamma_mr inst1 cme mr1 ->
  gamma_mr inst2 cme mr2 ->
  zset_disjoint (mr_locked_mutexes mr1) (mr_locked_mutexes mr2) = true.
Proof. exact lockset_mutual_exclusion. Qed.

(** Executing a real upstream CompCert [ClightBigstep.exec_stmt] [Sskip]
    preserves [clight_mem_abs_rel]. *)
Theorem bridge_stmt_sskip : forall ge e le m t le' m' out am,
  ClightBigstep.exec_stmt Clight.function_entry2 ge e le m Sskip t le' m' out ->
  clight_mem_abs_rel m am ->
  clight_mem_abs_rel m' am.
Proof.
  intros ge e le m t le' m' out am Hexec Hrel.
  inversion Hexec; subst. exact Hrel.
Qed.

(** Executing a real upstream CompCert [ClightBigstep.exec_stmt] [Sset]
    leaves [Mem.mem] unchanged and preserves [clight_mem_abs_rel]. *)
Theorem bridge_stmt_sset : forall ge e le m id a t le' m' out am,
  ClightBigstep.exec_stmt Clight.function_entry2 ge e le m (Sset id a) t le' m' out ->
  clight_mem_abs_rel m am ->
  clight_mem_abs_rel m' am.
Proof.
  intros ge e le m id a t le' m' out am Hexec Hrel.
  inversion Hexec; subst. exact Hrel.
Qed.

(** Executing a real upstream CompCert [ClightBigstep.exec_stmt] [Sassign]
    to a 32-bit signed integer lvalue at CompCert block [Z.to_pos b] updates
    [Mem.mem] into a state covered by [am_set b av am] for the writing thread,
    AND covered by [inject_interferences] for every concurrent reader thread. *)
Theorem bridge_stmt_sassign_writer : forall ge e le m lhs rhs t le' m' out b iv av am,
  0 < b ->
  wf_abs_mem am ->
  typeof lhs = Tint I32 Signed noattr ->
  ClightBigstep.exec_stmt Clight.function_entry2 ge e le m (Sassign lhs rhs) t le' m' out ->
  (forall blk ofs bf, Clight.eval_lvalue ge e le m lhs blk ofs bf -> blk = Z.to_pos b /\ ofs = Ptrofs.zero /\ bf = Full) ->
  (forall v, Clight.eval_expr ge e le m rhs v ->
     forall v', Cop.sem_cast v (typeof rhs) (typeof lhs) m = Some v' -> v' = Vint iv) ->
  gamma_aval (Int.signed iv) av ->
  clight_mem_abs_rel m am ->
  clight_mem_abs_rel m' (am_set b av am).
Proof.
  intros ge e le m lhs rhs t le' m' out b iv av am Hb Hwam Hty Hexec Hlv Hrv Hgv Hrel.
  inversion Hexec; subst.
  match goal with
  | H1 : Clight.eval_lvalue _ _ _ _ _ _ _ _,
    H2 : Clight.eval_expr _ _ _ _ _ _,
    H3 : Cop.sem_cast _ _ _ _ = Some _,
    H4 : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
      destruct (Hlv _ _ _ H1) as [-> [-> ->]];
      pose proof (Hrv _ H2 _ H3) as ->;
      rewrite Hty in H4;
      eapply bridge_clight_assign_loc_sound; eauto
  end.
Qed.

Theorem bridge_stmt_sassign_concurrent_reader :
  forall ge e le m lhs rhs t le' m' out cur_th other_th inst1 inst2 cte cme st tbl mem i_ent b p iv,
    inst1 <> inst2 ->
    0 < b ->
    wf_mt_state st -> wf_itbl tbl -> wf_abs_mem mem ->
    gamma_tr cte (mt_threads st) ->
    gamma_mr inst1 cme (mt_mutexes st) ->
    clight_mem_abs_rel m mem ->
    typeof lhs = Tint I32 Signed noattr ->
    ClightBigstep.exec_stmt Clight.function_entry2 ge e le m (Sassign lhs rhs) t le' m' out ->
    (forall blk ofs bf, Clight.eval_lvalue ge e le m lhs blk ofs bf -> blk = Z.to_pos b /\ ofs = Ptrofs.zero /\ bf = Full) ->
    (forall v, Clight.eval_expr ge e le m rhs v ->
       forall v', Cop.sem_cast v (typeof rhs) (typeof lhs) m = Some v' -> v' = Vint iv) ->
    ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
     (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
    In (other_th, i_ent) (it_entries tbl) ->
    In b (it_shared tbl) ->
    interf_covers_write cme inst2 b p (Int.signed iv) i_ent ->
    clight_mem_abs_rel m' (inject_interferences cur_th st tbl mem).
Proof.
  intros ge e le m lhs rhs t le' m' out cur_th other_th inst1 inst2 cte cme st tbl mem i_ent b p iv
    Hneq Hb Hwst Htbl Hmem Hgtr Hgmr Hrel Hty Hexec Hlv Hrv Hrun Hin Hsh Hcov.
  inversion Hexec; subst.
  match goal with
  | H1 : Clight.eval_lvalue _ _ _ _ _ _ _ _,
    H2 : Clight.eval_expr _ _ _ _ _ _,
    H3 : Cop.sem_cast _ _ _ _ = Some _,
    H4 : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
      destruct (Hlv _ _ _ H1) as [-> [-> ->]];
      pose proof (Hrv _ H2 _ H3) as ->;
      rewrite Hty in H4;
      pose proof (clight_assign_loc_int32_inv _ _ _ _ _ H4) as Hst;
      eapply bridge_clight_store_interference_sound; eauto
  end.
Qed.

(** Concrete CompCert Clight multi-thread interleaving state and step relation. *)
Record clight_thread_frame : Type := mk_cl_frame {
  clf_inst : inst_id;
  clf_tid : thread_id;
  clf_pc : pos_id;
  clf_env : Clight.env;
  clf_le : Clight.temp_env;
}.

Record clight_mt_state : Type := mk_cl_sys {
  cls_mem : Mem.mem;
  cls_cme : conc_mutex_env;
  cls_threads : list clight_thread_frame;
  cls_canceled : thread_id -> bool;
}.

Fixpoint cl_count_running (tid : thread_id) (ths : list clight_thread_frame) : nat :=
  match ths with
  | [] => 0%nat
  | f :: r =>
      if Z.eqb (clf_tid f) tid then S (cl_count_running tid r)
      else cl_count_running tid r
  end.

Definition cl_sys_cte (s : clight_mt_state) : conc_thread_env :=
  fun t => (cl_count_running t (cls_threads s), cls_canceled s t).

Definition cl_inst_distinct (ths : list clight_thread_frame) : Prop :=
  NoDup (map clf_inst ths).

Inductive clight_mt_step (ge : Clight.genv)
  (prog_stmt : thread_id -> pos_id -> Clight.statement -> pos_id -> Prop)
  (prog_sync : thread_id -> pos_id -> conc_action -> pos_id -> Prop)
  : clight_mt_state -> clight_mt_state -> Prop :=
| CLStepAssign : forall m m' cme ths1 f ths2 canc lhs rhs le' pc' b iv,
    0 < b ->
    prog_stmt (clf_tid f) (clf_pc f) (Sassign lhs rhs) pc' ->
    typeof lhs = Tint I32 Signed noattr ->
    ClightBigstep.exec_stmt Clight.function_entry2 ge (clf_env f) (clf_le f) m (Sassign lhs rhs) E0 le' m' Out_normal ->
    Clight.eval_lvalue ge (clf_env f) (clf_le f) m lhs (Z.to_pos b) Ptrofs.zero Full ->
    Mem.store Mint32 m (Z.to_pos b) 0 (Vint iv) = Some m' ->
    clight_mt_step ge prog_stmt prog_sync
      (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)
      (mk_cl_sys m' cme (ths1 ++ mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le' :: ths2) canc)
| CLStepLocal : forall m cme ths1 f ths2 canc s le' pc',
    prog_stmt (clf_tid f) (clf_pc f) s pc' ->
    ClightBigstep.exec_stmt Clight.function_entry2 ge (clf_env f) (clf_le f) m s E0 le' m Out_normal ->
    clight_mt_step ge prog_stmt prog_sync
      (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)
      (mk_cl_sys m cme (ths1 ++ mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le' :: ths2) canc)
| CLStepLock : forall m cme ths1 f ths2 canc m_id pc',
    cme m_id = None ->
    prog_sync (clf_tid f) (clf_pc f) (ActLock m_id) pc' ->
    clight_mt_step ge prog_stmt prog_sync
      (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)
      (mk_cl_sys m (cme_lock cme (clf_inst f) m_id)
                 (ths1 ++ mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f) :: ths2) canc)
| CLStepUnlock : forall m cme ths1 f ths2 canc m_id pc',
    cme m_id = Some (clf_inst f) ->
    prog_sync (clf_tid f) (clf_pc f) (ActUnlock m_id) pc' ->
    clight_mt_step ge prog_stmt prog_sync
      (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)
      (mk_cl_sys m (cme_unlock cme m_id)
                 (ths1 ++ mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f) :: ths2) canc)
| CLStepSpawn : forall m cme ths1 f ths2 canc new_inst new_tid init_pc e_new le_new pc',
    ~ In new_inst (map clf_inst (ths1 ++ f :: ths2)) ->
    prog_sync (clf_tid f) (clf_pc f) (ActSpawn new_inst new_tid init_pc) pc' ->
    clight_mt_step ge prog_stmt prog_sync
      (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)
      (mk_cl_sys m cme
                 (mk_cl_frame new_inst new_tid init_pc e_new le_new ::
                  ths1 ++ mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f) :: ths2) canc).

Inductive clight_mt_steps (ge : Clight.genv)
  (prog_stmt : thread_id -> pos_id -> Clight.statement -> pos_id -> Prop)
  (prog_sync : thread_id -> pos_id -> conc_action -> pos_id -> Prop)
  : clight_mt_state -> clight_mt_state -> Prop :=
| CLStepsRefl : forall s, clight_mt_steps ge prog_stmt prog_sync s s
| CLStepsTrans : forall s1 s2 s3,
    clight_mt_step ge prog_stmt prog_sync s1 s2 ->
    clight_mt_steps ge prog_stmt prog_sync s2 s3 ->
    clight_mt_steps ge prog_stmt prog_sync s1 s3.

Definition clight_sys_abs_rel (A : abs_prog_state) (s : clight_mt_state) : Prop :=
  cl_inst_distinct (cls_threads s) /\
  forall f, In f (cls_threads s) ->
    let '(am, mt) := A (clf_tid f) (clf_pc f) in
    clight_mem_abs_rel (cls_mem s) am /\
    gamma_tr (cl_sys_cte s) (mt_threads mt) /\
    gamma_mr (clf_inst f) (cls_cme s) (mt_mutexes mt).

Record is_clight_mt_postfixpoint (ge : Clight.genv)
  (prog_stmt : thread_id -> pos_id -> Clight.statement -> pos_id -> Prop)
  (prog_sync : thread_id -> pos_id -> conc_action -> pos_id -> Prop)
  (A : abs_prog_state) (tbl : interf_table) : Prop := {
  clpf_wf_itbl : wf_itbl tbl;
  clpf_wf_abs : forall tid pc,
    wf_abs_mem (fst (A tid pc)) /\ wf_mt_state (snd (A tid pc));

  clpf_local : forall tid pc s pc' m cme cte inst,
    prog_stmt tid pc s pc' ->
    clight_mem_abs_rel m (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    clight_mem_abs_rel m (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst cme (mt_mutexes (snd (A tid pc')));

  clpf_assign_writer : forall tid pc lhs rhs pc' m m' cme cte inst b iv,
    0 < b ->
    prog_stmt tid pc (Sassign lhs rhs) pc' ->
    Mem.store Mint32 m (Z.to_pos b) 0 (Vint iv) = Some m' ->
    clight_mem_abs_rel m (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    clight_mem_abs_rel m' (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst cme (mt_mutexes (snd (A tid pc')));

  clpf_assign_shared_or_private : forall tid pc lhs rhs pc' m m' cme inst b iv,
    0 < b ->
    prog_stmt tid pc (Sassign lhs rhs) pc' ->
    Mem.store Mint32 m (Z.to_pos b) 0 (Vint iv) = Some m' ->
    clight_mem_abs_rel m (fst (A tid pc)) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    (In b (it_shared tbl) /\
     exists i_ent p, In (tid, i_ent) (it_entries tbl) /\
                     interf_covers_write cme inst b p (Int.signed iv) i_ent)
    \/
    (forall tid' pc',
      (tid' <> tid \/ mult_is_replicated (ts_mult (tr_status tid (mt_threads (snd (A tid' pc'))))) = true) ->
      am_get b (fst (A tid' pc')) = ATop);

  clpf_inject_closed : forall tid pc,
    am_is_included
      (inject_interferences tid (snd (A tid pc)) tbl (fst (A tid pc)))
      (fst (A tid pc)) = true;

  clpf_lock : forall tid pc m_id pc' m cme cte inst,
    cme m_id = None ->
    prog_sync tid pc (ActLock m_id) pc' ->
    clight_mem_abs_rel m (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    clight_mem_abs_rel m (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst (cme_lock cme inst m_id) (mt_mutexes (snd (A tid pc')));

  clpf_unlock : forall tid pc m_id pc' m cme cte inst,
    cme m_id = Some inst ->
    prog_sync tid pc (ActUnlock m_id) pc' ->
    clight_mem_abs_rel m (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    clight_mem_abs_rel m (fst (A tid pc')) /\
    gamma_tr cte (mt_threads (snd (A tid pc'))) /\
    gamma_mr inst (cme_unlock cme m_id) (mt_mutexes (snd (A tid pc')));

  clpf_spawn : forall tid pc new_inst new_tid init_pc pc' m cme cte inst,
    prog_sync tid pc (ActSpawn new_inst new_tid init_pc) pc' ->
    clight_mem_abs_rel m (fst (A tid pc)) ->
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_mr inst cme (mt_mutexes (snd (A tid pc))) ->
    (clight_mem_abs_rel m (fst (A tid pc')) /\
     gamma_tr (cte_start cte new_tid) (mt_threads (snd (A tid pc'))) /\
     gamma_mr inst cme (mt_mutexes (snd (A tid pc')))) /\
    (clight_mem_abs_rel m (fst (A new_tid init_pc)) /\
     gamma_tr (cte_start cte new_tid) (mt_threads (snd (A new_tid init_pc))) /\
     gamma_mr new_inst cme (mt_mutexes (snd (A new_tid init_pc))));

  clpf_spawn_other_stable : forall tid pc cte new_tid,
    gamma_tr cte (mt_threads (snd (A tid pc))) ->
    gamma_tr (cte_start cte new_tid) (mt_threads (snd (A tid pc)));
}.

Lemma cl_count_running_in : forall f ths,
  In f ths -> (1 <= cl_count_running (clf_tid f) ths)%nat.
Proof.
  intros f ths. induction ths as [| h r IH]; intros Hin; [inversion Hin |].
  simpl. destruct Hin as [-> | Hr].
  - rewrite Z.eqb_refl. lia.
  - destruct (Z.eqb (clf_tid h) (clf_tid f)); pose proof (IH Hr); lia.
Qed.

Lemma cl_count_running_two_distinct : forall f1 f2 ths,
  cl_inst_distinct ths ->
  In f1 ths -> In f2 ths ->
  clf_inst f1 <> clf_inst f2 ->
  clf_tid f1 = clf_tid f2 ->
  (2 <= cl_count_running (clf_tid f1) ths)%nat.
Proof.
  intros f1 f2 ths. induction ths as [| h r IH]; intros Hnd H1 H2 Hneq Htid; [inversion H1 |].
  unfold cl_inst_distinct in Hnd. simpl in Hnd.
  inversion Hnd as [| ? ? Hnin Hndr]; subst.
  simpl. destruct H1 as [-> | H1r]; destruct H2 as [-> | H2r].
  - exfalso. apply Hneq. reflexivity.
  - rewrite Z.eqb_refl, Htid. pose proof (cl_count_running_in f2 r H2r); lia.
  - rewrite <- Htid, Z.eqb_refl. pose proof (cl_count_running_in f1 r H1r); lia.
  - pose proof (IH Hndr H1r H2r Hneq Htid). destruct (Z.eqb (clf_tid h) (clf_tid f1)); lia.
Qed.

Lemma cl_count_running_replace : forall ths1 ths2 f f',
  clf_tid f' = clf_tid f ->
  forall t, cl_count_running t (ths1 ++ f' :: ths2) = cl_count_running t (ths1 ++ f :: ths2).
Proof.
  intros ths1 ths2 f f' Htid t. induction ths1 as [| h r IH]; simpl; [rewrite Htid; reflexivity | rewrite IH; reflexivity].
Qed.

Lemma cl_inst_distinct_replace : forall ths1 ths2 f f',
  clf_inst f' = clf_inst f ->
  cl_inst_distinct (ths1 ++ f :: ths2) ->
  cl_inst_distinct (ths1 ++ f' :: ths2).
Proof.
  intros ths1 ths2 f f' Hinst Hnd. unfold cl_inst_distinct in *.
  rewrite map_app in *. simpl in *. rewrite Hinst. exact Hnd.
Qed.

Lemma cl_in_replace_other : forall ths1 ths2 f f' g,
  cl_inst_distinct (ths1 ++ f :: ths2) ->
  clf_inst f' = clf_inst f ->
  In g (ths1 ++ f' :: ths2) ->
  g = f' \/ (In g (ths1 ++ f :: ths2) /\ clf_inst g <> clf_inst f).
Proof.
  intros ths1 ths2 f f' g Hnd Hinst Hin. apply in_app_or in Hin.
  destruct Hin as [H1 | [-> | H2]].
  - right. split; [apply in_or_app; left; exact H1 |].
    intro Heq. unfold cl_inst_distinct in Hnd. rewrite map_app in Hnd. simpl in Hnd.
    apply NoDup_remove_2 in Hnd. apply Hnd. rewrite <- Heq. apply in_or_app. left. apply in_map. exact H1.
  - left. reflexivity.
  - right. split; [apply in_or_app; right; right; exact H2 |].
    intro Heq. unfold cl_inst_distinct in Hnd. rewrite map_app in Hnd. simpl in Hnd.
    apply NoDup_remove_2 in Hnd. apply Hnd. rewrite <- Heq. apply in_or_app. right. apply in_map. exact H2.
Qed.

Theorem bridge_clight_mt_step_sound : forall ge ps psync A tbl s s',
  is_clight_mt_postfixpoint ge ps psync A tbl ->
  clight_sys_abs_rel A s ->
  clight_mt_step ge ps psync s s' ->
  clight_sys_abs_rel A s'.
Proof.
  intros ge ps psync A tbl s s' Hpf [Hnd Hall] Hstep.
  inversion Hstep; subst; simpl in *.
  - (* CLStepAssign *)
    split; [exact (cl_inst_distinct_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') eq_refl Hnd) |].
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (Hall f Hfin) as Hf.
    destruct (A (clf_tid f) (clf_pc f)) as [amf mtf] eqn:EAf.
    destruct Hf as [Hgmf [Hgtrf Hgmrf]].
    destruct (cl_in_replace_other ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') g Hnd eq_refl Hin)
      as [-> | [Hgin Hinst_neq]].
    + simpl.
      pose proof (clpf_assign_writer ge ps psync A tbl Hpf (clf_tid f) (clf_pc f) lhs rhs pc' m m' cme
                    (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) (clf_inst f) b iv H H0 H4) as Hw.
      rewrite EAf in Hw. simpl in Hw.
      destruct (Hw Hgmf Hgtrf Hgmrf) as [Hm' [Htr' Hmr']].
      destruct (A (clf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold cl_sys_cte; simpl.
      rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (clf_tid g) (clf_pc g)) as [amg mtg] eqn:EAg.
      destruct Hg as [Hgmg [Hgtrg Hgmrg]].
      assert (Hwf_g : wf_abs_mem amg /\ wf_mt_state mtg).
      { pose proof (clpf_wf_abs ge ps psync A tbl Hpf (clf_tid g) (clf_pc g)) as Hw. rewrite EAg in Hw. exact Hw. }
      destruct Hwf_g as [Hwamg Hwmtg].
      split; [| split; [| exact Hgmrg]].
      * pose proof (clpf_assign_shared_or_private ge ps psync A tbl Hpf (clf_tid f) (clf_pc f) lhs rhs pc' m m' cme (clf_inst f) b iv H H0 H4) as Hsp.
        rewrite EAf in Hsp. simpl in Hsp.
        destruct (Hsp Hgmf Hgmrf) as [[Hsh [i_ent [p [Hiin Hcov]]]] | Hpriv].
        -- assert (Hrun : (clf_tid f <> clf_tid g /\ (1 <= fst (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc) (clf_tid f)))%nat) \/
                          (clf_tid f = clf_tid g /\ (2 <= fst (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc) (clf_tid f)))%nat)).
           { destruct (Z.eq_dec (clf_tid f) (clf_tid g)) as [Heqt | Hneqt].
             - right. split; [exact Heqt |]. unfold cl_sys_cte; simpl.
               eapply cl_count_running_two_distinct; eauto.
             - left. split; [exact Hneqt |]. unfold cl_sys_cte; simpl.
               apply cl_count_running_in. exact Hfin. }
           pose proof (bridge_clight_store_interference_sound
                         (clf_tid g) (clf_tid f) (clf_inst g) (clf_inst f)
                         (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) cme
                         mtg tbl amg m m' i_ent b p iv
                         Hinst_neq H Hwmtg (clpf_wf_itbl ge ps psync A tbl Hpf) Hwamg
                         Hgtrg Hgmrg Hgmg Hrun Hiin Hsh Hcov H4) as Hinj.
           pose proof (clpf_inject_closed ge ps psync A tbl Hpf (clf_tid g) (clf_pc g)) as Hcl.
           rewrite EAg in Hcl. simpl in Hcl.
           eapply bridge_clight_mem_is_included; [exact Hwamg | exact Hcl | exact Hinj].
        -- intros b' i' Hb' Hld'.
           destruct (Z.eq_dec b' b) as [-> | Hneqb].
           ++ assert (Hcond : clf_tid g <> clf_tid f \/
                              mult_is_replicated (ts_mult (tr_status (clf_tid f) (mt_threads mtg))) = true).
              { destruct (Z.eq_dec (clf_tid g) (clf_tid f)) as [Heqt | Hneqt]; [right | left; exact Hneqt].
                pose proof (gamma_tr_status _ _ (clf_tid f) Hgtrg) as [_ [_ Hmg]].
                unfold cl_sys_cte in Hmg; simpl in Hmg.
                pose proof (cl_count_running_two_distinct f g (ths1 ++ f :: ths2) Hnd Hfin Hgin (fun E => Hinst_neq (eq_sym E)) (eq_sym Heqt)) as Hge2.
                destruct (ts_mult (tr_status (clf_tid f) (mt_threads mtg))); simpl in Hmg; [lia | reflexivity]. }
              pose proof (Hpriv (clf_tid g) (clf_pc g)) as Htop.
              rewrite EAg in Htop. simpl in Htop.
              rewrite (Htop Hcond). exact I.
           ++ assert (Hblk : Z.to_pos b' <> Z.to_pos b).
              { intro Heq. apply Hneqb.
                rewrite <- (Z2Pos.id b' Hb'), <- (Z2Pos.id b H), Heq. reflexivity. }
              simpl in Hld'.
              rewrite (Mem.load_store_other Mint32 m (Z.to_pos b) 0 (Vint iv) m' H4 Mint32 (Z.to_pos b') 0 (or_introl Hblk)) in Hld'.
              exact (Hgmg b' i' Hb' Hld').
      * intros t st Htf. unfold cl_sys_cte; simpl.
        rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') eq_refl t).
        exact (Hgtrg t st Htf).
  - (* CLStepLocal *)
    split; [exact (cl_inst_distinct_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') eq_refl Hnd) |].
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    destruct (cl_in_replace_other ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') g Hnd eq_refl Hin)
      as [-> | [Hgin _]].
    + simpl. pose proof (Hall f Hfin) as Hf.
      destruct (A (clf_tid f) (clf_pc f)) as [am mt] eqn:EA.
      destruct Hf as [Hgm [Hgtr Hgmr]].
      pose proof (clpf_local ge ps psync A tbl Hpf (clf_tid f) (clf_pc f) s0 pc' m cme
                    (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) (clf_inst f) H) as Hl.
      rewrite EA in Hl. simpl in Hl.
      destruct (Hl Hgm Hgtr Hgmr) as [Hm' [Htr' Hmr']].
      destruct (A (clf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold cl_sys_cte; simpl.
      rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (clf_tid g) (clf_pc g)) as [am mt].
      destruct Hg as [Hgm [Hgtr Hgmr]].
      split; [exact Hgm | split; [| exact Hgmr]].
      intros t st Htf. unfold cl_sys_cte; simpl.
      rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) le') eq_refl t).
      exact (Hgtr t st Htf).
  - (* CLStepLock *)
    split; [exact (cl_inst_distinct_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl Hnd) |].
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    destruct (cl_in_replace_other ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) g Hnd eq_refl Hin)
      as [-> | [Hgin Hinst_neq]].
    + simpl. pose proof (Hall f Hfin) as Hf.
      destruct (A (clf_tid f) (clf_pc f)) as [am mt] eqn:EA.
      destruct Hf as [Hgm [Hgtr Hgmr]].
      pose proof (clpf_lock ge ps psync A tbl Hpf (clf_tid f) (clf_pc f) m_id pc' m cme
                    (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) (clf_inst f) H H0) as Hlk.
      rewrite EA in Hlk. simpl in Hlk.
      destruct (Hlk Hgm Hgtr Hgmr) as [Hm' [Htr' Hmr']].
      destruct (A (clf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold cl_sys_cte; simpl.
      rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (clf_tid g) (clf_pc g)) as [am mt].
      destruct Hg as [Hgm [Hgtr Hgmr]].
      split; [exact Hgm | split].
      * intros t st Htf. unfold cl_sys_cte; simpl.
        rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl t).
        exact (Hgtr t st Htf).
      * eapply gamma_mr_other_lock; eauto.
  - (* CLStepUnlock *)
    split; [exact (cl_inst_distinct_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl Hnd) |].
    intros g Hin.
    assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
    destruct (cl_in_replace_other ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) g Hnd eq_refl Hin)
      as [-> | [Hgin Hinst_neq]].
    + simpl. pose proof (Hall f Hfin) as Hf.
      destruct (A (clf_tid f) (clf_pc f)) as [am mt] eqn:EA.
      destruct Hf as [Hgm [Hgtr Hgmr]].
      pose proof (clpf_unlock ge ps psync A tbl Hpf (clf_tid f) (clf_pc f) m_id pc' m cme
                    (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) (clf_inst f) H H0) as Hulk.
      rewrite EA in Hulk. simpl in Hulk.
      destruct (Hulk Hgm Hgtr Hgmr) as [Hm' [Htr' Hmr']].
      destruct (A (clf_tid f) pc') as [am' mt']. simpl in *.
      split; [exact Hm' | split; [| exact Hmr']].
      intros t st Htf. unfold cl_sys_cte; simpl.
      rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl t).
      exact (Htr' t st Htf).
    + pose proof (Hall g Hgin) as Hg.
      destruct (A (clf_tid g) (clf_pc g)) as [am mt].
      destruct Hg as [Hgm [Hgtr Hgmr]].
      split; [exact Hgm | split].
      * intros t st Htf. unfold cl_sys_cte; simpl.
        rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl t).
        exact (Hgtr t st Htf).
      * eapply gamma_mr_other_unlock; eauto.
  - (* CLStepSpawn *)
    split.
    + unfold cl_inst_distinct in *. simpl. constructor.
      * rewrite map_app in *. simpl in *. exact H.
      * rewrite map_app in *. simpl in *. exact Hnd.
    + intros g Hin.
      assert (Hfin : In f (ths1 ++ f :: ths2)) by (apply in_or_app; right; left; reflexivity).
      pose proof (Hall f Hfin) as Hf.
      destruct (A (clf_tid f) (clf_pc f)) as [amf mtf] eqn:EAf.
      destruct Hf as [Hgmf [Hgtrf Hgmrf]].
      assert (Hcte_eq : forall t,
        cl_sys_cte (mk_cl_sys m cme (mk_cl_frame new_inst new_tid init_pc e_new le_new ::
          ths1 ++ mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f) :: ths2) canc) t =
        cte_start (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) new_tid t).
      { intros t. unfold cl_sys_cte, cte_start; simpl.
        rewrite (cl_count_running_replace ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) eq_refl t).
        destruct (Z.eqb_spec new_tid t) as [-> | Hneq].
        - rewrite Z.eqb_refl. reflexivity.
        - rewrite (proj2 (Z.eqb_neq t new_tid) (fun E => Hneq (eq_sym E))). reflexivity. }
      pose proof (clpf_spawn ge ps psync A tbl Hpf (clf_tid f) (clf_pc f) new_inst new_tid init_pc pc' m cme
                    (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) (clf_inst f) H0) as Hsp.
      rewrite EAf in Hsp. simpl in Hsp.
      destruct (Hsp Hgmf Hgtrf Hgmrf) as [[Hmf' [Htrf' Hmrf']] [Hmn [Htrn Hmrn]]].
      destruct Hin as [<- | Hin'].
      * simpl. destruct (A new_tid init_pc) as [amn mtn]. simpl in *.
        split; [exact Hmn | split; [| exact Hmrn]].
        intros t st Htf. rewrite Hcte_eq. exact (Htrn t st Htf).
      * destruct (cl_in_replace_other ths1 ths2 f (mk_cl_frame (clf_inst f) (clf_tid f) pc' (clf_env f) (clf_le f)) g Hnd eq_refl Hin')
          as [-> | [Hgin _]].
        -- simpl. destruct (A (clf_tid f) pc') as [am' mt']. simpl in *.
           split; [exact Hmf' | split; [| exact Hmrf']].
           intros t st Htf. rewrite Hcte_eq. exact (Htrf' t st Htf).
        -- pose proof (Hall g Hgin) as Hg.
           destruct (A (clf_tid g) (clf_pc g)) as [amg mtg] eqn:EAg.
           destruct Hg as [Hgmg [Hgtrg Hgmrg]].
           split; [exact Hgmg | split; [| exact Hgmrg]].
           intros t st Htf. rewrite Hcte_eq.
           pose proof (clpf_spawn_other_stable ge ps psync A tbl Hpf (clf_tid g) (clf_pc g)
                         (cl_sys_cte (mk_cl_sys m cme (ths1 ++ f :: ths2) canc)) new_tid) as Hstb.
           rewrite EAg in Hstb. simpl in Hstb.
           exact (Hstb Hgtrg t st Htf).
Qed.

(** Multi-step CompCert Clight interleaving soundness theorem. *)
Theorem bridge_clight_interleaving_sound : forall ge ps psync A tbl s0 s,
  is_clight_mt_postfixpoint ge ps psync A tbl ->
  clight_sys_abs_rel A s0 ->
  clight_mt_steps ge ps psync s0 s ->
  clight_sys_abs_rel A s.
Proof.
  intros ge ps psync A tbl s0 s Hpf H0 Hsteps.
  induction Hsteps as [s | s1 s2 s3 Hstep _ IH]; [exact H0 |].
  apply IH. eapply bridge_clight_mt_step_sound; eauto.
Qed.

(** ========================================================================= *)
(** Section 3: Concrete worked end-to-end CompCert Clight examples            *)
(** ========================================================================= *)

(** Example 1: Mutex-protected write on CompCert [Mem.mem] -- when both threads
    hold mutex [1], [applicable_interferences] returns [None] and [inject] is
    the identity, preserving exact knowledge [g = 0]. *)
Theorem bridge_example1_mutex_protected_no_interf : forall m,
  clight_mem_abs_rel m (MMap [(1, ASet [0])]) ->
  let st := mk_mt_state tr_top [(1, MLocked)] ATop [] in
  let zb := z_inject 1 itv_top in
  let i2 := mk_interf (MMap [(1, ASet [42])]) [1] (mk_access z_bottom zb) in
  let tbl := mk_itbl [(2, i2)] [1] in
  clight_mem_abs_rel m (inject_interferences 1 st tbl (MMap [(1, ASet [0])])).
Proof.
  intros m Hrel. simpl. exact Hrel.
Qed.

(** Example 2: Unprotected concurrent CompCert [Mem.store Mint32] of [42] to
    shared block [1] is soundly captured by [inject_interferences]. *)
Theorem bridge_example2_unprotected_race_captured : forall m m',
  clight_mem_abs_rel m (MMap [(1, ASet [0])]) ->
  Mem.store Mint32 m 1%positive 0 (Vint (Int.repr 42)) = Some m' ->
  let zb := z_inject 1 itv_top in
  let i2 := mk_interf (MMap [(1, ASet [42])]) [] (mk_access z_bottom zb) in
  let tbl := mk_itbl [(2, i2)] [1] in
  clight_mem_abs_rel m' (inject_interferences 1 mt_top tbl (MMap [(1, ASet [0])])).
Proof.
  intros m m' Hrel Hst.
  set (zb := z_inject 1 itv_top).
  set (i2 := mk_interf (MMap [(1, ASet [42])]) [] (mk_access z_bottom zb)).
  set (tbl := mk_itbl [(2, i2)] [1]).
  set (cte0 := fun (_ : thread_id) => (1%nat, false)).
  set (cme0 := fun (_ : mutex_id) => (None : option inst_id)).
  assert (Hwf_zb : wf_zone zb) by (apply z_inject_wf; [lia | apply itv_top_wf]).
  assert (Hwf_i2 : wf_interf i2).
  { split; [split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]
          | split; [exact I | split; [apply z_bottom_wf | exact Hwf_zb]]]. }
  assert (Hwf_tbl : wf_itbl tbl) by (split; [constructor; [exact Hwf_i2 | constructor] | exact I]).
  assert (Hwf_m0 : wf_abs_mem (MMap [(1, ASet [0])]))
    by (split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]).
  assert (Hcov : interf_covers_write cme0 2 1 0 (Int.signed (Int.repr 42)) i2).
  { split; [lia | split; [| split; [| intros mx Hin; inversion Hin]]].
    - simpl. left. reflexivity.
    - simpl. unfold zb, z_inject. simpl. exists itv_top. split; [reflexivity | exact I]. }
  eapply (bridge_clight_store_interference_sound 1 2 1 2 cte0 cme0 mt_top tbl
            (MMap [(1, ASet [0])]) m m' i2 1 0 (Int.repr 42));
    try exact Hrel; try exact Hst; try exact Hwf_tbl; try exact Hwf_m0;
    try exact mt_top_wf; try exact (tr_top_sound cte0); try exact (mr_top_sound 1 cme0);
    try exact Hcov; try lia.
  - left. split; [lia | unfold cte0; simpl; lia].
  - left. reflexivity.
  - left. reflexivity.
Qed.

(** Example 3: Self-replicated CompCert Clight worker threads ([tid = 2],
    two distinct concrete instances [inst1 = 10], [inst2 = 11]) sharing
    CompCert block [1]; [inject_interferences] captures the sibling
    [Mem.store Mint32] of [42] (fixing #97). *)
Theorem bridge_example3_replicated_workers_compcert : forall m m',
  clight_mem_abs_rel m (MMap [(1, ASet [0])]) ->
  Mem.store Mint32 m 1%positive 0 (Vint (Int.repr 42)) = Some m' ->
  let zb := z_inject 1 itv_top in
  let i_self := mk_interf (MMap [(1, ASet [42])]) [] (mk_access z_bottom zb) in
  let tbl := mk_itbl [(2, i_self)] [1] in
  clight_mem_abs_rel m' (inject_interferences 2 mt_top tbl (MMap [(1, ASet [0])])).
Proof.
  intros m m' Hrel Hst.
  set (zb := z_inject 1 itv_top).
  set (i_self := mk_interf (MMap [(1, ASet [42])]) [] (mk_access z_bottom zb)).
  set (tbl := mk_itbl [(2, i_self)] [1]).
  set (cte0 := fun (_ : thread_id) => (2%nat, false)).
  set (cme0 := fun (_ : mutex_id) => (None : option inst_id)).
  assert (Hwf_zb : wf_zone zb) by (apply z_inject_wf; [lia | apply itv_top_wf]).
  assert (Hwf_is : wf_interf i_self).
  { split; [split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]
          | split; [exact I | split; [apply z_bottom_wf | exact Hwf_zb]]]. }
  assert (Hwf_tbl : wf_itbl tbl) by (split; [constructor; [exact Hwf_is | constructor] | exact I]).
  assert (Hwf_m0 : wf_abs_mem (MMap [(1, ASet [0])]))
    by (split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]).
  assert (Hcov : interf_covers_write cme0 11 1 0 (Int.signed (Int.repr 42)) i_self).
  { split; [lia | split; [| split; [| intros mx Hin; inversion Hin]]].
    - simpl. left. reflexivity.
    - simpl. unfold zb, z_inject. simpl. exists itv_top. split; [reflexivity | exact I]. }
  eapply (bridge_clight_store_interference_sound 2 2 10 11 cte0 cme0 mt_top tbl
            (MMap [(1, ASet [0])]) m m' i_self 1 0 (Int.repr 42));
    try exact Hrel; try exact Hst; try exact Hwf_tbl; try exact Hwf_m0;
    try exact mt_top_wf; try exact (tr_top_sound cte0); try exact (mr_top_sound 10 cme0);
    try exact Hcov; try lia.
  - right. split; [reflexivity | unfold cte0; simpl; lia].
  - left. reflexivity.
  - left. reflexivity.
Qed.
