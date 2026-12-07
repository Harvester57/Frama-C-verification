(** * NegativeWitnesses: formal refutations of upstream Frama-C 34.0~beta Mthread defects.

    Each entry below refutes the faithful upstream OCaml model ([api_*_upstream]
    in [MthreadApi.v]) by exhibiting a concrete counterexample violating its
    soundness specification, and proves that the verified replacement satisfies
    that specification universally.

    Machine-readable witness catalogue (parsed by [verify.sh] gate 6):
    WITNESS stem=weak_update_strong_lock_suspend class=bug lines=mt_register.ml:83-98,194-202,256 diff=live_weak_update_strong_lock_suspend
    WITNESS stem=unlock_error_keeps_locked class=bug lines=mt_domain.ml:269-270,mt_analysis_hooks.ml:676-696 diff=live_unlock_error_keeps_locked
    WITNESS stem=self_replicated_thread_no_interference class=bug lines=interferences.ml:307-318,mt_shared_vars.ml:559-568 diff=live_self_replicated_thread_no_interference
    WITNESS stem=interference_is_included_ignores_access class=bug lines=interferences.ml:42-43,131-132,228-237 diff=live_interference_is_included_ignores_access
    WITNESS stem=write_only_shared_var_dropped class=bug lines=mt_shared_vars.ml:587-591,mt_analysis_fixpoint.ml:164-183 diff=live_write_only_shared_var_dropped
    WITNESS stem=local_stack_ptr_shared_ignored class=bug lines=interferences.ml:358,mt_shared_vars.ml:46,77 diff=live_local_stack_ptr_shared_ignored
    WITNESS stem=unlock_missing_domain_interference_injection class=bug lines=interferences.ml:356-381,mt_analysis_hooks.ml:692 diff=live_unlock_missing_domain_interference_injection
    WITNESS stem=cfg_context_state_after_hides_call_arg_race class=bug lines=mt_cfg.ml:832-848 diff=live_cfg_context_state_after_hides_call_arg_race
    WITNESS stem=imprecise_thread_create_start_ignored class=bug lines=mt_analysis_hooks.ml:383,445 diff=live_imprecise_thread_create_start_ignored
    WITNESS stem=narrow_overapprox_not_glb class=design lines=mt_register.ml:114-120 diff=none
    WITNESS stem=widen_builtins_results_join class=design lines=mt_domain.ml:183-189 diff=none
*)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From ModelVerified Require Import ModelTypes MemoryZone.
From MthreadVerified Require Import MthreadTypes LocksetDomain Interferences MthreadFixpoint MthreadApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Witness 1 (#95): [Mt_register.Make.update] strong update on multi-key set *)
(** ========================================================================= *)

Theorem refute_weak_update_strong_lock_suspend :
  ~ (forall inst cme keys mr m,
       wf_mr mr ->
       gamma_mr inst cme mr ->
       (match keys with None => True | Some ks => In m ks end) ->
       gamma_mr inst (cme_lock cme inst m) (api_mr_lock_upstream keys mr)).
Proof.
  intro H.
  set (cme0 := fun (_ : mutex_id) => (None : option inst_id)).
  set (mr0 := [(1, MUnlocked); (2, MUnlocked)]).
  assert (Hw : wf_mr mr0) by (unfold wf_mr, sorted_keys, mr0; simpl; split; [lia | exact I]).
  assert (Hg : gamma_mr 1 cme0 mr0).
  { intros m st Hf. apply (am_find_In mutex_status m st mr0 Hw) in Hf.
    destruct Hf as [Heq | [Heq | []]]; inversion Heq; subst; exact I. }
  assert (Hin : In 2 [1; 2]) by (right; left; reflexivity).
  pose proof (H 1 cme0 (Some [1; 2]) mr0 2 Hw Hg Hin) as Hpost.
  pose proof (Hpost 1 MLocked eq_refl) as H1lock.
  unfold gamma_mstatus, cme_held_by, cme_lock, cme0 in H1lock.
  simpl in H1lock. discriminate.
Qed.

Theorem fixed_weak_update_strong_lock_suspend_satisfies_spec :
  forall inst cme keys mr m,
    wf_mr mr ->
    gamma_mr inst cme mr ->
    (match keys with None => True | Some ks => In m ks end) ->
    gamma_mr inst (cme_lock cme inst m) (api_mr_lock keys mr).
Proof. exact mr_lock_sound. Qed.

Theorem companion_weak_update_strong_lock_suspend_thread :
  ~ (forall cte keys tr t,
       wf_tr tr ->
       gamma_tr cte tr ->
       (match keys with None => True | Some ks => In t ks end) ->
       gamma_tr (cte_suspend cte t) (api_tr_suspend_upstream keys tr)).
Proof.
  intro H.
  set (cte0 := fun (_ : thread_id) => (1%nat, false)).
  set (st_run := mk_tstatus TTrue TFalse MUnique).
  set (tr0 := [(2, st_run); (3, st_run)]).
  assert (Hw : wf_tr tr0) by (unfold wf_tr, sorted_keys, tr0; simpl; split; [lia | exact I]).
  assert (Hg : gamma_tr cte0 tr0).
  { intros t st Hf. apply (am_find_In thread_status t st tr0 Hw) in Hf.
    destruct Hf as [Heq | [Heq | []]]; inversion Heq; subst;
      unfold gamma_tstatus, cte0; simpl; repeat split; try reflexivity; lia. }
  assert (Hin : In 3 [2; 3]) by (right; left; reflexivity).
  pose proof (H cte0 (Some [2; 3]) tr0 3 Hw Hg Hin) as Hpost.
  pose proof (Hpost 2 (ts_on_suspend st_run) eq_refl) as H2susp.
  destruct H2susp as [Hr _]. unfold cte_suspend, cte0 in Hr. simpl in Hr. discriminate.
Qed.

(** ========================================================================= *)
(** Witness 2 (#96): Error/imprecise [mutex_unlock] keeps stale [MLocked]     *)
(** ========================================================================= *)

Theorem refute_unlock_error_keeps_locked :
  ~ (forall inst cme keys mr m,
       wf_mr mr ->
       gamma_mr inst cme mr ->
       (match keys with None => True | Some ks => In m ks end) ->
       gamma_mr inst (cme_unlock cme m) (api_mr_unlock_upstream keys mr)).
Proof.
  intro H.
  set (cme0 := fun m : mutex_id => if Z.eqb m 1 then Some 1 else None).
  set (mr0 := [(1, MLocked)]).
  assert (Hw : wf_mr mr0) by (unfold wf_mr, mr0; simpl; exact I).
  assert (Hg : gamma_mr 1 cme0 mr0).
  { intros m st Hf. apply (am_find_In mutex_status m st mr0 Hw) in Hf.
    destruct Hf as [Heq | []]; inversion Heq; subst.
    unfold gamma_mstatus, cme_held_by, cme0. reflexivity. }
  pose proof (H 1 cme0 None mr0 1 Hw Hg I) as Hpost.
  pose proof (Hpost 1 MLocked eq_refl) as Hstill.
  unfold gamma_mstatus, cme_held_by, cme_unlock in Hstill. simpl in Hstill. discriminate.
Qed.

Theorem fixed_unlock_error_keeps_locked_satisfies_spec :
  forall inst cme keys mr m,
    wf_mr mr ->
    gamma_mr inst cme mr ->
    (match keys with None => True | Some ks => In m ks end) ->
    gamma_mr inst (cme_unlock cme m) (api_mr_unlock keys mr).
Proof. exact mr_unlock_sound. Qed.

(** ========================================================================= *)
(** Witness 3 (#97): Self-replicated threads never interfere with each other  *)
(** ========================================================================= *)

Theorem refute_self_replicated_thread_no_interference :
  ~ (forall cte tr cur_th other_th,
       gamma_tr cte tr ->
       ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
        (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
       api_can_thread_interfere_upstream cur_th other_th tr = true).
Proof.
  intro H.
  set (cte0 := fun (_ : thread_id) => (2%nat, false)).
  pose proof (H cte0 tr_top 2 2 (tr_top_sound cte0) (or_intror (conj eq_refl (le_n 2)))) as Hcan.
  unfold api_can_thread_interfere_upstream in Hcan. simpl in Hcan. discriminate.
Qed.

Theorem fixed_self_replicated_thread_no_interference_satisfies_spec :
  forall cte tr cur_th other_th,
    gamma_tr cte tr ->
    ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
     (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
    api_can_thread_interfere cur_th other_th tr = true.
Proof. exact can_thread_interfere_sound. Qed.

(** ========================================================================= *)
(** Witness 4 (#98): [Interference.is_included] ignores [access] footprint    *)
(** ========================================================================= *)

Theorem refute_interference_is_included_ignores_access :
  ~ (forall cme inst b p v l r,
       wf_interf l -> wf_interf r ->
       api_interf_is_included_upstream l r = true ->
       interf_covers_write cme inst b p v l ->
       interf_covers_write cme inst b p v r).
Proof.
  intro H.
  set (cme0 := fun (_ : mutex_id) => (None : option inst_id)).
  set (z1 := z_inject 1 itv_top).
  set (z12 := z_join (z_inject 1 itv_top) (z_inject 2 itv_top)).
  set (i_new := mk_interf MTop [] (mk_access z_bottom z12)).
  set (i_old := mk_interf MTop [] (mk_access z_bottom z1)).
  assert (Hw_new : wf_interf i_new).
  { split; [exact I | split; [exact I | split; [apply z_bottom_wf | apply z_join_wf; apply z_inject_wf; try lia; apply itv_top_wf]]]. }
  assert (Hw_old : wf_interf i_old).
  { split; [exact I | split; [exact I | split; [apply z_bottom_wf | apply z_inject_wf; [lia | apply itv_top_wf]]]]. }
  assert (Hcov : interf_covers_write cme0 1 2 0 1 i_new).
  { split; [lia | split; [exact I | split; [| intros m Hin; inversion Hin]]].
    simpl. exists itv_top. split; [reflexivity | exact I]. }
  pose proof (H cme0 1 2 0 1 i_new i_old Hw_new Hw_old eq_refl Hcov) as [_ [_ [Hz _]]].
  simpl in Hz. unfold z1, z_inject in Hz. simpl in Hz.
  destruct Hz as [s [Ef _]]. simpl in Ef. discriminate.
Qed.

Theorem fixed_interference_is_included_ignores_access_satisfies_spec :
  forall cme inst b p v l r,
    wf_interf l -> wf_interf r ->
    api_interf_is_included l r = true ->
    interf_covers_write cme inst b p v l ->
    interf_covers_write cme inst b p v r.
Proof. exact interf_is_included_sound. Qed.

(** ========================================================================= *)
(** Witness 5 (#99): Default [-mt-write-races=false] drops write-only globals *)
(** ========================================================================= *)

Theorem refute_write_only_shared_var_dropped :
  ~ (forall a1 a2 b,
       wf_tba a1 -> wf_tba a2 ->
       tba_thread a1 <> tba_thread a2 ->
       In b (tba_writes a1) ->
       (In b (tba_reads a2) \/ In b (tba_writes a2)) ->
       In b (api_compute_shared_bases_upstream false a1 a2)).
Proof.
  intro H.
  set (a1 := mk_tb_access 1 [] [5]).
  set (a2 := mk_tb_access 2 [] [5]).
  assert (H1 : wf_tba a1) by (split; simpl; exact I).
  assert (H2 : wf_tba a2) by (split; simpl; exact I).
  pose proof (H a1 a2 5 H1 H2 (ltac:(simpl; lia)) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Hin.
  simpl in Hin. exact Hin.
Qed.

Theorem fixed_write_only_shared_var_dropped_satisfies_spec :
  forall tr accesses a1 a2 b,
    Forall wf_tba accesses ->
    In a1 accesses -> In a2 accesses ->
    (tba_thread a1 <> tba_thread a2 \/
     mult_is_replicated (ts_mult (tr_status (tba_thread a1) tr)) = true) ->
    In b (tba_writes a1) ->
    (In b (tba_reads a2) \/ In b (tba_writes a2)) ->
    In b (api_compute_shared_bases tr accesses).
Proof. exact compute_shared_bases_complete. Qed.

(** ========================================================================= *)
(** Witness 6 (#100): Escaped stack-local bases filtered by [keep_globals_only]*)
(** ========================================================================= *)

Theorem refute_local_stack_ptr_shared_ignored :
  ~ (forall is_global cur_th other_th inst1 inst2 cte cme st tbl acc mem cm i b p v,
       inst1 <> inst2 ->
       wf_mt_state st -> wf_itbl tbl -> wf_abs_mem mem -> wf_access acc ->
       gamma_tr cte (mt_threads st) ->
       gamma_mr inst1 cme (mt_mutexes st) ->
       gamma_abs_mem cm mem ->
       other_th <> cur_th -> (1 <= fst (cte other_th))%nat ->
       In (other_th, i) (it_entries tbl) ->
       In b (it_shared tbl) ->
       gamma_zone (acc_read acc) b p ->
       interf_covers_write cme inst2 b p v i ->
       gamma_abs_mem (conc_mem_write cm b v)
         (api_inject_after_change_upstream is_global cur_th st tbl acc mem)).
Proof.
  intro H.
  set (is_global := fun (_ : base_id) => false).
  set (cte0 := fun (_ : thread_id) => (1%nat, false)).
  set (cme0 := fun (_ : mutex_id) => (None : option inst_id)).
  set (zb := z_inject 10 itv_top).
  set (acc := mk_access zb z_bottom).
  set (i2 := mk_interf (MMap [(10, ASet [42])]) [] (mk_access z_bottom zb)).
  set (tbl := mk_itbl [(2, i2)] [10]).
  set (mem0 := MMap [(10, ASet [0])]).
  set (cm0 := fun (_ : base_id) => 0).
  assert (Hwf_zb : wf_zone zb) by (apply z_inject_wf; [lia | apply itv_top_wf]).
  assert (Hwf_i2 : wf_interf i2).
  { split; [split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]
          | split; [exact I | split; [apply z_bottom_wf | exact Hwf_zb]]]. }
  assert (Hwf_tbl : wf_itbl tbl) by (split; [constructor; [exact Hwf_i2 | constructor] | exact I]).
  assert (Hwf_m0 : wf_abs_mem mem0) by (split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]).
  assert (Hwf_acc : wf_access acc) by (split; [exact Hwf_zb | apply z_bottom_wf]).
  assert (Hgcm : gamma_abs_mem cm0 mem0).
  { intros b Hb. unfold am_get, mem0, cm0.
    destruct (am_find b [(10, ASet [0])]) as [av |] eqn:Ef; [| exact I].
    apply (am_find_In aval b av [(10, ASet [0])] I) in Ef.
    destruct Ef as [Heq | []]; inversion Heq; subst. left. reflexivity. }
  assert (Hz10 : gamma_zone (acc_read acc) 10 0).
  { simpl. unfold zb, z_inject. simpl. exists itv_top. split; [reflexivity | exact I]. }
  assert (Hcov : interf_covers_write cme0 2 10 0 42 i2).
  { repeat split; [lia | simpl; left; reflexivity | exact Hz10 | intros m Hin; inversion Hin]. }
  pose proof (H is_global 1 2 1 2 cte0 cme0 mt_top tbl acc mem0 cm0 i2 10 0 42
                (ltac:(lia)) mt_top_wf Hwf_tbl Hwf_m0 Hwf_acc
                (tr_top_sound cte0) (mr_top_sound 1 cme0) Hgcm
                (ltac:(lia)) (le_n 1) (or_introl eq_refl) (or_introl eq_refl)
                Hz10 Hcov) as Hres.
  pose proof (Hres 10 (ltac:(lia))) as H10.
  unfold api_inject_after_change_upstream, access_touches_shared, is_global, acc, zb in H10.
  simpl in H10. unfold conc_mem_write in H10. simpl in H10.
  destruct H10 as [H42 | []]; lia.
Qed.

Theorem fixed_local_stack_ptr_shared_ignored_satisfies_spec :
  forall cur_th other_th inst1 inst2 cte cme st tbl acc mem cm i b p v,
    inst1 <> inst2 ->
    wf_mt_state st -> wf_itbl tbl -> wf_abs_mem mem -> wf_access acc ->
    gamma_tr cte (mt_threads st) ->
    gamma_mr inst1 cme (mt_mutexes st) ->
    gamma_abs_mem cm mem ->
    ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
     (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
    In (other_th, i) (it_entries tbl) ->
    In b (it_shared tbl) ->
    (gamma_zone (acc_read acc) b p \/ gamma_zone (acc_write acc) b p) ->
    interf_covers_write cme inst2 b p v i ->
    gamma_abs_mem (conc_mem_write cm b v)
      (api_inject_after_change cur_th st tbl acc mem).
Proof.
  intros cur_th other_th inst1 inst2 cte cme st tbl acc mem cm i b p v
    Hneq Hwst Htbl Hmem [Har Haw] Hgtr Hgmr Hcm Hrun Hin Hsh Hacc Hcov.
  unfold api_inject_after_change, inject_after_change.
  assert (Htouch : access_touches_shared (it_shared tbl) acc = true).
  { unfold access_touches_shared.
    assert (Hzj : gamma_zone (z_join (acc_read acc) (acc_write acc)) b p)
      by (apply z_join_sound; assumption).
    assert (Hwfj : wf_zone (z_join (acc_read acc) (acc_write acc)))
      by (apply z_join_wf; assumption).
    pose proof (z_get_bases_sound _ b p Hwfj Hzj) as Hbm.
    pose proof (z_get_bases_wf _ Hwfj) as Hwbs.
    destruct (z_get_bases (z_join (acc_read acc) (acc_write acc))) as [| ab].
    - destruct (it_shared tbl) as [| sh0 shr]; [inversion Hsh | reflexivity].
    - destruct Hwbs as [Hsab _]. destruct Htbl as [_ Hwsh].
      apply negb_true_iff.
      destruct (zset_disjoint (it_shared tbl) ab) eqn:Ed; [| reflexivity].
      exfalso. pose proof (proj1 (zset_disjoint_spec (it_shared tbl) ab Hwsh Hsab) Ed b Hsh) as Hnin.
      exact (Hnin Hbm). }
  rewrite Htouch.
  eapply inject_sound_for_concurrent_write; eauto.
Qed.

(** ========================================================================= *)
(** Witness 7 (#101): Mutex unlock skips non-Cvalue domain injection          *)
(** ========================================================================= *)

Theorem refute_unlock_missing_domain_interference_injection :
  ~ (forall cur_th other_th inst1 inst2 cte cme st_after tbl mem cm i b p v,
       inst1 <> inst2 ->
       wf_mt_state st_after -> wf_itbl tbl -> wf_abs_mem mem ->
       gamma_tr cte (mt_threads st_after) ->
       gamma_mr inst1 cme (mt_mutexes st_after) ->
       gamma_abs_mem cm mem ->
       other_th <> cur_th -> (1 <= fst (cte other_th))%nat ->
       In (other_th, i) (it_entries tbl) ->
       In b (it_shared tbl) ->
       interf_covers_write cme inst2 b p v i ->
       gamma_abs_mem (conc_mem_write cm b v)
         (api_inject_after_unlock_upstream cur_th st_after tbl mem)).
Proof.
  intro H.
  set (cte0 := fun (_ : thread_id) => (1%nat, false)).
  set (cme0 := fun (_ : mutex_id) => (None : option inst_id)).
  set (zb := z_inject 1 itv_top).
  set (i2 := mk_interf (MMap [(1, ASet [42])]) [] (mk_access z_bottom zb)).
  set (tbl := mk_itbl [(2, i2)] [1]).
  set (mem0 := MMap [(1, ASet [0])]).
  set (cm0 := fun (_ : base_id) => 0).
  assert (Hwf_zb : wf_zone zb) by (apply z_inject_wf; [lia | apply itv_top_wf]).
  assert (Hwf_i2 : wf_interf i2).
  { split; [split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]
          | split; [exact I | split; [apply z_bottom_wf | exact Hwf_zb]]]. }
  assert (Hwf_tbl : wf_itbl tbl) by (split; [constructor; [exact Hwf_i2 | constructor] | exact I]).
  assert (Hwf_m0 : wf_abs_mem mem0) by (split; [exact I | constructor; [split; [simpl; lia | exact I] | constructor]]).
  assert (Hgcm : gamma_abs_mem cm0 mem0).
  { intros b Hb. unfold am_get, mem0, cm0.
    destruct (am_find b [(1, ASet [0])]) as [av |] eqn:Ef; [| exact I].
    apply (am_find_In aval b av [(1, ASet [0])] I) in Ef.
    destruct Ef as [Heq | []]; inversion Heq; subst. left. reflexivity. }
  assert (Hcov : interf_covers_write cme0 2 1 0 42 i2).
  { repeat split; [lia | simpl; left; reflexivity | | intros m Hin; inversion Hin].
    simpl. unfold zb, z_inject. simpl. exists itv_top. split; [reflexivity | exact I]. }
  pose proof (H 1 2 1 2 cte0 cme0 mt_top tbl mem0 cm0 i2 1 0 42
                (ltac:(lia)) mt_top_wf Hwf_tbl Hwf_m0
                (tr_top_sound cte0) (mr_top_sound 1 cme0) Hgcm
                (ltac:(lia)) (le_n 1) (or_introl eq_refl) (or_introl eq_refl) Hcov) as Hres.
  pose proof (Hres 1 (ltac:(lia))) as H1.
  unfold api_inject_after_unlock_upstream, conc_mem_write, am_get, mem0 in H1. simpl in H1.
  destruct H1 as [H42 | []]; lia.
Qed.

Theorem fixed_unlock_missing_domain_interference_injection_satisfies_spec :
  forall cur_th other_th inst1 inst2 cte cme st_after tbl mem cm i b p v,
    inst1 <> inst2 ->
    wf_mt_state st_after -> wf_itbl tbl -> wf_abs_mem mem ->
    gamma_tr cte (mt_threads st_after) ->
    gamma_mr inst1 cme (mt_mutexes st_after) ->
    gamma_abs_mem cm mem ->
    ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
     (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
    In (other_th, i) (it_entries tbl) ->
    In b (it_shared tbl) ->
    interf_covers_write cme inst2 b p v i ->
    gamma_abs_mem (conc_mem_write cm b v)
      (api_inject_after_unlock cur_th st_after tbl mem).
Proof. exact inject_after_unlock_sound. Qed.

(** ========================================================================= *)
(** Witness 8 (#102): CFG context uses [state_after] hiding call-arg races    *)
(** ========================================================================= *)

Theorem refute_cfg_context_state_after_hides_call_arg_race :
  ~ (forall inst1 inst2 cme mr_before mr_after mr_other,
       inst1 <> inst2 ->
       wf_mr mr_before -> wf_mr mr_after -> wf_mr mr_other ->
       gamma_mr inst1 cme mr_before ->
       gamma_mr inst2 cme mr_other ->
       locksets_protect (api_cfg_locks_upstream (mr_locked_mutexes mr_before) (mr_locked_mutexes mr_after))
                        (mr_locked_mutexes mr_other) = true ->
       False).
Proof.
  intro H.
  set (cme0 := fun m : mutex_id => if Z.eqb m 1 then Some 2 else None).
  set (mr_before := [(1, MUnlocked)]).
  set (mr_after := [(1, MLocked)]).
  set (mr_other := [(1, MLocked)]).
  assert (Hwb : wf_mr mr_before) by (simpl; exact I).
  assert (Hwa : wf_mr mr_after) by (simpl; exact I).
  assert (Hwo : wf_mr mr_other) by (simpl; exact I).
  assert (Hgb : gamma_mr 1 cme0 mr_before).
  { intros m st Hf. apply (am_find_In mutex_status m st mr_before Hwb) in Hf.
    destruct Hf as [Heq | []]; inversion Heq; subst; exact I. }
  assert (Hgo : gamma_mr 2 cme0 mr_other).
  { intros m st Hf. apply (am_find_In mutex_status m st mr_other Hwo) in Hf.
    destruct Hf as [Heq | []]; inversion Heq; subst; reflexivity. }
  exact (H 1 2 cme0 mr_before mr_after mr_other (ltac:(lia)) Hwb Hwa Hwo Hgb Hgo eq_refl).
Qed.

Theorem fixed_cfg_context_state_after_hides_call_arg_race_satisfies_spec :
  forall inst1 inst2 cme mr_before mr_after mr_other,
    inst1 <> inst2 ->
    wf_mr mr_before -> wf_mr mr_after -> wf_mr mr_other ->
    gamma_mr inst1 cme mr_before ->
    gamma_mr inst2 cme mr_other ->
    locksets_protect (api_cfg_locks_pre (mr_locked_mutexes mr_before) (mr_locked_mutexes mr_after))
                     (mr_locked_mutexes mr_other) = true ->
    False.
Proof.
  intros inst1 inst2 cme mr_before mr_after mr_other Hneq Hwb _ Hwo Hgb Hgo Hprot.
  exact (protection_implies_no_simultaneous_race inst1 inst2 cme mr_before mr_other Hneq Hwb Hwo Hprot Hgb Hgo).
Qed.

(** ========================================================================= *)
(** Witness 9 (#103): Imprecise thread start silently ignored                 *)
(** ========================================================================= *)

Theorem refute_imprecise_thread_create_start_ignored :
  ~ (forall cte keys tr t,
       wf_tr tr ->
       gamma_tr cte tr ->
       (match keys with None => True | Some ks => In t ks end) ->
       gamma_tr (cte_start cte t) (api_tr_start_upstream keys tr)).
Proof.
  intro H.
  set (cte0 := fun (_ : thread_id) => (0%nat, false)).
  set (tr0 := [(2, ts_default); (3, ts_default)]).
  assert (Hw : wf_tr tr0) by (unfold wf_tr, sorted_keys, tr0; simpl; split; [lia | exact I]).
  assert (Hg : gamma_tr cte0 tr0).
  { intros t st Hf. apply (am_find_In thread_status t st tr0 Hw) in Hf.
    destruct Hf as [Heq | [Heq | []]]; inversion Heq; subst;
      unfold gamma_tstatus, cte0; simpl; repeat split; try reflexivity; lia. }
  pose proof (H cte0 (Some [2; 3]) tr0 2 Hw Hg (or_introl eq_refl)) as Hpost.
  pose proof (Hpost 2 ts_default eq_refl) as [Hr _].
  unfold cte_start, cte0 in Hr. simpl in Hr. discriminate.
Qed.

Theorem fixed_imprecise_thread_create_start_ignored_satisfies_spec :
  forall cte keys tr t,
    wf_tr tr ->
    gamma_tr cte tr ->
    (match keys with None => True | Some ks => In t ks end) ->
    gamma_tr (cte_start cte t) (api_tr_start keys tr).
Proof. exact tr_start_sound. Qed.

(** ========================================================================= *)
(** Design Witness 10: [Mt_register.Mutex.narrow] is not a lower bound        *)
(** ========================================================================= *)

Theorem refute_narrow_overapprox_not_glb :
  ~ (forall mr1 mr2,
       wf_mr mr1 -> wf_mr mr2 ->
       mr_is_included (api_mr_narrow_upstream mr1 mr2) mr1 = true).
Proof.
  intro H.
  set (mr1 := [(1, MLocked)]).
  set (mr2 := [(1, MUnlocked)]).
  pose proof (H mr1 mr2 (ltac:(simpl; exact I)) (ltac:(simpl; exact I))) as Hinc.
  simpl in Hinc. discriminate.
Qed.

Theorem fixed_narrow_overapprox_not_glb_satisfies_spec :
  forall inst cme mr1 mr2,
    wf_mr mr1 -> wf_mr mr2 ->
    gamma_mr inst cme mr1 -> gamma_mr inst cme mr2 ->
    gamma_mr inst cme (api_mr_narrow_upstream mr1 mr2).
Proof.
  intros inst cme mr1 mr2 H1 H2 Hg1 Hg2 m st Hf.
  unfold api_mr_narrow_upstream, mr_narrow, mr_find in Hf.
  rewrite am_find_merge in Hf by assumption.
  destruct (am_find m mr1) as [s1 |] eqn:E1;
  destruct (am_find m mr2) as [s2 |] eqn:E2; try discriminate;
    inversion Hf; subst.
  - apply ms_join_sound_l. exact (Hg1 m s1 E1).
  - exact (Hg1 m st E1).
  - exact (Hg2 m st E2).
Qed.

(** ========================================================================= *)
(** Design Witness 11: [Mt_domain.widen] joins [BuiltinsResults] w/o widening *)
(** ========================================================================= *)

Theorem refute_widen_builtins_results_join :
  ~ (forall cap s1 s2 v l,
       wf_mt_state s1 -> wf_mt_state s2 ->
       am_find v (mt_results (api_mt_widen_upstream cap s1 s2)) = Some (ASet l) ->
       (length l <= cap)%nat).
Proof.
  intro H.
  set (s1 := mk_mt_state tr_top mr_top ATop [(1, ASet [0])]).
  set (s2 := mk_mt_state tr_top mr_top ATop [(1, ASet [1])]).
  assert (Hw1 : wf_mt_state s1) by (split; [exact I | split; [exact I | split; [exact I | split; [exact I | constructor; [exact I | constructor]]]]]).
  assert (Hw2 : wf_mt_state s2) by (split; [exact I | split; [exact I | split; [exact I | split; [exact I | constructor; [exact I | constructor]]]]]).
  pose proof (H 1%nat s1 s2 1 [0; 1] Hw1 Hw2 eq_refl) as Hlen.
  simpl in Hlen. lia.
Qed.

Theorem fixed_widen_builtins_results_join_satisfies_spec :
  forall cap s1 s2 v l,
    wf_mt_state s1 -> wf_mt_state s2 ->
    am_find v (mt_results (api_mt_widen cap s1 s2)) = Some (ASet l) ->
    (length l <= cap)%nat.
Proof.
  intros cap [t1 m1 r1 b1] [t2 m2 r2 b2] v l
    [_ [_ [_ [Hb1s _]]]] [_ [_ [_ [Hb2s _]]]] Hf.
  unfold api_mt_widen, mt_widen, rm_widen in Hf; simpl in Hf.
  rewrite am_find_merge in Hf by assumption.
  destruct (am_find v b1) as [a1 |] eqn:E1;
  destruct (am_find v b2) as [a2 |] eqn:E2; try discriminate.
  inversion Hf as [Heq]. unfold aval_widen in Heq.
  destruct (aval_join a1 a2) as [| ls]; [discriminate |].
  destruct (Nat.leb_spec (length ls) cap); [inversion Heq; subst; lia | discriminate].
Qed.
