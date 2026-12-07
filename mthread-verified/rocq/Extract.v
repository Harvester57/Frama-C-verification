From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From MthreadVerified Require Import
  MthreadTypes LocksetDomain Interferences MthreadFixpoint MthreadApi.
From MthreadVerified Require MthreadCompCertBridge.
From MthreadVerified Require NegativeWitnesses.

(* MthreadTypes.v (54 theorems) *)
Print Assumptions MthreadTypes.zset_disjoint_spec.
Print Assumptions MthreadTypes.zset_disjoint_false_witness.
Print Assumptions MthreadTypes.zset_subset_spec.
Print Assumptions MthreadTypes.zset_disjoint_sym.
Print Assumptions MthreadTypes.tri_leb_spec.
Print Assumptions MthreadTypes.tri_join_comm.
Print Assumptions MthreadTypes.tri_join_assoc.
Print Assumptions MthreadTypes.tri_join_idem.
Print Assumptions MthreadTypes.tri_join_sound_l.
Print Assumptions MthreadTypes.tri_join_sound_r.
Print Assumptions MthreadTypes.tri_le_sound.
Print Assumptions MthreadTypes.tri_maybe_true_sound.
Print Assumptions MthreadTypes.mult_join_comm.
Print Assumptions MthreadTypes.mult_join_assoc.
Print Assumptions MthreadTypes.mult_join_idem.
Print Assumptions MthreadTypes.mult_leb_sound.
Print Assumptions MthreadTypes.ts_leb_refl.
Print Assumptions MthreadTypes.ts_leb_top.
Print Assumptions MthreadTypes.ts_join_comm.
Print Assumptions MthreadTypes.ts_join_sound_l.
Print Assumptions MthreadTypes.ts_join_sound_r.
Print Assumptions MthreadTypes.ts_leb_sound.
Print Assumptions MthreadTypes.ms_leb_refl.
Print Assumptions MthreadTypes.ms_join_comm.
Print Assumptions MthreadTypes.ms_join_assoc.
Print Assumptions MthreadTypes.ms_join_idem.
Print Assumptions MthreadTypes.ms_join_sound_l.
Print Assumptions MthreadTypes.ms_join_sound_r.
Print Assumptions MthreadTypes.ms_leb_sound.
Print Assumptions MthreadTypes.aval_join_wf.
Print Assumptions MthreadTypes.aval_widen_wf.
Print Assumptions MthreadTypes.aval_join_sound_l.
Print Assumptions MthreadTypes.aval_join_sound_r.
Print Assumptions MthreadTypes.aval_widen_sound_l.
Print Assumptions MthreadTypes.aval_widen_sound_r.
Print Assumptions MthreadTypes.aval_is_included_sound.
Print Assumptions MthreadTypes.aval_is_included_refl.
Print Assumptions MthreadTypes.am_join_wf.
Print Assumptions MthreadTypes.am_widen_wf.
Print Assumptions MthreadTypes.am_overwrite_bases_wf.
Print Assumptions MthreadTypes.am_join_get_sound_l.
Print Assumptions MthreadTypes.am_join_get_sound_r.
Print Assumptions MthreadTypes.am_join_sound_l.
Print Assumptions MthreadTypes.am_join_sound_r.
Print Assumptions MthreadTypes.am_widen_sound_l.
Print Assumptions MthreadTypes.am_widen_sound_r.
Print Assumptions MthreadTypes.am_is_included_sound.
Print Assumptions MthreadTypes.am_overwrite_bases_get.
Print Assumptions MthreadTypes.am_set_wf.
Print Assumptions MthreadTypes.am_set_sound.
Print Assumptions MthreadTypes.access_bottom_wf.
Print Assumptions MthreadTypes.access_join_wf.
Print Assumptions MthreadTypes.access_write_bases_wf.
Print Assumptions MthreadTypes.access_write_bases_in.
(* LocksetDomain.v (35 theorems) *)
Print Assumptions LocksetDomain.tr_top_wf.
Print Assumptions LocksetDomain.tr_top_sound.
Print Assumptions LocksetDomain.tr_join_wf.
Print Assumptions LocksetDomain.tr_narrow_wf.
Print Assumptions LocksetDomain.tr_join_sound_l.
Print Assumptions LocksetDomain.tr_join_sound_r.
Print Assumptions LocksetDomain.tr_is_included_sound.
Print Assumptions LocksetDomain.tr_is_included_refl.
Print Assumptions LocksetDomain.tr_is_included_top.
Print Assumptions LocksetDomain.tr_update_wf.
Print Assumptions LocksetDomain.tr_start_sound.
Print Assumptions LocksetDomain.tr_suspend_sound.
Print Assumptions LocksetDomain.tr_cancel_sound.
Print Assumptions LocksetDomain.mr_top_wf.
Print Assumptions LocksetDomain.mr_top_sound.
Print Assumptions LocksetDomain.mr_join_wf.
Print Assumptions LocksetDomain.mr_locked_mutexes_wf.
Print Assumptions LocksetDomain.mr_locked_mutexes_in.
Print Assumptions LocksetDomain.mr_join_sound_l.
Print Assumptions LocksetDomain.mr_join_sound_r.
Print Assumptions LocksetDomain.mr_is_included_sound.
Print Assumptions LocksetDomain.mr_update_wf.
Print Assumptions LocksetDomain.mr_lock_sound.
Print Assumptions LocksetDomain.mr_unlock_sound.
Print Assumptions LocksetDomain.lockset_mutual_exclusion.
Print Assumptions LocksetDomain.protection_implies_no_simultaneous_race.
Print Assumptions LocksetDomain.mt_top_wf.
Print Assumptions LocksetDomain.mt_top_sound.
Print Assumptions LocksetDomain.mt_join_wf.
Print Assumptions LocksetDomain.mt_widen_wf.
Print Assumptions LocksetDomain.mt_join_sound_l.
Print Assumptions LocksetDomain.mt_join_sound_r.
Print Assumptions LocksetDomain.mt_widen_sound_l.
Print Assumptions LocksetDomain.mt_widen_sound_r.
Print Assumptions LocksetDomain.mt_is_included_sound.
(* Interferences.v (17 theorems) *)
Print Assumptions Interferences.interf_join_wf.
Print Assumptions Interferences.interf_widen_wf.
Print Assumptions Interferences.interf_is_included_sound.
Print Assumptions Interferences.interf_join_covers_l.
Print Assumptions Interferences.interf_join_covers_r.
Print Assumptions Interferences.interf_widen_covers_l.
Print Assumptions Interferences.interf_widen_covers_r.
Print Assumptions Interferences.by_pos_add_and_widen_wf.
Print Assumptions Interferences.by_pos_add_and_widen_covers_new.
Print Assumptions Interferences.can_thread_interfere_sound.
Print Assumptions Interferences.applicable_captures_concurrent_write.
Print Assumptions Interferences.inject_interferences_wf.
Print Assumptions Interferences.inject_preserves_current_mem.
Print Assumptions Interferences.inject_sound_for_concurrent_write.
Print Assumptions Interferences.inject_after_unlock_sound.
Print Assumptions Interferences.compute_shared_bases_wf.
Print Assumptions Interferences.compute_shared_bases_complete.
(* MthreadFixpoint.v (8 theorems) *)
Print Assumptions MthreadFixpoint.conc_step_preserves_distinct.
Print Assumptions MthreadFixpoint.mthread_step_sound.
Print Assumptions MthreadFixpoint.mthread_fixpoint_sound.
Print Assumptions MthreadFixpoint.mt_write_summary_widen_wf.
Print Assumptions MthreadFixpoint.mt_write_summary_widen_sound_old.
Print Assumptions MthreadFixpoint.mt_write_summary_widen_sound_new.
Print Assumptions MthreadFixpoint.fixpoint_inject_iter_wf.
Print Assumptions MthreadFixpoint.fixpoint_inject_iter_preserves.
(* MthreadApi.v (9 theorems) *)
Print Assumptions MthreadApi.api_lockset_mutual_exclusion.
Print Assumptions MthreadApi.api_mr_lock_sound.
Print Assumptions MthreadApi.api_mr_unlock_sound.
Print Assumptions MthreadApi.api_tr_start_sound.
Print Assumptions MthreadApi.api_tr_suspend_sound.
Print Assumptions MthreadApi.api_inject_sound.
Print Assumptions MthreadApi.api_interf_is_included_sound.
Print Assumptions MthreadApi.api_compute_shared_bases_complete.
Print Assumptions MthreadApi.api_mthread_fixpoint_sound.
(* MthreadCompCertBridge.v (18 theorems) *)
Print Assumptions MthreadCompCertBridge.bridge_clight_load_sound.
Print Assumptions MthreadCompCertBridge.bridge_clight_mem_join_l.
Print Assumptions MthreadCompCertBridge.bridge_clight_mem_join_r.
Print Assumptions MthreadCompCertBridge.bridge_clight_mem_is_included.
Print Assumptions MthreadCompCertBridge.bridge_clight_mem_store_sound.
Print Assumptions MthreadCompCertBridge.bridge_clight_assign_loc_sound.
Print Assumptions MthreadCompCertBridge.bridge_clight_store_interference_sound.
Print Assumptions MthreadCompCertBridge.bridge_clight_unlock_injection_sound.
Print Assumptions MthreadCompCertBridge.bridge_clight_mutual_exclusion.
Print Assumptions MthreadCompCertBridge.bridge_stmt_sskip.
Print Assumptions MthreadCompCertBridge.bridge_stmt_sset.
Print Assumptions MthreadCompCertBridge.bridge_stmt_sassign_writer.
Print Assumptions MthreadCompCertBridge.bridge_stmt_sassign_concurrent_reader.
Print Assumptions MthreadCompCertBridge.bridge_clight_mt_step_sound.
Print Assumptions MthreadCompCertBridge.bridge_clight_interleaving_sound.
Print Assumptions MthreadCompCertBridge.bridge_example1_mutex_protected_no_interf.
Print Assumptions MthreadCompCertBridge.bridge_example2_unprotected_race_captured.
Print Assumptions MthreadCompCertBridge.bridge_example3_replicated_workers_compcert.
(* NegativeWitnesses.v (23 theorems) *)
Print Assumptions NegativeWitnesses.refute_weak_update_strong_lock_suspend.
Print Assumptions NegativeWitnesses.fixed_weak_update_strong_lock_suspend_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_weak_update_strong_lock_suspend_thread.
Print Assumptions NegativeWitnesses.refute_unlock_error_keeps_locked.
Print Assumptions NegativeWitnesses.fixed_unlock_error_keeps_locked_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_self_replicated_thread_no_interference.
Print Assumptions NegativeWitnesses.fixed_self_replicated_thread_no_interference_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_interference_is_included_ignores_access.
Print Assumptions NegativeWitnesses.fixed_interference_is_included_ignores_access_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_write_only_shared_var_dropped.
Print Assumptions NegativeWitnesses.fixed_write_only_shared_var_dropped_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_local_stack_ptr_shared_ignored.
Print Assumptions NegativeWitnesses.fixed_local_stack_ptr_shared_ignored_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_unlock_missing_domain_interference_injection.
Print Assumptions NegativeWitnesses.fixed_unlock_missing_domain_interference_injection_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_cfg_context_state_after_hides_call_arg_race.
Print Assumptions NegativeWitnesses.fixed_cfg_context_state_after_hides_call_arg_race_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_imprecise_thread_create_start_ignored.
Print Assumptions NegativeWitnesses.fixed_imprecise_thread_create_start_ignored_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_narrow_overapprox_not_glb.
Print Assumptions NegativeWitnesses.fixed_narrow_overapprox_not_glb_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_widen_builtins_results_join.
Print Assumptions NegativeWitnesses.fixed_widen_builtins_results_join_satisfies_spec.

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim.

Extract Inductive positive => "Zarith_shim.z"
  [ "Zarith_shim.z_2p1"
    "Zarith_shim.z_2p"
    "Zarith_shim.z_one" ]
  "Zarith_shim.z_pos_case".

Extract Inductive Z => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" "Zarith_shim.z_opp" ]
  "Zarith_shim.z_case".

Extract Inductive N => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" ]
  "Zarith_shim.z_n_case".

Extract Inductive nat => "int"
  [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n = 0 then fO () else fS (n - 1))".

Extract Inductive comparison => "int"
  [ "0" "(-1)" "1" ]
  "(fun fEq fLt fGt c -> if c = 0 then fEq () else if c < 0 then fLt () else fGt ())".

Extract Inlined Constant Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Z.abs => "Zarith_shim.z_abs".
Extract Inlined Constant Z.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Z.pred => "Zarith_shim.z_pred".
Extract Inlined Constant Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Z.geb => "Zarith_shim.z_geb".
Extract Inlined Constant Z.gtb => "Zarith_shim.z_gtb".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo => "Zarith_shim.z_fmod".
Extract Inlined Constant Z.quot => "Zarith_shim.z_quot".
Extract Inlined Constant Z.rem => "Zarith_shim.z_rem".
Extract Inlined Constant Z.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant Z.lcm => "Zarith_shim.z_lcm".
Extract Inlined Constant Z.pow => "Zarith_shim.z_pow".
Extract Inlined Constant Z.land => "Zarith_shim.z_land".
Extract Inlined Constant Z.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Z.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Z.lnot => "Zarith_shim.z_lnot".
Extract Inlined Constant Z.log2 => "Zarith_shim.z_log2".
Extract Inlined Constant Z.shiftr => "Zarith_shim.z_shiftr".
Extract Inlined Constant Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.gcdn => "(fun _ a b -> Zarith_shim.z_gcd a b)".
Extract Inlined Constant BinPos.Pos.size => "(fun _ -> Zarith_shim.z_zero)".
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2_up => "(fun a -> Zarith_shim.z_shiftr (Zarith_shim.z_succ a) Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Nsucc_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Ndouble => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.iter => "(fun _ x _ -> x)".
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.NatDef.N.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".

Extraction "mthread_core_rocq.ml"
  MthreadApi.api_zset_empty
  MthreadApi.api_zset_singleton
  MthreadApi.api_zset_add
  MthreadApi.api_zset_remove
  MthreadApi.api_zset_union
  MthreadApi.api_zset_inter
  MthreadApi.api_zset_memb
  MthreadApi.api_zset_disjoint
  MthreadApi.api_zset_subset
  MthreadApi.api_zset_eqb
  MthreadApi.api_tri_true
  MthreadApi.api_tri_false
  MthreadApi.api_tri_unknown
  MthreadApi.api_tri_eqb
  MthreadApi.api_tri_leb
  MthreadApi.api_tri_join
  MthreadApi.api_tri_maybe_true
  MthreadApi.api_tri_maybe_false
  MthreadApi.api_mult_unique
  MthreadApi.api_mult_replicated
  MthreadApi.api_mult_join
  MthreadApi.api_mult_is_replicated
  MthreadApi.api_ts_default
  MthreadApi.api_ts_top
  MthreadApi.api_ts_make
  MthreadApi.api_ts_join
  MthreadApi.api_ts_leb
  MthreadApi.api_ms_locked
  MthreadApi.api_ms_unlocked
  MthreadApi.api_ms_join
  MthreadApi.api_ms_leb
  MthreadApi.api_aval_top
  MthreadApi.api_aval_bot
  MthreadApi.api_aval_singleton
  MthreadApi.api_aval_join
  MthreadApi.api_aval_widen
  MthreadApi.api_aval_is_included
  MthreadApi.api_mem_top
  MthreadApi.api_mem_empty
  MthreadApi.api_mem_get
  MthreadApi.api_mem_set
  MthreadApi.api_mem_join
  MthreadApi.api_mem_widen
  MthreadApi.api_mem_is_included
  MthreadApi.api_mem_overwrite
  MthreadApi.api_mem_project
  MthreadApi.api_zone_bottom
  MthreadApi.api_zone_top
  MthreadApi.api_zone_base
  MthreadApi.api_zone_join
  MthreadApi.api_zone_is_included
  MthreadApi.api_access_bottom
  MthreadApi.api_access_make
  MthreadApi.api_access_join
  MthreadApi.api_access_write_bases
  MthreadApi.api_tr_top
  MthreadApi.api_tr_register
  MthreadApi.api_tr_start
  MthreadApi.api_tr_suspend
  MthreadApi.api_tr_cancel
  MthreadApi.api_tr_join
  MthreadApi.api_tr_is_included
  MthreadApi.api_tr_status
  MthreadApi.api_mr_top
  MthreadApi.api_mr_register
  MthreadApi.api_mr_lock
  MthreadApi.api_mr_unlock
  MthreadApi.api_mr_join
  MthreadApi.api_mr_is_included
  MthreadApi.api_mr_locked
  MthreadApi.api_mt_top
  MthreadApi.api_mt_default
  MthreadApi.api_mt_empty
  MthreadApi.api_mt_make
  MthreadApi.api_mt_join
  MthreadApi.api_mt_widen
  MthreadApi.api_mt_narrow
  MthreadApi.api_mt_is_included
  MthreadApi.api_mt_locked
  MthreadApi.api_mt_filter_memexec
  MthreadApi.api_mt_reuse_memexec
  MthreadApi.api_locksets_protect
  MthreadApi.api_cfg_locks_pre
  MthreadApi.api_interf_make
  MthreadApi.api_interf_is_included
  MthreadApi.api_interf_join
  MthreadApi.api_interf_widen
  MthreadApi.api_by_pos_add_and_widen
  MthreadApi.api_itbl_make
  MthreadApi.api_can_thread_interfere
  MthreadApi.api_applicable
  MthreadApi.api_inject
  MthreadApi.api_inject_after_change
  MthreadApi.api_inject_after_unlock
  MthreadApi.api_tba_make
  MthreadApi.api_compute_shared_bases
  MthreadApi.api_write_summary_widen
  MthreadApi.api_fixpoint_inject_iter
  MthreadApi.api_mr_lock_upstream
  MthreadApi.api_tr_suspend_upstream
  MthreadApi.api_mr_unlock_upstream
  MthreadApi.api_can_thread_interfere_upstream
  MthreadApi.api_interf_is_included_upstream
  MthreadApi.api_by_pos_add_upstream
  MthreadApi.api_compute_shared_bases_upstream
  MthreadApi.api_inject_after_change_upstream
  MthreadApi.api_inject_after_unlock_upstream
  MthreadApi.api_cfg_locks_upstream
  MthreadApi.api_tr_start_upstream
  MthreadApi.api_mr_narrow_upstream
  MthreadApi.api_mt_widen_upstream.
