(** * NegativeWitnesses: Refutations of the 28 Live Frama-C E-ACSL Defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model violates the
      specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified model satisfies it.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=contract_partial_count class=bug lines=e_acsl_contract.c:103-114,code_generator/contract.ml:454-482 diff=bug_contract_partial_count
    WITNESS stem=at_pred_struct_eq class=bug lines=analyses/labels.ml:51-52,306-307,libraries/analyses_datatype.ml:58-67 diff=bug_at_pred_struct_eq
    WITNESS stem=at_multivar_transpose class=bug lines=analyses/labels.ml:451-458,code_generator/quantif.ml:90-99 diff=bug_at_multivar_transpose
    WITNESS stem=at_gmp_memo_stale class=bug lines=code_generator/translate_ats.ml:268-280,code_generator/env.ml:217-235 diff=bug_at_gmp_memo_stale
    WITNESS stem=continue_switch_leak class=bug lines=analyses/exit_points.ml:138-152 diff=bug_continue_switch_leak
    WITNESS stem=call_full_init_before class=bug lines=code_generator/injector.ml:209-216 diff=bug_call_full_init_before
    WITNESS stem=logic_fn_memo_ival class=bug lines=code_generator/logic_functions.ml:306-344,422-434 diff=bug_logic_fn_memo_ival
    WITNESS stem=inductive_div_invert class=bug lines=analyses/inductive.ml:278-299 diff=bug_inductive_div_invert
    WITNESS stem=inductive_hyp_order class=bug lines=analyses/inductive.ml:508-517,553-556 diff=bug_inductive_hyp_order
    WITNESS stem=logic_norm_skip_fun class=bug lines=analyses/logic_normalizer.ml:292-326,code_generator/translate_terms.ml:815 diff=bug_logic_norm_skip_fun
    WITNESS stem=logic_array_gmp_only class=bug lines=code_generator/logic_array.ml:178-186,analyses/typing.ml:53-54,80-81 diff=bug_logic_array_gmp_only
    WITNESS stem=interlang_strip_coerce class=bug lines=interlang/interlang.ml:68-71,284-309 diff=bug_interlang_strip_coerce
    WITNESS stem=mtracking_rec_memo class=bug lines=analyses/memory_tracking.ml:767-790 diff=bug_mtracking_rec_memo
    WITNESS stem=mtracking_main_contract class=bug lines=analyses/memory_tracking.ml:539,project_initializer/prepare_ast.ml:679-691 diff=bug_mtracking_main_contract
    WITNESS stem=global_const_mark_ro class=bug lines=code_generator/global_observer.ml:121-137 diff=bug_global_const_mark_ro
    WITNESS stem=rte_array_cmp_skip class=bug lines=analyses/rte_analysis.ml:545-559,834-839 diff=bug_rte_array_cmp_skip
    WITNESS stem=temporal_one_past_end class=bug lines=code_generator/temporal.ml:135-139 diff=bug_temporal_one_past_end
    WITNESS stem=temporal_lifo_vla class=bug lines=code_generator/env.ml:397,515,code_generator/injector.ml:135-136 diff=bug_temporal_lifo_vla
    WITNESS stem=temporal_fp_launder class=bug lines=code_generator/temporal.ml:325,336,libraries/functions.ml:16-23 diff=bug_temporal_fp_launder
    WITNESS stem=freeable_safeloc class=bug lines=e_acsl_segment_observation_model.c:128-136,e_acsl_segment_tracking.c:883-889 diff=bug_freeable_safeloc
    WITNESS stem=patricia_lookup_uninit class=bug lines=e_acsl_patricia_trie.c:423-464 diff=bug_patricia_lookup_uninit
    WITNESS stem=bittree_init_no_bounds class=bug lines=e_acsl_bittree_observation_model.c:176-202 diff=bug_bittree_init_no_bounds
    WITNESS stem=bittree_safeloc_missing class=bug lines=e_acsl_bittree_observation_model.c:581-593 diff=bug_bittree_safeloc_missing
    WITNESS stem=object_pointer_spec class=bug lines=e_acsl_observation_model.c:103-107 diff=bug_object_pointer_spec
    WITNESS stem=libc_memcpy_init class=bug lines=code_generator/libc.ml:343-347,e_acsl_string.c:226,248 diff=bug_libc_memcpy_init
    WITNESS stem=libc_strncat_non_nul class=bug lines=code_generator/libc.ml:283-301,427-428 diff=bug_libc_strncat_non_nul
    WITNESS stem=stdio_zero_flag_argno class=bug lines=e_acsl_stdio.c:283-304 diff=bug_stdio_zero_flag_argno
    WITNESS stem=string_memcmp_overlap class=bug lines=e_acsl_string.c:237-242 diff=bug_string_memcmp_overlap

    Zero custom axioms, zero admitted proofs. Every theorem is closed under
    the global context. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
From EacslExtVerified Require Import
  EacslExtContract EacslExtLogic EacslExtTracking EacslExtBittree.

Import ListNotations.
Open Scope Z_scope.

(* 1. #254: contract_partial_count *)
Definition contract_count_spec (cnt : contract_assumes -> list nat -> Z) : Prop :=
  forall bs clause, cnt bs clause = Z.min 2 (exact_active_count bs clause).

Theorem refute_buggy_contract_partial_count :
  ~ contract_count_spec partial_count_behaviors_upstream.
Proof.
  intros H. specialize (H [true; true; false; false] [2%nat; 1%nat; 0%nat]).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_contract_partial_count_satisfies_spec :
  contract_count_spec partial_count_behaviors.
Proof. intros bs clause. apply partial_count_sound. Qed.

(* 2. #255: at_pred_struct_eq *)
Definition at_lookup_spec (ev : list at_entry -> nat -> nat -> bool -> bool) : Prop :=
  forall tbl occ syn pre post,
    NoDup (map at_occ tbl) ->
    In (mk_at_entry occ syn pre) tbl ->
    ev tbl occ syn post = pre.

Theorem refute_buggy_at_pred_struct_eq : ~ at_lookup_spec at_eval_upstream.
Proof.
  intros H.
  set (tbl := [mk_at_entry 0%nat 7%nat true; mk_at_entry 1%nat 7%nat false]).
  specialize (H tbl 0%nat 7%nat true false).
  assert (Hnd : NoDup (map at_occ tbl)).
  { simpl. constructor; [intros [Hc | Hc]; [discriminate | contradiction] | constructor; [intros [] | constructor]]. }
  specialize (H Hnd (or_introl eq_refl)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_at_pred_struct_eq_satisfies_spec : at_lookup_spec at_eval_verified.
Proof. intros tbl occ syn pre post Hnd Hin. apply at_eval_verified_exact; assumption. Qed.

(* 3. #256: at_multivar_transpose *)
Definition at_multivar_spec (w r : Z -> Z -> Z -> Z -> Z) : Prop :=
  forall m n i j, 0 <= i < m -> 0 <= j < n -> w m n i j = r m n i j.

Theorem refute_buggy_at_multivar_transpose :
  ~ at_multivar_spec at_flat_write_upstream at_flat_index.
Proof.
  intros H. specialize (H 2 3 0 1 ltac:(lia) ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_at_multivar_transpose_satisfies_spec :
  at_multivar_spec at_flat_index at_flat_index.
Proof. intros m n i j _ _. reflexivity. Qed.

(* 4. #257: at_gmp_memo_stale *)
Definition at_gmp_old_spec (f : list (nat * Z) -> list Z) : Prop :=
  forall steps, f steps = map snd steps.

Theorem refute_buggy_at_gmp_memo_stale : ~ at_gmp_old_spec gmp_old_upstream.
Proof.
  intros H. specialize (H [(1%nat, 0); (1%nat, 1)]).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_at_gmp_memo_stale_satisfies_spec : at_gmp_old_spec gmp_old_verified.
Proof. intros steps. reflexivity. Qed.

(* 5. #258: continue_switch_leak *)
Definition continue_cleanup_spec (f : list ctrl_frame -> list nat) : Prop :=
  forall sw_ls loop_ls rest v,
    In v loop_ls -> In v (f (FSwitch sw_ls :: FLoop loop_ls :: rest)).

Theorem refute_buggy_continue_switch_leak :
  ~ continue_cleanup_spec continue_delete_vars_upstream.
Proof.
  intros H. specialize (H [] [42%nat] [] 42%nat (or_introl eq_refl)).
  simpl in H. contradiction.
Qed.

Theorem fixed_continue_switch_leak_satisfies_spec :
  continue_cleanup_spec continue_delete_vars.
Proof. intros sw_ls loop_ls rest v Hin. apply continue_deletes_loop_locals, Hin. Qed.

(* 6. #259: call_full_init_before *)
Definition call_init_spec (f : bool -> bool * bool) : Prop :=
  forall lv_init, fst (f lv_init) = lv_init /\ snd (f lv_init) = true.

Theorem refute_buggy_call_full_init_before : ~ call_init_spec call_init_upstream.
Proof.
  intros H. destruct (H false) as [H1 _]. vm_compute in H1. discriminate.
Qed.

Theorem fixed_call_full_init_before_satisfies_spec : call_init_spec call_init_verified.
Proof. intros lv_init. apply call_init_verified_sound. Qed.

(* 7. #260: logic_fn_memo_ival *)
Definition logic_fn_memo_spec
    (f : c_arith_ty -> Z -> Z -> c_arith_ty -> Z -> Z -> Z -> c_arith_ty) : Prop :=
  forall t1 lo1 hi1 t2 lo2 hi2 x k bound,
    lo2 <= x <= hi2 ->
    eval_pred_add_lt (f t1 lo1 hi1 t2 lo2 hi2 k) x k bound = spec_pred_add_lt x k bound.

Theorem refute_buggy_logic_fn_memo_ival :
  ~ logic_fn_memo_spec logic_fn_body_ty_upstream.
Proof.
  intros H.
  specialize (H TyU32 2147483648 2147483648 TyU32 0 4294967295 4294967295 10 100 ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_fn_memo_ival_satisfies_spec :
  logic_fn_memo_spec logic_fn_body_ty_verified.
Proof. intros t1 lo1 hi1 t2 lo2 hi2 x k bound Hx. apply logic_fn_memo_verified_sound, Hx. Qed.

(* 8. #261: inductive_div_invert *)
Theorem refute_buggy_inductive_div_invert :
  ~ complete_inversion_sound mode_invert_complete_upstream.
Proof.
  intros H.
  specialize (H InvDiv 1 2 2 ltac:(lia) eq_refl 3 eq_refl).
  lia.
Qed.

Theorem fixed_inductive_div_invert_satisfies_spec :
  complete_inversion_sound mode_invert_complete_verified.
Proof. exact mode_invert_complete_verified_sound. Qed.

(* 9. #262: inductive_hyp_order *)
Definition inductive_ctor_spec (ev : Z -> Z -> eval_res) : Prop :=
  forall x tag, tag <> 1 -> ev x tag = RFalse.

Theorem refute_buggy_inductive_hyp_order : ~ inductive_ctor_spec eval_ctor_upstream.
Proof.
  intros H. specialize (H 0 2 ltac:(lia)). vm_compute in H. discriminate.
Qed.

Theorem fixed_inductive_hyp_order_satisfies_spec :
  inductive_ctor_spec eval_ctor_verified.
Proof. intros x tag Hne. apply eval_ctor_verified_nonmatching_tag_safe, Hne. Qed.

(* 10. #263: logic_norm_skip_fun *)
Definition logic_norm_spec (norm : logic_prog -> logic_prog) : Prop :=
  forall p, prog_has_numof (norm p) = false.

Theorem refute_buggy_logic_norm_skip_fun : ~ logic_norm_spec normalize_prog_upstream.
Proof.
  intros H.
  specialize (H (mk_logic_prog [(0%nat, LTNumof 0 2)] [LTCall 0%nat])).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_norm_skip_fun_satisfies_spec :
  logic_norm_spec normalize_prog_verified.
Proof. intros p. apply normalize_prog_verified_eliminates_numof. Qed.

(* 11. #264: logic_array_gmp_only *)
Definition array_cmp_spec (plan : bool -> c_arith_ty -> c_arith_ty -> array_cmp_plan) : Prop :=
  forall gmp_only t1 t2, array_cmp_type_safe (plan gmp_only t1 t2) = true.

Theorem refute_buggy_logic_array_gmp_only : ~ array_cmp_spec array_cmp_plan_upstream.
Proof.
  intros H. specialize (H true TyI32 TyI32). vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_array_gmp_only_satisfies_spec :
  array_cmp_spec array_cmp_plan_verified.
Proof. intros g t1 t2. apply array_cmp_plan_verified_safe. Qed.

(* 12. #265: interlang_strip_coerce *)
Definition interlang_opt_spec (opt : il_exp -> il_exp) : Prop :=
  forall c e1 e2 rhs,
    il_typeof e1 = il_typeof e2 ->
    il_eval_eq (opt (ILIf (ILConst TyI32 c) e1 e2)) rhs =
    il_eval_eq (ILIf (ILConst TyI32 c) e1 e2) rhs.

Theorem refute_buggy_interlang_strip_coerce : ~ interlang_opt_spec il_opt_upstream.
Proof.
  intros H.
  specialize (H 1 (ILCoerce TyI64 (ILVar TyI32 (-1)))
                  (ILConst TyI64 3000000000)
                  (ILVar TyU32 4294967295) eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_interlang_strip_coerce_satisfies_spec :
  interlang_opt_spec il_opt_verified.
Proof. intros c e1 e2 rhs Heq. apply il_opt_verified_preserves_eq, Heq. Qed.

(* 13. #266: mtracking_rec_memo *)
Definition mtrack_rec_spec (f : nat -> bool) : Prop :=
  f 0%nat = true /\ f 1%nat = true /\ f 2%nat = true.

Theorem refute_buggy_mtracking_rec_memo : ~ mtrack_rec_spec mtrack_rec_upstream.
Proof.
  intros [_ [_ H2]]. vm_compute in H2. discriminate.
Qed.

Theorem fixed_mtracking_rec_memo_satisfies_spec : mtrack_rec_spec mtrack_rec_verified.
Proof. exact mtrack_rec_verified_tracks_all_three. Qed.

(* 14. #267: mtracking_main_contract *)
Definition mtrack_main_spec (f : bool -> bool -> bool) : Prop :=
  forall has_contract is_gen, f has_contract is_gen = has_contract.

Theorem refute_buggy_mtracking_main_contract :
  ~ mtrack_main_spec mtrack_seed_contract_upstream.
Proof.
  intros H. specialize (H true false). vm_compute in H. discriminate.
Qed.

Theorem fixed_mtracking_main_contract_satisfies_spec :
  mtrack_main_spec mtrack_seed_contract_verified.
Proof. intros hc ig. apply mtrack_seed_contract_verified_sound. Qed.

(* 15. #268: global_const_mark_ro *)
Definition global_mark_ro_spec (f : Z -> Z -> Z) : Prop :=
  forall addr val, f addr val = addr.

Theorem refute_buggy_global_const_mark_ro :
  ~ global_mark_ro_spec global_mark_ro_upstream.
Proof.
  intros H. specialize (H 4096 42). vm_compute in H. discriminate.
Qed.

Theorem fixed_global_const_mark_ro_satisfies_spec :
  global_mark_ro_spec global_mark_ro_verified.
Proof. intros addr val. apply global_mark_ro_verified_is_addr. Qed.

(* 16. #269: rte_array_cmp_skip *)
Definition rte_array_cmp_spec (f : Z -> rte_outcome) : Prop :=
  forall d, f d <> RteRawUb.

Theorem refute_buggy_rte_array_cmp_skip :
  ~ rte_array_cmp_spec rte_array_cmp_upstream.
Proof.
  intros H. specialize (H 0). apply H. reflexivity.
Qed.

Theorem fixed_rte_array_cmp_skip_satisfies_spec :
  rte_array_cmp_spec rte_array_cmp_verified.
Proof. intros d. apply rte_array_cmp_verified_no_ub. Qed.

(* 17. #270: temporal_one_past_end *)
Definition temporal_end_spec (assign_end : tstate -> Z -> Z -> Z) : Prop :=
  forall st base sz,
    0 <= ts_clock st ->
    0 < sz ->
    let '(st1, _) := tstate_alloc st base sz in
    temporal_valid st1 (base + sz - 1) (assign_end st1 base (base + sz)) = true.

Theorem refute_buggy_temporal_one_past_end :
  ~ temporal_end_spec temporal_assign_end_upstream.
Proof.
  intros H. specialize (H (mk_tstate 2 []) 4096 16 ltac:(simpl; lia) ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_temporal_one_past_end_satisfies_spec :
  temporal_end_spec temporal_assign_end_verified.
Proof. intros st base sz Hc Hs. apply temporal_one_past_end_valid; assumption. Qed.

(* 18. #271: temporal_lifo_vla *)
Definition temporal_vla_spec (f : tstate -> Z -> Z -> bool) : Prop :=
  forall st base sz, 0 <= ts_clock st -> 0 < sz -> f st base sz = true.

Theorem refute_buggy_temporal_lifo_vla :
  ~ temporal_vla_spec temporal_vla_init_upstream.
Proof.
  intros H. specialize (H (mk_tstate 2 []) 4096 16 ltac:(simpl; lia) ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_temporal_lifo_vla_satisfies_spec :
  temporal_vla_spec temporal_vla_init_verified.
Proof. intros st base sz Hc Hs. apply temporal_vla_init_verified_sound; assumption. Qed.

(* 19. #272: temporal_fp_launder *)
Definition temporal_fp_spec (f : tstate -> Z -> Z -> Z) : Prop :=
  forall st base sz,
    0 <= ts_clock st ->
    0 < sz ->
    let '(st1, ts1) := tstate_alloc st base sz in
    let st2 := tstate_free st1 base in
    let '(st3, _) := tstate_alloc st2 base sz in
    temporal_valid st3 base (f st3 base ts1) = false.

Theorem refute_buggy_temporal_fp_launder :
  ~ temporal_fp_spec temporal_fp_call_upstream.
Proof.
  intros H. specialize (H (mk_tstate 2 []) 8192 4 ltac:(simpl; lia) ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_temporal_fp_launder_satisfies_spec :
  temporal_fp_spec temporal_fp_call_verified.
Proof. intros st base sz Hc Hs. apply temporal_fp_call_verified_preserves_dangling; assumption. Qed.

(* 20. #273: freeable_safeloc *)
Definition freeable_safeloc_spec (f : bt_state -> Z -> bool) : Prop :=
  forall a, a <> 0 -> f (bt_memory_init_verified a) a = false.

Theorem refute_buggy_freeable_safeloc :
  ~ freeable_safeloc_spec seg_freeable_upstream.
Proof.
  intros H. specialize (H 4096 ltac:(lia)). vm_compute in H. discriminate.
Qed.

Theorem fixed_freeable_safeloc_satisfies_spec :
  freeable_safeloc_spec bt_freeable_verified.
Proof. intros a Hnz. apply bt_freeable_verified_stdout_false, Hnz. Qed.

(* 21. #274: patricia_lookup_uninit *)
Definition pt_lookup_spec (lk : pt_tree -> Z -> option bt_block) : Prop :=
  forall t b, lk (pt_insert t b) (bt_ptr b) = Some b.

Theorem refute_buggy_patricia_lookup_uninit :
  ~ pt_lookup_spec pt_lookup_upstream.
Proof.
  intros H. specialize (H PTEmpty (mk_bt_block 4096 4 false true [])).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_patricia_lookup_uninit_satisfies_spec :
  pt_lookup_spec pt_lookup.
Proof. intros t b. apply pt_lookup_insert_hit. Qed.

(* 22. #275: bittree_init_no_bounds *)
Definition bt_init_oob_spec (f : bt_state -> Z -> Z -> bool) : Prop :=
  forall b addr sz,
    0 < sz ->
    bt_contains_ptr b addr = true ->
    bt_size b - (addr - bt_ptr b) < sz ->
    f (mk_bt_state (PTLeaf b) []) addr sz = false.

Theorem refute_buggy_bittree_init_no_bounds :
  ~ bt_init_oob_spec bt_initialized_upstream.
Proof.
  intros H.
  set (b := mk_bt_block 4096 4 false true [true; true; true; true]).
  specialize (H b 4096 256 ltac:(lia) eq_refl ltac:(simpl; lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_bittree_init_no_bounds_satisfies_spec :
  bt_init_oob_spec bt_initialized.
Proof. intros b addr sz Hsz Hc Hoob. apply bt_initialized_oob_false; assumption. Qed.

(* 23. #276: bittree_safeloc_missing *)
Definition bt_safeloc_init_spec (init_fn : Z -> bt_state) : Prop :=
  forall a, bt_valid (init_fn a) a 216 = true.

Theorem refute_buggy_bittree_safeloc_missing :
  ~ bt_safeloc_init_spec bt_memory_init_upstream.
Proof.
  intros H. specialize (H 4096). vm_compute in H. discriminate.
Qed.

Theorem fixed_bittree_safeloc_missing_satisfies_spec :
  bt_safeloc_init_spec bt_memory_init_verified.
Proof. intros a. apply bt_memory_init_verified_stdout_valid. Qed.

(* 24. #277: object_pointer_spec *)
Definition obj_ptr_spec (f : bt_state -> Z -> Z -> bool) : Prop :=
  forall st sz, f st 0 sz = true.

Theorem refute_buggy_object_pointer_spec :
  ~ obj_ptr_spec object_pointer_upstream.
Proof.
  intros H. specialize (H (mk_bt_state PTEmpty []) 4).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_object_pointer_spec_satisfies_spec :
  obj_ptr_spec object_pointer_verified.
Proof. intros st sz. apply object_pointer_verified_null. Qed.

(* 25. #278: libc_memcpy_init *)
Definition libc_memcpy_spec (f : list bool -> nat -> list bool) : Prop :=
  forall src n i, (i < n)%nat -> nth i (f src n) false = nth i src false.

Theorem refute_buggy_libc_memcpy_init :
  ~ libc_memcpy_spec libc_memcpy_init_upstream.
Proof.
  intros H. specialize (H [true; false] 2%nat 1%nat ltac:(lia)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_libc_memcpy_init_satisfies_spec :
  libc_memcpy_spec libc_memcpy_init_verified.
Proof. intros src n i Hi. apply libc_memcpy_init_verified_exact, Hi. Qed.

(* 26. #279: libc_strncat_non_nul *)
Definition libc_strncat_spec (f : list Z -> nat -> bool) : Prop :=
  forall src, f src (length src) = true.

Theorem refute_buggy_libc_strncat_non_nul :
  ~ libc_strncat_spec libc_strncat_src_ok_upstream.
Proof.
  intros H. specialize (H [97; 98; 99]). vm_compute in H. discriminate.
Qed.

Theorem fixed_libc_strncat_non_nul_satisfies_spec :
  libc_strncat_spec libc_strncat_src_ok_verified.
Proof. intros src. apply libc_strncat_verified_non_nul_exact_len. Qed.

(* 27. #280: stdio_zero_flag_argno *)
Definition stdio_argno_spec (f : Z -> bool -> Z) : Prop :=
  forall ind zflag, f ind zflag = ind.

Theorem refute_buggy_stdio_zero_flag_argno :
  ~ stdio_argno_spec stdio_argno_upstream.
Proof.
  intros H. specialize (H 2 true). vm_compute in H. discriminate.
Qed.

Theorem fixed_stdio_zero_flag_argno_satisfies_spec :
  stdio_argno_spec stdio_argno_verified.
Proof. intros ind zflag. apply stdio_argno_verified_exact. Qed.

(* 28. #281: string_memcmp_overlap *)
Definition string_memcmp_spec (f : bool -> bool -> Z -> Z -> Z -> bool) : Prop :=
  forall a n, f true true a a n = true.

Theorem refute_buggy_string_memcmp_overlap :
  ~ string_memcmp_spec string_memcmp_ok_upstream.
Proof.
  intros H. specialize (H 4096 4). vm_compute in H. discriminate.
Qed.

Theorem fixed_string_memcmp_overlap_satisfies_spec :
  string_memcmp_spec string_memcmp_ok_verified.
Proof. intros a n. apply string_memcmp_verified_allows_identical. Qed.
