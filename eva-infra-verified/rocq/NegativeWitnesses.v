(** * NegativeWitnesses: formal refutations of all 14 live Frama-C 34.0~beta
    Eva infrastructure defects (#140..#153) and positive soundness theorems
    for the verified implementations.

    Catalogue (audited by verify.sh Gate 6 against diff/diff_report.json):
    WITNESS stem=normalize_condition_nan class=bug lines=eva_ast_builder.ml:250-256 diff=normalize_condition_nan
    WITNESS stem=const_fold_land_and_double_round class=bug lines=eva_ast_utils.ml:287,343-346 diff=const_fold_land_and_double_round
    WITNESS stem=build_field_typedef_crash class=bug lines=eva_ast_builder.ml:210-217,229-230 diff=build_field_typedef_crash
    WITNESS stem=eval_typ_need_cast_pointer_alarms class=bug lines=eval_typ.ml:180-188 diff=eval_typ_need_cast_pointer_alarms
    WITNESS stem=eval_typ_bitfield_and_funptr_crash class=bug lines=eval_typ.ml:92-98,132-153 diff=eval_typ_bitfield_and_funptr_crash
    WITNESS stem=widen_dynamic_top_crash class=bug lines=widen.ml:423-430 diff=widen_dynamic_top_crash
    WITNESS stem=eva_annotations_cases_collision class=bug lines=eva_annotations.ml:208-239 diff=eva_annotations_cases_collision
    WITNESS stem=cvalue_queries_backward_aggregate_padding class=bug lines=cvalue_queries.ml:115-150 diff=cvalue_queries_backward_aggregate_padding
    WITNESS stem=eva_results_roundtrip_dead_to_valid class=bug lines=eva_results.ml:137-138,144-183 diff=eva_results_roundtrip_dead_to_valid
    WITNESS stem=results_queries_bottom_empty_top_callee class=bug lines=results.ml:121-125,256-266,494-498,591-601,753-755 diff=results_queries_bottom_empty_top_callee
    WITNESS stem=red_statuses_kglobal_and_at_label class=bug lines=red_statuses.ml:86-102 diff=red_statuses_kglobal_and_at_label
    WITNESS stem=builtins_result_drops_clobbered class=bug lines=builtins.ml:259,273 diff=builtins_result_drops_clobbered
    WITNESS stem=builtins_typedef_fn_and_extra_args class=bug lines=builtins.ml:153-164,248-256,297-300 diff=builtins_typedef_fn_and_extra_args
    WITNESS stem=builtins_misc_assert_struct class=bug lines=builtins_misc.ml:17-42 diff=builtins_misc_assert_struct
*)

From Stdlib Require Import ZArith List Bool Lia.
From EvaInfraVerified Require Import
  EvaAstSpec EvaAutomata EvalTypWiden ResultsQueries BuiltinsDispatch.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. Issue #140: normalize_condition inverts IEEE 754 float order relations *)
(** ========================================================================= *)

Theorem refute_normalize_condition_nan :
  ~ (forall env r positive,
       let e1 := mk_exp (ENLval (LVVar 1 c_double_typ)) in
       let e2 := mk_exp (ENLval (LVVar 2 c_double_typ)) in
       let cmp := mk_exp (ENBinOp (BRel r) e1 e2 c_int_typ) in
       eval_fcond env (normalize_condition_upstream cmp positive) =
       Some (if positive then eval_float_rel r (env 1) (env 2)
             else negb (eval_float_rel r (env 1) (env 2)))).
Proof.
  intro H.
  specialize (H (fun id => if Z.eqb id 1 then FNaN else FReal 1) RLt false).
  simpl in H. discriminate.
Qed.

Theorem fixed_normalize_condition_nan_satisfies_spec :
  forall env r positive,
    let e1 := mk_exp (ENLval (LVVar 1 c_double_typ)) in
    let e2 := mk_exp (ENLval (LVVar 2 c_double_typ)) in
    let cmp := mk_exp (ENBinOp (BRel r) e1 e2 c_int_typ) in
    eval_fcond env (normalize_condition cmp positive) =
    Some (if positive then eval_float_rel r (env 1) (env 2)
          else negb (eval_float_rel r (env 1) (env 2))).
Proof.
  intros env r positive.
  apply normalize_condition_float_rel_sound.
Qed.

(** ========================================================================= *)
(** 2. Issue #141: const_fold LAnd/LOr unnormalized + int64->float double rnd *)
(** ========================================================================= *)

Definition witness_double_round_n : Z :=
  Z.shiftl 1 54 + Z.shiftl 1 30 + 1.

Theorem refute_const_fold_land_and_double_round :
  ~ ((forall e1 e2,
        exp_typ (const_fold_land_lor_upstream BLAnd e1 e2) = c_int_typ) /\
     (forall n, int_to_f32_double_upstream n = int_to_f32_single n)).
Proof.
  intros [Htyp Hrnd].
  specialize (Hrnd witness_double_round_n).
  vm_compute in Hrnd. discriminate.
Qed.

Theorem companion_const_fold_land_and_double_round_wrong_value :
  let e1 := mk_exp (ENConst (ECInt 1 (IInt 32 true))) in
  let e2 := mk_exp (ENCast (CTPtr 4 quals_none) (mk_exp (ENConst (ECInt 42 (IInt 32 true))))) in
  to_integer (const_fold_land_lor_upstream BLAnd e1 e2) = Some 42 /\
  exp_typ (const_fold_land_lor_upstream BLAnd e1 e2) = CTPtr 4 quals_none.
Proof. split; reflexivity. Qed.

Theorem fixed_const_fold_land_and_double_round_satisfies_spec :
  (forall op e1 e2, exp_typ (const_fold_land_lor op e1 e2) = c_int_typ) /\
  int_to_f32_single witness_double_round_n = Z.shiftl 1 54 + Z.shiftl 1 31.
Proof.
  split.
  - exact const_fold_land_lor_preserves_int_typ.
  - vm_compute. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. Issue #142: Build.field Assert_failure on typedef + Build.lval quals   *)
(** ========================================================================= *)

Theorem refute_build_field_typedef_crash :
  ~ ((forall vid tid cid q1 q2 fd,
        fd_comp fd = cid ->
        build_field_upstream (LVVar vid (CTNamed tid (CTComp cid q1) q2)) fd <> None) /\
     (forall lv, wf_exp_typ (build_lval_upstream lv))).
Proof.
  intros [Hf _].
  specialize (Hf 1 10 7 quals_none quals_none (mk_field_desc 1 7 c_int_typ) eq_refl).
  apply Hf. reflexivity.
Qed.

Theorem fixed_build_field_typedef_crash_satisfies_spec :
  (forall vid tid cid q1 q2 fd,
     fd_comp fd = cid ->
     build_field (LVVar vid (CTNamed tid (CTComp cid q1) q2)) fd =
     Some (LVField (LVVar vid (CTNamed tid (CTComp cid q1) q2)) fd)) /\
  (forall lv, wf_exp_typ (build_lval lv)).
Proof.
  split; [exact build_field_handles_typedef | exact build_lval_wf_typ].
Qed.

(** ========================================================================= *)
(** 4. Issue #143: Eval_typ.need_cast strips pointer-align and int->ptr casts *)
(** ========================================================================= *)

Theorem refute_eval_typ_need_cast_pointer_alarms :
  ~ ((forall al_dst al_src,
        1 <= al_dst -> 1 <= al_src ->
        need_cast_upstream (CTPtr al_dst quals_none) (CTPtr al_src quals_none) = false ->
        al_src mod al_dst = 0) /\
     (need_cast_upstream (CTPtr 4 quals_none) (CTInt (IInt 64 false) quals_none) = true)).
Proof.
  intros [Hal _].
  specialize (Hal 4 1 ltac:(lia) ltac:(lia) eq_refl).
  simpl in Hal. discriminate.
Qed.

Theorem fixed_eval_typ_need_cast_pointer_alarms_satisfies_spec :
  (forall dst src al_dst al_src addr,
     classify_as_scalar dst = Some (TSPtr ptr_range_64 al_dst) ->
     classify_as_scalar src = Some (TSPtr ptr_range_64 al_src) ->
     1 <= al_dst -> 1 <= al_src ->
     need_cast dst src = false ->
     addr mod al_src = 0 ->
     addr mod al_dst = 0) /\
  need_cast (CTPtr 4 quals_none) (CTInt (IInt 64 false) quals_none) = true.
Proof.
  split; [exact need_cast_ptr_align_sound | reflexivity].
Qed.

(** ========================================================================= *)
(** 5. Issue #144: Eval_typ bitfield 0 crash & refine_fun_ptr Assert_failure  *)
(** ========================================================================= *)

Theorem refute_eval_typ_bitfield_and_funptr_crash :
  ~ (forall ik bf, wf_integer_range (ik_attrs_range_upstream ik bf)).
Proof.
  intro H.
  specialize (H (IInt 32 true) (Some 0)).
  unfold wf_integer_range in H; simpl in H; lia.
Qed.

Theorem fixed_eval_typ_bitfield_and_funptr_crash_satisfies_spec :
  (forall ik bf r, ik_attrs_range ik bf = Some r -> wf_integer_range r) /\
  (forall t n callees, is_fun_typ t = false -> compatible_functions t n callees = []).
Proof.
  split; [exact ik_attrs_range_wf | exact compatible_functions_non_fun_safe].
Qed.

(** ========================================================================= *)
(** 6. Issue #145: Widen.dynamic_bases_of_lval uncaught Error_Top             *)
(** ========================================================================= *)

Theorem refute_widen_dynamic_top_crash :
  ~ (forall loc, dynamic_bases_of_lval_upstream loc <> None).
Proof.
  intro H. apply (H ABTop). reflexivity.
Qed.

Theorem fixed_widen_dynamic_top_crash_satisfies_spec :
  dynamic_bases_of_lval ABTop = [] /\
  (forall bs, dynamic_bases_of_lval (ABFin bs) = bs).
Proof.
  split; [reflexivity | intro bs; reflexivity].
Qed.

(** ========================================================================= *)
(** 7. Issue #146: Eva_annotations SplitTermAnnotation \\cases collision      *)
(** ========================================================================= *)

Theorem refute_eva_annotations_cases_collision :
  ~ (forall s, import_split_upstream (export_split_upstream s) = s).
Proof.
  intro H. specialize (H (STTermStr 0)). simpl in H. discriminate.
Qed.

Theorem fixed_eva_annotations_cases_collision_satisfies_spec :
  forall s, import_split (export_split s) = s.
Proof. exact split_codec_roundtrip. Qed.

(** ========================================================================= *)
(** 8. Issue #147: Cvalue_queries.backward_location collapses padded structs  *)
(** ========================================================================= *)

Theorem refute_cvalue_queries_backward_aggregate_padding :
  ~ (forall elems idx cells v target_vals,
       In (idx, cells) elems ->
       In (Some v) cells ->
       In v target_vals ->
       In idx (backward_location_upstream false elems target_vals)).
Proof.
  intro H.
  set (s0 := [Some 1; None; None; None; Some 2]).
  specialize (H [(0, s0)] 0 s0 1 [1] (or_introl eq_refl) (or_introl eq_refl) (or_introl eq_refl)).
  simpl in H. exact H.
Qed.

Theorem fixed_cvalue_queries_backward_aggregate_padding_satisfies_spec :
  forall elems idx cells v target_vals,
    In (idx, cells) elems ->
    In (Some v) cells ->
    In v target_vals ->
    In idx (backward_location false elems target_vals).
Proof. exact backward_location_aggregate_preserves_padded. Qed.

(** ========================================================================= *)
(** 9. Issue #148: Eva_results round-trip promotes Dead assertions to Valid   *)
(** ========================================================================= *)

Theorem refute_eva_results_roundtrip_dead_to_valid :
  ~ (forall ps,
       map consolidate_prop (eva_results_roundtrip_upstream ps) = map consolidate_prop ps).
Proof.
  intro H.
  specialize (H [mk_prop_entry 1 PETrue false]).
  simpl in H. discriminate.
Qed.

Theorem fixed_eva_results_roundtrip_dead_to_valid_satisfies_spec :
  forall ps,
    map consolidate_prop (eva_results_roundtrip ps) = map consolidate_prop ps.
Proof. exact eva_results_roundtrip_preserves_consolidated. Qed.

(** ========================================================================= *)
(** 10. Issue #149: Results is_empty / is_bottom / by_callstack / callee      *)
(** ========================================================================= *)

Theorem refute_results_queries_bottom_empty_top_callee :
  ~ (res_is_empty_upstream (ReqPoint (@PSTop Z) None) = false /\
     res_is_empty_upstream (ReqCvalue false 0) = false /\
     res_is_bottom_upstream (RConsolidated (@EBot Z)) = true /\
     res_by_callstack_upstream (ReqCvalue false 0) <> None).
Proof.
  intros [Htop _]. simpl in Htop. discriminate.
Qed.

Theorem fixed_results_queries_bottom_empty_top_callee_satisfies_spec :
  res_is_empty (ReqPoint (@PSTop Z) None) = false /\
  res_is_empty (ReqCvalue false 0) = false /\
  res_is_bottom (RConsolidated (@EBot Z)) = true /\
  res_by_callstack (ReqCvalue false 0) = [] /\
  callee_verified 1 (inl [(1, 2)]) = inl [].
Proof. repeat split; reflexivity. Qed.

(** ========================================================================= *)
(** 11. Issue #150: Red_statuses.is_red misses Kglobal & \at(_, L)            *)
(** ========================================================================= *)

Theorem refute_red_statuses_kglobal_and_at_label :
  ~ (forall entry pid tbl,
       red_is_red_upstream entry (KStmt entry) pid (add_red KGlobal pid tbl) = true).
Proof.
  intro H. specialize (H 1 42 []). simpl in H. discriminate.
Qed.

Theorem fixed_red_statuses_kglobal_and_at_label_satisfies_spec :
  forall entry pid tbl,
    red_is_red entry (KStmt entry) pid (add_red KGlobal pid tbl) = true.
Proof. exact red_is_red_finds_kglobal_at_entry. Qed.

(** ========================================================================= *)
(** 12. Issue #151: Builtins.process_result drops clobbered_set for Result    *)
(** ========================================================================= *)

Theorem refute_builtins_result_drops_clobbered :
  ~ (forall post vs s b,
       In b (cs_clobbered post) ->
       In s (process_result_upstream post (BResult vs)) ->
       In b (cs_clobbered s)).
Proof.
  intro H.
  set (post := mk_cval_state true None [7]).
  specialize (H post [0] (mk_cval_state true (Some 0) []) 7
                (or_introl eq_refl) (or_introl eq_refl)).
  simpl in H. exact H.
Qed.

Theorem fixed_builtins_result_drops_clobbered_satisfies_spec :
  forall post vs s b,
    In b (cs_clobbered post) ->
    In s (process_result post (BResult vs)) ->
    In b (cs_clobbered s).
Proof. exact process_result_preserves_clobbered. Qed.

(** ========================================================================= *)
(** 13. Issue #152: Builtins typedef fn Assert_failure & fn-ptr extra args    *)
(** ========================================================================= *)

Theorem refute_builtins_typedef_fn_and_extra_args :
  ~ ((forall tid q r n v,
        inconsistent_builtin_typ_upstream (CTNamed tid (CTFun r n v) q)
          (mk_builtin_sig r n v) = Some false) /\
     (forall formals rest,
        dispatch_args_upstream (Z.of_nat (length formals)) false formals rest = DOk formals)).
Proof.
  intros [Ht _].
  specialize (Ht 1 quals_none 0 1 false). simpl in Ht. discriminate.
Qed.

Theorem fixed_builtins_typedef_fn_and_extra_args_satisfies_spec :
  (forall tid q r n v,
     inconsistent_builtin_typ (CTNamed tid (CTFun r n v) q) (mk_builtin_sig r n v) = false) /\
  (forall formals rest,
     dispatch_args (Z.of_nat (length formals)) false formals rest = DOk formals).
Proof.
  split;
    [exact inconsistent_builtin_typ_typedef_match
    | exact dispatch_args_ignores_extra_on_non_variadic].
Qed.

(** ========================================================================= *)
(** 14. Issue #153: Frama_C_assert struct crash & uninitialized false-true    *)
(** ========================================================================= *)

Theorem refute_builtins_misc_assert_struct :
  ~ ((forall is_scalar arg, frama_c_assert_upstream is_scalar arg <> AVFatalCrash) /\
     (forall is_scalar, frama_c_assert_upstream is_scalar AABottom <> AVTrue)).
Proof.
  intros [Hcrash _].
  apply (Hcrash false (AAMayZero true)). reflexivity.
Qed.

Theorem companion_builtins_misc_assert_struct_uninit_true :
  frama_c_assert_upstream false AABottom = AVTrue.
Proof. reflexivity. Qed.

Theorem fixed_builtins_misc_assert_struct_satisfies_spec :
  (forall is_scalar arg, frama_c_assert is_scalar arg <> AVFatalCrash) /\
  (forall is_scalar, frama_c_assert is_scalar AABottom <> AVTrue).
Proof.
  split; [exact frama_c_assert_never_crashes | exact frama_c_assert_bottom_not_true].
Qed.
