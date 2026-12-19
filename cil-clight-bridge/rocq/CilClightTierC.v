(** * CilClightTierC: Composed Tier C C99 normalization pipeline, unreferenced
      CIL-only static helper matching, and end-to-end CompCert 3.18 soundness.

    Chains Tier B3, Tier C expression/type normalizers (CilClightTierCExpr),
    and Tier C CFG/init/static-helper normalizers (CilClightTierCCfgInit) into
    a single verified validation pipeline with zero Admitted and zero custom
    axioms. Preserves strict fail-closed rejection of extra Clight-only
    functions (bridge_09) and referenced static helpers (bridge_32). *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize CilClightStmtNorm
  CilClightValidator CilClightNestedSc CilClightPreInc CilClightTierBPolish CilClightTierBPolish2
  CilClightTierCExpr ValidatorTierCExprSound
  CilClightTierCCfgInit ValidatorTierCCfgInitSound CilClightTierC2
  CilClightTierC3 CilClightTierC4 CilClightTierC5 CilClightTierC6 CilClightTierC7 ValidatorSoundness.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 0. Tier C store-load assign-if alignment & Clight self-set elimination    *)
(* ========================================================================= *)

Definition is_store_load_exact_btype (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTlong _ false | BTpointer _ false => true
  | _ => false
  end.

Fixpoint subst_cil_var_to_temp (vid tid : Z) (ty : btype) (e : cil_expr) : cil_expr :=
  match e with
  | CEVar id' ty' =>
      if Pos.eqb (pos_of_z id') (pos_of_z vid) && btype_eqb ty' ty then CETemp tid ty else e
  | CEUnop op a t0 => CEUnop op (subst_cil_var_to_temp vid tid ty a) t0
  | CEBinop op a b t0 =>
      CEBinop op (subst_cil_var_to_temp vid tid ty a) (subst_cil_var_to_temp vid tid ty b) t0
  | CECast a t0 => CECast (subst_cil_var_to_temp vid tid ty a) t0
  | other => other
  end.

Definition rewrite_assign_if_cil (s1 s2 : cil_stmt) : cil_stmt :=
  match s1, s2 with
  | CSAssign (CLVar vid ty) (CETemp tid ty1), CSIf c bt bf =>
      if is_store_load_exact_btype ty && btype_eqb ty ty1 then
        CSSeq s1 (CSIf (subst_cil_var_to_temp vid tid ty c) bt bf)
      else CSSeq s1 s2
  | CSAssign (CLVar vid ty) (CETemp tid ty1), CSSeq (CSIf c bt bf) rest =>
      if is_store_load_exact_btype ty && btype_eqb ty ty1 then
        CSSeq s1 (CSSeq (CSIf (subst_cil_var_to_temp vid tid ty c) bt bf) rest)
      else CSSeq s1 s2
  | _, _ => CSSeq s1 s2
  end.

Fixpoint norm_tierc_cil_assign_if (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b => rewrite_assign_if_cil (norm_tierc_cil_assign_if a) (norm_tierc_cil_assign_if b)
  | CSIf c bt bf => CSIf c (norm_tierc_cil_assign_if bt) (norm_tierc_cil_assign_if bf)
  | CSLoop b i => CSLoop (norm_tierc_cil_assign_if b) (norm_tierc_cil_assign_if i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_cil_assign_if b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc_cil_assign_if b)
  | other => other
  end.

Fixpoint subst_clight_var_to_temp (vid tid : Z) (ty : btype) (e : clight_expr) : clight_expr :=
  match e with
  | KEVar id' ty' =>
      if Pos.eqb (pos_of_z id') (pos_of_z vid) && btype_eqb ty' ty then KETemp tid ty else e
  | KEUnop op a t0 => KEUnop op (subst_clight_var_to_temp vid tid ty a) t0
  | KEBinop op a b t0 =>
      KEBinop op (subst_clight_var_to_temp vid tid ty a) (subst_clight_var_to_temp vid tid ty b) t0
  | KECast a t0 => KECast (subst_clight_var_to_temp vid tid ty a) t0
  | other => other
  end.

Definition rewrite_assign_if_clight (s1 s2 : clight_stmt) : clight_stmt :=
  match s1, s2 with
  | KSAssign (KEVar vid ty) (KETemp tid ty1), KSIf c bt bf =>
      if is_store_load_exact_btype ty && btype_eqb ty ty1 then
        KSSeq s1 (KSIf (subst_clight_var_to_temp vid tid ty c) bt bf)
      else KSSeq s1 s2
  | KSAssign (KEVar vid ty) (KETemp tid ty1), KSSeq (KSIf c bt bf) rest =>
      if is_store_load_exact_btype ty && btype_eqb ty ty1 then
        KSSeq s1 (KSSeq (KSIf (subst_clight_var_to_temp vid tid ty c) bt bf) rest)
      else KSSeq s1 s2
  | _, _ => KSSeq s1 s2
  end.

Fixpoint norm_tierc_clight_assign_if (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b => rewrite_assign_if_clight (norm_tierc_clight_assign_if a) (norm_tierc_clight_assign_if b)
  | KSIf c bt bf => KSIf c (norm_tierc_clight_assign_if bt) (norm_tierc_clight_assign_if bf)
  | KSLoop b i => KSLoop (norm_tierc_clight_assign_if b) (norm_tierc_clight_assign_if i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_clight_assign_if b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc_clight_assign_if b)
  | other => other
  end.

Definition rewrite_self_set_clight (a b : clight_stmt) : clight_stmt :=
  match a, b with
  | KSSet t1 e, KSSet t2 (KETemp t3 ty) =>
      if Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
         btype_eqb (clight_typeof e) ty then
        KSSet t1 e
      else KSSeq a b
  | KSSet t1 e, KSSeq (KSSet t2 (KETemp t3 ty)) rest =>
      if Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
         btype_eqb (clight_typeof e) ty then
        KSSeq (KSSet t1 e) rest
      else KSSeq a b
  | _, _ => KSSeq a b
  end.

Fixpoint norm_tierc_self_set_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b => rewrite_self_set_clight (norm_tierc_self_set_clight a) (norm_tierc_self_set_clight b)
  | KSIf c bt bf => KSIf c (norm_tierc_self_set_clight bt) (norm_tierc_self_set_clight bf)
  | KSLoop b i => KSLoop (norm_tierc_self_set_clight b) (norm_tierc_self_set_clight i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc_self_set_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc_self_set_clight b)
  | other => other
  end.

(* ========================================================================= *)
(* 1. Composed Tier C expression, statement, function, and program pipeline  *)
(* ========================================================================= *)

Definition norm_cil_expr_tierc (e : cil_expr) : cil_expr :=
  norm_tierc_expr_cil (norm_cil_expr_tierb e).

Definition norm_clight_expr_tierc (e : clight_expr) : clight_expr :=
  norm_tierc_expr_clight (norm_clight_expr_tierb3 e).

Definition norm_cil_stmt_tierc_uncond (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_reassoc_cil
    (norm_tierc6_postinc_lval_cil
      (norm_reassoc_cil
        (norm_tierc6_const_fold_cil
          (norm_reassoc_cil
            (norm_tierc3_const_temp_inline_cil
              (norm_reassoc_cil
                (norm_tierc_cil_assign_if
                  (norm_reassoc_cil
                    (norm_tierc5_loop_ternary_assign_cil
                      (norm_reassoc_cil
                        (norm_tierc2_ternary_assign_cil
                          (norm_reassoc_cil
                            (norm_tierc3_strip_assign_cast_cil
                              (norm_tierc5_loop_nested_ternary_cil
                                (norm_reassoc_cil
                                  (norm_tierc5_loop_nested_ternary_cil
                                    (norm_reassoc_cil
                                      (norm_tierc5_loop_nested_ternary_cil
                                        (norm_reassoc_cil
                                          (norm_tierc5_loop_nested_ternary_cil
                                            (norm_reassoc_cil
                                              (norm_tierb_cil_polish ret_ty
                                                (norm_reassoc_cil
                                                  (norm_tierc2_dead_skip_if_cil
                                                    (norm_tierc_safe_const_if_cil
                                                      (norm_tierc_cfg_cil
                                                        (norm_tierc2_deref_arr0_stmt_cil
                                                          (norm_tierc_stmt_expr_cil ret_ty
                                                            (norm_reassoc_cil
                                                              (norm_tierc_safe_const_if_cil
                                                                (norm_tierb_cil_polish ret_ty
                                                                  (norm_reassoc_cil
                                                                    (norm_tierc_safe_const_if_cil
                                                                      (norm_cil_stmt_tierb ret_ty s)))))))))))))))))))))))))))))))))).

Definition norm_cil_stmt_tierc (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_reassoc_cil
    (norm_tierc5_field_store_load_const_cil
      (norm_cil_stmt_tierc_uncond ret_ty s)).

Definition norm_clight_stmt_tierc_pre (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_tierc6_arr_add0_clight
    (norm_tierc4_set_assign_var_clight
      (norm_reassoc_clight
        (norm_tierc7_assign_use_ext_clight
          (norm_reassoc_clight
            (norm_tierc3_assign_use_clight
              (norm_reassoc_clight
                (norm_tierc3_if_notbool_clight
                  (norm_tierc2_vol_cast_clight
                    (norm_tierc2_deref_arr0_stmt_clight
                      (norm_tierb_if_fold_clight ret_ty
                        (norm_nested_sc_clight
                          (norm_tierc_self_set_clight
                            (norm_tierc_self_set_clight
                              (norm_tierc_self_set_clight
                                (norm_reassoc_clight
                                  (norm_tierc_stmt_expr_clight ret_ty
                                    (norm_tierc4_strip_temp_vol_clight s))))))))))))))))).

Definition norm_clight_stmt_tierc (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_tierc7_assign_u32_cast_clight
    (norm_tierc6_const_fold_clight
      (norm_reassoc_clight
        (norm_tierc6_temp_copy_clight
          (norm_reassoc_clight
            (norm_tierc3_ret_arr0_clight ret_ty
              (norm_tierc3_vstore_temp_prop_clight
                (norm_reassoc_clight
                  (norm_tierc6_ptr_field_predec_clight
                    (norm_reassoc_clight
                      (norm_tierc6_struct_field_voidcast_clight
                        (norm_reassoc_clight
                          (norm_tierc2_ptr_assign_cast_clight
                            (norm_tierc2_dead_var_set_clight
                              (norm_reassoc_clight
                                (norm_tierc_clight_assign_if
                                  (norm_reassoc_clight
                                    (norm_tierc_cfg_clight
                                      (norm_clight_stmt_tierc_pre ret_ty
                                        (norm_clight_stmt_tierb3 ret_ty s))))))))))))))))))).

Definition norm_clight_stmt_tierc_keep_ret (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_tierc7_assign_u32_cast_clight
    (norm_tierc6_const_fold_clight
      (norm_reassoc_clight
        (norm_tierc6_temp_copy_clight
          (norm_reassoc_clight
            (norm_tierc3_ret_arr0_clight ret_ty
              (norm_tierc3_vstore_temp_prop_clight
                (norm_reassoc_clight
                  (norm_tierc6_ptr_field_predec_clight
                    (norm_reassoc_clight
                      (norm_tierc6_struct_field_voidcast_clight
                        (norm_reassoc_clight
                          (norm_tierc2_ptr_assign_cast_clight
                            (norm_tierc2_dead_var_set_clight
                              (norm_reassoc_clight
                                (norm_tierc_clight_assign_if
                                  (norm_reassoc_clight
                                    (norm_tierc_cfg_clight
                                      (norm_clight_stmt_tierc_pre ret_ty
                                        (norm_clight_stmt_tierb3_keep_ret ret_ty s))))))))))))))))))).

Definition norm_clight_stmt_tierc_uncond (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  norm_tierc7_assign_u32_cast_clight
    (norm_tierc6_const_fold_clight
      (norm_reassoc_clight
        (norm_tierc6_temp_copy_clight
          (norm_reassoc_clight
            (norm_tierc3_ret_arr0_clight ret_ty
              (norm_tierc3_vstore_temp_prop_clight
                (norm_reassoc_clight
                  (norm_tierc2_ptr_assign_cast_clight
                    (norm_tierc2_dead_var_set_clight
                      (norm_reassoc_clight
                        (norm_tierc_clight_assign_if
                          (norm_reassoc_clight
                            (norm_tierc_cfg_clight_uncond
                              (norm_clight_stmt_tierc_pre ret_ty
                                (norm_clight_stmt_tierb3 ret_ty s))))))))))))))).

Definition norm_cil_function_tierc_uncond (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierc_uncond (cf_return cf) (cf_body cf)).

Definition norm_cil_function_tierc (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierc (cf_return cf) (cf_body cf)).

Definition norm_clight_function_tierc (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierc (kf_return kf) (kf_body kf)).

Definition norm_clight_function_tierc_uncond (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierc_uncond (kf_return kf) (kf_body kf)).

Definition norm_clight_fn_for_cil_tierc (cf : cil_function) (kf : clight_function)
  : clight_function :=
  match cf_return cf, kf_return kf with
  | BTstruct _ false, BTvoid =>
      mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
        (norm_clight_stmt_tierc_keep_ret (kf_return kf) (kf_body kf))
  | _, _ => norm_clight_function_tierc kf
  end.

Fixpoint norm_clight_fns_for_cil_tierc (cfs : list cil_function) (kfs : list clight_function)
  : list clight_function :=
  match cfs, kfs with
  | cf :: ctl, kf :: ktl =>
      if Z.eqb (cf_id cf) (kf_id kf) then
        norm_clight_fn_for_cil_tierc cf kf :: norm_clight_fns_for_cil_tierc ctl ktl
      else
        norm_clight_fns_for_cil_tierc ctl (kf :: ktl)
  | nil, kfs' => map norm_clight_function_tierc kfs'
  | _, nil => nil
  end.

Definition norm_cil_program_tierc (cp : cil_program) : cil_program :=
  mk_cil_program (cp_machdep cp) (cp_composites cp) (cp_globals cp)
    (map norm_cil_function_tierc (cp_functions cp)) (cp_main cp).

Definition norm_clight_prog_for_cil_tierc (cp : cil_program) (kp : clight_program)
  : clight_program :=
  mk_clight_program (kp_target kp) (kp_composites kp) (kp_globals kp)
    (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp)) (kp_main kp).

(* ========================================================================= *)
(* 2. Function matching with unreferenced CIL-only static helper allowance   *)
(* ========================================================================= *)

Fixpoint split_matched_cil_fns (fs1 : list cil_function) (fs2 : list clight_function)
  : option (list (cil_function * clight_function) * list cil_function) :=
  match fs1, fs2 with
  | nil, nil => Some (nil, nil)
  | f1 :: tl1, f2 :: tl2 =>
      if Z.eqb (cf_id f1) (kf_id f2) then
        match split_matched_cil_fns tl1 tl2 with
        | Some (matched, skipped) => Some ((f1, f2) :: matched, skipped)
        | None => None
        end
      else
        match split_matched_cil_fns tl1 (f2 :: tl2) with
        | Some (matched, skipped) => Some (matched, f1 :: skipped)
        | None => None
        end
  | f1 :: tl1, nil =>
      match split_matched_cil_fns tl1 nil with
      | Some (matched, skipped) => Some (matched, f1 :: skipped)
      | None => None
      end
  | nil, _ :: _ => None
  end.

Fixpoint validate_matched_functions_tierb (ce_cil ce_clight : list comp_desc)
  (pairs : list (cil_function * clight_function)) : validation_result unit :=
  match pairs with
  | nil => VOk tt
  | (f1, f2) :: tl =>
      vbind (validate_function_tierb ce_cil ce_clight f1 f2) (fun _ =>
        validate_matched_functions_tierb ce_cil ce_clight tl)
  end.

Definition validate_functions_tierc (ce_cil ce_clight : list comp_desc)
  (main_id : Z) (public_ids : list Z) (globals : list global_var_desc)
  (fs1 : list cil_function) (fs2 : list clight_function) : validation_result unit :=
  match split_matched_cil_fns fs1 fs2 with
  | None => VErr (ControlFlowMismatch 12)
  | Some (matched, skipped) =>
      vbind (validate_matched_functions_tierb ce_cil ce_clight matched) (fun _ =>
        if forallb (fun cf =>
             validate_unreferenced_cil_only_static (cf_id cf) main_id public_ids
               (map fst matched) globals) skipped
        then VOk tt
        else VErr (ControlFlowMismatch 12))
  end.

Fixpoint split_matched_globals_clight_ro (gs1 gs2 : list global_var_desc)
  : option (list (global_var_desc * global_var_desc) * list global_var_desc) :=
  match gs1, gs2 with
  | nil, nil => Some (nil, nil)
  | nil, g2 :: tl2 =>
      match split_matched_globals_clight_ro nil tl2 with
      | Some (matched, skipped) => Some (matched, g2 :: skipped)
      | None => None
      end
  | g1 :: tl1, g2 :: tl2 =>
      if Z.eqb (gv_id g1) (gv_id g2) then
        match split_matched_globals_clight_ro tl1 tl2 with
        | Some (matched, skipped) => Some ((g1, g2) :: matched, skipped)
        | None => None
        end
      else
        match split_matched_globals_clight_ro (g1 :: tl1) tl2 with
        | Some (matched, skipped) => Some (matched, g2 :: skipped)
        | None => None
        end
  | _ :: _, nil => None
  end.

Fixpoint validate_matched_globals_checked (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (pairs : list (global_var_desc * global_var_desc))
  : validation_result unit :=
  match pairs with
  | nil => VOk tt
  | (g1, g2) :: tl =>
      vbind (validate_global_checked ptr64 md ce g1 g2) (fun _ =>
        validate_matched_globals_checked ptr64 md ce tl)
  end.

Definition validate_globals_tierc (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (main_id : Z) (public_ids : list Z)
  (kfs : list clight_function) (gs1 gs2 : list global_var_desc)
  : validation_result unit :=
  match split_matched_globals_clight_ro gs1 gs2 with
  | None => VErr (GlobalInitMismatch 4)
  | Some (matched, skipped) =>
      vbind (validate_matched_globals_checked ptr64 md ce matched) (fun _ =>
        if forallb (fun g =>
             gv_readonly g && negb (gv_volatile g) &&
             validate_unreferenced_clight_only_static (gv_id g) main_id public_ids kfs gs2)
           skipped
        then VOk tt
        else VErr (GlobalInitMismatch 4))
  end.

Definition validate_program_tierc (public_ids : list Z)
  (cp : cil_program) (kp : clight_program) : validation_result unit :=
  let cp' := norm_cil_program_tierc cp in
  let kp' := norm_clight_prog_for_cil_tierc cp kp in
  vbind (check_machdep (cp_machdep cp') (kp_target kp')) (fun _ =>
  vbind (check_composite_env_list (cp_composites cp') (kp_composites kp')) (fun _ =>
  vbind (validate_composites_complete (cp_composites cp')) (fun _ =>
  vbind (validate_globals_tierc (cc_ptr64 (kp_target kp')) (cp_machdep cp')
           (cp_composites cp') (cp_main cp') public_ids (kp_functions kp')
           (cp_globals cp') (kp_globals kp')) (fun _ =>
  vbind (validate_functions_tierc (cp_composites cp') (kp_composites kp')
           (cp_main cp') public_ids (cp_globals cp')
           (cp_functions cp') (kp_functions kp')) (fun _ =>
    if Z.gtb (cp_main cp') 0 && Z.eqb (cp_main cp') (kp_main kp') then
      VOk tt
    else
      VErr (ControlFlowMismatch 13)))))).

(* ========================================================================= *)
(* 3. Expression and function normalization soundness theorems               *)
(* ========================================================================= *)

Lemma subst_cil_var_to_temp_typeof : forall vid tid ty e,
  cil_typeof (subst_cil_var_to_temp vid tid ty e) = cil_typeof e.
Proof.
  intros vid tid ty; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z id) (pos_of_z vid) && btype_eqb ty0 ty) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [_ Ht]; apply btype_eqb_eq in Ht; symmetry; exact Ht.
Qed.

Lemma store_load_exact_btype_spec : forall ty v m v' ce loc ofs m1 v2,
  is_store_load_exact_btype ty = true ->
  Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v' ->
  Clight.assign_loc ce (to_ctype ty) m loc ofs Ctypes.Full v' m1 ->
  Clight.deref_loc (to_ctype ty) m1 loc ofs Ctypes.Full v2 ->
  v2 = v.
Proof.
  intros ty v m v' ce loc ofs m1 v2 Hty Hc Has Hdr.
  assert (Hcast : v' = v /\ Ctypes.type_is_volatile (to_ctype ty) = false /\
    exists ch, Ctypes.access_mode (to_ctype ty) = Ctypes.By_value ch /\ Val.load_result ch v = v).
  { destruct ty as [|[] [] []|[] []| |? []| | | |]; simpl in Hty; try discriminate;
      unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
      destruct v; simpl in Hc; try discriminate; inv Hc;
      (split; [reflexivity | split; [reflexivity | eexists; split; [reflexivity | try reflexivity; unfold Mptr; change Archi.ptr64 with true; reflexivity]]]). }
  destruct Hcast as [-> [Hnv [ch [Ham Hlr]]]].
  inv Has; try congruence.
  rewrite Ham in H; inv H.
  inv Hdr; try congruence.
  rewrite Ham in H; inv H.
  lazymatch goal with Hst : Mem.storev ?c m (Vptr loc ofs) v = Some m1,
                      Hld : Mem.loadv ?c m1 (Vptr loc ofs) = Some v2 |- _ =>
    unfold Mem.storev in Hst; unfold Mem.loadv in Hld;
    destruct (zle (Ptrofs.unsigned ofs + size_chunk c) Ptrofs.modulus); [|discriminate];
    pose proof (Mem.load_store_same c m loc (Ptrofs.unsigned ofs) v m1 Hst) as Hls;
    rewrite Hld in Hls; inv Hls; exact Hlr end.
Qed.

Lemma eval_lvalue_Evar_det : forall ge e le m id ty loc1 ofs1 bf1 loc2 ofs2 bf2,
  Clight.eval_lvalue ge e le m (Clight.Evar id ty) loc1 ofs1 bf1 ->
  Clight.eval_lvalue ge e le m (Clight.Evar id ty) loc2 ofs2 bf2 ->
  loc1 = loc2 /\ ofs1 = ofs2 /\ bf1 = bf2.
Proof.
  intros ge e le m id ty l1 o1 b1 l2 o2 b2 H1 H2; inv H1; inv H2; repeat split; congruence.
Qed.

Lemma subst_cil_var_to_temp_eval : forall ge e le m vid tid ty v loc ofs bf,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs bf ->
  (forall v2, Clight.deref_loc (to_ctype ty) m loc ofs bf v2 -> v2 = v) ->
  forall ex vx,
    Clight.eval_expr ge e le m (cil_to_clight_expr ex) vx ->
    Clight.eval_expr ge e le m (cil_to_clight_expr (subst_cil_var_to_temp vid tid ty ex)) vx.
Proof.
  intros ge e le m vid tid ty v loc ofs bf Hget Hlv0 Hdr0 ex.
  induction ex; intros vx Hev; simpl; try exact Hev.
  - destruct (Pos.eqb (pos_of_z id) (pos_of_z vid) && btype_eqb ty0 ty) eqn:Eg; [|exact Hev].
    apply andb_true_iff in Eg as [Hid Hty]; apply Pos.eqb_eq in Hid; apply btype_eqb_eq in Hty; subst ty0.
    simpl in Hev; inv Hev.
    rewrite Hid in H.
    destruct (eval_lvalue_Evar_det _ _ _ _ _ _ _ _ _ _ _ _ H Hlv0) as [-> [-> ->]].
    rewrite (Hdr0 vx H0). apply Clight.eval_Etempvar; exact Hget.
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Eunop; [apply IHex; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_var_to_temp_typeof in *; eassumption].
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ebinop; [apply IHex1; eassumption | apply IHex2; eassumption | rewrite !cil_to_clight_expr_typeof, !subst_cil_var_to_temp_typeof in *; eassumption].
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ecast; [apply IHex; eassumption | rewrite !cil_to_clight_expr_typeof, subst_cil_var_to_temp_typeof in *; eassumption].
Qed.

Lemma norm_tierc_cil_assign_if_step : forall fe ge e vid ty tid ty1 c bt bf bt' bf' le m tr le' m' out,
  (forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt bt) t0 l0' m0' o0 ->
     ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt bt') t0 l0' m0' o0) ->
  (forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt bf) t0 l0' m0' o0 ->
     ClightBigstep.exec_stmt fe ge e l0 m0 (cil_to_clight_stmt bf') t0 l0' m0' o0) ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) (CSIf c bt bf))) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt
      (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1))
        (CSIf (if is_store_load_exact_btype ty && btype_eqb ty ty1 then subst_cil_var_to_temp vid tid ty c else c) bt' bf')))
    tr le' m' out.
Proof.
  intros fe ge e vid ty tid ty1 c bt bf bt' bf' le m tr le' m' out Hbt Hbf Hx.
  simpl in Hx |- *; inv Hx;
    [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
  lazymatch goal with
  | Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ Out_normal,
    Hi : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
    inv Ha; inv Hi;
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ ?le0 ?m0 (Clight.Evar _ _) ?loc ?ofs ?bf0,
      Hrv : Clight.eval_expr _ _ ?le0 ?m0 (Clight.Etempvar _ _) ?v1,
      Hca : Cop.sem_cast ?v1 _ _ ?m0 = Some ?v',
      Has : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf0 ?v' ?m1',
      Hc : Clight.eval_expr _ _ ?le0 ?m1' (cil_to_clight_expr c) ?vc,
      Hbv : Cop.bool_val ?vc _ ?m1' = Some ?b,
      Hbr : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1' _ _ _ _ _ |- _ =>
      destruct (is_store_load_exact_btype ty && btype_eqb ty ty1) eqn:Eg;
      [ apply andb_true_iff in Eg as [Hex Hte]; apply btype_eqb_eq in Hte; subst ty1;
        inv Hrv; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        assert (Hbf0 : bf0 = Ctypes.Full) by (inv Hlv; reflexivity); subst bf0;
        assert (Hlv1 : Clight.eval_lvalue ge e le0 m1' (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full)
          by (inv Hlv; [apply Clight.eval_Evar_local | apply Clight.eval_Evar_global]; eassumption);
        eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sassign; [exact Hlv | apply Clight.eval_Etempvar; eassumption | exact Hca | exact Has]
        | eapply ClightBigstep.exec_Sifthenelse;
          [ eapply subst_cil_var_to_temp_eval;
            [ eassumption | exact Hlv1
            | intros vx2 Hdr2; eapply store_load_exact_btype_spec; [exact Hex | exact Hca | exact Has | exact Hdr2]
            | exact Hc ]
          | rewrite cil_to_clight_expr_typeof, subst_cil_var_to_temp_typeof, <- cil_to_clight_expr_typeof; exact Hbv
          | destruct b; [apply Hbt | apply Hbf]; exact Hbr ] ]
      | eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sassign; [exact Hlv | exact Hrv | exact Hca | exact Has]
        | eapply ClightBigstep.exec_Sifthenelse; [exact Hc | exact Hbv | destruct b; [apply Hbt | apply Hbf]; exact Hbr] ] ] end end.
Qed.

Lemma rewrite_assign_if_cil_sound : forall fe ge e s1 s2 le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (rewrite_assign_if_cil s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hx; unfold rewrite_assign_if_cil.
  destruct s1 as [|lv rhs| | | | | | | | | | | | | | |]; try exact Hx.
  destruct lv as [vid ty| | |]; try exact Hx.
  destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hx.
  destruct s2 as [| | | | | |s2a s2b|c bt bf| | | | | | | | |]; try exact Hx.
  - destruct s2a as [| | | | | | |c bt bf| | | | | | | | |]; try exact Hx.
    destruct (is_store_load_exact_btype ty && btype_eqb ty ty1) eqn:Eg; [|exact Hx].
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) ?t1 ?le1 ?m1 Out_normal,
      Hs : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
      assert (Ht1 : t1 = E0) by (inv Ha; reflexivity); subst t1;
      inv Hs;
      [ lazymatch goal with
        | Hi : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti ?le2 ?m2 Out_normal,
          Hr : ClightBigstep.exec_stmt _ _ _ ?le2 ?m2 (cil_to_clight_stmt s2b) ?tr2 le' m' out |- _ =>
          assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
            (cil_to_clight_stmt (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) (CSIf c bt bf)))
            (E0 ** ti) le2 m2 Out_normal)
            by (cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Ha | exact Hi]);
          pose proof (norm_tierc_cil_assign_if_step fe ge e vid ty tid ty1 c bt bf bt bf le m (E0 ** ti) le2 m2 Out_normal
            (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ H => H) Hseq) as Hstep;
          rewrite Eg in Hstep; simpl in Hstep; inv Hstep;
          [ lazymatch goal with Ha' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta' _ _ _,
                                Hi' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti' _ _ _ |- _ =>
              assert (Hta' : ta' = E0) by (inv Ha'; reflexivity); subst ta';
              eapply ClightBigstep.exec_Sseq_1;
              [exact Ha' | eapply ClightBigstep.exec_Sseq_1; [exact Hi' | exact Hr]] end
          | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end ] end
      | lazymatch goal with
        | Hi : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti le' m' out, Hno : out <> Out_normal |- _ =>
          assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
            (cil_to_clight_stmt (CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) (CSIf c bt bf)))
            (E0 ** ti) le' m' out)
            by (cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Ha | exact Hi]);
          pose proof (norm_tierc_cil_assign_if_step fe ge e vid ty tid ty1 c bt bf bt bf le m (E0 ** ti) le' m' out
            (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ H => H) Hseq) as Hstep;
          rewrite Eg in Hstep; simpl in Hstep; inv Hstep;
          [ lazymatch goal with Ha' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta' _ _ _,
                                Hi' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti' _ _ _ |- _ =>
              assert (Hta' : ta' = E0) by (inv Ha'; reflexivity); subst ta';
              eapply ClightBigstep.exec_Sseq_1;
              [exact Ha' | eapply ClightBigstep.exec_Sseq_2; [exact Hi' | exact Hno]] end
          | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end ] end ] end.
  - destruct (is_store_load_exact_btype ty && btype_eqb ty ty1) eqn:Eg; [|exact Hx].
    pose proof (norm_tierc_cil_assign_if_step fe ge e vid ty tid ty1 c bt bf bt bf le m tr le' m' out
      (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ H => H) Hx) as Hstep.
    rewrite Eg in Hstep; exact Hstep.
Qed.

Lemma norm_tierc_cil_assign_if_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc_cil_assign_if s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_cil_assign_if] in *; try exact Hx.
  - apply rewrite_assign_if_cil_sound; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

Lemma ptree_set_idem : forall (A : Type) k (v : A) t,
  Maps.PTree.set k v (Maps.PTree.set k v t) = Maps.PTree.set k v t.
Proof.
  intros A k v t; apply Maps.PTree.extensionality; intro i.
  destruct (Pos.eq_dec i k) as [->|Hne]; [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso by exact Hne; reflexivity].
Qed.

Lemma rewrite_self_set_clight_sound : forall fe ge e a b le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (rewrite_self_set_clight a b)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq a b)) tr le' m' out.
Proof.
  intros fe ge e a b le m tr le' m' out Hx; unfold rewrite_self_set_clight in Hx.
  destruct a as [| |t1 ex| | | | | | | | | | | | |]; try exact Hx.
  destruct b as [| |t2 e2| | | |b1 b2| | | | | | | | |]; try exact Hx.
  - destruct e2 as [| | | | |t3 ty| | | | | | | |]; try exact Hx.
    destruct (Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
              btype_eqb (clight_typeof ex) ty) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[H12 H13] _]; apply Pos.eqb_eq in H12; apply Pos.eqb_eq in H13.
    simpl in Hx |- *; inv Hx.
    lazymatch goal with Hv : Clight.eval_expr _ _ _ _ _ ?v |- _ =>
      rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hv|];
      rewrite <- H12; rewrite <- (ptree_set_idem _ (pos_of_z t1) v le) at 2;
      eapply ClightBigstep.exec_Sset; rewrite <- H13; apply Clight.eval_Etempvar; apply Maps.PTree.gss end.
  - destruct b1 as [| |t2 e2| | | | | | | | | | | | |]; try exact Hx.
    destruct e2 as [| | | | |t3 ty| | | | | | | |]; try exact Hx.
    destruct (Pos.eqb (pos_of_z t1) (pos_of_z t2) && Pos.eqb (pos_of_z t1) (pos_of_z t3) &&
              btype_eqb (clight_typeof ex) ty) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[H12 H13] _]; apply Pos.eqb_eq in H12; apply Pos.eqb_eq in H13.
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sset _ _) _ ?le1 ?m1 Out_normal,
                        Hr : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (to_clight_stmt b2) ?tr2 le' m' out |- _ =>
      inv Ha; rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1;
      [eapply ClightBigstep.exec_Sset; eassumption
      |rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1;
        [rewrite <- H12; eapply ClightBigstep.exec_Sset; rewrite <- H13; apply Clight.eval_Etempvar; apply Maps.PTree.gss
        |rewrite ptree_set_idem; exact Hr]] end.
Qed.

Lemma subst_clight_var_to_temp_typeof : forall vid tid ty e,
  clight_typeof (subst_clight_var_to_temp vid tid ty e) = clight_typeof e.
Proof.
  intros vid tid ty; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z id) (pos_of_z vid) && btype_eqb ty0 ty) eqn:E; [|reflexivity].
  apply andb_true_iff in E as [_ Ht]; apply btype_eqb_eq in Ht; symmetry; exact Ht.
Qed.

Lemma store_load_exact_btype_deref : forall ty v m v' ce loc ofs m1,
  is_store_load_exact_btype ty = true ->
  Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v' ->
  Clight.assign_loc ce (to_ctype ty) m loc ofs Ctypes.Full v' m1 ->
  Clight.deref_loc (to_ctype ty) m1 loc ofs Ctypes.Full v.
Proof.
  intros ty v m v' ce loc ofs m1 Hty Hc Has.
  assert (Hcast : v' = v /\ Ctypes.type_is_volatile (to_ctype ty) = false /\
    exists ch, Ctypes.access_mode (to_ctype ty) = Ctypes.By_value ch /\ Val.load_result ch v = v).
  { destruct ty as [|[] [] []|[] []| |? []| | | |]; simpl in Hty; try discriminate;
      unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
      destruct v; simpl in Hc; try discriminate; inv Hc;
      (split; [reflexivity | split; [reflexivity | eexists; split; [reflexivity | try reflexivity; unfold Mptr; change Archi.ptr64 with true; reflexivity]]]). }
  destruct Hcast as [-> [Hnv [ch [Ham Hlr]]]].
  inv Has; try congruence.
  rewrite Ham in H; inv H.
  lazymatch goal with Hst : Mem.storev ?c m (Vptr loc ofs) v = Some m1 |- _ =>
    unfold Mem.storev in Hst;
    destruct (zle (Ptrofs.unsigned ofs + size_chunk c) Ptrofs.modulus) eqn:Hz; [|discriminate];
    pose proof (Mem.load_store_same c m loc (Ptrofs.unsigned ofs) v m1 Hst) as Hls;
    rewrite Hlr in Hls;
    eapply Clight.deref_loc_value; [exact Ham | unfold Mem.loadv; rewrite Hz; exact Hls] end.
Qed.

Lemma subst_clight_var_to_temp_eval_rev : forall ge e le m vid tid ty v loc ofs,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full ->
  Clight.deref_loc (to_ctype ty) m loc ofs Ctypes.Full v ->
  forall ex vx,
    Clight.eval_expr ge e le m (to_clight_expr (subst_clight_var_to_temp vid tid ty ex)) vx ->
    Clight.eval_expr ge e le m (to_clight_expr ex) vx.
Proof.
  intros ge e le m vid tid ty v loc ofs Hget Hlv0 Hdr0 ex.
  induction ex; intros vx Hev; simpl in Hev |- *; try exact Hev.
  - destruct (Pos.eqb (pos_of_z id) (pos_of_z vid) && btype_eqb ty0 ty) eqn:Eg; [|exact Hev].
    apply andb_true_iff in Eg as [Hid Hty]; apply Pos.eqb_eq in Hid; apply btype_eqb_eq in Hty; subst ty0.
    simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    lazymatch goal with H : Maps.PTree.get (pos_of_z tid) le = Some vx |- _ => rewrite Hget in H; inv H end.
    rewrite Hid; eapply Clight.eval_Elvalue; [exact Hlv0 | exact Hdr0].
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Eunop; [apply IHex; eassumption | rewrite !to_clight_expr_typeof, subst_clight_var_to_temp_typeof in *; eassumption].
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ebinop; [apply IHex1; eassumption | apply IHex2; eassumption | rewrite !to_clight_expr_typeof, !subst_clight_var_to_temp_typeof in *; eassumption].
  - simpl in Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ecast; [apply IHex; eassumption | rewrite !to_clight_expr_typeof, subst_clight_var_to_temp_typeof in *; eassumption].
Qed.

Lemma norm_tierc_clight_assign_if_step : forall fe ge e vid ty tid ty1 c bt bf bt' bf' le m tr le' m' out,
  (forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (to_clight_stmt bt') t0 l0' m0' o0 ->
     ClightBigstep.exec_stmt fe ge e l0 m0 (to_clight_stmt bt) t0 l0' m0' o0) ->
  (forall l0 m0 t0 l0' m0' o0, ClightBigstep.exec_stmt fe ge e l0 m0 (to_clight_stmt bf') t0 l0' m0' o0 ->
     ClightBigstep.exec_stmt fe ge e l0 m0 (to_clight_stmt bf) t0 l0' m0' o0) ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt
      (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty1))
        (KSIf (if is_store_load_exact_btype ty && btype_eqb ty ty1 then subst_clight_var_to_temp vid tid ty c else c) bt' bf')))
    tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty1)) (KSIf c bt bf))) tr le' m' out.
Proof.
  intros fe ge e vid ty tid ty1 c bt bf bt' bf' le m tr le' m' out Hbt Hbf Hx.
  simpl in Hx |- *; inv Hx;
    [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
  lazymatch goal with
  | Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ Out_normal,
    Hi : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
    inv Ha; inv Hi;
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ ?le0 ?m0 (Clight.Evar _ _) ?loc ?ofs ?bf0,
      Hrv : Clight.eval_expr _ _ ?le0 ?m0 (Clight.Etempvar _ _) ?v1,
      Hca : Cop.sem_cast ?v1 _ _ ?m0 = Some ?v',
      Has : Clight.assign_loc _ _ ?m0 ?loc ?ofs ?bf0 ?v' ?m1',
      Hc : Clight.eval_expr _ _ ?le0 ?m1' _ ?vc,
      Hbv : Cop.bool_val ?vc _ ?m1' = Some ?b,
      Hbr : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1' _ _ _ _ _ |- _ =>
      destruct (is_store_load_exact_btype ty && btype_eqb ty ty1) eqn:Eg;
      [ apply andb_true_iff in Eg as [Hex Hte]; apply btype_eqb_eq in Hte; subst ty1;
        inv Hrv; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
        assert (Hbf0 : bf0 = Ctypes.Full) by (inv Hlv; reflexivity); subst bf0;
        assert (Hlv1 : Clight.eval_lvalue ge e le0 m1' (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full)
          by (inv Hlv; [apply Clight.eval_Evar_local | apply Clight.eval_Evar_global]; eassumption);
        eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sassign; [exact Hlv | apply Clight.eval_Etempvar; eassumption | exact Hca | exact Has]
        | eapply ClightBigstep.exec_Sifthenelse;
          [ eapply subst_clight_var_to_temp_eval_rev;
            [ eassumption | exact Hlv1
            | eapply store_load_exact_btype_deref; [exact Hex | exact Hca | exact Has]
            | exact Hc ]
          | rewrite to_clight_expr_typeof, subst_clight_var_to_temp_typeof, <- to_clight_expr_typeof in Hbv; exact Hbv
          | destruct b; [apply Hbt | apply Hbf]; exact Hbr ] ]
      | eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sassign; [exact Hlv | exact Hrv | exact Hca | exact Has]
        | eapply ClightBigstep.exec_Sifthenelse; [exact Hc | exact Hbv | destruct b; [apply Hbt | apply Hbf]; exact Hbr] ] ] end end.
Qed.

Lemma rewrite_assign_if_clight_sound : forall fe ge e s1 s2 le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (rewrite_assign_if_clight s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hx; unfold rewrite_assign_if_clight in Hx.
  destruct s1 as [|lv rhs| | | | | | | | | | | | | |]; try exact Hx.
  destruct lv as [| | | |vid ty| | | | | | | | |]; try exact Hx.
  destruct rhs as [| | | | |tid ty1| | | | | | | |]; try exact Hx.
  destruct s2 as [| | | | | |s2a s2b|c bt bf| | | | | | | |]; try exact Hx.
  - destruct s2a as [| | | | | | |c bt bf| | | | | | | |]; try exact Hx.
    destruct (is_store_load_exact_btype ty && btype_eqb ty ty1) eqn:Eg; [|exact Hx].
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) ?t1 ?le1 ?m1 Out_normal,
      Hs : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
      assert (Ht1 : t1 = E0) by (inv Ha; reflexivity); subst t1;
      inv Hs;
      [ lazymatch goal with
        | Hi : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti ?le2 ?m2 Out_normal,
          Hr : ClightBigstep.exec_stmt _ _ _ ?le2 ?m2 (to_clight_stmt s2b) ?tr2 le' m' out |- _ =>
          assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
            (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty1))
              (KSIf (if is_store_load_exact_btype ty && btype_eqb ty ty1 then subst_clight_var_to_temp vid tid ty c else c) bt bf)))
            (E0 ** ti) le2 m2 Out_normal)
            by (rewrite Eg; cbn [to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Ha | exact Hi]);
          pose proof (norm_tierc_clight_assign_if_step fe ge e vid ty tid ty1 c bt bf bt bf le m (E0 ** ti) le2 m2 Out_normal
            (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ H => H) Hseq) as Hstep;
          simpl in Hstep; inv Hstep;
          [ lazymatch goal with Ha' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta' _ _ _,
                                Hi' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti' _ _ _ |- _ =>
              assert (Hta' : ta' = E0) by (inv Ha'; reflexivity); subst ta';
              eapply ClightBigstep.exec_Sseq_1;
              [exact Ha' | eapply ClightBigstep.exec_Sseq_1; [exact Hi' | exact Hr]] end
          | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end ] end
      | lazymatch goal with
        | Hi : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti le' m' out, Hno : out <> Out_normal |- _ =>
          assert (Hseq : ClightBigstep.exec_stmt fe ge e le m
            (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty1))
              (KSIf (if is_store_load_exact_btype ty && btype_eqb ty ty1 then subst_clight_var_to_temp vid tid ty c else c) bt bf)))
            (E0 ** ti) le' m' out)
            by (rewrite Eg; cbn [to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Ha | exact Hi]);
          pose proof (norm_tierc_clight_assign_if_step fe ge e vid ty tid ty1 c bt bf bt bf le m (E0 ** ti) le' m' out
            (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ H => H) Hseq) as Hstep;
          simpl in Hstep; inv Hstep;
          [ lazymatch goal with Ha' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta' _ _ _,
                                Hi' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) ?ti' _ _ _ |- _ =>
              assert (Hta' : ta' = E0) by (inv Ha'; reflexivity); subst ta';
              eapply ClightBigstep.exec_Sseq_1;
              [exact Ha' | eapply ClightBigstep.exec_Sseq_2; [exact Hi' | exact Hno]] end
          | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end ] end ] end.
  - destruct (is_store_load_exact_btype ty && btype_eqb ty ty1) eqn:Eg; [|exact Hx].
    eapply (norm_tierc_clight_assign_if_step fe ge e vid ty tid ty1 c bt bf bt bf le m tr le' m' out
      (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ _ H => H)).
    rewrite Eg; exact Hx.
Qed.

Lemma norm_tierc_clight_assign_if_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_clight_assign_if s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_clight_assign_if] in *; try exact Hx.
  - apply rewrite_assign_if_clight_sound in Hx; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

Lemma norm_tierc_self_set_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc_self_set_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc_self_set_clight] in *; try exact Hx.
  - apply rewrite_self_set_clight_sound in Hx; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

Theorem norm_cil_expr_tierc_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (cil_to_clight_expr e) v ->
  Clight.eval_expr ge eenv le m (cil_to_clight_expr (norm_cil_expr_tierc e)) v.
Proof.
  intros ge eenv le m e v H.
  unfold norm_cil_expr_tierc.
  apply norm_tierc_expr_cil_sound.
  apply (proj1 (proj1 (norm_cil_expr_tierb_sound ge eenv le m e) v)).
  exact H.
Qed.

Theorem norm_clight_expr_tierc_sound : forall ge eenv le m e v,
  Clight.eval_expr ge eenv le m (to_clight_expr (norm_clight_expr_tierc e)) v ->
  Clight.eval_expr ge eenv le m (to_clight_expr e) v.
Proof.
  intros ge eenv le m e v H.
  unfold norm_clight_expr_tierc in H.
  apply norm_tierc_expr_clight_sound in H.
  unfold norm_clight_expr_tierb3 in H.
  apply (proj2 (proj1 (norm_clight_expr_tierb_sound ge eenv le m e) v)).
  apply (proj1 (norm_ptr_add_expr_sound ge eenv le m (norm_clight_expr_tierb e))).
  exact H.
Qed.

Lemma norm_cil_function_tierc_uncond_sound : forall fe ge e cf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (cf_body (norm_cil_function_tierc_uncond cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e cf le m t le' m' out vres Hx Hres.
  destruct (norm_cil_function_tierb_sound fe ge e cf le m t le' m' out vres Hx Hres)
    as [l1 [o1 [H1 Hres1]]].
  apply norm_tierc_safe_const_if_cil_sound in H1.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l1 m' o1)) in H1.
  destruct (norm_tierb_cil_polish_sound fe ge e (cf_return cf) _ le m t l1 m' o1 H1)
    as [l2 H2].
  apply norm_tierc_safe_const_if_cil_sound in H2.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l2 m' o1)) in H2.
  destruct (norm_tierc_stmt_expr_cil_sound fe ge e (cf_return cf) _ le m t l2 m' o1 vres H2 Hres1)
    as [o3 [H3 Hres3]].
  apply norm_tierc2_deref_arr0_stmt_cil_sound in H3.
  destruct (norm_tierc_cfg_cil_sound fe ge e _ le m t l2 m' o3 (to_ctype (cf_return cf)) vres H3 Hres3)
    as [l4 [o4 [H4 Hres4]]].
  apply norm_tierc_safe_const_if_cil_sound in H4.
  apply norm_tierc2_dead_skip_if_cil_sound in H4.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l4 m' o4)) in H4.
  destruct (norm_tierb_cil_polish_sound fe ge e (cf_return cf) _ le m t l4 m' o4 H4) as [l5 H5].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l5 m' o4)) in H5.
  destruct (norm_tierc5_loop_nested_ternary_cil_sound fe ge e _ le m t l5 m' o4 H5) as [l5a H5a].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l5a m' o4)) in H5a.
  destruct (norm_tierc5_loop_nested_ternary_cil_sound fe ge e _ le m t l5a m' o4 H5a) as [l5b H5b].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l5b m' o4)) in H5b.
  destruct (norm_tierc5_loop_nested_ternary_cil_sound fe ge e _ le m t l5b m' o4 H5b) as [l5c H5c].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l5c m' o4)) in H5c.
  destruct (norm_tierc5_loop_nested_ternary_cil_sound fe ge e _ le m t l5c m' o4 H5c) as [l5d H5d].
  apply norm_tierc3_strip_assign_cast_cil_sound in H5d.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l5d m' o4)) in H5d.
  destruct (norm_tierc2_ternary_assign_cil_sound fe ge e _ le m t l5d m' o4 H5d) as [l6a H6a].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l6a m' o4)) in H6a.
  destruct (norm_tierc5_loop_ternary_assign_cil_sound fe ge e _ le m t l6a m' o4 H6a) as [l6 H6].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l6 m' o4)) in H6.
  apply norm_tierc_cil_assign_if_sound in H6.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l6 m' o4)) in H6.
  destruct (norm_tierc3_const_temp_inline_cil_sound fe ge e _ le m t l6 m' o4 H6) as [l7 H7].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l7 m' o4)) in H7.
  apply norm_tierc6_const_fold_cil_sound in H7.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l7 m' o4)) in H7.
  apply norm_tierc6_postinc_lval_cil_sound in H7.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l7 m' o4)) in H7.
  exists l7, o4; split; [exact H7 | exact Hres4].
Qed.

Lemma norm_cil_function_tierc_sound : forall fe ge e cf le m t le' m' out vres,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (cf_body (norm_cil_function_tierc cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e cf le m t le' m' out vres Hnb Hx Hres.
  destruct (norm_cil_function_tierc_uncond_sound fe ge e cf le m t le' m' out vres Hx Hres)
    as [l1 [o1 [H1 Hres1]]].
  apply (norm_tierc5_field_store_load_const_cil_sound fe ge e _ le m t l1 m' o1 Hnb) in H1.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m t l1 m' o1)) in H1.
  exists l1, o1; split; [exact H1 | exact Hres1].
Qed.

Lemma norm_clight_function_tierc_uncond_sound : forall fe ge e kf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (kf_body (norm_clight_function_tierc_uncond kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hx Hres.
  unfold norm_clight_function_tierc_uncond in Hx; cbn [kf_body] in Hx;
    unfold norm_clight_stmt_tierc_uncond, norm_clight_stmt_tierc_pre in Hx.
  apply norm_tierc7_assign_u32_cast_clight_sound in Hx.
  apply norm_tierc6_const_fold_clight_sound in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out)) in Hx.
  destruct (norm_tierc6_temp_copy_clight_sound fe ge e _ le m t le' m' out Hx) as [ltc Htc].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t ltc m' out)) in Htc.
  destruct (norm_tierc3_ret_arr0_clight_sound fe ge e (kf_return kf) _ le m t ltc m' out Htc vres Hres) as [o0 [Ho0 Hres0]].
  destruct (norm_tierc3_vstore_temp_prop_clight_sound fe ge e _ le m t ltc m' o0 Ho0) as [lv Hlv].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t lv m' o0)) in Hlv.
  apply norm_tierc2_ptr_assign_cast_clight_sound in Hlv.
  destruct (norm_tierc2_dead_var_set_clight_sound fe ge e _ le m t lv m' o0 Hlv) as [l0 H0].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l0 m' o0)) in H0.
  apply norm_tierc_clight_assign_if_sound in H0.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l0 m' o0)) in H0.
  destruct (norm_tierc_cfg_clight_uncond_sound fe ge e _ le m t l0 m' o0 H0) as [l1 H1].
  apply norm_tierc6_arr_add0_clight_sound in H1.
  destruct (norm_tierc4_set_assign_var_clight_sound fe ge e _ le m t l1 m' o0 H1) as [l1a H1a].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1a m' o0)) in H1a.
  apply norm_tierc7_assign_use_ext_clight_sound in H1a.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1a m' o0)) in H1a.
  apply norm_tierc3_assign_use_clight_sound in H1a.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1a m' o0)) in H1a.
  apply norm_tierc3_if_notbool_clight_sound in H1a.
  apply norm_tierc2_vol_cast_clight_sound in H1a.
  apply norm_tierc2_deref_arr0_stmt_clight_sound in H1a.
  destruct (norm_tierb_if_fold_clight_sound fe ge e (kf_return kf) _ le m t l1a m' o0 H1a) as [l1b H1b].
  destruct (norm_nested_sc_clight_sound fe ge e _ le m t l1b m' o0 H1b) as [l1c H1c].
  apply norm_tierc_self_set_clight_sound in H1c.
  apply norm_tierc_self_set_clight_sound in H1c.
  apply norm_tierc_self_set_clight_sound in H1c.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1c m' o0)) in H1c.
  destruct (norm_tierc_stmt_expr_clight_sound fe ge e (kf_return kf) _ le m t l1c m' o0 vres H1c Hres0)
    as [l2 [o2 [H2 Hres2]]].
  apply norm_tierc4_strip_temp_vol_clight_sound in H2.
  exact (norm_clight_function_tierb3_sound fe ge e kf le m t l2 m' o2 vres H2 Hres2).
Qed.

Definition tierc_dead_if_env_ok (ge : Clight.genv) (e : Clight.env) (kf : clight_function) : Prop :=
  forall le0 m0 ex,
    dead_if_expr_in ex
      (norm_tierc_dead_after_inf_loop_clight
        (norm_tierc_clight_set_inline
          (norm_reassoc_clight
            (norm_clight_stmt_tierc_pre (kf_return kf)
              (norm_clight_stmt_tierb3 (kf_return kf) (kf_body kf)))))) ->
    clight_expr_env_ok ge e le0 m0 ex.

Lemma norm_clight_function_tierc_sound : forall fe ge e kf le m t le' m' out vres,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ptr_var_no_self_alias ge e ->
  tierc_dead_if_env_ok ge e kf ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (kf_body (norm_clight_function_tierc kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hnb Hnsa Hwt Hx Hres.
  unfold norm_clight_function_tierc in Hx; cbn [kf_body] in Hx;
    unfold norm_clight_stmt_tierc in Hx.
  apply norm_tierc7_assign_u32_cast_clight_sound in Hx.
  apply norm_tierc6_const_fold_clight_sound in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out)) in Hx.
  destruct (norm_tierc6_temp_copy_clight_sound fe ge e _ le m t le' m' out Hx) as [ltc Htc].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t ltc m' out)) in Htc.
  destruct (norm_tierc3_ret_arr0_clight_sound fe ge e (kf_return kf) _ le m t ltc m' out Htc vres Hres) as [o0 [Ho0 Hres0]].
  destruct (norm_tierc3_vstore_temp_prop_clight_sound fe ge e _ le m t ltc m' o0 Ho0) as [lv Hlv].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t lv m' o0)) in Hlv.
  destruct (norm_tierc6_ptr_field_predec_clight_sound fe ge e _ le m t lv m' o0 Hnb Hnsa Hlv) as [lp Hlp].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t lp m' o0)) in Hlp.
  apply (norm_tierc6_struct_field_voidcast_clight_sound fe ge e _ le m t lp m' o0 Hnb) in Hlp.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t lp m' o0)) in Hlp.
  apply norm_tierc2_ptr_assign_cast_clight_sound in Hlp.
  destruct (norm_tierc2_dead_var_set_clight_sound fe ge e _ le m t lp m' o0 Hlp) as [l0 H0].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l0 m' o0)) in H0.
  apply norm_tierc_clight_assign_if_sound in H0.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l0 m' o0)) in H0.
  destruct (norm_tierc_cfg_clight_sound fe ge e _ le m t l0 m' o0 Hwt H0) as [l1 H1].
  unfold norm_clight_stmt_tierc_pre in H1.
  apply norm_tierc6_arr_add0_clight_sound in H1.
  destruct (norm_tierc4_set_assign_var_clight_sound fe ge e _ le m t l1 m' o0 H1) as [l1a H1a].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1a m' o0)) in H1a.
  apply norm_tierc7_assign_use_ext_clight_sound in H1a.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1a m' o0)) in H1a.
  apply norm_tierc3_assign_use_clight_sound in H1a.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1a m' o0)) in H1a.
  apply norm_tierc3_if_notbool_clight_sound in H1a.
  apply norm_tierc2_vol_cast_clight_sound in H1a.
  apply norm_tierc2_deref_arr0_stmt_clight_sound in H1a.
  destruct (norm_tierb_if_fold_clight_sound fe ge e (kf_return kf) _ le m t l1a m' o0 H1a) as [l1b H1b].
  destruct (norm_nested_sc_clight_sound fe ge e _ le m t l1b m' o0 H1b) as [l1c H1c].
  apply norm_tierc_self_set_clight_sound in H1c.
  apply norm_tierc_self_set_clight_sound in H1c.
  apply norm_tierc_self_set_clight_sound in H1c.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t l1c m' o0)) in H1c.
  destruct (norm_tierc_stmt_expr_clight_sound fe ge e (kf_return kf) _ le m t l1c m' o0 vres H1c Hres0)
    as [l2 [o2 [H2 Hres2]]].
  apply norm_tierc4_strip_temp_vol_clight_sound in H2.
  exact (norm_clight_function_tierb3_sound fe ge e kf le m t l2 m' o2 vres H2 Hres2).
Qed.

(* ========================================================================= *)
(* 4. End-to-end Tier C function and whole-program soundness theorems        *)
(* ========================================================================= *)

Theorem validate_function_tierc_uncond_sound :
  forall fe ge e le_cil le_cl m cf kf tm' tr le_cil' m' out vres,
  validate_type (cf_return cf) (kf_return kf) = VOk tt ->
  validate_stmt_core nil
    (norm_reassoc_cil (cf_body (norm_cil_function_tierc_uncond cf)))
    (norm_reassoc_clight (kf_body (norm_clight_function_tierc_uncond kf))) = VOk tm' ->
  no_hoisted_set
    (norm_reassoc_cil (cf_body (norm_cil_function_tierc_uncond cf)))
    (norm_reassoc_clight (kf_body (norm_clight_function_tierc_uncond kf))) ->
  temp_env_rel nil le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (cf_body cf)) tr le_cil' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le_cl' out',
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out' /\
    ClightBigstep.outcome_result_value out' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e le_cil le_cl m cf kf tm' tr le_cil' m' out vres Hret Hval Hnh Hrel Hexec Hres.
  apply validate_type_eq in Hret.
  destruct (norm_cil_function_tierc_uncond_sound fe ge e cf le_cil m tr le_cil' m' out vres Hexec Hres)
    as [lc1 [oc1 [Hc1 Hrc1]]].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le_cil m tr lc1 m' oc1)) in Hc1.
  destruct (validate_stmt_core_sound fe ge e le_cil le_cl m nil _ _ tm' tr lc1 m' oc1 Hval Hnh Hrel Hc1)
    as [lk1 [Hk1 _]].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le_cl m tr lk1 m' oc1)) in Hk1.
  rewrite Hret in Hrc1.
  exact (norm_clight_function_tierc_uncond_sound fe ge e kf le_cl m tr lk1 m' oc1 vres Hk1 Hrc1).
Qed.

Theorem validate_function_tierc_sound :
  forall fe ge e le_cil le_cl m cf kf tm' tr le_cil' m' out vres,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ptr_var_no_self_alias ge e ->
  tierc_dead_if_env_ok ge e kf ->
  validate_type (cf_return cf) (kf_return kf) = VOk tt ->
  validate_stmt_core nil
    (norm_reassoc_cil (cf_body (norm_cil_function_tierc cf)))
    (norm_reassoc_clight (kf_body (norm_clight_function_tierc kf))) = VOk tm' ->
  no_hoisted_set
    (norm_reassoc_cil (cf_body (norm_cil_function_tierc cf)))
    (norm_reassoc_clight (kf_body (norm_clight_function_tierc kf))) ->
  temp_env_rel nil le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (cf_body cf)) tr le_cil' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le_cl' out',
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out' /\
    ClightBigstep.outcome_result_value out' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e le_cil le_cl m cf kf tm' tr le_cil' m' out vres Hnb Hnsa Hwt Hret Hval Hnh Hrel Hexec Hres.
  apply validate_type_eq in Hret.
  destruct (norm_cil_function_tierc_sound fe ge e cf le_cil m tr le_cil' m' out vres Hnb Hexec Hres)
    as [lc1 [oc1 [Hc1 Hrc1]]].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le_cil m tr lc1 m' oc1)) in Hc1.
  destruct (validate_stmt_core_sound fe ge e le_cil le_cl m nil _ _ tm' tr lc1 m' oc1 Hval Hnh Hrel Hc1)
    as [lk1 [Hk1 _]].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le_cl m tr lk1 m' oc1)) in Hk1.
  rewrite Hret in Hrc1.
  exact (norm_clight_function_tierc_sound fe ge e kf le_cl m tr lk1 m' oc1 vres Hnb Hnsa Hwt Hk1 Hrc1).
Qed.

Lemma split_matched_cil_fns_props : forall fs1 fs2 matched skipped,
  split_matched_cil_fns fs1 fs2 = Some (matched, skipped) ->
  map snd matched = fs2 /\
  (forall p, In p matched -> In (fst p) fs1 /\ In (snd p) fs2 /\ cf_id (fst p) = kf_id (snd p)) /\
  (forall cf, In cf skipped -> In cf fs1) /\
  (forall cf, In cf fs1 -> In cf (map fst matched) \/ In cf skipped) /\
  (length fs2 <= length fs1)%nat.
Proof.
  induction fs1 as [|f1 tl1 IH]; intros fs2 matched skipped H; destruct fs2 as [|f2 tl2]; simpl in H.
  - inv H; repeat split; simpl; try contradiction; lia.
  - discriminate.
  - destruct (split_matched_cil_fns tl1 nil) as [[m s]|] eqn:Es; [|discriminate]; inv H.
    destruct (IH _ _ _ Es) as [Hm [Hmp [Hsk [Hcov Hlen]]]]; split; [|split; [|split; [|split]]].
    + exact Hm.
    + intros pr Hp; destruct (Hmp pr Hp) as [H1 [H2 H3]]; split; [right; exact H1 | split; [exact H2 | exact H3]].
    + intros cf [<-|Htl]; [left; reflexivity | right; apply Hsk; exact Htl].
    + intros cf [<-|Htl]; [right; left; reflexivity | destruct (Hcov cf Htl) as [H1|H2]; [left; exact H1 | right; right; exact H2]].
    + simpl; lia.
  - destruct (Z.eqb (cf_id f1) (kf_id f2)) eqn:Eid.
    + apply Z.eqb_eq in Eid.
      destruct (split_matched_cil_fns tl1 tl2) as [[m s]|] eqn:Es; [|discriminate]; inv H.
      destruct (IH _ _ _ Es) as [Hm [Hmp [Hsk [Hcov Hlen]]]]; split; [|split; [|split; [|split]]].
      * simpl; f_equal; exact Hm.
      * intros pr [<-|Hp]; simpl; [split; [left; reflexivity | split; [left; reflexivity | exact Eid]]|].
        destruct (Hmp pr Hp) as [H1 [H2 H3]]; split; [right; exact H1 | split; [right; exact H2 | exact H3]].
      * intros cf Hcf; right; apply Hsk; exact Hcf.
      * intros cf [<-|Htl]; simpl; [left; left; reflexivity|].
        destruct (Hcov cf Htl) as [H1|H2]; [left; right; exact H1 | right; exact H2].
      * simpl; lia.
    + destruct (split_matched_cil_fns tl1 (f2 :: tl2)) as [[m s]|] eqn:Es; [|discriminate]; inv H.
      destruct (IH _ _ _ Es) as [Hm [Hmp [Hsk [Hcov Hlen]]]]; split; [|split; [|split; [|split]]].
      * exact Hm.
      * intros pr Hp; destruct (Hmp pr Hp) as [H1 [H2 H3]]; split; [right; exact H1 | split; [exact H2 | exact H3]].
      * intros cf [<-|Htl]; [left; reflexivity | right; apply Hsk; exact Htl].
      * intros cf [<-|Htl]; [right; left; reflexivity|].
        destruct (Hcov cf Htl) as [H1|H2]; [left; exact H1 | right; right; exact H2].
      * simpl in *; lia.
Qed.

Lemma validate_matched_functions_tierb_in : forall ce1 ce2 pairs cf kf,
  validate_matched_functions_tierb ce1 ce2 pairs = VOk tt ->
  In (cf, kf) pairs ->
  validate_function_tierb ce1 ce2 cf kf = VOk tt.
Proof.
  intros ce1 ce2 pairs; induction pairs as [|[f1 f2] tl IH]; intros cf kf Hv Hin; [inversion Hin|].
  simpl in Hv; destruct (validate_function_tierb ce1 ce2 f1 f2) as [[]|] eqn:Hf; [|discriminate].
  destruct Hin as [Heq|Htl]; [inv Heq; exact Hf | exact (IH cf kf Hv Htl)].
Qed.

Lemma norm_clight_fns_for_cil_tierc_length : forall cfs kfs,
  length (norm_clight_fns_for_cil_tierc cfs kfs) = length kfs.
Proof.
  induction cfs as [|cf ctl IH]; intros kfs; destruct kfs as [|kf ktl]; simpl; try reflexivity.
  - f_equal; apply length_map.
  - destruct (Z.eqb (cf_id cf) (kf_id kf)); simpl; [f_equal; apply IH | apply IH].
Qed.

Lemma validate_functions_tierc_sound :
  forall ce1 ce2 main_id public_ids globals fs1 fs2,
  validate_functions_tierc ce1 ce2 main_id public_ids globals fs1 fs2 = VOk tt ->
  exists matched skipped,
    split_matched_cil_fns fs1 fs2 = Some (matched, skipped) /\
    map snd matched = fs2 /\
    (forall cf kf, In (cf, kf) matched -> validate_function_tierb ce1 ce2 cf kf = VOk tt) /\
    (forall cf, In cf skipped ->
       validate_unreferenced_cil_only_static (cf_id cf) main_id public_ids (map fst matched) globals = true).
Proof.
  intros ce1 ce2 main_id public_ids globals fs1 fs2 Hv.
  unfold validate_functions_tierc, vbind in Hv.
  destruct (split_matched_cil_fns fs1 fs2) as [[matched skipped]|] eqn:Es; [|discriminate].
  destruct (validate_matched_functions_tierb ce1 ce2 matched) as [[]|] eqn:Hm; [|discriminate].
  destruct (forallb (fun cf =>
              validate_unreferenced_cil_only_static (cf_id cf) main_id public_ids
                (map fst matched) globals) skipped) eqn:Hsk; [|discriminate].
  exists matched, skipped; repeat split.
  - exact (proj1 (split_matched_cil_fns_props _ _ _ _ Es)).
  - intros cf kf Hin; eapply validate_matched_functions_tierb_in; [exact Hm | exact Hin].
  - intros cf Hin; rewrite forallb_forall in Hsk; exact (Hsk cf Hin).
Qed.

Lemma split_matched_globals_clight_ro_props : forall gs1 gs2 matched skipped,
  split_matched_globals_clight_ro gs1 gs2 = Some (matched, skipped) ->
  map fst matched = gs1 /\
  (forall p, In p matched -> In (fst p) gs1 /\ In (snd p) gs2 /\ gv_id (fst p) = gv_id (snd p)) /\
  (forall g, In g skipped -> In g gs2) /\
  (forall g, In g gs2 -> In g (map snd matched) \/ In g skipped).
Proof.
  intros gs1 gs2; revert gs1; induction gs2 as [|g2 tl2 IH]; intros gs1 matched skipped H;
    destruct gs1 as [|g1 tl1]; simpl in H.
  - inv H; repeat split; simpl; contradiction.
  - discriminate.
  - destruct (split_matched_globals_clight_ro nil tl2) as [[m s]|] eqn:Es; [|discriminate]; inv H.
    destruct (IH nil _ _ Es) as [Hm [Hmp [Hsk Hcov]]]; split; [|split; [|split]].
    + exact Hm.
    + intros pr Hp; destruct (Hmp pr Hp) as [H1 [H2 H3]]; split; [exact H1 | split; [right; exact H2 | exact H3]].
    + intros g [<-|Htl]; [left; reflexivity | right; apply Hsk; exact Htl].
    + intros g [<-|Htl]; [right; left; reflexivity | destruct (Hcov g Htl) as [H1|H2]; [left; exact H1 | right; right; exact H2]].
  - destruct (Z.eqb (gv_id g1) (gv_id g2)) eqn:Eid.
    + apply Z.eqb_eq in Eid.
      destruct (split_matched_globals_clight_ro tl1 tl2) as [[m s]|] eqn:Es; [|discriminate]; inv H.
      destruct (IH tl1 _ _ Es) as [Hm [Hmp [Hsk Hcov]]]; split; [|split; [|split]].
      * simpl; f_equal; exact Hm.
      * intros pr [<-|Hp]; simpl; [split; [left; reflexivity | split; [left; reflexivity | exact Eid]]|].
        destruct (Hmp pr Hp) as [H1 [H2 H3]]; split; [right; exact H1 | split; [right; exact H2 | exact H3]].
      * intros g Hg; right; apply Hsk; exact Hg.
      * intros g [<-|Htl]; simpl; [left; left; reflexivity|].
        destruct (Hcov g Htl) as [H1|H2]; [left; right; exact H1 | right; exact H2].
    + destruct (split_matched_globals_clight_ro (g1 :: tl1) tl2) as [[m s]|] eqn:Es; [|discriminate]; inv H.
      destruct (IH (g1 :: tl1) _ _ Es) as [Hm [Hmp [Hsk Hcov]]]; split; [|split; [|split]].
      * exact Hm.
      * intros pr Hp; destruct (Hmp pr Hp) as [H1 [H2 H3]]; split; [exact H1 | split; [right; exact H2 | exact H3]].
      * intros g [<-|Htl]; [left; reflexivity | right; apply Hsk; exact Htl].
      * intros g [<-|Htl]; [right; left; reflexivity|].
        destruct (Hcov g Htl) as [H1|H2]; [left; exact H1 | right; right; exact H2].
Qed.

Lemma validate_matched_globals_checked_in : forall ptr64 md ce pairs g1 g2,
  validate_matched_globals_checked ptr64 md ce pairs = VOk tt ->
  In (g1, g2) pairs ->
  validate_global_checked ptr64 md ce g1 g2 = VOk tt.
Proof.
  intros ptr64 md ce pairs; induction pairs as [|[a b] tl IH]; intros g1 g2 Hv Hin; [inversion Hin|].
  simpl in Hv; destruct (validate_global_checked ptr64 md ce a b) as [[]|] eqn:Hg; [|discriminate].
  destruct Hin as [Heq|Htl]; [inv Heq; exact Hg | exact (IH g1 g2 Hv Htl)].
Qed.

Lemma validate_globals_tierc_sound : forall ptr64 md ce main_id public_ids kfs gs1 gs2,
  validate_globals_tierc ptr64 md ce main_id public_ids kfs gs1 gs2 = VOk tt ->
  exists matched skipped,
    split_matched_globals_clight_ro gs1 gs2 = Some (matched, skipped) /\
    map fst matched = gs1 /\
    (forall g1 g2, In (g1, g2) matched -> validate_global_checked ptr64 md ce g1 g2 = VOk tt) /\
    (forall g, In g skipped ->
       gv_readonly g = true /\ gv_volatile g = false /\
       validate_unreferenced_clight_only_static (gv_id g) main_id public_ids kfs gs2 = true).
Proof.
  intros ptr64 md ce main_id public_ids kfs gs1 gs2 Hv.
  unfold validate_globals_tierc, vbind in Hv.
  destruct (split_matched_globals_clight_ro gs1 gs2) as [[matched skipped]|] eqn:Es; [|discriminate].
  destruct (validate_matched_globals_checked ptr64 md ce matched) as [[]|] eqn:Hm; [|discriminate].
  destruct (forallb (fun g =>
              gv_readonly g && negb (gv_volatile g) &&
              validate_unreferenced_clight_only_static (gv_id g) main_id public_ids kfs gs2)
            skipped) eqn:Hsk; [|discriminate].
  exists matched, skipped; split; [reflexivity|]; split;
    [exact (proj1 (split_matched_globals_clight_ro_props _ _ _ _ Es))|]; split.
  - intros g1 g2 Hin; eapply validate_matched_globals_checked_in; [exact Hm | exact Hin].
  - intros g Hin; rewrite forallb_forall in Hsk; specialize (Hsk g Hin);
      repeat rewrite andb_true_iff in Hsk; destruct Hsk as [[Hro Hnv] Hun];
      apply negb_true_iff in Hnv; auto.
Qed.

Theorem validate_program_tierc_sound : forall public_ids cp kp,
  validate_program_tierc public_ids cp kp = VOk tt ->
  check_machdep (cp_machdep cp) (kp_target kp) = VOk tt /\
  check_composite_env_list (cp_composites cp) (kp_composites kp) = VOk tt /\
  validate_composites_complete (cp_composites cp) = VOk tt /\
  (exists matched_g skipped_g,
     split_matched_globals_clight_ro (cp_globals cp) (kp_globals kp) = Some (matched_g, skipped_g) /\
     map fst matched_g = cp_globals cp /\
     (forall g1 g2, In (g1, g2) matched_g ->
        validate_global_checked (cc_ptr64 (kp_target kp)) (cp_machdep cp) (cp_composites cp) g1 g2 = VOk tt) /\
     (forall g ge1 ge2, In g skipped_g -> genv_agree_except (gv_id g) ge1 ge2 ->
        gv_readonly g = true /\ gv_volatile g = false /\
        gv_id g > 0 /\ pos_of_z (gv_id g) <> pos_of_z (cp_main cp) /\
        ~ In (pos_of_z (gv_id g)) (map pos_of_z public_ids) /\
        (forall kf0, In kf0 (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp)) ->
           clight_stmt_refs_sym (gv_id g) (kf_body kf0) = false) /\
        (forall g0, In g0 (kp_globals kp) -> forall m b ofs,
           Genv.store_init_data_list ge1 m b ofs (to_init_data_list (gv_init g0)) =
           Genv.store_init_data_list ge2 m b ofs (to_init_data_list (gv_init g0))) /\
        (forall eenv le m e v, clight_expr_refs_sym (gv_id g) e = false ->
           Clight.eval_expr ge1 eenv le m (to_clight_expr e) v ->
           Clight.eval_expr ge2 eenv le m (to_clight_expr e) v))) /\
  cp_main cp > 0 /\ cp_main cp = kp_main kp /\
  exists matched skipped,
    split_matched_cil_fns (map norm_cil_function_tierc (cp_functions cp))
      (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp)) = Some (matched, skipped) /\
    map snd matched = norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp) /\
    (forall cf kf, In (cf, kf) matched ->
       validate_function_tierb (cp_composites cp) (kp_composites kp) cf kf = VOk tt) /\
    (forall cf ge1 ge2, In cf skipped -> genv_agree_except (cf_id cf) ge1 ge2 ->
       cf_id cf > 0 /\ pos_of_z (cf_id cf) <> pos_of_z (cp_main cp) /\
       ~ In (pos_of_z (cf_id cf)) (map pos_of_z public_ids) /\
       (forall cf0, In cf0 (map fst matched) -> cil_stmt_refs_sym (cf_id cf) (cf_body cf0) = false) /\
       (forall g, In g (cp_globals cp) -> forall m b ofs,
          Genv.store_init_data_list ge1 m b ofs (to_init_data_list (gv_init g)) =
          Genv.store_init_data_list ge2 m b ofs (to_init_data_list (gv_init g))) /\
       (forall eenv le m e v, cil_expr_refs_sym (cf_id cf) e = false ->
          Clight.eval_expr ge1 eenv le m (cil_to_clight_expr e) v ->
          Clight.eval_expr ge2 eenv le m (cil_to_clight_expr e) v)).
Proof.
  intros public_ids cp kp Hv.
  unfold validate_program_tierc, norm_cil_program_tierc, norm_clight_prog_for_cil_tierc, vbind in Hv;
    cbn [cp_machdep cp_composites cp_globals cp_functions cp_main
         kp_target kp_composites kp_globals kp_functions kp_main] in Hv.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|] eqn:Hmd; [|discriminate].
  destruct (check_composite_env_list (cp_composites cp) (kp_composites kp)) as [[]|] eqn:Hce; [|discriminate].
  destruct (validate_composites_complete (cp_composites cp)) as [[]|] eqn:Hcc; [|discriminate].
  destruct (validate_globals_tierc (cc_ptr64 (kp_target kp)) (cp_machdep cp)
              (cp_composites cp) (cp_main cp) public_ids
              (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp))
              (cp_globals cp) (kp_globals kp)) as [[]|] eqn:Hgl; [|discriminate].
  destruct (validate_functions_tierc (cp_composites cp) (kp_composites kp) (cp_main cp)
              public_ids (cp_globals cp) (map norm_cil_function_tierc (cp_functions cp))
              (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp))) as [[]|] eqn:Hfn; [|discriminate].
  destruct (Z.gtb (cp_main cp) 0 && Z.eqb (cp_main cp) (kp_main kp)) eqn:Hm; [|discriminate].
  apply andb_true_iff in Hm as [Hmpos Hmeq]; apply Z.gtb_lt in Hmpos; apply Z.eqb_eq in Hmeq.
  destruct (validate_globals_tierc_sound _ _ _ _ _ _ _ _ Hgl) as [mg [sg [Hspg [Hfstg [Hvalg Hskg]]]]].
  destruct (validate_functions_tierc_sound _ _ _ _ _ _ _ Hfn) as [matched [skipped [Hsp [Hsnd [Hval Hsk]]]]].
  repeat split; try assumption.
  - exists mg, sg; split; [exact Hspg | split; [exact Hfstg | split; [exact Hvalg |]]].
    intros g ge1 ge2 Hin Hag; destruct (Hskg g Hin) as [Hro [Hnv Hun]].
    destruct (validate_unreferenced_clight_only_static_sound _ _ _ _ _ _ _ Hun Hag) as [H1 [H2 [H3 [H4 [H5 H6]]]]].
    repeat split; assumption.
  - lia.
  - exists matched, skipped; split; [exact Hsp | split; [exact Hsnd | split; [exact Hval |]]].
    intros cf ge1 ge2 Hin Hag.
    exact (validate_unreferenced_cil_only_static_sound _ _ _ _ _ _ _ (Hsk cf Hin) Hag).
Qed.

Theorem validate_program_tierc_rejects_extra_clight_fn : forall public_ids cp kp,
  (length (cp_functions cp) < length (kp_functions kp))%nat ->
  validate_program_tierc public_ids cp kp <> VOk tt.
Proof.
  intros public_ids cp kp Hlt Hv.
  unfold validate_program_tierc, norm_cil_program_tierc, norm_clight_prog_for_cil_tierc, vbind in Hv;
    cbn [cp_machdep cp_composites cp_globals cp_functions cp_main
         kp_target kp_composites kp_globals kp_functions kp_main] in Hv.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [|discriminate].
  destruct (check_composite_env_list (cp_composites cp) (kp_composites kp)) as [[]|]; [|discriminate].
  destruct (validate_composites_complete (cp_composites cp)) as [[]|]; [|discriminate].
  destruct (validate_globals_tierc (cc_ptr64 (kp_target kp)) (cp_machdep cp)
              (cp_composites cp) (cp_main cp) public_ids
              (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp))
              (cp_globals cp) (kp_globals kp)) as [[]|]; [|discriminate].
  unfold validate_functions_tierc in Hv.
  destruct (split_matched_cil_fns (map norm_cil_function_tierc (cp_functions cp))
              (norm_clight_fns_for_cil_tierc (cp_functions cp) (kp_functions kp)))
    as [[matched skipped]|] eqn:Hsp; [|discriminate].
  pose proof (proj2 (proj2 (proj2 (proj2 (split_matched_cil_fns_props _ _ _ _ Hsp))))) as Hle.
  rewrite length_map, norm_clight_fns_for_cil_tierc_length in Hle; lia.
Qed.
