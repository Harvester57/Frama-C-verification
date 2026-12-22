(** * CilClightTierD: Composed Tier D C99 normalization & validation pipeline
      with CompCert 3.18 bitfields, audited external variadic call sites,
      multi-use temp collapsing, local char[] string-literal init lowering,
      volatile load-copy collapsing, and trivial do-while(0) elimination.

    Dispatches automatically on [bf_ce_has_bitfields]:
    - When a TU has bitfield composites, uses the unconditional
      ([cenv_no_bitfields]-free) Tier C + Tier D normalizer chain so every
      bitfield access stays 100% sound in CompCert 3.18 ClightBigstep.
    - When a TU has no bitfield composites, uses the full Tier C + Tier D
      normalizer chain, strictly preserving all 49 Tier C certified TUs.

    Zero Admitted, zero custom axioms, zero section-scoped variables. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightValidator ValidatorSoundness CilClightTierBPolish CilClightTierBPolish2
  CilClightTierCCfgInit ValidatorTierCCfgInitSound
  CilClightTierC2 CilClightTierC3 CilClightTierC4 CilClightTierC5
  CilClightTierC6 CilClightTierC7 CilClightTierC
  CilClightBitfieldVararg ValidatorTierDBfVaSound
  CilClightTierDNorm CilClightTierDNorm2 CilClightTierDNorm3 CilClightTierDNorm4
  CilClightTierDNorm5 CilClightTierDNorm6 CilClightTierDNorm7.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Bitfield environment presence predicate                                *)
(* ========================================================================= *)

Definition bf_member_is_bitfield (m : bf_member_desc) : bool :=
  match bm_member m with
  | BMember_plain _ _ => false
  | BMember_bitfield _ _ _ _ _ _ => true
  end.

Definition bf_comp_has_bitfield (c : bf_comp_desc) : bool :=
  existsb bf_member_is_bitfield (bcd_members c).

Definition bf_ce_has_bitfields (bf_ce : list bf_comp_desc) : bool :=
  existsb bf_comp_has_bitfield bf_ce.

Fixpoint bf_members_field_is_plain (f : Z) (ms : list bf_member_desc) : bool :=
  match ms with
  | nil => false
  | m :: tl =>
      if Z.eqb (bmember_name (bm_member m)) f then
        match bm_member m with
        | BMember_plain _ _ => true
        | BMember_bitfield _ _ _ _ _ _ => false
        end
      else bf_members_field_is_plain f tl
  end.

Fixpoint bf_field_is_plain (bf_ce : list bf_comp_desc) (cid f : Z) : bool :=
  match bf_ce with
  | nil => false
  | c :: tl =>
      if bcd_is_struct c && Z.eqb (bcd_id c) cid then bf_members_field_is_plain f (bcd_members c)
      else bf_field_is_plain tl cid f
  end.

(* ========================================================================= *)
(* 2. Composed Tier D CIL & Clight normalizers                               *)
(* ========================================================================= *)

Definition norm_cil_stmt_tierd_post (gs : list global_var_desc) (s : cil_stmt)
  : cil_stmt :=
  norm_reassoc_cil
    (norm_tierd_if_set_copy_cil
      (norm_reassoc_cil
        (norm_tierd_uac_strip_int_cast_cil
          (norm_tierd_bool_const_assign_cil
            (norm_tierd_const_chain_cil
              (norm_reassoc_cil
                (norm_tierd_sink_if_vload_cil
                  (norm_reassoc_cil
                    (norm_tierd_vload_copy_cil
                      (norm_reassoc_cil
                        (norm_tierd_call_null_cil
                          (norm_tierd_trivial_loop_cil
                            (norm_reassoc_cil
                              (norm_tierd_local_strlit_init_cil gs s)))))))))))))).

Definition norm_cil_stmt_tierd_uncond (gs : list global_var_desc) (ret_ty : btype)
  (s : cil_stmt) : cil_stmt :=
  norm_cil_stmt_tierd_post gs (norm_cil_stmt_tierc_uncond ret_ty s).

Definition norm_cil_stmt_tierd (gs : list global_var_desc) (ret_ty : btype)
  (s : cil_stmt) : cil_stmt :=
  norm_cil_stmt_tierd_post gs (norm_cil_stmt_tierc ret_ty s).

Definition norm_clight_stmt_tierd_round (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight
    (norm_tierd_const_temp_if_clight
      (norm_reassoc_clight
        (norm_tierd_trivial_loop_clight
          (norm_tierd_notnot_if_clight
            (norm_tierb_const_if_clight
              (norm_tierd_assign_ptr_clight
                (norm_tierd_call_null_clight
                  (norm_tierd_bool_const_assign_clight
                    (norm_tierd_stmt_expr_clight
                      (norm_tierd_expr_fold_clight
                        (norm_tierd_uac_const_clight
                          (norm_reassoc_clight
                            (norm_tierd_multiuse_temp_clight
                              (norm_reassoc_clight
                                (norm_tierd_sink_if_assign_clight
                                  (norm_reassoc_clight
                                    (norm_tierd_self_set_clight
                                      (norm_reassoc_clight
                                        (norm_tierd_call_copy_clight
                                          (norm_reassoc_clight
                                            (norm_tierd_chained_struct_clight
                                              (norm_reassoc_clight
                                                (norm_tierd_chained_assign_clight
                                                  (norm_reassoc_clight
                                                    (norm_tierd_vload_copy_clight
                                                      (norm_reassoc_clight
                                                        (norm_tierd_stmt_expr_clight
                                                          (norm_tierd_self_cast_set_clight
                                                            (norm_reassoc_clight s))))))))))))))))))))))))))))).

Definition norm_clight_stmt_tierd_post (s : clight_stmt) : clight_stmt :=
  norm_reassoc_clight
    (norm_tierc2_ptr_assign_cast_clight
      (norm_clight_stmt_tierd_round
        (norm_clight_stmt_tierd_round s))).

Definition norm_clight_stmt_tierd_post_pf (field_ok : Z -> Z -> bool) (s : clight_stmt)
  : clight_stmt :=
  norm_reassoc_clight
    (norm_tierc2_ptr_assign_cast_clight
      (norm_clight_stmt_tierd_round
        (norm_tierd_chained_ptr_field_clight field_ok
          (norm_reassoc_clight
            (norm_clight_stmt_tierd_round
              (norm_tierd_chained_ptr_field_clight field_ok
                (norm_reassoc_clight
                  (norm_tierd_chained_assign_const_clight
                    (norm_reassoc_clight
                      (norm_tierd_expr_fold_clight
                        (norm_tierd_self_cast_set_clight
                          (norm_reassoc_clight s)))))))))))).

Definition norm_clight_stmt_tierc_uncond_keep_ret (ret_ty : btype) (s : clight_stmt)
  : clight_stmt :=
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
                                (norm_clight_stmt_tierb3_keep_ret ret_ty s))))))))))))))).

Definition norm_clight_stmt_tierd_uncond (ret_ty : btype) (s : clight_stmt)
  : clight_stmt :=
  norm_clight_stmt_tierd_post (norm_clight_stmt_tierc_uncond ret_ty s).

Definition norm_clight_stmt_tierd_uncond_keep_ret (ret_ty : btype) (s : clight_stmt)
  : clight_stmt :=
  norm_clight_stmt_tierd_post (norm_clight_stmt_tierc_uncond_keep_ret ret_ty s).

Definition norm_clight_stmt_tierd (ret_ty : btype) (s : clight_stmt)
  : clight_stmt :=
  norm_clight_stmt_tierd_post (norm_clight_stmt_tierc ret_ty s).

Definition norm_clight_stmt_tierd_keep_ret (ret_ty : btype) (s : clight_stmt)
  : clight_stmt :=
  norm_clight_stmt_tierd_post (norm_clight_stmt_tierc_keep_ret ret_ty s).

Definition norm_cil_function_tierd_uncond (gs : list global_var_desc)
  (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierd_uncond gs (cf_return cf) (cf_body cf)).

Definition norm_cil_function_tierd_full (gs : list global_var_desc)
  (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_cil_stmt_tierd gs (cf_return cf) (cf_body cf)).

Definition norm_cil_function_tierd (has_bf : bool) (gs : list global_var_desc)
  (cf : cil_function) : cil_function :=
  if has_bf then norm_cil_function_tierd_uncond gs cf
  else norm_cil_function_tierd_full gs cf.

Definition norm_clight_function_tierd_uncond (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierd_uncond (kf_return kf) (kf_body kf)).

Definition norm_clight_function_tierd_full (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierd (kf_return kf) (kf_body kf)).

Definition norm_clight_function_tierd (has_bf : bool) (kf : clight_function)
  : clight_function :=
  if has_bf then norm_clight_function_tierd_uncond kf
  else norm_clight_function_tierd_full kf.

Definition norm_clight_fn_for_cil_tierd (has_bf : bool)
  (cf : cil_function) (kf : clight_function) : clight_function :=
  match cf_return cf, kf_return kf with
  | BTstruct _ false, BTvoid =>
      mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
        (if has_bf then norm_clight_stmt_tierd_uncond_keep_ret (kf_return kf) (kf_body kf)
         else norm_clight_stmt_tierd_keep_ret (kf_return kf) (kf_body kf))
  | _, _ => norm_clight_function_tierd has_bf kf
  end.

Fixpoint norm_clight_fns_for_cil_tierd (has_bf : bool)
  (cfs : list cil_function) (kfs : list clight_function) : list clight_function :=
  match cfs, kfs with
  | cf :: ctl, kf :: ktl =>
      if Z.eqb (cf_id cf) (kf_id kf) then
        norm_clight_fn_for_cil_tierd has_bf cf kf :: norm_clight_fns_for_cil_tierd has_bf ctl ktl
      else
        norm_clight_fns_for_cil_tierd has_bf ctl (kf :: ktl)
  | nil, kfs' => map (norm_clight_function_tierd has_bf) kfs'
  | _, nil => nil
  end.

(* ========================================================================= *)
(* 3. Composed Tier D whole-program validator                                *)
(* ========================================================================= *)

Fixpoint validate_matched_globals_checked_bf (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (bf_ce : list bf_comp_desc)
  (pairs : list (global_var_desc * global_var_desc)) : validation_result unit :=
  match pairs with
  | nil => VOk tt
  | (g1, g2) :: tl =>
      vbind (validate_global_checked_bf ptr64 md ce bf_ce g1 g2)
        (fun _ => validate_matched_globals_checked_bf ptr64 md ce bf_ce tl)
  end.

Definition validate_globals_tierd (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (bf_ce : list bf_comp_desc)
  (main_id : Z) (public_ids : list Z) (kfs : list clight_function)
  (gs1 gs2 : list global_var_desc) : validation_result unit :=
  match split_matched_globals_clight_ro gs1 gs2 with
  | None => VErr (GlobalInitMismatch 4)
  | Some (matched, skipped) =>
      vbind (validate_matched_globals_checked_bf ptr64 md ce bf_ce matched) (fun _ =>
        if forallb (fun g =>
             gv_readonly g && negb (gv_volatile g) &&
             validate_unreferenced_clight_only_static (gv_id g) main_id public_ids kfs gs2)
           skipped then
          VOk tt
        else
          VErr (GlobalInitMismatch 4))
  end.

Definition norm_clight_fn_for_cil_tierc_uncond
  (cf : cil_function) (kf : clight_function) : clight_function :=
  match cf_return cf, kf_return kf with
  | BTstruct _ false, BTvoid =>
      mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
        (norm_clight_stmt_tierc_uncond_keep_ret (kf_return kf) (kf_body kf))
  | _, _ => norm_clight_function_tierc_uncond kf
  end.

Definition norm_clight_fn_for_cil_tierd_pf (has_bf : bool) (bf_ce : list bf_comp_desc)
  (cf : cil_function) (kf : clight_function) : clight_function :=
  let field_ok := if has_bf then bf_field_is_plain bf_ce else (fun _ _ => true) in
  let body0 :=
    match cf_return cf, kf_return kf with
    | BTstruct _ false, BTvoid =>
        if has_bf then norm_clight_stmt_tierc_uncond_keep_ret (kf_return kf) (kf_body kf)
        else norm_clight_stmt_tierc_keep_ret (kf_return kf) (kf_body kf)
    | _, _ =>
        if has_bf then norm_clight_stmt_tierc_uncond (kf_return kf) (kf_body kf)
        else norm_clight_stmt_tierc (kf_return kf) (kf_body kf)
    end in
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_clight_stmt_tierd_post_pf field_ok body0).

Definition validate_function_tierd_pair (has_bf : bool) (gs : list global_var_desc)
  (bf_ce1 bf_ce2 : list bf_comp_desc) (va1 va2 : list bfunsig)
  (ce1 ce2 : list comp_desc) (cf : cil_function) (kf : clight_function)
  : validation_result (cil_function * clight_function) :=
  let cf_c := if has_bf then norm_cil_function_tierc_uncond cf else norm_cil_function_tierc cf in
  let kf_c := if has_bf then norm_clight_fn_for_cil_tierc_uncond cf kf
              else norm_clight_fn_for_cil_tierc cf kf in
  match validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf_c kf_c with
  | VOk tt => VOk (cf_c, kf_c)
  | VErr _ =>
      let cf_d := norm_cil_function_tierd has_bf gs cf in
      let kf_d := norm_clight_fn_for_cil_tierd has_bf cf kf in
      match validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf_d kf_d with
      | VOk tt => VOk (cf_d, kf_d)
      | VErr _ =>
          let kf_pf := norm_clight_fn_for_cil_tierd_pf has_bf bf_ce1 cf kf in
          vbind (validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf_d kf_pf)
            (fun _ => VOk (cf_d, kf_pf))
      end
  end.

Fixpoint validate_matched_functions_tierd (has_bf : bool) (gs : list global_var_desc)
  (bf_ce1 bf_ce2 : list bf_comp_desc) (va1 va2 : list bfunsig)
  (ce1 ce2 : list comp_desc) (pairs : list (cil_function * clight_function))
  : validation_result (list (cil_function * clight_function)) :=
  match pairs with
  | nil => VOk nil
  | (cf, kf) :: tl =>
      vbind (validate_function_tierd_pair has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf kf)
        (fun p =>
          vbind (validate_matched_functions_tierd has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 tl)
            (fun rest => VOk (p :: rest)))
  end.

Definition validate_functions_tierd (has_bf : bool)
  (bf_ce1 bf_ce2 : list bf_comp_desc) (va1 va2 : list bfunsig)
  (ce1 ce2 : list comp_desc) (main_id : Z) (public_ids : list Z)
  (globals : list global_var_desc)
  (fs1 : list cil_function) (fs2 : list clight_function)
  : validation_result (list (cil_function * clight_function)) :=
  match split_matched_cil_fns fs1 fs2 with
  | None => VErr (ControlFlowMismatch 12)
  | Some (matched, skipped) =>
      vbind (validate_matched_functions_tierd has_bf globals bf_ce1 bf_ce2 va1 va2 ce1 ce2 matched)
        (fun validated =>
          if forallb (fun cf =>
               validate_unreferenced_cil_only_static (cf_id cf) main_id public_ids
                 (map fst validated) globals) skipped then
            VOk validated
          else
            VErr (ControlFlowMismatch 12))
  end.

Definition validate_program_tierd (public_ids : list Z)
  (bf_ce1 bf_ce2 : list bf_comp_desc) (va1 va2 : list bfunsig)
  (cp : cil_program) (kp : clight_program) : validation_result unit :=
  let has_bf := bf_ce_has_bitfields bf_ce1 in
  vbind (check_machdep (cp_machdep cp) (kp_target kp)) (fun _ =>
  vbind (check_composite_env_list (cp_composites cp) (kp_composites kp)) (fun _ =>
  vbind (check_composite_env_bf bf_ce1 bf_ce2) (fun _ =>
  vbind (check_vararg_sigs_pair va1 va2) (fun _ =>
  vbind (validate_composites_complete (cp_composites cp)) (fun _ =>
  match split_matched_globals_clight_ro (cp_globals cp) (kp_globals kp) with
  | None => VErr (GlobalInitMismatch 4)
  | Some (matched_g, skipped_g) =>
      vbind (validate_matched_globals_checked_bf (cc_ptr64 (kp_target kp)) (cp_machdep cp)
               (cp_composites cp) bf_ce1 matched_g) (fun _ =>
      vbind (validate_functions_tierd has_bf bf_ce1 bf_ce2 va1 va2
               (cp_composites cp) (kp_composites kp) (cp_main cp) public_ids
               (cp_globals cp) (cp_functions cp) (kp_functions kp)) (fun validated =>
        if forallb (fun g =>
             gv_readonly g && negb (gv_volatile g) &&
             validate_unreferenced_clight_only_static (gv_id g) (cp_main cp) public_ids
               (map snd validated) (kp_globals kp)) skipped_g then
          if Z.gtb (cp_main cp) 0 && Z.eqb (cp_main cp) (kp_main kp) then
            VOk tt
          else
            VErr (ControlFlowMismatch 13)
        else
          VErr (GlobalInitMismatch 4)))
  end))))).

(* ========================================================================= *)
(* 4. CompCert 3.18 ClightBigstep Soundness Proofs for Tier D Pipeline       *)
(* ========================================================================= *)

Theorem norm_clight_stmt_tierd_round_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_clight_stmt_tierd_round s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  unfold norm_clight_stmt_tierd_round in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr le' m' out)) in Hx.
  destruct (norm_tierd_const_temp_if_clight_sound fe ge e _ le m tr le' m' out Hx) as [l0 H0].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l0 m' out)) in H0.
  apply norm_tierd_trivial_loop_clight_sound in H0.
  apply norm_tierd_notnot_if_clight_sound in H0.
  apply norm_tierb_const_if_clight_sound in H0.
  apply norm_tierd_assign_ptr_clight_sound in H0.
  apply norm_tierd_call_null_clight_sound in H0.
  apply norm_tierd_bool_const_assign_clight_sound in H0.
  apply norm_tierd_stmt_expr_clight_sound in H0.
  apply norm_tierd_expr_fold_clight_sound in H0.
  apply norm_tierd_uac_const_clight_sound in H0.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l0 m' out)) in H0.
  destruct (norm_tierd_multiuse_temp_clight_sound fe ge e _ le m tr l0 m' out H0) as [l1 H1].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l1 m' out)) in H1.
  destruct (norm_tierd_sink_if_assign_clight_sound fe ge e _ le m tr l1 m' out H1) as [l1b H1b].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l1b m' out)) in H1b.
  destruct (norm_tierd_self_set_clight_sound fe ge e _ le m tr l1b m' out H1b) as [l1ss H1ss].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l1ss m' out)) in H1ss.
  destruct (norm_tierd_call_copy_clight_sound fe ge e _ le m tr l1ss m' out H1ss) as [l1cc H1cc].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l1cc m' out)) in H1cc.
  destruct (norm_tierd_chained_struct_clight_sound fe ge e _ le m tr l1cc m' out H1cc) as [l1c H1c].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l1c m' out)) in H1c.
  destruct (norm_tierd_chained_assign_clight_sound fe ge e _ le m tr l1c m' out H1c) as [l2 H2].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l2 m' out)) in H2.
  destruct (norm_tierd_vload_copy_clight_sound fe ge e _ le m tr l2 m' out H2) as [l3 H3].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l3 m' out)) in H3.
  apply norm_tierd_stmt_expr_clight_sound in H3.
  apply norm_tierd_self_cast_set_clight_sound in H3.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l3 m' out)) in H3.
  exists l3; exact H3.
Qed.

Theorem norm_clight_stmt_tierd_post_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_clight_stmt_tierd_post s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  unfold norm_clight_stmt_tierd_post in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr le' m' out)) in Hx.
  apply norm_tierc2_ptr_assign_cast_clight_sound in Hx.
  destruct (norm_clight_stmt_tierd_round_sound fe ge e _ le m tr le' m' out Hx) as [l1 H1].
  exact (norm_clight_stmt_tierd_round_sound fe ge e _ le m tr l1 m' out H1).
Qed.

Lemma bf_members_field_is_plain_in : forall f ms,
  bf_members_field_is_plain f ms = true ->
  exists d ty, In d ms /\ bm_member d = BMember_plain f ty.
Proof.
  intros f; induction ms as [|m tl IH]; simpl; intro H; [discriminate|].
  destruct (Z.eqb (bmember_name (bm_member m)) f) eqn:E.
  - apply Z.eqb_eq in E.
    destruct (bm_member m) as [fid ty | fid sz sg a w pad] eqn:Em; [|discriminate].
    cbn [bmember_name] in E; subst fid.
    exists m, ty; split; [left; reflexivity | exact Em].
  - destruct (IH H) as [d [ty [Hin Hm]]]; exists d, ty; split; [right; exact Hin | exact Hm].
Qed.

Lemma bf_field_is_plain_in : forall bf_ce cid f,
  bf_field_is_plain bf_ce cid f = true ->
  exists c d ty,
    In c bf_ce /\ bcd_is_struct c = true /\ bcd_id c = cid /\
    In d (bcd_members c) /\ bm_member d = BMember_plain f ty.
Proof.
  induction bf_ce as [|c tl IH]; intros cid f H; simpl in H; [discriminate|].
  destruct (bcd_is_struct c && Z.eqb (bcd_id c) cid) eqn:Ec.
  - apply andb_true_iff in Ec as [Hs Hid]; apply Z.eqb_eq in Hid.
    destruct (bf_members_field_is_plain_in f (bcd_members c) H) as [d [ty [Hdin Hdm]]].
    exists c, d, ty; repeat split; [left; reflexivity | exact Hs | exact Hid | exact Hdin | exact Hdm].
  - destruct (IH cid f H) as [c' [d [ty [Hcin [Hs [Hid [Hdin Hdm]]]]]]].
    exists c', d, ty; repeat split; [right; exact Hcin | exact Hs | exact Hid | exact Hdin | exact Hdm].
Qed.

Theorem bf_field_is_plain_compcert_full : forall bf_ce cce cid f co delta bf,
  check_bf_composite_env_compcert bf_ce cce = VOk tt ->
  Maps.PTree.get (pos_of_z cid) cce = Some co ->
  Ctypes.field_offset cce (pos_of_z f) (Ctypes.co_members co) = Errors.OK (delta, bf) ->
  bf_field_is_plain bf_ce cid f = true ->
  bf = Ctypes.Full.
Proof.
  intros bf_ce cce cid f co delta bf Hce Hget Hfo Hpl.
  destruct (bf_field_is_plain_in bf_ce cid f Hpl) as [c [d [ty [Hcin [Hst [Hcid [Hdin Hdm]]]]]]].
  pose proof (check_bf_composite_env_compcert_in bf_ce cce c Hce Hcin) as Hone.
  unfold check_one_bf_composite_compcert in Hone.
  destruct (bcd_packed c); [discriminate|].
  destruct (Z.gtb (bcd_id c) 0); [|discriminate].
  rewrite Hcid, Hget in Hone.
  rewrite Hst in Hone; destruct (Ctypes.co_su co); [|discriminate].
  destruct (Z.eqb (bcd_sizeof c) (Ctypes.co_sizeof co)); [|discriminate].
  destruct (Z.eqb (bcd_alignof c) (Ctypes.co_alignof co)); [|discriminate].
  pose proof (check_bf_members_against_compcert_in cce true (Ctypes.co_members co)
                (bcd_members c) d Hone Hdin) as [_ Hfull].
  rewrite Hdm in Hfull; rewrite Hfo in Hfull; inversion Hfull; reflexivity.
Qed.

Theorem norm_clight_stmt_tierd_post_pf_sound : forall fe ge e field_ok s le m tr le' m' out,
  ptr_var_no_self_alias ge e ->
  (forall cid f co delta bf,
     Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some co ->
     Ctypes.field_offset (genv_cenv ge) (pos_of_z f) (Ctypes.co_members co) = Errors.OK (delta, bf) ->
     field_ok cid f = true -> bf = Ctypes.Full) ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_clight_stmt_tierd_post_pf field_ok s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  intros fe ge e field_ok s le m tr le' m' out Hnsa Hfo Hx.
  unfold norm_clight_stmt_tierd_post_pf in Hx.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr le' m' out)) in Hx.
  apply norm_tierc2_ptr_assign_cast_clight_sound in Hx.
  destruct (norm_clight_stmt_tierd_round_sound fe ge e _ le m tr le' m' out Hx) as [l1 H1].
  destruct (norm_tierd_chained_ptr_field_clight_sound fe ge e field_ok _ le m tr l1 m' out Hnsa Hfo H1) as [l2 H2].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l2 m' out)) in H2.
  destruct (norm_clight_stmt_tierd_round_sound fe ge e _ le m tr l2 m' out H2) as [l3 H3].
  destruct (norm_tierd_chained_ptr_field_clight_sound fe ge e field_ok _ le m tr l3 m' out Hnsa Hfo H3) as [l4 H4].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l4 m' out)) in H4.
  destruct (norm_tierd_chained_assign_const_clight_sound fe ge e _ le m tr l4 m' out H4) as [l5 H5].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l5 m' out)) in H5.
  apply norm_tierd_expr_fold_clight_sound in H5.
  apply norm_tierd_self_cast_set_clight_sound in H5.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l5 m' out)) in H5.
  exists l5; exact H5.
Qed.

Theorem norm_clight_stmt_tierd_post_pf_compcert_sound : forall fe ge e bf_ce s le m tr le' m' out,
  ptr_var_no_self_alias ge e ->
  check_bf_composite_env_compcert bf_ce (genv_cenv ge) = VOk tt ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (norm_clight_stmt_tierd_post_pf (bf_field_is_plain bf_ce) s)) tr le' m' out ->
  exists le_orig,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig m' out.
Proof.
  intros fe ge e bf_ce s le m tr le' m' out Hnsa Hcc Hx.
  eapply norm_clight_stmt_tierd_post_pf_sound; [exact Hnsa | | exact Hx].
  intros cid f co delta bf Hget Hfo Hpl.
  exact (bf_field_is_plain_compcert_full bf_ce (genv_cenv ge) cid f co delta bf Hcc Hget Hfo Hpl).
Qed.

Theorem norm_cil_stmt_tierd_post_sound : forall fe ge e gs s le m tr le' m' out,
  (forall m0, strlit_globals_mem_ok ge e gs m0) ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le_norm,
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_cil_stmt_tierd_post gs s)) tr le_norm m' out.
Proof.
  intros fe ge e gs s le m tr le' m' out Hgm Hx.
  unfold norm_cil_stmt_tierd_post.
  pose proof (norm_tierd_local_strlit_init_cil_sound fe ge e gs s le m tr le' m' out Hgm Hx) as H1.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr le' m' out)) in H1.
  apply norm_tierd_trivial_loop_cil_sound in H1.
  apply norm_tierd_call_null_cil_sound in H1.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr le' m' out)) in H1.
  destruct (norm_tierd_vload_copy_cil_sound fe ge e _ le m tr le' m' out H1) as [ln1 Hn1].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr ln1 m' out)) in Hn1.
  destruct (norm_tierd_sink_if_vload_cil_sound fe ge e _ le m tr ln1 m' out Hn1) as [ln2 Hn2].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr ln2 m' out)) in Hn2.
  apply norm_tierd_const_chain_cil_sound in Hn2.
  apply norm_tierd_bool_const_assign_cil_sound in Hn2.
  apply norm_tierd_uac_strip_int_cast_cil_sound in Hn2.
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr ln2 m' out)) in Hn2.
  destruct (norm_tierd_if_set_copy_cil_sound fe ge e _ le m tr ln2 m' out Hn2) as [ln3 Hn3].
  exists ln3; apply (proj1 (norm_reassoc_cil_sound fe ge e _ le m tr ln3 m' out)); exact Hn3.
Qed.

Theorem norm_cil_function_tierd_uncond_sound : forall fe ge e gs cf le m t le' m' out vres,
  (forall m0, strlit_globals_mem_ok ge e gs m0) ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (cf_body (norm_cil_function_tierd_uncond gs cf))) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e gs cf le m t le' m' out vres Hgm Hx Hres.
  destruct (norm_cil_function_tierc_uncond_sound fe ge e cf le m t le' m' out vres Hx Hres)
    as [l1 [o1 [H1 Hres1]]].
  destruct (norm_cil_stmt_tierd_post_sound fe ge e gs _ le m t l1 m' o1 Hgm H1) as [l2 H2].
  exists l2, o1; split; [exact H2 | exact Hres1].
Qed.

Theorem norm_clight_function_tierd_uncond_sound : forall fe ge e kf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (kf_body (norm_clight_function_tierd_uncond kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
    ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hx Hres.
  unfold norm_clight_function_tierd_uncond in Hx; cbn [kf_body] in Hx;
    unfold norm_clight_stmt_tierd_uncond in Hx.
  destruct (norm_clight_stmt_tierd_post_sound fe ge e _ le m t le' m' out Hx) as [l1 H1].
  exact (norm_clight_function_tierc_uncond_sound fe ge e kf le m t l1 m' out vres H1 Hres).
Qed.

Theorem validate_function_tierd_uncond_sound :
  forall fe ge e gs le_cil le_cl m cf kf tm' tr le_cil' m' out vres,
  (forall m0, strlit_globals_mem_ok ge e gs m0) ->
  validate_type (cf_return cf) (kf_return kf) = VOk tt ->
  validate_stmt_core nil
    (norm_reassoc_cil (cf_body (norm_cil_function_tierd_uncond gs cf)))
    (norm_reassoc_clight (kf_body (norm_clight_function_tierd_uncond kf))) = VOk tm' ->
  no_hoisted_set
    (norm_reassoc_cil (cf_body (norm_cil_function_tierd_uncond gs cf)))
    (norm_reassoc_clight (kf_body (norm_clight_function_tierd_uncond kf))) ->
  temp_env_rel nil le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (cf_body cf)) tr le_cil' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le_cl' out',
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (kf_body kf)) tr le_cl' m' out' /\
    ClightBigstep.outcome_result_value out' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e gs le_cil le_cl m cf kf tm' tr le_cil' m' out vres Hgm Hret Hval Hnh Hrel Hexec Hres.
  apply validate_type_eq in Hret.
  destruct (norm_cil_function_tierd_uncond_sound fe ge e gs cf le_cil m tr le_cil' m' out vres Hgm Hexec Hres)
    as [lc1 [oc1 [Hc1 Hrc1]]].
  apply (proj1 (norm_reassoc_cil_sound fe ge e _ le_cil m tr lc1 m' oc1)) in Hc1.
  destruct (validate_stmt_core_sound fe ge e le_cil le_cl m nil _ _ tm' tr lc1 m' oc1 Hval Hnh Hrel Hc1)
    as [lk1 [Hk1 _]].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le_cl m tr lk1 m' oc1)) in Hk1.
  rewrite Hret in Hrc1.
  exact (norm_clight_function_tierd_uncond_sound fe ge e kf le_cl m tr lk1 m' oc1 vres Hk1 Hrc1).
Qed.

(* ========================================================================= *)
(* 5. Whole-Program Tier D Soundness & Fail-Closed Properties                *)
(* ========================================================================= *)

Lemma norm_clight_fns_for_cil_tierd_length : forall has_bf cfs kfs,
  length (norm_clight_fns_for_cil_tierd has_bf cfs kfs) = length kfs.
Proof.
  intros has_bf; induction cfs as [|cf ctl IH]; intros kfs; destruct kfs as [|kf ktl]; simpl; try reflexivity.
  - f_equal; apply length_map.
  - destruct (Z.eqb (cf_id cf) (kf_id kf)); simpl; [f_equal; apply IH | apply IH].
Qed.

Lemma validate_matched_globals_checked_bf_in : forall ptr64 md ce bf_ce pairs g1 g2,
  validate_matched_globals_checked_bf ptr64 md ce bf_ce pairs = VOk tt ->
  In (g1, g2) pairs ->
  validate_global_checked_bf ptr64 md ce bf_ce g1 g2 = VOk tt.
Proof.
  intros ptr64 md ce bf_ce pairs; induction pairs as [|[a b] tl IH]; intros g1 g2 Hv Hin; [inversion Hin|].
  simpl in Hv; destruct (validate_global_checked_bf ptr64 md ce bf_ce a b) as [[]|] eqn:Hg; [|discriminate].
  destruct Hin as [Heq|Htl]; [inversion Heq; subst; exact Hg | exact (IH g1 g2 Hv Htl)].
Qed.

Lemma validate_function_tierd_pair_ok :
  forall has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf kf cf' kf',
  validate_function_tierd_pair has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf kf = VOk (cf', kf') ->
  validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf' kf' = VOk tt /\
  ((cf' = (if has_bf then norm_cil_function_tierc_uncond cf else norm_cil_function_tierc cf) /\
    kf' = (if has_bf then norm_clight_fn_for_cil_tierc_uncond cf kf else norm_clight_fn_for_cil_tierc cf kf)) \/
   (cf' = norm_cil_function_tierd has_bf gs cf /\
    (kf' = norm_clight_fn_for_cil_tierd has_bf cf kf \/
     kf' = norm_clight_fn_for_cil_tierd_pf has_bf bf_ce1 cf kf))).
Proof.
  intros has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf kf cf' kf' H.
  unfold validate_function_tierd_pair in H.
  destruct (validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 _ _) as [[]|] eqn:Hc.
  - inversion H; subst; split; [exact Hc | left; split; reflexivity].
  - destruct (validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2
                (norm_cil_function_tierd has_bf gs cf)
                (norm_clight_fn_for_cil_tierd has_bf cf kf)) as [[]|] eqn:Hd.
    + inversion H; subst; split; [exact Hd | right; split; [reflexivity | left; reflexivity]].
    + unfold vbind in H.
      destruct (validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2
                  (norm_cil_function_tierd has_bf gs cf)
                  (norm_clight_fn_for_cil_tierd_pf has_bf bf_ce1 cf kf)) as [[]|] eqn:Hp; [|discriminate].
      inversion H; subst; split; [exact Hp | right; split; [reflexivity | right; reflexivity]].
Qed.

Lemma validate_matched_functions_tierd_in :
  forall has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 pairs validated cf' kf',
  validate_matched_functions_tierd has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 pairs = VOk validated ->
  In (cf', kf') validated ->
  validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf' kf' = VOk tt.
Proof.
  intros has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 pairs;
    induction pairs as [|[f1 f2] tl IH]; intros validated cf' kf' Hv Hin; simpl in Hv.
  - inversion Hv; subst; inversion Hin.
  - unfold vbind in Hv.
    destruct (validate_function_tierd_pair has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 f1 f2)
      as [[c1 k1]|] eqn:Hp; [|discriminate].
    destruct (validate_matched_functions_tierd has_bf gs bf_ce1 bf_ce2 va1 va2 ce1 ce2 tl)
      as [rest|] eqn:Hr; [|discriminate].
    inversion Hv; subst; destruct Hin as [Heq|Htl].
    + inversion Heq; subst; exact (proj1 (validate_function_tierd_pair_ok _ _ _ _ _ _ _ _ _ _ _ _ Hp)).
    + exact (IH rest cf' kf' eq_refl Htl).
Qed.

Theorem validate_program_tierd_sound : forall public_ids bf_ce1 bf_ce2 va1 va2 cp kp,
  validate_program_tierd public_ids bf_ce1 bf_ce2 va1 va2 cp kp = VOk tt ->
  check_machdep (cp_machdep cp) (kp_target kp) = VOk tt /\
  check_composite_env_list (cp_composites cp) (kp_composites kp) = VOk tt /\
  check_composite_env_bf bf_ce1 bf_ce2 = VOk tt /\
  check_vararg_sigs_pair va1 va2 = VOk tt /\
  validate_composites_complete (cp_composites cp) = VOk tt /\
  cp_main cp > 0 /\ cp_main cp = kp_main kp /\
  (exists matched_g skipped_g,
     split_matched_globals_clight_ro (cp_globals cp) (kp_globals kp) = Some (matched_g, skipped_g) /\
     map fst matched_g = cp_globals cp /\
     (forall g1 g2, In (g1, g2) matched_g ->
        validate_global_checked_bf (cc_ptr64 (kp_target kp)) (cp_machdep cp)
          (cp_composites cp) bf_ce1 g1 g2 = VOk tt)) /\
  (exists matched_f skipped_f validated_f,
     split_matched_cil_fns (cp_functions cp) (kp_functions kp) = Some (matched_f, skipped_f) /\
     map snd matched_f = kp_functions kp /\
     validate_matched_functions_tierd (bf_ce_has_bitfields bf_ce1) (cp_globals cp)
       bf_ce1 bf_ce2 va1 va2 (cp_composites cp) (kp_composites kp) matched_f = VOk validated_f /\
     (forall cf kf, In (cf, kf) validated_f ->
        validate_function_bf_va bf_ce1 bf_ce2 va1 va2
          (cp_composites cp) (kp_composites kp) cf kf = VOk tt)).
Proof.
  intros public_ids bf_ce1 bf_ce2 va1 va2 cp kp Hv.
  unfold validate_program_tierd, vbind in Hv.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|] eqn:Hmd; [|discriminate].
  destruct (check_composite_env_list (cp_composites cp) (kp_composites kp)) as [[]|] eqn:Hce; [|discriminate].
  destruct (check_composite_env_bf bf_ce1 bf_ce2) as [[]|] eqn:Hbf; [|discriminate].
  destruct (check_vararg_sigs_pair va1 va2) as [[]|] eqn:Hva; [|discriminate].
  destruct (validate_composites_complete (cp_composites cp)) as [[]|] eqn:Hcc; [|discriminate].
  destruct (split_matched_globals_clight_ro (cp_globals cp) (kp_globals kp))
    as [[mg sg]|] eqn:Hspg; [|discriminate].
  destruct (validate_matched_globals_checked_bf (cc_ptr64 (kp_target kp)) (cp_machdep cp)
              (cp_composites cp) bf_ce1 mg) as [[]|] eqn:Hmg; [|discriminate].
  unfold validate_functions_tierd, vbind in Hv.
  destruct (split_matched_cil_fns (cp_functions cp) (kp_functions kp))
    as [[mf sf]|] eqn:Hspf; [|discriminate].
  destruct (validate_matched_functions_tierd (bf_ce_has_bitfields bf_ce1) (cp_globals cp)
              bf_ce1 bf_ce2 va1 va2 (cp_composites cp) (kp_composites kp) mf)
    as [vf|] eqn:Hmf; [|discriminate].
  destruct (forallb _ sf); [|discriminate].
  destruct (forallb _ sg); [|discriminate].
  destruct (Z.gtb (cp_main cp) 0 && Z.eqb (cp_main cp) (kp_main kp)) eqn:Hm; [|discriminate].
  apply andb_true_iff in Hm as [Hmpos Hmeq]; apply Z.gtb_lt in Hmpos; apply Z.eqb_eq in Hmeq.
  repeat split; try assumption; try lia.
  - exists mg, sg; repeat split; try exact Hspg.
    + exact (proj1 (split_matched_globals_clight_ro_props _ _ _ _ Hspg)).
    + intros g1 g2 Hin; eapply validate_matched_globals_checked_bf_in; [exact Hmg | exact Hin].
  - exists mf, sf, vf; repeat split; try exact Hspf; try exact Hmf.
    + exact (proj1 (split_matched_cil_fns_props _ _ _ _ Hspf)).
    + intros cf kf Hin; eapply validate_matched_functions_tierd_in; [exact Hmf | exact Hin].
Qed.

Theorem validate_program_tierd_rejects_extra_clight_fn : forall public_ids bf_ce1 bf_ce2 va1 va2 cp kp,
  (length (cp_functions cp) < length (kp_functions kp))%nat ->
  validate_program_tierd public_ids bf_ce1 bf_ce2 va1 va2 cp kp <> VOk tt.
Proof.
  intros public_ids bf_ce1 bf_ce2 va1 va2 cp kp Hlt Hv.
  destruct (validate_program_tierd_sound _ _ _ _ _ _ _ Hv) as [_ [_ [_ [_ [_ [_ [_ [_ [mf [sf [vf [Hsp _]]]]]]]]]]]].
  pose proof (proj2 (proj2 (proj2 (proj2 (split_matched_cil_fns_props _ _ _ _ Hsp))))) as Hle.
  lia.
Qed.
