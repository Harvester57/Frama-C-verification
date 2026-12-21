(** * CilClightBridgeApi: Clean extractable API surface for CilClightBridge_core.

    Exposes every decidable checker, layout query, and diagnostic encoder
    needed by cil_clight_validator.exe and fc-certc. *)

From Stdlib Require Import ZArith Lia Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightNormalize CilClightValidator
  MultiTuIdExtern MultiTuLink CilClightExprNorm CilClightStmtNorm
  CilClightTierBNorm CilClightNestedSc CilClightPreInc CilClightTierBPolish
  CilClightTierBPolish2 CilClightTierCExpr CilClightTierCCfgInit CilClightTierC
  CilClightBitfieldVararg CilClightTierDNorm CilClightTierDNorm2 CilClightTierD
  CertifiedEvaDomain CertifiedEvaMemSound
  CertifiedEvaChecker CertifiedEvaFlowChecker
  CertifiedEvaRelState CertifiedEvaRelTransfer
  CertifiedEvaListPool CertifiedEvaListTransfer
  CertifiedEvaRelChecker CertifiedEvaRelCheckerSound
  CertifiedEvaLower.

Import ListNotations.
Open Scope Z_scope.

Definition api_x86_64_cil_machdep : cil_machdep :=
  x86_64_linux_cil_machdep.

Definition api_x86_64_compcert_cfg : compcert_target_cfg :=
  x86_64_linux_compcert_cfg.

Definition api_aarch64_cil_machdep : cil_machdep :=
  aarch64_linux_cil_machdep.

Definition api_aarch64_compcert_cfg : compcert_target_cfg :=
  aarch64_linux_compcert_cfg.

Definition api_riscv64_cil_machdep : cil_machdep :=
  riscv64_linux_cil_machdep.

Definition api_riscv64_compcert_cfg : compcert_target_cfg :=
  riscv64_linux_compcert_cfg.

Definition api_error_code (e : bridge_error) : Z :=
  bridge_error_code e.

Definition api_error_detail (e : bridge_error) : Z :=
  bridge_error_detail e.

Definition api_check_machdep (md : cil_machdep) (cfg : compcert_target_cfg)
  : validation_result unit :=
  check_machdep md cfg.

Definition api_check_composite_env (ce1 ce2 : list comp_desc)
  : validation_result unit :=
  check_composite_env_list ce1 ce2.

Definition api_cil_sizeof (md : cil_machdep) (ce : list comp_desc) (t : btype) : Z :=
  cil_sizeof_type md ce t.

Definition api_cil_alignof (md : cil_machdep) (ce : list comp_desc) (t : btype) : Z :=
  cil_alignof_type md ce t.

Definition api_validate_type (t1 t2 : btype) : validation_result unit :=
  validate_type t1 t2.

Definition api_validate_lval (tm : temp_map) (lv : cil_lval) (ke : clight_expr)
  : validation_result unit :=
  validate_lval tm lv ke.

Definition norm_clight_fn_for_cil (cf : cil_function) (kf : clight_function)
  : clight_function :=
  norm_clight_fn_for_cil_tierc cf kf.

Definition norm_clight_fns_for_cil (cfs : list cil_function) (kfs : list clight_function)
  : list clight_function :=
  norm_clight_fns_for_cil_tierc cfs kfs.

Definition norm_clight_prog_for_cil (cp : cil_program) (kp : clight_program)
  : clight_program :=
  norm_clight_prog_for_cil_tierc cp kp.

Definition api_validate_expr (tm : temp_map) (ce : cil_expr) (ke : clight_expr)
  : validation_result unit :=
  validate_expr tm (norm_cil_expr_tierc ce) (norm_clight_expr_tierc ke).

Definition api_validate_stmt (tm : temp_map) (cs : cil_stmt) (ks : clight_stmt)
  : validation_result temp_map :=
  validate_stmt tm (norm_cil_stmt_tierc BTvoid cs) (norm_clight_stmt_tierc BTvoid ks).

Definition api_validate_global (g1 g2 : global_var_desc) : validation_result unit :=
  validate_global g1 g2.

Definition api_validate_function (cf : cil_function) (kf : clight_function)
  : validation_result unit :=
  validate_function_tierb nil nil (norm_cil_function_tierc cf) (norm_clight_fn_for_cil cf kf).

Definition api_validate_program (cp : cil_program) (kp : clight_program)
  : validation_result unit :=
  validate_program_tierb (norm_cil_program_tierc cp) (norm_clight_prog_for_cil cp kp).

Definition api_validate_program_tierc (public_ids : list Z)
  (cp : cil_program) (kp : clight_program) : validation_result unit :=
  validate_program_tierc public_ids cp kp.

Definition api_validate_unreferenced_cil_only_static
  (f_id main_id : Z) (public_ids : list Z) (validated_fns : list cil_function)
  (globals : list global_var_desc) : bool :=
  validate_unreferenced_cil_only_static f_id main_id public_ids
    (map norm_cil_function_tierc validated_fns) globals.

Fixpoint check_all_tus_valid_tierb (md0 : cil_machdep) (cfg0 : compcert_target_cfg)
  (main0 : Z) (tus : list tu_unit) : validation_result unit :=
  match tus with
  | nil => VOk tt
  | u :: tl =>
      if negb (cil_machdep_eqb (cp_machdep (tu_cil u)) md0) then
        VErr (MachdepMismatch 91)
      else if negb (compcert_target_cfg_eqb (kp_target (tu_clight u)) cfg0) then
        VErr (MachdepMismatch 92)
      else if negb (Z.eqb (cp_main (tu_cil u)) main0) then
        VErr (ControlFlowMismatch 91)
      else
        vbind (api_validate_program_tierc (map ss_id (tu_exports u)) (tu_cil u) (tu_clight u)) (fun _ =>
          vbind (check_exports_match_tu (tu_cil u) (tu_exports u)) (fun _ =>
            check_all_tus_valid_tierb md0 cfg0 main0 tl))
  end.

Definition api_validate_multi_tu (whitelist : list sym_sig) (tus : list tu_unit)
  : validation_result unit :=
  match tus with
  | nil => VErr (ControlFlowMismatch 90)
  | u0 :: _ =>
      let md0 := cp_machdep (tu_cil u0) in
      let cfg0 := kp_target (tu_clight u0) in
      let main0 := cp_main (tu_cil u0) in
      let all_exps := flat_map tu_exports tus in
      vbind (check_all_tus_valid_tierb md0 cfg0 main0 tus) (fun _ =>
        vbind (check_all_composites_compat tus) (fun _ =>
          vbind (check_no_dup_exports all_exps) (fun _ =>
            check_all_imports_resolved all_exps whitelist tus)))
  end.

Definition api_check_id_bijection (err_ctor : Z -> bridge_error)
  (tbl : list id_binding) : validation_result unit :=
  check_id_bijection err_ctor tbl.

Definition api_check_tu_id_agreement (err_ctor : Z -> bridge_error)
  (global_tbl tu_tbl : list id_binding) : validation_result unit :=
  check_tu_id_agreement err_ctor global_tbl tu_tbl.

Definition api_check_tu_ids_covered (global_syms global_comps : list id_binding)
  (tus : list tu_unit) : validation_result unit :=
  check_tu_ids_covered global_syms global_comps tus.

Definition api_validate_extern_spec_table (global_syms : list id_binding)
  (specs : list extern_spec_entry) : validation_result (list sym_sig) :=
  validate_extern_spec_table global_syms specs.

Definition api_validate_multi_tu_checked
  (global_syms global_comps : list id_binding)
  (tu_sym_tbls tu_comp_tbls : list (list id_binding))
  (extern_specs : list extern_spec_entry)
  (tus : list tu_unit) : validation_result unit :=
  vbind (check_id_bijection CrossTuInterfaceMismatch global_syms) (fun _ =>
  vbind (check_id_bijection CrossTuCompositeMismatch global_comps) (fun _ =>
  vbind (check_tu_id_tables CrossTuInterfaceMismatch global_syms tu_sym_tbls tus) (fun _ =>
  vbind (check_tu_id_tables CrossTuCompositeMismatch global_comps tu_comp_tbls tus) (fun _ =>
  vbind (check_tu_ids_covered global_syms global_comps tus) (fun _ =>
  vbind (validate_extern_spec_table global_syms extern_specs) (fun wl =>
    api_validate_multi_tu wl tus)))))).

Definition api_norm_cil_body (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_cil_stmt_tierc ret_ty s.

Definition api_norm_clight_body (s : clight_stmt) : clight_stmt :=
  norm_clight_body s.

Definition api_abs_eval_expr (ae : abs_env) (ke : clight_expr) : abs_val :=
  abs_eval_expr ae ke.

Definition api_abs_expr_ub_free (ae : abs_env) (ke : clight_expr) : bool :=
  abs_expr_ub_free ae ke.

Definition api_check_cfg_fixpoint (f : cfg_func) (inv : inv_map)
  : validation_result unit :=
  check_cfg_fixpoint f inv.

Definition api_check_cfg_fixpoint_ext (f : cfg_func) (slots : list mem_slot_inv)
  (callees : list callee_summary) (inv : inv_map) : validation_result unit :=
  check_cfg_fixpoint_ext f slots callees inv.

Definition api_check_cfg_module (entries : list cfg_module_entry)
  : validation_result unit :=
  check_cfg_module entries.

Definition api_check_cfg_fixpoint_flow (f : cfg_func) (init_slots : list flow_slot)
  (callees : list callee_summary) (inv : flow_inv_map) : validation_result unit :=
  check_cfg_fixpoint_flow f init_slots callees inv.

Definition api_check_cfg_module_flow (entries : list cfg_flow_module_entry)
  : validation_result unit :=
  check_cfg_module_flow entries.

Definition api_check_cfg_fixpoint_rel (f : cfg_func) (init_st : rel_state)
  (plans : alloc_plan_map) (callees : list rel_callee_summary) (inv : rel_inv_map)
  : validation_result unit :=
  check_cfg_fixpoint_rel f init_st plans callees inv.

Definition api_check_cfg_module_rel (entries : list cfg_rel_module_entry)
  : validation_result unit :=
  check_cfg_module_rel entries.

Definition api_collect_addr_taken_stmt (s : clight_stmt) : list Z :=
  collect_addr_taken_stmt s.

Definition api_lower_clight_function (cfg : lower_config) (entry_env : abs_env)
  (kf : clight_function) : validation_result cfg_func :=
  lower_clight_function cfg entry_env kf.

(* Tier A C99 validator & audited Stage 48 libc extern catalogue wrappers *)

Definition api_validate_strlit (s1 s2 : strlit_desc) : validation_result unit :=
  validate_strlit s1 s2.

Definition api_validate_strlit_list (ss1 ss2 : list strlit_desc)
  : validation_result unit :=
  validate_strlit_list ss1 ss2.

Definition api_validate_strlit_global (g1 g2 : global_var_desc)
  : validation_result unit :=
  validate_strlit_global g1 g2.

Definition api_validate_extern_array_decl (g1 g2 : global_var_desc)
  : validation_result unit :=
  validate_extern_array_decl g1 g2.

Definition api_validate_union_global (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (g1 g2 : global_var_desc) : validation_result unit :=
  validate_union_global ptr64 md ce g1 g2.

Definition api_stage48_audited_libc_catalogue (ptr64 char_signed : bool)
  (file_cid : Z) : list audited_libc_template :=
  stage48_audited_libc_catalogue ptr64 char_signed file_cid.

Definition api_lookup_audited_libc_template (ptr64 char_signed : bool)
  (file_cid : Z) (nm : list Z) : option audited_libc_template :=
  lookup_audited_libc_template ptr64 char_signed file_cid nm.

Definition api_validate_extern_spec_table_audited (ptr64 char_signed : bool)
  (file_cid : Z) (global_syms : list id_binding) (specs : list extern_spec_entry)
  : validation_result (list sym_sig) :=
  validate_extern_spec_table_audited ptr64 char_signed file_cid global_syms specs.

(* Tier B C99 validator wrappers *)

Definition api_validate_indirect_call_sig (t_cil t_clight : btype)
  : validation_result unit :=
  validate_indirect_call_sig t_cil t_clight.

Definition api_validate_struct_pass_param (ce_cil ce_clight : list comp_desc)
  (t_cil t_clight : btype) : validation_result unit :=
  validate_struct_pass_param ce_cil ce_clight t_cil t_clight.

Definition api_validate_struct_return_lowering (ce_cil ce_clight : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  validate_struct_return_lowering ce_cil ce_clight
    (norm_cil_function_tierc cf) (norm_clight_fn_for_cil cf kf).

Definition api_validate_wstrlit_global (g1 g2 : global_var_desc)
  : validation_result unit :=
  validate_wstrlit_global g1 g2.

(* Tier D C99 bitfield, audited variadic extern, and normalizer wrappers *)

Definition api_check_bf_member_wf (m : bf_member_desc) : validation_result unit :=
  check_bf_member_wf m.

Definition api_check_composite_env_bf (ce1 ce2 : list bf_comp_desc)
  : validation_result unit :=
  check_composite_env_bf ce1 ce2.

Definition api_validate_bf_access (ce1 ce2 : list bf_comp_desc) (base_ty : btype)
  (f1 f2 : Z) (ty1 ty2 : btype) : validation_result unit :=
  validate_bf_access ce1 ce2 base_ty f1 f2 ty1 ty2.

Definition api_validate_expr_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (ce : cil_expr) (ke : clight_expr) : validation_result unit :=
  validate_expr_bf ce1 ce2 tm ce ke.

Definition api_validate_lval_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (lv : cil_lval) (ke : clight_expr) : validation_result unit :=
  validate_lval_bf ce1 ce2 tm lv ke.

Definition api_tierd_audited_vararg_libc_catalogue (ptr64 char_signed : bool)
  (file_cid : Z) : list audited_vararg_libc_template :=
  tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid.

Definition api_lookup_audited_vararg_libc_template (ptr64 char_signed : bool)
  (file_cid : Z) (nm : list Z) : option audited_vararg_libc_template :=
  lookup_audited_vararg_libc_template ptr64 char_signed file_cid nm.

Definition api_validate_vararg_extern_table_audited (ptr64 char_signed : bool)
  (file_cid : Z) (global_syms : list id_binding)
  (specs : list vararg_extern_spec_entry) : validation_result (list bfunsig) :=
  validate_vararg_extern_table_audited ptr64 char_signed file_cid global_syms specs.

Definition api_check_vararg_sigs_pair (va1 va2 : list bfunsig)
  : validation_result unit :=
  check_vararg_sigs_pair va1 va2.

Definition api_validate_vararg_call_bf (ce1 ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (tm : temp_map)
  (ret1 : option Z) (fn1 : cil_expr) (args1 : list cil_expr)
  (ret2 : option Z) (fn2 : clight_expr) (args2 : list clight_expr)
  : validation_result temp_map :=
  validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2.

Definition api_validate_function_bf_va (bf_ce1 bf_ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (ce1 ce2 : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce1 ce2 cf kf.

Definition api_validate_program_tierd (public_ids : list Z)
  (bf_ce1 bf_ce2 : list bf_comp_desc) (va1 va2 : list bfunsig)
  (cp : cil_program) (kp : clight_program) : validation_result unit :=
  validate_program_tierd public_ids bf_ce1 bf_ce2 va1 va2 cp kp.

Definition api_validate_multi_tu_checked_vararg (ptr64 char_signed : bool)
  (file_cid : Z) (global_syms global_comps : list id_binding)
  (tu_sym_tbls tu_comp_tbls : list (list id_binding))
  (extern_specs : list extern_spec_entry)
  (vararg_specs : list vararg_extern_spec_entry)
  (tus : list tu_unit) : validation_result (list bfunsig) :=
  validate_multi_tu_checked_vararg ptr64 char_signed file_cid
    global_syms global_comps tu_sym_tbls tu_comp_tbls extern_specs vararg_specs tus.

Definition api_norm_cil_stmt_tierd (gs : list global_var_desc)
  (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_cil_stmt_tierd gs ret_ty s.

Definition api_norm_clight_stmt_tierd (ret_ty : btype) (s : clight_stmt)
  : clight_stmt :=
  norm_clight_stmt_tierd ret_ty s.

(* API faithfulness theorems (Closed under global context) *)

Theorem api_check_machdep_x86_64 :
  api_check_machdep api_x86_64_cil_machdep api_x86_64_compcert_cfg = VOk tt.
Proof.
  reflexivity.
Qed.

Theorem api_check_machdep_aarch64 :
  api_check_machdep api_aarch64_cil_machdep api_aarch64_compcert_cfg = VOk tt.
Proof.
  reflexivity.
Qed.

Theorem api_check_machdep_riscv64 :
  api_check_machdep api_riscv64_cil_machdep api_riscv64_compcert_cfg = VOk tt.
Proof.
  reflexivity.
Qed.

Lemma check_all_tus_valid_tierb_in : forall md0 cfg0 main0 tus u,
  check_all_tus_valid_tierb md0 cfg0 main0 tus = VOk tt ->
  In u tus ->
  api_validate_program_tierc (map ss_id (tu_exports u)) (tu_cil u) (tu_clight u) = VOk tt.
Proof.
  induction tus as [|hd tl IH]; intros u H Hin; [inversion Hin|].
  simpl in H.
  destruct (cil_machdep_eqb (cp_machdep (tu_cil hd)) md0); [|discriminate].
  destruct (compcert_target_cfg_eqb (kp_target (tu_clight hd)) cfg0); [|discriminate].
  destruct (Z.eqb (cp_main (tu_cil hd)) main0); [|discriminate].
  destruct (api_validate_program_tierc (map ss_id (tu_exports hd)) (tu_cil hd) (tu_clight hd))
    as [[]|] eqn:Hp; [|discriminate].
  destruct (check_exports_match_tu (tu_cil hd) (tu_exports hd)) as [[]|]; [|discriminate].
  destruct Hin as [<- | Htl]; [exact Hp | apply IH; assumption].
Qed.

Theorem api_validate_multi_tu_checks_each_tu : forall wl tus u,
  api_validate_multi_tu wl tus = VOk tt ->
  In u tus ->
  api_validate_program_tierc (map ss_id (tu_exports u)) (tu_cil u) (tu_clight u) = VOk tt.
Proof.
  intros wl [|u0 tl] u Hchk Hin; [inversion Hin|].
  unfold api_validate_multi_tu, vbind in Hchk.
  destruct (check_all_tus_valid_tierb _ _ _ (u0 :: tl)) as [[]|] eqn:Hall; [|discriminate].
  eapply check_all_tus_valid_tierb_in; [exact Hall | exact Hin].
Qed.

Theorem api_validate_type_sound : forall t1 t2,
  api_validate_type t1 t2 = VOk tt -> t1 = t2.
Proof.
  exact validate_type_eq.
Qed.

Theorem api_validate_program_checks_machdep : forall cp kp,
  api_validate_program cp kp = VOk tt ->
  check_machdep (cp_machdep cp) (kp_target kp) = VOk tt.
Proof.
  intros cp kp H. unfold api_validate_program, norm_cil_program_tierc,
    norm_clight_prog_for_cil, norm_clight_prog_for_cil_tierc, validate_program_tierb in H;
    cbn [cp_machdep kp_target] in H.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [reflexivity | discriminate].
Qed.

Theorem api_validate_program_tierc_checks_machdep : forall pub cp kp,
  api_validate_program_tierc pub cp kp = VOk tt ->
  check_machdep (cp_machdep cp) (kp_target kp) = VOk tt.
Proof.
  intros pub cp kp H. unfold api_validate_program_tierc, validate_program_tierc,
    norm_cil_program_tierc, norm_clight_prog_for_cil_tierc in H;
    cbn [cp_machdep kp_target] in H.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [reflexivity | discriminate].
Qed.

Theorem api_validate_program_tierc_rejects_extra_clight_fn : forall pub cp kp,
  (length (cp_functions cp) < length (kp_functions kp))%nat ->
  api_validate_program_tierc pub cp kp <> VOk tt.
Proof.
  intros pub cp kp Hlt.
  exact (validate_program_tierc_rejects_extra_clight_fn pub cp kp Hlt).
Qed.

Theorem api_check_id_bijection_injective : forall err_ctor tbl e1 e2,
  api_check_id_bijection err_ctor tbl = VOk tt ->
  In e1 tbl -> In e2 tbl ->
  ib_id e1 = ib_id e2 -> ib_name e1 = ib_name e2.
Proof.
  exact check_id_bijection_injective.
Qed.

Theorem api_validate_multi_tu_checked_checks_each_tu :
  forall gsyms gcomps tsyms tcomps especs tus u,
  api_validate_multi_tu_checked gsyms gcomps tsyms tcomps especs tus = VOk tt ->
  In u tus ->
  api_validate_program_tierc (map ss_id (tu_exports u)) (tu_cil u) (tu_clight u) = VOk tt.
Proof.
  intros gsyms gcomps tsyms tcomps especs tus u Hchk Hin.
  unfold api_validate_multi_tu_checked, vbind in Hchk.
  destruct (check_id_bijection CrossTuInterfaceMismatch gsyms) as [[]|]; [|discriminate].
  destruct (check_id_bijection CrossTuCompositeMismatch gcomps) as [[]|]; [|discriminate].
  destruct (check_tu_id_tables CrossTuInterfaceMismatch gsyms tsyms tus) as [[]|]; [|discriminate].
  destruct (check_tu_id_tables CrossTuCompositeMismatch gcomps tcomps tus) as [[]|]; [|discriminate].
  destruct (check_tu_ids_covered gsyms gcomps tus) as [[]|]; [|discriminate].
  destruct (validate_extern_spec_table gsyms especs) as [wl|]; [|discriminate].
  eapply api_validate_multi_tu_checks_each_tu; [exact Hchk | exact Hin].
Qed.

Theorem api_check_cfg_module_rel_checks_each : forall entries e,
  api_check_cfg_module_rel entries = VOk tt ->
  In e entries ->
  exists pref,
    api_check_cfg_fixpoint_rel (crme_func e) (crme_init_state e)
      (crme_alloc_plans e) pref (crme_inv e) = VOk tt.
Proof.
  intros entries e Hchk Hin.
  destruct (check_cfg_module_rel_sound entries Hchk e Hin) as [pref [_ Hfp]].
  exists pref; exact Hfp.
Qed.

Theorem api_collect_addr_taken_stmt_sound : forall vid s,
  z_in_list_b vid (api_collect_addr_taken_stmt s) = false ->
  ~ stmt_has_addrof_var vid s.
Proof.
  exact collect_addr_taken_stmt_sound.
Qed.

Theorem api_lower_clight_function_entry : forall cfg entry_env kf f,
  api_lower_clight_function cfg entry_env kf = VOk f ->
  cg_entry f = 0 /\ cg_entry_env f = entry_env.
Proof.
  intros cfg entry_env kf f H.
  unfold api_lower_clight_function, lower_clight_function, vbind in H.
  destruct (lower_stmt cfg (collect_mem_vars (lc_global_vars cfg) kf) 0 1 None None
              (kf_body kf) (mk_lower_state 2 (fresh_tmp_base (lc_global_vars cfg) kf) [mk_cfg_node 1 CIReturnVoid]))
    as [st'|]; [|discriminate].
  inversion H; subst; split; reflexivity.
Qed.

Theorem api_validate_strlit_eq : forall s1 s2,
  api_validate_strlit s1 s2 = VOk tt -> s1 = s2.
Proof.
  exact validate_strlit_eq.
Qed.

Theorem api_validate_extern_array_decl_eq : forall g1 g2,
  api_validate_extern_array_decl g1 g2 = VOk tt -> g1 = g2.
Proof.
  exact validate_extern_array_decl_eq.
Qed.

Theorem api_validate_union_global_eq : forall ptr64 md ce g1 g2,
  api_validate_union_global ptr64 md ce g1 g2 = VOk tt -> g1 = g2.
Proof.
  exact validate_union_global_eq.
Qed.

Theorem api_validate_extern_spec_table_audited_sound :
  forall ptr64 char_signed file_cid global_syms specs wl,
  api_validate_extern_spec_table_audited ptr64 char_signed file_cid global_syms specs = VOk wl ->
  wl = map es_sig specs /\
  (forall e, In e specs ->
     es_audited e = true /\
     extern_fn_type_ok (ss_type (es_sig e)) = true /\
     In (mk_id_binding (es_name e) (ss_id (es_sig e))) global_syms /\
     exists tpl,
       In tpl (stage48_audited_libc_catalogue ptr64 char_signed file_cid) /\
       alt_name tpl = es_name e /\
       alt_type tpl = ss_type (es_sig e) /\
       alt_effect tpl = es_effect e) /\
  (forall e1 e2, In e1 specs -> In e2 specs ->
     ss_id (es_sig e1) = ss_id (es_sig e2) -> e1 = e2).
Proof.
  exact validate_extern_spec_table_audited_sound.
Qed.

Theorem api_validate_wstrlit_global_eq : forall g1 g2,
  api_validate_wstrlit_global g1 g2 = VOk tt -> g1 = g2.
Proof.
  exact validate_wstrlit_global_eq.
Qed.

Theorem api_validate_indirect_call_sig_eq : forall t1 t2,
  api_validate_indirect_call_sig t1 t2 = VOk tt ->
  exists pts ret,
    unwrap_fn_sig t1 = Some (pts, ret) /\
    unwrap_fn_sig t2 = Some (pts, ret) /\
    btype_return_ok ret = true /\
    Forall (fun t => btype_complete_object t = true) pts.
Proof.
  exact validate_indirect_call_sig_eq.
Qed.

Theorem api_validate_struct_pass_param_rejects_vol : forall ce1 ce2 cid t2,
  api_validate_struct_pass_param ce1 ce2 (BTstruct cid true) t2 = VErr (VolatileMismatch 10).
Proof.
  intros; reflexivity.
Qed.

Theorem api_validate_struct_return_lowering_rejects_nonvoid :
  forall ce1 ce2 fid cid params vars kparams kvars temps cb kb,
  fid > 0 ->
  api_validate_struct_return_lowering ce1 ce2
    (mk_cil_function fid (BTstruct cid false) params vars cb)
    (mk_clight_function fid (BTint BI32 BSigned false) kparams kvars temps kb) =
    VErr (TypeOrSignednessMismatch 30).
Proof.
  intros ce1 ce2 fid cid params vars kparams kvars temps cb kb Hfid.
  unfold api_validate_struct_return_lowering, norm_cil_function_tierc,
    norm_clight_fn_for_cil, norm_clight_fn_for_cil_tierc, norm_clight_function_tierc,
    validate_struct_return_lowering, validate_sret_fn_core;
  cbn [cf_id kf_id cf_return kf_return].
  assert (H1 : Z.gtb fid 0 = true) by (apply Z.gtb_lt; lia).
  rewrite H1, Z.eqb_refl; reflexivity.
Qed.

Theorem api_check_composite_env_bf_eq : forall ce1 ce2,
  api_check_composite_env_bf ce1 ce2 = VOk tt ->
  ce1 = ce2 /\
  no_dup_bf_comp_ids ce1 = true /\
  Forall (fun c => bcd_packed c = false /\ bcd_id c > 0 /\
                   Forall (fun m => check_bf_member_wf m = VOk tt) (bcd_members c)) ce1.
Proof.
  exact check_composite_env_bf_eq.
Qed.

Theorem api_tierd_vararg_catalogue_len : forall ptr64 char_signed file_cid,
  length (api_tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) = 9%nat.
Proof.
  exact tierd_vararg_catalogue_len.
Qed.

Theorem api_validate_program_tierd_checks_machdep :
  forall pub bf_ce1 bf_ce2 va1 va2 cp kp,
  api_validate_program_tierd pub bf_ce1 bf_ce2 va1 va2 cp kp = VOk tt ->
  check_machdep (cp_machdep cp) (kp_target kp) = VOk tt.
Proof.
  intros pub bf_ce1 bf_ce2 va1 va2 cp kp H.
  unfold api_validate_program_tierd, validate_program_tierd, vbind in H.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [reflexivity | discriminate].
Qed.

Theorem api_validate_program_tierd_rejects_extra_clight_fn :
  forall pub bf_ce1 bf_ce2 va1 va2 cp kp,
  (length (cp_functions cp) < length (kp_functions kp))%nat ->
  api_validate_program_tierd pub bf_ce1 bf_ce2 va1 va2 cp kp <> VOk tt.
Proof.
  intros pub bf_ce1 bf_ce2 va1 va2 cp kp Hlt.
  exact (validate_program_tierd_rejects_extra_clight_fn pub bf_ce1 bf_ce2 va1 va2 cp kp Hlt).
Qed.
