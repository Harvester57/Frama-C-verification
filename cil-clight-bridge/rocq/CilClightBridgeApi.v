(** * CilClightBridgeApi: Clean extractable API surface for CilClightBridge_core.

    Exposes every decidable checker, layout query, and diagnostic encoder
    needed by cil_clight_validator.exe and fc-certc. *)

From Stdlib Require Import ZArith Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightNormalize CilClightValidator
  MultiTuIdExtern MultiTuLink CilClightExprNorm CilClightStmtNorm CertifiedEvaDomain CertifiedEvaMemSound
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

Definition api_validate_expr (tm : temp_map) (ce : cil_expr) (ke : clight_expr)
  : validation_result unit :=
  validate_expr tm (norm_cil_expr_full ce) (norm_clight_expr_full ke).

Definition api_validate_stmt (tm : temp_map) (cs : cil_stmt) (ks : clight_stmt)
  : validation_result temp_map :=
  validate_stmt tm (norm_cil_stmt_w26 BTvoid cs) (norm_clight_stmt_w26 BTvoid ks).

Definition api_validate_global (g1 g2 : global_var_desc) : validation_result unit :=
  validate_global g1 g2.

Definition api_validate_function (cf : cil_function) (kf : clight_function)
  : validation_result unit :=
  validate_function (norm_cil_function_stmt cf) (norm_clight_function_stmt kf).

Definition api_validate_program (cp : cil_program) (kp : clight_program)
  : validation_result unit :=
  validate_program (norm_cil_program_stmt cp) (norm_clight_program_stmt kp).

Definition api_validate_multi_tu (whitelist : list sym_sig) (tus : list tu_unit)
  : validation_result unit :=
  validate_multi_tu whitelist (map norm_tu_unit_stmt tus).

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
  validate_multi_tu_checked global_syms global_comps tu_sym_tbls tu_comp_tbls extern_specs
    (map norm_tu_unit_stmt tus).

Definition api_norm_cil_body (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_cil_stmt_w26 ret_ty (norm_cil_body ret_ty s).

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

Theorem api_validate_multi_tu_checks_each_tu : forall wl tus u,
  api_validate_multi_tu wl tus = VOk tt ->
  In u tus ->
  api_validate_program (tu_cil u) (tu_clight u) = VOk tt.
Proof.
  intros wl tus u Hchk Hin.
  exact (validate_multi_tu_checks_each_tu wl (map norm_tu_unit_stmt tus)
           (norm_tu_unit_stmt u) Hchk (in_map norm_tu_unit_stmt tus u Hin)).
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
  intros cp kp H. unfold api_validate_program, norm_cil_program_stmt,
    norm_clight_program_stmt, validate_program in H; simpl in H.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [reflexivity | discriminate].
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
  api_validate_program (tu_cil u) (tu_clight u) = VOk tt.
Proof.
  intros gsyms gcomps tsyms tcomps especs tus u Hchk Hin.
  unfold api_validate_multi_tu_checked, validate_multi_tu_checked, vbind in Hchk.
  destruct (check_id_bijection CrossTuInterfaceMismatch gsyms) as [[]|]; [|discriminate].
  destruct (check_id_bijection CrossTuCompositeMismatch gcomps) as [[]|]; [|discriminate].
  destruct (check_tu_id_tables CrossTuInterfaceMismatch gsyms tsyms (map norm_tu_unit_stmt tus)) as [[]|]; [|discriminate].
  destruct (check_tu_id_tables CrossTuCompositeMismatch gcomps tcomps (map norm_tu_unit_stmt tus)) as [[]|]; [|discriminate].
  destruct (check_tu_ids_covered gsyms gcomps (map norm_tu_unit_stmt tus)) as [[]|]; [|discriminate].
  destruct (validate_extern_spec_table gsyms especs) as [wl|]; [|discriminate].
  exact (validate_multi_tu_checks_each_tu wl (map norm_tu_unit_stmt tus)
           (norm_tu_unit_stmt u) Hchk (in_map norm_tu_unit_stmt tus u Hin)).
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
