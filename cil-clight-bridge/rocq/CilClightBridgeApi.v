(** * CilClightBridgeApi: Clean extractable API surface for CilClightBridge_core.

    Exposes every decidable checker, layout query, and diagnostic encoder
    needed by cil_clight_validator.exe and fc-certc. *)

From Stdlib Require Import ZArith Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightNormalize CilClightValidator
  MultiTuLink CertifiedEvaDomain CertifiedEvaMemSound CertifiedEvaChecker.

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
  validate_expr tm ce ke.

Definition api_validate_stmt (tm : temp_map) (cs : cil_stmt) (ks : clight_stmt)
  : validation_result temp_map :=
  validate_stmt tm cs ks.

Definition api_validate_global (g1 g2 : global_var_desc) : validation_result unit :=
  validate_global g1 g2.

Definition api_validate_function (cf : cil_function) (kf : clight_function)
  : validation_result unit :=
  validate_function cf kf.

Definition api_validate_program (cp : cil_program) (kp : clight_program)
  : validation_result unit :=
  validate_program cp kp.

Definition api_validate_multi_tu (whitelist : list sym_sig) (tus : list tu_unit)
  : validation_result unit :=
  validate_multi_tu whitelist tus.

Definition api_norm_cil_body (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_cil_body ret_ty s.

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
  exact validate_multi_tu_checks_each_tu.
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
  intros cp kp H. unfold api_validate_program, validate_program in H.
  destruct (check_machdep (cp_machdep cp) (kp_target kp)) as [[]|]; [reflexivity | discriminate].
Qed.
