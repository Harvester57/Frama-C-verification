(** * NegativeWitnessesTierC: Constructive negative witnesses for Tier C C99
      normalization and validation hazards.

    Every hazard pair provides:
    - [refute_buggy_tierc_*]: a buggy/naive rule that drops a soundness check
      accepts an unsound witness;
    - [fixed_tierc_*_satisfies_spec]: the verified Tier C validator and
      normalizers strictly reject that witness with the exact expected
      diagnostic (fail-closed, closed under the global context). *)

From Stdlib Require Import ZArith Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightValidator CilClightStmtNorm
  CilClightTierCExpr CilClightTierCCfgInit CilClightTierC.

Import ListNotations.
Open Scope Z_scope.

Definition tc_i32s : btype := BTint BI32 BSigned false.
Definition tc_u32v : btype := BTint BI32 BUnsigned true.
Definition tc_u32nv : btype := BTint BI32 BUnsigned false.
Definition tc_ptr_u32v : btype := BTpointer tc_u32v false.
Definition tc_ptr_i32s : btype := BTpointer tc_i32s false.
Definition tc_f64 : btype := BTfloat BF64 false.
Definition tc_f32 : btype := BTfloat BF32 false.

(* ========================================================================= *)
(* Witness C1: Volatile memory lvalue qualifier strip                        *)
(* ========================================================================= *)

Definition buggy_strip_vol_lval_eq (ce : cil_expr) (ke : clight_expr) : bool :=
  match ce, ke with
  | CEDeref (CEVar id1 _) t1, KEDeref (KEVar id2 _) t2 =>
      Z.eqb id1 id2 && btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2)
  | _, _ => false
  end.

Definition tc_ce_vol_deref : cil_expr := CEDeref (CEVar 2 tc_ptr_u32v) tc_u32v.
Definition tc_ke_nv_deref : clight_expr := KEDeref (KEVar 2 tc_ptr_u32v) tc_u32nv.

Theorem refute_buggy_tierc_vol_lval_strip :
  buggy_strip_vol_lval_eq tc_ce_vol_deref tc_ke_nv_deref = true /\
  btype_volatile (cil_typeof tc_ce_vol_deref) = true /\
  btype_volatile (clight_typeof tc_ke_nv_deref) = false.
Proof. repeat split; reflexivity. Qed.

Theorem fixed_tierc_vol_lval_strip_satisfies_spec :
  norm_cil_expr_tierc tc_ce_vol_deref = tc_ce_vol_deref /\
  validate_expr nil (norm_cil_expr_tierc tc_ce_vol_deref)
                    (norm_clight_expr_tierc tc_ke_nv_deref) = VErr (VolatileMismatch 1).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness C2: Non-_Bool assignment `!= 0` strip                             *)
(* ========================================================================= *)

Definition buggy_strip_ne0_any (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv (CEBinop BNe e (CEConstInt 0 _) _) => CSAssign lv e
  | other => other
  end.

Definition tc_cs_int_ne0 : cil_stmt :=
  CSAssign (CLVar 1 tc_i32s) (CEBinop BNe (CEVar 2 tc_i32s) (CEConstInt 0 tc_i32s) tc_i32s).
Definition tc_ks_int_raw : clight_stmt :=
  KSAssign (KEVar 1 tc_i32s) (KEVar 2 tc_i32s).

Theorem refute_buggy_tierc_nonbool_ne0_strip :
  validate_stmt nil (buggy_strip_ne0_any tc_cs_int_ne0) tc_ks_int_raw = VOk nil /\
  cil_lval_typeof (CLVar 1 tc_i32s) <> BTint BIBool BUnsigned false.
Proof. split; [reflexivity | discriminate]. Qed.

Theorem fixed_tierc_nonbool_ne0_strip_satisfies_spec :
  norm_tierc_bool_assign_cil tc_cs_int_ne0 = tc_cs_int_ne0 /\
  validate_stmt nil (norm_cil_stmt_tierc BTvoid tc_cs_int_ne0)
                    (norm_clight_stmt_tierc BTvoid tc_ks_int_raw) =
    VErr (TypeOrSignednessMismatch 8).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness C3: Dead KSIf containing a pointer dereference                    *)
(* ========================================================================= *)

Definition buggy_drop_any_dead_if (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSIf _ (KSSet t1 _) (KSSet t2 _)) rest =>
      if Z.eqb t1 t2 then rest else s
  | other => other
  end.

Definition tc_cs_keep_x : cil_stmt := CSReturn (Some (CEVar 2 tc_i32s)).
Definition tc_ks_dead_if_deref : clight_stmt :=
  KSSeq
    (KSIf (KEBinop BEq (KEVar 2 tc_i32s) (KEConstInt 0 tc_i32s) tc_i32s)
          (KSSet 61 (KECast (KEBinop BNe (KEDeref (KEVar 1 tc_ptr_i32s) tc_i32s)
                                     (KEConstInt 0 tc_i32s) tc_i32s)
                            (BTint BIBool BUnsigned false)))
          (KSSet 61 (KEConstInt 0 tc_i32s)))
    (KSReturn (Some (KEVar 2 tc_i32s))).

Theorem refute_buggy_tierc_dead_if_deref :
  validate_stmt nil tc_cs_keep_x (buggy_drop_any_dead_if tc_ks_dead_if_deref) = VOk nil.
Proof. reflexivity. Qed.

Theorem fixed_tierc_dead_if_deref_satisfies_spec :
  validate_stmt nil (norm_cil_stmt_tierc tc_i32s tc_cs_keep_x)
                    (norm_clight_stmt_tierc tc_i32s tc_ks_dead_if_deref) =
    VErr (ControlFlowMismatch 10).
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Witness C4: Aliased KSSet forward-inlining across intervening write       *)
(* ========================================================================= *)

Definition buggy_inline_ksset_unchecked (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet kid sub) (KSSeq s1 s2) =>
      KSSeq s1 (subst_ktemp_stmt kid sub s2)
  | other => other
  end.

Definition tc_cs_aliased_seq : cil_stmt :=
  CSSeq (CSAssign (CLVar 1 tc_i32s) (CEBinop BAdd (CEVar 1 tc_i32s) (CEConstInt 1 tc_i32s) tc_i32s))
        (CSAssign (CLVar 2 tc_i32s) (CEVar 1 tc_i32s)).

Definition tc_ks_aliased_ksset : clight_stmt :=
  KSSeq (KSSet 61 (KEVar 1 tc_i32s))
    (KSSeq (KSAssign (KEVar 1 tc_i32s) (KEBinop BAdd (KEVar 1 tc_i32s) (KEConstInt 1 tc_i32s) tc_i32s))
           (KSAssign (KEVar 2 tc_i32s) (KETemp 61 tc_i32s))).

Theorem refute_buggy_tierc_aliased_ksset_inline :
  validate_stmt nil tc_cs_aliased_seq (buggy_inline_ksset_unchecked tc_ks_aliased_ksset) = VOk nil.
Proof. reflexivity. Qed.

Theorem fixed_tierc_aliased_ksset_inline_satisfies_spec :
  can_inline_ktemp_into_stmt 61 (KEVar 1 tc_i32s)
    (KSAssign (KEVar 2 tc_i32s) (KETemp 61 tc_i32s)) = false /\
  validate_stmt nil (norm_cil_stmt_tierc BTvoid tc_cs_aliased_seq)
                    (norm_clight_stmt_tierc BTvoid tc_ks_aliased_ksset) =
    VErr (ControlFlowMismatch 10).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness C5: Referenced static helper & extra Clight-only function         *)
(* ========================================================================= *)

Definition tc_fn_used_helper : cil_function :=
  mk_cil_function 2 tc_i32s [(10, tc_i32s)] nil
    (CSReturn (Some (CEBinop BAdd (CEVar 10 tc_i32s) (CEConstInt 1 tc_i32s) tc_i32s))).

Definition tc_fn_main_calls_helper : cil_function :=
  mk_cil_function 1 tc_i32s nil nil
    (CSSeq (CSCall (Some 20) (CEVar 2 (BTfunction [tc_i32s] tc_i32s)) [CEConstInt 41 tc_i32s])
           (CSReturn (Some (CETemp 20 tc_i32s)))).

Definition tc_kf_main_calls_helper : clight_function :=
  mk_clight_function 1 tc_i32s nil nil [(20, tc_i32s)]
    (KSSeq (KSCall (Some 20) (KEVar 2 (BTfunction [tc_i32s] tc_i32s)) [KEConstInt 41 tc_i32s])
           (KSReturn (Some (KETemp 20 tc_i32s)))).

Definition tc_kf_extra_hidden : clight_function :=
  mk_clight_function 3 tc_i32s nil nil nil (KSReturn (Some (KEConstInt 0 tc_i32s))).

Definition tc_cp_ref_helper : cil_program :=
  mk_cil_program x86_64_linux_cil_machdep nil nil
    [tc_fn_used_helper; tc_fn_main_calls_helper] 1.

Definition tc_kp_omit_helper : clight_program :=
  mk_clight_program x86_64_linux_compcert_cfg nil nil
    [tc_kf_main_calls_helper] 1.

Definition tc_cp_main_only : cil_program :=
  mk_cil_program x86_64_linux_cil_machdep nil nil
    [mk_cil_function 1 tc_i32s nil nil (CSReturn (Some (CEConstInt 0 tc_i32s)))] 1.

Definition tc_kp_extra_fn : clight_program :=
  mk_clight_program x86_64_linux_compcert_cfg nil nil
    [mk_clight_function 1 tc_i32s nil nil nil (KSReturn (Some (KEConstInt 0 tc_i32s)));
     tc_kf_extra_hidden] 1.

Definition buggy_skip_any_extra_fn (fs1 : list cil_function) (fs2 : list clight_function) : bool :=
  match split_matched_cil_fns fs1 fs2 with
  | Some _ => true
  | None => false
  end.

Theorem refute_buggy_tierc_referenced_static_helper :
  buggy_skip_any_extra_fn [tc_fn_used_helper; tc_fn_main_calls_helper] [tc_kf_main_calls_helper] = true /\
  cil_stmt_refs_sym 2 (cf_body tc_fn_main_calls_helper) = true.
Proof. repeat split; reflexivity. Qed.

Theorem fixed_tierc_referenced_static_helper_satisfies_spec :
  validate_program_tierc [1] tc_cp_ref_helper tc_kp_omit_helper = VErr (ControlFlowMismatch 12) /\
  validate_program_tierc [1] tc_cp_main_only tc_kp_extra_fn = VErr (ControlFlowMismatch 12).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness C6: Dropping trailing statement after a loop containing break     *)
(* ========================================================================= *)

Definition buggy_drop_after_any_loop (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSLoop b CSSkip) _ => CSLoop b CSSkip
  | other => other
  end.

Definition tc_cs_break_loop_tail : cil_stmt :=
  CSSeq (CSLoop CSBreak CSSkip)
        (CSAssign (CLVar 5 tc_i32s) (CEConstInt 42 tc_i32s)).

Definition tc_ks_break_loop_notail : clight_stmt :=
  KSLoop KSBreak KSSkip.

Theorem refute_buggy_tierc_break_loop_trailing_drop :
  validate_stmt nil (buggy_drop_after_any_loop tc_cs_break_loop_tail) tc_ks_break_loop_notail = VOk nil /\
  cil_stmt_has_break CSBreak = true.
Proof. repeat split; reflexivity. Qed.

Theorem fixed_tierc_break_loop_trailing_drop_satisfies_spec :
  validate_stmt nil (norm_cil_stmt_tierc BTvoid tc_cs_break_loop_tail)
                    (norm_clight_stmt_tierc BTvoid tc_ks_break_loop_notail) =
    VErr (ControlFlowMismatch 10).
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Witness C7: 1-ULP IEEE-754 float64 / float32 literal & global init tamper *)
(* ========================================================================= *)

Definition buggy_float_approx_eq (b1 b2 : Z) : bool :=
  Z.leb (Z.abs (b1 - b2)) 1.

Definition tc_gv_f64_a : global_var_desc :=
  mk_global_var_desc 10 tc_f64 true false [IDFloat64 4841369599423283200].
Definition tc_gv_f64_b : global_var_desc :=
  mk_global_var_desc 10 tc_f64 true false [IDFloat64 4841369599423283201].

Theorem refute_buggy_tierc_float_1ulp_tamper :
  buggy_float_approx_eq 4841369599423283200 4841369599423283201 = true /\
  buggy_float_approx_eq 1065353216 1065353217 = true /\
  4841369599423283200 <> 4841369599423283201.
Proof. split; [reflexivity | split; [reflexivity | discriminate]]. Qed.

Theorem fixed_tierc_float_1ulp_tamper_satisfies_spec :
  validate_global tc_gv_f64_a tc_gv_f64_b = VErr (GlobalInitMismatch 3) /\
  validate_expr nil (norm_cil_expr_tierc (CEConstFloat64 4841369599423283200 tc_f64))
                    (norm_clight_expr_tierc (KEConstFloat64 4841369599423283201 tc_f64)) =
    VErr (FloatLiteralMismatch 2) /\
  validate_expr nil (norm_cil_expr_tierc (CEConstFloat32 1065353216 tc_f32))
                    (norm_clight_expr_tierc (KEConstFloat32 1065353217 tc_f32)) =
    VErr (FloatLiteralMismatch 1).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness C8: Dead KSSet kid (deref p) before return/assign (hardening)     *)
(* ========================================================================= *)

Definition buggy_inline_unchecked_return (tm : temp_map) (e1 : cil_expr)
  (kid : Z) (sub e2 : clight_expr) : validation_result temp_map :=
  if negb (Z.gtb kid 0 && tm_clight_free tm kid && negb (expr_has_clight_temp kid sub)) then
    VErr (ControlFlowMismatch 9)
  else
    vbind (validate_expr tm e1 (inline_clight_temp kid sub e2)) (fun _ => VOk tm).

Definition tc_ks_dead_set_deref_ret : clight_stmt :=
  KSSeq (KSSet 61 (KEDeref (KEVar 1 tc_ptr_i32s) tc_i32s))
        (KSReturn (Some (KEVar 2 tc_i32s))).

Theorem refute_buggy_tierc_dead_ksset_inline :
  buggy_inline_unchecked_return nil (CEVar 2 tc_i32s) 61
    (KEDeref (KEVar 1 tc_ptr_i32s) tc_i32s) (KEVar 2 tc_i32s) = VOk nil /\
  expr_has_clight_temp 61 (KEVar 2 tc_i32s) = false.
Proof. repeat split; reflexivity. Qed.

Theorem fixed_tierc_dead_ksset_inline_satisfies_spec :
  validate_stmt_core nil tc_cs_keep_x tc_ks_dead_set_deref_ret =
    VErr (ControlFlowMismatch 9) /\
  validate_stmt_ctx nil nil nil None nil nil tc_cs_keep_x tc_ks_dead_set_deref_ret =
    VErr (ControlFlowMismatch 9).
Proof. repeat split; reflexivity. Qed.
