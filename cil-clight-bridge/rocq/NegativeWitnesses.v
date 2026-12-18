(** * NegativeWitnesses: Formal refutations of 34 naive-bridge bugs and real
      CIL-vs-CompCert semantic divergences, paired with exact validator
      rejection theorems (all Closed under the global context, zero axioms).

    WITNESS stem=machdep_char_signedness class=divergence
    WITNESS stem=implicit_promotion_ternary class=divergence
    WITNESS stem=signed_unsigned_div_shr class=divergence
    WITNESS stem=packed_struct_bitfield class=divergence
    WITNESS stem=volatile_qualifier_drop class=divergence
    WITNESS stem=eval_order_side_effect class=divergence
    WITNESS stem=float_signed_zero_rounding class=divergence
    WITNESS stem=inline_asm_gnu_ext_goto class=divergence
    WITNESS stem=loop_continue_fold class=soundness
    WITNESS stem=cross_arch_signed_char_mismatch class=divergence
    WITNESS stem=multitu_extern_signedness class=divergence
    WITNESS stem=multitu_struct_layout class=divergence
    WITNESS stem=multitu_dup_strong_symbol class=divergence
    WITNESS stem=multitu_unresolved_extern class=divergence
    WITNESS stem=forged_id_collision class=soundness
    WITNESS stem=forged_cross_tu_id_drift class=soundness
    WITNESS stem=forged_extern_contract_mismatch class=divergence
    WITNESS stem=unaudited_extern_contract class=soundness
    WITNESS stem=unrecorded_forged_symbol_id class=soundness
    WITNESS stem=forged_float_to_int_cast class=soundness
    WITNESS stem=forged_rel_off_by_one class=soundness
    WITNESS stem=forged_nullable_and_non_cstr class=soundness
    WITNESS stem=forged_dlist_sentinel_remove class=soundness
    WITNESS stem=tier_a_strlit_invalid class=soundness
    WITNESS stem=tier_a_addrof_offset class=soundness
    WITNESS stem=tier_a_incomplete_array class=soundness
    WITNESS stem=tier_a_union_init class=soundness
    WITNESS stem=tier_a_unlisted_variadic_extern class=soundness
    WITNESS stem=tier_b_fnptr_sig_mismatch class=soundness
    WITNESS stem=tier_b_volatile_fnptr_drop class=soundness
    WITNESS stem=tier_b_struct_byval_layout_swap class=divergence
    WITNESS stem=tier_b_struct_byval_volatile_drop class=soundness
    WITNESS stem=tier_b_struct_return_res_invalid class=soundness
    WITNESS stem=tier_b_undeclared_goto_label class=soundness
*)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers.
From compcert.common Require Import Values.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightNormalize CilClightValidator
  MultiTuLink
  CertifiedEvaDomain CertifiedEvaFloat CertifiedEvaRelState
  CertifiedEvaRelTransfer CertifiedEvaListPool CertifiedEvaListTransfer
  CertifiedEvaChecker CertifiedEvaFlowChecker CertifiedEvaRelChecker.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Naive buggy translation validators (each omitting a critical check)       *)
(* ========================================================================= *)

(* Naive machdep checker: ignores md_char_signed *)
Definition naive_check_machdep (md : cil_machdep) (cfg : compcert_target_cfg) : bool :=
  Z.eqb (md_ptr_size md) (expected_ptr_size cfg) &&
  Bool.eqb (md_big_endian md) (cc_big_endian cfg).

(* Naive type checker: ignores signedness and volatile qualifier *)
Definition naive_type_compat (t1 t2 : btype) : bool :=
  match t1, t2 with
  | BTint sz1 _ _, BTint sz2 _ _ => bintsize_eqb sz1 sz2
  | BTlong _ _, BTlong _ _ => true
  | BTfloat f1 _, BTfloat f2 _ => bfloatsize_eqb f1 f2
  | BTpointer _ _, BTpointer _ _ => true
  | _, _ => btype_eqb t1 t2
  end.

(* Naive float-constant checker: conflates -0.0 and +0.0 (ignores sign bit)
   or accepts rounding discrepancy within 1 ULP *)
Definition naive_float64_eqb (b1 b2 : Z) : bool :=
  let mask := 9223372036854775807 in (* 2^63 - 1, strips sign bit *)
  Z.eqb (Z.land b1 mask) (Z.land b2 mask).

Definition naive_float32_approx_eqb (b1 b2 : Z) : bool :=
  Z.leb (Z.abs (b1 - b2)) 1.

(* Naive composite checker: ignores packed flag and bitfields *)
Definition naive_check_composite (c1 c2 : comp_desc) : bool :=
  Z.eqb (cd_id c1) (cd_id c2) && Bool.eqb (cd_is_struct c1) (cd_is_struct c2).

(* Naive expression checker: accepts side-effect hazards, casts, and bitfields *)
Definition naive_validate_expr (ce : cil_expr) (ke : clight_expr) : bool :=
  match ce, ke with
  | CECast _ _, _ => true
  | CECond _ _ _ _, _ => true
  | CEBitfield _ _ _, _ => true
  | CESideEffectHazard _ _, _ => true
  | CEBinop op1 _ _ t1, KEBinop op2 _ _ t2 =>
      bbinop_eqb op1 op2 && naive_type_compat t1 t2
  | CEConstFloat64 b1 _, KEConstFloat64 b2 _ => naive_float64_eqb b1 b2
  | CEConstFloat32 b1 _, KEConstFloat32 b2 _ => naive_float32_approx_eqb b1 b2
  | _, _ => true
  end.

(* Naive statement checker: accepts inline asm, GNU extensions, volatile drops, goto *)
Definition naive_validate_stmt (cs : cil_stmt) (ks : clight_stmt) : bool :=
  match cs, ks with
  | CSAsm _, _ | CSGnuExt _, _ | CSGoto _, _ => true
  | CSVolatileStore _ _ _, KSAssign _ _ => true
  | CSAssign _ _, KSAssign _ _ => true
  | _, _ => true
  end.

(* ========================================================================= *)
(* Witness 1: char signedness / machdep ABI mismatch                         *)
(* ========================================================================= *)

Definition md_arm_uchar : cil_machdep :=
  {| md_ptr_size := 8; md_big_endian := false; md_char_signed := false;
     md_sizeof_short := 2; md_sizeof_int := 4; md_sizeof_long := 8;
     md_sizeof_longlong := 8; md_sizeof_float := 4; md_sizeof_double := 8;
     md_alignof_short := 2; md_alignof_int := 4; md_alignof_long := 8;
     md_alignof_longlong := 8; md_alignof_float := 4; md_alignof_double := 8;
     md_alignof_ptr := 8 |}.

Theorem refute_naive_machdep_char_signedness :
  ~ (forall md,
       naive_check_machdep md x86_64_linux_compcert_cfg = true ->
       cil_ikind_signed md CKChar = cc_char_signed x86_64_linux_compcert_cfg).
Proof.
  intro H. specialize (H md_arm_uchar eq_refl).
  compute in H. discriminate.
Qed.

Theorem validator_rejects_machdep_char_signedness :
  check_machdep md_arm_uchar x86_64_linux_compcert_cfg = VErr (MachdepMismatch 3).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 2: Implicit integer promotion / ternary (?:) conversion (#243)    *)
(* ========================================================================= *)

Definition t_i32s : btype := BTint BI32 BSigned false.
Definition t_i32u : btype := BTint BI32 BUnsigned false.
Definition t_i8s  : btype := BTint BI8 BSigned false.
Definition t_i32s_vol : btype := BTint BI32 BSigned true.
Definition t_f64  : btype := BTfloat BF64 false.
Definition t_f32  : btype := BTfloat BF32 false.

Definition cil_ternary_cond : cil_expr :=
  CECond (CEVar 1 t_i32s) (CEConstInt (-1) t_i32s) (CEConstInt 1 t_i32u) t_i32s.

Definition clight_ternary_unsigned : clight_expr :=
  KEConstInt 4294967295 t_i32u.

Definition cil_cast_signed : cil_expr :=
  CECast (CEVar 1 t_i8s) t_i32s.

Definition clight_cast_unsigned : clight_expr :=
  KECast (KEVar 1 t_i8s) t_i32u.

Theorem refute_naive_implicit_promotion_ternary :
  ~ (forall ce ke,
       naive_validate_expr ce ke = true ->
       cil_typeof ce = clight_typeof ke).
Proof.
  intro H. specialize (H cil_ternary_cond clight_ternary_unsigned eq_refl).
  compute in H. discriminate.
Qed.

Theorem validator_rejects_implicit_promotion_ternary :
  validate_expr nil cil_ternary_cond clight_ternary_unsigned = VErr (ImplicitCastMismatch 3) /\
  validate_expr nil cil_cast_signed clight_cast_unsigned = VErr (ImplicitCastMismatch 1).
Proof.
  split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 3: Signed vs. unsigned division and right-shift mismatch          *)
(* ========================================================================= *)

Definition cil_sdiv : cil_expr :=
  CEBinop BDiv (CEConstInt (-7) t_i32s) (CEConstInt 2 t_i32s) t_i32s.

Definition clight_udiv : clight_expr :=
  KEBinop BDiv (KEConstInt 4294967289 t_i32u) (KEConstInt 2 t_i32u) t_i32u.

Definition cil_sshr : cil_expr :=
  CEBinop BShr (CEConstInt (-8) t_i32s) (CEConstInt 1 t_i32s) t_i32s.

Definition clight_ushr : clight_expr :=
  KEBinop BShr (KEConstInt 4294967288 t_i32u) (KEConstInt 1 t_i32u) t_i32u.

(* Mathematical divergence: signed -7 / 2 = -3 while unsigned 4294967289 / 2 = 2147483644 *)
Theorem refute_naive_signed_unsigned_div_shr :
  ~ (forall ce ke,
       naive_validate_expr ce ke = true ->
       cil_typeof ce = clight_typeof ke /\ Z.quot (-7) 2 = Z.quot 4294967289 2).
Proof.
  intro H. specialize (H cil_sdiv clight_udiv eq_refl).
  destruct H as [Ht _]. compute in Ht. discriminate.
Qed.

Theorem validator_rejects_signed_unsigned_div_shr :
  validate_expr nil cil_sdiv clight_udiv = VErr (TypeOrSignednessMismatch 1) /\
  validate_expr nil cil_sshr clight_ushr = VErr (TypeOrSignednessMismatch 1).
Proof.
  split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 4: Packed struct / bit-field layout divergence                    *)
(* ========================================================================= *)

Definition comp_packed_cil : comp_desc :=
  mk_comp_desc 10 true true 5 1
    [ mk_field_desc 1 (BTint BI8 BUnsigned false) 0 false;
      mk_field_desc 2 t_i32s 1 false ].

Definition comp_unpacked_clight : comp_desc :=
  mk_comp_desc 10 true false 8 4
    [ mk_field_desc 1 (BTint BI8 BUnsigned false) 0 false;
      mk_field_desc 2 t_i32s 4 false ].

Definition cil_bitfield_expr : cil_expr :=
  CEBitfield (CEVar 2 (BTstruct 10 false)) 3 t_i32s.

Theorem refute_naive_packed_struct_bitfield :
  ~ (forall c1 c2,
       naive_check_composite c1 c2 = true ->
       cd_sizeof c1 = cd_sizeof c2 /\ cd_alignof c1 = cd_alignof c2).
Proof.
  intro H. specialize (H comp_packed_cil comp_unpacked_clight eq_refl).
  destruct H as [Hsz _]. compute in Hsz. discriminate.
Qed.

Theorem validator_rejects_packed_struct_bitfield :
  check_composite_pair comp_packed_cil comp_unpacked_clight = VErr (BitfieldUnsupported 10) /\
  validate_expr nil cil_bitfield_expr (KEField (KEVar 2 (BTstruct 10 false)) 3 t_i32s) =
    VErr (BitfieldUnsupported 3).
Proof.
  split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 5: Dropped volatile qualifier or access-width mismatch            *)
(* ========================================================================= *)

Definition cil_vol_store : cil_stmt :=
  CSVolatileStore (CEAddrof (CEVar 5 t_i32s_vol) (BTpointer t_i32s_vol false))
                  (CEConstInt 1 t_i32s) t_i32s_vol.

Definition clight_plain_assign : clight_stmt :=
  KSAssign (KEVar 5 t_i32s) (KEConstInt 1 t_i32s).

Definition clight_vol_store_wrong_width : clight_stmt :=
  KSVolatileStore (KEAddrof (KEVar 5 t_i32s_vol) (BTpointer t_i32s_vol false))
                  (KEConstInt 1 t_i32s) (BTint BI8 BSigned true).

Theorem refute_naive_volatile_qualifier_drop :
  ~ (forall cs ks,
       naive_validate_stmt cs ks = true ->
       (match cs with CSVolatileStore _ _ _ => True | _ => False end ->
        match ks with KSVolatileStore _ _ _ => True | _ => False end)).
Proof.
  intro H. specialize (H cil_vol_store clight_plain_assign eq_refl I).
  exact H.
Qed.

Theorem validator_rejects_volatile_qualifier_drop :
  validate_stmt nil cil_vol_store clight_plain_assign = VErr (VolatileMismatch 4) /\
  validate_stmt nil cil_vol_store clight_vol_store_wrong_width = VErr (VolatileMismatch 6) /\
  validate_type t_i32s_vol t_i32s = VErr (VolatileMismatch 1).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 6: Side-effect evaluation-order divergence (f()+g(), a[i++]=i)    *)
(* ========================================================================= *)

Definition cil_eval_order_hazard : cil_expr :=
  CESideEffectHazard 42 t_i32s.

Definition clight_reordered : clight_expr :=
  KEBinop BAdd (KETemp 1 t_i32s) (KETemp 2 t_i32s) t_i32s.

Theorem refute_naive_eval_order_side_effect :
  ~ (forall ce ke,
       naive_validate_expr ce ke = true ->
       match ce with CESideEffectHazard _ _ => False | _ => True end).
Proof.
  intro H. specialize (H cil_eval_order_hazard clight_reordered eq_refl).
  exact H.
Qed.

Theorem validator_rejects_eval_order_side_effect :
  validate_expr nil cil_eval_order_hazard clight_reordered =
    VErr (EvalOrderSideEffectHazard 42).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 7: Signed zero (-0.0 vs +0.0) & float rounding (#162/#182/#305)   *)
(* ========================================================================= *)

Definition f64_pos_zero_bits : Z := 0.
Definition f64_neg_zero_bits : Z := 9223372036854775808. (* 0x8000000000000000 *)

(* Exact float32 bits of (float)18014399583223809LL vs double-rounded bits (#162) *)
Definition f32_exact_bits : Z := 1518338049.
Definition f32_double_rounded_bits : Z := 1518338048.

Theorem refute_naive_float_signed_zero_rounding :
  ~ (forall b1 b2,
       naive_float64_eqb b1 b2 = true -> b1 = b2) /\
  ~ (forall b1 b2,
       naive_float32_approx_eqb b1 b2 = true -> b1 = b2).
Proof.
  split.
  - intro H. specialize (H f64_neg_zero_bits f64_pos_zero_bits eq_refl).
    discriminate.
  - intro H. specialize (H f32_exact_bits f32_double_rounded_bits eq_refl).
    discriminate.
Qed.

Theorem validator_rejects_float_signed_zero_rounding :
  validate_expr nil (CEConstFloat64 f64_neg_zero_bits t_f64)
                    (KEConstFloat64 f64_pos_zero_bits t_f64) =
    VErr (FloatLiteralMismatch 2) /\
  validate_expr nil (CEConstFloat32 f32_exact_bits t_f32)
                    (KEConstFloat32 f32_double_rounded_bits t_f32) =
    VErr (FloatLiteralMismatch 1).
Proof.
  split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 8: Unmodeled inline asm, GNU extension, and unverified goto jump  *)
(* ========================================================================= *)

Theorem refute_naive_inline_asm_gnu_ext_goto :
  ~ (forall cs ks,
       naive_validate_stmt cs ks = true ->
       match cs with CSAsm _ | CSGnuExt _ | CSGoto _ => False | _ => True end).
Proof.
  intro H. specialize (H (CSAsm 1) KSSkip eq_refl). exact H.
Qed.

Theorem validator_rejects_inline_asm_gnu_ext_goto :
  validate_stmt nil (CSAsm 1) KSSkip = VErr (UnsupportedAsmOrGnuExt 1) /\
  validate_stmt nil (CSGnuExt 2) KSSkip = VErr (UnsupportedAsmOrGnuExt 2) /\
  validate_stmt nil (CSGoto 99) (KSGoto 99) = VErr (ControlFlowMismatch 99).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 9: Unsound unguarded loop increment folding when body has continue *)
(* ========================================================================= *)

(* Naive unguarded loop normalizer: folds KSLoop b inc -> KSLoop (KSSeq b inc) KSSkip
   without checking `stmt_has_continue b = false`. *)
Definition naive_fold_loop (s : clight_stmt) : clight_stmt :=
  match s with
  | KSLoop b inc => KSLoop (KSSeq b inc) KSSkip
  | other => other
  end.

(* Pure 1-iteration outcome/state model on a single integer counter:
   - `KSContinue` exits the body with `Continue` (true);
   - `KSSet 1 (KEConstInt 1 _)` sets counter to 1 and exits normally (false);
   - `KSSeq a b` short-circuits `b` if `a` exits with `Continue`;
   - `KSLoop b inc` runs `inc` after `b` even when `b` exits with `Continue`. *)
Fixpoint eval_1iter_stmt (s : clight_stmt) (st : Z) : Z * bool :=
  match s with
  | KSSkip => (st, false)
  | KSSet _ (KEConstInt v _) => (v, false)
  | KSContinue => (st, true)
  | KSSeq a b =>
      let '(st1, cont1) := eval_1iter_stmt a st in
      if cont1 then (st1, true) else eval_1iter_stmt b st1
  | _ => (st, false)
  end.

Definition eval_1iter_loop (s : clight_stmt) (st : Z) : Z :=
  match s with
  | KSLoop b inc =>
      let '(st1, _) := eval_1iter_stmt b st in
      fst (eval_1iter_stmt inc st1)
  | _ => st
  end.

Definition loop_with_continue : clight_stmt :=
  KSLoop KSContinue (KSSet 1 (KEConstInt 1 t_i32s)).

Theorem refute_naive_loop_continue_fold :
  ~ (forall s st, eval_1iter_loop (naive_fold_loop s) st = eval_1iter_loop s st).
Proof.
  intro H.
  specialize (H loop_with_continue 0).
  vm_compute in H.
  discriminate.
Qed.

Theorem validator_rejects_loop_continue_fold :
  stmt_has_continue KSContinue = true /\
  norm_loops_clight loop_with_continue = loop_with_continue /\
  validate_stmt nil
    (CSLoop CSContinue (CSSetTemp 1 (CEConstInt 1 t_i32s)))
    (naive_fold_loop loop_with_continue) = VErr (ControlFlowMismatch 10).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 10: Cross-arch machdep drift (x86_64 signed char vs ARM64/RISC-V) *)
(* ========================================================================= *)

Definition md_lp64_be : cil_machdep :=
  {| md_ptr_size := 8; md_big_endian := true; md_char_signed := false;
     md_sizeof_short := 2; md_sizeof_int := 4; md_sizeof_long := 8;
     md_sizeof_longlong := 8; md_sizeof_float := 4; md_sizeof_double := 8;
     md_alignof_short := 2; md_alignof_int := 4; md_alignof_long := 8;
     md_alignof_longlong := 8; md_alignof_float := 4; md_alignof_double := 8;
     md_alignof_ptr := 8 |}.

Definition md_ilp32_le : cil_machdep :=
  {| md_ptr_size := 4; md_big_endian := false; md_char_signed := false;
     md_sizeof_short := 2; md_sizeof_int := 4; md_sizeof_long := 4;
     md_sizeof_longlong := 8; md_sizeof_float := 4; md_sizeof_double := 8;
     md_alignof_short := 2; md_alignof_int := 4; md_alignof_long := 4;
     md_alignof_longlong := 4; md_alignof_float := 4; md_alignof_double := 4;
     md_alignof_ptr := 4 |}.

Theorem refute_naive_cross_arch_signed_char_mismatch :
  naive_check_machdep x86_64_linux_cil_machdep aarch64_linux_compcert_cfg = true /\
  naive_check_machdep x86_64_linux_cil_machdep riscv64_linux_compcert_cfg = true /\
  cil_ikind_signed x86_64_linux_cil_machdep CKChar <>
    cil_ikind_signed aarch64_linux_cil_machdep CKChar /\
  cil_ikind_signed x86_64_linux_cil_machdep CKChar <>
    cil_ikind_signed riscv64_linux_cil_machdep CKChar.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_cross_arch_signed_char_mismatch :
  check_machdep x86_64_linux_cil_machdep aarch64_linux_compcert_cfg =
    VErr (MachdepMismatch 3) /\
  check_machdep x86_64_linux_cil_machdep riscv64_linux_compcert_cfg =
    VErr (MachdepMismatch 3) /\
  check_machdep md_ilp32_le aarch64_linux_compcert_cfg =
    VErr (MachdepMismatch 1) /\
  check_machdep md_lp64_be riscv64_linux_compcert_cfg =
    VErr (MachdepMismatch 2).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Multi-TU helpers and naive buggy multi-TU linker                          *)
(* ========================================================================= *)

(* Naive multi-TU linker: checks only per-TU validate_program and ignores
   cross-TU extern signature matching, struct layout compatibility, duplicate
   strong symbols, and unresolved externs. *)
Definition naive_validate_multi_tu (tus : list tu_unit) : bool :=
  match tus with
  | nil => false
  | _ =>
      forallb (fun u =>
        match validate_program (tu_cil u) (tu_clight u) with
        | VOk tt => true
        | VErr _ => false
        end) tus
  end.

Definition mk_simple_fn_cil (fid : Z) (pty : btype) : cil_function :=
  mk_cil_function fid t_i32s [(2, pty)] nil (CSReturn (Some (CEConstInt 0 t_i32s))).

Definition mk_simple_fn_cl (fid : Z) (pty : btype) : clight_function :=
  mk_clight_function fid t_i32s [(2, pty)] nil nil (KSReturn (Some (KEConstInt 0 t_i32s))).

Definition mk_simple_tu (tid : Z) (comps : list comp_desc)
  (globs : list global_var_desc) (cfns : list cil_function)
  (kfns : list clight_function) (exps imps : list sym_sig) : tu_unit :=
  mk_tu_unit tid
    (mk_cil_program x86_64_linux_cil_machdep comps globs cfns 1)
    (mk_clight_program x86_64_linux_compcert_cfg comps globs kfns 1)
    exps imps.

(* ========================================================================= *)
(* Witness 11: Cross-TU extern parameter signedness mismatch (int vs uint)   *)
(* ========================================================================= *)

Definition tu_def_signed : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 10 t_i32s]
    [mk_simple_fn_cl 10 t_i32s]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false]
    nil.

Definition tu_use_unsigned : tu_unit :=
  mk_simple_tu 2 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 10 true (BTfunction [t_i32u] t_i32s) false false].

Theorem refute_naive_multitu_extern_signedness :
  naive_validate_multi_tu [tu_def_signed; tu_use_unsigned] = true /\
  btype_eqb (BTfunction [t_i32s] t_i32s) (BTfunction [t_i32u] t_i32s) = false.
Proof.
  split; reflexivity.
Qed.

Theorem validator_rejects_multitu_extern_signedness :
  validate_multi_tu nil [tu_def_signed; tu_use_unsigned] =
    VErr (CrossTuInterfaceMismatch 10).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 12: Cross-TU struct field layout / padding divergence             *)
(* ========================================================================= *)

Definition comp_layout_a : comp_desc :=
  mk_comp_desc 5 true false 8 4
    [mk_field_desc 1 (BTint BI8 BUnsigned false) 0 false; mk_field_desc 2 t_i32s 4 false].

Definition comp_layout_b : comp_desc :=
  mk_comp_desc 5 true false 8 4
    [mk_field_desc 2 t_i32s 0 false; mk_field_desc 1 (BTint BI8 BUnsigned false) 4 false].

Definition tu_struct_a : tu_unit :=
  mk_simple_tu 1 [comp_layout_a] nil
    [mk_simple_fn_cil 10 t_i32s]
    [mk_simple_fn_cl 10 t_i32s]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false]
    nil.

Definition tu_struct_b : tu_unit :=
  mk_simple_tu 2 [comp_layout_b] nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false].

Theorem refute_naive_multitu_struct_layout :
  naive_validate_multi_tu [tu_struct_a; tu_struct_b] = true /\
  comp_layout_a <> comp_layout_b.
Proof.
  split; [reflexivity | discriminate].
Qed.

Theorem validator_rejects_multitu_struct_layout :
  validate_multi_tu nil [tu_struct_a; tu_struct_b] =
    VErr (CrossTuCompositeMismatch 5).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 13: Duplicate strong definition across two TUs                    *)
(* ========================================================================= *)

Definition tu_dup_1 : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 10 t_i32s]
    [mk_simple_fn_cl 10 t_i32s]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false]
    nil.

Definition tu_dup_2 : tu_unit :=
  mk_simple_tu 2 nil nil
    [mk_simple_fn_cil 10 t_i32s; mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 10 t_i32s; mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false;
     mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    nil.

Theorem refute_naive_multitu_dup_strong_symbol :
  naive_validate_multi_tu [tu_dup_1; tu_dup_2] = true.
Proof.
  reflexivity.
Qed.

Theorem validator_rejects_multitu_dup_strong_symbol :
  validate_multi_tu nil [tu_dup_1; tu_dup_2] =
    VErr (DuplicateStrongSymbol 10).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 14: Unresolved unwhitelisted extern function call                 *)
(* ========================================================================= *)

Definition tu_unres : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 99 true (BTfunction [t_i32s] t_i32s) false false].

Theorem refute_naive_multitu_unresolved_extern :
  naive_validate_multi_tu [tu_unres] = true.
Proof.
  reflexivity.
Qed.

Theorem validator_rejects_multitu_unresolved_extern :
  validate_multi_tu nil [tu_unres] =
    VErr (UnresolvedExtern 99).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 15: Forged symbol ID collision (two names mapped to same ID)      *)
(* ========================================================================= *)

(* ASCII byte lists: "main", "foo", "bar", "putchar", "system" *)
Definition nm_main    : list Z := [109; 97; 105; 110].
Definition nm_foo     : list Z := [102; 111; 111].
Definition nm_bar     : list Z := [98; 97; 114].
Definition nm_putchar : list Z := [112; 117; 116; 99; 104; 97; 114].
Definition nm_system  : list Z := [115; 121; 115; 116; 101; 109].

Definition tu_ok_def_10 : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 10 t_i32s]
    [mk_simple_fn_cl 10 t_i32s]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false]
    nil.

Definition tu_ok_use_10 : tu_unit :=
  mk_simple_tu 2 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false].

Definition forged_collision_syms : list id_binding :=
  [mk_id_binding nm_main 1;
   mk_id_binding nm_foo 10;
   mk_id_binding nm_bar 10].

Theorem refute_naive_forged_id_collision :
  naive_validate_multi_tu [tu_ok_def_10; tu_ok_use_10] = true /\
  validate_multi_tu nil [tu_ok_def_10; tu_ok_use_10] = VOk tt /\
  nm_foo <> nm_bar.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_forged_id_collision :
  validate_multi_tu_checked forged_collision_syms nil
    [forged_collision_syms; forged_collision_syms] [nil; nil]
    nil [tu_ok_def_10; tu_ok_use_10] =
    VErr (CrossTuInterfaceMismatch 10).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 16: Forged cross-TU ID drift (same name mapped to different IDs)  *)
(* ========================================================================= *)

Definition valid_syms_10 : list id_binding :=
  [mk_id_binding nm_main 1; mk_id_binding nm_foo 10].

Definition drifted_syms_tu2 : list id_binding :=
  [mk_id_binding nm_main 1; mk_id_binding nm_foo 11].

Theorem refute_naive_forged_cross_tu_id_drift :
  naive_validate_multi_tu [tu_ok_def_10; tu_ok_use_10] = true /\
  validate_multi_tu nil [tu_ok_def_10; tu_ok_use_10] = VOk tt /\
  (10 : Z) <> 11.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_forged_cross_tu_id_drift :
  validate_multi_tu_checked valid_syms_10 nil
    [valid_syms_10; drifted_syms_tu2] [nil; nil]
    nil [tu_ok_def_10; tu_ok_use_10] =
    VErr (CrossTuInterfaceMismatch 11).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 17: Extern contract mismatch against verified typed extern table  *)
(* ========================================================================= *)

Definition extern_putchar_syms : list id_binding :=
  [mk_id_binding nm_main 1; mk_id_binding nm_putchar 20].

Definition audited_putchar_specs : list extern_spec_entry :=
  [mk_extern_spec nm_putchar
     (mk_sym_sig 20 true (BTfunction [t_i32s] t_i32s) false false)
     ExtIoPure true].

Definition tu_bad_putchar_sign : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 20 true (BTfunction [t_i32u] t_i32s) false false].

Definition tu_bad_putchar_arity : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 20 true (BTfunction [t_i32s; t_i32s] t_i32s) false false].

Theorem refute_naive_forged_extern_contract_mismatch :
  naive_validate_multi_tu [tu_bad_putchar_sign] = true /\
  naive_validate_multi_tu [tu_bad_putchar_arity] = true /\
  btype_eqb (BTfunction [t_i32s] t_i32s) (BTfunction [t_i32u] t_i32s) = false /\
  btype_eqb (BTfunction [t_i32s] t_i32s) (BTfunction [t_i32s; t_i32s] t_i32s) = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem validator_rejects_forged_extern_contract_mismatch :
  validate_multi_tu_checked extern_putchar_syms nil
    [extern_putchar_syms] [nil]
    audited_putchar_specs [tu_bad_putchar_sign] =
    VErr (CrossTuInterfaceMismatch 20) /\
  validate_multi_tu_checked extern_putchar_syms nil
    [extern_putchar_syms] [nil]
    audited_putchar_specs [tu_bad_putchar_arity] =
    VErr (CrossTuInterfaceMismatch 20).
Proof.
  split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 18: Unaudited extern contract injected into extern-spec table     *)
(* ========================================================================= *)

Definition unaudited_system_syms : list id_binding :=
  [mk_id_binding nm_main 1; mk_id_binding nm_system 30].

Definition unaudited_system_specs : list extern_spec_entry :=
  [mk_extern_spec nm_system
     (mk_sym_sig 30 true (BTfunction [BTpointer t_i8s false] t_i32s) false false)
     ExtIoPure false].

Definition tu_calls_unaudited_system : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 30 true (BTfunction [BTpointer t_i8s false] t_i32s) false false].

Theorem refute_naive_unaudited_extern_contract :
  naive_validate_multi_tu [tu_calls_unaudited_system] = true.
Proof.
  reflexivity.
Qed.

Theorem validator_rejects_unaudited_extern_contract :
  validate_multi_tu_checked unaudited_system_syms nil
    [unaudited_system_syms] [nil]
    unaudited_system_specs [tu_calls_unaudited_system] =
    VErr (UnresolvedExtern 30).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 19: Unrecorded / forged symbol ID absent from global symbol table *)
(* ========================================================================= *)

Definition main_only_syms : list id_binding :=
  [mk_id_binding nm_main 1].

Theorem refute_naive_unrecorded_forged_symbol_id :
  naive_validate_multi_tu [tu_ok_def_10; tu_ok_use_10] = true /\
  validate_multi_tu nil [tu_ok_def_10; tu_ok_use_10] = VOk tt.
Proof.
  split; reflexivity.
Qed.

Theorem validator_rejects_unrecorded_forged_symbol_id :
  validate_multi_tu_checked main_only_syms nil
    [main_only_syms; main_only_syms] [nil; nil]
    nil [tu_ok_def_10; tu_ok_use_10] =
    VErr (CrossTuInterfaceMismatch 10).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 20: Forged float-to-int out-of-range / NaN cast                   *)
(* ========================================================================= *)

Definition t_u8 : btype := BTint BI8 BUnsigned false.

Definition naive_float_to_int_cast_ok (_src _dst : btype) (_av : abs_val) : bool :=
  true.

Definition cfg_bad_f64_to_i32_nan : cfg_func :=
  mk_cfg_func 0
    [(1, AVFloat64)]
    [mk_cfg_node 0 (CISet 2 (KECast (KETemp 1 t_f64) t_i32s) 1);
     mk_cfg_node 1 (CIReturn (KETemp 2 t_i32s))].

Definition cfg_bad_f64_to_i32_overflow : cfg_func :=
  mk_cfg_func 0
    [(1, AVFloat64Fin 0 (3000000000 * f_scale))]
    [mk_cfg_node 0 (CISet 2 (KECast (KETemp 1 t_f64) t_i32s) 1);
     mk_cfg_node 1 (CIReturn (KETemp 2 t_i32s))].

Definition forged_inv_f64_nan : rel_inv_map :=
  [(0, mk_rel_state [(1, AVFloat64)] nil empty_rel_bundle empty_dlist_state);
   (1, mk_rel_state [(2, AVInt i32_min i32_max); (1, AVFloat64)] nil empty_rel_bundle empty_dlist_state)].

Definition forged_inv_f64_ovf : rel_inv_map :=
  [(0, mk_rel_state [(1, AVFloat64Fin 0 (3000000000 * f_scale))] nil empty_rel_bundle empty_dlist_state);
   (1, mk_rel_state [(2, AVInt 0 i32_max); (1, AVFloat64Fin 0 (3000000000 * f_scale))] nil empty_rel_bundle empty_dlist_state)].

Theorem refute_naive_forged_float_to_int_cast :
  naive_float_to_int_cast_ok t_f64 t_i32s AVFloat64 = true /\
  naive_float_to_int_cast_ok t_f64 t_i32s (AVFloat64Fin 0 (3000000000 * f_scale)) = true /\
  (3000000000 > i32_max)%Z.
Proof.
  repeat split; try reflexivity; unfold i32_max; lia.
Qed.

Theorem validator_rejects_forged_float_to_int_cast :
  check_cfg_fixpoint_rel cfg_bad_f64_to_i32_nan
    (mk_rel_state [(1, AVFloat64)] nil empty_rel_bundle empty_dlist_state)
    nil nil forged_inv_f64_nan = VErr (TypeOrSignednessMismatch 510) /\
  check_cfg_fixpoint_rel cfg_bad_f64_to_i32_overflow
    (mk_rel_state [(1, AVFloat64Fin 0 (3000000000 * f_scale))] nil empty_rel_bundle empty_dlist_state)
    nil nil forged_inv_f64_ovf = VErr (TypeOrSignednessMismatch 510).
Proof.
  split; vm_compute; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 21: Forged relational pointer-bound off-by-one dereference        *)
(* ========================================================================= *)

Definition naive_rel_rem_deref_ok (_c _n_lo _bias _esz : Z) : bool :=
  true.

Definition cfg_bad_rel_off_by_one : cfg_func :=
  mk_cfg_func 0
    [(1, AVPtrBound 0 u64_max 0 1); (2, AVU64 1 10)]
    [mk_cfg_node 0 (CILoad 3 (KETemp 1 (BTpointer t_u8 false)) t_u8 1);
     mk_cfg_node 1 (CIReturn (KETemp 3 t_u8))].

Definition forged_rb_off_by_one : rel_bundle :=
  mk_rel_bundle [PRRemGe 1 1 2 IRU64 (-1)] nil nil nil nil nil nil.

Definition forged_st_off_by_one : rel_state :=
  mk_rel_state [(1, AVPtrBound 0 u64_max 0 1); (2, AVU64 1 10)]
    nil forged_rb_off_by_one empty_dlist_state.

Definition forged_inv_off_by_one : rel_inv_map :=
  [(0, forged_st_off_by_one);
   (1, mk_rel_state [(3, AVUInt 0 255); (1, AVPtrBound 0 u64_max 0 1); (2, AVU64 1 10)]
         nil forged_rb_off_by_one empty_dlist_state)].

Theorem refute_naive_forged_rel_off_by_one :
  naive_rel_rem_deref_ok 1 1 (-1) 1 = true /\
  (1 * 1 + (-1) < 1)%Z.
Proof.
  split; [reflexivity | lia].
Qed.

Theorem validator_rejects_forged_rel_off_by_one :
  check_cfg_fixpoint_rel cfg_bad_rel_off_by_one
    forged_st_off_by_one nil nil forged_inv_off_by_one =
    VErr (ControlFlowMismatch 517).
Proof.
  vm_compute; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 22: Forged unguarded nullable pointer deref & non-cstr strcmp     *)
(* ========================================================================= *)

Definition cfg_bad_nullable_deref : cfg_func :=
  mk_cfg_func 0
    [(1, AVPtrOpt 0 0 8 8)]
    [mk_cfg_node 0 (CILoad 2 (KETemp 1 (BTpointer t_u8 false)) t_u8 1);
     mk_cfg_node 1 (CIReturn (KETemp 2 t_u8))].

Definition forged_st_nullable : rel_state :=
  mk_rel_state [(1, AVPtrOpt 0 0 8 8)] nil empty_rel_bundle empty_dlist_state.

Definition forged_inv_nullable : rel_inv_map :=
  [(0, forged_st_nullable);
   (1, mk_rel_state [(2, AVUInt 0 255); (1, AVPtrOpt 0 0 8 8)] nil empty_rel_bundle empty_dlist_state)].

Definition cstr_callee_req : rel_callee_summary :=
  mk_rel_callee_summary 77 true [AVPtrBound 0 u64_max 1 1] (Some (AVInt i32_min i32_max))
    None true nil nil nil nil nil [0] None.

Definition cfg_bad_non_cstr_call : cfg_func :=
  mk_cfg_func 0
    [(1, AVPtrBound 0 u64_max 16 1)]
    [mk_cfg_node 0 (CICall (Some 2) 77 [KETemp 1 (BTpointer t_u8 false)] 1);
     mk_cfg_node 1 (CIReturn (KETemp 2 t_i32s))].

Definition forged_st_non_cstr : rel_state :=
  mk_rel_state [(1, AVPtrBound 0 u64_max 16 1)] nil empty_rel_bundle empty_dlist_state.

Definition forged_inv_non_cstr : rel_inv_map :=
  [(0, forged_st_non_cstr);
   (1, mk_rel_state [(2, AVInt i32_min i32_max); (1, AVPtrBound 0 u64_max 16 1)] nil empty_rel_bundle empty_dlist_state)].

Theorem refute_naive_forged_nullable_and_non_cstr :
  av_le AVNull (AVPtrOpt 0 0 8 8) = true /\
  av_is_nonnull_ptr (AVPtrOpt 0 0 8 8) = false.
Proof.
  split; reflexivity.
Qed.

Theorem validator_rejects_forged_nullable_and_non_cstr :
  check_cfg_fixpoint_rel cfg_bad_nullable_deref
    forged_st_nullable nil nil forged_inv_nullable = VErr (ControlFlowMismatch 517) /\
  check_cfg_fixpoint_rel cfg_bad_non_cstr_call
    forged_st_non_cstr nil [cstr_callee_req] forged_inv_non_cstr = VErr (ControlFlowMismatch 524).
Proof.
  split; vm_compute; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 23: Forged linked-list sentinel removal / dangling node call      *)
(* ========================================================================= *)

Definition ux_remove_callee_spec : rel_callee_summary :=
  mk_rel_callee_summary 88 true
    [AVPtrBound 0 u64_max 48 8; AVPtrBound 0 u64_max 32 8]
    (Some (AVUInt 0 u32_max)) None false nil nil nil nil nil nil
    (Some (mk_dlist_callee_spec [(0, 0, u32_max, false)] nil nil (Some (1, 0, true)) [(0, 0, 0)] None nil true)).

Definition forged_dls_sentinel_node : dlist_state :=
  mk_dlist_state
    [mk_dl_list_entry 1 1 0 10 true]
    nil nil nil
    [mk_dl_node_var 2 [1] false 0]
    nil nil nil nil nil DPNone.

Definition cfg_bad_sentinel_remove : cfg_func :=
  mk_cfg_func 0
    [(1, AVPtrBound 0 u64_max 48 8); (2, AVPtrBound 0 u64_max 32 8)]
    [mk_cfg_node 0 (CICall (Some 3) 88 [KETemp 1 (BTpointer t_u8 false); KETemp 2 (BTpointer t_u8 false)] 1);
     mk_cfg_node 1 (CIReturn (KETemp 3 t_i32u))].

Definition forged_st_sentinel_remove : rel_state :=
  mk_rel_state [(1, AVPtrBound 0 u64_max 48 8); (2, AVPtrBound 0 u64_max 32 8)]
    nil empty_rel_bundle forged_dls_sentinel_node.

Definition forged_inv_sentinel_remove : rel_inv_map :=
  [(0, forged_st_sentinel_remove);
   (1, mk_rel_state [(3, AVUInt 0 u32_max); (1, AVPtrBound 0 u64_max 48 8); (2, AVPtrBound 0 u64_max 32 8)]
         nil empty_rel_bundle (mk_dlist_state [mk_dl_list_entry 1 1 0 10 false] nil nil nil nil nil nil nil nil nil DPNone))].

Theorem refute_naive_forged_dlist_sentinel_remove :
  dnv_non_sent (mk_dl_node_var 2 [1] false 0) = false /\
  implb true (dnv_non_sent (mk_dl_node_var 2 [1] false 0)) = false.
Proof.
  split; reflexivity.
Qed.

Theorem validator_rejects_forged_dlist_sentinel_remove :
  check_cfg_fixpoint_rel cfg_bad_sentinel_remove
    forged_st_sentinel_remove nil [ux_remove_callee_spec] forged_inv_sentinel_remove =
    VErr (ControlFlowMismatch 528).
Proof.
  vm_compute; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 24: Tier A string literal violations (ro, wide, NUL, payload, len)*)
(* ========================================================================= *)

Definition naive_validate_strlit (s1 s2 : strlit_desc) : bool :=
  Z.eqb (sl_id s1) (sl_id s2).

Definition strlit_non_ro : strlit_desc :=
  mk_strlit_desc 101 true [65; 0] false false false.

Definition strlit_wide : strlit_desc :=
  mk_strlit_desc 102 true [65; 0] true false true.

Definition strlit_missing_nul : strlit_desc :=
  mk_strlit_desc 103 true [65; 66] true false false.

Definition strlit_payload_a : strlit_desc :=
  mk_strlit_desc 104 true [65; 0] true false false.

Definition strlit_payload_b : strlit_desc :=
  mk_strlit_desc 104 true [66; 0] true false false.

Definition strlit_glob_len_mismatch : global_var_desc :=
  mk_global_var_desc 105 (BTarray (BTint BI8 BSigned false) 3 false)
    true false [IDInt8 65; IDInt8 0].

Theorem refute_naive_tier_a_strlit_invalid :
  naive_validate_strlit strlit_non_ro strlit_non_ro = true /\
  sl_readonly strlit_non_ro = false /\
  naive_validate_strlit strlit_wide strlit_wide = true /\
  sl_is_wide strlit_wide = true /\
  naive_validate_strlit strlit_missing_nul strlit_missing_nul = true /\
  last_byte_is_zero (sl_bytes strlit_missing_nul) = false /\
  naive_validate_strlit strlit_payload_a strlit_payload_b = true /\
  sl_bytes strlit_payload_a <> sl_bytes strlit_payload_b /\
  Z.of_nat (length [65; 0]) <> 3.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_tier_a_strlit_invalid :
  validate_strlit strlit_non_ro strlit_non_ro = VErr (GlobalInitMismatch 20) /\
  validate_strlit strlit_wide strlit_wide = VErr (TypeOrSignednessMismatch 21) /\
  validate_strlit strlit_missing_nul strlit_missing_nul = VErr (GlobalInitMismatch 22) /\
  validate_strlit strlit_payload_a strlit_payload_b = VErr (GlobalInitMismatch 23) /\
  validate_strlit_global strlit_glob_len_mismatch strlit_glob_len_mismatch =
    VErr (GlobalInitMismatch 21).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 25: Tier A IDAddrof pointer-offset violations (neg, OOB, mismatch)*)
(* ========================================================================= *)

Definition naive_validate_addrof (d1 d2 : init_datum) : bool :=
  match d1, d2 with
  | IDAddrof s1 _, IDAddrof s2 _ => Z.eqb s1 s2
  | _, _ => false
  end.

Definition addrof_neg_ofs : init_datum := IDAddrof 10 (-4).
Definition addrof_oob_64  : init_datum := IDAddrof 10 (ptr_max_unsigned true + 1).
Definition addrof_oob_32  : init_datum := IDAddrof 10 (ptr_max_unsigned false + 1).
Definition addrof_ofs_4   : init_datum := IDAddrof 10 4.
Definition addrof_ofs_8   : init_datum := IDAddrof 10 8.

Theorem refute_naive_tier_a_addrof_offset :
  naive_validate_addrof addrof_neg_ofs addrof_neg_ofs = true /\
  naive_validate_addrof addrof_oob_64 addrof_oob_64 = true /\
  naive_validate_addrof addrof_ofs_4 addrof_ofs_8 = true /\
  (-4 < 0)%Z /\
  (ptr_max_unsigned true + 1 > ptr_max_unsigned true)%Z /\
  (4 : Z) <> 8.
Proof.
  repeat split; try reflexivity; try discriminate; unfold ptr_max_unsigned; lia.
Qed.

Theorem validator_rejects_tier_a_addrof_offset :
  validate_init_datum true addrof_neg_ofs addrof_neg_ofs = VErr (GlobalInitMismatch 12) /\
  validate_init_datum true addrof_oob_64 addrof_oob_64 = VErr (GlobalInitMismatch 13) /\
  validate_init_datum false addrof_oob_32 addrof_oob_32 = VErr (GlobalInitMismatch 13) /\
  validate_init_datum true addrof_ofs_4 addrof_ofs_8 = VErr (GlobalInitMismatch 3).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 26: Tier A incomplete extern array violations                     *)
(* ========================================================================= *)

Definition naive_incomplete_array_ok (_t : btype) : bool := true.

Definition glob_inc_arr_with_init : global_var_desc :=
  mk_global_var_desc 200 (BTarray t_i32s 0 false) false false [IDInt32 0].

Definition comp_with_inc_arr_field : comp_desc :=
  mk_comp_desc 15 true false 4 4
    [mk_field_desc 1 (BTarray t_i32s 0 false) 0 false].

Definition glob_arr_i32_4 : global_var_desc :=
  mk_global_var_desc 20 (BTarray t_i32s 4 false) false false
    [IDInt32 1; IDInt32 2; IDInt32 3; IDInt32 4].

Definition tu_arr_def_i32 : tu_unit :=
  mk_simple_tu 1 nil [glob_arr_i32_4]
    [mk_simple_fn_cil 10 t_i32s]
    [mk_simple_fn_cl 10 t_i32s]
    [mk_sym_sig 10 true (BTfunction [t_i32s] t_i32s) false false;
     mk_sym_sig 20 false (BTarray t_i32s 4 false) false false]
    nil.

Definition tu_arr_use_bad_elem : tu_unit :=
  mk_simple_tu 2 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 20 false (BTarray t_i32u 0 false) false false].

Theorem refute_naive_tier_a_incomplete_array :
  naive_incomplete_array_ok (BTarray t_i32s 0 false) = true /\
  btype_complete_object (BTarray t_i32s 0 false) = false /\
  naive_validate_multi_tu [tu_arr_def_i32; tu_arr_use_bad_elem] = true /\
  btype_eqb t_i32u t_i32s = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem validator_rejects_tier_a_incomplete_array :
  validate_global_checked true x86_64_linux_cil_machdep nil
    glob_inc_arr_with_init glob_inc_arr_with_init = VErr (GlobalInitMismatch 31) /\
  validate_var_list [(2, BTarray t_i32s 0 false)] [(2, BTarray t_i32s 0 false)] =
    VErr (TypeOrSignednessMismatch 12) /\
  validate_composites_complete [comp_with_inc_arr_field] =
    VErr (TypeOrSignednessMismatch 13) /\
  validate_multi_tu nil [tu_arr_def_i32; tu_arr_use_bad_elem] =
    VErr (CrossTuInterfaceMismatch 20).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 27: Tier A static union initializer violations                    *)
(* ========================================================================= *)

Definition comp_union_u8b : comp_desc :=
  mk_comp_desc 30 false false 8 8
    [mk_field_desc 1 t_i32s 0 false;
     mk_field_desc 2 (BTlong BSigned false) 0 false].

Definition naive_validate_union_init (g1 g2 : global_var_desc) : bool :=
  Z.eqb (gv_id g1) (gv_id g2) && btype_eqb (gv_type g1) (gv_type g2).

Definition union_glob_missing_pad : global_var_desc :=
  mk_global_var_desc 300 (BTunion 30 false) false false [IDInt32 7].

Definition union_glob_padded : global_var_desc :=
  mk_global_var_desc 301 (BTunion 30 false) false false [IDInt32 7; IDSpace 4].

Definition union_glob_zero_instead_of_pad : global_var_desc :=
  mk_global_var_desc 301 (BTunion 30 false) false false [IDInt32 7; IDInt32 0].

Definition union_glob_empty_init : global_var_desc :=
  mk_global_var_desc 302 (BTunion 30 false) false false nil.

Theorem refute_naive_tier_a_union_init :
  naive_validate_union_init union_glob_missing_pad union_glob_missing_pad = true /\
  init_list_size true (gv_init union_glob_missing_pad) <>
    cil_sizeof_type x86_64_linux_cil_machdep [comp_union_u8b] (BTunion 30 false) /\
  naive_validate_union_init union_glob_padded union_glob_zero_instead_of_pad = true /\
  gv_init union_glob_padded <> gv_init union_glob_zero_instead_of_pad /\
  naive_validate_union_init union_glob_empty_init union_glob_empty_init = true.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_tier_a_union_init :
  validate_union_global true x86_64_linux_cil_machdep [comp_union_u8b]
    union_glob_missing_pad union_glob_missing_pad = VErr (GlobalInitMismatch 34) /\
  validate_union_global true x86_64_linux_cil_machdep [comp_union_u8b]
    union_glob_padded union_glob_zero_instead_of_pad = VErr (GlobalInitMismatch 3) /\
  validate_union_global true x86_64_linux_cil_machdep [comp_union_u8b]
    union_glob_empty_init union_glob_empty_init = VErr (GlobalInitMismatch 35).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 28: Tier A unlisted / variadic extern rejection (printf, unknown) *)
(* ========================================================================= *)

Definition nm_printf  : list Z := [112; 114; 105; 110; 116; 102].
Definition nm_evil_fn : list Z := [101; 118; 105; 108; 95; 102; 110].

Definition printf_syms : list id_binding :=
  [mk_id_binding nm_main 1; mk_id_binding nm_printf 40; mk_id_binding nm_evil_fn 41].

Definition forged_printf_spec : extern_spec_entry :=
  mk_extern_spec nm_printf
    (mk_sym_sig 40 true (BTfunction [BTpointer t_i8s false] t_i32s) false false)
    ExtIoPure true.

Definition forged_evil_spec : extern_spec_entry :=
  mk_extern_spec nm_evil_fn
    (mk_sym_sig 41 true (BTfunction [t_i32s] t_i32s) false false)
    ExtPure true.

Definition tu_calls_printf : tu_unit :=
  mk_simple_tu 1 nil nil
    [mk_simple_fn_cil 1 t_i32s]
    [mk_simple_fn_cl 1 t_i32s]
    [mk_sym_sig 1 true (BTfunction [t_i32s] t_i32s) false false]
    [mk_sym_sig 40 true (BTfunction [BTpointer t_i8s false] t_i32s) false false].

Theorem refute_naive_tier_a_unlisted_variadic_extern :
  naive_validate_multi_tu [tu_calls_printf] = true /\
  lookup_audited_libc_template true true 0 nm_printf = None /\
  lookup_audited_libc_template true true 0 nm_evil_fn = None.
Proof.
  repeat split; reflexivity.
Qed.

Theorem validator_rejects_tier_a_unlisted_variadic_extern :
  validate_extern_spec_table_audited true true 0 printf_syms [forged_printf_spec] =
    VErr (UnresolvedExtern 40) /\
  validate_extern_spec_table_audited true true 0 printf_syms [forged_evil_spec] =
    VErr (UnresolvedExtern 41) /\
  validate_multi_tu_checked printf_syms nil [printf_syms] [nil] nil [tu_calls_printf] =
    VErr (UnresolvedExtern 40).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 29: Tier B mismatched function-pointer signature (param/ret/arity)*)
(* ========================================================================= *)

Definition naive_validate_fnptr (t1 t2 : btype) : bool :=
  match t1, t2 with
  | BTpointer (BTfunction _ _) _, BTpointer (BTfunction _ _) _ => true
  | BTfunction _ _, BTfunction _ _ => true
  | _, _ => false
  end.

Definition t_fnptr_i32_to_i32 : btype :=
  BTpointer (BTfunction [t_i32s] t_i32s) false.
Definition t_fnptr_u32_to_i32 : btype :=
  BTpointer (BTfunction [t_i32u] t_i32s) false.
Definition t_fnptr_i32_to_i64 : btype :=
  BTpointer (BTfunction [t_i32s] (BTlong BSigned false)) false.
Definition t_fnptr_i32_i32_to_i32 : btype :=
  BTpointer (BTfunction [t_i32s; t_i32s] t_i32s) false.

Theorem refute_naive_tier_b_fnptr_sig_mismatch :
  naive_validate_fnptr t_fnptr_i32_to_i32 t_fnptr_u32_to_i32 = true /\
  t_fnptr_i32_to_i32 <> t_fnptr_u32_to_i32 /\
  naive_validate_fnptr t_fnptr_i32_to_i32 t_fnptr_i32_to_i64 = true /\
  t_fnptr_i32_to_i32 <> t_fnptr_i32_to_i64 /\
  naive_validate_fnptr t_fnptr_i32_to_i32 t_fnptr_i32_i32_to_i32 = true /\
  t_fnptr_i32_to_i32 <> t_fnptr_i32_i32_to_i32.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_tier_b_fnptr_sig_mismatch :
  validate_indirect_call_sig t_fnptr_i32_to_i32 t_fnptr_u32_to_i32 =
    VErr (TypeOrSignednessMismatch 1) /\
  validate_indirect_call_sig t_fnptr_i32_to_i32 t_fnptr_i32_to_i64 =
    VErr (TypeOrSignednessMismatch 1) /\
  validate_indirect_call_sig t_fnptr_i32_to_i32 t_fnptr_i32_i32_to_i32 =
    VErr (TypeOrSignednessMismatch 23).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 30: Tier B volatile function-pointer qualifier drop               *)
(* ========================================================================= *)

Definition t_fnptr_vol_i32 : btype :=
  BTpointer (BTfunction [t_i32s] t_i32s) true.

Theorem refute_naive_tier_b_volatile_fnptr_drop :
  naive_validate_fnptr t_fnptr_vol_i32 t_fnptr_i32_to_i32 = true /\
  btype_volatile t_fnptr_vol_i32 = true /\
  btype_volatile t_fnptr_i32_to_i32 = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem validator_rejects_tier_b_volatile_fnptr_drop :
  validate_indirect_call_sig t_fnptr_vol_i32 t_fnptr_i32_to_i32 =
    VErr (VolatileMismatch 9) /\
  validate_indirect_call_sig t_fnptr_i32_to_i32 t_fnptr_vol_i32 =
    VErr (VolatileMismatch 9).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 31: Tier B struct-by-value swapped field layout                   *)
(* ========================================================================= *)

Definition comp_byval_ab : comp_desc :=
  mk_comp_desc 50 true false 8 4
    [mk_field_desc 1 t_i32s 0 false;
     mk_field_desc 2 t_i32s 4 false].

Definition comp_byval_ba : comp_desc :=
  mk_comp_desc 50 true false 8 4
    [mk_field_desc 2 t_i32s 0 false;
     mk_field_desc 1 t_i32s 4 false].

Definition naive_validate_struct_byval (ce1 ce2 : list comp_desc) (cid : Z) : bool :=
  match lookup_comp ce1 cid, lookup_comp ce2 cid with
  | Some c1, Some c2 => Z.eqb (cd_sizeof c1) (cd_sizeof c2)
  | _, _ => false
  end.

Theorem refute_naive_tier_b_struct_byval_layout_swap :
  naive_validate_struct_byval [comp_byval_ab] [comp_byval_ba] 50 = true /\
  cd_fields comp_byval_ab <> cd_fields comp_byval_ba.
Proof.
  split; [reflexivity | discriminate].
Qed.

Theorem validator_rejects_tier_b_struct_byval_layout_swap :
  validate_struct_pass_param [comp_byval_ab] [comp_byval_ba]
    (BTstruct 50 false) (BTstruct 50 false) = VErr (MachdepMismatch 21).
Proof.
  reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 32: Tier B dropped volatile on struct-by-value copy               *)
(* ========================================================================= *)

Definition comp_byval_vol_field : comp_desc :=
  mk_comp_desc 51 true false 8 4
    [mk_field_desc 1 (BTint BI32 BSigned true) 0 false;
     mk_field_desc 2 t_i32s 4 false].

Theorem refute_naive_tier_b_struct_byval_volatile_drop :
  naive_validate_struct_byval [comp_byval_ab] [comp_byval_ab] 50 = true /\
  btype_volatile (BTstruct 50 true) = true /\
  btype_volatile (BTstruct 50 false) = false /\
  naive_validate_struct_byval [comp_byval_vol_field] [comp_byval_vol_field] 51 = true.
Proof.
  repeat split; reflexivity.
Qed.

Theorem validator_rejects_tier_b_struct_byval_volatile_drop :
  validate_struct_pass_param [comp_byval_ab] [comp_byval_ab]
    (BTstruct 50 true) (BTstruct 50 false) = VErr (VolatileMismatch 10) /\
  validate_struct_pass_param [comp_byval_vol_field] [comp_byval_vol_field]
    (BTstruct 51 false) (BTstruct 51 false) = VErr (VolatileMismatch 11).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 33: Tier B invalid struct-return _res lowering                    *)
(* ========================================================================= *)

Definition cf_sret_sample : cil_function :=
  mk_cil_function 60 (BTstruct 50 false) [(1, t_i32s)] [(2, BTstruct 50 false)]
    (CSReturn (Some (CEVar 2 (BTstruct 50 false)))).

Definition kf_sret_missing_res : clight_function :=
  mk_clight_function 60 BTvoid [(1, t_i32s)] [(2, BTstruct 50 false)] nil (KSReturn None).

Definition kf_sret_vol_res : clight_function :=
  mk_clight_function 60 BTvoid
    [(9, BTpointer (BTstruct 50 false) true); (1, t_i32s)] [(2, BTstruct 50 false)] nil
    (KSSeq (KSAssign (KEDeref (KEVar 9 (BTpointer (BTstruct 50 false) true)) (BTstruct 50 false))
                     (KEVar 2 (BTstruct 50 false)))
           (KSReturn None)).

Definition naive_validate_sret (cf : cil_function) (kf : clight_function) : bool :=
  Z.eqb (cf_id cf) (kf_id kf) && btype_eqb (kf_return kf) BTvoid.

Theorem refute_naive_tier_b_struct_return_res_invalid :
  naive_validate_sret cf_sret_sample kf_sret_missing_res = true /\
  naive_validate_sret cf_sret_sample kf_sret_vol_res = true /\
  kf_params kf_sret_missing_res <> (9, BTpointer (BTstruct 50 false) false) :: cf_params cf_sret_sample.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_tier_b_struct_return_res_invalid :
  validate_struct_return_lowering [comp_byval_ab] [comp_byval_ab]
    cf_sret_sample kf_sret_missing_res = VErr (TypeOrSignednessMismatch 31) /\
  validate_struct_return_lowering [comp_byval_ab] [comp_byval_ab]
    cf_sret_sample kf_sret_vol_res = VErr (VolatileMismatch 12).
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* Witness 34: Tier B undeclared / mismatched goto label                     *)
(* ========================================================================= *)

Definition cf_undeclared_goto : cil_function :=
  mk_cil_function 70 BTvoid nil nil (CSGoto 99).

Definition kf_undeclared_goto : clight_function :=
  mk_clight_function 70 BTvoid nil nil nil (KSGoto 99).

Definition cf_lbl_mismatch : cil_function :=
  mk_cil_function 71 BTvoid nil nil (CSLabel 1 (CSGoto 1)).

Definition kf_lbl_mismatch : clight_function :=
  mk_clight_function 71 BTvoid nil nil nil (KSLabel 2 (KSGoto 2)).

Definition naive_validate_goto_stmt (cs : cil_stmt) (ks : clight_stmt) : bool :=
  match cs, ks with
  | CSGoto l1, KSGoto l2 => Z.eqb l1 l2
  | CSLabel _ _, KSLabel _ _ => true
  | _, _ => false
  end.

Theorem refute_naive_tier_b_undeclared_goto_label :
  naive_validate_goto_stmt (cf_body cf_undeclared_goto) (kf_body kf_undeclared_goto) = true /\
  collect_cil_labels (cf_body cf_undeclared_goto) = nil /\
  naive_validate_goto_stmt (cf_body cf_lbl_mismatch) (kf_body kf_lbl_mismatch) = true /\
  collect_cil_labels (cf_body cf_lbl_mismatch) <> collect_clight_labels (kf_body kf_lbl_mismatch).
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem validator_rejects_tier_b_undeclared_goto_label :
  validate_function_tierb nil nil cf_undeclared_goto kf_undeclared_goto =
    VErr (ControlFlowMismatch 22) /\
  validate_function_tierb nil nil cf_lbl_mismatch kf_lbl_mismatch =
    VErr (ControlFlowMismatch 21) /\
  validate_stmt nil (CSGoto 99) (KSGoto 99) = VErr (ControlFlowMismatch 99).
Proof.
  repeat split; reflexivity.
Qed.
