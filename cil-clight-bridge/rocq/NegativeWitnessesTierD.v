(** * NegativeWitnessesTierD: Constructive negative witnesses for Tier D
      CompCert 3.18 bitfields (D1), external variadic call sites (D2), and
      multi-use temp-copy collapsing (D3).

    Every hazard pair provides:
    - [refute_naive_tierd_*]: a naive/buggy checker that omits a soundness
      guard accepts an unsound witness;
    - [validator_rejects_tierd_*]: the verified Tier D validator/normalizer
      strictly rejects that witness fail-closed (all theorems Closed under
      the global context, zero Admitted, zero custom axioms). *)

From Stdlib Require Import ZArith Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightValidator MultiTuIdExtern
  CilClightBitfieldVararg CilClightTierDNorm.

Import ListNotations.
Open Scope Z_scope.

Definition td_i32s : btype := BTint BI32 BSigned false.
Definition td_u32 : btype := BTint BI32 BUnsigned false.
Definition td_i8s : btype := BTint BI8 BSigned false.
Definition td_f32 : btype := BTfloat BF32 false.
Definition td_cstr : btype := BTpointer td_i8s false.
Definition td_noattr : battr := mk_battr false None.

Definition td_name_of_bytes (bs : list Z) : list Z := bs.

(* ASCII helper lists for printf and sprintf *)
Definition td_nm_printf : list Z := [112; 114; 105; 110; 116; 102].
Definition td_nm_sprintf : list Z := [115; 112; 114; 105; 110; 116; 102].

(* ========================================================================= *)
(* Witness D1.1: Bitfield 1-bit width mismatch (5-bit vs 4-bit)              *)
(* ========================================================================= *)

Definition td_bf_w5 : bf_member_desc :=
  mk_bf_member_desc (BMember_bitfield 1 BI32 BUnsigned td_noattr 5 false) 0 0.
Definition td_bf_w4 : bf_member_desc :=
  mk_bf_member_desc (BMember_bitfield 1 BI32 BUnsigned td_noattr 4 false) 0 0.

Definition td_comp_w5 : bf_comp_desc :=
  mk_bf_comp_desc 10 true false 4 4 [td_bf_w5].
Definition td_comp_w4 : bf_comp_desc :=
  mk_bf_comp_desc 10 true false 4 4 [td_bf_w4].

Definition naive_bf_comp_ignore_width (c1 c2 : bf_comp_desc) : bool :=
  Z.eqb (bcd_id c1) (bcd_id c2) &&
  Bool.eqb (bcd_is_struct c1) (bcd_is_struct c2) &&
  Z.eqb (bcd_sizeof c1) (bcd_sizeof c2) &&
  Z.eqb (bcd_alignof c1) (bcd_alignof c2).

Theorem refute_naive_tierd_bf_width_mismatch :
  naive_bf_comp_ignore_width td_comp_w5 td_comp_w4 = true /\
  td_comp_w5 <> td_comp_w4.
Proof. split; [reflexivity | discriminate]. Qed.

Theorem validator_rejects_tierd_bf_width_mismatch :
  check_composite_env_bf [td_comp_w5] [td_comp_w4] = VErr (BitfieldUnsupported 1) /\
  validate_bf_access [td_comp_w5] [td_comp_w4] (BTstruct 10 false) 1 1 td_i32s td_i32s =
    VErr (BitfieldUnsupported 1).
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness D1.2: Bitfield signedness mismatch (signed vs unsigned 32-bit)    *)
(* ========================================================================= *)

Definition td_bf_sg_s : bf_member_desc :=
  mk_bf_member_desc (BMember_bitfield 2 BI32 BSigned td_noattr 32 false) 0 0.
Definition td_bf_sg_u : bf_member_desc :=
  mk_bf_member_desc (BMember_bitfield 2 BI32 BUnsigned td_noattr 32 false) 0 0.

Definition td_comp_sg_s : bf_comp_desc :=
  mk_bf_comp_desc 11 true false 4 4 [td_bf_sg_s].
Definition td_comp_sg_u : bf_comp_desc :=
  mk_bf_comp_desc 11 true false 4 4 [td_bf_sg_u].

Definition naive_bf_member_ignore_sg (m1 m2 : bf_member_desc) : bool :=
  match bm_member m1, bm_member m2 with
  | BMember_bitfield id1 sz1 _ _ w1 p1, BMember_bitfield id2 sz2 _ _ w2 p2 =>
      Z.eqb id1 id2 && bintsize_eqb sz1 sz2 && Z.eqb w1 w2 && Bool.eqb p1 p2
  | _, _ => false
  end.

Theorem refute_naive_tierd_bf_signedness_mismatch :
  naive_bf_member_ignore_sg td_bf_sg_s td_bf_sg_u = true /\
  bmember_type (bm_member td_bf_sg_s) <> bmember_type (bm_member td_bf_sg_u).
Proof. split; [reflexivity | discriminate]. Qed.

Theorem validator_rejects_tierd_bf_signedness_mismatch :
  check_composite_env_bf [td_comp_sg_s] [td_comp_sg_u] = VErr (BitfieldUnsupported 2) /\
  validate_bf_access [td_comp_sg_s] [td_comp_sg_u] (BTstruct 11 false) 2 2 td_i32s td_i32s =
    VErr (BitfieldUnsupported 2).
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness D1.3: Bitfield bit-offset mismatch (bit 0 vs bit 1)               *)
(* ========================================================================= *)

Definition td_bf_ofs0 : bf_member_desc :=
  mk_bf_member_desc (BMember_bitfield 1 BI32 BUnsigned td_noattr 4 false) 0 0.
Definition td_bf_ofs1 : bf_member_desc :=
  mk_bf_member_desc (BMember_bitfield 1 BI32 BUnsigned td_noattr 4 false) 0 1.

Definition td_comp_ofs0 : bf_comp_desc :=
  mk_bf_comp_desc 12 true false 4 4 [td_bf_ofs0].
Definition td_comp_ofs1 : bf_comp_desc :=
  mk_bf_comp_desc 12 true false 4 4 [td_bf_ofs1].

Theorem refute_naive_tierd_bf_bit_offset_mismatch :
  naive_bf_member_ignore_sg td_bf_ofs0 td_bf_ofs1 = true /\
  bm_bit_ofs td_bf_ofs0 <> bm_bit_ofs td_bf_ofs1.
Proof. split; [reflexivity | discriminate]. Qed.

Theorem validator_rejects_tierd_bf_bit_offset_mismatch :
  check_composite_env_bf [td_comp_ofs0] [td_comp_ofs1] = VErr (BitfieldUnsupported 1) /\
  validate_bf_access [td_comp_ofs0] [td_comp_ofs1] (BTstruct 12 false) 1 1 td_i32s td_i32s =
    VErr (BitfieldUnsupported 1).
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness D1.4: Packed struct with bitfield (fail-closed ABI divergence)    *)
(* ========================================================================= *)

Definition td_comp_packed : bf_comp_desc :=
  mk_bf_comp_desc 13 true true 4 1 [td_bf_w5].
Definition td_comp_unpacked : bf_comp_desc :=
  mk_bf_comp_desc 13 true false 4 4 [td_bf_w5].

Definition naive_bf_comp_ignore_packed (c1 c2 : bf_comp_desc) : bool :=
  Z.eqb (bcd_id c1) (bcd_id c2) && Z.eqb (bcd_sizeof c1) (bcd_sizeof c2).

Theorem refute_naive_tierd_bf_packed_struct :
  naive_bf_comp_ignore_packed td_comp_packed td_comp_unpacked = true /\
  bcd_packed td_comp_packed = true.
Proof. split; reflexivity. Qed.

Theorem validator_rejects_tierd_bf_packed_struct :
  check_composite_env_bf [td_comp_packed] [td_comp_unpacked] = VErr (BitfieldUnsupported 13) /\
  check_composite_env_bf [td_comp_packed] [td_comp_packed] = VErr (BitfieldUnsupported 13) /\
  validate_bf_access [td_comp_packed] [td_comp_packed] (BTstruct 13 false) 1 1 td_i32s td_i32s =
    VErr (BitfieldUnsupported 13).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness D2.1: Variadic fixed-prefix type mismatch (int vs const char ptr) *)
(* ========================================================================= *)

Definition td_sig_printf : bfunsig :=
  mk_bfunsig 50 [td_cstr] td_i32s (Some 1).

Definition td_fn_printf_cil : cil_expr :=
  CEVar 50 (BTfunction [td_cstr] td_i32s).
Definition td_fn_printf_cl : clight_expr :=
  KEVar 50 (BTfunction [td_cstr] td_i32s).

Definition naive_vararg_call_arity_only (s : bfunsig) (nargs : Z) : bool :=
  match bfs_vararg_fixed_arity s with
  | Some n => Z.geb nargs n
  | None => false
  end.

Theorem refute_naive_tierd_vararg_fixed_mismatch :
  naive_vararg_call_arity_only td_sig_printf 1 = true /\
  vararg_fixed_arg_compat td_i32s td_cstr = false.
Proof. split; reflexivity. Qed.

Theorem validator_rejects_tierd_vararg_fixed_mismatch :
  validate_vararg_call_bf nil nil [td_sig_printf] [td_sig_printf] nil
    None td_fn_printf_cil [CEConstInt 42 td_i32s]
    None td_fn_printf_cl [KEConstInt 42 td_i32s] =
    VErr (TypeOrSignednessMismatch 60).
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Witness D2.2: Unpromoted float32 / char in variadic tail                  *)
(* ========================================================================= *)

Theorem refute_naive_tierd_vararg_unpromoted_tail :
  naive_vararg_call_arity_only td_sig_printf 2 = true /\
  is_c99_default_promoted_type td_f32 = false /\
  is_c99_default_promoted_type td_i8s = false.
Proof. repeat split; reflexivity. Qed.

Theorem validator_rejects_tierd_vararg_unpromoted_tail :
  validate_vararg_call_bf nil nil [td_sig_printf] [td_sig_printf] nil
    None td_fn_printf_cil [CEVar 1 td_cstr; CEVar 2 td_f32]
    None td_fn_printf_cl [KEVar 1 td_cstr; KEVar 2 td_f32] =
    VErr (TypeOrSignednessMismatch 61) /\
  validate_vararg_call_bf nil nil [td_sig_printf] [td_sig_printf] nil
    None td_fn_printf_cil [CEVar 1 td_cstr; CEVar 2 td_i8s]
    None td_fn_printf_cl [KEVar 1 td_cstr; KEVar 2 td_i8s] =
    VErr (TypeOrSignednessMismatch 61).
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness D2.3: Unwhitelisted variadic extern & variadic function def       *)
(* ========================================================================= *)

Definition td_sig_sprintf : bfunsig :=
  mk_bfunsig 51 [td_cstr; td_cstr] td_i32s (Some 2).

Definition td_gsyms_va : list id_binding :=
  [mk_id_binding td_nm_printf 50; mk_id_binding td_nm_sprintf 51].

Definition td_spec_unlisted : vararg_extern_spec_entry :=
  mk_vararg_extern_spec td_nm_sprintf td_sig_sprintf ExtIoPure true false.

Definition td_spec_vararg_def : vararg_extern_spec_entry :=
  mk_vararg_extern_spec td_nm_printf td_sig_printf ExtIoPure true true.

Definition naive_accept_any_vararg_spec (e : vararg_extern_spec_entry) : bool :=
  ves_audited e && vararg_funsig_wf (ves_sig e).

Theorem refute_naive_tierd_vararg_unlisted_and_def :
  naive_accept_any_vararg_spec td_spec_unlisted = true /\
  naive_accept_any_vararg_spec td_spec_vararg_def = true /\
  ves_is_vararg_def td_spec_vararg_def = true.
Proof. repeat split; reflexivity. Qed.

Theorem validator_rejects_tierd_vararg_unlisted_and_def :
  lookup_audited_vararg_libc_template true true 0 td_nm_sprintf = None /\
  validate_vararg_extern_table_audited true true 0 td_gsyms_va [td_spec_unlisted] =
    VErr (UnresolvedExtern 51) /\
  validate_vararg_extern_table_audited true true 0 td_gsyms_va [td_spec_vararg_def] =
    VErr (UnsupportedAsmOrGnuExt 50).
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Witness D3: Unsound multi-use temp collapsing across memory/var write     *)
(* ========================================================================= *)

Definition buggy_multiuse_inline_var (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet kid sub) rest => subst_ktemp_stmt_rec kid sub rest
  | other => other
  end.

Definition td_ks_mem_write_hazard : clight_stmt :=
  KSSeq (KSSet 61 (KEVar 1 td_i32s))
    (KSSeq (KSAssign (KEVar 1 td_i32s) (KEConstInt 99 td_i32s))
      (KSSeq (KSAssign (KEVar 2 td_i32s) (KETemp 61 td_i32s))
             (KSAssign (KEVar 3 td_i32s) (KETemp 61 td_i32s)))).

Definition td_cs_after_write : cil_stmt :=
  CSSeq (CSAssign (CLVar 1 td_i32s) (CEConstInt 99 td_i32s))
    (CSSeq (CSAssign (CLVar 2 td_i32s) (CEVar 1 td_i32s))
           (CSAssign (CLVar 3 td_i32s) (CEVar 1 td_i32s))).

Theorem refute_naive_tierd_multiuse_across_write :
  validate_stmt nil td_cs_after_write (buggy_multiuse_inline_var td_ks_mem_write_hazard) = VOk nil.
Proof. reflexivity. Qed.

Theorem validator_rejects_tierd_multiuse_across_write :
  norm_tierd_multiuse_temp_clight td_ks_mem_write_hazard = td_ks_mem_write_hazard /\
  validate_stmt nil td_cs_after_write (norm_tierd_multiuse_temp_clight td_ks_mem_write_hazard) =
    VErr (ControlFlowMismatch 10).
Proof. split; reflexivity. Qed.
