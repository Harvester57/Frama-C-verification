(** * CilClightBitfieldVararg: Decidable Tier D translation validators for
      CompCert 3.18 bitfields (D1 / D-BF-A) and audited external variadic
      call sites (D2 / AST.cc_vararg).

    Purely constructive, zero custom axioms, all top-level Theorems Closed
    under the global context. Keeps all pre-existing Tier A/B/C validators
    and AST constructors intact for strict backward compatibility. *)

From Stdlib Require Import ZArith Lia Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep CilClightNormalize CilClightValidator
  MultiTuIdExtern.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. D1: Bitfield composite environment validation (fail-closed on packed)  *)
(* ========================================================================= *)

Fixpoint lookup_bf_comp (ce : list bf_comp_desc) (cid : Z)
  : option bf_comp_desc :=
  match ce with
  | nil => None
  | c :: tl => if Z.eqb (bcd_id c) cid then Some c else lookup_bf_comp tl cid
  end.

Fixpoint lookup_bf_member (ms : list bf_member_desc) (fid : Z)
  : option bf_member_desc :=
  match ms with
  | nil => None
  | m :: tl =>
      if Z.eqb (bmember_name (bm_member m)) fid then Some m
      else lookup_bf_member tl fid
  end.

Definition check_bf_member_wf (m : bf_member_desc) : validation_result unit :=
  match bm_member m with
  | BMember_plain fid ty =>
      if negb (Z.gtb fid 0) then
        VErr (MachdepMismatch 50)
      else if negb (Z.geb (bm_byte_ofs m) 0) then
        VErr (MachdepMismatch 51)
      else if negb (Z.eqb (bm_bit_ofs m) 0) then
        VErr (BitfieldUnsupported fid)
      else if negb (btype_array_lens_nonneg ty) then
        VErr (TypeOrSignednessMismatch 50)
      else
        VOk tt
  | BMember_bitfield fid sz sg a w pad =>
      if negb (battr_wf a) then
        VErr (MachdepMismatch 52)
      else if negb (Z.leb 0 w && Z.leb w (bitsize_bintsize sz)) then
        VErr (BitfieldUnsupported fid)
      else if negb (Z.geb (bm_byte_ofs m) 0) then
        VErr (MachdepMismatch 53)
      else if negb (Z.leb 0 (bm_bit_ofs m)) then
        VErr (BitfieldUnsupported fid)
      else if negb (Z.leb (bm_bit_ofs m + w) (bitsize_carrier_bintsize sz)) then
        VErr (BitfieldUnsupported fid)
      else if negb pad && negb (Z.gtb fid 0 && Z.gtb w 0) then
        VErr (BitfieldUnsupported fid)
      else
        VOk tt
  end.

Definition check_bf_member_pair (m1 m2 : bf_member_desc) : validation_result unit :=
  vbind (check_bf_member_wf m1) (fun _ =>
  vbind (check_bf_member_wf m2) (fun _ =>
    match bm_member m1, bm_member m2 with
    | BMember_plain id1 t1, BMember_plain id2 t2 =>
        if negb (Z.eqb id1 id2) then
          VErr (MachdepMismatch 54)
        else if negb (Z.eqb (bm_byte_ofs m1) (bm_byte_ofs m2)) then
          VErr (MachdepMismatch 55)
        else if negb (Z.eqb (bm_bit_ofs m1) (bm_bit_ofs m2)) then
          VErr (BitfieldUnsupported id1)
        else
          validate_type t1 t2
    | BMember_bitfield id1 sz1 sg1 a1 w1 p1,
      BMember_bitfield id2 sz2 sg2 a2 w2 p2 =>
        if negb (Bool.eqb p1 p2) then
          VErr (BitfieldUnsupported id1)
        else if negb (Z.eqb id1 id2) then
          VErr (MachdepMismatch 56)
        else if negb (bintsize_eqb sz1 sz2) then
          VErr (BitfieldUnsupported id1)
        else if negb (bsignedness_eqb sg1 sg2) then
          VErr (BitfieldUnsupported id1)
        else if negb (Z.eqb w1 w2) then
          VErr (BitfieldUnsupported id1)
        else if negb (Bool.eqb (ba_volatile a1) (ba_volatile a2)) then
          VErr (VolatileMismatch id1)
        else if negb (opt_z_eqb (ba_alignas a1) (ba_alignas a2)) then
          VErr (MachdepMismatch 57)
        else if negb (Z.eqb (bm_byte_ofs m1) (bm_byte_ofs m2)) then
          VErr (MachdepMismatch 58)
        else if negb (Z.eqb (bm_bit_ofs m1) (bm_bit_ofs m2)) then
          VErr (BitfieldUnsupported id1)
        else
          VOk tt
    | BMember_plain _ _, BMember_bitfield id2 _ _ _ _ _ =>
        VErr (BitfieldUnsupported id2)
    | BMember_bitfield id1 _ _ _ _ _, BMember_plain _ _ =>
        VErr (BitfieldUnsupported id1)
    end)).

Fixpoint check_bf_members_pair (ms1 ms2 : list bf_member_desc)
  : validation_result unit :=
  match ms1, ms2 with
  | nil, nil => VOk tt
  | m1 :: t1, m2 :: t2 =>
      vbind (check_bf_member_pair m1 m2) (fun _ => check_bf_members_pair t1 t2)
  | _, _ => VErr (MachdepMismatch 59)
  end.

Definition check_bf_comp_pair (c1 c2 : bf_comp_desc) : validation_result unit :=
  if bcd_packed c1 || bcd_packed c2 then
    VErr (BitfieldUnsupported (bcd_id c1))
  else if negb (Z.gtb (bcd_id c1) 0 && Z.eqb (bcd_id c1) (bcd_id c2)) then
    VErr (MachdepMismatch 60)
  else if negb (Bool.eqb (bcd_is_struct c1) (bcd_is_struct c2)) then
    VErr (MachdepMismatch 61)
  else if negb (Z.eqb (bcd_sizeof c1) (bcd_sizeof c2)) then
    VErr (MachdepMismatch 62)
  else if negb (Z.eqb (bcd_alignof c1) (bcd_alignof c2)) then
    VErr (MachdepMismatch 63)
  else
    check_bf_members_pair (bcd_members c1) (bcd_members c2).

Fixpoint has_bf_comp_id (cid : Z) (ce : list bf_comp_desc) : bool :=
  match ce with
  | nil => false
  | c :: tl => Z.eqb (bcd_id c) cid || has_bf_comp_id cid tl
  end.

Fixpoint no_dup_bf_comp_ids (ce : list bf_comp_desc) : bool :=
  match ce with
  | nil => true
  | c :: tl => negb (has_bf_comp_id (bcd_id c) tl) && no_dup_bf_comp_ids tl
  end.

Fixpoint check_bf_comp_list_pair (ce1 ce2 : list bf_comp_desc)
  : validation_result unit :=
  match ce1, ce2 with
  | nil, nil => VOk tt
  | c1 :: t1, c2 :: t2 =>
      vbind (check_bf_comp_pair c1 c2) (fun _ => check_bf_comp_list_pair t1 t2)
  | _, _ => VErr (MachdepMismatch 65)
  end.

Definition check_composite_env_bf (ce1 ce2 : list bf_comp_desc)
  : validation_result unit :=
  if negb (no_dup_bf_comp_ids ce1) then
    VErr (MachdepMismatch 64)
  else
    check_bf_comp_list_pair ce1 ce2.

(* ========================================================================= *)
(* 2. D1: Bitfield-aware expression and lvalue validators                    *)
(* ========================================================================= *)

Definition extract_comp_kind_id (t : btype) : option (bool * Z) :=
  match t with
  | BTstruct cid _ => Some (true, cid)
  | BTunion cid _ => Some (false, cid)
  | _ => None
  end.

Definition validate_bf_access (ce1 ce2 : list bf_comp_desc)
  (base_ty : btype) (fid1 fid2 : Z) (ty1 ty2 : btype) : validation_result unit :=
  if negb (Z.gtb fid1 0 && Z.eqb fid1 fid2) then
    VErr (BitfieldUnsupported fid1)
  else
    match extract_comp_kind_id base_ty with
    | None => VErr (BitfieldUnsupported fid1)
    | Some (is_struct, cid) =>
        match lookup_bf_comp ce1 cid, lookup_bf_comp ce2 cid with
        | Some c1, Some c2 =>
            if bcd_packed c1 || bcd_packed c2 then
              VErr (BitfieldUnsupported cid)
            else if negb (Bool.eqb (bcd_is_struct c1) is_struct &&
                          Bool.eqb (bcd_is_struct c2) is_struct) then
              VErr (MachdepMismatch 66)
            else
              match lookup_bf_member (bcd_members c1) fid1,
                    lookup_bf_member (bcd_members c2) fid2 with
              | Some m1, Some m2 =>
                  match bm_member m1, bm_member m2 with
                  | BMember_bitfield _ _ _ _ _ false,
                    BMember_bitfield _ _ _ _ _ false =>
                      vbind (check_bf_member_pair m1 m2) (fun _ =>
                      vbind (validate_type ty1 ty2) (fun _ =>
                        if btype_eqb ty1 (bmember_type (bm_member m1)) then
                          VOk tt
                        else
                          VErr (BitfieldUnsupported fid1)))
                  | _, _ => VErr (BitfieldUnsupported fid1)
                  end
              | _, _ => VErr (BitfieldUnsupported fid1)
              end
        | _, _ => VErr (BitfieldUnsupported fid1)
        end
    end.

Fixpoint validate_expr_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (ce : cil_expr) (ke : clight_expr) : validation_result unit :=
  match ce, ke with
  | CESideEffectHazard c _, _ =>
      VErr (EvalOrderSideEffectHazard c)
  | CECond _ _ _ _, _ =>
      VErr (ImplicitCastMismatch 3)
  | CEBitfield e1 f1 t1, KEField e2 f2 t2 =>
      vbind (validate_expr_bf ce1 ce2 tm e1 e2) (fun _ =>
        validate_bf_access ce1 ce2 (cil_typeof e1) f1 f2 t1 t2)
  | CEBitfield _ fid _, _ =>
      VErr (BitfieldUnsupported fid)
  | CEConstInt v1 t1, KEConstInt v2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb v1 v2 then VOk tt else VErr (TypeOrSignednessMismatch 2))
  | CEConstLong v1 t1, KEConstLong v2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb v1 v2 then VOk tt else VErr (TypeOrSignednessMismatch 3))
  | CEConstFloat32 b1 t1, KEConstFloat32 b2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb b1 b2 then VOk tt else VErr (FloatLiteralMismatch 1))
  | CEConstFloat64 b1 t1, KEConstFloat64 b2 t2 =>
      vbind (validate_type t1 t2) (fun _ =>
        if Z.eqb b1 b2 then VOk tt else VErr (FloatLiteralMismatch 2))
  | CEConstFloat32 _ _, _ | CEConstFloat64 _ _, _
  | _, KEConstFloat32 _ _ | _, KEConstFloat64 _ _ =>
      VErr (FloatLiteralMismatch 3)
  | CEVar id1 t1, KEVar id2 t2 =>
      if negb (Z.gtb id1 0 && Z.eqb id1 id2) then
        VErr (TypeOrSignednessMismatch 4)
      else
        validate_type t1 t2
  | CETemp cid t1, KETemp kid t2 =>
      if negb (tm_match tm cid kid) then
        VErr (ControlFlowMismatch 4)
      else
        validate_type t1 t2
  | CEDeref e1 t1, KEDeref e2 t2 =>
      vbind (validate_type t1 t2) (fun _ => validate_expr_bf ce1 ce2 tm e1 e2)
  | CEAddrof e1 t1, KEAddrof e2 t2 =>
      match e1 with
      | CEBitfield _ fid _ => VErr (BitfieldUnsupported fid)
      | _ => vbind (validate_type t1 t2) (fun _ => validate_expr_bf ce1 ce2 tm e1 e2)
      end
  | CEUnop op1 e1 t1, KEUnop op2 e2 t2 =>
      if negb (bunop_eqb op1 op2) then
        VErr (TypeOrSignednessMismatch 5)
      else
        vbind (validate_type t1 t2) (fun _ => validate_expr_bf ce1 ce2 tm e1 e2)
  | CEBinop op1 a1 b1 t1, KEBinop op2 a2 b2 t2 =>
      if negb (bbinop_eqb op1 op2) then
        VErr (TypeOrSignednessMismatch 6)
      else
        vbind (validate_type t1 t2) (fun _ =>
        vbind (validate_expr_bf ce1 ce2 tm a1 a2) (fun _ =>
          validate_expr_bf ce1 ce2 tm b1 b2))
  | CECast e1 t1, KECast e2 t2 =>
      vbind (validate_cast_type t1 t2) (fun _ => validate_expr_bf ce1 ce2 tm e1 e2)
  | CECast _ _, _ | _, KECast _ _ =>
      VErr (ImplicitCastMismatch 2)
  | CEField e1 f1 t1, KEField e2 f2 t2 =>
      if negb (Z.gtb f1 0 && Z.eqb f1 f2) then
        VErr (TypeOrSignednessMismatch 7)
      else
        vbind (validate_type t1 t2) (fun _ => validate_expr_bf ce1 ce2 tm e1 e2)
  | CESizeof a1 t1, KESizeof a2 t2 =>
      vbind (validate_type a1 a2) (fun _ => validate_type t1 t2)
  | CEAlignof a1 t1, KEAlignof a2 t2 =>
      vbind (validate_type a1 a2) (fun _ => validate_type t1 t2)
  | _, _ =>
      VErr (TypeOrSignednessMismatch 8)
  end.

Fixpoint validate_expr_list_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (ces : list cil_expr) (kes : list clight_expr) : validation_result unit :=
  match ces, kes with
  | nil, nil => VOk tt
  | c :: ct, k :: kt =>
      vbind (validate_expr_bf ce1 ce2 tm c k)
        (fun _ => validate_expr_list_bf ce1 ce2 tm ct kt)
  | _, _ => VErr (TypeOrSignednessMismatch 9)
  end.

Definition validate_lval_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (lv : cil_lval) (ke : clight_expr) : validation_result unit :=
  validate_expr_bf ce1 ce2 tm (cil_lval_to_expr lv) ke.

(* ========================================================================= *)
(* 3. D2: External variadic call-site validation (AST.cc_vararg)             *)
(* ========================================================================= *)

Fixpoint lookup_bfunsig (sigs : list bfunsig) (fid : Z) : option bfunsig :=
  match sigs with
  | nil => None
  | s :: tl => if Z.eqb (bfs_id s) fid then Some s else lookup_bfunsig tl fid
  end.

Definition callee_direct_id (fn_expr : cil_expr) : option Z :=
  match fn_expr with
  | CEVar fid _ => Some fid
  | CEAddrof (CEVar fid _) _ => Some fid
  | _ => None
  end.

Definition vararg_fixed_arg_compat (arg_ty param_ty : btype) : bool :=
  if btype_eqb arg_ty param_ty then true
  else
    match arg_ty, param_ty with
    | BTarray elem _ false, BTpointer elem' false => btype_eqb elem elem'
    | BTint _ _ false, BTint _ _ false
    | BTint _ _ false, BTlong _ false
    | BTlong _ false, BTint _ _ false
    | BTlong _ false, BTlong _ false => true
    | _, _ => false
    end.

Definition is_c99_default_arg_promotion (t_narrow t_prom : btype) : bool :=
  match t_narrow, t_prom with
  | BTint BI8 _ false, BTint BI32 BSigned false => true
  | BTint BI16 _ false, BTint BI32 BSigned false => true
  | BTint BIBool _ false, BTint BI32 BSigned false => true
  | BTfloat BF32 false, BTfloat BF64 false => true
  | _, _ => false
  end.

Definition validate_vararg_tail_arg_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (a1 : cil_expr) (a2 : clight_expr) : validation_result unit :=
  match a1 with
  | CECast e1 t_prom =>
      if is_c99_default_arg_promotion (clight_typeof a2) t_prom then
        match validate_expr_bf ce1 ce2 tm e1 a2 with
        | VOk tt => VOk tt
        | VErr _ =>
            vbind (validate_expr_bf ce1 ce2 tm a1 a2) (fun _ =>
              if is_c99_default_promoted_type t_prom then VOk tt
              else VErr (TypeOrSignednessMismatch 61))
        end
      else
        vbind (validate_expr_bf ce1 ce2 tm a1 a2) (fun _ =>
          if is_c99_default_promoted_type t_prom then VOk tt
          else VErr (TypeOrSignednessMismatch 61))
  | _ =>
      vbind (validate_expr_bf ce1 ce2 tm a1 a2) (fun _ =>
        if is_c99_default_promoted_type (cil_typeof a1) then VOk tt
        else VErr (TypeOrSignednessMismatch 61))
  end.

Fixpoint validate_vararg_tail_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (args1 : list cil_expr) (args2 : list clight_expr) : validation_result unit :=
  match args1, args2 with
  | nil, nil => VOk tt
  | a1 :: tl1, a2 :: tl2 =>
      vbind (validate_vararg_tail_arg_bf ce1 ce2 tm a1 a2) (fun _ =>
        validate_vararg_tail_bf ce1 ce2 tm tl1 tl2)
  | _, _ => VErr (TypeOrSignednessMismatch 62)
  end.

Fixpoint validate_vararg_call_args_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (fixed_tys : list btype) (args1 : list cil_expr) (args2 : list clight_expr)
  : validation_result unit :=
  match fixed_tys with
  | nil => validate_vararg_tail_bf ce1 ce2 tm args1 args2
  | fty :: ftl =>
      match args1, args2 with
      | a1 :: tl1, a2 :: tl2 =>
          vbind (validate_expr_bf ce1 ce2 tm a1 a2) (fun _ =>
            if negb (vararg_fixed_arg_compat (cil_typeof a1) fty) then
              VErr (TypeOrSignednessMismatch 60)
            else
              validate_vararg_call_args_bf ce1 ce2 tm ftl tl1 tl2)
      | _, _ => VErr (TypeOrSignednessMismatch 63)
      end
  end.

Definition check_vararg_sig_pair (s1 s2 : bfunsig) : validation_result unit :=
  if negb (Z.gtb (bfs_id s1) 0 && bfunsig_eqb s1 s2) then
    VErr (CrossTuInterfaceMismatch (bfs_id s1))
  else if negb (vararg_funsig_wf s1) then
    VErr (CrossTuInterfaceMismatch (bfs_id s1))
  else
    VOk tt.

Fixpoint check_vararg_sigs_pair (ss1 ss2 : list bfunsig) : validation_result unit :=
  match ss1, ss2 with
  | nil, nil => VOk tt
  | s1 :: t1, s2 :: t2 =>
      vbind (check_vararg_sig_pair s1 s2) (fun _ => check_vararg_sigs_pair t1 t2)
  | _, _ => VErr (CrossTuInterfaceMismatch 0)
  end.

Definition validate_vararg_call_bf (ce1 ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (tm : temp_map)
  (ret1 : option Z) (fn1 : cil_expr) (args1 : list cil_expr)
  (ret2 : option Z) (fn2 : clight_expr) (args2 : list clight_expr)
  : validation_result temp_map :=
  match callee_direct_id fn1 with
  | None => VErr (UnresolvedExtern 0)
  | Some fid =>
      match lookup_bfunsig va1 fid, lookup_bfunsig va2 fid with
      | Some s1, Some s2 =>
          vbind (check_vararg_sig_pair s1 s2) (fun _ =>
          vbind (validate_expr_bf ce1 ce2 tm fn1 fn2) (fun _ =>
            match unwrap_fn_sig (cil_typeof fn1) with
            | Some (pts, res) =>
                if negb (btype_list_eqb pts (bfs_args s1) &&
                         btype_eqb res (bfs_res s1)) then
                  VErr (CrossTuInterfaceMismatch fid)
                else
                  match bfs_vararg_fixed_arity s1 with
                  | None => VErr (CrossTuInterfaceMismatch fid)
                  | Some n =>
                      if negb (Z.geb (Z.of_nat (length args1)) n) then
                        VErr (TypeOrSignednessMismatch 63)
                      else
                        vbind (validate_vararg_call_args_bf ce1 ce2 tm
                                 (bfs_args s1) args1 args2) (fun _ =>
                          match ret1, ret2 with
                          | None, None => VOk tm
                          | Some cid, Some kid => tm_bind tm cid kid
                          | _, _ => VErr (ControlFlowMismatch 6)
                          end)
                  end
            | None => VErr (TypeOrSignednessMismatch 22)
            end))
      | _, _ => VErr (UnresolvedExtern fid)
      end
  end.

Definition validate_call_target_bf (ce1 ce2 : list bf_comp_desc) (tm : temp_map)
  (fn1 : cil_expr) (fn2 : clight_expr) : validation_result unit :=
  vbind (validate_indirect_call_sig (cil_typeof fn1) (clight_typeof fn2)) (fun _ =>
    validate_expr_bf ce1 ce2 tm fn1 fn2).

(* ========================================================================= *)
(* 4. Bitfield + Variadic Statement, Function, and Program Validators        *)
(* ========================================================================= *)

Fixpoint validate_stmt_bf (bf_ce1 bf_ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (ce_cil ce_clight : list comp_desc)
  (decl_lbls : list Z) (sret_ctx : option (Z * btype))
  (sret_slots : list (Z * btype)) (tm : temp_map)
  (cs : cil_stmt) (ks : clight_stmt) {struct cs} : validation_result temp_map :=
  match cs, ks with
  | CSAsm c, _ | _, KSAsm c => VErr (UnsupportedAsmOrGnuExt c)
  | CSGnuExt c, _ => VErr (UnsupportedAsmOrGnuExt c)
  | CSGoto l1, KSGoto l2 =>
      if Z.gtb l1 0 && Z.eqb l1 l2 && z_in_zlist_b l1 decl_lbls then VOk tm
      else VErr (ControlFlowMismatch l1)
  | CSGoto l, _ | _, KSGoto l => VErr (ControlFlowMismatch l)
  | CSLabel l1 b1, KSLabel l2 b2 =>
      if negb (Z.gtb l1 0 && Z.eqb l1 l2 && z_in_zlist_b l1 decl_lbls) then
        VErr (ControlFlowMismatch l1)
      else
        validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
          decl_lbls sret_ctx sret_slots tm b1 b2
  | CSLabel l _, _ | _, KSLabel l _ => VErr (ControlFlowMismatch l)
  | CSSkip, KSSkip => VOk tm
  | CSAssign lv rhs, KSAssign lhs' rhs' =>
      if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_lval_bf bf_ce1 bf_ce2 tm lv lhs') (fun _ =>
        vbind (validate_expr_bf bf_ce1 bf_ce2 tm rhs rhs') (fun _ => VOk tm))
  | CSAssign lv rhs, KSSeq (KSSet kid sub) (KSAssign lhs' rhs') =>
      if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
                    negb (expr_has_clight_temp kid sub) &&
                    negb (expr_has_clight_temp kid lhs') &&
                    expr_has_clight_temp kid rhs') then
        VErr (ControlFlowMismatch 5)
      else
        vbind (validate_lval_bf bf_ce1 bf_ce2 tm lv lhs') (fun _ =>
        vbind (validate_expr_bf bf_ce1 bf_ce2 tm rhs (inline_clight_temp kid sub rhs'))
          (fun _ => VOk tm))
  | CSAssign _ _, KSVolatileStore _ _ _ | CSVolatileStore _ _ _, KSAssign _ _ =>
      VErr (VolatileMismatch 4)
  | CSSetTemp cid rhs, KSSet kid rhs' =>
      vbind (validate_expr_bf bf_ce1 bf_ce2 tm rhs rhs') (fun _ => tm_bind tm cid kid)
  | CSCall ret1 fn1 args1, KSCall ret2 fn2 args2 =>
      let is_va :=
        match callee_direct_id fn1 with
        | Some fid =>
            match lookup_bfunsig va1 fid, lookup_bfunsig va2 fid with
            | Some _, _ | _, Some _ => true
            | None, None => false
            end
        | None => false
        end in
      if is_va then
        validate_vararg_call_bf bf_ce1 bf_ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2
      else
        match ret1, ret2, args2 with
        | None, None, KEAddrof (KEVar slot st_s) pty_s :: args2_tl =>
            if sret_slot_matches sret_slots slot st_s pty_s then
              vbind (validate_sret_call_target ce_cil ce_clight tm st_s fn1 fn2) (fun _ =>
              vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1 args2_tl) (fun _ =>
              vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
            else
              vbind (validate_call_target_bf bf_ce1 bf_ce2 tm fn1 fn2) (fun _ =>
              vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1
                       (KEAddrof (KEVar slot st_s) pty_s :: args2_tl)) (fun _ =>
              vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
        | _, _, _ =>
            vbind (validate_call_target_bf bf_ce1 bf_ce2 tm fn1 fn2) (fun _ =>
            vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1 args2) (fun _ =>
            vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ =>
              match ret1, ret2 with
              | None, None => VOk tm
              | Some cid, Some kid => tm_bind tm cid kid
              | _, _ => VErr (ControlFlowMismatch 6)
              end)))
        end
  | CSVolatileLoad r1 a1 t1, KSVolatileLoad r2 a2 t2 =>
      if negb (btype_eqb t1 t2) then VErr (VolatileMismatch 5)
      else vbind (validate_expr_bf bf_ce1 bf_ce2 tm a1 a2) (fun _ => tm_bind tm r1 r2)
  | CSVolatileStore a1 v1 t1, KSVolatileStore a2 v2 t2 =>
      if negb (btype_eqb t1 t2) then VErr (VolatileMismatch 6)
      else vbind (validate_expr_bf bf_ce1 bf_ce2 tm a1 a2) (fun _ =>
           vbind (validate_expr_bf bf_ce1 bf_ce2 tm v1 v2) (fun _ => VOk tm))
  | CSVolatileLoad _ _ _, _ | _, KSVolatileLoad _ _ _
  | CSVolatileStore _ _ _, _ | _, KSVolatileStore _ _ _ =>
      VErr (VolatileMismatch 7)
  | CSSeq (CSCall (Some cid) fn1 args1) (CSAssign lv (CETemp cid' st1)),
    KSSeq (KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2)) (KSAssign lhs' (KEVar slot' st_s')) =>
      if negb (Z.eqb cid cid' && Z.eqb slot slot' && btype_eqb st1 st_s && btype_eqb st_s st_s' &&
               sret_slot_matches sret_slots slot st_s pty_s) then
        VErr (ControlFlowMismatch 26)
      else if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_sret_call_target ce_cil ce_clight tm st_s fn1 fn2) (fun _ =>
        vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1 args2) (fun _ =>
        vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ =>
        vbind (validate_lval_bf bf_ce1 bf_ce2 tm lv lhs') (fun _ =>
        vbind (validate_type (cil_lval_typeof lv) st_s) (fun _ => VOk tm)))))
  | CSSeq (CSCall (Some cid) fn1 args1) (CSSeq (CSAssign lv (CETemp cid' st1)) rest1),
    KSSeq (KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2))
          (KSSeq (KSAssign lhs' (KEVar slot' st_s')) rest2) =>
      if negb (Z.eqb cid cid' && Z.eqb slot slot' && btype_eqb st1 st_s && btype_eqb st_s st_s' &&
               sret_slot_matches sret_slots slot st_s pty_s) then
        VErr (ControlFlowMismatch 26)
      else if btype_volatile (cil_lval_typeof lv) || btype_volatile (clight_typeof lhs') then
        VErr (VolatileMismatch 3)
      else
        vbind (validate_sret_call_target ce_cil ce_clight tm st_s fn1 fn2) (fun _ =>
        vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1 args2) (fun _ =>
        vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ =>
        vbind (validate_lval_bf bf_ce1 bf_ce2 tm lv lhs') (fun _ =>
        vbind (validate_type (cil_lval_typeof lv) st_s) (fun _ =>
          validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
            decl_lbls sret_ctx sret_slots tm rest1 rest2)))))
  | CSSeq (CSCall (Some cid) fn1 args1) (CSReturn (Some (CETemp cid' st1))),
    KSSeq (KSCall None fn2 (KEAddrof (KEVar slot st_s) pty_s :: args2))
          (KSSeq (KSAssign (KEDeref (KEVar rid pty_r) st2) (KEVar slot' st_s')) (KSReturn None)) =>
      match sret_ctx with
      | Some (res_id, st_ty) =>
          if negb (Z.eqb cid cid' && Z.eqb slot slot' && Z.eqb rid res_id &&
                   btype_eqb st1 st_ty && btype_eqb st_s st_ty && btype_eqb st_s' st_ty &&
                   btype_eqb st2 st_ty && btype_eqb pty_r (BTpointer st_ty false) &&
                   sret_slot_matches sret_slots slot st_s pty_s) then
            VErr (ControlFlowMismatch 27)
          else
            vbind (validate_sret_call_target ce_cil ce_clight tm st_ty fn1 fn2) (fun _ =>
            vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1 args2) (fun _ =>
            vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
      | None => VErr (ControlFlowMismatch 27)
      end
  | CSSeq (CSCall (Some cid) fn1 args1) (CSReturn (Some (CETemp cid' st1))),
    KSSeq (KSCall None fn2 (KEVar rid pty_r :: args2)) (KSReturn None) =>
      match sret_ctx with
      | Some (res_id, st_ty) =>
          if negb (Z.eqb cid cid' && Z.eqb rid res_id &&
                   btype_eqb st1 st_ty && btype_eqb pty_r (BTpointer st_ty false)) then
            VErr (ControlFlowMismatch 27)
          else
            vbind (validate_sret_call_target ce_cil ce_clight tm st_ty fn1 fn2) (fun _ =>
            vbind (validate_expr_list_bf bf_ce1 bf_ce2 tm args1 args2) (fun _ =>
            vbind (validate_call_arg_structs ce_cil ce_clight args1) (fun _ => VOk tm)))
      | None => VErr (ControlFlowMismatch 27)
      end
  | CSSeq s1 s2, KSSeq k1 k2 =>
      vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
               decl_lbls sret_ctx sret_slots tm s1 k1) (fun tm1 =>
        validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
          decl_lbls sret_ctx sret_slots tm1 s2 k2)
  | CSIf c1 t1 f1, KSIf c2 t2 f2 =>
      vbind (validate_expr_bf bf_ce1 bf_ce2 tm c1 c2) (fun _ =>
      vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
               decl_lbls sret_ctx sret_slots tm t1 t2) (fun tm1 =>
      vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
               decl_lbls sret_ctx sret_slots tm f1 f2) (fun tm2 =>
        VOk (tm_intersect tm1 tm2))))
  | CSLoop b1 i1, KSLoop b2 i2 =>
      vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
               decl_lbls sret_ctx sret_slots tm b1 b2) (fun _ =>
      vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
               decl_lbls sret_ctx sret_slots tm i1 i2) (fun _ => VOk tm))
  | CSSwitch c1 cases1, KSSwitch c2 cases2 =>
      vbind (validate_expr_bf bf_ce1 bf_ce2 tm c1 c2) (fun _ =>
        (fix val_cases l1 l2 :=
           match l1, l2 with
           | nil, nil => VOk tm
           | (k1, b1) :: tl1, (k2, b2) :: tl2 =>
               let key_ok :=
                 match k1, k2 with
                 | None, None => true
                 | Some z1, Some z2 => Z.eqb z1 z2
                 | _, _ => false
                 end in
               if negb key_ok then VErr (ControlFlowMismatch 7)
               else vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
                             decl_lbls sret_ctx sret_slots tm b1 b2)
                      (fun _ => val_cases tl1 tl2)
           | _, _ => VErr (ControlFlowMismatch 8)
           end) cases1 cases2)
  | CSBreak, KSBreak => VOk tm
  | CSContinue, KSContinue => VOk tm
  | CSReturn None, KSReturn None =>
      match sret_ctx with
      | None => VOk tm
      | Some _ => VErr (ControlFlowMismatch 25)
      end
  | CSReturn (Some e1), KSReturn (Some e2) =>
      match sret_ctx with
      | None => vbind (validate_expr_bf bf_ce1 bf_ce2 tm e1 e2) (fun _ => VOk tm)
      | Some _ => VErr (ControlFlowMismatch 25)
      end
  | CSReturn (Some e1), KSSeq (KSSet kid sub) (KSReturn (Some e2)) =>
      match sret_ctx with
      | None =>
          if negb (Z.gtb kid 0 && tm_clight_free tm kid &&
                   negb (expr_has_clight_temp kid sub) &&
                   expr_has_clight_temp kid e2) then
            VErr (ControlFlowMismatch 9)
          else
            vbind (validate_expr_bf bf_ce1 bf_ce2 tm e1 (inline_clight_temp kid sub e2))
              (fun _ => VOk tm)
      | Some _ => VErr (ControlFlowMismatch 25)
      end
  | CSReturn (Some e1),
    KSSeq (KSAssign (KEDeref (KEVar rid pty) st2) e2) (KSReturn None) =>
      match sret_ctx with
      | Some (res_id, st_ty) =>
          if negb (Z.eqb rid res_id && btype_eqb pty (BTpointer st_ty false) &&
                   btype_eqb st2 st_ty) then
            VErr (ControlFlowMismatch 25)
          else
            vbind (validate_expr_bf bf_ce1 bf_ce2 tm e1 e2) (fun _ => VOk tm)
      | None => VErr (ControlFlowMismatch 25)
      end
  | _, _ => VErr (ControlFlowMismatch 10)
  end.

Fixpoint cil_sizeof_type_bf (md : cil_machdep) (ce : list comp_desc)
  (bf_ce : list bf_comp_desc) (t : btype) : Z :=
  match t with
  | BTvoid => 1
  | BTint BI8 _ _ => 1
  | BTint BIBool _ _ => 1
  | BTint BI16 _ _ => md_sizeof_short md
  | BTint BI32 _ _ => md_sizeof_int md
  | BTlong _ _ => md_sizeof_longlong md
  | BTfloat BF32 _ => md_sizeof_float md
  | BTfloat BF64 _ => md_sizeof_double md
  | BTpointer _ _ => md_ptr_size md
  | BTarray elem n _ => cil_sizeof_type_bf md ce bf_ce elem * Z.max 0 n
  | BTstruct cid _ | BTunion cid _ =>
      match lookup_bf_comp bf_ce cid with
      | Some bc => bcd_sizeof bc
      | None =>
          match lookup_comp ce cid with
          | Some c => cd_sizeof c
          | None => 0
          end
      end
  | BTfunction _ _ => 1
  end.

Fixpoint btype_comp_kinds_ok_bf (ce : list comp_desc) (bf_ce : list bf_comp_desc)
  (t : btype) : bool :=
  match t with
  | BTarray elem _ _ => btype_comp_kinds_ok_bf ce bf_ce elem
  | BTstruct cid _ =>
      match lookup_bf_comp bf_ce cid with
      | Some bc => bcd_is_struct bc
      | None =>
          match lookup_comp ce cid with
          | Some c => cd_is_struct c
          | None => false
          end
      end
  | BTunion cid _ =>
      match lookup_bf_comp bf_ce cid with
      | Some bc => negb (bcd_is_struct bc)
      | None =>
          match lookup_comp ce cid with
          | Some c => negb (cd_is_struct c)
          | None => false
          end
      end
  | _ => true
  end.

Definition validate_global_checked_bf (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (bf_ce : list bf_comp_desc)
  (g1 g2 : global_var_desc) : validation_result unit :=
  if negb (Z.gtb (gv_id g1) 0 && Z.eqb (gv_id g1) (gv_id g2)) then
    VErr (GlobalInitMismatch 1)
  else if negb (Bool.eqb (gv_volatile g1) (gv_volatile g2)) then
    VErr (VolatileMismatch 8)
  else if negb (Bool.eqb (gv_readonly g1) (gv_readonly g2)) then
    VErr (GlobalInitMismatch 2)
  else
    vbind (validate_type (gv_type g1) (gv_type g2)) (fun _ =>
      match gv_init g1, gv_init g2 with
      | nil, nil =>
          if btype_complete_object (gv_type g1) || btype_is_incomplete_array (gv_type g1) then
            VOk tt
          else
            VErr (GlobalInitMismatch 30)
      | _ :: _, _ :: _ =>
          if negb (btype_complete_object (gv_type g1)) then
            VErr (GlobalInitMismatch 31)
          else if negb (btype_comp_kinds_ok_bf ce bf_ce (gv_type g1)) then
            VErr (GlobalInitMismatch 32)
          else
            vbind (validate_init_list ptr64 (gv_init g1) (gv_init g2)) (fun _ =>
              let expected_sz := cil_sizeof_type_bf md ce bf_ce (gv_type g1) in
              if negb (Z.gtb expected_sz 0) then
                VErr (GlobalInitMismatch 33)
              else if negb (Z.eqb (init_list_size ptr64 (gv_init g1)) expected_sz) then
                VErr (GlobalInitMismatch 34)
              else
                VOk tt)
      | _, _ => VErr (GlobalInitMismatch 3)
      end).

Fixpoint validate_globals_checked_bf (ptr64 : bool) (md : cil_machdep)
  (ce : list comp_desc) (bf_ce : list bf_comp_desc)
  (gs1 gs2 : list global_var_desc) : validation_result unit :=
  match gs1, gs2 with
  | nil, nil => VOk tt
  | g1 :: tl1, g2 :: tl2 =>
      vbind (validate_global_checked_bf ptr64 md ce bf_ce g1 g2)
        (fun _ => validate_globals_checked_bf ptr64 md ce bf_ce tl1 tl2)
  | _, _ => VErr (GlobalInitMismatch 4)
  end.

Definition validate_sret_fn_bf_va (bf_ce1 bf_ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (ce_cil ce_clight : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  if negb (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)) then
    VErr (ControlFlowMismatch 11)
  else match cf_return cf, kf_return kf with
  | BTstruct _ true, _ => VErr (VolatileMismatch 10)
  | BTstruct cid false, BTvoid =>
      let st_ty := BTstruct cid false in
      let chk_st :=
        if Z.gtb cid 0 then validate_struct_param_opt ce_cil ce_clight st_ty
        else VErr (MachdepMismatch 20) in
      vbind chk_st (fun _ =>
        match kf_params kf with
        | (res_id, res_pty) :: kparams_tl =>
            if negb (Z.gtb res_id 0) then VErr (ControlFlowMismatch 23)
            else if negb (btype_eqb res_pty (BTpointer st_ty false)) then
              if btype_eqb (btype_strip_volatile res_pty) (BTpointer st_ty false) then
                VErr (VolatileMismatch 12)
              else VErr (TypeOrSignednessMismatch 31)
            else if z_in_zlist_b res_id (map fst (cf_params cf)) ||
                    z_in_zlist_b res_id (map fst (cf_vars cf)) then
              VErr (ControlFlowMismatch 23)
            else
              vbind (validate_var_list (cf_params cf) kparams_tl) (fun _ =>
              vbind (validate_params_struct_byval ce_cil ce_clight (cf_params cf)) (fun _ =>
                let '(kvars_matched, sret_slots) :=
                  split_sret_locals (map fst (cf_vars cf)) (kf_vars kf) in
                vbind (validate_var_list (cf_vars cf) kvars_matched) (fun _ =>
                vbind (validate_sret_slots ce_cil ce_clight sret_slots) (fun _ =>
                  let cs_norm := norm_reassoc_cil (cf_body cf) in
                  let ks_norm := norm_reassoc_clight (kf_body kf) in
                  vbind (check_labels_ok cs_norm ks_norm) (fun decl_lbls =>
                  vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
                           decl_lbls (Some (res_id, st_ty)) sret_slots nil cs_norm ks_norm)
                    (fun _ => VOk tt))))))
        | nil => VErr (TypeOrSignednessMismatch 31)
        end)
  | BTstruct _ false, _ => VErr (TypeOrSignednessMismatch 30)
  | _, _ => VErr (TypeOrSignednessMismatch 29)
  end.

Definition validate_function_bf_va (bf_ce1 bf_ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (ce_cil ce_clight : list comp_desc)
  (cf : cil_function) (kf : clight_function) : validation_result unit :=
  match cf_return cf, kf_return kf with
  | BTstruct _ false, BTvoid =>
      validate_sret_fn_bf_va bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight cf kf
  | _, _ =>
      if negb (Z.gtb (cf_id cf) 0 && Z.eqb (cf_id cf) (kf_id kf)) then
        VErr (ControlFlowMismatch 11)
      else
        vbind (validate_type (cf_return cf) (kf_return kf)) (fun _ =>
          if negb (btype_return_ok (cf_return cf)) then
            VErr (TypeOrSignednessMismatch 15)
          else
            vbind (validate_struct_param_opt ce_cil ce_clight (cf_return cf)) (fun _ =>
            vbind (validate_var_list (cf_params cf) (kf_params kf)) (fun _ =>
            vbind (validate_params_struct_byval ce_cil ce_clight (cf_params cf)) (fun _ =>
              let '(kvars_matched, sret_slots) :=
                split_sret_locals (map fst (cf_vars cf)) (kf_vars kf) in
              vbind (validate_var_list (cf_vars cf) kvars_matched) (fun _ =>
              vbind (validate_sret_slots ce_cil ce_clight sret_slots) (fun _ =>
                let cs_norm := norm_reassoc_cil (cf_body cf) in
                let ks_norm := norm_reassoc_clight (kf_body kf) in
                vbind (check_labels_ok cs_norm ks_norm) (fun decl_lbls =>
                vbind (validate_stmt_bf bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight
                         decl_lbls None sret_slots nil cs_norm ks_norm)
                  (fun _ => VOk tt))))))))
  end.

Fixpoint validate_functions_bf_va (bf_ce1 bf_ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (ce_cil ce_clight : list comp_desc)
  (fs1 : list cil_function) (fs2 : list clight_function) : validation_result unit :=
  match fs1, fs2 with
  | nil, nil => VOk tt
  | f1 :: tl1, f2 :: tl2 =>
      vbind (validate_function_bf_va bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight f1 f2)
        (fun _ => validate_functions_bf_va bf_ce1 bf_ce2 va1 va2 ce_cil ce_clight tl1 tl2)
  | _, _ => VErr (ControlFlowMismatch 12)
  end.

Definition validate_program_bf_va (bf_ce1 bf_ce2 : list bf_comp_desc)
  (va1 va2 : list bfunsig) (cp : cil_program) (kp : clight_program)
  : validation_result unit :=
  vbind (check_machdep (cp_machdep cp) (kp_target kp)) (fun _ =>
  vbind (check_composite_env_list (cp_composites cp) (kp_composites kp)) (fun _ =>
  vbind (check_composite_env_bf bf_ce1 bf_ce2) (fun _ =>
  vbind (check_vararg_sigs_pair va1 va2) (fun _ =>
  vbind (validate_composites_complete (cp_composites cp)) (fun _ =>
  vbind (validate_globals_checked_bf (cc_ptr64 (kp_target kp)) (cp_machdep cp)
           (cp_composites cp) bf_ce1 (cp_globals cp) (kp_globals kp)) (fun _ =>
  vbind (validate_functions_bf_va bf_ce1 bf_ce2 va1 va2
           (cp_composites cp) (kp_composites kp)
           (cp_functions cp) (kp_functions kp)) (fun _ =>
    if Z.gtb (cp_main cp) 0 && Z.eqb (cp_main cp) (kp_main kp) then
      VOk tt
    else
      VErr (ControlFlowMismatch 13)))))))).

(* ========================================================================= *)
(* 5. Pure Structural Inversion & Fail-Closed Theorems (all Closed)          *)
(* ========================================================================= *)

Theorem check_bf_member_wf_bitfield_inv : forall id sz sg a w pad bo bi,
  check_bf_member_wf (mk_bf_member_desc (BMember_bitfield id sz sg a w pad) bo bi) = VOk tt ->
  battr_wf a = true /\
  0 <= w <= bitsize_bintsize sz /\
  0 <= bo /\
  0 <= bi /\
  bi + w <= bitsize_carrier_bintsize sz /\
  (pad = false -> id > 0 /\ w > 0).
Proof.
  intros id sz sg a w pad bo bi H; unfold check_bf_member_wf in H; simpl in H.
  destruct (battr_wf a) eqn:Ha; [|discriminate].
  destruct (Z.leb 0 w && Z.leb w (bitsize_bintsize sz)) eqn:Hw; [|discriminate].
  destruct (Z.geb bo 0) eqn:Hbo; [|discriminate].
  destruct (Z.leb 0 bi) eqn:Hbi; [|discriminate].
  destruct (Z.leb (bi + w) (bitsize_carrier_bintsize sz)) eqn:Hcar; [|discriminate].
  destruct (negb pad && negb (Z.gtb id 0 && Z.gtb w 0)) eqn:Hnp; [discriminate|].
  apply andb_true_iff in Hw; destruct Hw as [Hw0 Hwmax].
  apply Z.leb_le in Hw0; apply Z.leb_le in Hwmax.
  apply Z.geb_le in Hbo; apply Z.leb_le in Hbi; apply Z.leb_le in Hcar.
  split; [reflexivity|].
  split; [lia|].
  split; [lia|].
  split; [lia|].
  split; [lia|].
  intro Hp; subst pad; simpl in Hnp.
  apply negb_false_iff in Hnp; apply andb_true_iff in Hnp; destruct Hnp as [Hi Hwgt].
  apply Z.gtb_lt in Hi; apply Z.gtb_lt in Hwgt; lia.
Qed.

Theorem check_bf_member_pair_eq : forall m1 m2,
  check_bf_member_pair m1 m2 = VOk tt ->
  m1 = m2 /\ check_bf_member_wf m1 = VOk tt.
Proof.
  intros [mb1 bo1 bi1] [mb2 bo2 bi2] H; unfold check_bf_member_pair in H; simpl in H.
  destruct (check_bf_member_wf (mk_bf_member_desc mb1 bo1 bi1)) as [[]|] eqn:Hw1; [|discriminate].
  destruct (check_bf_member_wf (mk_bf_member_desc mb2 bo2 bi2)) as [[]|] eqn:Hw2; [|discriminate].
  simpl in H.
  destruct mb1 as [id1 t1 | id1 sz1 sg1 a1 w1 p1];
    destruct mb2 as [id2 t2 | id2 sz2 sg2 a2 w2 p2]; try discriminate.
  - destruct (Z.eqb id1 id2) eqn:Ei; [|discriminate].
    destruct (Z.eqb bo1 bo2) eqn:Ebo; [|discriminate].
    destruct (Z.eqb bi1 bi2) eqn:Ebi; [|discriminate].
    apply validate_type_eq in H; apply Z.eqb_eq in Ei;
    apply Z.eqb_eq in Ebo; apply Z.eqb_eq in Ebi; subst; split; reflexivity.
  - destruct (Bool.eqb p1 p2) eqn:Ep; [|discriminate].
    destruct (Z.eqb id1 id2) eqn:Ei; [|discriminate].
    destruct (bintsize_eqb sz1 sz2) eqn:Esz; [|discriminate].
    destruct (bsignedness_eqb sg1 sg2) eqn:Esg; [|discriminate].
    destruct (Z.eqb w1 w2) eqn:Ew; [|discriminate].
    destruct (Bool.eqb (ba_volatile a1) (ba_volatile a2)) eqn:Ev; [|discriminate].
    destruct (opt_z_eqb (ba_alignas a1) (ba_alignas a2)) eqn:Eal; [|discriminate].
    destruct (Z.eqb bo1 bo2) eqn:Ebo; [|discriminate].
    destruct (Z.eqb bi1 bi2) eqn:Ebi; [|discriminate].
    apply Bool.eqb_prop in Ep; apply Z.eqb_eq in Ei; apply bintsize_eqb_eq in Esz;
    apply bsignedness_eqb_eq in Esg; apply Z.eqb_eq in Ew;
    apply Bool.eqb_prop in Ev; apply opt_z_eqb_eq in Eal;
    apply Z.eqb_eq in Ebo; apply Z.eqb_eq in Ebi.
    destruct a1, a2; simpl in *; subst; split; reflexivity.
Qed.

Lemma check_bf_members_pair_eq : forall ms1 ms2,
  check_bf_members_pair ms1 ms2 = VOk tt ->
  ms1 = ms2 /\ Forall (fun m => check_bf_member_wf m = VOk tt) ms1.
Proof.
  induction ms1 as [|m1 t1 IH]; destruct ms2 as [|m2 t2]; simpl; intro H;
    try (split; [reflexivity | constructor]); try discriminate.
  destruct (check_bf_member_pair m1 m2) as [[]|] eqn:Em; [|discriminate].
  apply check_bf_member_pair_eq in Em; destruct Em as [Heq Hwf].
  destruct (IH t2 H) as [Ht Hwft]; subst; split; [reflexivity | constructor; assumption].
Qed.

Theorem check_bf_comp_pair_eq : forall c1 c2,
  check_bf_comp_pair c1 c2 = VOk tt ->
  c1 = c2 /\
  bcd_packed c1 = false /\
  bcd_id c1 > 0 /\
  Forall (fun m => check_bf_member_wf m = VOk tt) (bcd_members c1).
Proof.
  intros [i1 s1 p1 sz1 al1 ms1] [i2 s2 p2 sz2 al2 ms2] H.
  unfold check_bf_comp_pair in H; simpl in H.
  destruct p1; [discriminate|]; destruct p2; [discriminate|].
  destruct (Z.gtb i1 0 && Z.eqb i1 i2) eqn:Ei; [|discriminate].
  destruct (Bool.eqb s1 s2) eqn:Es; [|discriminate].
  destruct (Z.eqb sz1 sz2) eqn:Esz; [|discriminate].
  destruct (Z.eqb al1 al2) eqn:Eal; [|discriminate].
  apply andb_true_iff in Ei; destruct Ei as [Hpos Ei].
  apply Z.gtb_lt in Hpos; apply Z.eqb_eq in Ei;
  apply Bool.eqb_prop in Es; apply Z.eqb_eq in Esz; apply Z.eqb_eq in Eal.
  apply check_bf_members_pair_eq in H; destruct H as [Hms Hwf].
  subst; simpl; repeat split; try reflexivity; try assumption; lia.
Qed.

Lemma check_bf_comp_list_pair_eq : forall ce1 ce2,
  check_bf_comp_list_pair ce1 ce2 = VOk tt ->
  ce1 = ce2 /\
  Forall (fun c => bcd_packed c = false /\ bcd_id c > 0 /\
                   Forall (fun m => check_bf_member_wf m = VOk tt) (bcd_members c)) ce1.
Proof.
  induction ce1 as [|c1 t1 IH]; destruct ce2 as [|c2 t2]; simpl; intro H;
    try (split; [reflexivity | constructor]); try discriminate.
  destruct (check_bf_comp_pair c1 c2) as [[]|] eqn:Ec; [|discriminate].
  apply check_bf_comp_pair_eq in Ec; destruct Ec as [Heq [Hpk [Hid Hwf]]].
  destruct (IH t2 H) as [Ht Hwft]; subst; split; [reflexivity|].
  constructor; [repeat split; assumption | exact Hwft].
Qed.

Theorem check_composite_env_bf_eq : forall ce1 ce2,
  check_composite_env_bf ce1 ce2 = VOk tt ->
  ce1 = ce2 /\
  no_dup_bf_comp_ids ce1 = true /\
  Forall (fun c => bcd_packed c = false /\ bcd_id c > 0 /\
                   Forall (fun m => check_bf_member_wf m = VOk tt) (bcd_members c)) ce1.
Proof.
  intros ce1 ce2 H; unfold check_composite_env_bf in H.
  destruct (no_dup_bf_comp_ids ce1) eqn:Hnd; [|discriminate].
  apply check_bf_comp_list_pair_eq in H; destruct H as [Heq Hfa].
  repeat split; try reflexivity; assumption.
Qed.

Theorem check_bf_comp_rejects_packed : forall c1 c2,
  bcd_packed c1 = true ->
  check_bf_comp_pair c1 c2 = VErr (BitfieldUnsupported (bcd_id c1)).
Proof.
  intros c1 c2 H; unfold check_bf_comp_pair; rewrite H; reflexivity.
Qed.

Theorem validate_bf_access_inv : forall ce1 ce2 base_ty f1 f2 ty1 ty2,
  validate_bf_access ce1 ce2 base_ty f1 f2 ty1 ty2 = VOk tt ->
  f1 > 0 /\ f1 = f2 /\ ty1 = ty2 /\
  exists is_struct cid c1 c2 sz sg a w bo bi,
    extract_comp_kind_id base_ty = Some (is_struct, cid) /\
    lookup_bf_comp ce1 cid = Some c1 /\
    lookup_bf_comp ce2 cid = Some c2 /\
    bcd_packed c1 = false /\ bcd_packed c2 = false /\
    bcd_is_struct c1 = is_struct /\ bcd_is_struct c2 = is_struct /\
    lookup_bf_member (bcd_members c1) f1 =
      Some (mk_bf_member_desc (BMember_bitfield f1 sz sg a w false) bo bi) /\
    lookup_bf_member (bcd_members c2) f2 =
      Some (mk_bf_member_desc (BMember_bitfield f1 sz sg a w false) bo bi) /\
    check_bf_member_wf (mk_bf_member_desc (BMember_bitfield f1 sz sg a w false) bo bi) = VOk tt /\
    ty1 = bmember_type (BMember_bitfield f1 sz sg a w false).
Proof.
  intros ce1 ce2 base_ty f1 f2 ty1 ty2 H; unfold validate_bf_access in H.
  destruct (Z.gtb f1 0 && Z.eqb f1 f2) eqn:Ef; [|discriminate].
  apply andb_true_iff in Ef; destruct Ef as [Hfpos Hfeq].
  apply Z.gtb_lt in Hfpos; apply Z.eqb_eq in Hfeq; subst f2.
  destruct (extract_comp_kind_id base_ty) as [[is_s cid]|] eqn:Ek; [|discriminate].
  destruct (lookup_bf_comp ce1 cid) as [c1|] eqn:Hc1; [|discriminate].
  destruct (lookup_bf_comp ce2 cid) as [c2|] eqn:Hc2; [|discriminate].
  destruct (bcd_packed c1) eqn:Hp1; [discriminate|].
  destruct (bcd_packed c2) eqn:Hp2; [discriminate|].
  destruct (Bool.eqb (bcd_is_struct c1) is_s && Bool.eqb (bcd_is_struct c2) is_s)
    eqn:Eis; [|discriminate].
  apply andb_true_iff in Eis; destruct Eis as [Eis1 Eis2].
  apply Bool.eqb_prop in Eis1; apply Bool.eqb_prop in Eis2.
  destruct (lookup_bf_member (bcd_members c1) f1) as [m1|] eqn:Hm1; [|discriminate].
  destruct (lookup_bf_member (bcd_members c2) f1) as [m2|] eqn:Hm2; [|discriminate].
  destruct m1 as [mb1 bo1 bi1], m2 as [mb2 bo2 bi2]; simpl in H.
  destruct mb1 as [|id1 sz1 sg1 a1 w1 [|]]; try discriminate.
  destruct mb2 as [|id2 sz2 sg2 a2 w2 [|]]; try discriminate.
  destruct (check_bf_member_pair _ _) as [[]|] eqn:Hmp; [|discriminate].
  destruct (validate_type ty1 ty2) as [[]|] eqn:Hty; [|discriminate].
  destruct (btype_eqb ty1 (bmember_type (BMember_bitfield id1 sz1 sg1 a1 w1 false)))
    eqn:Hbt; [|discriminate].
  apply check_bf_member_pair_eq in Hmp; destruct Hmp as [Hmeq Hmwf].
  apply validate_type_eq in Hty; apply btype_eqb_eq in Hbt.
  assert (Hid1 : id1 = f1).
  { clear - Hm1.
    induction (bcd_members c1) as [|hd tl IH]; simpl in Hm1; [discriminate|].
    destruct (Z.eqb (bmember_name (bm_member hd)) f1) eqn:E.
    - inversion Hm1; subst; apply Z.eqb_eq in E; exact E.
    - apply IH; exact Hm1. }
  inversion Hmeq; subst.
  repeat split; try lia; try reflexivity.
  exists (bcd_is_struct c1), cid, c1, c2, sz2, sg2, a2, w2, bo2, bi2.
  repeat split; try assumption; try reflexivity.
Qed.

Theorem validate_expr_bf_typeof : forall ce1 ce2 tm ce ke,
  validate_expr_bf ce1 ce2 tm ce ke = VOk tt ->
  cil_typeof ce = clight_typeof ke.
Proof.
  intros ce1 ce2 tm ce; induction ce; destruct ke; simpl; intro H; try discriminate;
    try (destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate];
         apply validate_type_eq in Et; exact Et).
  - destruct (Z.gtb id 0 && Z.eqb id id0); [|discriminate]; apply validate_type_eq in H; exact H.
  - destruct (tm_match tm tid tid0); [|discriminate]; apply validate_type_eq in H; exact H.
  - destruct ce; simpl in H; try discriminate;
      (destruct (validate_type ty ty0) as [[]|] eqn:Et;
       [apply validate_type_eq in Et; exact Et | discriminate]).
  - destruct (bunop_eqb op op0); [|discriminate];
      destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate];
      apply validate_type_eq in Et; exact Et.
  - destruct (bbinop_eqb op op0); [|discriminate];
      destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate];
      apply validate_type_eq in Et; exact Et.
  - destruct (validate_cast_type ty ty0) as [[]|] eqn:Et; [|discriminate];
      apply validate_cast_type_eq in Et; exact Et.
  - destruct (Z.gtb fid 0 && Z.eqb fid fid0); [|discriminate];
      destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate];
      apply validate_type_eq in Et; exact Et.
  - destruct (validate_type arg_ty arg_ty0) as [[]|]; [|discriminate];
      apply validate_type_eq in H; exact H.
  - destruct (validate_type arg_ty arg_ty0) as [[]|]; [|discriminate];
      apply validate_type_eq in H; exact H.
  - destruct (validate_expr_bf ce1 ce2 tm ce ke) as [[]|]; [|discriminate].
    apply validate_bf_access_inv in H; destruct H as [_ [_ [Heq _]]]; exact Heq.
Qed.

Lemma validate_vararg_tail_arg_bf_promoted : forall ce1 ce2 tm a1 a2,
  validate_vararg_tail_arg_bf ce1 ce2 tm a1 a2 = VOk tt ->
  is_c99_default_promoted_type (cil_typeof a1) = true.
Proof.
  intros ce1 ce2 tm a1 a2 H; unfold validate_vararg_tail_arg_bf in H.
  destruct a1 as [| | | | | | | | | | e1 ty | | | | | |];
    try (unfold vbind in H;
         match type of H with
         | match validate_expr_bf _ _ _ ?ce0 _ with _ => _ end = _ =>
             destruct (validate_expr_bf ce1 ce2 tm ce0 a2) as [[]|]; [|discriminate]
         end;
         match type of H with
         | (if is_c99_default_promoted_type ?t then _ else _) = _ =>
             destruct (is_c99_default_promoted_type t); [reflexivity | discriminate]
         end).
  cbn [cil_typeof].
  destruct (is_c99_default_arg_promotion (clight_typeof a2) ty) eqn:Hpr.
  - destruct (validate_expr_bf ce1 ce2 tm e1 a2) as [[]|].
    + destruct (clight_typeof a2) as [| [] [] [] | | [] [] | | | | |];
        destruct ty as [| [] [] [] | | [] [] | | | | |]; simpl in Hpr; try discriminate; reflexivity.
    + unfold vbind in H; destruct (validate_expr_bf ce1 ce2 tm (CECast e1 ty) a2) as [[]|]; [|discriminate].
      destruct (is_c99_default_promoted_type ty); [reflexivity | discriminate].
  - unfold vbind in H; destruct (validate_expr_bf ce1 ce2 tm (CECast e1 ty) a2) as [[]|]; [|discriminate].
    destruct (is_c99_default_promoted_type ty); [reflexivity | discriminate].
Qed.

Theorem validate_vararg_call_args_bf_inv : forall ce1 ce2 tm fixed_tys args1 args2,
  validate_vararg_call_args_bf ce1 ce2 tm fixed_tys args1 args2 = VOk tt ->
  length args1 = length args2 /\
  (length fixed_tys <= length args1)%nat /\
  validate_expr_list_bf ce1 ce2 tm (firstn (length fixed_tys) args1) (firstn (length fixed_tys) args2) = VOk tt /\
  validate_vararg_tail_bf ce1 ce2 tm (skipn (length fixed_tys) args1) (skipn (length fixed_tys) args2) = VOk tt /\
  Forall2 (fun a fty => vararg_fixed_arg_compat (cil_typeof a) fty = true)
          (firstn (length fixed_tys) args1) fixed_tys /\
  Forall (fun a => is_c99_default_promoted_type (cil_typeof a) = true)
         (skipn (length fixed_tys) args1).
Proof.
  intros ce1 ce2 tm fixed_tys.
  induction fixed_tys as [|fty ftl IH]; intros args1 args2 H; simpl in *.
  - assert (Htail : forall l1 l2,
      validate_vararg_tail_bf ce1 ce2 tm l1 l2 = VOk tt ->
      length l1 = length l2 /\
      Forall (fun a => is_c99_default_promoted_type (cil_typeof a) = true) l1).
    { induction l1 as [|a1 t1 IHt]; intros [|a2 t2] Ht; simpl in *; try discriminate.
      - split; [reflexivity | constructor].
      - destruct (validate_vararg_tail_arg_bf ce1 ce2 tm a1 a2) as [[]|] eqn:Ea; [|discriminate].
        pose proof (validate_vararg_tail_arg_bf_promoted ce1 ce2 tm a1 a2 Ea) as Hp.
        destruct (IHt t2 Ht) as [Hlen Hfa].
        split; [f_equal; exact Hlen | constructor; assumption]. }
    destruct (Htail args1 args2 H) as [Hlen Hfa].
    repeat split; try exact Hlen; try lia; try exact H; try constructor; try exact Hfa.
  - destruct args1 as [|a1 tl1]; [discriminate|].
    destruct args2 as [|a2 tl2]; [discriminate|].
    destruct (validate_expr_bf ce1 ce2 tm a1 a2) as [[]|] eqn:Ea; [|discriminate].
    destruct (vararg_fixed_arg_compat (cil_typeof a1) fty) eqn:Hc; [|discriminate].
    destruct (IH tl1 tl2 H) as [Hlen [Hge [Hel [Htail [Hfix Hva]]]]].
    repeat split.
    + simpl; f_equal; exact Hlen.
    + simpl; lia.
    + simpl; rewrite Ea; exact Hel.
    + simpl; exact Htail.
    + simpl; constructor; [exact Hc | exact Hfix].
    + simpl; exact Hva.
Qed.

Theorem validate_vararg_call_bf_inv :
  forall ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 tm',
  validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 = VOk tm' ->
  exists fid s n,
    callee_direct_id fn1 = Some fid /\
    lookup_bfunsig va1 fid = Some s /\
    lookup_bfunsig va2 fid = Some s /\
    bfs_id s > 0 /\
    bfs_vararg_fixed_arity s = Some n /\
    n = Z.of_nat (length (bfs_args s)) /\
    n > 0 /\
    Z.of_nat (length args1) >= n /\
    validate_expr_bf ce1 ce2 tm fn1 fn2 = VOk tt /\
    unwrap_fn_sig (cil_typeof fn1) = Some (bfs_args s, bfs_res s) /\
    validate_vararg_call_args_bf ce1 ce2 tm (bfs_args s) args1 args2 = VOk tt.
Proof.
  intros ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 tm' H.
  unfold validate_vararg_call_bf in H.
  destruct (callee_direct_id fn1) as [fid|] eqn:Eid; [|discriminate].
  destruct (lookup_bfunsig va1 fid) as [s1|] eqn:Hs1; [|discriminate].
  destruct (lookup_bfunsig va2 fid) as [s2|] eqn:Hs2; [|discriminate].
  unfold check_vararg_sig_pair in H.
  destruct (Z.gtb (bfs_id s1) 0 && bfunsig_eqb s1 s2) eqn:Eeq; [|discriminate].
  apply andb_true_iff in Eeq; destruct Eeq as [Hpos Heq].
  apply Z.gtb_lt in Hpos; apply bfunsig_eqb_eq in Heq; subst s2.
  destruct (vararg_funsig_wf s1) eqn:Hwf; [|discriminate].
  simpl in H.
  destruct (validate_expr_bf ce1 ce2 tm fn1 fn2) as [[]|] eqn:Hfn; [|discriminate].
  simpl in H.
  destruct (unwrap_fn_sig (cil_typeof fn1)) as [[pts res]|] eqn:Huw; [|discriminate].
  destruct (btype_list_eqb pts (bfs_args s1) && btype_eqb res (bfs_res s1))
    eqn:Epr; [|discriminate].
  apply andb_true_iff in Epr; destruct Epr as [Hpts Hres].
  apply btype_list_eqb_eq in Hpts; apply btype_eqb_eq in Hres; subst pts res.
  apply vararg_funsig_wf_inv in Hwf.
  destruct Hwf as [n [Hfa [Hnpos [Hnlen _]]]].
  rewrite Hfa in H.
  destruct (Z.geb (Z.of_nat (length args1)) n) eqn:Hge; [|discriminate].
  apply Z.geb_le in Hge.
  destruct (validate_vararg_call_args_bf ce1 ce2 tm (bfs_args s1) args1 args2)
    as [[]|] eqn:Hargs; [|discriminate].
  exists fid, s1, n.
  repeat split; try reflexivity; try assumption; lia.
Qed.
