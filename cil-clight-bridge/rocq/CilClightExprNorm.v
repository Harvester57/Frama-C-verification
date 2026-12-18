(** * CilClightExprNorm: Verified expression and implicit-cast normalizers
      for Frama-C CIL and CompCert 3.18 Clight.

    Proves semantic soundness directly against upstream CompCert 3.18
    `Clight.eval_expr`, `Clight.eval_lvalue`, `Cop.sem_cast`,
    `Cop.sem_unary_operation`, `Cop.sem_binary_operation`, and
    `ClightBigstep.exec_stmt` for three pervasive CIL <-> Clight AST
    representation differences:
      1. Negative integer and IEEE-754 float literals (`-k`, `-f` folded via
         pure integer/bit arithmetic with zero Flocq reals in extracted OCaml);
      2. NULL pointer constant casts (`(void * )0` <-> `(T * )0` for non-volatile
         pointee `T` in `Sassign`, `Sreturn`, `BEq`/`BNe`, `Scall`, and nested
         `(T * )(void * )0` casts);
      3. Exact constant-cast folding (strictly range-guarded so out-of-range
         truncating casts like `(unsigned char)300` are preserved!) and
         redundant implicit C99 casts in `Sassign`, `Sreturn`, `Scall`, and
         usual-arithmetic-conversion `Binop` operands.

    Every normalizer is pure, total, extractable to OCaml 5.5 with
    `Zarith_shim` only (zero Rdefinitions/Classical/Obj.magic/assert false). *)

From Stdlib Require Import ZArith Bool List Lia Reals Lra.
From Flocq Require Import Core.Raux Core.Defs Core.Float_prop Core.Generic_fmt
  IEEE754.Binary IEEE754.Bits.
From compcert.lib Require Import Integers Floats IEEE754_extra Maps Coqlib.
From compcert.common Require Import Values Memory Events AST.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize MultiTuIdExtern.

Import ListNotations.
Open Scope Z_scope.

(* 1. Pure, extractable type/range/bit helpers (zero Flocq/R in OCaml) *)

Definition is_nonvol_scalar_btype (t : btype) : bool :=
  match t with BTint _ _ false | BTlong _ false | BTfloat _ false | BTpointer _ false => true | _ => false end.

Definition z_in_int_btype (v : Z) (t : btype) : bool :=
  match t with
  | BTint BIBool BUnsigned false => Z.eqb v 0 || Z.eqb v 1
  | BTint BI8 BSigned false => Z.leb (-128) v && Z.leb v 127
  | BTint BI8 BUnsigned false => Z.leb 0 v && Z.leb v 255
  | BTint BI16 BSigned false => Z.leb (-32768) v && Z.leb v 32767
  | BTint BI16 BUnsigned false => Z.leb 0 v && Z.leb v 65535
  | BTint BI32 BSigned false => Z.leb (-2147483648) v && Z.leb v 2147483647
  | BTint BI32 BUnsigned false => Z.leb 0 v && Z.leb v 4294967295
  | BTlong BSigned false => Z.leb (-9223372036854775808) v && Z.leb v 9223372036854775807
  | BTlong BUnsigned false => Z.leb 0 v && Z.leb v 18446744073709551615
  | _ => false
  end.

Definition f64_neg_bits (b : Z) : Z := Z.lxor b (Z.shiftl 1 63).
Definition f32_neg_bits (b : Z) : Z := Z.lxor b (Z.shiftl 1 31).

Definition z_to_f64_bits (v : Z) : Z :=
  if Z.eqb v 0 then 0
  else let sign := if Z.ltb v 0 then 1 else 0 in let a := Z.abs v in let k := Z.log2 a in
       Z.lor (Z.shiftl sign 63) (Z.lor (Z.shiftl (k + 1023) 52) (Z.shiftl (a - Z.shiftl 1 k) (52 - k))).

Definition z_to_f32_bits (v : Z) : Z :=
  if Z.eqb v 0 then 0
  else let sign := if Z.ltb v 0 then 1 else 0 in let a := Z.abs v in let k := Z.log2 a in
       Z.lor (Z.shiftl sign 31) (Z.lor (Z.shiftl (k + 127) 23) (Z.shiftl (a - Z.shiftl 1 k) (23 - k))).

Definition binop_uses_uac (op : bbinop) : bool := match op with BShl | BShr => false | _ => true end.

Definition uac_btype (t1 t2 : btype) : option btype :=
  match t1, t2 with
  | BTint BI32 BUnsigned false, BTint _ _ false | BTint _ _ false, BTint BI32 BUnsigned false => Some (BTint BI32 BUnsigned false)
  | BTint _ _ false, BTint _ _ false => Some (BTint BI32 BSigned false)
  | BTlong BSigned false, BTlong BSigned false => Some (BTlong BSigned false)
  | BTlong _ false, BTlong _ false => Some (BTlong BUnsigned false)
  | BTlong sg false, BTint _ _ false | BTint _ _ false, BTlong sg false => Some (BTlong sg false)
  | BTfloat BF32 false, BTfloat BF32 false => Some (BTfloat BF32 false)
  | BTfloat _ false, BTfloat _ false => Some (BTfloat BF64 false)
  | BTfloat BF64 false, (BTint _ _ false | BTlong _ false) | (BTint _ _ false | BTlong _ false), BTfloat BF64 false => Some (BTfloat BF64 false)
  | BTfloat BF32 false, (BTint _ _ false | BTlong _ false) | (BTint _ _ false | BTlong _ false), BTfloat BF32 false => Some (BTfloat BF32 false)
  | _, _ => None
  end.

Definition ptr_target_of_btype (t : btype) : option btype :=
  match t with BTpointer pt false | BTarray pt _ false => if negb (btype_volatile pt) then Some (BTpointer pt false) else None | _ => None end.

Definition param_tys_of_fn_btype (t : btype) : option (list btype) :=
  match t with BTfunction pts _ | BTpointer (BTfunction pts _) _ => Some pts | _ => None end.

(* 2. Pure, extractable CIL & Clight expression/statement normalizers *)

Definition is_int_const_cil (e : cil_expr) : bool := match e with CEConstInt _ _ | CEConstLong _ _ => true | _ => false end.
Definition is_null_zero_cil (e : cil_expr) : bool :=
  match e with CEConstInt v (BTint _ _ false) | CEConstLong v (BTlong _ false) => Z.eqb v 0 | _ => false end.
Definition is_void_ptr_null_cil (e : cil_expr) : option cil_expr :=
  match e with CECast z (BTpointer BTvoid false) => if is_null_zero_cil z then Some z else None | _ => None end.
Definition retarget_null_cil (dst_ty : btype) (e : cil_expr) : cil_expr :=
  match dst_ty with
  | BTpointer pt false => if negb (btype_volatile pt) then match is_void_ptr_null_cil e with Some z => CECast z (BTpointer pt false) | None => e end else e
  | _ => e
  end.
Definition strip_implicit_cast_cil (dst_ty : btype) (e : cil_expr) : cil_expr :=
  let e1 := retarget_null_cil dst_ty e in
  if is_nonvol_scalar_btype dst_ty then
    match e1 with CECast inner t_cast => if btype_eqb t_cast dst_ty && negb (is_int_const_cil inner) then inner else e1 | _ => e1 end
  else e1.
Definition norm_unop_cil (op : bunop) (a : cil_expr) (ty : btype) : cil_expr :=
  match op, a, ty with
  | BNeg, CEConstInt v (BTint _ _ false), BTint BI32 BSigned false =>
      if Z.leb (-2147483647) v && Z.leb v 2147483648 then CEConstInt (-v) ty else CEUnop op a ty
  | BNeg, CEConstInt v (BTint BI32 BUnsigned false), BTint BI32 BUnsigned false =>
      if Z.leb 0 v && Z.ltb v 4294967296 then CEConstInt (Z.modulo (-v) 4294967296) ty else CEUnop op a ty
  | BNeg, CEConstLong v (BTlong BSigned false), BTlong BSigned false =>
      if Z.leb (-9223372036854775807) v && Z.leb v 9223372036854775808 then CEConstLong (-v) ty else CEUnop op a ty
  | BNeg, CEConstLong v (BTlong BUnsigned false), BTlong BUnsigned false =>
      if Z.leb 0 v && Z.ltb v 18446744073709551616 then CEConstLong (Z.modulo (-v) 18446744073709551616) ty else CEUnop op a ty
  | BNeg, CEConstFloat64 b (BTfloat BF64 false), BTfloat BF64 false =>
      if Z.leb 0 b && Z.ltb b 18446744073709551616 then CEConstFloat64 (f64_neg_bits b) ty else CEUnop op a ty
  | BNeg, CEConstFloat32 b (BTfloat BF32 false), BTfloat BF32 false =>
      if Z.leb 0 b && Z.ltb b 4294967296 then CEConstFloat32 (f32_neg_bits b) ty else CEUnop op a ty
  | _, _, _ => CEUnop op a ty
  end.
Definition norm_cast_cil (a : cil_expr) (dst_ty : btype) : cil_expr :=
  match dst_ty with
  | BTpointer pt false =>
      if negb (btype_volatile pt) then match is_void_ptr_null_cil a with Some z => CECast z (BTpointer pt false) | None => CECast a dst_ty end else CECast a dst_ty
  | BTint _ _ false =>
      match a with CEConstInt v (BTint _ _ false as src_ty) | CEConstLong v (BTlong _ false as src_ty) =>
        if z_in_int_btype v src_ty && z_in_int_btype v dst_ty then CEConstInt v dst_ty else CECast a dst_ty | _ => CECast a dst_ty end
  | BTlong _ false =>
      match a with CEConstInt v (BTint _ _ false as src_ty) | CEConstLong v (BTlong _ false as src_ty) =>
        if z_in_int_btype v src_ty && z_in_int_btype v dst_ty then CEConstLong v dst_ty else CECast a dst_ty | _ => CECast a dst_ty end
  | BTfloat BF64 false =>
      match a with CEConstInt v (BTint _ _ false as src_ty) =>
        if z_in_int_btype v src_ty then CEConstFloat64 (z_to_f64_bits v) dst_ty else CECast a dst_ty | _ => CECast a dst_ty end
  | BTfloat BF32 false =>
      match a with CEConstInt v (BTint _ _ false as src_ty) =>
        if z_in_int_btype v src_ty && Z.ltb (Z.abs v) 16777216 then CEConstFloat32 (z_to_f32_bits v) dst_ty else CECast a dst_ty | _ => CECast a dst_ty end
  | _ => CECast a dst_ty
  end.
Definition strip_uac_lhs_cil (a b : cil_expr) : cil_expr :=
  match a with CECast a_in t_a => match uac_btype (cil_typeof a_in) (cil_typeof b) with Some t_uac => if btype_eqb t_a t_uac then a_in else a | None => a end | _ => a end.
Definition strip_uac_rhs_cil (a b : cil_expr) : cil_expr :=
  match b with CECast b_in t_b => match uac_btype (cil_typeof a) (cil_typeof b_in) with Some t_uac => if btype_eqb t_b t_uac then b_in else b | None => b end | _ => b end.
Definition norm_binop_cil (op : bbinop) (a b : cil_expr) (ty : btype) : cil_expr :=
  let a1 := match op with BEq | BNe => match ptr_target_of_btype (cil_typeof b) with Some pt => retarget_null_cil pt a | None => a end | _ => a end in
  let b1 := match op with BEq | BNe => match ptr_target_of_btype (cil_typeof a1) with Some pt => retarget_null_cil pt b | None => b end | _ => b end in
  if binop_uses_uac op then let a2 := strip_uac_lhs_cil a1 b1 in CEBinop op a2 (strip_uac_rhs_cil a2 b1) ty else CEBinop op a1 b1 ty.
Fixpoint norm_expr_cil (e : cil_expr) : cil_expr :=
  match e with
  | CEDeref a ty => CEDeref (norm_expr_cil a) ty | CEAddrof a ty => CEAddrof (norm_expr_cil a) ty
  | CEUnop op a ty => norm_unop_cil op (norm_expr_cil a) ty | CEBinop op a b ty => norm_binop_cil op (norm_expr_cil a) (norm_expr_cil b) ty
  | CECast a ty => norm_cast_cil (norm_expr_cil a) ty | CEField a fid ty => CEField (norm_expr_cil a) fid ty
  | CECond c a b ty => CECond (norm_expr_cil c) (norm_expr_cil a) (norm_expr_cil b) ty | CEBitfield a fid ty => CEBitfield (norm_expr_cil a) fid ty
  | other => other
  end.
Fixpoint norm_lval_cil (lv : cil_lval) : cil_lval :=
  match lv with
  | CLVar id ty => CLVar id ty | CLDeref a ty => CLDeref (norm_expr_cil a) ty
  | CLField base fid ty => CLField (norm_lval_cil base) fid ty | CLBitfield base fid ty => CLBitfield (norm_lval_cil base) fid ty
  end.
Fixpoint norm_call_args_cil (pts : list btype) (args : list cil_expr) : list cil_expr :=
  match pts, args with pty :: pt_tl, arg :: arg_tl => strip_implicit_cast_cil pty (norm_expr_cil arg) :: norm_call_args_cil pt_tl arg_tl | _, _ => map norm_expr_cil args end.
Fixpoint norm_expr_cil_stmt (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv rhs => let lv' := norm_lval_cil lv in CSAssign lv' (strip_implicit_cast_cil (cil_lval_typeof lv') (norm_expr_cil rhs))
  | CSSetTemp tid rhs => CSSetTemp tid (norm_expr_cil rhs)
  | CSCall ret fn args =>
      let fn' := norm_expr_cil fn in
      CSCall ret fn' (match param_tys_of_fn_btype (cil_typeof fn') with Some pts => if Nat.eqb (length pts) (length args) then norm_call_args_cil pts args else map norm_expr_cil args | None => map norm_expr_cil args end)
  | CSVolatileLoad r addr ty => CSVolatileLoad r (norm_expr_cil addr) ty
  | CSVolatileStore addr rhs ty => CSVolatileStore (norm_expr_cil addr) (norm_expr_cil rhs) ty
  | CSSeq s1 s2 => CSSeq (norm_expr_cil_stmt ret_ty s1) (norm_expr_cil_stmt ret_ty s2)
  | CSIf c t f => CSIf (norm_expr_cil c) (norm_expr_cil_stmt ret_ty t) (norm_expr_cil_stmt ret_ty f)
  | CSLoop b i => CSLoop (norm_expr_cil_stmt ret_ty b) (norm_expr_cil_stmt ret_ty i)
  | CSSwitch c cs => CSSwitch (norm_expr_cil c) ((fix norm_cs l := match l with nil => nil | (k, b) :: tl => (k, norm_expr_cil_stmt ret_ty b) :: norm_cs tl end) cs)
  | CSReturn (Some e) => CSReturn (Some (strip_implicit_cast_cil ret_ty (norm_expr_cil e)))
  | CSLabel l b => CSLabel l (norm_expr_cil_stmt ret_ty b)
  | other => other
  end.

Definition is_int_const_clight (e : clight_expr) : bool := match e with KEConstInt _ _ | KEConstLong _ _ => true | _ => false end.
Definition is_null_zero_clight (e : clight_expr) : bool :=
  match e with KEConstInt v (BTint _ _ false) | KEConstLong v (BTlong _ false) => Z.eqb v 0 | _ => false end.
Definition is_void_ptr_null_clight (e : clight_expr) : option clight_expr :=
  match e with KECast z (BTpointer BTvoid false) => if is_null_zero_clight z then Some z else None | _ => None end.
Definition retarget_null_clight (dst_ty : btype) (e : clight_expr) : clight_expr :=
  match dst_ty with
  | BTpointer pt false => if negb (btype_volatile pt) then match is_void_ptr_null_clight e with Some z => KECast z (BTpointer pt false) | None => e end else e
  | _ => e
  end.
Definition strip_implicit_cast_clight (dst_ty : btype) (e : clight_expr) : clight_expr :=
  let e1 := retarget_null_clight dst_ty e in
  if is_nonvol_scalar_btype dst_ty then
    match e1 with KECast inner t_cast => if btype_eqb t_cast dst_ty && negb (is_int_const_clight inner) then inner else e1 | _ => e1 end
  else e1.
Definition norm_unop_clight (op : bunop) (a : clight_expr) (ty : btype) : clight_expr :=
  match op, a, ty with
  | BNeg, KEConstInt v (BTint _ _ false), BTint BI32 BSigned false =>
      if Z.leb (-2147483647) v && Z.leb v 2147483648 then KEConstInt (-v) ty else KEUnop op a ty
  | BNeg, KEConstInt v (BTint BI32 BUnsigned false), BTint BI32 BUnsigned false =>
      if Z.leb 0 v && Z.ltb v 4294967296 then KEConstInt (Z.modulo (-v) 4294967296) ty else KEUnop op a ty
  | BNeg, KEConstLong v (BTlong BSigned false), BTlong BSigned false =>
      if Z.leb (-9223372036854775807) v && Z.leb v 9223372036854775808 then KEConstLong (-v) ty else KEUnop op a ty
  | BNeg, KEConstLong v (BTlong BUnsigned false), BTlong BUnsigned false =>
      if Z.leb 0 v && Z.ltb v 18446744073709551616 then KEConstLong (Z.modulo (-v) 18446744073709551616) ty else KEUnop op a ty
  | BNeg, KEConstFloat64 b (BTfloat BF64 false), BTfloat BF64 false =>
      if Z.leb 0 b && Z.ltb b 18446744073709551616 then KEConstFloat64 (f64_neg_bits b) ty else KEUnop op a ty
  | BNeg, KEConstFloat32 b (BTfloat BF32 false), BTfloat BF32 false =>
      if Z.leb 0 b && Z.ltb b 4294967296 then KEConstFloat32 (f32_neg_bits b) ty else KEUnop op a ty
  | _, _, _ => KEUnop op a ty
  end.
Definition norm_cast_clight (a : clight_expr) (dst_ty : btype) : clight_expr :=
  match dst_ty with
  | BTpointer pt false =>
      if negb (btype_volatile pt) then match is_void_ptr_null_clight a with Some z => KECast z (BTpointer pt false) | None => KECast a dst_ty end else KECast a dst_ty
  | BTint _ _ false =>
      match a with KEConstInt v (BTint _ _ false as src_ty) | KEConstLong v (BTlong _ false as src_ty) =>
        if z_in_int_btype v src_ty && z_in_int_btype v dst_ty then KEConstInt v dst_ty else KECast a dst_ty | _ => KECast a dst_ty end
  | BTlong _ false =>
      match a with KEConstInt v (BTint _ _ false as src_ty) | KEConstLong v (BTlong _ false as src_ty) =>
        if z_in_int_btype v src_ty && z_in_int_btype v dst_ty then KEConstLong v dst_ty else KECast a dst_ty | _ => KECast a dst_ty end
  | BTfloat BF64 false =>
      match a with KEConstInt v (BTint _ _ false as src_ty) =>
        if z_in_int_btype v src_ty then KEConstFloat64 (z_to_f64_bits v) dst_ty else KECast a dst_ty | _ => KECast a dst_ty end
  | BTfloat BF32 false =>
      match a with KEConstInt v (BTint _ _ false as src_ty) =>
        if z_in_int_btype v src_ty && Z.ltb (Z.abs v) 16777216 then KEConstFloat32 (z_to_f32_bits v) dst_ty else KECast a dst_ty | _ => KECast a dst_ty end
  | _ => KECast a dst_ty
  end.
Definition strip_uac_lhs_clight (a b : clight_expr) : clight_expr :=
  match a with KECast a_in t_a => match uac_btype (clight_typeof a_in) (clight_typeof b) with Some t_uac => if btype_eqb t_a t_uac then a_in else a | None => a end | _ => a end.
Definition strip_uac_rhs_clight (a b : clight_expr) : clight_expr :=
  match b with KECast b_in t_b => match uac_btype (clight_typeof a) (clight_typeof b_in) with Some t_uac => if btype_eqb t_b t_uac then b_in else b | None => b end | _ => b end.
Definition norm_binop_clight (op : bbinop) (a b : clight_expr) (ty : btype) : clight_expr :=
  let a1 := match op with BEq | BNe => match ptr_target_of_btype (clight_typeof b) with Some pt => retarget_null_clight pt a | None => a end | _ => a end in
  let b1 := match op with BEq | BNe => match ptr_target_of_btype (clight_typeof a1) with Some pt => retarget_null_clight pt b | None => b end | _ => b end in
  if binop_uses_uac op then let a2 := strip_uac_lhs_clight a1 b1 in KEBinop op a2 (strip_uac_rhs_clight a2 b1) ty else KEBinop op a1 b1 ty.
Fixpoint norm_expr_clight (e : clight_expr) : clight_expr :=
  match e with
  | KEDeref a ty => KEDeref (norm_expr_clight a) ty | KEAddrof a ty => KEAddrof (norm_expr_clight a) ty
  | KEUnop op a ty => norm_unop_clight op (norm_expr_clight a) ty | KEBinop op a b ty => norm_binop_clight op (norm_expr_clight a) (norm_expr_clight b) ty
  | KECast a ty => norm_cast_clight (norm_expr_clight a) ty | KEField a fid ty => KEField (norm_expr_clight a) fid ty
  | other => other
  end.
Fixpoint norm_call_args_clight (pts : list btype) (args : list clight_expr) : list clight_expr :=
  match pts, args with pty :: pt_tl, arg :: arg_tl => strip_implicit_cast_clight pty (norm_expr_clight arg) :: norm_call_args_clight pt_tl arg_tl | _, _ => map norm_expr_clight args end.
Fixpoint norm_expr_clight_stmt (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lhs rhs => let lhs' := norm_expr_clight lhs in KSAssign lhs' (strip_implicit_cast_clight (clight_typeof lhs') (norm_expr_clight rhs))
  | KSSet tid rhs => KSSet tid (norm_expr_clight rhs)
  | KSCall ret fn args =>
      let fn' := norm_expr_clight fn in
      KSCall ret fn' (match param_tys_of_fn_btype (clight_typeof fn') with Some pts => if Nat.eqb (length pts) (length args) then norm_call_args_clight pts args else map norm_expr_clight args | None => map norm_expr_clight args end)
  | KSVolatileLoad r addr ty => KSVolatileLoad r (norm_expr_clight addr) ty
  | KSVolatileStore addr rhs ty => KSVolatileStore (norm_expr_clight addr) (norm_expr_clight rhs) ty
  | KSSeq s1 s2 => KSSeq (norm_expr_clight_stmt ret_ty s1) (norm_expr_clight_stmt ret_ty s2)
  | KSIf c t f => KSIf (norm_expr_clight c) (norm_expr_clight_stmt ret_ty t) (norm_expr_clight_stmt ret_ty f)
  | KSLoop b i => KSLoop (norm_expr_clight_stmt ret_ty b) (norm_expr_clight_stmt ret_ty i)
  | KSSwitch c cs => KSSwitch (norm_expr_clight c) ((fix norm_cs l := match l with nil => nil | (k, b) :: tl => (k, norm_expr_clight_stmt ret_ty b) :: norm_cs tl end) cs)
  | KSReturn (Some e) => KSReturn (Some (strip_implicit_cast_clight ret_ty (norm_expr_clight e)))
  | KSLabel l b => KSLabel l (norm_expr_clight_stmt ret_ty b)
  | other => other
  end.

Definition norm_cil_function_expr (cf : cil_function) : cil_function :=
  mk_cil_function (cf_id cf) (cf_return cf) (cf_params cf) (cf_vars cf)
    (norm_expr_cil_stmt (cf_return cf) (norm_cil_body (cf_return cf) (cf_body cf))).
Definition norm_clight_function_expr (kf : clight_function) : clight_function :=
  mk_clight_function (kf_id kf) (kf_return kf) (kf_params kf) (kf_vars kf) (kf_temps kf)
    (norm_expr_clight_stmt (kf_return kf) (norm_clight_body (kf_body kf))).
Definition norm_cil_program_expr (cp : cil_program) : cil_program :=
  mk_cil_program (cp_machdep cp) (cp_composites cp) (cp_globals cp) (map norm_cil_function_expr (cp_functions cp)) (cp_main cp).
Definition norm_clight_program_expr (kp : clight_program) : clight_program :=
  mk_clight_program (kp_target kp) (kp_composites kp) (kp_globals kp) (map norm_clight_function_expr (kp_functions kp)) (kp_main kp).
Definition norm_tu_unit_expr (u : tu_unit) : tu_unit :=
  mk_tu_unit (tu_id u) (norm_cil_program_expr (tu_cil u)) (norm_clight_program_expr (tu_clight u)) (tu_exports u) (tu_imports u).

(* 3. CompCert 3.18 IEEE-754 bit-exact negation and int-to-float lemmas *)

Ltac inv H := inversion H; clear H; subst.
Local Transparent Float.neg Float.of_bits Float.of_int Float.of_intu
  Float32.neg Float32.of_bits Float32.of_int Float32.of_intu.

Lemma z_testbit_above_pow2 : forall x k n, 0 <= k -> 0 <= x < 2 ^ k -> k <= n -> Z.testbit x n = false.
Proof. intros x k n Hk Hx Hkn; rewrite <- (Z.mod_small x (2 ^ k) Hx); apply Z.mod_pow2_bits_high; lia. Qed.

Lemma z_lor_eq_add_disjoint : forall x y, 0 <= x -> 0 <= y -> Z.land x y = 0 -> Z.lor x y = x + y.
Proof.
  intros x y Hx Hy Hdisj; rewrite Z.add_nocarry_lxor by exact Hdisj; apply Z.bits_inj'; intros n Hn.
  rewrite Z.lor_spec, Z.lxor_spec; pose proof (f_equal (fun z => Z.testbit z n) Hdisj) as Hd; simpl in Hd.
  rewrite Z.land_spec, Z.bits_0 in Hd; destruct (Z.testbit x n), (Z.testbit y n); simpl in *; try reflexivity; discriminate.
Qed.

Lemma z_lxor_sign_bit_split : forall mw ew b,
  0 < mw -> 0 < ew -> 0 <= b < 2 ^ (mw + ew + 1) ->
  let bits' := Z.lxor b (Z.shiftl 1 (mw + ew)) in
  0 <= bits' < 2 ^ (mw + ew + 1) /\
  split_bits mw ew bits' = let '(s, mx, ex) := split_bits mw ew b in (negb s, mx, ex).
Proof.
  intros mw ew b Hmw Hew Hb.
  assert (Hpow_pos : 0 < 2 ^ (mw + ew)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_eq : 2 ^ (mw + ew + 1) = 2 * 2 ^ (mw + ew)) by (rewrite Z.pow_add_r; lia).
  assert (Hsh : Z.shiftl 1 (mw + ew) = 2 ^ (mw + ew)) by (rewrite Z.shiftl_mul_pow2; lia).
  assert (Hdisj_lt : forall r, 0 <= r < 2 ^ (mw + ew) -> Z.land r (2 ^ (mw + ew)) = 0).
  { intros r Hr; apply Z.bits_inj'; intros k Hk; rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb (mw + ew) k) eqn:Ek; [apply Z.eqb_eq in Ek; subst k; rewrite (z_testbit_above_pow2 r (mw + ew) (mw + ew) ltac:(lia) Hr ltac:(lia)) | rewrite andb_false_r]; reflexivity. }
  assert (Hxor_val : Z.lxor b (2 ^ (mw + ew)) = if Z.ltb b (2 ^ (mw + ew)) then b + 2 ^ (mw + ew) else b - 2 ^ (mw + ew)).
  { destruct (Z.ltb b (2 ^ (mw + ew))) eqn:Hlt;
      [apply Z.ltb_lt in Hlt; symmetry; apply Z.add_nocarry_lxor, Hdisj_lt; lia
      | apply Z.ltb_ge in Hlt; set (r := b - 2 ^ (mw + ew)); assert (Hr : 0 <= r < 2 ^ (mw + ew)) by lia;
        replace b with (Z.lxor r (2 ^ (mw + ew))) at 1 by (rewrite <- Z.add_nocarry_lxor by (apply Hdisj_lt; exact Hr); unfold r; lia);
        rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r; reflexivity]. }
  rewrite Hsh, Hxor_val; assert (Hpow_mw : 0 < 2 ^ mw) by (apply Z.pow_pos_nonneg; lia);
    assert (Hpow_ew : 0 < 2 ^ ew) by (apply Z.pow_pos_nonneg; lia);
    assert (Hpow_prod : 2 ^ (mw + ew) = 2 ^ mw * 2 ^ ew) by (rewrite Z.pow_add_r; lia).
  destruct (Z.ltb b (2 ^ (mw + ew))) eqn:Hlt; [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt];
    split; try lia; unfold split_bits; rewrite Hpow_prod in *;
    try (replace (Z.leb (2 ^ mw * 2 ^ ew) b) with false by (symmetry; apply Z.leb_gt; lia);
         replace (Z.leb (2 ^ mw * 2 ^ ew) (b + 2 ^ mw * 2 ^ ew)) with true by (symmetry; apply Z.leb_le; lia);
         simpl; replace (b + 2 ^ mw * 2 ^ ew) with (b + (2 ^ ew) * 2 ^ mw) by ring;
         rewrite Z.mod_add, Z.div_add by lia; replace (b / 2 ^ mw + 2 ^ ew) with (b / 2 ^ mw + 1 * 2 ^ ew) by ring; rewrite Z.mod_add by lia; reflexivity);
    replace (Z.leb (2 ^ mw * 2 ^ ew) b) with true by (symmetry; apply Z.leb_le; lia);
    replace (Z.leb (2 ^ mw * 2 ^ ew) (b - 2 ^ mw * 2 ^ ew)) with false by (symmetry; apply Z.leb_gt; lia);
    simpl; replace (b - 2 ^ mw * 2 ^ ew) with (b + (- 2 ^ ew) * 2 ^ mw) by ring;
    rewrite Z.mod_add, Z.div_add by lia; replace (b / 2 ^ mw + - 2 ^ ew) with (b / 2 ^ mw + (-1) * 2 ^ ew) by ring; rewrite Z.mod_add by lia; reflexivity.
Qed.

Definition flip_ff_sign (x : full_float) : full_float :=
  match x with
  | F754_zero s => F754_zero (negb s) | F754_infinity s => F754_infinity (negb s)
  | F754_nan s pl => F754_nan (negb s) pl | F754_finite s m e => F754_finite (negb s) m e
  end.

Lemma flip_binary_float_of_bits_aux : forall mw ew b,
  0 < mw -> 0 < ew -> 0 <= b < 2 ^ (mw + ew + 1) ->
  flip_ff_sign (binary_float_of_bits_aux mw ew b) = binary_float_of_bits_aux mw ew (Z.lxor b (Z.shiftl 1 (mw + ew))).
Proof.
  intros mw ew b Hmw Hew Hb; pose proof (z_lxor_sign_bit_split mw ew b Hmw Hew Hb) as [_ Hsplit].
  unfold binary_float_of_bits_aux; rewrite Hsplit.
  assert (Hsb : let '(s, mx, ex) := split_bits mw ew b in 0 <= mx /\ 0 <= ex)
    by (unfold split_bits; split; apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia).
  destruct (split_bits mw ew b) as [[s mx] ex]; destruct Hsb as [Hmx Hex].
  destruct (Z.eqb ex 0); [destruct mx; try lia; reflexivity|].
  destruct (Z.eqb ex (2 ^ ew - 1)); [destruct mx; try lia; reflexivity|].
  assert (Hpos : 0 < mx + 2 ^ mw) by (pose proof (Z.pow_pos_nonneg 2 mw ltac:(lia) ltac:(lia)); lia); destruct (mx + 2 ^ mw); try lia; reflexivity.
Qed.

Theorem float_neg_of_bits_xor : forall b, 0 <= b < 18446744073709551616 ->
  Float.neg (Float.of_bits (Int64.repr b)) = Float.of_bits (Int64.repr (f64_neg_bits b)).
Proof.
  intros b Hb; pose proof (z_lxor_sign_bit_split 52 11 b ltac:(lia) ltac:(lia) Hb) as [Hrange _].
  change (2 ^ (52 + 11 + 1)) with 18446744073709551616 in Hrange; change (52 + 11) with 63 in Hrange.
  unfold Float.neg, Float.of_bits, b64_of_bits, f64_neg_bits in *; rewrite !Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  apply B2FF_inj; assert (Hopp : forall f : float, B2FF 53 1024 (Bopp 53 1024 Float.neg_nan f) = flip_ff_sign (B2FF 53 1024 f)) by (destruct f; reflexivity).
  rewrite Hopp; unfold binary_float_of_bits; rewrite !B2FF_FF2B; apply (flip_binary_float_of_bits_aux 52 11 b ltac:(lia) ltac:(lia) Hb).
Qed.

Theorem float32_neg_of_bits_xor : forall b, 0 <= b < 4294967296 ->
  Float32.neg (Float32.of_bits (Int.repr b)) = Float32.of_bits (Int.repr (f32_neg_bits b)).
Proof.
  intros b Hb; pose proof (z_lxor_sign_bit_split 23 8 b ltac:(lia) ltac:(lia) Hb) as [Hrange _].
  change (2 ^ (23 + 8 + 1)) with 4294967296 in Hrange; change (23 + 8) with 31 in Hrange.
  unfold Float32.neg, Float32.of_bits, b32_of_bits, f32_neg_bits in *; rewrite !Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
  apply B2FF_inj; assert (Hopp : forall f : float32, B2FF 24 128 (Bopp 24 128 Float32.neg_nan f) = flip_ff_sign (B2FF 24 128 f)) by (destruct f; reflexivity).
  rewrite Hopp; unfold binary_float_of_bits; rewrite !B2FF_FF2B; apply (flip_binary_float_of_bits_aux 23 8 b ltac:(lia) ltac:(lia) Hb).
Qed.

Lemma z_to_float_bits_correct :
  forall mw ew (Hmw : 0 < mw) (Hew : 0 < ew)
         (Hprec : FLX.Prec_gt_0 (mw + 1)) (Hemax : BinarySingleNaN.Prec_lt_emax (mw + 1) (2 ^ (ew - 1))) (v : Z),
  let prec := mw + 1 in let emax := 2 ^ (ew - 1) in let bias := emax - 1 in
  Z.abs v < 2 ^ prec ->
  let bits := if Z.eqb v 0 then 0
    else let sign := if Z.ltb v 0 then 1 else 0 in let a := Z.abs v in let k := Z.log2 a in
         Z.lor (Z.shiftl sign (mw + ew)) (Z.lor (Z.shiftl (k + bias) mw) (Z.shiftl (a - Z.shiftl 1 k) (mw - k))) in
  0 <= bits < 2 ^ (mw + ew + 1) /\ binary_float_of_bits mw ew Hmw Hew Hemax bits = IEEE754_extra.BofZ prec emax Hprec Hemax v.
Proof.
  intros mw ew Hmw Hew Hprec Hemax v prec emax bias Hv bits.
  assert (Hpow_mw : 0 < 2 ^ mw) by (apply Z.pow_pos_nonneg; lia); assert (Hpow_ew : 0 < 2 ^ ew) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_ew1 : 2 ^ ew = 2 * emax) by (subst emax; replace ew with (1 + (ew - 1)) at 1 by lia; rewrite Z.pow_add_r; lia).
  assert (Hpow_tot : 2 ^ (mw + ew + 1) = 2 * (2 ^ mw * 2 ^ ew)) by (rewrite !Z.pow_add_r; lia).
  destruct (Z.eqb v 0) eqn:Ev0.
  - apply Z.eqb_eq in Ev0; subst v; unfold bits; simpl; split; [lia|].
    pose proof (IEEE754_extra.BofZ_exact prec emax Hprec Hemax 0 ltac:(lia)) as [HB2R [Hfin HBsign]].
    apply B2R_Bsign_inj; [| exact Hfin | |]; unfold binary_float_of_bits; fold prec emax;
      [rewrite is_finite_FF2B; reflexivity | rewrite B2R_FF2B; simpl; symmetry; exact HB2R | rewrite Bsign_FF2B, HBsign; unfold binary_float_of_bits_aux, split_bits; simpl; apply Z.leb_gt; nia].
  - apply Z.eqb_neq in Ev0; set (a := Z.abs v); assert (Ha_pos : 0 < a) by (unfold a; lia).
    set (k := Z.log2 a); assert (Hk_spec : 2 ^ k <= a < 2 ^ (k + 1)) by (apply Z.log2_spec; exact Ha_pos).
    assert (Hk_nonneg : 0 <= k) by (apply Z.log2_nonneg); assert (Hk_le_mw : k <= mw) by (assert (Hlt : 2 ^ k < 2 ^ prec) by lia; apply Z.pow_lt_mono_r_iff in Hlt; lia).
    assert (Hprec_lt_emax : prec < emax) by (red in Hemax; apply Z.ltb_lt in Hemax; lia); set (exp := k + bias); assert (Hexp_range : 1 <= exp < 2 ^ ew - 1) by lia.
    set (mant := Z.shiftl (a - Z.shiftl 1 k) (mw - k)); assert (Hsh1 : Z.shiftl 1 k = 2 ^ k) by (rewrite Z.shiftl_mul_pow2; lia).
    assert (Hmant_eq : mant = (a - 2 ^ k) * 2 ^ (mw - k)) by (unfold mant; rewrite Hsh1, Z.shiftl_mul_pow2; lia).
    assert (Hpow_split : 2 ^ k * 2 ^ (mw - k) = 2 ^ mw) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hmant_range : 0 <= mant < 2 ^ mw) by (rewrite Hmant_eq; assert (Hp : 0 < 2 ^ (mw - k)) by (apply Z.pow_pos_nonneg; lia); assert (Hup : a - 2 ^ k < 2 ^ k) by (rewrite Z.pow_add_r in Hk_spec by lia; lia); nia).
    set (sign := if Z.ltb v 0 then 1 else 0); assert (Hbits_eq : bits = join_bits mw ew (Z.ltb v 0) mant exp).
    { unfold bits, join_bits; cbv zeta; fold a k exp mant sign.
      assert (Hlor1 : Z.lor (Z.shiftl exp mw) mant = exp * 2 ^ mw + mant) by
        (rewrite z_lor_eq_add_disjoint; [rewrite Z.shiftl_mul_pow2 by lia; ring | rewrite Z.shiftl_mul_pow2 by lia; nia | lia |];
         apply Z.bits_inj'; intros n Hn; rewrite Z.land_spec, Z.bits_0 by lia; destruct (Z_lt_dec n mw);
           [rewrite Z.shiftl_spec_low by lia | rewrite (z_testbit_above_pow2 mant mw n ltac:(lia) Hmant_range ltac:(lia)), andb_false_r]; reflexivity).
      assert (Hinner_range : 0 <= exp * 2 ^ mw + mant < 2 ^ (mw + ew)) by (rewrite Z.pow_add_r by lia; nia); rewrite Hlor1; destruct (Z.ltb v 0) eqn:Hlt; unfold sign;
        [rewrite z_lor_eq_add_disjoint; [rewrite !Z.shiftl_mul_pow2, Z.pow_add_r by lia; ring | rewrite Z.shiftl_mul_pow2 by lia; nia | lia |];
         apply Z.bits_inj'; intros n Hn; rewrite Z.land_spec, Z.bits_0 by lia; destruct (Z_lt_dec n (mw + ew));
           [rewrite Z.shiftl_spec_low by lia | rewrite (z_testbit_above_pow2 _ (mw + ew) n ltac:(lia) Hinner_range ltac:(lia)), andb_false_r]; reflexivity
        | rewrite Z.shiftl_0_l, Z.lor_0_l, Z.shiftl_mul_pow2 by lia; ring]. }
    split; [rewrite Hbits_eq; unfold join_bits; destruct (Z.ltb v 0); rewrite Z.shiftl_mul_pow2 by lia; nia|].
    pose proof (IEEE754_extra.BofZ_exact prec emax Hprec Hemax v ltac:(lia)) as [HB2R [Hfin HBsign]].
    apply B2R_Bsign_inj; [| exact Hfin | |]; unfold binary_float_of_bits; fold prec emax;
      [rewrite is_finite_FF2B | rewrite B2R_FF2B | rewrite Bsign_FF2B, HBsign];
      (rewrite Hbits_eq; unfold binary_float_of_bits_aux; rewrite split_join_bits by lia;
       (destruct (Z.eqb exp 0) eqn:E0; [apply Z.eqb_eq in E0; lia|]);
       (destruct (Z.eqb exp (2 ^ ew - 1)) eqn:Emax; [apply Z.eqb_eq in Emax; lia|]);
       try (destruct (mant + 2 ^ mw) eqn:Em; [lia | reflexivity | lia])).
    assert (Hm_pos : mant + 2 ^ mw = a * 2 ^ (mw - k)) by (rewrite Hmant_eq; nia); destruct (mant + 2 ^ mw) as [|pm|pm] eqn:Em; [lia| |lia].
    rewrite HB2R; simpl; unfold F2R; simpl; assert (Hexp_sub : exp + SpecFloat.emin (mw + 1) (2 ^ (ew - 1)) - 1 = -(mw - k)) by (unfold SpecFloat.emin; lia).
    rewrite Hexp_sub, bpow_opp; assert (Hpow_nz : bpow Zaux.radix2 (mw - k) <> 0%R) by (apply Rgt_not_eq, bpow_gt_0).
    assert (Hpow_iz : IZR (2 ^ (mw - k)) = bpow Zaux.radix2 (mw - k)) by (rewrite <- (IZR_Zpower Zaux.radix2 (mw - k)) by lia; reflexivity).
    destruct (Z.ltb v 0) eqn:Hlt; simpl;
      [apply Z.ltb_lt in Hlt; assert (Hv_eq : v = - a) by (unfold a; lia); replace (Z.neg pm) with (- (a * 2 ^ (mw - k))) by lia; rewrite opp_IZR, mult_IZR, Hpow_iz, Hv_eq, opp_IZR; field; exact Hpow_nz
      | apply Z.ltb_ge in Hlt; assert (Hv_eq : v = a) by (unfold a; lia); replace (Z.pos pm) with (a * 2 ^ (mw - k)) by lia; rewrite mult_IZR, Hpow_iz, Hv_eq; field; exact Hpow_nz].
Qed.

Theorem float_of_bits_z_to_f64 : forall v, Z.abs v < 2 ^ 53 ->
  Float.of_bits (Int64.repr (z_to_f64_bits v)) = IEEE754_extra.BofZ 53 1024 eq_refl eq_refl v.
Proof.
  intros v Hv; pose proof (z_to_float_bits_correct 52 11 eq_refl eq_refl eq_refl eq_refl v Hv) as [Hr Heq].
  unfold Float.of_bits, b64_of_bits; change (z_to_f64_bits v) with
    (if Z.eqb v 0 then 0 else let sign := if Z.ltb v 0 then 1 else 0 in let a := Z.abs v in let k := Z.log2 a in
     Z.lor (Z.shiftl sign (52 + 11)) (Z.lor (Z.shiftl (k + (2 ^ (11 - 1) - 1)) 52) (Z.shiftl (a - Z.shiftl 1 k) (52 - k)))).
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; change (2 ^ (52 + 11 + 1)) with 18446744073709551616 in Hr; lia); exact Heq.
Qed.

Theorem float32_of_bits_z_to_f32 : forall v, Z.abs v < 16777216 ->
  Float32.of_bits (Int.repr (z_to_f32_bits v)) = IEEE754_extra.BofZ 24 128 eq_refl eq_refl v.
Proof.
  intros v Hv; assert (Hv' : Z.abs v < 2 ^ (23 + 1)) by lia; pose proof (z_to_float_bits_correct 23 8 eq_refl eq_refl eq_refl eq_refl v Hv') as [Hr Heq].
  unfold Float32.of_bits, b32_of_bits; change (z_to_f32_bits v) with
    (if Z.eqb v 0 then 0 else let sign := if Z.ltb v 0 then 1 else 0 in let a := Z.abs v in let k := Z.log2 a in
     Z.lor (Z.shiftl sign (23 + 8)) (Z.lor (Z.shiftl (k + (2 ^ (8 - 1) - 1)) 23) (Z.shiftl (a - Z.shiftl 1 k) (23 - k)))).
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; change (2 ^ (23 + 8 + 1)) with 4294967296 in Hr; lia); exact Heq.
Qed.

(* 4. CompCert Cop.sem_cast idempotence, constant casts, and UAC soundness *)

Theorem sem_cast_idempotent_scalar : forall v1 v2 t_src t m,
  is_nonvol_scalar_btype t = true -> Cop.sem_cast v1 t_src (to_ctype t) m = Some v2 ->
  Cop.sem_cast v2 (to_ctype t) (to_ctype t) m = Some v2.
Proof.
  intros v1 v2 t_src t m Hsc Hcast; unfold Cop.sem_cast in *.
  destruct t as [| sz sg [] | sg [] | fsz [] | pt [] | | | |]; try discriminate;
    destruct t_src as [| sz1 sg1 a1 | sg1 a1 | f1 a1 | p1 a1 | e1 n1 a1 | a1 r1 cc1 | c1 a1 | c1 a1];
    try destruct sz; try destruct sg; try destruct fsz; try destruct f1;
    simpl in Hcast; change Archi.ptr64 with true in *; simpl in Hcast; try discriminate; destruct v1; try discriminate;
    repeat match goal with
    | H : context [intsize_eq ?a ?b] |- _ => destruct (intsize_eq a b); simpl in H; try discriminate
    | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
    end;
    inv Hcast; simpl; change Archi.ptr64 with true; simpl;
    try (rewrite Int.sign_ext_idem by lia; reflexivity); try (rewrite Int.zero_ext_idem by lia; reflexivity);
    try match goal with |- context [if ?b then Int.zero else Int.one] => destruct b; reflexivity end; try reflexivity.
Qed.

Lemma int_sign_ext_repr_id : forall n v, 1 <= n < 32 -> - 2 ^ (n - 1) <= v < 2 ^ (n - 1) -> Int.sign_ext n (Int.repr v) = Int.repr v.
Proof.
  intros n v Hn Hv; apply Int.same_bits_eq; intros i Hi; change Int.zwordsize with 32 in Hi.
  rewrite Int.bits_sign_ext by (change Int.zwordsize with 32; lia); destruct (zlt i n); [reflexivity|].
  rewrite !Int.testbit_repr by (change Int.zwordsize with 32; lia); destruct (Z_le_gt_dec 0 v);
    [rewrite (z_testbit_above_pow2 v (n - 1) (n - 1) ltac:(lia) ltac:(lia) ltac:(lia)), (z_testbit_above_pow2 v (n - 1) i ltac:(lia) ltac:(lia) ltac:(lia)); reflexivity
    | set (u := - v - 1); assert (Hv_eq : v = Z.lnot u) by (unfold u, Z.lnot; lia); rewrite Hv_eq, !Z.lnot_spec by lia;
      rewrite (z_testbit_above_pow2 u (n - 1) (n - 1) ltac:(lia) ltac:(unfold u; lia) ltac:(lia)), (z_testbit_above_pow2 u (n - 1) i ltac:(lia) ltac:(unfold u; lia) ltac:(lia)); reflexivity].
Qed.

Lemma int_zero_ext_repr_id : forall n v, 1 <= n < 32 -> 0 <= v < 2 ^ n -> Int.zero_ext n (Int.repr v) = Int.repr v.
Proof.
  intros n v Hn Hv; apply Int.same_bits_eq; intros i Hi; change Int.zwordsize with 32 in Hi.
  rewrite Int.bits_zero_ext by (change Int.zwordsize with 32; lia); destruct (zlt i n); [reflexivity|].
  rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia); symmetry; apply (z_testbit_above_pow2 v n i ltac:(lia) Hv ltac:(lia)).
Qed.

Lemma z_in_int_btype_int_cast : forall v sz1 sg1 sz2 sg2,
  z_in_int_btype v (BTint sz1 sg1 false) = true -> z_in_int_btype v (BTint sz2 sg2 false) = true ->
  Cop.cast_int_int (to_intsize sz2) (to_signedness sg2) (Int.repr v) = Int.repr v.
Proof.
  intros v sz1 sg1 sz2 sg2 H1 H2; destruct sz2, sg2; simpl in H2; try discriminate; simpl;
    try (apply andb_true_iff in H2; destruct H2 as [Hl Hh]; apply Z.leb_le in Hl; apply Z.leb_le in Hh; first [apply int_sign_ext_repr_id | apply int_zero_ext_repr_id]; lia); try reflexivity.
  apply orb_true_iff in H2; destruct H2 as [H0 | H0]; apply Z.eqb_eq in H0; subst v; reflexivity.
Qed.

Lemma z_in_int_btype_to_long : forall v sz1 sg1,
  z_in_int_btype v (BTint sz1 sg1 false) = true -> Cop.cast_int_long (to_signedness sg1) (Int.repr v) = Int64.repr v.
Proof.
  intros v sz1 sg1 H1; destruct sz1, sg1; simpl in H1; try discriminate; simpl;
    try (apply andb_true_iff in H1; destruct H1 as [Hl Hh]; apply Z.leb_le in Hl; apply Z.leb_le in Hh);
    try (apply orb_true_iff in H1; destruct H1 as [H0 | H0]; apply Z.eqb_eq in H0; subst v); unfold Cop.cast_int_long;
    try (rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity);
    try (rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity).
Qed.

Lemma z_in_int_btype_long_to_int : forall v sg1 sz2 sg2,
  z_in_int_btype v (BTlong sg1 false) = true -> z_in_int_btype v (BTint sz2 sg2 false) = true ->
  Cop.cast_int_int (to_intsize sz2) (to_signedness sg2) (Int.repr (Int64.unsigned (Int64.repr v))) = Int.repr v.
Proof.
  intros v sg1 sz2 sg2 H1 H2; assert (Hrepr : Int.repr (Int64.unsigned (Int64.repr v)) = Int.repr v) by
    (apply Int.eqm_samerepr; pose proof (Int64.eqm_unsigned_repr v) as [k Hk]; exists (- k * 4294967296); change Int64.modulus with (4294967296 * Int.modulus) in Hk; lia).
  rewrite Hrepr; eapply z_in_int_btype_int_cast; [exact H2 | exact H2].
Qed.

Lemma z_in_int_btype_cast_int_float : forall v sz1 sg1,
  z_in_int_btype v (BTint sz1 sg1 false) = true ->
  Cop.cast_int_float (to_signedness sg1) (Int.repr v) = Float.of_bits (Int64.repr (z_to_f64_bits v)).
Proof.
  intros v sz1 sg1 H1; destruct sz1, sg1; simpl in H1; try discriminate;
    try (apply andb_true_iff in H1; destruct H1 as [Hl Hh]; apply Z.leb_le in Hl; apply Z.leb_le in Hh);
    try (apply orb_true_iff in H1; destruct H1 as [H0 | H0]; apply Z.eqb_eq in H0; subst v);
    simpl; unfold Cop.cast_int_float, Float.of_int, Float.of_intu; rewrite float_of_bits_z_to_f64 by lia;
    try (rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity);
    try (rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity).
Qed.

Lemma z_in_int_btype_cast_int_single : forall v sz1 sg1,
  z_in_int_btype v (BTint sz1 sg1 false) = true -> Z.abs v < 16777216 ->
  Cop.cast_int_single (to_signedness sg1) (Int.repr v) = Float32.of_bits (Int.repr (z_to_f32_bits v)).
Proof.
  intros v sz1 sg1 H1 Hsmall; destruct sz1, sg1; simpl in H1; try discriminate;
    try (apply andb_true_iff in H1; destruct H1 as [Hl Hh]; apply Z.leb_le in Hl; apply Z.leb_le in Hh);
    try (apply orb_true_iff in H1; destruct H1 as [H0 | H0]; apply Z.eqb_eq in H0; subst v);
    simpl; unfold Cop.cast_int_single, Float32.of_int, Float32.of_intu; rewrite float32_of_bits_z_to_f32 by lia;
    try (rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity);
    try (rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity).
Qed.

Lemma uac_btype_sound : forall t1 t2 t_uac, uac_btype t1 t2 = Some t_uac ->
  is_nonvol_scalar_btype t_uac = true /\
  Cop.binarith_type (Cop.classify_binarith (to_ctype t1) (to_ctype t2)) = to_ctype t_uac /\
  Cop.classify_binarith (to_ctype t_uac) (to_ctype t2) = Cop.classify_binarith (to_ctype t1) (to_ctype t2) /\
  Cop.classify_binarith (to_ctype t1) (to_ctype t_uac) = Cop.classify_binarith (to_ctype t1) (to_ctype t2) /\
  Cop.classify_add (to_ctype t1) (to_ctype t2) = Cop.add_default /\ Cop.classify_add (to_ctype t_uac) (to_ctype t2) = Cop.add_default /\
  Cop.classify_add (to_ctype t1) (to_ctype t_uac) = Cop.add_default /\ Cop.classify_sub (to_ctype t1) (to_ctype t2) = Cop.sub_default /\
  Cop.classify_sub (to_ctype t_uac) (to_ctype t2) = Cop.sub_default /\ Cop.classify_sub (to_ctype t1) (to_ctype t_uac) = Cop.sub_default /\
  Cop.classify_cmp (to_ctype t1) (to_ctype t2) = Cop.cmp_default /\ Cop.classify_cmp (to_ctype t_uac) (to_ctype t2) = Cop.cmp_default /\
  Cop.classify_cmp (to_ctype t1) (to_ctype t_uac) = Cop.cmp_default.
Proof.
  intros t1 t2 t_uac H; destruct t1 as [| sz1 sg1 v1 | sg1 v1 | f1 v1 | | | | |]; destruct t2 as [| sz2 sg2 v2 | sg2 v2 | f2 v2 | | | | |];
    try destruct v1; try destruct v2; try destruct sz1; try destruct sg1; try destruct sz2; try destruct sg2; try destruct f1; try destruct f2;
    simpl in H; try discriminate; inv H; repeat split; reflexivity.
Qed.

Lemma sem_binop_uac_cast_lhs : forall cenv op v1 v1' v2 t1 t2 t_uac m,
  binop_uses_uac op = true -> uac_btype t1 t2 = Some t_uac -> Cop.sem_cast v1 (to_ctype t1) (to_ctype t_uac) m = Some v1' ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1' (to_ctype t_uac) v2 (to_ctype t2) m =
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m.
Proof.
  intros cenv op v1 v1' v2 t1 t2 t_uac m Hop Huac Hcast; destruct (uac_btype_sound _ _ _ Huac) as [Hsc [Hbt [Hcl [_ [Ha1 [Ha2 [_ [Hs1 [Hs2 [_ [Hc1 [Hc2 _]]]]]]]]]]]].
  destruct op; simpl in Hop; try discriminate; simpl;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp, Cop.sem_binarith;
    try rewrite Ha1, Ha2; try rewrite Hs1, Hs2; try rewrite Hc1, Hc2; rewrite Hcl, Hbt, Hcast, (sem_cast_idempotent_scalar v1 v1' (to_ctype t1) t_uac m Hsc Hcast); reflexivity.
Qed.

Lemma sem_binop_uac_cast_rhs : forall cenv op v1 v2 v2' t1 t2 t_uac m,
  binop_uses_uac op = true -> uac_btype t1 t2 = Some t_uac -> Cop.sem_cast v2 (to_ctype t2) (to_ctype t_uac) m = Some v2' ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1) v2' (to_ctype t_uac) m =
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m.
Proof.
  intros cenv op v1 v2 v2' t1 t2 t_uac m Hop Huac Hcast; destruct (uac_btype_sound _ _ _ Huac) as [Hsc [Hbt [_ [Hcr [Ha1 [_ [Ha3 [Hs1 [_ [Hs3 [Hc1 [_ Hc3]]]]]]]]]]]].
  destruct op; simpl in Hop; try discriminate; simpl;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp, Cop.sem_binarith;
    try rewrite Ha1, Ha3; try rewrite Hs1, Hs3; try rewrite Hc1, Hc3; rewrite Hcr, Hbt;
    (destruct (Cop.sem_cast v1 (to_ctype t1) (to_ctype t_uac) m); [rewrite Hcast, (sem_cast_idempotent_scalar v2 v2' (to_ctype t2) t_uac m Hsc Hcast)|]); reflexivity.
Qed.

Lemma sem_binop_uac_cast_none : forall cenv op v1 v2 t1 t2 t_uac m,
  binop_uses_uac op = true -> uac_btype t1 t2 = Some t_uac ->
  (Cop.sem_cast v1 (to_ctype t1) (to_ctype t_uac) m = None \/ Cop.sem_cast v2 (to_ctype t2) (to_ctype t_uac) m = None) ->
  Cop.sem_binary_operation cenv (to_clight_binop op) v1 (to_ctype t1) v2 (to_ctype t2) m = None.
Proof.
  intros cenv op v1 v2 t1 t2 t_uac m Hop Huac [Hnone | Hnone]; destruct (uac_btype_sound _ _ _ Huac) as [_ [Hbt [_ [_ [Ha1 [_ [_ [Hs1 [_ [_ [Hc1 _]]]]]]]]]]];
    destruct op; simpl in Hop; try discriminate; simpl;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod, Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp, Cop.sem_binarith;
    try rewrite Ha1; try rewrite Hs1; try rewrite Hc1; rewrite Hbt, Hnone; try (destruct (Cop.sem_cast v1 _ _ _)); reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Shared Clight.expr semantic preservation lemmas (Clight & CIL)         *)
(* ========================================================================= *)

Definition expr_eval_equiv (ge : Clight.genv) (eenv : Clight.env)
  (le : Clight.temp_env) (m : mem) (e1 e2 : Clight.expr) : Prop :=
  (forall v, Clight.eval_expr ge eenv le m e1 v <-> Clight.eval_expr ge eenv le m e2 v) /\
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m e1 loc ofs bf <->
                      Clight.eval_lvalue ge eenv le m e2 loc ofs bf).

Lemma eval_lvalue_not_rvalue : forall ge eenv le m e loc ofs bf,
  (match e with
   | Clight.Econst_int _ _ | Clight.Econst_long _ _ | Clight.Econst_float _ _
   | Clight.Econst_single _ _ | Clight.Eunop _ _ _ | Clight.Ebinop _ _ _ _ | Clight.Ecast _ _ => True
   | _ => False
   end) ->
  ~ Clight.eval_lvalue ge eenv le m e loc ofs bf.
Proof.
  intros ge eenv le m e loc ofs bf Hk Hlv; destruct e; try contradiction; inv Hlv.
Qed.

Lemma eval_null_cast_retarget : forall ge eenv le m z pt1 pt2 v,
  (exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
  (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr)) ->
  Clight.eval_expr ge eenv le m (Clight.Ecast z (Tpointer pt1 noattr)) v <->
  Clight.eval_expr ge eenv le m (Clight.Ecast z (Tpointer pt2 noattr)) v.
Proof.
  intros ge eenv le m z pt1 pt2 v [[sz [sg ->]] | [sg ->]];
    split; intro H; inv H;
    try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end;
    eapply Clight.eval_Ecast; eassumption.
Qed.

Ltac inv_eval H :=
  inv H; try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

Lemma eval_null_double_cast : forall ge eenv le m z pt v,
  (exists sz sg, z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
  (exists sg, z = Clight.Econst_long Int64.zero (Tlong sg noattr)) ->
  Clight.eval_expr ge eenv le m
    (Clight.Ecast (Clight.Ecast z (Tpointer Tvoid noattr)) (Tpointer pt noattr)) v <->
  Clight.eval_expr ge eenv le m (Clight.Ecast z (Tpointer pt noattr)) v.
Proof.
  intros ge eenv le m z pt v [[sz [sg ->]] | [sg ->]]; split; intro H;
    repeat match goal with
    | H' : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) _ |- _ => inv_eval H'
    | H' : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) _ |- _ => inv_eval H'
    | H' : Clight.eval_expr _ _ _ _ (Clight.Econst_long _ _) _ |- _ => inv_eval H'
    | H' : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        simpl in H'; unfold Cop.sem_cast in H'; simpl in H';
        change Archi.ptr64 with true in H'; simpl in H'; inv H'
    end;
    (eapply Clight.eval_Ecast;
      [ first [ apply Clight.eval_Econst_int | apply Clight.eval_Econst_long
              | (eapply Clight.eval_Ecast;
                 [ first [apply Clight.eval_Econst_int | apply Clight.eval_Econst_long]
                 | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ]) ]
      | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity ]).
Qed.

Lemma eval_uac_cast_lhs_clight_expr : forall ge eenv le m op a_in b t_a t_uac ty v,
  binop_uses_uac op = true ->
  Clight.typeof a_in = to_ctype t_a ->
  forall t_b, Clight.typeof b = to_ctype t_b ->
  uac_btype t_a t_b = Some t_uac ->
  Clight.eval_expr ge eenv le m
    (Clight.Ebinop (to_clight_binop op) (Clight.Ecast a_in (to_ctype t_uac)) b ty) v <->
  Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a_in b ty) v.
Proof.
  intros ge eenv le m op a_in b t_a t_uac ty v Hop Hta t_b Htb Huac; split; intro H; inv_eval H.
  - match goal with
    | Ha : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v1,
      Hb : Clight.eval_expr _ _ _ _ b ?v2,
      Hsem : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v |- _ =>
        inv_eval Ha;
        match goal with
        | Hin : Clight.eval_expr _ _ _ _ a_in ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v1 |- _ =>
            rewrite Hta in Hc; rewrite Htb in Hsem; simpl in Hsem;
            eapply Clight.eval_Ebinop; [exact Hin | exact Hb |];
            rewrite Hta, Htb, <- (sem_binop_uac_cast_lhs _ op v0 v1 v2 t_a t_b t_uac m Hop Huac Hc); exact Hsem
        end
    end.
  - match goal with
    | Ha : Clight.eval_expr _ _ _ _ a_in ?v1,
      Hb : Clight.eval_expr _ _ _ _ b ?v2,
      Hsem : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v |- _ =>
        rewrite Hta, Htb in Hsem;
        destruct (Cop.sem_cast v1 (to_ctype t_a) (to_ctype t_uac) m) as [v1'|] eqn:Hcast;
        [ eapply Clight.eval_Ebinop; [eapply Clight.eval_Ecast; [exact Ha | rewrite Hta; exact Hcast] | exact Hb |];
          simpl; rewrite Htb, (sem_binop_uac_cast_lhs _ op v1 v1' v2 t_a t_b t_uac m Hop Huac Hcast); exact Hsem
        | rewrite (sem_binop_uac_cast_none _ op v1 v2 t_a t_b t_uac m Hop Huac (or_introl Hcast)) in Hsem; discriminate ]
    end.
Qed.

Lemma eval_uac_cast_rhs_clight_expr : forall ge eenv le m op a b_in t_a t_b t_uac ty v,
  binop_uses_uac op = true ->
  Clight.typeof a = to_ctype t_a -> Clight.typeof b_in = to_ctype t_b ->
  uac_btype t_a t_b = Some t_uac ->
  Clight.eval_expr ge eenv le m
    (Clight.Ebinop (to_clight_binop op) a (Clight.Ecast b_in (to_ctype t_uac)) ty) v <->
  Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a b_in ty) v.
Proof.
  intros ge eenv le m op a b_in t_a t_b t_uac ty v Hop Hta Htb Huac; split; intro H; inv_eval H.
  - match goal with
    | Ha : Clight.eval_expr _ _ _ _ a ?v1,
      Hb : Clight.eval_expr _ _ _ _ (Clight.Ecast _ _) ?v2,
      Hsem : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v |- _ =>
        inv_eval Hb;
        match goal with
        | Hin : Clight.eval_expr _ _ _ _ b_in ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some ?v2 |- _ =>
            rewrite Htb in Hc; rewrite Hta in Hsem; simpl in Hsem;
            eapply Clight.eval_Ebinop; [exact Ha | exact Hin |];
            rewrite Hta, Htb, <- (sem_binop_uac_cast_rhs _ op v1 v0 v2 t_a t_b t_uac m Hop Huac Hc); exact Hsem
        end
    end.
  - match goal with
    | Ha : Clight.eval_expr _ _ _ _ a ?v1,
      Hb : Clight.eval_expr _ _ _ _ b_in ?v2,
      Hsem : Cop.sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some v |- _ =>
        rewrite Hta, Htb in Hsem;
        destruct (Cop.sem_cast v2 (to_ctype t_b) (to_ctype t_uac) m) as [v2'|] eqn:Hcast;
        [ eapply Clight.eval_Ebinop; [exact Ha | eapply Clight.eval_Ecast; [exact Hb | rewrite Htb; exact Hcast] |];
          simpl; rewrite Hta, (sem_binop_uac_cast_rhs _ op v1 v2 v2' t_a t_b t_uac m Hop Huac Hcast); exact Hsem
        | rewrite (sem_binop_uac_cast_none _ op v1 v2 t_a t_b t_uac m Hop Huac (or_intror Hcast)) in Hsem; discriminate ]
    end.
Qed.

Lemma eval_strip_cast_scalar_expr : forall ge eenv le m inner dst_ty v,
  is_nonvol_scalar_btype dst_ty = true ->
  (exists v1, Clight.eval_expr ge eenv le m (Clight.Ecast inner (to_ctype dst_ty)) v1 /\
              Cop.sem_cast v1 (to_ctype dst_ty) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m inner v1 /\
              Cop.sem_cast v1 (Clight.typeof inner) (to_ctype dst_ty) m = Some v).
Proof.
  intros ge eenv le m inner dst_ty v Hsc; split; intros [v1 [Hev Hcast]].
  - inv_eval Hev.
    match goal with
    | Hin : Clight.eval_expr _ _ _ _ inner ?v0, Hc : Cop.sem_cast ?v0 _ _ _ = Some v1 |- _ =>
        pose proof (sem_cast_idempotent_scalar v0 v1 _ dst_ty m Hsc Hc) as Hid;
        rewrite Hid in Hcast; inv Hcast; exists v0; split; assumption
    end.
  - exists v; split; [eapply Clight.eval_Ecast; eassumption | eapply sem_cast_idempotent_scalar; eassumption].
Qed.

Lemma norm_expr_clight_typeof : forall e, clight_typeof (norm_expr_clight e) = clight_typeof e.
Proof.
  induction e; simpl; try reflexivity;
    unfold norm_unop_clight, norm_binop_clight, norm_cast_clight;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma norm_expr_cil_typeof : forall e, cil_typeof (norm_expr_cil e) = cil_typeof e.
Proof.
  induction e; simpl; try reflexivity;
    unfold norm_unop_cil, norm_binop_cil, norm_cast_cil;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

Lemma norm_lval_cil_to_expr : forall lv,
  cil_lval_to_expr (norm_lval_cil lv) = norm_expr_cil (cil_lval_to_expr lv).
Proof.
  induction lv; simpl; try reflexivity; f_equal; exact IHlv.
Qed.

Lemma eval_unop_clight_step : forall ge eenv le m op a ty v,
  Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op a ty)) v <->
  Clight.eval_expr ge eenv le m (to_clight_expr (norm_unop_clight op a ty)) v.
Proof.
  intros ge eenv le m op a ty v; unfold norm_unop_clight.
  destruct op; try tauto;
    destruct a as [v0 ty0 | v0 ty0 | bits ty0 | bits ty0 | | | | | | | | | |]; try tauto.
  - destruct ty0 as [| sz sg [] | | | | | | |]; destruct ty as [| sz' sg' [] | | | | | | |];
      try destruct sz; try destruct sg; try destruct sz'; try destruct sg'; try tauto;
      match goal with |- context [if ?b then _ else _] => destruct b; try tauto end.
    all: try (split; intro H; inv_eval H;
      [ match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
          inv_eval He; simpl in Hs; unfold Cop.sem_neg in Hs; simpl in Hs; inv Hs; rewrite Int.neg_repr; apply Clight.eval_Econst_int end
      | eapply Clight.eval_Eunop; [apply Clight.eval_Econst_int|]; simpl; unfold Cop.sem_neg; simpl; rewrite Int.neg_repr; reflexivity ]).
    assert (Hmod : Int.neg (Int.repr v0) = Int.repr (Z.modulo (-v0) 4294967296))
      by (rewrite Int.neg_repr; apply Int.eqm_samerepr; change 4294967296 with Int.modulus; apply Zbits.eqmod_mod; apply Int.modulus_pos).
    split; intro H; inv_eval H;
      [ match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
          inv_eval He; simpl in Hs; unfold Cop.sem_neg in Hs; simpl in Hs; inv Hs; rewrite Hmod; apply Clight.eval_Econst_int end
      | eapply Clight.eval_Eunop; [apply Clight.eval_Econst_int|]; simpl; unfold Cop.sem_neg; simpl; rewrite Hmod; reflexivity ].
  - destruct ty0 as [| | sg0 [] | | | | | |]; destruct ty as [| | sg1 [] | | | | | |];
      try destruct sg0; try destruct sg1; try tauto.
    + destruct (Z.leb (-9223372036854775807) v0 && Z.leb v0 9223372036854775808); [|tauto].
      split; intro H; inv_eval H;
        [ match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
            inv_eval He; simpl in Hs; unfold Cop.sem_neg in Hs; simpl in Hs; inv Hs; rewrite Int64.neg_repr; apply Clight.eval_Econst_long end
        | eapply Clight.eval_Eunop; [apply Clight.eval_Econst_long|]; simpl; unfold Cop.sem_neg; simpl; rewrite Int64.neg_repr; reflexivity ].
    + destruct (Z.leb 0 v0 && Z.ltb v0 18446744073709551616); [|tauto].
      assert (Hmod : Int64.neg (Int64.repr v0) = Int64.repr (Z.modulo (-v0) 18446744073709551616))
        by (rewrite Int64.neg_repr; apply Int64.eqm_samerepr; change 18446744073709551616 with Int64.modulus; apply Zbits.eqmod_mod; apply Int64.modulus_pos).
      split; intro H; inv_eval H;
        [ match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
            inv_eval He; simpl in Hs; unfold Cop.sem_neg in Hs; simpl in Hs; inv Hs; rewrite Hmod; apply Clight.eval_Econst_long end
        | eapply Clight.eval_Eunop; [apply Clight.eval_Econst_long|]; simpl; unfold Cop.sem_neg; simpl; rewrite Hmod; reflexivity ].
  - destruct ty0 as [| | | [] [] | | | | |]; destruct ty as [| | | [] [] | | | | |]; try tauto.
    destruct (Z.leb 0 bits && Z.ltb bits 4294967296) eqn:Hr; [|tauto].
    apply andb_true_iff in Hr; destruct Hr as [Hl Hh]; apply Z.leb_le in Hl; apply Z.ltb_lt in Hh.
    split; intro H; inv_eval H;
      [ match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
          inv_eval He; simpl in Hs; unfold Cop.sem_neg in Hs; simpl in Hs; inv Hs; rewrite float32_neg_of_bits_xor by lia; apply Clight.eval_Econst_single end
      | eapply Clight.eval_Eunop; [apply Clight.eval_Econst_single|]; simpl; unfold Cop.sem_neg; simpl; rewrite float32_neg_of_bits_xor by lia; reflexivity ].
  - destruct ty0 as [| | | [] [] | | | | |]; destruct ty as [| | | [] [] | | | | |]; try tauto.
    destruct (Z.leb 0 bits && Z.ltb bits 18446744073709551616) eqn:Hr; [|tauto].
    apply andb_true_iff in Hr; destruct Hr as [Hl Hh]; apply Z.leb_le in Hl; apply Z.ltb_lt in Hh.
    split; intro H; inv_eval H;
      [ match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
          inv_eval He; simpl in Hs; unfold Cop.sem_neg in Hs; simpl in Hs; inv Hs; rewrite float_neg_of_bits_xor by lia; apply Clight.eval_Econst_float end
      | eapply Clight.eval_Eunop; [apply Clight.eval_Econst_float|]; simpl; unfold Cop.sem_neg; simpl; rewrite float_neg_of_bits_xor by lia; reflexivity ].
Qed.

Lemma is_void_ptr_null_clight_inv : forall a z,
  is_void_ptr_null_clight a = Some z ->
  a = KECast z (BTpointer BTvoid false) /\
  ((exists sz sg, to_clight_expr z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
   (exists sg, to_clight_expr z = Clight.Econst_long Int64.zero (Tlong sg noattr))).
Proof.
  intros a z H; unfold is_void_ptr_null_clight in H.
  destruct a; try discriminate; destruct ty as [| | | | [] [] | | | |]; try discriminate.
  destruct (is_null_zero_clight a) eqn:Ez; [|discriminate]; inv H; split; [reflexivity|].
  destruct z; simpl in Ez; try discriminate;
    [destruct ty as [| sz sg [] | | | | | | |]; try discriminate; apply Z.eqb_eq in Ez; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity
    | destruct ty as [| | sg [] | | | | | |]; try discriminate; apply Z.eqb_eq in Ez; subst v; right; exists (to_signedness sg); reflexivity].
Qed.

Lemma is_void_ptr_null_cil_inv : forall a z,
  is_void_ptr_null_cil a = Some z ->
  a = CECast z (BTpointer BTvoid false) /\
  ((exists sz sg, cil_to_clight_expr z = Clight.Econst_int Int.zero (Tint sz sg noattr)) \/
   (exists sg, cil_to_clight_expr z = Clight.Econst_long Int64.zero (Tlong sg noattr))).
Proof.
  intros a z H; unfold is_void_ptr_null_cil in H.
  destruct a; try discriminate; destruct ty as [| | | | [] [] | | | |]; try discriminate.
  destruct (is_null_zero_cil a) eqn:Ez; [|discriminate]; inv H; split; [reflexivity|].
  destruct z; simpl in Ez; try discriminate;
    [destruct ty as [| sz sg [] | | | | | | |]; try discriminate; apply Z.eqb_eq in Ez; subst v; left; exists (to_intsize sz), (to_signedness sg); reflexivity
    | destruct ty as [| | sg [] | | | | | |]; try discriminate; apply Z.eqb_eq in Ez; subst v; right; exists (to_signedness sg); reflexivity].
Qed.

Lemma eval_cast_const_equiv : forall ge eenv le m a dst_ty c v0 v v',
  (forall v1, Clight.eval_expr ge eenv le m a v1 <-> v1 = v0) -> (forall v1, Clight.eval_expr ge eenv le m c v1 <-> v1 = v) ->
  Cop.sem_cast v0 (Clight.typeof a) dst_ty m = Some v ->
  Clight.eval_expr ge eenv le m (Clight.Ecast a dst_ty) v' <-> Clight.eval_expr ge eenv le m c v'.
Proof.
  intros ge eenv le m a dst_ty c v0 v v' Ha Hc Hcast; split; intro H;
    [inv_eval H; match goal with He : Clight.eval_expr _ _ _ _ a _, Hs : Cop.sem_cast _ (Clight.typeof a) dst_ty m = Some _ |- _ =>
      apply Ha in He; subst; rewrite Hcast in Hs; inv Hs; apply Hc; reflexivity end
    | apply Hc in H; subst; eapply Clight.eval_Ecast; [apply Ha; reflexivity | exact Hcast]].
Qed.

Lemma eval_cast_clight_step : forall ge eenv le m a dst_ty v,
  Clight.eval_expr ge eenv le m (to_clight_expr (KECast a dst_ty)) v <->
  Clight.eval_expr ge eenv le m (to_clight_expr (norm_cast_clight a dst_ty)) v.
Proof.
  intros ge eenv le m a dst_ty v; unfold norm_cast_clight; destruct dst_ty as [| sz2 sg2 [] | sg2 [] | [] [] | pt [] | | | |]; try tauto.
  - destruct a; try tauto.
    + destruct ty as [| sz1 sg1 [] | | | | | | |]; try tauto; destruct (z_in_int_btype v0 (BTint sz1 sg1 false) && z_in_int_btype v0 (BTint sz2 sg2 false)) eqn:Hr; [|tauto]; apply andb_true_iff in Hr; destruct Hr as [H1 H2].
      eapply eval_cast_const_equiv; [intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_int] | intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_int] |];
        unfold Cop.sem_cast; destruct sz2; simpl; try (change Archi.ptr64 with true; simpl);
        [pose proof (z_in_int_btype_int_cast v0 sz1 sg1 BI8 sg2 H1 H2) as Hk; simpl in Hk; rewrite Hk; reflexivity
        | pose proof (z_in_int_btype_int_cast v0 sz1 sg1 BI16 sg2 H1 H2) as Hk; simpl in Hk; rewrite Hk; reflexivity
        | reflexivity | destruct sg2; simpl in H2; [discriminate|]; apply orb_true_iff in H2; destruct H2 as [E0|E0]; apply Z.eqb_eq in E0; subst v0; reflexivity].
    + destruct ty as [| | sg1 [] | | | | | |]; try tauto; destruct (z_in_int_btype v0 (BTlong sg1 false) && z_in_int_btype v0 (BTint sz2 sg2 false)) eqn:Hr; [|tauto]; apply andb_true_iff in Hr; destruct Hr as [H1 H2].
      eapply eval_cast_const_equiv; [intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_long] | intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_int] |];
        unfold Cop.sem_cast; destruct sz2; simpl;
        [destruct (intsize_eq I8 IBool); [discriminate|]; pose proof (z_in_int_btype_long_to_int v0 sg1 BI8 sg2 H1 H2) as Hk; destruct sg2; simpl in *; rewrite Hk; reflexivity
        | destruct (intsize_eq I16 IBool); [discriminate|]; pose proof (z_in_int_btype_long_to_int v0 sg1 BI16 sg2 H1 H2) as Hk; destruct sg2; simpl in *; rewrite Hk; reflexivity
        | destruct (intsize_eq I32 IBool); [discriminate|]; pose proof (z_in_int_btype_long_to_int v0 sg1 BI32 sg2 H1 H2) as Hk; destruct sg2; simpl in *; rewrite Hk; reflexivity
        | destruct (intsize_eq IBool IBool); [|congruence]; destruct sg2; simpl in H2; [discriminate|]; apply orb_true_iff in H2; destruct H2 as [E0|E0]; apply Z.eqb_eq in E0; subst v0; reflexivity].
  - destruct a; try tauto.
    + destruct ty as [| sz1 sg1 [] | | | | | | |]; try tauto; destruct (z_in_int_btype v0 (BTint sz1 sg1 false) && z_in_int_btype v0 (BTlong sg2 false)) eqn:Hr; [|tauto]; apply andb_true_iff in Hr; destruct Hr as [H1 H2].
      eapply eval_cast_const_equiv; [intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_int] | intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_long] | unfold Cop.sem_cast; simpl; rewrite (z_in_int_btype_to_long v0 sz1 sg1 H1); reflexivity].
    + destruct ty as [| | sg1 [] | | | | | |]; try tauto; destruct (z_in_int_btype v0 (BTlong sg1 false) && z_in_int_btype v0 (BTlong sg2 false)) eqn:Hr; [|tauto]; apply andb_true_iff in Hr; destruct Hr as [H1 H2].
      eapply eval_cast_const_equiv; [intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_long] | intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_long] | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity].
  - destruct a; try tauto; destruct ty as [| sz1 sg1 [] | | | | | | |]; try tauto; destruct (z_in_int_btype v0 (BTint sz1 sg1 false) && Z.ltb (Z.abs v0) 16777216) eqn:Hr; [|tauto]; apply andb_true_iff in Hr; destruct Hr as [H1 H2]; apply Z.ltb_lt in H2.
    eapply eval_cast_const_equiv; [intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_int] | intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_single] | unfold Cop.sem_cast; simpl; rewrite (z_in_int_btype_cast_int_single v0 sz1 sg1 H1 H2); reflexivity].
  - destruct a; try tauto; destruct ty as [| sz1 sg1 [] | | | | | | |]; try tauto; destruct (z_in_int_btype v0 (BTint sz1 sg1 false)) eqn:H1; [|tauto].
    eapply eval_cast_const_equiv; [intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_int] | intro; split; intro H; [inv_eval H; reflexivity | subst; apply Clight.eval_Econst_float] | unfold Cop.sem_cast; simpl; rewrite (z_in_int_btype_cast_int_float v0 sz1 sg1 H1); reflexivity].
  - destruct (negb (btype_volatile pt)); [|tauto]; destruct (is_void_ptr_null_clight a) as [z|] eqn:Ezn; [|tauto]; destruct (is_void_ptr_null_clight_inv _ _ Ezn) as [-> Hz]; apply eval_null_double_cast; exact Hz.
Qed.

Lemma retarget_null_clight_spec : forall ge eenv le m dst_ty a,
  (forall v, Clight.eval_expr ge eenv le m (to_clight_expr a) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (retarget_null_clight dst_ty a)) v) /\
  (clight_typeof a = clight_typeof (retarget_null_clight dst_ty a) \/ (clight_typeof a = BTpointer BTvoid false /\ exists p, clight_typeof (retarget_null_clight dst_ty a) = BTpointer p false)).
Proof.
  intros ge eenv le m dst_ty a; unfold retarget_null_clight; destruct dst_ty as [| | | | pt [] | | | |]; try (split; [intro; tauto | left; reflexivity]).
  destruct (negb (btype_volatile pt)); [|split; [intro; tauto | left; reflexivity]]; destruct (is_void_ptr_null_clight a) as [z|] eqn:Ezn; [|split; [intro; tauto | left; reflexivity]].
  destruct (is_void_ptr_null_clight_inv _ _ Ezn) as [-> Hz]; split; [intro v; apply eval_null_cast_retarget; exact Hz | right; split; [reflexivity | exists pt; reflexivity]].
Qed.

Lemma eval_binop_retarget_eq : forall ge eenv le m op a b a1 b1 ta tb ta1 tb1 ty v,
  (op = BEq \/ op = BNe) -> Clight.typeof a = to_ctype ta -> Clight.typeof b = to_ctype tb -> Clight.typeof a1 = to_ctype ta1 -> Clight.typeof b1 = to_ctype tb1 ->
  (forall v1, Clight.eval_expr ge eenv le m a v1 <-> Clight.eval_expr ge eenv le m a1 v1) -> (forall v2, Clight.eval_expr ge eenv le m b v2 <-> Clight.eval_expr ge eenv le m b1 v2) ->
  (ta = ta1 \/ (ta = BTpointer BTvoid false /\ exists p, ta1 = BTpointer p false)) -> (tb = tb1 \/ (tb = BTpointer BTvoid false /\ exists p, tb1 = BTpointer p false)) ->
  Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a b ty) v <-> Clight.eval_expr ge eenv le m (Clight.Ebinop (to_clight_binop op) a1 b1 ty) v.
Proof.
  intros ge eenv le m op a b a1 b1 ta tb ta1 tb1 ty v Hop Hta Htb Hta1 Htb1 Ha Hb Haty Hbty.
  assert (Hsem : forall v1 v2, Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v1 (to_ctype ta) v2 (to_ctype tb) m = Cop.sem_binary_operation (Clight.genv_cenv ge) (to_clight_binop op) v1 (to_ctype ta1) v2 (to_ctype tb1) m)
    by (intros v1 v2; destruct Hop as [-> | ->]; simpl; unfold Cop.sem_cmp, Cop.classify_cmp; destruct Haty as [-> | [-> [pa ->]]]; destruct Hbty as [-> | [-> [pb ->]]]; try reflexivity; try (simpl; destruct (Ctypes.typeconv (to_ctype ta1)); reflexivity); simpl; destruct (Ctypes.typeconv (to_ctype tb1)); reflexivity).
  split; intro H; inv_eval H; match goal with He1 : Clight.eval_expr _ _ _ _ _ _, He2 : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    eapply Clight.eval_Ebinop; [apply Ha; exact He1 | apply Hb; exact He2 | try (rewrite Hta, Htb in Hs; rewrite Hta1, Htb1, <- Hsem; exact Hs); rewrite Hta1, Htb1 in Hs; rewrite Hta, Htb, Hsem; exact Hs] end.
Qed.

Lemma eval_cong_deref : forall ge eenv le m e1 e2 ty,
  (forall v, Clight.eval_expr ge eenv le m e1 v <-> Clight.eval_expr ge eenv le m e2 v) -> expr_eval_equiv ge eenv le m (Clight.Ederef e1 ty) (Clight.Ederef e2 ty).
Proof.
  intros ge eenv le m e1 e2 ty Hev; assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (Clight.Ederef e1 ty) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (Clight.Ederef e2 ty) loc ofs bf) by (intros; split; intro H; inv H; constructor; apply Hev; assumption).
  split; [intro v; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv].
Qed.

Lemma eval_cong_addrof : forall ge eenv le m e1 e2 ty,
  (forall loc ofs bf, Clight.eval_lvalue ge eenv le m e1 loc ofs bf <-> Clight.eval_lvalue ge eenv le m e2 loc ofs bf) -> expr_eval_equiv ge eenv le m (Clight.Eaddrof e1 ty) (Clight.Eaddrof e2 ty).
Proof. intros ge eenv le m e1 e2 ty Hlv; split; [intro v; split; intro H; (inv H; [apply Clight.eval_Eaddrof; apply Hlv; assumption | match goal with Hx : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end]) | intros; split; intro H; inv H]. Qed.

Lemma eval_cong_unop : forall ge eenv le m op e1 e2 ty v,
  Clight.typeof e1 = Clight.typeof e2 -> (forall v1, Clight.eval_expr ge eenv le m e1 v1 <-> Clight.eval_expr ge eenv le m e2 v1) ->
  Clight.eval_expr ge eenv le m (Clight.Eunop op e1 ty) v <-> Clight.eval_expr ge eenv le m (Clight.Eunop op e2 ty) v.
Proof. intros ge eenv le m op e1 e2 ty v Hty Hev; split; intro H; inv_eval H; match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ => eapply Clight.eval_Eunop; [apply Hev; exact He | rewrite ?Hty in *; exact Hs] end. Qed.

Lemma eval_cong_binop : forall ge eenv le m op a1 b1 a2 b2 ty v,
  Clight.typeof a1 = Clight.typeof a2 -> Clight.typeof b1 = Clight.typeof b2 ->
  (forall v1, Clight.eval_expr ge eenv le m a1 v1 <-> Clight.eval_expr ge eenv le m a2 v1) -> (forall v2, Clight.eval_expr ge eenv le m b1 v2 <-> Clight.eval_expr ge eenv le m b2 v2) ->
  Clight.eval_expr ge eenv le m (Clight.Ebinop op a1 b1 ty) v <-> Clight.eval_expr ge eenv le m (Clight.Ebinop op a2 b2 ty) v.
Proof. intros ge eenv le m op a1 b1 a2 b2 ty v Hta Htb Ha Hb; split; intro H; inv_eval H; match goal with He1 : Clight.eval_expr _ _ _ _ _ _, He2 : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => eapply Clight.eval_Ebinop; [apply Ha; exact He1 | apply Hb; exact He2 | rewrite ?Hta, ?Htb in *; exact Hs] end. Qed.

Lemma eval_cong_cast : forall ge eenv le m e1 e2 ty v,
  Clight.typeof e1 = Clight.typeof e2 -> (forall v1, Clight.eval_expr ge eenv le m e1 v1 <-> Clight.eval_expr ge eenv le m e2 v1) ->
  Clight.eval_expr ge eenv le m (Clight.Ecast e1 ty) v <-> Clight.eval_expr ge eenv le m (Clight.Ecast e2 ty) v.
Proof. intros ge eenv le m e1 e2 ty v Hty Hev; split; intro H; inv_eval H; match goal with He : Clight.eval_expr _ _ _ _ _ _, Hs : Cop.sem_cast _ _ _ _ = Some _ |- _ => eapply Clight.eval_Ecast; [apply Hev; exact He | rewrite ?Hty in *; exact Hs] end. Qed.

Lemma eval_cong_field : forall ge eenv le m e1 e2 fid ty,
  Clight.typeof e1 = Clight.typeof e2 -> (forall v, Clight.eval_expr ge eenv le m e1 v <-> Clight.eval_expr ge eenv le m e2 v) ->
  expr_eval_equiv ge eenv le m (Clight.Efield e1 fid ty) (Clight.Efield e2 fid ty).
Proof.
  intros ge eenv le m e1 e2 fid ty Hty Hev; assert (Hlv : forall loc ofs bf, Clight.eval_lvalue ge eenv le m (Clight.Efield e1 fid ty) loc ofs bf <-> Clight.eval_lvalue ge eenv le m (Clight.Efield e2 fid ty) loc ofs bf)
    by (intros; split; intro H; inv H; [eapply Clight.eval_Efield_struct | eapply Clight.eval_Efield_union | eapply Clight.eval_Efield_struct | eapply Clight.eval_Efield_union]; try (apply Hev; eassumption); rewrite ?Hty in *; eassumption).
  split; [intro v; split; intro H; inv H; (eapply Clight.eval_Elvalue; [apply Hlv; eassumption | eassumption]) | exact Hlv].
Qed.

Theorem norm_expr_clight_sound : forall ge eenv le m e,
  expr_eval_equiv ge eenv le m (to_clight_expr e) (to_clight_expr (norm_expr_clight e)).
Proof.
  intros ge eenv le m e; induction e; simpl; try (split; intros; tauto).
  - apply eval_cong_deref; apply IHe.
  - apply eval_cong_addrof; apply IHe.
  - destruct IHe as [Hev _]; split;
      [intro v; transitivity (Clight.eval_expr ge eenv le m (to_clight_expr (KEUnop op (norm_expr_clight e) ty)) v); [apply eval_cong_unop; [rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity | exact Hev] | apply eval_unop_clight_step]
      | intros loc ofs bf; split; intro H; [inv H|]; exfalso; eapply eval_lvalue_not_rvalue; [|exact H]; unfold norm_unop_clight; repeat match goal with |- match to_clight_expr (match ?x with _ => _ end) with _ => _ end => destruct x end; exact I].
  - destruct IHe1 as [Hev1 _]; destruct IHe2 as [Hev2 _]; split; [|intros loc ofs bf; split; intro H; [inv H|]; unfold norm_binop_clight in H; destruct (binop_uses_uac op); inv H].
    intro v; transitivity (Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op (norm_expr_clight e1) (norm_expr_clight e2) ty)) v);
      [apply eval_cong_binop; try (rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity); assumption|].
    unfold norm_binop_clight; set (e1' := norm_expr_clight e1); set (e2' := norm_expr_clight e2).
    set (a1 := match op with BEq | BNe => match ptr_target_of_btype (clight_typeof e2') with Some pt => retarget_null_clight pt e1' | None => e1' end | _ => e1' end).
    set (b1 := match op with BEq | BNe => match ptr_target_of_btype (clight_typeof a1) with Some pt => retarget_null_clight pt e2' | None => e2' end | _ => e2' end).
    assert (Hrt : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op e1' e2' ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op a1 b1 ty)) v).
    { destruct op; try tauto; (apply (eval_binop_retarget_eq ge eenv le m _ (to_clight_expr e1') (to_clight_expr e2') (to_clight_expr a1) (to_clight_expr b1) (clight_typeof e1') (clight_typeof e2') (clight_typeof a1) (clight_typeof b1));
        try (left; reflexivity); try (right; reflexivity); try apply to_clight_expr_typeof;
        [intro; unfold a1; destruct (ptr_target_of_btype (clight_typeof e2')); [apply (proj1 (retarget_null_clight_spec _ _ _ _ _ _)) | tauto]
        | intro; unfold b1; destruct (ptr_target_of_btype (clight_typeof a1)); [apply (proj1 (retarget_null_clight_spec _ _ _ _ _ _)) | tauto]
        | unfold a1; destruct (ptr_target_of_btype (clight_typeof e2')); [apply (proj2 (retarget_null_clight_spec ge eenv le m _ _)) | left; reflexivity]
        | unfold b1; destruct (ptr_target_of_btype (clight_typeof a1)); [apply (proj2 (retarget_null_clight_spec ge eenv le m _ _)) | left; reflexivity]]). }
    rewrite Hrt; destruct (binop_uses_uac op) eqn:Hop; [|tauto]; set (a2 := strip_uac_lhs_clight a1 b1).
    assert (Hl : Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op a1 b1 ty)) v <-> Clight.eval_expr ge eenv le m (to_clight_expr (KEBinop op a2 b1 ty)) v)
      by (unfold a2, strip_uac_lhs_clight; destruct a1; try tauto; destruct (uac_btype (clight_typeof a1) (clight_typeof b1)) as [tu|] eqn:Hu; [|tauto]; destruct (btype_eqb ty0 tu) eqn:Et; [|tauto]; apply btype_eqb_eq in Et; subst ty0; eapply eval_uac_cast_lhs_clight_expr; try apply to_clight_expr_typeof; eassumption).
    rewrite Hl; unfold strip_uac_rhs_clight; destruct b1; try tauto; destruct (uac_btype (clight_typeof a2) (clight_typeof b1)) as [tu|] eqn:Hu; [|tauto]; destruct (btype_eqb ty0 tu) eqn:Et; [|tauto]; apply btype_eqb_eq in Et; subst ty0; eapply eval_uac_cast_rhs_clight_expr; try apply to_clight_expr_typeof; eassumption.
  - destruct IHe as [Hev _]; split;
      [intro v; transitivity (Clight.eval_expr ge eenv le m (to_clight_expr (KECast (norm_expr_clight e) ty)) v); [apply eval_cong_cast; [rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity | exact Hev] | apply eval_cast_clight_step]
      | intros loc ofs bf; split; intro H; [inv H|]; exfalso; eapply eval_lvalue_not_rvalue; [|exact H]; unfold norm_cast_clight; repeat match goal with |- match to_clight_expr (match ?x with _ => _ end) with _ => _ end => destruct x end; exact I].
  - apply eval_cong_field; [rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity | apply IHe].
Qed.

Fixpoint cil_to_clight_bridge_expr (e : cil_expr) : clight_expr :=
  match e with
  | CEConstInt v ty => KEConstInt v ty | CEConstLong v ty => KEConstLong v ty | CEConstFloat32 b ty => KEConstFloat32 b ty | CEConstFloat64 b ty => KEConstFloat64 b ty
  | CEVar id ty => KEVar id ty | CETemp tid ty => KETemp tid ty | CEDeref a ty => KEDeref (cil_to_clight_bridge_expr a) ty | CEAddrof a ty => KEAddrof (cil_to_clight_bridge_expr a) ty
  | CEUnop op a ty => KEUnop op (cil_to_clight_bridge_expr a) ty | CEBinop op a b ty => KEBinop op (cil_to_clight_bridge_expr a) (cil_to_clight_bridge_expr b) ty
  | CECast a ty => KECast (cil_to_clight_bridge_expr a) ty | CEField a fid ty => KEField (cil_to_clight_bridge_expr a) fid ty
  | CESizeof a ty => KESizeof a ty | CEAlignof a ty => KEAlignof a ty | CECond _ _ _ ty | CEBitfield _ _ ty | CESideEffectHazard _ ty => KEConstInt 0 ty
  end.

Lemma cil_to_clight_bridge_embed : forall e, to_clight_expr (cil_to_clight_bridge_expr e) = cil_to_clight_expr e.
Proof. induction e; simpl; try reflexivity; try (rewrite IHe; reflexivity); rewrite IHe1, IHe2; reflexivity. Qed.

Lemma retarget_null_cil_spec : forall ge eenv le m dst_ty a,
  (forall v, Clight.eval_expr ge eenv le m (cil_to_clight_expr a) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (retarget_null_cil dst_ty a)) v) /\
  (cil_typeof a = cil_typeof (retarget_null_cil dst_ty a) \/ (cil_typeof a = BTpointer BTvoid false /\ exists p, cil_typeof (retarget_null_cil dst_ty a) = BTpointer p false)).
Proof.
  intros ge eenv le m dst_ty a; unfold retarget_null_cil; destruct dst_ty as [| | | | pt [] | | | |]; try (split; [intro; tauto | left; reflexivity]).
  destruct (negb (btype_volatile pt)); [|split; [intro; tauto | left; reflexivity]]; destruct (is_void_ptr_null_cil a) as [z|] eqn:Ezn; [|split; [intro; tauto | left; reflexivity]].
  destruct (is_void_ptr_null_cil_inv _ _ Ezn) as [-> Hz]; split; [intro v; apply eval_null_cast_retarget; exact Hz | right; split; [reflexivity | exists pt; reflexivity]].
Qed.

Lemma bridge_norm_unop_const : forall op a ty,
  match a with CEConstInt _ _ | CEConstLong _ _ | CEConstFloat32 _ _ | CEConstFloat64 _ _ => True | _ => False end ->
  cil_to_clight_bridge_expr (norm_unop_cil op a ty) = norm_unop_clight op (cil_to_clight_bridge_expr a) ty.
Proof. intros op a ty Ha; destruct op; try reflexivity; destruct a; try contradiction; unfold norm_unop_cil, norm_unop_clight; destruct ty0 as [| [] [] [] | [] [] | [] [] | | | | |]; try reflexivity; destruct ty as [| [] [] [] | [] [] | [] [] | | | | |]; simpl; try reflexivity; match goal with |- context [if ?b then _ else _] => destruct b; reflexivity end. Qed.

Lemma bridge_norm_cast_const : forall a ty,
  match a with CEConstInt _ _ | CEConstLong _ _ => True | _ => False end -> match ty with BTpointer _ _ => False | _ => True end ->
  cil_to_clight_bridge_expr (norm_cast_cil a ty) = norm_cast_clight (cil_to_clight_bridge_expr a) ty.
Proof. intros a ty Ha Ht; destruct ty as [| sz2 sg2 [] | sg2 [] | [] [] | | | | |]; try contradiction; try reflexivity; destruct a; try contradiction; unfold norm_cast_cil, norm_cast_clight; destruct ty as [| sz1 sg1 [] | sg1 [] | | | | | |]; simpl; try reflexivity; match goal with |- context [if ?b then _ else _] => destruct b; reflexivity end. Qed.

Theorem norm_expr_cil_sound : forall ge eenv le m e,
  expr_eval_equiv ge eenv le m (cil_to_clight_expr e) (cil_to_clight_expr (norm_expr_cil e)).
Proof.
  intros ge eenv le m e; induction e; simpl; try (split; intros; tauto).
  - apply eval_cong_deref; apply IHe.
  - apply eval_cong_addrof; apply IHe.
  - destruct IHe as [Hev _]; split;
      [intro v; transitivity (Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEUnop op (norm_expr_cil e) ty)) v);
        [apply eval_cong_unop; [rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity | exact Hev]
        | destruct op; try tauto; destruct (norm_expr_cil e); try tauto; rewrite <- !cil_to_clight_bridge_embed, bridge_norm_unop_const by exact I; apply eval_unop_clight_step]
      | intros loc ofs bf; split; intro H; [inv H|]; exfalso; eapply eval_lvalue_not_rvalue; [|exact H]; unfold norm_unop_cil; repeat match goal with |- match cil_to_clight_expr (match ?x with _ => _ end) with _ => _ end => destruct x end; exact I].
  - destruct IHe1 as [Hev1 _]; destruct IHe2 as [Hev2 _]; split; [|intros loc ofs bf; split; intro H; [inv H|]; unfold norm_binop_cil in H; destruct (binop_uses_uac op); inv H].
    intro v; transitivity (Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op (norm_expr_cil e1) (norm_expr_cil e2) ty)) v);
      [apply eval_cong_binop; try (rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity); assumption|].
    unfold norm_binop_cil; set (e1' := norm_expr_cil e1); set (e2' := norm_expr_cil e2).
    set (a1 := match op with BEq | BNe => match ptr_target_of_btype (cil_typeof e2') with Some pt => retarget_null_cil pt e1' | None => e1' end | _ => e1' end).
    set (b1 := match op with BEq | BNe => match ptr_target_of_btype (cil_typeof a1) with Some pt => retarget_null_cil pt e2' | None => e2' end | _ => e2' end).
    assert (Hrt : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op e1' e2' ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op a1 b1 ty)) v).
    { destruct op; try tauto; (apply (eval_binop_retarget_eq ge eenv le m _ (cil_to_clight_expr e1') (cil_to_clight_expr e2') (cil_to_clight_expr a1) (cil_to_clight_expr b1) (cil_typeof e1') (cil_typeof e2') (cil_typeof a1) (cil_typeof b1));
        try (left; reflexivity); try (right; reflexivity); try apply cil_to_clight_expr_typeof;
        [intro; unfold a1; destruct (ptr_target_of_btype (cil_typeof e2')); [apply (proj1 (retarget_null_cil_spec _ _ _ _ _ _)) | tauto]
        | intro; unfold b1; destruct (ptr_target_of_btype (cil_typeof a1)); [apply (proj1 (retarget_null_cil_spec _ _ _ _ _ _)) | tauto]
        | unfold a1; destruct (ptr_target_of_btype (cil_typeof e2')); [apply (proj2 (retarget_null_cil_spec ge eenv le m _ _)) | left; reflexivity]
        | unfold b1; destruct (ptr_target_of_btype (cil_typeof a1)); [apply (proj2 (retarget_null_cil_spec ge eenv le m _ _)) | left; reflexivity]]). }
    rewrite Hrt; destruct (binop_uses_uac op) eqn:Hop; [|tauto]; set (a2 := strip_uac_lhs_cil a1 b1).
    assert (Hl : Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op a1 b1 ty)) v <-> Clight.eval_expr ge eenv le m (cil_to_clight_expr (CEBinop op a2 b1 ty)) v)
      by (unfold a2, strip_uac_lhs_cil; destruct a1; try tauto; destruct (uac_btype (cil_typeof a1) (cil_typeof b1)) as [tu|] eqn:Hu; [|tauto]; destruct (btype_eqb ty0 tu) eqn:Et; [|tauto]; apply btype_eqb_eq in Et; subst ty0; eapply eval_uac_cast_lhs_clight_expr; try apply cil_to_clight_expr_typeof; eassumption).
    rewrite Hl; unfold strip_uac_rhs_cil; destruct b1; try tauto; destruct (uac_btype (cil_typeof a2) (cil_typeof b1)) as [tu|] eqn:Hu; [|tauto]; destruct (btype_eqb ty0 tu) eqn:Et; [|tauto]; apply btype_eqb_eq in Et; subst ty0; eapply eval_uac_cast_rhs_clight_expr; try apply cil_to_clight_expr_typeof; eassumption.
  - destruct IHe as [Hev _]; split;
      [intro v; transitivity (Clight.eval_expr ge eenv le m (cil_to_clight_expr (CECast (norm_expr_cil e) ty)) v);
        [apply eval_cong_cast; [rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity | exact Hev]
        | set (a := norm_expr_cil e); destruct ty as [| sz2 sg2 [] | sg2 [] | [] [] | pt [] | | | |]; try tauto;
            try (destruct a; try tauto; rewrite <- !cil_to_clight_bridge_embed, bridge_norm_cast_const by exact I; apply eval_cast_clight_step);
            simpl; destruct (negb (btype_volatile pt)); [|tauto]; destruct (is_void_ptr_null_cil a) as [z|] eqn:Ezn; [|tauto]; destruct (is_void_ptr_null_cil_inv _ _ Ezn) as [-> Hz]; apply eval_null_double_cast; exact Hz]
      | intros loc ofs bf; split; intro H; [inv H|]; exfalso; eapply eval_lvalue_not_rvalue; [|exact H]; unfold norm_cast_cil; repeat match goal with |- match cil_to_clight_expr (match ?x with _ => _ end) with _ => _ end => destruct x end; exact I].
  - apply eval_cong_field; [rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity | apply IHe].
Qed.

Lemma strip_implicit_cast_clight_sound : forall ge eenv le m dst_ty a v,
  (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr a) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr a)) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr (strip_implicit_cast_clight dst_ty a)) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr (strip_implicit_cast_clight dst_ty a))) (to_ctype dst_ty) m = Some v).
Proof.
  intros ge eenv le m dst_ty a v; unfold strip_implicit_cast_clight; set (e1 := retarget_null_clight dst_ty a).
  destruct (retarget_null_clight_spec ge eenv le m dst_ty a) as [Hre Hty]; fold e1 in Hre, Hty.
  transitivity (exists v1, Clight.eval_expr ge eenv le m (to_clight_expr e1) v1 /\ Cop.sem_cast v1 (Clight.typeof (to_clight_expr e1)) (to_ctype dst_ty) m = Some v).
  - split; intros [v1 [Hev Hc]]; exists v1; split; try (apply Hre; exact Hev); rewrite !to_clight_expr_typeof in *;
      destruct Hty as [Heq | [Ht0 [p Ht1]]];
      [rewrite <- Heq | rewrite Ht0 in Hc; rewrite Ht1; unfold Cop.sem_cast in *; simpl in *; destruct (to_ctype dst_ty)
      | rewrite Heq | rewrite Ht1 in Hc; rewrite Ht0; unfold Cop.sem_cast in *; simpl in *; destruct (to_ctype dst_ty)]; exact Hc.
  - destruct (is_nonvol_scalar_btype dst_ty) eqn:Hsc; [|tauto]; destruct e1; try tauto; destruct (btype_eqb ty dst_ty && negb (is_int_const_clight e1)) eqn:Ec; [|tauto].
    apply andb_true_iff in Ec; destruct Ec as [Et _]; apply btype_eqb_eq in Et; subst ty; apply eval_strip_cast_scalar_expr; exact Hsc.
Qed.

Lemma strip_implicit_cast_cil_sound : forall ge eenv le m dst_ty a v,
  (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr a) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr a)) (to_ctype dst_ty) m = Some v) <->
  (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr (strip_implicit_cast_cil dst_ty a)) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr (strip_implicit_cast_cil dst_ty a))) (to_ctype dst_ty) m = Some v).
Proof.
  intros ge eenv le m dst_ty a v; unfold strip_implicit_cast_cil; set (e1 := retarget_null_cil dst_ty a).
  destruct (retarget_null_cil_spec ge eenv le m dst_ty a) as [Hre Hty]; fold e1 in Hre, Hty.
  transitivity (exists v1, Clight.eval_expr ge eenv le m (cil_to_clight_expr e1) v1 /\ Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr e1)) (to_ctype dst_ty) m = Some v).
  - split; intros [v1 [Hev Hc]]; exists v1; split; try (apply Hre; exact Hev); rewrite !cil_to_clight_expr_typeof in *;
      destruct Hty as [Heq | [Ht0 [p Ht1]]];
      [rewrite <- Heq | rewrite Ht0 in Hc; rewrite Ht1; unfold Cop.sem_cast in *; simpl in *; destruct (to_ctype dst_ty)
      | rewrite Heq | rewrite Ht1 in Hc; rewrite Ht0; unfold Cop.sem_cast in *; simpl in *; destruct (to_ctype dst_ty)]; exact Hc.
  - destruct (is_nonvol_scalar_btype dst_ty) eqn:Hsc; [|tauto]; destruct e1; try tauto; destruct (btype_eqb ty dst_ty && negb (is_int_const_cil e1)) eqn:Ec; [|tauto].
    apply andb_true_iff in Ec; destruct Ec as [Et _]; apply btype_eqb_eq in Et; subst ty; apply eval_strip_cast_scalar_expr; exact Hsc.
Qed.

(* 6. Statement-level ClightBigstep soundness & bridge_17 preservation *)

Definition outcome_cast_ok (ret_ty : btype) (m : mem) (out : outcome) : Prop :=
  match out with Out_return (Some (v, t)) => exists vres, Cop.sem_cast v t (to_ctype ret_ty) m = Some vres | _ => True end.

Definition outcome_ret_equiv (ret_ty : btype) (m : mem) (out1 out2 : outcome) : Prop :=
  match out1, out2 with
  | Out_normal, Out_normal | Out_continue, Out_continue | Out_break, Out_break | Out_return None, Out_return None => True
  | Out_return (Some (v1, t1)), Out_return (Some (v2, t2)) =>
      forall vres, Cop.sem_cast v1 t1 (to_ctype ret_ty) m = Some vres <-> Cop.sem_cast v2 t2 (to_ctype ret_ty) m = Some vres
  | _, _ => False
  end.

Lemma outcome_ret_equiv_result_value : forall ret_ty m out1 out2 vres, outcome_ret_equiv ret_ty m out1 out2 ->
  (ClightBigstep.outcome_result_value out1 (to_ctype ret_ty) vres m <-> ClightBigstep.outcome_result_value out2 (to_ctype ret_ty) vres m).
Proof. intros ret_ty m [| | | [[v1 t1]|]] [| | | [[v2 t2]|]] vres H; simpl in *; try contradiction; try tauto; unfold ClightBigstep.outcome_result_value; specialize (H vres); tauto. Qed.

Lemma outcome_result_value_cast_ok : forall ret_ty m out vres, ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m -> outcome_cast_ok ret_ty m out.
Proof. intros ret_ty m [| | | [[v t]|]] vres H; simpl in *; try exact I; destruct H as [_ Hc]; exists vres; exact Hc. Qed.

Lemma outcome_ret_equiv_break_or_return : forall ret_ty m out1 out2 out1',
  outcome_ret_equiv ret_ty m out1 out2 -> ClightBigstep.out_break_or_return out1 out1' ->
  exists out2', ClightBigstep.out_break_or_return out2 out2' /\ outcome_ret_equiv ret_ty m out1' out2'.
Proof.
  intros ret_ty m out1 out2 out1' Heq Hbr; inv Hbr; destruct out2 as [| | | [[v2 t2]|]]; simpl in Heq; try contradiction;
    try (exists Out_normal; split; [constructor | exact I]); destruct ov as [[v1 t1]|]; try contradiction;
    [exists (Out_return (Some (v2, t2))); split; [constructor | exact Heq] | exists (Out_return None); split; [constructor | exact I]].
Qed.

Definition stmt_ret_refines (fe : fe_type) (ge : Clight.genv) (e : Clight.env) (ret_ty : btype) (s1 s2 : Clight.statement) : Prop :=
  forall le m t le' m' out1, ClightBigstep.exec_stmt fe ge e le m s1 t le' m' out1 -> outcome_cast_ok ret_ty m' out1 ->
    exists out2, ClightBigstep.exec_stmt fe ge e le m s2 t le' m' out2 /\ outcome_ret_equiv ret_ty m' out1 out2.

Definition stmt_ret_equiv (fe : fe_type) (ge : Clight.genv) (e : Clight.env) (ret_ty : btype) (s1 s2 : Clight.statement) : Prop :=
  stmt_ret_refines fe ge e ret_ty s1 s2 /\ stmt_ret_refines fe ge e ret_ty s2 s1.

Lemma stmt_ret_equiv_refl : forall fe ge e ret_ty s, stmt_ret_equiv fe ge e ret_ty s s.
Proof. intros; split; intros le m t le' m' out H _; exists out; (split; [exact H | destruct out as [| | | [[]|]]; simpl; try exact I; intro; tauto]). Qed.

Lemma stmt_ret_refines_Sassign : forall fe ge e ret_ty l1 r1 l2 r2,
  Clight.typeof l1 = Clight.typeof l2 ->
  (forall le m loc ofs bf, Clight.eval_lvalue ge e le m l1 loc ofs bf -> Clight.eval_lvalue ge e le m l2 loc ofs bf) ->
  (forall le m v, (exists v1, Clight.eval_expr ge e le m r1 v1 /\ Cop.sem_cast v1 (Clight.typeof r1) (Clight.typeof l1) m = Some v) ->
                  (exists v2, Clight.eval_expr ge e le m r2 v2 /\ Cop.sem_cast v2 (Clight.typeof r2) (Clight.typeof l2) m = Some v)) ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sassign l1 r1) (Clight.Sassign l2 r2).
Proof.
  intros fe ge e ret_ty l1 r1 l2 r2 Hty Hlv Hr le m t le' m' out H _; inv H;
  match goal with Hl : Clight.eval_lvalue _ _ _ _ l1 _ _ _, He : Clight.eval_expr _ _ _ _ r1 _, Hc : Cop.sem_cast _ _ _ _ = Some _, Ha : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
    destruct (Hr _ _ _ (ex_intro _ _ (conj He Hc))) as [v2' [Hev2 Hc2]]; exists Out_normal; split; [econstructor; [apply Hlv; exact Hl | exact Hev2 | exact Hc2 | rewrite <- Hty; exact Ha] | exact I] end.
Qed.

Lemma stmt_ret_refines_Sset : forall fe ge e ret_ty id r1 r2,
  (forall le m v, Clight.eval_expr ge e le m r1 v -> Clight.eval_expr ge e le m r2 v) ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sset id r1) (Clight.Sset id r2).
Proof. intros fe ge e ret_ty id r1 r2 Hr le m t le' m' out H _; inv H; exists Out_normal; split; [constructor; apply Hr; assumption | exact I]. Qed.

Lemma stmt_ret_refines_Scall : forall fe ge e ret_ty optid fn1 fn2 al1 al2,
  Clight.typeof fn1 = Clight.typeof fn2 -> (forall le m v, Clight.eval_expr ge e le m fn1 v -> Clight.eval_expr ge e le m fn2 v) ->
  (forall le m tyargs tyres cconv vargs, Cop.classify_fun (Clight.typeof fn1) = Cop.fun_case_f tyargs tyres cconv ->
     Clight.eval_exprlist ge e le m al1 tyargs vargs -> Clight.eval_exprlist ge e le m al2 tyargs vargs) ->
  stmt_ret_refines fe ge e ret_ty (Clight.Scall optid fn1 al1) (Clight.Scall optid fn2 al2).
Proof.
  intros fe ge e ret_ty optid fn1 fn2 al1 al2 Hty Hfn Hal le m t le' m' out H _; inv H;
  match goal with Hcf : Cop.classify_fun _ = _, He : Clight.eval_expr _ _ _ _ fn1 _, Hel : Clight.eval_exprlist _ _ _ _ al1 _ _ |- _ =>
    exists Out_normal; split; [econstructor; [rewrite <- Hty; exact Hcf | apply Hfn; exact He | eapply Hal; eassumption | eassumption | eassumption | eassumption] | exact I] end.
Qed.

Lemma stmt_ret_refines_Sbuiltin : forall fe ge e ret_ty optid ef tys al1 al2,
  (forall le m vargs, Clight.eval_exprlist ge e le m al1 tys vargs -> Clight.eval_exprlist ge e le m al2 tys vargs) ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sbuiltin optid ef tys al1) (Clight.Sbuiltin optid ef tys al2).
Proof. intros fe ge e ret_ty optid ef tys al1 al2 Hal le m t le' m' out H _; inv H; exists Out_normal; split; [econstructor; [apply Hal; eassumption | eassumption] | exact I]. Qed.

Lemma stmt_ret_refines_Sreturn : forall fe ge e ret_ty a1 a2,
  (forall le m v, (exists v1, Clight.eval_expr ge e le m a1 v1 /\ Cop.sem_cast v1 (Clight.typeof a1) (to_ctype ret_ty) m = Some v) ->
                  (exists v2, Clight.eval_expr ge e le m a2 v2 /\ Cop.sem_cast v2 (Clight.typeof a2) (to_ctype ret_ty) m = Some v)) ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sreturn (Some a1)) (Clight.Sreturn (Some a2)).
Proof.
  intros fe ge e ret_ty a1 a2 Ha le m t le' m' out H Hok; inv H; destruct Hok as [vc Hcast];
  match goal with He : Clight.eval_expr _ _ _ _ a1 _ |- _ =>
    destruct (Ha _ _ _ (ex_intro _ _ (conj He Hcast))) as [v2 [Hev2 Hc2]];
    exists (Out_return (Some (v2, Clight.typeof a2))); split; [constructor; exact Hev2 | intro vres; rewrite Hcast, Hc2; tauto] end.
Qed.

Lemma stmt_ret_refines_Sseq : forall fe ge e ret_ty a1 a2 b1 b2,
  stmt_ret_refines fe ge e ret_ty a1 a2 -> stmt_ret_refines fe ge e ret_ty b1 b2 ->
  stmt_ret_refines fe ge e ret_ty (Clight.Ssequence a1 b1) (Clight.Ssequence a2 b2).
Proof.
  intros fe ge e ret_ty a1 a2 b1 b2 Ha Hb le m t le' m' out1 H Hok; inv H.
  - match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ a1 _ _ _ Out_normal, H2 : ClightBigstep.exec_stmt _ _ _ _ _ b1 _ _ _ _ |- _ =>
      destruct (Ha _ _ _ _ _ _ H1 I) as [outa [Ha2 Ho]]; destruct outa; simpl in Ho; try contradiction;
      destruct (Hb _ _ _ _ _ _ H2 Hok) as [outb [Hb2 Hob]]; exists outb; split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hob] end.
  - match goal with H1 : ClightBigstep.exec_stmt _ _ _ _ _ a1 _ _ _ out1, Hne : out1 <> Out_normal |- _ =>
      destruct (Ha _ _ _ _ _ _ H1 Hok) as [outa [Ha2 Ho]];
      exists outa; split; [apply ClightBigstep.exec_Sseq_2; [exact Ha2 | destruct outa; intro Hc; try discriminate; destruct out1 as [| | | [[]|]]; simpl in Ho; try contradiction; apply Hne; reflexivity] | exact Ho] end.
Qed.

Lemma stmt_ret_refines_Sif : forall fe ge e ret_ty c1 c2 t1 t2 f1 f2,
  Clight.typeof c1 = Clight.typeof c2 -> (forall le m v, Clight.eval_expr ge e le m c1 v -> Clight.eval_expr ge e le m c2 v) ->
  stmt_ret_refines fe ge e ret_ty t1 t2 -> stmt_ret_refines fe ge e ret_ty f1 f2 ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sifthenelse c1 t1 f1) (Clight.Sifthenelse c2 t2 f2).
Proof.
  intros fe ge e ret_ty c1 c2 t1 t2 f1 f2 Hty Hc Ht Hf le m t le' m' out1 H Hok; inv H;
  match goal with Hev : Clight.eval_expr _ _ _ _ c1 _, Hb : Cop.bool_val _ _ _ = Some ?b, Hs : ClightBigstep.exec_stmt _ _ _ _ _ (if ?b then t1 else f1) _ _ _ _ |- _ =>
    destruct b; [destruct (Ht _ _ _ _ _ _ Hs Hok) as [out2 [Hx Ho]] | destruct (Hf _ _ _ _ _ _ Hs Hok) as [out2 [Hx Ho]]];
      (exists out2; split; [eapply ClightBigstep.exec_Sifthenelse; [apply Hc; exact Hev | rewrite <- Hty; exact Hb | exact Hx] | exact Ho]) end.
Qed.

Lemma stmt_ret_refines_Sloop : forall fe ge e ret_ty b1 b2 i1 i2,
  stmt_ret_refines fe ge e ret_ty b1 b2 -> stmt_ret_refines fe ge e ret_ty i1 i2 ->
  stmt_ret_refines fe ge e ret_ty (Clight.Sloop b1 i1) (Clight.Sloop b2 i2).
Proof.
  intros fe ge e ret_ty b1 b2 i1 i2 Hb Hi le m t le' m' out1 H Hok; remember (Clight.Sloop b1 i1) as sl eqn:Esl; revert b1 b2 i1 i2 Hb Hi Esl Hok.
  induction H using ClightBigstep.exec_stmt_ind2 with (P0 := fun _ _ _ _ _ _ => True);
    try exact I; intros b1' b2' i1' i2' Hb Hi Esl Hok; try discriminate; injection Esl as Eb Ei; subst.
  - match goal with Hb1 : ClightBigstep.exec_stmt _ _ _ _ _ b1' _ _ ?m1 ?out', Hbr : ClightBigstep.out_break_or_return ?out' _ |- _ =>
      assert (Hok' : outcome_cast_ok ret_ty m1 out') by (inv Hbr; exact Hok); destruct (Hb _ _ _ _ _ _ Hb1 Hok') as [out2' [Hb2 Ho']];
      destruct (outcome_ret_equiv_break_or_return _ _ _ _ _ Ho' Hbr) as [out2 [Hbr2 Ho2]]; exists out2; split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Ho2] end.
  - match goal with Hb1 : ClightBigstep.exec_stmt _ _ _ _ _ b1' _ _ ?m1 ?out1, Hnc : ClightBigstep.out_normal_or_continue ?out1,
                    Hi1 : ClightBigstep.exec_stmt _ _ _ _ _ i1' _ _ ?m2 ?out2, Hbr : ClightBigstep.out_break_or_return ?out2 _ |- _ =>
      assert (Hok1 : outcome_cast_ok ret_ty m1 out1) by (inv Hnc; exact I); assert (Hok2 : outcome_cast_ok ret_ty m2 out2) by (inv Hbr; exact Hok);
      destruct (Hb _ _ _ _ _ _ Hb1 Hok1) as [out21 [Hb2 Ho1]]; destruct (Hi _ _ _ _ _ _ Hi1 Hok2) as [out22 [Hi2 Ho2]];
      destruct (outcome_ret_equiv_break_or_return _ _ _ _ _ Ho2 Hbr) as [out2' [Hbr2 Ho]];
      exists out2'; split; [eapply ClightBigstep.exec_Sloop_stop2; [exact Hb2 | inv Hnc; destruct out21; simpl in Ho1; try contradiction; constructor | exact Hi2 | exact Hbr2] | exact Ho] end.
  - match goal with Hb1 : ClightBigstep.exec_stmt _ _ _ _ _ b1' _ _ ?m1 ?out1, Hnc : ClightBigstep.out_normal_or_continue ?out1,
                    Hi1 : ClightBigstep.exec_stmt _ _ _ _ _ i1' _ _ _ Out_normal |- _ =>
      assert (Hok1 : outcome_cast_ok ret_ty m1 out1) by (inv Hnc; exact I); destruct (Hb _ _ _ _ _ _ Hb1 Hok1) as [out21 [Hb2 Ho1]];
      destruct (Hi _ _ _ _ _ _ Hi1 I) as [out22 [Hi2 Ho2]]; destruct out22; simpl in Ho2; try contradiction;
      destruct (IHexec_stmt3 _ _ _ _ Hb Hi eq_refl Hok) as [out2 [Hl2 Ho]];
      exists out2; split; [eapply ClightBigstep.exec_Sloop_loop; [exact Hb2 | inv Hnc; destruct out21; simpl in Ho1; try contradiction; constructor | exact Hi2 | exact Hl2] | exact Ho] end.
Qed.

Fixpoint ls_ret_refines (fe : fe_type) (ge : Clight.genv) (e : Clight.env) (ret_ty : btype) (ls1 ls2 : Clight.labeled_statements) : Prop :=
  match ls1, ls2 with
  | Clight.LSnil, Clight.LSnil => True
  | Clight.LScons k1 s1 tl1, Clight.LScons k2 s2 tl2 => k1 = k2 /\ stmt_ret_refines fe ge e ret_ty s1 s2 /\ ls_ret_refines fe ge e ret_ty tl1 tl2
  | _, _ => False
  end.

Lemma stmt_ret_refines_Sswitch : forall fe ge e ret_ty c1 c2 ls1 ls2,
  Clight.typeof c1 = Clight.typeof c2 -> (forall le m v, Clight.eval_expr ge e le m c1 v -> Clight.eval_expr ge e le m c2 v) ->
  ls_ret_refines fe ge e ret_ty ls1 ls2 -> stmt_ret_refines fe ge e ret_ty (Clight.Sswitch c1 ls1) (Clight.Sswitch c2 ls2).
Proof.
  intros fe ge e ret_ty c1 c2 ls1 ls2 Hty Hc Hls le m t le' m' out1 H Hok.
  assert (Hseq : forall l1 l2, ls_ret_refines fe ge e ret_ty l1 l2 -> stmt_ret_refines fe ge e ret_ty (Clight.seq_of_labeled_statement l1) (Clight.seq_of_labeled_statement l2))
    by (induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2]; simpl; intro Hl; try contradiction; [apply (proj1 (stmt_ret_equiv_refl _ _ _ _ _)) | destruct Hl as [_ [Hs Htl]]; apply stmt_ret_refines_Sseq; [exact Hs | apply IH; exact Htl]]).
  assert (Hdef : forall l1 l2, ls_ret_refines fe ge e ret_ty l1 l2 -> ls_ret_refines fe ge e ret_ty (Clight.select_switch_default l1) (Clight.select_switch_default l2))
    by (induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2]; simpl; intro Hl; try contradiction; [exact I | destruct Hl as [Hk [Hs Htl]]; subst k2; destruct k1; [apply IH; exact Htl | repeat split; assumption]]).
  assert (Hcase : forall n l1 l2, ls_ret_refines fe ge e ret_ty l1 l2 -> match Clight.select_switch_case n l1, Clight.select_switch_case n l2 with Some r1, Some r2 => ls_ret_refines fe ge e ret_ty r1 r2 | None, None => True | _, _ => False end)
    by (intros n; induction l1 as [|k1 s1 tl1 IH]; destruct l2 as [|k2 s2 tl2]; simpl; intro Hl; try contradiction; [exact I | destruct Hl as [Hk [Hs Htl]]; subst k2; destruct k1 as [z1|]; [destruct (zeq z1 n); [repeat split; assumption | apply IH; exact Htl] | apply IH; exact Htl]]).
  inv H; match goal with Hev : Clight.eval_expr _ _ _ _ c1 _, Hsw : Cop.sem_switch_arg _ _ = Some ?n, Hsx : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement _) _ _ _ ?out0 |- _ =>
    assert (Hsel : ls_ret_refines fe ge e ret_ty (Clight.select_switch n ls1) (Clight.select_switch n ls2)) by (unfold Clight.select_switch; specialize (Hcase n ls1 ls2 Hls); destruct (Clight.select_switch_case n ls1), (Clight.select_switch_case n ls2); try contradiction; [exact Hcase | apply Hdef; exact Hls]);
    assert (Hok' : outcome_cast_ok ret_ty m' out0) by (destruct out0 as [| | | [[]|]]; exact Hok); destruct (Hseq _ _ Hsel _ _ _ _ _ _ Hsx Hok') as [out2' [Hx2 Ho']];
    exists (outcome_switch out2'); split; [econstructor; [apply Hc; exact Hev | rewrite <- Hty; exact Hsw | exact Hx2] | destruct out0 as [| | | [[]|]], out2' as [| | | [[]|]]; simpl in *; try contradiction; exact Ho'] end.
Qed.

Lemma eval_exprlist_clight_norm : forall ge eenv le m pts args vargs, length pts = length args ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr args) (map to_ctype pts) vargs <->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (norm_call_args_clight pts args)) (map to_ctype pts) vargs.
Proof.
  intros ge eenv le m pts; induction pts as [|pty pt_tl IH]; intros [|arg arg_tl] vargs Hlen; simpl in *; try discriminate; [tauto|].
  inv Hlen; split; intro H; inv H.
  - match goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast _ _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ (map to_clight_expr arg_tl) _ _ |- _ =>
      assert (Hc0 : Cop.sem_cast v1 (Clight.typeof (to_clight_expr (norm_expr_clight arg))) (to_ctype pty) m = Some v2) by (rewrite !to_clight_expr_typeof, norm_expr_clight_typeof in *; exact Hc);
      destruct (proj1 (strip_implicit_cast_clight_sound ge eenv le m pty (norm_expr_clight arg) v2) (ex_intro _ v1 (conj (proj1 (proj1 (norm_expr_clight_sound ge eenv le m arg) v1) Hev) Hc0))) as [v1' [Hev' Hc']];
      econstructor; [exact Hev' | exact Hc' | apply (proj1 (IH arg_tl _ ltac:(lia))); exact Htl] end.
  - match goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast _ _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ (map to_clight_expr (norm_call_args_clight pt_tl arg_tl)) _ _ |- _ =>
      destruct (proj2 (strip_implicit_cast_clight_sound ge eenv le m pty (norm_expr_clight arg) v2) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
      econstructor; [apply (proj1 (norm_expr_clight_sound ge eenv le m arg)); exact Hev' | rewrite !to_clight_expr_typeof, norm_expr_clight_typeof in *; exact Hc' | apply (proj2 (IH arg_tl _ ltac:(lia))); exact Htl] end.
Qed.

Lemma eval_exprlist_cil_norm : forall ge eenv le m pts args vargs, length pts = length args ->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr args) (map to_ctype pts) vargs <->
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (norm_call_args_cil pts args)) (map to_ctype pts) vargs.
Proof.
  intros ge eenv le m pts; induction pts as [|pty pt_tl IH]; intros [|arg arg_tl] vargs Hlen; simpl in *; try discriminate; [tauto|].
  inv Hlen; split; intro H; inv H.
  - match goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast _ _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ (map cil_to_clight_expr arg_tl) _ _ |- _ =>
      assert (Hc0 : Cop.sem_cast v1 (Clight.typeof (cil_to_clight_expr (norm_expr_cil arg))) (to_ctype pty) m = Some v2) by (rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof in *; exact Hc);
      destruct (proj1 (strip_implicit_cast_cil_sound ge eenv le m pty (norm_expr_cil arg) v2) (ex_intro _ v1 (conj (proj1 (proj1 (norm_expr_cil_sound ge eenv le m arg) v1) Hev) Hc0))) as [v1' [Hev' Hc']];
      econstructor; [exact Hev' | exact Hc' | apply (proj1 (IH arg_tl _ ltac:(lia))); exact Htl] end.
  - match goal with Hev : Clight.eval_expr _ _ _ _ _ ?v1, Hc : Cop.sem_cast _ _ _ _ = Some ?v2, Htl : Clight.eval_exprlist _ _ _ _ (map cil_to_clight_expr (norm_call_args_cil pt_tl arg_tl)) _ _ |- _ =>
      destruct (proj2 (strip_implicit_cast_cil_sound ge eenv le m pty (norm_expr_cil arg) v2) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']];
      econstructor; [apply (proj1 (norm_expr_cil_sound ge eenv le m arg)); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof in *; exact Hc' | apply (proj2 (IH arg_tl _ ltac:(lia))); exact Htl] end.
Qed.

Lemma eval_exprlist_map_equiv : forall ge eenv le m (A : Type) (emb : A -> Clight.expr) (fn : A -> A) args tys vargs,
  (forall a, Clight.typeof (emb (fn a)) = Clight.typeof (emb a) /\ forall v, Clight.eval_expr ge eenv le m (emb a) v <-> Clight.eval_expr ge eenv le m (emb (fn a)) v) ->
  Clight.eval_exprlist ge eenv le m (map emb args) tys vargs <-> Clight.eval_exprlist ge eenv le m (map emb (map fn args)) tys vargs.
Proof.
  intros ge eenv le m A emb fn args; induction args as [|a tl IH]; intros tys vargs Hfn; simpl; [tauto|].
  destruct (Hfn a) as [Hty Hev]; split; intro H; inv H;
    [match goal with He : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Htl : Clight.eval_exprlist _ _ _ _ (map emb tl) _ _ |- _ =>
      econstructor; [apply Hev; exact He | rewrite Hty; exact Hc | apply (proj1 (IH _ _ Hfn)); exact Htl] end
    | match goal with He : Clight.eval_expr _ _ _ _ _ _, Hc : Cop.sem_cast _ _ _ _ = Some _, Htl : Clight.eval_exprlist _ _ _ _ (map emb (map fn tl)) _ _ |- _ =>
      econstructor; [apply Hev; exact He | rewrite <- Hty; exact Hc | apply (proj2 (IH _ _ Hfn)); exact Htl] end].
Qed.

Lemma eval_exprlist_clight_map : forall ge eenv le m args tys vargs,
  Clight.eval_exprlist ge eenv le m (map to_clight_expr args) tys vargs <-> Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_expr_clight args)) tys vargs.
Proof. intros; apply eval_exprlist_map_equiv; intro x; split; [rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity | apply (proj1 (norm_expr_clight_sound ge eenv le m x))]. Qed.

Lemma eval_exprlist_cil_map : forall ge eenv le m args tys vargs,
  Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr args) tys vargs <-> Clight.eval_exprlist ge eenv le m (map cil_to_clight_expr (map norm_expr_cil args)) tys vargs.
Proof. intros; apply eval_exprlist_map_equiv; intro x; split; [rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity | apply (proj1 (norm_expr_cil_sound ge eenv le m x))]. Qed.

Lemma classify_fun_param_tys : forall ty tyargs tyres cconv,
  Cop.classify_fun (to_ctype ty) = Cop.fun_case_f tyargs tyres cconv -> exists pts, param_tys_of_fn_btype ty = Some pts /\ tyargs = map to_ctype pts.
Proof. intros ty tyargs tyres cconv H; destruct ty as [| | | | pt v | | | | args res]; simpl in H; try discriminate; [destruct pt as [| | | | | | | | args res]; simpl in H; try discriminate |]; inv H; exists args; split; reflexivity. Qed.

Lemma eval_exprlist_length : forall ge eenv le m al tys vl, Clight.eval_exprlist ge eenv le m al tys vl -> length tys = length al.
Proof. intros ge eenv le m al tys vl H; induction H; simpl; [reflexivity | lia]. Qed.

Theorem norm_expr_clight_stmt_sound : forall fe ge e ret_ty s,
  stmt_ret_equiv fe ge e ret_ty (to_clight_stmt s) (to_clight_stmt (norm_expr_clight_stmt ret_ty s)).
Proof.
  intros fe ge e ret_ty s; induction s using clight_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - split; apply stmt_ret_refines_Sassign; try (rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity);
      try (intros le m loc ofs bf; apply (proj2 (norm_expr_clight_sound ge e le m l))); intros le m v [v1 [Hev Hc]].
    + rewrite (to_clight_expr_typeof (norm_expr_clight l)); apply (proj1 (strip_implicit_cast_clight_sound ge e le m (clight_typeof (norm_expr_clight l)) (norm_expr_clight r) v)); exists v1; split;
        [apply (proj1 (norm_expr_clight_sound ge e le m r)); exact Hev | rewrite !to_clight_expr_typeof, !norm_expr_clight_typeof in *; exact Hc].
    + rewrite (to_clight_expr_typeof (norm_expr_clight l)) in Hc; destruct (proj2 (strip_implicit_cast_clight_sound ge e le m (clight_typeof (norm_expr_clight l)) (norm_expr_clight r) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']].
      exists v1'; split; [apply (proj1 (norm_expr_clight_sound ge e le m r)); exact Hev' | rewrite !to_clight_expr_typeof, !norm_expr_clight_typeof in *; exact Hc'].
  - split; apply stmt_ret_refines_Sset; intros le m v; apply (proj1 (norm_expr_clight_sound ge e le m r)).
  - split; apply stmt_ret_refines_Scall; try (rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_clight_sound ge e le m f)));
      intros le m tyargs tyres cconv vargs Hcf Hel; rewrite to_clight_expr_typeof in Hcf; try rewrite norm_expr_clight_typeof in Hcf; destruct (classify_fun_param_tys _ _ _ _ Hcf) as [pts [Hpts Htyargs]].
    + assert (Hlen : length pts = length args) by (pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hl; rewrite Htyargs, !length_map in Hl; exact Hl).
      rewrite norm_expr_clight_typeof, Hpts, (proj2 (Nat.eqb_eq _ _) Hlen), Htyargs; apply (proj1 (eval_exprlist_clight_norm _ _ _ _ _ _ _ Hlen)); rewrite <- Htyargs; exact Hel.
    + rewrite norm_expr_clight_typeof, Hpts in Hel; destruct (Nat.eqb (length pts) (length args)) eqn:Elen;
        [apply Nat.eqb_eq in Elen; rewrite Htyargs in *; apply (proj2 (eval_exprlist_clight_norm _ _ _ _ _ _ _ Elen)); exact Hel | apply (proj2 (eval_exprlist_clight_map _ _ _ _ _ _ _)); exact Hel].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs; change (to_clight_expr (norm_expr_clight a) :: nil) with (map to_clight_expr (map norm_expr_clight (a :: nil))); change (to_clight_expr a :: nil) with (map to_clight_expr (a :: nil));
      [apply (proj1 (eval_exprlist_clight_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_clight_map _ _ _ _ _ _ _))].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs; change (to_clight_expr (norm_expr_clight a) :: to_clight_expr (norm_expr_clight r) :: nil) with (map to_clight_expr (map norm_expr_clight (a :: r :: nil))); change (to_clight_expr a :: to_clight_expr r :: nil) with (map to_clight_expr (a :: r :: nil));
      [apply (proj1 (eval_exprlist_clight_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_clight_map _ _ _ _ _ _ _))].
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try (rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_clight_sound ge e le m c))); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : clight_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try (rewrite !to_clight_expr_typeof, norm_expr_clight_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_clight_sound ge e le m c)));
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - destruct oe as [a|]; [|apply stmt_ret_equiv_refl]; split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]].
    + apply (proj1 (strip_implicit_cast_clight_sound ge e le m ret_ty (norm_expr_clight a) v)); exists v1; split; [apply (proj1 (norm_expr_clight_sound ge e le m a)); exact Hev | rewrite !to_clight_expr_typeof, norm_expr_clight_typeof in *; exact Hc].
    + destruct (proj2 (strip_implicit_cast_clight_sound ge e le m ret_ty (norm_expr_clight a) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']].
      exists v1'; split; [apply (proj1 (norm_expr_clight_sound ge e le m a)); exact Hev' | rewrite !to_clight_expr_typeof, norm_expr_clight_typeof in *; exact Hc'].
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.

Theorem norm_expr_cil_stmt_sound : forall fe ge e ret_ty s,
  stmt_ret_equiv fe ge e ret_ty (cil_to_clight_stmt s) (cil_to_clight_stmt (norm_expr_cil_stmt ret_ty s)).
Proof.
  intros fe ge e ret_ty s; induction s using cil_stmt_ind_full; simpl; try apply stmt_ret_equiv_refl.
  - assert (Hlv_ty : cil_typeof (cil_lval_to_expr lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
    assert (Hlv_ty' : cil_typeof (cil_lval_to_expr (norm_lval_cil lv)) = cil_lval_typeof (norm_lval_cil lv)) by (destruct lv; reflexivity).
    assert (Hlv_eq : cil_lval_typeof (norm_lval_cil lv) = cil_lval_typeof lv) by (destruct lv; reflexivity).
    split; apply stmt_ret_refines_Sassign; try (rewrite !cil_to_clight_expr_typeof, Hlv_ty, Hlv_ty', Hlv_eq; reflexivity);
      try (intros le m loc ofs bf; rewrite norm_lval_cil_to_expr; apply (proj2 (norm_expr_cil_sound ge e le m (cil_lval_to_expr lv)))); intros le m v [v1 [Hev Hc]].
    + rewrite (cil_to_clight_expr_typeof (cil_lval_to_expr (norm_lval_cil lv))), Hlv_ty'; apply (proj1 (strip_implicit_cast_cil_sound ge e le m (cil_lval_typeof (norm_lval_cil lv)) (norm_expr_cil r) v)); exists v1; split;
        [apply (proj1 (norm_expr_cil_sound ge e le m r)); exact Hev | rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof, Hlv_ty, Hlv_eq in *; exact Hc].
    + rewrite (cil_to_clight_expr_typeof (cil_lval_to_expr (norm_lval_cil lv))), Hlv_ty' in Hc; destruct (proj2 (strip_implicit_cast_cil_sound ge e le m (cil_lval_typeof (norm_lval_cil lv)) (norm_expr_cil r) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']].
      exists v1'; split; [apply (proj1 (norm_expr_cil_sound ge e le m r)); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof, Hlv_ty, Hlv_eq in *; exact Hc'].
  - split; apply stmt_ret_refines_Sset; intros le m v; apply (proj1 (norm_expr_cil_sound ge e le m r)).
  - split; apply stmt_ret_refines_Scall; try (rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_cil_sound ge e le m f)));
      intros le m tyargs tyres cconv vargs Hcf Hel; rewrite cil_to_clight_expr_typeof in Hcf; try rewrite norm_expr_cil_typeof in Hcf; destruct (classify_fun_param_tys _ _ _ _ Hcf) as [pts [Hpts Htyargs]].
    + assert (Hlen : length pts = length args) by (pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hl; rewrite Htyargs, !length_map in Hl; exact Hl).
      rewrite norm_expr_cil_typeof, Hpts, (proj2 (Nat.eqb_eq _ _) Hlen), Htyargs; apply (proj1 (eval_exprlist_cil_norm _ _ _ _ _ _ _ Hlen)); rewrite <- Htyargs; exact Hel.
    + rewrite norm_expr_cil_typeof, Hpts in Hel; destruct (Nat.eqb (length pts) (length args)) eqn:Elen;
        [apply Nat.eqb_eq in Elen; rewrite Htyargs in *; apply (proj2 (eval_exprlist_cil_norm _ _ _ _ _ _ _ Elen)); exact Hel | apply (proj2 (eval_exprlist_cil_map _ _ _ _ _ _ _)); exact Hel].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs; change (cil_to_clight_expr (norm_expr_cil a) :: nil) with (map cil_to_clight_expr (map norm_expr_cil (a :: nil))); change (cil_to_clight_expr a :: nil) with (map cil_to_clight_expr (a :: nil));
      [apply (proj1 (eval_exprlist_cil_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_cil_map _ _ _ _ _ _ _))].
  - split; apply stmt_ret_refines_Sbuiltin; intros le m vargs; change (cil_to_clight_expr (norm_expr_cil a) :: cil_to_clight_expr (norm_expr_cil r) :: nil) with (map cil_to_clight_expr (map norm_expr_cil (a :: r :: nil))); change (cil_to_clight_expr a :: cil_to_clight_expr r :: nil) with (map cil_to_clight_expr (a :: r :: nil));
      [apply (proj1 (eval_exprlist_cil_map _ _ _ _ _ _ _)) | apply (proj2 (eval_exprlist_cil_map _ _ _ _ _ _ _))].
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sseq; assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sif; try (rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_cil_sound ge e le m c))); assumption end.
  - match goal with H1 : stmt_ret_equiv _ _ _ _ _ _, H2 : stmt_ret_equiv _ _ _ _ _ _ |- _ => destruct H1, H2; split; apply stmt_ret_refines_Sloop; assumption end.
  - match goal with Hca : cil_cases_all _ cases |- _ => split; apply stmt_ret_refines_Sswitch; try (rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof; reflexivity); try (intros le m v; apply (proj1 (norm_expr_cil_sound ge e le m c)));
      induction cases as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hf | apply IHc; exact Htl] | exact I | destruct Hca as [[Hf Hb] Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - destruct oe as [a|]; [|apply stmt_ret_equiv_refl]; split; apply stmt_ret_refines_Sreturn; intros le m v [v1 [Hev Hc]].
    + apply (proj1 (strip_implicit_cast_cil_sound ge e le m ret_ty (norm_expr_cil a) v)); exists v1; split; [apply (proj1 (norm_expr_cil_sound ge e le m a)); exact Hev | rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof in *; exact Hc].
    + destruct (proj2 (strip_implicit_cast_cil_sound ge e le m ret_ty (norm_expr_cil a) v) (ex_intro _ v1 (conj Hev Hc))) as [v1' [Hev' Hc']].
      exists v1'; split; [apply (proj1 (norm_expr_cil_sound ge e le m a)); exact Hev' | rewrite !cil_to_clight_expr_typeof, norm_expr_cil_typeof in *; exact Hc'].
  - split; intros le m tr le' m' out Hx _; inv Hx.
Qed.

Theorem norm_cil_function_expr_sound : forall fe ge e cf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body cf)) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (cf_return cf)) vres m' ->
  exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (cf_body (norm_cil_function_expr cf))) t le'' m' out'' /\
                     ClightBigstep.outcome_result_value out'' (to_ctype (cf_return cf)) vres m'.
Proof.
  intros fe ge e cf le m t le' m' out vres Hexec Hres; destruct (norm_cil_body_sound fe ge e (cf_return cf) (cf_body cf) le m t le' m' out Hexec) as [le1 [out1 [H1 Hres1]]].
  assert (Hres1' : ClightBigstep.outcome_result_value out1 (to_ctype (cf_return cf)) vres m') by (apply Hres1; exact Hres).
  destruct (proj1 (norm_expr_cil_stmt_sound fe ge e (cf_return cf) (norm_cil_body (cf_return cf) (cf_body cf))) le m t le1 m' out1 H1 (outcome_result_value_cast_ok _ _ _ _ Hres1')) as [out2 [H2 Heq2]].
  exists le1, out2; split; [exact H2 | apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq2)); exact Hres1'].
Qed.

Theorem norm_clight_function_expr_sound : forall fe ge e kf le m t le' m' out vres,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body (norm_clight_function_expr kf))) t le' m' out ->
  ClightBigstep.outcome_result_value out (to_ctype (kf_return kf)) vres m' ->
  exists le'' out'', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (kf_body kf)) t le'' m' out'' /\
                     ClightBigstep.outcome_result_value out'' (to_ctype (kf_return kf)) vres m'.
Proof.
  intros fe ge e kf le m t le' m' out vres Hexec Hres.
  destruct (proj2 (norm_expr_clight_stmt_sound fe ge e (kf_return kf) (norm_clight_body (kf_body kf))) le m t le' m' out Hexec (outcome_result_value_cast_ok _ _ _ _ Hres)) as [out1 [H1 Heq1]].
  destruct (norm_clight_body_sound fe ge e (kf_body kf) le m t le' m' out1 H1) as [le1 H2].
  exists le1, out1; split; [exact H2 | apply (proj1 (outcome_ret_equiv_result_value _ _ _ _ _ Heq1)); exact Hres].
Qed.

Theorem bridge_17_const_cast_preserved :
  let u8 := BTint BI8 BUnsigned false in let i32s := BTint BI32 BSigned false in
  let e := KECast (KEConstInt 300 i32s) u8 in let s := KSAssign (KEVar 1 u8) e in
  norm_expr_clight e = e /\ norm_expr_clight_stmt i32s s = s.
Proof. split; reflexivity. Qed.
