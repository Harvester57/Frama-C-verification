(** * ClightEmbedding: Direct structural embedding of CilBridgeTypes ASTs
      into upstream CompCert 3.18 Clight expressions and statements.

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors. *)

From Stdlib Require Import ZArith List.
From compcert.lib Require Import Integers Floats.
From compcert.common Require Import AST.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep.

Import ListNotations.
Open Scope Z_scope.

Definition to_clight_unop (op : bunop) : Cop.unary_operation :=
  match op with
  | BNotbool => Cop.Onotbool
  | BNotint => Cop.Onotint
  | BNeg => Cop.Oneg
  | BAbsfloat => Cop.Oabsfloat
  end.

Definition to_clight_binop (op : bbinop) : Cop.binary_operation :=
  match op with
  | BAdd => Cop.Oadd
  | BSub => Cop.Osub
  | BMul => Cop.Omul
  | BDiv => Cop.Odiv
  | BMod => Cop.Omod
  | BAnd => Cop.Oand
  | BOr => Cop.Oor
  | BXor => Cop.Oxor
  | BShl => Cop.Oshl
  | BShr => Cop.Oshr
  | BEq => Cop.Oeq
  | BNe => Cop.One
  | BLt => Cop.Olt
  | BGt => Cop.Ogt
  | BLe => Cop.Ole
  | BGe => Cop.Oge
  end.

Definition chunk_of_btype (t : btype) : AST.memory_chunk :=
  match t with
  | BTint BI8 BSigned _ => AST.Mint8signed
  | BTint BI8 BUnsigned _ => AST.Mint8unsigned
  | BTint BIBool _ _ => AST.Mbool
  | BTint BI16 BSigned _ => AST.Mint16signed
  | BTint BI16 BUnsigned _ => AST.Mint16unsigned
  | BTint BI32 _ _ => AST.Mint32
  | BTlong _ _ => AST.Mint64
  | BTfloat BF32 _ => AST.Mfloat32
  | BTfloat BF64 _ => AST.Mfloat64
  | _ => AST.Mptr
  end.

Fixpoint to_clight_expr (e : clight_expr) : Clight.expr :=
  match e with
  | KEConstInt v ty => Clight.Econst_int (Int.repr v) (to_ctype ty)
  | KEConstLong v ty => Clight.Econst_long (Int64.repr v) (to_ctype ty)
  | KEConstFloat32 b ty => Clight.Econst_single (Float32.of_bits (Int.repr b)) (to_ctype ty)
  | KEConstFloat64 b ty => Clight.Econst_float (Float.of_bits (Int64.repr b)) (to_ctype ty)
  | KEVar id ty => Clight.Evar (pos_of_z id) (to_ctype ty)
  | KETemp tid ty => Clight.Etempvar (pos_of_z tid) (to_ctype ty)
  | KEDeref a ty => Clight.Ederef (to_clight_expr a) (to_ctype ty)
  | KEAddrof a ty => Clight.Eaddrof (to_clight_expr a) (to_ctype ty)
  | KEUnop op a ty => Clight.Eunop (to_clight_unop op) (to_clight_expr a) (to_ctype ty)
  | KEBinop op a b ty =>
      Clight.Ebinop (to_clight_binop op) (to_clight_expr a) (to_clight_expr b) (to_ctype ty)
  | KECast a ty => Clight.Ecast (to_clight_expr a) (to_ctype ty)
  | KEField a fid ty => Clight.Efield (to_clight_expr a) (pos_of_z fid) (to_ctype ty)
  | KESizeof a ty => Clight.Esizeof (to_ctype a) (to_ctype ty)
  | KEAlignof a ty => Clight.Ealignof (to_ctype a) (to_ctype ty)
  end.

Fixpoint cil_to_clight_expr (e : cil_expr) : Clight.expr :=
  match e with
  | CEConstInt v ty => Clight.Econst_int (Int.repr v) (to_ctype ty)
  | CEConstLong v ty => Clight.Econst_long (Int64.repr v) (to_ctype ty)
  | CEConstFloat32 b ty => Clight.Econst_single (Float32.of_bits (Int.repr b)) (to_ctype ty)
  | CEConstFloat64 b ty => Clight.Econst_float (Float.of_bits (Int64.repr b)) (to_ctype ty)
  | CEVar id ty => Clight.Evar (pos_of_z id) (to_ctype ty)
  | CETemp tid ty => Clight.Etempvar (pos_of_z tid) (to_ctype ty)
  | CEDeref a ty => Clight.Ederef (cil_to_clight_expr a) (to_ctype ty)
  | CEAddrof a ty => Clight.Eaddrof (cil_to_clight_expr a) (to_ctype ty)
  | CEUnop op a ty => Clight.Eunop (to_clight_unop op) (cil_to_clight_expr a) (to_ctype ty)
  | CEBinop op a b ty =>
      Clight.Ebinop (to_clight_binop op) (cil_to_clight_expr a) (cil_to_clight_expr b) (to_ctype ty)
  | CECast a ty => Clight.Ecast (cil_to_clight_expr a) (to_ctype ty)
  | CEField a fid ty => Clight.Efield (cil_to_clight_expr a) (pos_of_z fid) (to_ctype ty)
  | CESizeof a ty => Clight.Esizeof (to_ctype a) (to_ctype ty)
  | CEAlignof a ty => Clight.Ealignof (to_ctype a) (to_ctype ty)
  | CECond _ _ _ ty | CEBitfield _ _ ty | CESideEffectHazard _ ty =>
      Clight.Econst_int Int.zero (to_ctype ty)
  end.

Fixpoint to_clight_stmt (s : clight_stmt) : Clight.statement :=
  match s with
  | KSSkip => Clight.Sskip
  | KSAssign l r => Clight.Sassign (to_clight_expr l) (to_clight_expr r)
  | KSSet t r => Clight.Sset (pos_of_z t) (to_clight_expr r)
  | KSCall ret fn args =>
      Clight.Scall (option_map pos_of_z ret) (to_clight_expr fn) (map to_clight_expr args)
  | KSVolatileLoad r addr ty =>
      Clight.Sbuiltin (Some (pos_of_z r)) (AST.EF_vload (chunk_of_btype ty))
        [Ctypes.Tpointer (to_ctype ty) Ctypes.noattr] [to_clight_expr addr]
  | KSVolatileStore addr rhs ty =>
      Clight.Sbuiltin None (AST.EF_vstore (chunk_of_btype ty))
        [Ctypes.Tpointer (to_ctype ty) Ctypes.noattr; to_ctype ty]
        [to_clight_expr addr; to_clight_expr rhs]
  | KSSeq s1 s2 => Clight.Ssequence (to_clight_stmt s1) (to_clight_stmt s2)
  | KSIf c t f => Clight.Sifthenelse (to_clight_expr c) (to_clight_stmt t) (to_clight_stmt f)
  | KSLoop b i => Clight.Sloop (to_clight_stmt b) (to_clight_stmt i)
  | KSSwitch c cs =>
      Clight.Sswitch (to_clight_expr c)
        ((fix to_ls l :=
            match l with
            | nil => Clight.LSnil
            | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl)
            end) cs)
  | KSBreak => Clight.Sbreak
  | KSContinue => Clight.Scontinue
  | KSReturn oe => Clight.Sreturn (option_map to_clight_expr oe)
  | KSAsm _ => Clight.Sskip
  | KSGoto l => Clight.Sgoto (pos_of_z l)
  end.

Fixpoint cil_to_clight_stmt (s : cil_stmt) : Clight.statement :=
  match s with
  | CSSkip => Clight.Sskip
  | CSAssign lv r => Clight.Sassign (cil_to_clight_expr (cil_lval_to_expr lv)) (cil_to_clight_expr r)
  | CSSetTemp t r => Clight.Sset (pos_of_z t) (cil_to_clight_expr r)
  | CSCall ret fn args =>
      Clight.Scall (option_map pos_of_z ret) (cil_to_clight_expr fn) (map cil_to_clight_expr args)
  | CSVolatileLoad r addr ty =>
      Clight.Sbuiltin (Some (pos_of_z r)) (AST.EF_vload (chunk_of_btype ty))
        [Ctypes.Tpointer (to_ctype ty) Ctypes.noattr] [cil_to_clight_expr addr]
  | CSVolatileStore addr rhs ty =>
      Clight.Sbuiltin None (AST.EF_vstore (chunk_of_btype ty))
        [Ctypes.Tpointer (to_ctype ty) Ctypes.noattr; to_ctype ty]
        [cil_to_clight_expr addr; cil_to_clight_expr rhs]
  | CSSeq s1 s2 => Clight.Ssequence (cil_to_clight_stmt s1) (cil_to_clight_stmt s2)
  | CSIf c t f => Clight.Sifthenelse (cil_to_clight_expr c) (cil_to_clight_stmt t) (cil_to_clight_stmt f)
  | CSLoop b i => Clight.Sloop (cil_to_clight_stmt b) (cil_to_clight_stmt i)
  | CSSwitch c cs =>
      Clight.Sswitch (cil_to_clight_expr c)
        ((fix to_ls l :=
            match l with
            | nil => Clight.LSnil
            | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl)
            end) cs)
  | CSBreak => Clight.Sbreak
  | CSContinue => Clight.Scontinue
  | CSReturn oe => Clight.Sreturn (option_map cil_to_clight_expr oe)
  | CSAsm _ | CSGnuExt _ => Clight.Sskip
  | CSGoto l => Clight.Sgoto (pos_of_z l)
  end.

Fixpoint to_clight_ls (l : list (option Z * clight_stmt)) : Clight.labeled_statements :=
  match l with
  | nil => Clight.LSnil
  | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_clight_ls tl)
  end.

Fixpoint cil_to_clight_ls (l : list (option Z * cil_stmt)) : Clight.labeled_statements :=
  match l with
  | nil => Clight.LSnil
  | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (cil_to_clight_ls tl)
  end.

Theorem to_clight_expr_typeof : forall e,
  Clight.typeof (to_clight_expr e) = to_ctype (clight_typeof e).
Proof.
  destruct e; reflexivity.
Qed.

Theorem cil_to_clight_expr_typeof : forall e,
  Clight.typeof (cil_to_clight_expr e) = to_ctype (cil_typeof e).
Proof.
  destruct e; reflexivity.
Qed.
