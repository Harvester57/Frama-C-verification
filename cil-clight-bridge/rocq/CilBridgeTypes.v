(** * CilBridgeTypes: Extractable AST, ABI, and diagnostic types for
      the CIL <-> CompCert 3.18 Clight translation validator.

    Purely constructive, zero custom axioms, extracts to pure OCaml 5.5
    with zarith_shim.ml only (zero Obj.magic / assert false / mutable refs). *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Structured actionable rejection diagnostics                            *)
(* ========================================================================= *)

Inductive bridge_error : Type :=
  | MachdepMismatch (code : Z)
  | TypeOrSignednessMismatch (code : Z)
  | ImplicitCastMismatch (code : Z)
  | VolatileMismatch (code : Z)
  | BitfieldUnsupported (code : Z)
  | EvalOrderSideEffectHazard (code : Z)
  | FloatLiteralMismatch (code : Z)
  | UnsupportedAsmOrGnuExt (code : Z)
  | ControlFlowMismatch (code : Z)
  | GlobalInitMismatch (code : Z)
  | DuplicateStrongSymbol (code : Z)
  | CrossTuInterfaceMismatch (code : Z)
  | UnresolvedExtern (code : Z)
  | CrossTuCompositeMismatch (code : Z).

Inductive validation_result (A : Type) : Type :=
  | VOk (a : A)
  | VErr (e : bridge_error).

Arguments VOk {A} a.
Arguments VErr {A} e.

Definition vbind {A B : Type} (r : validation_result A)
  (f : A -> validation_result B) : validation_result B :=
  match r with
  | VOk a => f a
  | VErr e => VErr e
  end.

Definition bridge_error_code (e : bridge_error) : Z :=
  match e with
  | MachdepMismatch _ => 1
  | TypeOrSignednessMismatch _ => 2
  | ImplicitCastMismatch _ => 3
  | VolatileMismatch _ => 4
  | BitfieldUnsupported _ => 5
  | EvalOrderSideEffectHazard _ => 6
  | FloatLiteralMismatch _ => 7
  | UnsupportedAsmOrGnuExt _ => 8
  | ControlFlowMismatch _ => 9
  | GlobalInitMismatch _ => 10
  | DuplicateStrongSymbol _ => 11
  | CrossTuInterfaceMismatch _ => 12
  | UnresolvedExtern _ => 13
  | CrossTuCompositeMismatch _ => 14
  end.

Definition bridge_error_detail (e : bridge_error) : Z :=
  match e with
  | MachdepMismatch c
  | TypeOrSignednessMismatch c
  | ImplicitCastMismatch c
  | VolatileMismatch c
  | BitfieldUnsupported c
  | EvalOrderSideEffectHazard c
  | FloatLiteralMismatch c
  | UnsupportedAsmOrGnuExt c
  | ControlFlowMismatch c
  | GlobalInitMismatch c
  | DuplicateStrongSymbol c
  | CrossTuInterfaceMismatch c
  | UnresolvedExtern c
  | CrossTuCompositeMismatch c => c
  end.

Definition bridge_error_eqb (e1 e2 : bridge_error) : bool :=
  Z.eqb (bridge_error_code e1) (bridge_error_code e2) &&
  Z.eqb (bridge_error_detail e1) (bridge_error_detail e2).

(* ========================================================================= *)
(* 2. Types, qualifiers, and ABI/machdep descriptors                         *)
(* ========================================================================= *)

Inductive bsignedness : Type :=
  | BSigned
  | BUnsigned.

Inductive bintsize : Type :=
  | BI8
  | BI16
  | BI32
  | BIBool.

Inductive bfloatsize : Type :=
  | BF32
  | BF64.

Inductive cil_ikind : Type :=
  | CKBool
  | CKChar
  | CKSChar
  | CKUChar
  | CKShort
  | CKUShort
  | CKInt
  | CKUInt
  | CKLong
  | CKULong
  | CKLongLong
  | CKULongLong.

Inductive btype : Type :=
  | BTvoid
  | BTint (sz : bintsize) (sg : bsignedness) (vol : bool)
  | BTlong (sg : bsignedness) (vol : bool)
  | BTfloat (fsz : bfloatsize) (vol : bool)
  | BTpointer (pointee : btype) (vol : bool)
  | BTarray (elem : btype) (len : Z) (vol : bool)
  | BTstruct (cid : Z) (vol : bool)
  | BTunion (cid : Z) (vol : bool)
  | BTfunction (args : list btype) (res : btype).

Definition bsignedness_eqb (s1 s2 : bsignedness) : bool :=
  match s1, s2 with
  | BSigned, BSigned => true
  | BUnsigned, BUnsigned => true
  | _, _ => false
  end.

Definition bintsize_eqb (s1 s2 : bintsize) : bool :=
  match s1, s2 with
  | BI8, BI8 => true
  | BI16, BI16 => true
  | BI32, BI32 => true
  | BIBool, BIBool => true
  | _, _ => false
  end.

Definition bfloatsize_eqb (s1 s2 : bfloatsize) : bool :=
  match s1, s2 with
  | BF32, BF32 => true
  | BF64, BF64 => true
  | _, _ => false
  end.

Definition btype_volatile (t : btype) : bool :=
  match t with
  | BTvoid => false
  | BTint _ _ v => v
  | BTlong _ v => v
  | BTfloat _ v => v
  | BTpointer _ v => v
  | BTarray _ _ v => v
  | BTstruct _ v => v
  | BTunion _ v => v
  | BTfunction _ _ => false
  end.

Definition btype_strip_volatile (t : btype) : btype :=
  match t with
  | BTvoid => BTvoid
  | BTint sz sg _ => BTint sz sg false
  | BTlong sg _ => BTlong sg false
  | BTfloat fsz _ => BTfloat fsz false
  | BTpointer p _ => BTpointer p false
  | BTarray e n _ => BTarray e n false
  | BTstruct c _ => BTstruct c false
  | BTunion c _ => BTunion c false
  | BTfunction a r => BTfunction a r
  end.

Fixpoint btype_eqb (t1 t2 : btype) : bool :=
  match t1, t2 with
  | BTvoid, BTvoid => true
  | BTint sz1 sg1 v1, BTint sz2 sg2 v2 =>
      bintsize_eqb sz1 sz2 && bsignedness_eqb sg1 sg2 && Bool.eqb v1 v2
  | BTlong sg1 v1, BTlong sg2 v2 =>
      bsignedness_eqb sg1 sg2 && Bool.eqb v1 v2
  | BTfloat f1 v1, BTfloat f2 v2 =>
      bfloatsize_eqb f1 f2 && Bool.eqb v1 v2
  | BTpointer p1 v1, BTpointer p2 v2 =>
      btype_eqb p1 p2 && Bool.eqb v1 v2
  | BTarray e1 n1 v1, BTarray e2 n2 v2 =>
      btype_eqb e1 e2 && Z.eqb n1 n2 && Bool.eqb v1 v2
  | BTstruct c1 v1, BTstruct c2 v2 =>
      Z.eqb c1 c2 && Bool.eqb v1 v2
  | BTunion c1 v1, BTunion c2 v2 =>
      Z.eqb c1 c2 && Bool.eqb v1 v2
  | BTfunction a1 r1, BTfunction a2 r2 =>
      (fix list_eq l1 l2 :=
         match l1, l2 with
         | nil, nil => true
         | x1 :: t1', x2 :: t2' => btype_eqb x1 x2 && list_eq t1' t2'
         | _, _ => false
         end) a1 a2 && btype_eqb r1 r2
  | _, _ => false
  end.

Fixpoint btype_list_eqb (l1 l2 : list btype) : bool :=
  match l1, l2 with
  | nil, nil => true
  | x1 :: t1, x2 :: t2 => btype_eqb x1 x2 && btype_list_eqb t1 t2
  | _, _ => false
  end.

Record cil_machdep : Type := mk_cil_machdep {
  md_ptr_size : Z;
  md_big_endian : bool;
  md_char_signed : bool;
  md_sizeof_short : Z;
  md_sizeof_int : Z;
  md_sizeof_long : Z;
  md_sizeof_longlong : Z;
  md_sizeof_float : Z;
  md_sizeof_double : Z;
  md_alignof_short : Z;
  md_alignof_int : Z;
  md_alignof_long : Z;
  md_alignof_longlong : Z;
  md_alignof_float : Z;
  md_alignof_double : Z;
  md_alignof_ptr : Z
}.

Record compcert_target_cfg : Type := mk_compcert_target_cfg {
  cc_ptr64 : bool;
  cc_big_endian : bool;
  cc_char_signed : bool;
  cc_align_int64 : Z;
  cc_align_float64 : Z
}.

Definition cil_machdep_eqb (m1 m2 : cil_machdep) : bool :=
  Z.eqb (md_ptr_size m1) (md_ptr_size m2) &&
  Bool.eqb (md_big_endian m1) (md_big_endian m2) &&
  Bool.eqb (md_char_signed m1) (md_char_signed m2) &&
  Z.eqb (md_sizeof_short m1) (md_sizeof_short m2) &&
  Z.eqb (md_sizeof_int m1) (md_sizeof_int m2) &&
  Z.eqb (md_sizeof_long m1) (md_sizeof_long m2) &&
  Z.eqb (md_sizeof_longlong m1) (md_sizeof_longlong m2) &&
  Z.eqb (md_sizeof_float m1) (md_sizeof_float m2) &&
  Z.eqb (md_sizeof_double m1) (md_sizeof_double m2) &&
  Z.eqb (md_alignof_short m1) (md_alignof_short m2) &&
  Z.eqb (md_alignof_int m1) (md_alignof_int m2) &&
  Z.eqb (md_alignof_long m1) (md_alignof_long m2) &&
  Z.eqb (md_alignof_longlong m1) (md_alignof_longlong m2) &&
  Z.eqb (md_alignof_float m1) (md_alignof_float m2) &&
  Z.eqb (md_alignof_double m1) (md_alignof_double m2) &&
  Z.eqb (md_alignof_ptr m1) (md_alignof_ptr m2).

Definition compcert_target_cfg_eqb (c1 c2 : compcert_target_cfg) : bool :=
  Bool.eqb (cc_ptr64 c1) (cc_ptr64 c2) &&
  Bool.eqb (cc_big_endian c1) (cc_big_endian c2) &&
  Bool.eqb (cc_char_signed c1) (cc_char_signed c2) &&
  Z.eqb (cc_align_int64 c1) (cc_align_int64 c2) &&
  Z.eqb (cc_align_float64 c1) (cc_align_float64 c2).

Record field_desc : Type := mk_field_desc {
  fd_id : Z;
  fd_type : btype;
  fd_offset : Z;
  fd_is_bitfield : bool
}.

Record comp_desc : Type := mk_comp_desc {
  cd_id : Z;
  cd_is_struct : bool;
  cd_packed : bool;
  cd_sizeof : Z;
  cd_alignof : Z;
  cd_fields : list field_desc
}.

(* ========================================================================= *)
(* 3. Operators                                                              *)
(* ========================================================================= *)

Inductive bunop : Type :=
  | BNotbool
  | BNotint
  | BNeg
  | BAbsfloat.

Inductive bbinop : Type :=
  | BAdd
  | BSub
  | BMul
  | BDiv
  | BMod
  | BAnd
  | BOr
  | BXor
  | BShl
  | BShr
  | BEq
  | BNe
  | BLt
  | BGt
  | BLe
  | BGe.

Definition bunop_eqb (o1 o2 : bunop) : bool :=
  match o1, o2 with
  | BNotbool, BNotbool => true
  | BNotint, BNotint => true
  | BNeg, BNeg => true
  | BAbsfloat, BAbsfloat => true
  | _, _ => false
  end.

Definition bbinop_eqb (o1 o2 : bbinop) : bool :=
  match o1, o2 with
  | BAdd, BAdd => true
  | BSub, BSub => true
  | BMul, BMul => true
  | BDiv, BDiv => true
  | BMod, BMod => true
  | BAnd, BAnd => true
  | BOr, BOr => true
  | BXor, BXor => true
  | BShl, BShl => true
  | BShr, BShr => true
  | BEq, BEq => true
  | BNe, BNe => true
  | BLt, BLt => true
  | BGt, BGt => true
  | BLe, BLe => true
  | BGe, BGe => true
  | _, _ => false
  end.

(* ========================================================================= *)
(* 4. Normalized CIL AST (covering C99 functions, globals, volatile, casts)  *)
(* ========================================================================= *)

Inductive cil_expr : Type :=
  | CEConstInt (v : Z) (ty : btype)
  | CEConstLong (v : Z) (ty : btype)
  | CEConstFloat32 (bits : Z) (ty : btype)
  | CEConstFloat64 (bits : Z) (ty : btype)
  | CEVar (id : Z) (ty : btype)
  | CETemp (tid : Z) (ty : btype)
  | CEDeref (e : cil_expr) (ty : btype)
  | CEAddrof (e : cil_expr) (ty : btype)
  | CEUnop (op : bunop) (e : cil_expr) (ty : btype)
  | CEBinop (op : bbinop) (e1 e2 : cil_expr) (ty : btype)
  | CECast (e : cil_expr) (ty : btype)
  | CEField (e : cil_expr) (fid : Z) (ty : btype)
  | CESizeof (arg_ty : btype) (ty : btype)
  | CEAlignof (arg_ty : btype) (ty : btype)
  | CECond (c e1 e2 : cil_expr) (ty : btype)
  | CEBitfield (e : cil_expr) (fid : Z) (ty : btype)
  | CESideEffectHazard (code : Z) (ty : btype).

Inductive cil_lval : Type :=
  | CLVar (id : Z) (ty : btype)
  | CLDeref (e : cil_expr) (ty : btype)
  | CLField (base : cil_lval) (fid : Z) (ty : btype)
  | CLBitfield (base : cil_lval) (fid : Z) (ty : btype).

Definition cil_typeof (e : cil_expr) : btype :=
  match e with
  | CEConstInt _ ty
  | CEConstLong _ ty
  | CEConstFloat32 _ ty
  | CEConstFloat64 _ ty
  | CEVar _ ty
  | CETemp _ ty
  | CEDeref _ ty
  | CEAddrof _ ty
  | CEUnop _ _ ty
  | CEBinop _ _ _ ty
  | CECast _ ty
  | CEField _ _ ty
  | CESizeof _ ty
  | CEAlignof _ ty
  | CECond _ _ _ ty
  | CEBitfield _ _ ty
  | CESideEffectHazard _ ty => ty
  end.

Definition cil_lval_typeof (lv : cil_lval) : btype :=
  match lv with
  | CLVar _ ty
  | CLDeref _ ty
  | CLField _ _ ty
  | CLBitfield _ _ ty => ty
  end.

Fixpoint cil_lval_to_expr (lv : cil_lval) : cil_expr :=
  match lv with
  | CLVar id ty => CEVar id ty
  | CLDeref e ty => CEDeref e ty
  | CLField b fid ty => CEField (cil_lval_to_expr b) fid ty
  | CLBitfield b fid ty => CEBitfield (cil_lval_to_expr b) fid ty
  end.

Inductive cil_stmt : Type :=
  | CSSkip
  | CSAssign (lv : cil_lval) (rhs : cil_expr)
  | CSSetTemp (tid : Z) (rhs : cil_expr)
  | CSCall (ret : option Z) (fn_expr : cil_expr) (args : list cil_expr)
  | CSVolatileLoad (ret : Z) (addr : cil_expr) (ty : btype)
  | CSVolatileStore (addr : cil_expr) (rhs : cil_expr) (ty : btype)
  | CSSeq (s1 s2 : cil_stmt)
  | CSIf (cond : cil_expr) (s_then s_else : cil_stmt)
  | CSLoop (body incr : cil_stmt)
  | CSSwitch (cond : cil_expr) (cases : list (option Z * cil_stmt))
  | CSBreak
  | CSContinue
  | CSReturn (e : option cil_expr)
  | CSAsm (code : Z)
  | CSGoto (lbl : Z)
  | CSGnuExt (code : Z)
  | CSLabel (lbl : Z) (s : cil_stmt).

(* ========================================================================= *)
(* 5. CompCert Clight AST mirror (extractable, exact 1-to-1 with Clight.v)   *)
(* ========================================================================= *)

Inductive clight_expr : Type :=
  | KEConstInt (v : Z) (ty : btype)
  | KEConstLong (v : Z) (ty : btype)
  | KEConstFloat32 (bits : Z) (ty : btype)
  | KEConstFloat64 (bits : Z) (ty : btype)
  | KEVar (id : Z) (ty : btype)
  | KETemp (tid : Z) (ty : btype)
  | KEDeref (e : clight_expr) (ty : btype)
  | KEAddrof (e : clight_expr) (ty : btype)
  | KEUnop (op : bunop) (e : clight_expr) (ty : btype)
  | KEBinop (op : bbinop) (e1 e2 : clight_expr) (ty : btype)
  | KECast (e : clight_expr) (ty : btype)
  | KEField (e : clight_expr) (fid : Z) (ty : btype)
  | KESizeof (arg_ty : btype) (ty : btype)
  | KEAlignof (arg_ty : btype) (ty : btype).

Definition clight_typeof (e : clight_expr) : btype :=
  match e with
  | KEConstInt _ ty
  | KEConstLong _ ty
  | KEConstFloat32 _ ty
  | KEConstFloat64 _ ty
  | KEVar _ ty
  | KETemp _ ty
  | KEDeref _ ty
  | KEAddrof _ ty
  | KEUnop _ _ ty
  | KEBinop _ _ _ ty
  | KECast _ ty
  | KEField _ _ ty
  | KESizeof _ ty
  | KEAlignof _ ty => ty
  end.

Inductive clight_stmt : Type :=
  | KSSkip
  | KSAssign (lhs rhs : clight_expr)
  | KSSet (tid : Z) (rhs : clight_expr)
  | KSCall (ret : option Z) (fn_expr : clight_expr) (args : list clight_expr)
  | KSVolatileLoad (ret : Z) (addr : clight_expr) (ty : btype)
  | KSVolatileStore (addr : clight_expr) (rhs : clight_expr) (ty : btype)
  | KSSeq (s1 s2 : clight_stmt)
  | KSIf (cond : clight_expr) (s_then s_else : clight_stmt)
  | KSLoop (body incr : clight_stmt)
  | KSSwitch (cond : clight_expr) (cases : list (option Z * clight_stmt))
  | KSBreak
  | KSContinue
  | KSReturn (e : option clight_expr)
  | KSAsm (code : Z)
  | KSGoto (lbl : Z)
  | KSLabel (lbl : Z) (s : clight_stmt).

(* ========================================================================= *)
(* 6. Globals, initializers, functions, and programs                         *)
(* ========================================================================= *)

Inductive init_datum : Type :=
  | IDInt8 (v : Z)
  | IDInt16 (v : Z)
  | IDInt32 (v : Z)
  | IDInt64 (v : Z)
  | IDFloat32 (bits : Z)
  | IDFloat64 (bits : Z)
  | IDSpace (n : Z)
  | IDAddrof (sym : Z) (ofs : Z).

Definition init_datum_eqb (d1 d2 : init_datum) : bool :=
  match d1, d2 with
  | IDInt8 a, IDInt8 b => Z.eqb a b
  | IDInt16 a, IDInt16 b => Z.eqb a b
  | IDInt32 a, IDInt32 b => Z.eqb a b
  | IDInt64 a, IDInt64 b => Z.eqb a b
  | IDFloat32 a, IDFloat32 b => Z.eqb a b
  | IDFloat64 a, IDFloat64 b => Z.eqb a b
  | IDSpace a, IDSpace b => Z.eqb a b
  | IDAddrof s1 o1, IDAddrof s2 o2 => Z.eqb s1 s2 && Z.eqb o1 o2
  | _, _ => false
  end.

Fixpoint init_list_eqb (l1 l2 : list init_datum) : bool :=
  match l1, l2 with
  | nil, nil => true
  | d1 :: t1, d2 :: t2 => init_datum_eqb d1 d2 && init_list_eqb t1 t2
  | _, _ => false
  end.

Record global_var_desc : Type := mk_global_var_desc {
  gv_id : Z;
  gv_type : btype;
  gv_readonly : bool;
  gv_volatile : bool;
  gv_init : list init_datum
}.

Record cil_function : Type := mk_cil_function {
  cf_id : Z;
  cf_return : btype;
  cf_params : list (Z * btype);
  cf_vars : list (Z * btype);
  cf_body : cil_stmt
}.

Record clight_function : Type := mk_clight_function {
  kf_id : Z;
  kf_return : btype;
  kf_params : list (Z * btype);
  kf_vars : list (Z * btype);
  kf_temps : list (Z * btype);
  kf_body : clight_stmt
}.

Record cil_program : Type := mk_cil_program {
  cp_machdep : cil_machdep;
  cp_composites : list comp_desc;
  cp_globals : list global_var_desc;
  cp_functions : list cil_function;
  cp_main : Z
}.

Record clight_program : Type := mk_clight_program {
  kp_target : compcert_target_cfg;
  kp_composites : list comp_desc;
  kp_globals : list global_var_desc;
  kp_functions : list clight_function;
  kp_main : Z
}.

(* ========================================================================= *)
(* 7. Boolean equality reflection theorems                                   *)
(* ========================================================================= *)

Theorem bsignedness_eqb_eq : forall s1 s2,
  bsignedness_eqb s1 s2 = true <-> s1 = s2.
Proof.
  destruct s1, s2; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Theorem bintsize_eqb_eq : forall s1 s2,
  bintsize_eqb s1 s2 = true <-> s1 = s2.
Proof.
  destruct s1, s2; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Theorem bfloatsize_eqb_eq : forall s1 s2,
  bfloatsize_eqb s1 s2 = true <-> s1 = s2.
Proof.
  destruct s1, s2; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Theorem bunop_eqb_eq : forall o1 o2,
  bunop_eqb o1 o2 = true <-> o1 = o2.
Proof.
  destruct o1, o2; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Theorem bbinop_eqb_eq : forall o1 o2,
  bbinop_eqb o1 o2 = true <-> o1 = o2.
Proof.
  destruct o1, o2; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Theorem init_datum_eqb_eq : forall d1 d2,
  init_datum_eqb d1 d2 = true <-> d1 = d2.
Proof.
  destruct d1, d2; simpl; split; intro H;
    try discriminate;
    try (apply Z.eqb_eq in H; subst; reflexivity);
    try (inversion H; subst; apply Z.eqb_refl).
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
  - inversion H; subst. rewrite !Z.eqb_refl. reflexivity.
Qed.

Theorem init_list_eqb_eq : forall l1 l2,
  init_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|d1 t1 IH]; destruct l2 as [|d2 t2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H. destruct H as [Hd Ht].
    apply init_datum_eqb_eq in Hd. apply IH in Ht. subst. reflexivity.
  - inversion H; subst. rewrite andb_true_iff. split.
    + apply init_datum_eqb_eq. reflexivity.
    + apply IH. reflexivity.
Qed.

Fixpoint btype_eqb_refl (t : btype) : btype_eqb t t = true.
Proof.
  destruct t; simpl;
    repeat rewrite andb_true_iff;
    try exact eq_refl.
  - split; [split|].
    + destruct sz; reflexivity.
    + destruct sg; reflexivity.
    + apply Bool.eqb_reflx.
  - split; [destruct sg; reflexivity | apply Bool.eqb_reflx].
  - split; [destruct fsz; reflexivity | apply Bool.eqb_reflx].
  - split; [apply btype_eqb_refl | apply Bool.eqb_reflx].
  - split; [split; [apply btype_eqb_refl | apply Z.eqb_refl] | apply Bool.eqb_reflx].
  - split; [apply Z.eqb_refl | apply Bool.eqb_reflx].
  - split; [apply Z.eqb_refl | apply Bool.eqb_reflx].
  - split.
    + induction args as [|a tl IHa]; simpl; [reflexivity|].
      rewrite andb_true_iff. split; [apply btype_eqb_refl | apply IHa].
    + apply btype_eqb_refl.
Qed.

Lemma btype_eqb_true_eq : forall t1 t2,
  btype_eqb t1 t2 = true -> t1 = t2.
Proof.
  fix IH 1.
  intros t1 t2 H.
  destruct t1, t2; simpl in H; try discriminate; try reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 Hv].
    apply andb_true_iff in H1. destruct H1 as [Hsz Hsg].
    apply bintsize_eqb_eq in Hsz. apply bsignedness_eqb_eq in Hsg.
    apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hsg Hv].
    apply bsignedness_eqb_eq in Hsg. apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hf Hv].
    apply bfloatsize_eqb_eq in Hf. apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hp Hv].
    apply IH in Hp. apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 Hv].
    apply andb_true_iff in H1. destruct H1 as [He Hn].
    apply IH in He. apply Z.eqb_eq in Hn. apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hc Hv].
    apply Z.eqb_eq in Hc. apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hc Hv].
    apply Z.eqb_eq in Hc. apply Bool.eqb_prop in Hv. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Ha Hr].
    apply IH in Hr. subst.
    f_equal.
    revert args0 Ha.
    induction args as [|a1 tl1 IHa]; destruct args0 as [|a2 tl2]; simpl; intro Ha;
      try reflexivity; try discriminate.
    apply andb_true_iff in Ha. destruct Ha as [Hhd Htl].
    apply IH in Hhd. apply IHa in Htl. subst. reflexivity.
Qed.

Theorem btype_eqb_eq : forall t1 t2,
  btype_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intros t1 t2. split.
  - apply btype_eqb_true_eq.
  - intro H; subst; apply btype_eqb_refl.
Qed.

Theorem btype_list_eqb_eq : forall l1 l2,
  btype_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|x1 t1 IH]; destruct l2 as [|x2 t2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H. destruct H as [Hx Ht].
    apply btype_eqb_eq in Hx. apply IH in Ht. subst. reflexivity.
  - inversion H; subst. rewrite andb_true_iff. split; [apply btype_eqb_refl | apply IH; reflexivity].
Qed.

Theorem cil_machdep_eqb_eq : forall m1 m2,
  cil_machdep_eqb m1 m2 = true <-> m1 = m2.
Proof.
  intros [p1 be1 cs1 ss1 si1 sl1 sll1 sf1 sd1 as1 ai1 al1 all1 af1 ad1 ap1]
         [p2 be2 cs2 ss2 si2 sl2 sll2 sf2 sd2 as2 ai2 al2 all2 af2 ad2 ap2].
  unfold cil_machdep_eqb; simpl.
  split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    repeat match goal with
    | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
    end.
    subst. reflexivity.
  - inversion H; subst.
    repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; try apply Bool.eqb_reflx.
Qed.

Theorem compcert_target_cfg_eqb_eq : forall c1 c2,
  compcert_target_cfg_eqb c1 c2 = true <-> c1 = c2.
Proof.
  intros [p1 be1 cs1 ai1 af1] [p2 be2 cs2 ai2 af2].
  unfold compcert_target_cfg_eqb; simpl.
  split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    repeat match goal with
    | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
    end.
    subst. reflexivity.
  - inversion H; subst.
    repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; try apply Bool.eqb_reflx.
Qed.

(* ========================================================================= *)
(* 8. Tier A C99 helpers: initializer sizing/bounds, type completeness,      *)
(*    and read-only string literal descriptors                               *)
(* ========================================================================= *)

Definition ptr_max_unsigned (ptr64 : bool) : Z :=
  if ptr64 then 18446744073709551615 else 4294967295.

Definition init_datum_size (ptr64 : bool) (d : init_datum) : Z :=
  match d with
  | IDInt8 _ => 1
  | IDInt16 _ => 2
  | IDInt32 _ | IDFloat32 _ => 4
  | IDInt64 _ | IDFloat64 _ => 8
  | IDSpace n => Z.max n 0
  | IDAddrof _ _ => if ptr64 then 8 else 4
  end.

Fixpoint init_list_size (ptr64 : bool) (l : list init_datum) : Z :=
  match l with
  | nil => 0
  | d :: tl => init_datum_size ptr64 d + init_list_size ptr64 tl
  end.

Definition init_datum_wf (ptr64 : bool) (d : init_datum) : bool :=
  match d with
  | IDInt8 v => Z.leb (-128) v && Z.leb v 255
  | IDInt16 v => Z.leb (-32768) v && Z.leb v 65535
  | IDInt32 v => Z.leb (-2147483648) v && Z.leb v 4294967295
  | IDInt64 v => Z.leb (-9223372036854775808) v && Z.leb v 18446744073709551615
  | IDFloat32 b => Z.leb 0 b && Z.leb b 4294967295
  | IDFloat64 b => Z.leb 0 b && Z.leb b 18446744073709551615
  | IDSpace n => Z.geb n 0
  | IDAddrof sym ofs =>
      Z.gtb sym 0 && Z.leb 0 ofs && Z.leb ofs (ptr_max_unsigned ptr64)
  end.

Definition init_list_wf (ptr64 : bool) (l : list init_datum) : bool :=
  forallb (init_datum_wf ptr64) l.

Fixpoint btype_array_lens_nonneg (t : btype) : bool :=
  match t with
  | BTvoid => true
  | BTint _ _ _ => true
  | BTlong _ _ => true
  | BTfloat _ _ => true
  | BTpointer p _ => btype_array_lens_nonneg p
  | BTarray elem len _ => Z.geb len 0 && btype_array_lens_nonneg elem
  | BTstruct cid _ => Z.gtb cid 0
  | BTunion cid _ => Z.gtb cid 0
  | BTfunction args res =>
      (fix list_ok l :=
         match l with
         | nil => true
         | a :: tl => btype_array_lens_nonneg a && list_ok tl
         end) args && btype_array_lens_nonneg res
  end.

Fixpoint btype_complete_object (t : btype) : bool :=
  match t with
  | BTvoid => false
  | BTint _ _ _ => true
  | BTlong _ _ => true
  | BTfloat _ _ => true
  | BTpointer p _ => btype_array_lens_nonneg p
  | BTarray elem len _ => Z.gtb len 0 && btype_complete_object elem
  | BTstruct cid _ => Z.gtb cid 0
  | BTunion cid _ => Z.gtb cid 0
  | BTfunction _ _ => false
  end.

Definition btype_is_incomplete_array (t : btype) : bool :=
  match t with
  | BTarray elem len _ => Z.eqb len 0 && btype_complete_object elem
  | _ => false
  end.

Definition btype_return_ok (t : btype) : bool :=
  match t with
  | BTvoid => true
  | _ => btype_complete_object t
  end.

Definition byte_in_char_range (sg : bsignedness) (b : Z) : bool :=
  match sg with
  | BSigned => Z.leb (-128) b && Z.leb b 127
  | BUnsigned => Z.leb 0 b && Z.leb b 255
  end.

Fixpoint last_byte_is_zero (bs : list Z) : bool :=
  match bs with
  | nil => false
  | b :: nil => Z.eqb b 0
  | _ :: tl => last_byte_is_zero tl
  end.

Fixpoint strlit_bytes_of_init (l : list init_datum) : option (list Z) :=
  match l with
  | nil => Some nil
  | IDInt8 b :: tl =>
      match strlit_bytes_of_init tl with
      | Some bs => Some (b :: bs)
      | None => None
      end
  | _ :: _ => None
  end.

Definition wchar_in_i32s_range (w : Z) : bool :=
  Z.leb (-2147483648) w && Z.leb w 2147483647.

Fixpoint wstrlit_words_of_init (l : list init_datum) : option (list Z) :=
  match l with
  | nil => Some nil
  | IDInt32 w :: tl =>
      match wstrlit_words_of_init tl with
      | Some ws => Some (w :: ws)
      | None => None
      end
  | _ :: _ => None
  end.

Record strlit_desc : Type := mk_strlit_desc {
  sl_id : Z;
  sl_char_signed : bool;
  sl_bytes : list Z;
  sl_readonly : bool;
  sl_volatile : bool;
  sl_is_wide : bool
}.

Definition strlit_btype (sl : strlit_desc) : btype :=
  BTarray
    (BTint BI8 (if sl_char_signed sl then BSigned else BUnsigned) false)
    (Z.of_nat (length (sl_bytes sl)))
    (sl_volatile sl).

Definition strlit_init (sl : strlit_desc) : list init_datum :=
  map IDInt8 (sl_bytes sl).

Definition strlit_to_global (sl : strlit_desc) : global_var_desc :=
  mk_global_var_desc
    (sl_id sl)
    (strlit_btype sl)
    (sl_readonly sl)
    (sl_volatile sl)
    (strlit_init sl).

Fixpoint z_list_eqb (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | nil, nil => true
  | x1 :: t1, x2 :: t2 => Z.eqb x1 x2 && z_list_eqb t1 t2
  | _, _ => false
  end.

Definition strlit_desc_eqb (s1 s2 : strlit_desc) : bool :=
  Z.eqb (sl_id s1) (sl_id s2) &&
  Bool.eqb (sl_char_signed s1) (sl_char_signed s2) &&
  z_list_eqb (sl_bytes s1) (sl_bytes s2) &&
  Bool.eqb (sl_readonly s1) (sl_readonly s2) &&
  Bool.eqb (sl_volatile s1) (sl_volatile s2) &&
  Bool.eqb (sl_is_wide s1) (sl_is_wide s2).

Theorem init_datum_size_nonneg : forall ptr64 d,
  init_datum_size ptr64 d >= 0.
Proof.
  intros ptr64 d. destruct d; simpl; try destruct ptr64; lia.
Qed.

Theorem init_list_size_nonneg : forall ptr64 l,
  init_list_size ptr64 l >= 0.
Proof.
  intros ptr64 l. induction l as [|d tl IH]; simpl; [lia|].
  pose proof (init_datum_size_nonneg ptr64 d). lia.
Qed.

Theorem init_list_size_app : forall ptr64 l1 l2,
  init_list_size ptr64 (l1 ++ l2) =
  init_list_size ptr64 l1 + init_list_size ptr64 l2.
Proof.
  intros ptr64 l1 l2. induction l1 as [|d tl IH]; simpl; [lia|].
  rewrite IH. lia.
Qed.

Theorem strlit_bytes_of_init_map : forall bs,
  strlit_bytes_of_init (map IDInt8 bs) = Some bs.
Proof.
  induction bs as [|b tl IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Theorem strlit_bytes_of_init_inv : forall l bs,
  strlit_bytes_of_init l = Some bs -> l = map IDInt8 bs.
Proof.
  induction l as [|d tl IH]; intros bs H; simpl in H.
  - inversion H; subst. reflexivity.
  - destruct d; try discriminate.
    destruct (strlit_bytes_of_init tl) as [bs'|] eqn:E; [|discriminate].
    inversion H; subst. simpl. f_equal. apply IH. reflexivity.
Qed.

Theorem wstrlit_words_of_init_map : forall ws,
  wstrlit_words_of_init (map IDInt32 ws) = Some ws.
Proof.
  induction ws as [|w tl IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Theorem wstrlit_words_of_init_inv : forall l ws,
  wstrlit_words_of_init l = Some ws -> l = map IDInt32 ws.
Proof.
  induction l as [|d tl IH]; intros ws H; simpl in H.
  - inversion H; subst. reflexivity.
  - destruct d; try discriminate.
    destruct (wstrlit_words_of_init tl) as [ws'|] eqn:E; [|discriminate].
    inversion H; subst. simpl. f_equal. apply IH. reflexivity.
Qed.

Theorem last_byte_is_zero_spec : forall bs,
  last_byte_is_zero bs = true ->
  (length bs >= 1)%nat /\ nth_error bs (length bs - 1) = Some 0.
Proof.
  induction bs as [|b tl IH]; simpl; intro H; [discriminate|].
  destruct tl as [|b2 tl2].
  - apply Z.eqb_eq in H. subst. split; [lia | reflexivity].
  - apply IH in H. destruct H as [Hlen Hnth].
    split; [lia|].
    replace (S (length tl2) - 0)%nat with (S (length tl2))%nat by lia.
    simpl.
    replace (length tl2) with (S (length tl2) - 1)%nat by lia.
    exact Hnth.
Qed.

Theorem z_list_eqb_eq : forall l1 l2,
  z_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|x1 t1 IH]; destruct l2 as [|x2 t2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H. destruct H as [Hx Ht].
    apply Z.eqb_eq in Hx. apply IH in Ht. subst. reflexivity.
  - inversion H; subst. rewrite andb_true_iff.
    split; [apply Z.eqb_refl | apply IH; reflexivity].
Qed.

Theorem strlit_desc_eqb_eq : forall s1 s2,
  strlit_desc_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [id1 cs1 bs1 ro1 vo1 w1] [id2 cs2 bs2 ro2 vo2 w2].
  unfold strlit_desc_eqb; simpl.
  split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    repeat match goal with
    | H' : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H'
    | H' : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H'
    | H' : z_list_eqb _ _ = true |- _ => apply z_list_eqb_eq in H'
    end.
    subst. reflexivity.
  - inversion H; subst.
    repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; try apply Bool.eqb_reflx;
      try (apply z_list_eqb_eq; reflexivity).
Qed.

(* ========================================================================= *)
(* 9. Tier D bitfield descriptors and variadic function signatures           *)
(* ========================================================================= *)

Record battr : Type := mk_battr {
  ba_volatile : bool;
  ba_alignas : option Z
}.

Definition opt_z_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some z1, Some z2 => Z.eqb z1 z2
  | _, _ => false
  end.

Definition battr_eqb (a1 a2 : battr) : bool :=
  Bool.eqb (ba_volatile a1) (ba_volatile a2) &&
  opt_z_eqb (ba_alignas a1) (ba_alignas a2).

Definition battr_wf (a : battr) : bool :=
  match ba_alignas a with
  | None => true
  | Some n => Z.leb 0 n
  end.

Definition bitsize_bintsize (sz : bintsize) : Z :=
  match sz with
  | BI8 => 8
  | BI16 => 16
  | BI32 => 32
  | BIBool => 1
  end.

Definition bitsize_carrier_bintsize (sz : bintsize) : Z :=
  match sz with
  | BI8 => 8
  | BI16 => 16
  | BI32 => 32
  | BIBool => 8
  end.

Inductive bmember : Type :=
  | BMember_plain (id : Z) (ty : btype)
  | BMember_bitfield (id : Z) (sz : bintsize) (sg : bsignedness)
                     (a : battr) (w : Z) (padding : bool).

Definition bmember_eqb (m1 m2 : bmember) : bool :=
  match m1, m2 with
  | BMember_plain id1 ty1, BMember_plain id2 ty2 =>
      Z.eqb id1 id2 && btype_eqb ty1 ty2
  | BMember_bitfield id1 sz1 sg1 a1 w1 p1,
    BMember_bitfield id2 sz2 sg2 a2 w2 p2 =>
      Z.eqb id1 id2 &&
      bintsize_eqb sz1 sz2 &&
      bsignedness_eqb sg1 sg2 &&
      battr_eqb a1 a2 &&
      Z.eqb w1 w2 &&
      Bool.eqb p1 p2
  | _, _ => false
  end.

Definition bmember_name (m : bmember) : Z :=
  match m with
  | BMember_plain id _ => id
  | BMember_bitfield id _ _ _ _ _ => id
  end.

Definition bmember_type (m : bmember) : btype :=
  match m with
  | BMember_plain _ ty => ty
  | BMember_bitfield _ sz sg a w _ =>
      let sg' := if Z.ltb w (bitsize_bintsize sz) then BSigned else sg in
      BTint sz sg' (ba_volatile a)
  end.

Record bf_member_desc : Type := mk_bf_member_desc {
  bm_member : bmember;
  bm_byte_ofs : Z;
  bm_bit_ofs : Z
}.

Definition bf_member_desc_eqb (m1 m2 : bf_member_desc) : bool :=
  bmember_eqb (bm_member m1) (bm_member m2) &&
  Z.eqb (bm_byte_ofs m1) (bm_byte_ofs m2) &&
  Z.eqb (bm_bit_ofs m1) (bm_bit_ofs m2).

Fixpoint bf_member_list_eqb (l1 l2 : list bf_member_desc) : bool :=
  match l1, l2 with
  | nil, nil => true
  | m1 :: t1, m2 :: t2 => bf_member_desc_eqb m1 m2 && bf_member_list_eqb t1 t2
  | _, _ => false
  end.

Record bf_comp_desc : Type := mk_bf_comp_desc {
  bcd_id : Z;
  bcd_is_struct : bool;
  bcd_packed : bool;
  bcd_sizeof : Z;
  bcd_alignof : Z;
  bcd_members : list bf_member_desc
}.

Definition bf_comp_desc_eqb (c1 c2 : bf_comp_desc) : bool :=
  Z.eqb (bcd_id c1) (bcd_id c2) &&
  Bool.eqb (bcd_is_struct c1) (bcd_is_struct c2) &&
  Bool.eqb (bcd_packed c1) (bcd_packed c2) &&
  Z.eqb (bcd_sizeof c1) (bcd_sizeof c2) &&
  Z.eqb (bcd_alignof c1) (bcd_alignof c2) &&
  bf_member_list_eqb (bcd_members c1) (bcd_members c2).

Record bfunsig : Type := mk_bfunsig {
  bfs_id : Z;
  bfs_args : list btype;
  bfs_res : btype;
  bfs_vararg_fixed_arity : option Z
}.

Definition bfunsig_proto_eqb (s1 s2 : bfunsig) : bool :=
  btype_list_eqb (bfs_args s1) (bfs_args s2) &&
  btype_eqb (bfs_res s1) (bfs_res s2) &&
  opt_z_eqb (bfs_vararg_fixed_arity s1) (bfs_vararg_fixed_arity s2).

Definition bfunsig_eqb (s1 s2 : bfunsig) : bool :=
  Z.eqb (bfs_id s1) (bfs_id s2) &&
  bfunsig_proto_eqb s1 s2.

Definition is_c99_default_promoted_type (t : btype) : bool :=
  match t with
  | BTint BI32 _ false => true
  | BTlong _ false => true
  | BTfloat BF64 false => true
  | BTpointer _ false => true
  | BTarray _ _ false => true
  | _ => false
  end.

Theorem opt_z_eqb_eq : forall o1 o2,
  opt_z_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [z1|] [z2|]; simpl; split; intro H; try reflexivity; try discriminate.
  - apply Z.eqb_eq in H; subst; reflexivity.
  - inversion H; subst; apply Z.eqb_refl.
Qed.

Theorem battr_eqb_eq : forall a1 a2,
  battr_eqb a1 a2 = true <-> a1 = a2.
Proof.
  intros [v1 o1] [v2 o2]; unfold battr_eqb; simpl; split; intro H.
  - apply andb_true_iff in H; destruct H as [Hv Ho].
    apply Bool.eqb_prop in Hv; apply opt_z_eqb_eq in Ho; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split.
    + apply Bool.eqb_reflx.
    + apply opt_z_eqb_eq; reflexivity.
Qed.

Theorem bmember_eqb_eq : forall m1 m2,
  bmember_eqb m1 m2 = true <-> m1 = m2.
Proof.
  intros [id1 t1 | id1 sz1 sg1 a1 w1 p1] [id2 t2 | id2 sz2 sg2 a2 w2 p2];
    simpl; split; intro H; try discriminate.
  - apply andb_true_iff in H; destruct H as [Hid Ht].
    apply Z.eqb_eq in Hid; apply btype_eqb_eq in Ht; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split;
      [apply Z.eqb_refl | apply btype_eqb_refl].
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    apply Z.eqb_eq in H; apply bintsize_eqb_eq in H4;
    apply bsignedness_eqb_eq in H3; apply battr_eqb_eq in H2;
    apply Z.eqb_eq in H1; apply Bool.eqb_prop in H0; subst; reflexivity.
  - inversion H; subst; repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; try apply Bool.eqb_reflx;
      try (apply bintsize_eqb_eq; reflexivity);
      try (apply bsignedness_eqb_eq; reflexivity);
      try (apply battr_eqb_eq; reflexivity).
Qed.

Theorem bf_member_desc_eqb_eq : forall m1 m2,
  bf_member_desc_eqb m1 m2 = true <-> m1 = m2.
Proof.
  intros [mb1 bo1 bi1] [mb2 bo2 bi2]; unfold bf_member_desc_eqb; simpl; split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    apply bmember_eqb_eq in H; apply Z.eqb_eq in H1; apply Z.eqb_eq in H0; subst; reflexivity.
  - inversion H; subst; repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; apply bmember_eqb_eq; reflexivity.
Qed.

Theorem bf_member_list_eqb_eq : forall l1 l2,
  bf_member_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|x1 t1 IH]; destruct l2 as [|x2 t2]; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_true_iff in H; destruct H as [Hx Ht].
    apply bf_member_desc_eqb_eq in Hx; apply IH in Ht; subst; reflexivity.
  - inversion H; subst; rewrite andb_true_iff; split;
      [apply bf_member_desc_eqb_eq; reflexivity | apply IH; reflexivity].
Qed.

Theorem bf_comp_desc_eqb_eq : forall c1 c2,
  bf_comp_desc_eqb c1 c2 = true <-> c1 = c2.
Proof.
  intros [i1 s1 p1 sz1 al1 ms1] [i2 s2 p2 sz2 al2 ms2];
    unfold bf_comp_desc_eqb; simpl; split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    apply Z.eqb_eq in H; apply Bool.eqb_prop in H4; apply Bool.eqb_prop in H3;
    apply Z.eqb_eq in H2; apply Z.eqb_eq in H1; apply bf_member_list_eqb_eq in H0;
    subst; reflexivity.
  - inversion H; subst; repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl; try apply Bool.eqb_reflx;
      apply bf_member_list_eqb_eq; reflexivity.
Qed.

Theorem bfunsig_eqb_eq : forall s1 s2,
  bfunsig_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [i1 a1 r1 v1] [i2 a2 r2 v2];
    unfold bfunsig_eqb, bfunsig_proto_eqb; simpl; split; intro H.
  - repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    apply Z.eqb_eq in H; apply btype_list_eqb_eq in H0;
    apply btype_eqb_eq in H2; apply opt_z_eqb_eq in H1; subst; reflexivity.
  - inversion H; subst; repeat rewrite andb_true_iff; repeat split;
      try apply Z.eqb_refl;
      try (apply btype_list_eqb_eq; reflexivity);
      try apply btype_eqb_refl;
      apply opt_z_eqb_eq; reflexivity.
Qed.

Theorem bitsize_bintsize_pos : forall sz,
  0 < bitsize_bintsize sz /\ bitsize_bintsize sz <= bitsize_carrier_bintsize sz.
Proof.
  destruct sz; simpl; lia.
Qed.

Theorem is_c99_default_promoted_rejects_narrow_and_float32 : forall sg vol,
  is_c99_default_promoted_type (BTint BI8 sg vol) = false /\
  is_c99_default_promoted_type (BTint BI16 sg vol) = false /\
  is_c99_default_promoted_type (BTint BIBool sg vol) = false /\
  is_c99_default_promoted_type (BTfloat BF32 vol) = false /\
  is_c99_default_promoted_type BTvoid = false.
Proof.
  intros sg vol; repeat split; reflexivity.
Qed.
