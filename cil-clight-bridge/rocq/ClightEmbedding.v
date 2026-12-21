(** * ClightEmbedding: Direct structural embedding of CilBridgeTypes ASTs
      into upstream CompCert 3.18 Clight expressions and statements.

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors. *)

From Stdlib Require Import ZArith List Lia.
From compcert.lib Require Import Integers Floats Coqlib.
From compcert.common Require Import AST Errors.
From compcert.x86_64 Require Import Archi.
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
  | KSLabel l s1 => Clight.Slabel (pos_of_z l) (to_clight_stmt s1)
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
  | CSLabel l s1 => Clight.Slabel (pos_of_z l) (cil_to_clight_stmt s1)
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

(* ========================================================================= *)
(* 2. CompCert 3.18 AST.init_data and AST.globvar embedding (Tier A C99)     *)
(* ========================================================================= *)

Definition to_init_data (d : init_datum) : AST.init_data :=
  match d with
  | IDInt8 v => AST.Init_int8 (Int.repr v)
  | IDInt16 v => AST.Init_int16 (Int.repr v)
  | IDInt32 v => AST.Init_int32 (Int.repr v)
  | IDInt64 v => AST.Init_int64 (Int64.repr v)
  | IDFloat32 b => AST.Init_float32 (Float32.of_bits (Int.repr b))
  | IDFloat64 b => AST.Init_float64 (Float.of_bits (Int64.repr b))
  | IDSpace n => AST.Init_space n
  | IDAddrof sym ofs => AST.Init_addrof (pos_of_z sym) (Ptrofs.repr ofs)
  end.

Definition to_init_data_list (l : list init_datum) : list AST.init_data :=
  map to_init_data l.

Definition to_globvar (g : global_var_desc) : AST.globvar Ctypes.type :=
  {| AST.gvar_info := to_ctype (gv_type g);
     AST.gvar_init := to_init_data_list (gv_init g);
     AST.gvar_readonly := gv_readonly g;
     AST.gvar_volatile := gv_volatile g |}.

Definition to_strlit_globvar (sl : strlit_desc) : AST.globvar Ctypes.type :=
  to_globvar (strlit_to_global sl).

Theorem ptr_max_unsigned_compcert :
  ptr_max_unsigned Archi.ptr64 = Ptrofs.max_unsigned.
Proof.
  unfold ptr_max_unsigned, Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize,
         Wordsize_Ptrofs.wordsize.
  change Archi.ptr64 with true.
  reflexivity.
Qed.

Theorem to_init_data_size_agree : forall d,
  init_datum_size Archi.ptr64 d = AST.init_data_size (to_init_data d).
Proof.
  intro d. destruct d; simpl; reflexivity.
Qed.

Theorem to_init_data_list_size_agree : forall l,
  init_list_size Archi.ptr64 l = AST.init_data_list_size (to_init_data_list l).
Proof.
  induction l as [|d tl IH]; simpl; [reflexivity|].
  rewrite to_init_data_size_agree, IH. reflexivity.
Qed.

Theorem to_globvar_extern_array : forall id elem ro vol,
  to_globvar (mk_global_var_desc id (BTarray elem 0 false) ro vol nil) =
  AST.mkglobvar (Ctypes.Tarray (to_ctype elem) 0 Ctypes.noattr) nil ro vol.
Proof.
  intros id elem ro vol. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. CompCert 3.18 Bitfield & Variadic Calling-Convention Embeddings (D1/D2)*)
(* ========================================================================= *)

Definition to_opt_n (oz : option Z) : option N :=
  match oz with
  | None => None
  | Some z => Some (Z.to_N z)
  end.

Definition to_cattr (a : battr) : Ctypes.attr :=
  {| Ctypes.attr_volatile := ba_volatile a;
     Ctypes.attr_alignas := to_opt_n (ba_alignas a) |}.

Definition to_cmember (m : bmember) : Ctypes.member :=
  match m with
  | BMember_plain id ty =>
      Ctypes.Member_plain (pos_of_z id) (to_ctype ty)
  | BMember_bitfield id sz sg a w pad =>
      Ctypes.Member_bitfield (pos_of_z id) (to_intsize sz)
        (to_signedness sg) (to_cattr a) w pad
  end.

Definition to_cmembers (ms : list bf_member_desc) : Ctypes.members :=
  map (fun d => to_cmember (bm_member d)) ms.

Definition to_callconv (va : option Z) : AST.calling_convention :=
  match va with
  | Some n => AST.mkcallconv (Some n) false false
  | None => AST.cc_default
  end.

Definition to_ctype_funsig (s : bfunsig) : Ctypes.type :=
  Ctypes.Tfunction (map to_ctype (bfs_args s)) (to_ctype (bfs_res s))
    (to_callconv (bfs_vararg_fixed_arity s)).

Fixpoint cil_to_clight_expr_bf (e : cil_expr) : Clight.expr :=
  match e with
  | CEConstInt v ty => Clight.Econst_int (Int.repr v) (to_ctype ty)
  | CEConstLong v ty => Clight.Econst_long (Int64.repr v) (to_ctype ty)
  | CEConstFloat32 b ty => Clight.Econst_single (Float32.of_bits (Int.repr b)) (to_ctype ty)
  | CEConstFloat64 b ty => Clight.Econst_float (Float.of_bits (Int64.repr b)) (to_ctype ty)
  | CEVar id ty => Clight.Evar (pos_of_z id) (to_ctype ty)
  | CETemp tid ty => Clight.Etempvar (pos_of_z tid) (to_ctype ty)
  | CEDeref a ty => Clight.Ederef (cil_to_clight_expr_bf a) (to_ctype ty)
  | CEAddrof a ty => Clight.Eaddrof (cil_to_clight_expr_bf a) (to_ctype ty)
  | CEUnop op a ty => Clight.Eunop (to_clight_unop op) (cil_to_clight_expr_bf a) (to_ctype ty)
  | CEBinop op a b ty =>
      Clight.Ebinop (to_clight_binop op) (cil_to_clight_expr_bf a) (cil_to_clight_expr_bf b) (to_ctype ty)
  | CECast a ty => Clight.Ecast (cil_to_clight_expr_bf a) (to_ctype ty)
  | CEField a fid ty => Clight.Efield (cil_to_clight_expr_bf a) (pos_of_z fid) (to_ctype ty)
  | CEBitfield a fid ty => Clight.Efield (cil_to_clight_expr_bf a) (pos_of_z fid) (to_ctype ty)
  | CESizeof a ty => Clight.Esizeof (to_ctype a) (to_ctype ty)
  | CEAlignof a ty => Clight.Ealignof (to_ctype a) (to_ctype ty)
  | CECond _ _ _ ty | CESideEffectHazard _ ty =>
      Clight.Econst_int Int.zero (to_ctype ty)
  end.

Fixpoint cil_to_clight_stmt_bf (s : cil_stmt) : Clight.statement :=
  match s with
  | CSSkip => Clight.Sskip
  | CSAssign lv r =>
      Clight.Sassign (cil_to_clight_expr_bf (cil_lval_to_expr lv)) (cil_to_clight_expr_bf r)
  | CSSetTemp t r => Clight.Sset (pos_of_z t) (cil_to_clight_expr_bf r)
  | CSCall ret fn args =>
      Clight.Scall (option_map pos_of_z ret) (cil_to_clight_expr_bf fn)
        (map cil_to_clight_expr_bf args)
  | CSVolatileLoad r addr ty =>
      Clight.Sbuiltin (Some (pos_of_z r)) (AST.EF_vload (chunk_of_btype ty))
        [Ctypes.Tpointer (to_ctype ty) Ctypes.noattr] [cil_to_clight_expr_bf addr]
  | CSVolatileStore addr rhs ty =>
      Clight.Sbuiltin None (AST.EF_vstore (chunk_of_btype ty))
        [Ctypes.Tpointer (to_ctype ty) Ctypes.noattr; to_ctype ty]
        [cil_to_clight_expr_bf addr; cil_to_clight_expr_bf rhs]
  | CSSeq s1 s2 => Clight.Ssequence (cil_to_clight_stmt_bf s1) (cil_to_clight_stmt_bf s2)
  | CSIf c t f =>
      Clight.Sifthenelse (cil_to_clight_expr_bf c)
        (cil_to_clight_stmt_bf t) (cil_to_clight_stmt_bf f)
  | CSLoop b i => Clight.Sloop (cil_to_clight_stmt_bf b) (cil_to_clight_stmt_bf i)
  | CSSwitch c cs =>
      Clight.Sswitch (cil_to_clight_expr_bf c)
        ((fix to_ls l :=
            match l with
            | nil => Clight.LSnil
            | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt_bf b) (to_ls tl)
            end) cs)
  | CSBreak => Clight.Sbreak
  | CSContinue => Clight.Scontinue
  | CSReturn oe => Clight.Sreturn (option_map cil_to_clight_expr_bf oe)
  | CSAsm _ | CSGnuExt _ => Clight.Sskip
  | CSGoto l => Clight.Sgoto (pos_of_z l)
  | CSLabel l s1 => Clight.Slabel (pos_of_z l) (cil_to_clight_stmt_bf s1)
  end.

Theorem cil_to_clight_expr_bf_typeof : forall e,
  Clight.typeof (cil_to_clight_expr_bf e) = to_ctype (cil_typeof e).
Proof.
  destruct e; reflexivity.
Qed.

Theorem to_bitsize_intsize : forall sz,
  bitsize_bintsize sz = Ctypes.bitsize_intsize (to_intsize sz).
Proof.
  destruct sz; reflexivity.
Qed.

Theorem to_bitsize_carrier : forall sz,
  bitsize_carrier_bintsize sz = Cop.bitsize_carrier (to_intsize sz).
Proof.
  destruct sz; reflexivity.
Qed.

Theorem to_cmember_name : forall m,
  Ctypes.name_member (to_cmember m) = pos_of_z (bmember_name m).
Proof.
  destruct m; reflexivity.
Qed.

Theorem to_cmember_bitfield_type : forall id sz sg a w pad,
  Ctypes.type_member (to_cmember (BMember_bitfield id sz sg a w pad)) =
  Ctypes.Tint (to_intsize sz)
    (to_signedness (if Z.ltb w (bitsize_bintsize sz) then BSigned else sg))
    (to_cattr a).
Proof.
  intros id sz sg a w pad; simpl.
  rewrite <- to_bitsize_intsize.
  destruct (Coqlib.zlt w (bitsize_bintsize sz)) as [Hlt | Hge];
    destruct (Z.ltb w (bitsize_bintsize sz)) eqn:Elt.
  - reflexivity.
  - apply Z.ltb_ge in Elt; lia.
  - apply Z.ltb_lt in Elt; lia.
  - reflexivity.
Qed.

Theorem to_cmember_type_no_alignas : forall m,
  match m with
  | BMember_plain _ _ => True
  | BMember_bitfield _ _ _ a _ _ => ba_alignas a = None
  end ->
  Ctypes.type_member (to_cmember m) = to_ctype (bmember_type m).
Proof.
  intros [id ty | id sz sg [v al] w pad] H; simpl in *; [reflexivity|].
  subst al.
  rewrite <- to_bitsize_intsize.
  destruct (Coqlib.zlt w (bitsize_bintsize sz)) as [Hlt | Hge];
    destruct (Z.ltb w (bitsize_bintsize sz)) eqn:Elt;
    try reflexivity;
    [apply Z.ltb_ge in Elt; lia | apply Z.ltb_lt in Elt; lia].
Qed.

Theorem to_cmember_layout_zero_bitfield : forall cce id sz sg a w pad,
  0 < w <= bitsize_bintsize sz ->
  Ctypes.layout_field cce 0 (to_cmember (BMember_bitfield id sz sg a w pad)) =
  Errors.OK (0, Ctypes.Bits (to_intsize sz) (to_signedness sg) 0 w).
Proof.
  intros cce id sz sg a w pad [Hw0 Hwmax].
  simpl; rewrite <- to_bitsize_intsize.
  destruct (Coqlib.zle w 0); [lia|].
  destruct (Coqlib.zlt (bitsize_bintsize sz) w); [lia|].
  assert (Hbs : 0 < Ctypes.bitalignof_intsize (to_intsize sz) /\
                bitsize_bintsize sz <= Ctypes.bitalignof_intsize (to_intsize sz)).
  { destruct sz; simpl; lia. }
  assert (Hfl : Coqlib.floor 0 (Ctypes.bitalignof_intsize (to_intsize sz)) = 0).
  { unfold Coqlib.floor; rewrite Z.div_0_l by lia; lia. }
  rewrite Hfl; simpl.
  destruct (Coqlib.zle w (Ctypes.bitalignof_intsize (to_intsize sz))); [reflexivity | lia].
Qed.

Theorem to_cmember_field_offset_head : forall cce id sz sg a w pad ms,
  0 < w <= bitsize_bintsize sz ->
  Ctypes.field_offset cce (pos_of_z id)
    (to_cmember (BMember_bitfield id sz sg a w pad) :: ms) =
  Errors.OK (0, Ctypes.Bits (to_intsize sz) (to_signedness sg) 0 w).
Proof.
  intros cce id sz sg a w pad ms Hw.
  unfold Ctypes.field_offset; cbn [Ctypes.field_offset_rec Ctypes.name_member to_cmember].
  rewrite Coqlib.peq_true.
  exact (to_cmember_layout_zero_bitfield cce id sz sg a w pad Hw).
Qed.

Theorem to_cmember_union_field_offset_head : forall cce id sz sg a w pad ms,
  0 < w <= bitsize_bintsize sz ->
  Ctypes.union_field_offset cce (pos_of_z id)
    (to_cmember (BMember_bitfield id sz sg a w pad) :: ms) =
  Errors.OK (0, Ctypes.Bits (to_intsize sz) (to_signedness sg) 0 w).
Proof.
  intros cce id sz sg a w pad ms Hw.
  cbn [Ctypes.union_field_offset Ctypes.name_member to_cmember].
  rewrite Coqlib.peq_true.
  exact (to_cmember_layout_zero_bitfield cce id sz sg a w pad Hw).
Qed.

Theorem to_callconv_none :
  to_callconv None = AST.cc_default.
Proof.
  reflexivity.
Qed.

Theorem to_callconv_vararg : forall n,
  AST.cc_vararg (to_callconv (Some n)) = Some n /\
  AST.cc_unproto (to_callconv (Some n)) = false /\
  AST.cc_structret (to_callconv (Some n)) = false.
Proof.
  intro n; repeat split; reflexivity.
Qed.

Theorem to_ctype_funsig_classify_fun : forall s,
  Cop.classify_fun (to_ctype_funsig s) =
  Cop.fun_case_f (map to_ctype (bfs_args s)) (to_ctype (bfs_res s))
    (to_callconv (bfs_vararg_fixed_arity s)).
Proof.
  intro s; reflexivity.
Qed.

Theorem to_ctype_funsig_ptr_classify_fun : forall s,
  Cop.classify_fun (Ctypes.Tpointer (to_ctype_funsig s) Ctypes.noattr) =
  Cop.fun_case_f (map to_ctype (bfs_args s)) (to_ctype (bfs_res s))
    (to_callconv (bfs_vararg_fixed_arity s)).
Proof.
  intro s; reflexivity.
Qed.
