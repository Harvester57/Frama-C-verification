(** * RteTypes: deep embedding of the post-CIL C fragment seen by RTE

    This module fixes the syntax that the Frama-C RTE generator
    ([plugins/rte/src/visit.ml], [plugins/rte/src/rte.ml]) traverses and
    the alarm language of the kernel ([src/kernel/services/ast_data/alarms.ml]):

    - integer kinds of the x86_64 LP64 machdep, [_Bool], bit-field
      destinations, enumerated types (with their compatible kind),
      [float] / [double], pointers, arrays (sized, zero-length, flexible),
      structs / unions (size and alignment), function types, typedefs;
    - post-CIL expressions, lvalues and offsets (explicit casts, typed
      binary operators, [&&] / [||] / [?:] already lowered to statements);
    - the [Alarms.alarm] ADT and the ACSL guard predicate AST that
      [Alarms.create_predicate] builds;
    - the RTE / kernel flag configuration and the undefined-behavior
      classes each flag guards;
    - the [quirks] record selecting the upstream behaviors refuted in
      [NegativeWitnesses.v] (all [true] = live upstream model, all
      [false] = verified generator).

    Upstream: Frama-C 35.0~~dev (Bromine), git 438c6df2c. *)

From Stdlib Require Import ZArith Bool List Lia QArith.
From compcert Require Import Floats.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Integer and floating kinds (x86_64 LP64)                                *)
(* ========================================================================= *)

Inductive ikind :=
  | IBool | IChar | ISChar | IUChar | IShort | IUShort
  | IInt | IUInt | ILong | IULong | ILongLong | IULongLong.

Inductive fkind := FFloat | FDouble.

Definition ikind_eqb (a b : ikind) : bool :=
  match a, b with
  | IBool, IBool | IChar, IChar | ISChar, ISChar | IUChar, IUChar
  | IShort, IShort | IUShort, IUShort | IInt, IInt | IUInt, IUInt
  | ILong, ILong | IULong, IULong | ILongLong, ILongLong
  | IULongLong, IULongLong => true
  | _, _ => false
  end.

Lemma ikind_eqb_eq : forall a b, ikind_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; congruence. Qed.

Definition fkind_eqb (a b : fkind) : bool :=
  match a, b with
  | FFloat, FFloat | FDouble, FDouble => true
  | _, _ => false
  end.

Definition ik_size (k : ikind) : Z :=
  match k with
  | IBool | IChar | ISChar | IUChar => 1
  | IShort | IUShort => 2
  | IInt | IUInt => 4
  | ILong | IULong | ILongLong | IULongLong => 8
  end.

(** [Cil.isSigned]: plain [char] is signed on x86_64. *)
Definition ik_signed (k : ikind) : bool :=
  match k with
  | IChar | ISChar | IShort | IInt | ILong | ILongLong => true
  | _ => false
  end.

Definition ik_bits (k : ikind) : Z := 8 * ik_size k.

Definition fk_size (f : fkind) : Z := match f with FFloat => 4 | FDouble => 8 end.

(** [Cil.min_signed_number], [Cil.max_signed_number],
    [Cil.max_unsigned_number]. *)
Definition min_signed (w : Z) : Z := - 2 ^ (w - 1).
Definition max_signed (w : Z) : Z := 2 ^ (w - 1) - 1.
Definition max_unsigned (w : Z) : Z := 2 ^ w - 1.

Definition rng_min (signed : bool) (w : Z) : Z := if signed then min_signed w else 0.
Definition rng_max (signed : bool) (w : Z) : Z :=
  if signed then max_signed w else max_unsigned w.

(** The C range of an integer kind ([_Bool] holds 0 and 1 only). *)
Definition ik_min (k : ikind) : Z :=
  match k with IBool => 0 | _ => rng_min (ik_signed k) (ik_bits k) end.
Definition ik_max (k : ikind) : Z :=
  match k with IBool => 1 | _ => rng_max (ik_signed k) (ik_bits k) end.

Definition in_range (lo hi z : Z) : bool := (lo <=? z) && (z <=? hi).

(** Two's-complement / modular reduction into [w] bits. *)
Definition wrap (signed : bool) (w z : Z) : Z :=
  let m := z mod 2 ^ w in
  if signed then (if 2 ^ (w - 1) <=? m then m - 2 ^ w else m) else m.

Lemma rng_min_le_max : forall s w, 1 <= w -> rng_min s w <= rng_max s w.
Proof.
  intros [] w Hw; unfold rng_min, rng_max, min_signed, max_signed, max_unsigned.
  - assert (0 < 2 ^ (w - 1)) by (apply Z.pow_pos_nonneg; lia). lia.
  - assert (0 < 2 ^ w) by (apply Z.pow_pos_nonneg; lia). lia.
Qed.

(* ========================================================================= *)
(* 2. Types                                                                   *)
(* ========================================================================= *)

(** Typedef names: [intptr_t] / [uintptr_t] are recognized by
    [Ast_types.C.is_intptr_t] / [is_uintptr_t] in [Rte.downcast_assertion]. *)
Inductive tname := NIntptr | NUintptr | NOther (id : Z).

Inductive typ :=
  | TVoid
  | TInt (k : ikind)
  | TBitfield (k : ikind) (w : Z)    (** bit-field destination of width [w] *)
  | TEnum (k : ikind)                (** enumerated type, compatible kind [k] *)
  | TFloat (f : fkind)
  | TPtr (t : typ)
  | TArray (t : typ) (n : option Z)  (** [None]: flexible array member *)
  | TComp (is_struct : bool) (size : Z) (align : Z)
  | TFun (arity : nat)
  | TNamed (n : tname) (t : typ).

(** [Ast_types.C.unroll]: removes typedefs. *)
Fixpoint unroll (t : typ) : typ :=
  match t with TNamed _ t' => unroll t' | _ => t end.

Lemma unroll_idem : forall t, unroll (unroll t) = unroll t.
Proof. induction t; simpl; auto. Qed.

Lemma unroll_not_named : forall t n u, unroll t <> TNamed n u.
Proof. induction t; simpl; intros; try discriminate; auto. Qed.

Fixpoint sizeof (t : typ) : Z :=
  match t with
  | TVoid => 1
  | TInt k | TBitfield k _ | TEnum k => ik_size k
  | TFloat f => fk_size f
  | TPtr _ => 8
  | TArray t (Some n) => Z.max 0 n * sizeof t
  | TArray _ None => 0
  | TComp _ s _ => Z.max 0 s
  | TFun _ => 1
  | TNamed _ t => sizeof t
  end.

Fixpoint alignof (t : typ) : Z :=
  match t with
  | TVoid => 1
  | TInt k | TBitfield k _ | TEnum k => ik_size k
  | TFloat f => fk_size f
  | TPtr _ => 8
  | TArray t _ => alignof t
  | TComp _ _ a => Z.max 1 a
  | TFun _ => 1
  | TNamed _ t => alignof t
  end.

Lemma sizeof_nonneg : forall t, 0 <= sizeof t.
Proof.
  induction t as [| k | k w | k | f | t IH | t IH [n|] | b s a | ar | nm t IH]; simpl;
    try (destruct k; simpl; lia); try (destruct f; simpl; lia); try lia;
    apply Z.mul_nonneg_nonneg; lia.
Qed.

Lemma sizeof_unroll : forall t, sizeof (unroll t) = sizeof t.
Proof. induction t; simpl; auto. Qed.

Lemma alignof_pos : forall t, 1 <= alignof t.
Proof.
  induction t; simpl; try (destruct k; simpl; lia); try (destruct f; simpl; lia); lia.
Qed.

(** Integer kind of an (unrolled) integer type; enumerated types count
    as their compatible kind (C99 6.2.5p17, 6.7.2.2p4). *)
Definition ty_int_kind (t : typ) : option ikind :=
  match unroll t with
  | TInt k | TBitfield k _ | TEnum k => Some k
  | _ => None
  end.

(** [Cil.bitsSizeOfBitfield]: the width of a bit-field type, the full
    size otherwise. *)
Definition bits_bf (t : typ) : Z :=
  match unroll t with
  | TBitfield _ w => w
  | t' => 8 * sizeof t'
  end.

Definition is_ptr (t : typ) : bool :=
  match unroll t with TPtr _ => true | _ => false end.

Definition is_fun (t : typ) : bool :=
  match unroll t with TFun _ => true | _ => false end.

Definition is_comp (t : typ) : bool :=
  match unroll t with TComp _ _ _ => true | _ => false end.

Definition is_intptr_name (t : typ) : bool :=
  match t with TNamed NIntptr _ | TNamed NUintptr _ => true | _ => false end.

Definition pointee (t : typ) : typ :=
  match unroll t with TPtr u => u | _ => TVoid end.

(* ========================================================================= *)
(* 3. Expressions, lvalues, offsets                                           *)
(* ========================================================================= *)

Record var := mkvar {
  vid : Z;
  vtype : typ;
  vglob : bool;
  vformal : bool;
  vtemp : bool;
  vaddrof : bool
}.

Inductive unop := Neg | BNot | LNot.

Inductive binop :=
  | PlusA | MinusA | Mult | Div | Mod | Shiftlt | Shiftrt
  | Lt | Gt | Le | Ge | Eq | Ne | BAnd | BXor | BOr
  | PlusPI | MinusPI.

Inductive exp :=
  | EConst (z : Z) (k : ikind)
  | EFConst32 (f : float32)
  | EFConst64 (f : float)
  | ELval (lv : lval)
  | ESizeOf (t : typ)
  | ESizeOfE (e : exp)
  | EAlignOf (t : typ)
  | EUnOp (op : unop) (e : exp) (t : typ)
  | EBinOp (op : binop) (e1 e2 : exp) (t : typ)
  | ECast (t : typ) (e : exp)
  | EAddrOf (lv : lval)
  | EStartOf (lv : lval)
with lval :=
  | LV (h : lhost) (o : offset)
with lhost :=
  | LVar (v : var)
  | LMem (e : exp)
with offset :=
  | ONo
  | OField (fty : typ) (foff : Z) (o : offset)
  | OIndex (i : exp) (o : offset).

Scheme exp_mut := Induction for exp Sort Prop
  with lval_mut := Induction for lval Sort Prop
  with lhost_mut := Induction for lhost Sort Prop
  with offset_mut := Induction for offset Sort Prop.

(** Type of an lvalue's host and of an offset applied to a type. *)
Fixpoint offset_type (t : typ) (o : offset) : typ :=
  match o with
  | ONo => t
  | OField fty _ o' => offset_type fty o'
  | OIndex _ o' =>
      match unroll t with
      | TArray bt _ => offset_type bt o'
      | _ => TVoid
      end
  end.

Fixpoint typeof (e : exp) : typ :=
  match e with
  | EConst _ k => TInt k
  | EFConst32 _ => TFloat FFloat
  | EFConst64 _ => TFloat FDouble
  | ELval lv => typeof_lval lv
  | ESizeOf _ | ESizeOfE _ | EAlignOf _ => TInt IULong
  | EUnOp _ _ t | EBinOp _ _ _ t => t
  | ECast t _ => t
  | EAddrOf lv => TPtr (typeof_lval lv)
  | EStartOf lv =>
      match unroll (typeof_lval lv) with
      | TArray bt _ => TPtr bt
      | t => TPtr t
      end
  end
with typeof_lval (lv : lval) : typ :=
  match lv with
  | LV (LVar v) o => offset_type (vtype v) o
  | LV (LMem e) o => offset_type (pointee (typeof e)) o
  end.

Definition typeof_lhost (h : lhost) : typ :=
  match h with LVar v => vtype v | LMem e => pointee (typeof e) end.

(* ========================================================================= *)
(* 4. Alarms (alarms.ml) and ACSL guard predicates                            *)
(* ========================================================================= *)

Inductive access := ForReading | ForWriting.
Inductive okind := OSigned | OUnsigned | OSignedDowncast | OUnsignedDowncast | OPointerDowncast.
Inductive bkind := Lower | Upper.

(** [Alarms.alarm], restricted to the constructors RTE emits. *)
Inductive alarm :=
  | ADivByZero (e : exp)
  | AMemAccess (lv : lval) (a : access)
  | AIndexBound (i : exp) (sz : option Z)     (** [None]: [0 <= i]; [Some n]: [i < n] *)
  | AInvalidShift (e : exp) (ub : option Z)   (** [0 <= e] and [e < ub] *)
  | AOverflow (k : okind) (e : exp) (n : Z) (b : bkind)
  | AFloatToInt (e : exp) (n : Z) (b : bkind)
  | AUninitialized (lv : lval)
  | AIsNanOrInf (e : exp) (fk : fkind)
  | AIsNan (e : exp) (fk : fkind)
  | AFunctionPointer (e : exp) (nargs : nat)
  | AInvalidBool (lv : lval)
  | AInvalidPointer (e : exp)
  | AUnalignedPointer (e : exp) (t : typ).

(** ACSL terms used by [create_predicate]:
    - [TmC e]: the C value of [e] ([Logic_utils.expr_to_term ~coerce:`Always]);
    - [TmMath e]: [overflowed_expr_to_term e], the top operator of [e]
      read in mathematical (integer or real) arithmetic;
    - [TmRaw e]: non-raising raw evaluation of the top operation of [e]
      (used to read a [_Bool] lvalue's stored integer without raising
      [UB_bool]);
    - [TmZ n]: an integer constant;
    - [TmUintptr e]: [(uintptr_t)e]. *)
Inductive term :=
  | TmC (e : exp)
  | TmMath (e : exp)
  | TmRaw (e : exp)
  | TmZ (z : Z)
  | TmUintptr (e : exp).

Inductive rel := RLt | RLe | REq | RNe.

Inductive pred :=
  | PTrue
  | PRel (r : rel) (t1 t2 : term)
  | PAnd (p q : pred)
  | POr (p q : pred)
  | PNot (p : pred)
  | PValid (lv : lval)
  | PValidRead (lv : lval)
  | PInitialized (lv : lval)
  | PIsFinite (e : exp) (fk : fkind)
  | PIsNaN (e : exp) (fk : fkind)
  | PValidFunction (e : exp) (nargs : nat)
  | PObjectPointerOrNull (e : exp)
  | PAligned (e : exp) (a : Z).

(** Index of the short name of [Alarms.get_name] printed in
    [assert rte: <name>: ...] (0 [division_by_zero], 1 [mem_access],
    2 [index_bound], 3 [shift], 4 [signed_overflow], 5 [unsigned_overflow],
    6 [signed_downcast], 7 [unsigned_downcast], 8 [pointer_downcast],
    9 [float_to_int], 10 [initialization], 11 [is_nan_or_infinite],
    12 [is_nan], 13 [function_pointer], 14 [bool_value], 15 [pointer_value],
    16 [pointer_alignment]). *)
Definition alarm_code (a : alarm) : Z :=
  match a with
  | ADivByZero _ => 0
  | AMemAccess _ _ => 1
  | AIndexBound _ _ => 2
  | AInvalidShift _ _ => 3
  | AOverflow OSigned _ _ _ => 4
  | AOverflow OUnsigned _ _ _ => 5
  | AOverflow OSignedDowncast _ _ _ => 6
  | AOverflow OUnsignedDowncast _ _ _ => 7
  | AOverflow OPointerDowncast _ _ _ => 8
  | AFloatToInt _ _ _ => 9
  | AUninitialized _ => 10
  | AIsNanOrInf _ _ => 11
  | AIsNan _ _ => 12
  | AFunctionPointer _ _ => 13
  | AInvalidBool _ => 14
  | AInvalidPointer _ => 15
  | AUnalignedPointer _ _ => 16
  end.

(* ========================================================================= *)
(* 5. Flags and undefined-behavior classes                                    *)
(* ========================================================================= *)

(** [Flags.t] of [plugins/rte/src/flags.ml] plus [-safe-arrays] and the
    [-warn-special-float] mode ([f_nan_only]: [nan] instead of [non-finite]). *)
Record flags := mkflags {
  f_remove_trivial : bool;
  f_initialized : bool;
  f_mem_access : bool;
  f_div_mod : bool;
  f_shift : bool;
  f_left_shift_negative : bool;
  f_right_shift_negative : bool;
  f_signed_overflow : bool;
  f_unsigned_overflow : bool;
  f_signed_downcast : bool;
  f_unsigned_downcast : bool;
  f_pointer_downcast : bool;
  f_float_to_int : bool;
  f_finite_float : bool;
  f_pointer_call : bool;
  f_pointer_alignment : bool;
  f_pointer_value : bool;
  f_bool_value : bool;
  f_safe_arrays : bool;
  f_nan_only : bool
}.

(** Frama-C defaults ([-rte] alone). *)
Definition flags_default : flags :=
  mkflags true false true true true true false true false false false true true
          true true true false true true false.

(** Every check on ([Flags.all] with [-safe-arrays]). *)
Definition flags_all : flags :=
  mkflags true true true true true true true true true true true true true
          true true true true true true false.

(** [-rte-trivial-annotations]: same checks, trivial alarms kept. *)
Definition with_trivial (fl : flags) : flags :=
  {| f_remove_trivial := false; f_initialized := f_initialized fl;
     f_mem_access := f_mem_access fl; f_div_mod := f_div_mod fl;
     f_shift := f_shift fl; f_left_shift_negative := f_left_shift_negative fl;
     f_right_shift_negative := f_right_shift_negative fl;
     f_signed_overflow := f_signed_overflow fl; f_unsigned_overflow := f_unsigned_overflow fl;
     f_signed_downcast := f_signed_downcast fl; f_unsigned_downcast := f_unsigned_downcast fl;
     f_pointer_downcast := f_pointer_downcast fl; f_float_to_int := f_float_to_int fl;
     f_finite_float := f_finite_float fl; f_pointer_call := f_pointer_call fl;
     f_pointer_alignment := f_pointer_alignment fl; f_pointer_value := f_pointer_value fl;
     f_bool_value := f_bool_value fl; f_safe_arrays := f_safe_arrays fl;
     f_nan_only := f_nan_only fl |}.

(** Pointwise order on the check flags (trivial removal and the
    special-float mode fixed). *)
Definition flags_le (a b : flags) : Prop :=
  f_remove_trivial a = f_remove_trivial b /\ f_nan_only a = f_nan_only b /\
  f_safe_arrays a = f_safe_arrays b /\
  (f_initialized a = true -> f_initialized b = true) /\
  (f_mem_access a = true -> f_mem_access b = true) /\
  (f_div_mod a = true -> f_div_mod b = true) /\
  (f_shift a = true -> f_shift b = true) /\
  (f_left_shift_negative a = true -> f_left_shift_negative b = true) /\
  (f_right_shift_negative a = true -> f_right_shift_negative b = true) /\
  (f_signed_overflow a = true -> f_signed_overflow b = true) /\
  (f_unsigned_overflow a = true -> f_unsigned_overflow b = true) /\
  (f_signed_downcast a = true -> f_signed_downcast b = true) /\
  (f_unsigned_downcast a = true -> f_unsigned_downcast b = true) /\
  (f_pointer_downcast a = true -> f_pointer_downcast b = true) /\
  (f_float_to_int a = true -> f_float_to_int b = true) /\
  (f_finite_float a = true -> f_finite_float b = true) /\
  (f_pointer_call a = true -> f_pointer_call b = true) /\
  (f_pointer_alignment a = true -> f_pointer_alignment b = true) /\
  (f_pointer_value a = true -> f_pointer_value b = true) /\
  (f_bool_value a = true -> f_bool_value b = true).

(** Undefined behavior (C99) and the implementation-defined or
    non-finite events the kernel's [-warn-*] options turn into errors. *)
Inductive ub :=
  | UB_div_zero          (** 6.5.5p5 *)
  | UB_signed_overflow   (** 6.5p5, 6.5.5p6, 6.5.7p4 *)
  | UB_unsigned_overflow (** wrap-around, [-warn-unsigned-overflow] *)
  | UB_shift             (** 6.5.7p3: negative or too large count *)
  | UB_shift_neg_left    (** 6.5.7p4: negative left operand of [<<] *)
  | UB_shift_neg_right   (** 6.5.7p5: implementation-defined *)
  | UB_signed_downcast   (** 6.3.1.3p3: implementation-defined *)
  | UB_unsigned_downcast (** [-warn-unsigned-downcast] *)
  | UB_pointer_downcast  (** 6.3.2.3p6 *)
  | UB_float_to_int      (** 6.3.1.4p1 *)
  | UB_mem               (** 6.5.3.2p4, 6.5.6p8: invalid access *)
  | UB_align             (** 6.3.2.3p7 *)
  | UB_uninit            (** 6.3.2.1p2, J.2 indeterminate value *)
  | UB_bool              (** trap representation of [_Bool] *)
  | UB_fptr              (** 6.5.2.2p9 *)
  | UB_pointer_value     (** 6.5.6p8 pointer arithmetic out of the object *)
  | UB_special_float.    (** NaN or infinity produced, [-warn-special-float] *)

Definition ub_enabled (fl : flags) (k : ub) : bool :=
  match k with
  | UB_div_zero => f_div_mod fl
  | UB_signed_overflow => f_signed_overflow fl
  | UB_unsigned_overflow => f_unsigned_overflow fl
  | UB_shift => f_shift fl
  | UB_shift_neg_left => f_left_shift_negative fl
  | UB_shift_neg_right => f_right_shift_negative fl
  | UB_signed_downcast => f_signed_downcast fl
  | UB_unsigned_downcast => f_unsigned_downcast fl
  | UB_pointer_downcast => f_pointer_downcast fl
  | UB_float_to_int => f_float_to_int fl
  | UB_mem => f_mem_access fl
  | UB_align => f_pointer_alignment fl
  | UB_uninit => f_initialized fl
  | UB_bool => f_bool_value fl
  | UB_fptr => f_pointer_call fl
  | UB_pointer_value => f_pointer_value fl
  | UB_special_float => f_finite_float fl
  end.

(** Events that are not C99 undefined behavior are only errors when the
    corresponding warning is enabled. *)
Definition ub_is_c99 (k : ub) : bool :=
  match k with
  | UB_unsigned_overflow | UB_shift_neg_right | UB_signed_downcast
  | UB_unsigned_downcast | UB_pointer_downcast | UB_special_float => false
  | _ => true
  end.

Lemma ub_enabled_mono : forall a b k, flags_le a b -> ub_enabled a k = true -> ub_enabled b k = true.
Proof. intros a b k H; unfold flags_le in H; destruct k; simpl; tauto. Qed.

(* ========================================================================= *)
(* 6. Upstream quirks                                                         *)
(* ========================================================================= *)

(** One switch per live defect ([../diff/live/]); see [NegativeWitnesses.v]. *)
Record quirks := mkquirks {
  q_f2i_raw_dst : bool;        (** #192: [rte.ml:359] matches [ty.tnode] unrolled on one side only *)
  q_f2i_no_enum : bool;        (** #193: [visit.ml:341] ignores [TEnum] destinations *)
  q_f2i_real_pred : bool;      (** #194: [alarms.ml:594] reads float operations as exact reals *)
  q_zero_len_no_valid : bool;  (** #195: [rte.ml:31,88] no fallback for zero-length arrays of variables *)
  q_shift_ge : bool;           (** #196: [rte.ml:312] [>=] instead of [>] *)
  q_shift_crash : bool         (** #197: [rte.ml:312] [Z.Overflow] for counts [>= 2^62] *)
}.

Definition q_upstream : quirks := mkquirks true true true true true true.
Definition q_verified : quirks := mkquirks false false false false false false.

(** OCaml's [max_int] on 64-bit: [Z.to_int] raises [Z.Overflow] above it;
    [Fclib.Z.shift_left_z] calls [Z.to_int] on the count. *)
Definition ocaml_max_int : Z := 2 ^ 62 - 1.
