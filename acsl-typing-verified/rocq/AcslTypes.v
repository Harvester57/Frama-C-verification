(* AcslTypes.v -- Stage 40 (AcslTyping_core).

   C types and ACSL logic types as seen by the Frama-C kernel ACSL
   typechecker (src/kernel/services/ast_queries/logic_typing.ml,
   logic_utils.ml, logic_const.ml) on the default x86_64 machdep (LP64,
   char signed), together with the mathematical semantics of the C
   integer ranges: [ik_min], [ik_max], the in-range predicate and the
   modular reduction [wrap] that a logic cast to a C integer type
   performs (ACSL manual, section 2.2.4, "Integer arithmetic and machine
   integers": a cast from [integer] to a C integer type is the modulo
   reduction into the range of that type).

   Everything here is closed (no axioms) and extractable. *)

From Stdlib Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* C integer kinds (Cil_types.ikind) and float kinds (fkind).          *)
(* ------------------------------------------------------------------ *)

Inductive ikind : Type :=
  | IBool | IChar | ISChar | IUChar | IShort | IUShort
  | IInt | IUInt | ILong | IULong | ILongLong | IULongLong.

Inductive fkind : Type := FFloat | FDouble | FLongDouble.

Definition ikind_eq_dec (a b : ikind) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition fkind_eq_dec (a b : fkind) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

(* Size in bits on x86_64 (LP64), Cil.bitsSizeOfInt. *)
Definition ik_bits (k : ikind) : Z :=
  match k with
  | IBool | IChar | ISChar | IUChar => 8
  | IShort | IUShort => 16
  | IInt | IUInt => 32
  | ILong | IULong | ILongLong | IULongLong => 64
  end.

(* Cil.isSigned on x86_64: plain char is signed, _Bool is unsigned. *)
Definition ik_signed (k : ikind) : bool :=
  match k with
  | IChar | ISChar | IShort | IInt | ILong | ILongLong => true
  | IBool | IUChar | IUShort | IUInt | IULong | IULongLong => false
  end.

(* Integer conversion rank (C99 6.3.1.1), Cil.rank. *)
Definition ik_rank (k : ikind) : Z :=
  match k with
  | IBool => 0
  | IChar | ISChar | IUChar => 1
  | IShort | IUShort => 2
  | IInt | IUInt => 3
  | ILong | IULong => 4
  | ILongLong | IULongLong => 5
  end.

(* Value range: _Bool is {0, 1}; the other kinds are the two's-complement
   or unsigned ranges of their width. *)
Definition ik_min (k : ikind) : Z :=
  match k with
  | IBool => 0
  | _ => if ik_signed k then - 2 ^ (ik_bits k - 1) else 0
  end.

Definition ik_max (k : ikind) : Z :=
  match k with
  | IBool => 1
  | _ => if ik_signed k then 2 ^ (ik_bits k - 1) - 1 else 2 ^ ik_bits k - 1
  end.

Definition in_range (k : ikind) (z : Z) : bool :=
  (ik_min k <=? z) && (z <=? ik_max k).

(* Modular reduction into the range of a non-_Bool kind; _Bool maps every
   non-zero value to 1 (C99 6.3.1.2). *)
Definition wrap (k : ikind) (z : Z) : Z :=
  match k with
  | IBool => if Z.eqb z 0 then 0 else 1
  | _ =>
      let m := 2 ^ ik_bits k in
      let r := z mod m in
      if ik_signed k then (if r <=? ik_max k then r else r - m) else r
  end.

Lemma ik_bits_pos : forall k, 8 <= ik_bits k.
Proof. destruct k; simpl; lia. Qed.

Lemma ik_min_le_max : forall k, ik_min k <= ik_max k.
Proof.
  destruct k; unfold ik_min, ik_max, ik_signed, ik_bits; simpl; lia.
Qed.

(* Generic facts on the two reductions, with h = 2^(bits-1), m = 2h. *)
Definition wrap_s (h z : Z) : Z :=
  let r := z mod (2 * h) in if r <=? h - 1 then r else r - 2 * h.

Lemma wrap_s_range : forall h z, 0 < h ->
  - h <= wrap_s h z <= h - 1.
Proof.
  intros h z Hh. unfold wrap_s.
  pose proof (Z.mod_pos_bound z (2 * h) ltac:(lia)).
  destruct (Z.leb_spec (z mod (2 * h)) (h - 1)); lia.
Qed.

Lemma wrap_s_id : forall h z, 0 < h -> - h <= z <= h - 1 -> wrap_s h z = z.
Proof.
  intros h z Hh Hz. unfold wrap_s.
  destruct (Z.leb_spec 0 z).
  - rewrite Z.mod_small by lia. destruct (Z.leb_spec z (h - 1)); lia.
  - replace (z mod (2 * h)) with (z + 2 * h)
      by (apply Z.mod_unique with (-1); lia).
    destruct (Z.leb_spec (z + 2 * h) (h - 1)); lia.
Qed.

Lemma wrap_s_congr : forall h z, 0 < h -> (wrap_s h z - z) mod (2 * h) = 0.
Proof.
  intros h z Hh. unfold wrap_s.
  pose proof (Z.div_mod z (2 * h) ltac:(lia)).
  destruct (Z.leb_spec (z mod (2 * h)) (h - 1)).
  - replace (z mod (2 * h) - z) with ((- (z / (2 * h))) * (2 * h)) by lia.
    apply Z.mod_mul; lia.
  - replace (z mod (2 * h) - 2 * h - z) with ((- (z / (2 * h)) - 1) * (2 * h)) by lia.
    apply Z.mod_mul; lia.
Qed.

Lemma wrap_u_congr : forall m z, 0 < m -> (z mod m - z) mod m = 0.
Proof.
  intros m z Hm. pose proof (Z.div_mod z m ltac:(lia)).
  replace (z mod m - z) with ((- (z / m)) * m) by lia. apply Z.mod_mul; lia.
Qed.

Lemma wrap_eq : forall k, k <> IBool ->
  forall z, wrap k z =
    if ik_signed k then wrap_s (2 ^ (ik_bits k - 1)) z else z mod 2 ^ ik_bits k.
Proof.
  intros k Hk z. unfold wrap, wrap_s.
  destruct k; try congruence; reflexivity.
Qed.

Lemma ik_max_eq : forall k, k <> IBool ->
  ik_max k = if ik_signed k then 2 ^ (ik_bits k - 1) - 1 else 2 ^ ik_bits k - 1.
Proof. intros k Hk; destruct k; try congruence; reflexivity. Qed.

Lemma ik_min_eq : forall k, k <> IBool ->
  ik_min k = if ik_signed k then - 2 ^ (ik_bits k - 1) else 0.
Proof. intros k Hk; destruct k; try congruence; reflexivity. Qed.

Lemma pow_bits : forall k,
  2 ^ ik_bits k = 2 * 2 ^ (ik_bits k - 1) /\ 0 < 2 ^ (ik_bits k - 1).
Proof.
  intros k. pose proof (ik_bits_pos k). split.
  - rewrite <- Z.pow_succ_r by lia. f_equal; lia.
  - apply Z.pow_pos_nonneg; lia.
Qed.

Lemma wrap_in_range : forall k z, in_range k (wrap k z) = true.
Proof.
  intros k z. unfold in_range.
  destruct (ikind_eq_dec k IBool) as [-> | Hk].
  - simpl. destruct (Z.eqb z 0); reflexivity.
  - rewrite (wrap_eq k Hk), (ik_max_eq k Hk), (ik_min_eq k Hk).
    destruct (pow_bits k) as [Hm Hh].
    destruct (ik_signed k).
    + pose proof (wrap_s_range _ z Hh).
      apply andb_true_intro; split; apply Z.leb_le; lia.
    + pose proof (Z.mod_pos_bound z (2 ^ ik_bits k) ltac:(lia)).
      apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Lemma wrap_id : forall k z, in_range k z = true -> wrap k z = z.
Proof.
  intros k z H. unfold in_range in H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  destruct (ikind_eq_dec k IBool) as [-> | Hk].
  - simpl in *. destruct (Z.eqb_spec z 0); lia.
  - rewrite (wrap_eq k Hk). rewrite (ik_max_eq k Hk) in H2.
    rewrite (ik_min_eq k Hk) in H1.
    destruct (pow_bits k) as [Hm Hh]. destruct (ik_signed k).
    + apply wrap_s_id; lia.
    + apply Z.mod_small; lia.
Qed.

(* Congruence: for a non-_Bool kind, wrap preserves the residue modulo
   2^bits. *)
Lemma wrap_congr : forall k z, k <> IBool ->
  (wrap k z - z) mod 2 ^ ik_bits k = 0.
Proof.
  intros k z Hk. rewrite (wrap_eq k Hk).
  destruct (pow_bits k) as [Hm Hh]. destruct (ik_signed k).
  - rewrite Hm. apply wrap_s_congr; lia.
  - apply wrap_u_congr; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* C types (the fragment of Cil_types.typ relevant to logic typing).   *)
(* ------------------------------------------------------------------ *)

Inductive ctype : Type :=
  | CVoid
  | CInt (k : ikind)
  | CBitField (k : ikind) (width : Z)
  | CEnum (k : ikind)
  | CFloat (f : fkind)
  | CPtr (t : ctype)
  | CArray (t : ctype) (len : option Z)
  | CFun (ret : ctype) (args : list ctype).

(* ACSL logic types (Cil_types.logic_type). *)
Inductive ltype : Type :=
  | LInteger
  | LReal
  | LBoolean
  | LC (t : ctype)
  | LVar (n : nat)
  | LApp (name : nat) (args : list ltype)
  | LSet (t : ltype)
  | LArrow (args : list ltype) (ret : ltype).

Definition is_c_integral (t : ctype) : bool :=
  match t with
  | CInt _ | CBitField _ _ | CEnum _ => true
  | _ => false
  end.

Definition is_c_float (t : ctype) : bool :=
  match t with CFloat _ => true | _ => false end.

(* Logic_utils.is_integral_type / is_arithmetic_type *)
Definition is_integral_ltype (t : ltype) : bool :=
  match t with
  | LInteger => true
  | LC c => is_c_integral c
  | _ => false
  end.

Definition is_real_ltype (t : ltype) : bool :=
  match t with
  | LReal => true
  | LC c => is_c_float c
  | _ => false
  end.

Definition is_arith_ltype (t : ltype) : bool :=
  is_integral_ltype t || is_real_ltype t.

(* The integer kind carried by an integral C type. *)
Definition ckind (t : ctype) : option ikind :=
  match t with
  | CInt k | CBitField k _ | CEnum k => Some k
  | _ => None
  end.

(* Range of an integral C type, bit-fields included: a bit-field of
   width w of kind k ranges over the w-bit signed/unsigned interval. *)
Definition c_min (t : ctype) : option Z :=
  match t with
  | CInt k | CEnum k => Some (ik_min k)
  | CBitField k w =>
      if ik_signed k then Some (- 2 ^ (w - 1)) else Some 0
  | _ => None
  end.

Definition c_max (t : ctype) : option Z :=
  match t with
  | CInt k | CEnum k => Some (ik_max k)
  | CBitField k w =>
      if ik_signed k then Some (2 ^ (w - 1) - 1) else Some (2 ^ w - 1)
  | _ => None
  end.

Definition c_in_range (t : ctype) (z : Z) : bool :=
  match c_min t, c_max t with
  | Some lo, Some hi => (lo <=? z) && (z <=? hi)
  | _, _ => false
  end.

Lemma c_in_range_int : forall k z, c_in_range (CInt k) z = in_range k z.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Decidable equality.                                                 *)
(* ------------------------------------------------------------------ *)

Fixpoint ctype_eqb (a b : ctype) : bool :=
  match a, b with
  | CVoid, CVoid => true
  | CInt k1, CInt k2 => if ikind_eq_dec k1 k2 then true else false
  | CBitField k1 w1, CBitField k2 w2 =>
      (if ikind_eq_dec k1 k2 then true else false) && Z.eqb w1 w2
  | CEnum k1, CEnum k2 => if ikind_eq_dec k1 k2 then true else false
  | CFloat f1, CFloat f2 => if fkind_eq_dec f1 f2 then true else false
  | CPtr t1, CPtr t2 => ctype_eqb t1 t2
  | CArray t1 l1, CArray t2 l2 =>
      ctype_eqb t1 t2 &&
      match l1, l2 with
      | None, None => true
      | Some x, Some y => Z.eqb x y
      | _, _ => false
      end
  | CFun r1 a1, CFun r2 a2 =>
      ctype_eqb r1 r2 &&
      (fix go (l1 l2 : list ctype) : bool :=
         match l1, l2 with
         | [], [] => true
         | x :: xs, y :: ys => ctype_eqb x y && go xs ys
         | _, _ => false
         end) a1 a2
  | _, _ => false
  end.

Lemma ctype_eqb_refl : forall t, ctype_eqb t t = true.
Proof.
  fix IH 1. intros t. destruct t; simpl;
    try reflexivity;
    try (destruct ikind_eq_dec; congruence);
    try (destruct fkind_eq_dec; congruence).
  - destruct ikind_eq_dec; [|congruence]. apply Z.eqb_refl.
  - apply IH.
  - rewrite IH. destruct len; [apply Z.eqb_refl | reflexivity].
  - rewrite IH. simpl. induction args; simpl; [reflexivity|].
    rewrite IH. exact IHargs.
Qed.
