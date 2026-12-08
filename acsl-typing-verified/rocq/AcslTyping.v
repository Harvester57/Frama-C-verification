(* AcslTyping.v -- Stage 40 (AcslTyping_core).

   Typing rules of the ACSL typechecker for arithmetic and pointer
   terms (src/kernel/services/ast_queries/logic_typing.ml):

   - [implicit_conversion] between C integral types (lines 1492-1505):
     upstream accepts a conversion when the source is strictly smaller,
     or of the same size and signedness; we prove that the
     value-preserving rule (range inclusion) is the semantic criterion
     ([implicit_ok_preserves]) and record that the size rule accepts
     conversions that change values (int -> unsigned long), a design
     assumption of the typechecker (class [design] in
     NegativeWitnesses.v);
   - [logic_arithmetic_promotion] / [integral_promotion] (1837-1864) and
     the result type of arithmetic binary operators: C integral operands
     are promoted to [integer], floating ones to [real] (ACSL manual
     2.2.3), so no C wrap-around happens in logic arithmetic
     ([promoted_add_exact]);
   - casts elaborated by [mk_cast_conf] (669-785): integral -> boolean
     is [e != 0], boolean -> integer is explicit only, real -> integer
     is explicit only ([\truncate]), integer -> C integer is the modular
     reduction ([cast_bool_is_ne_zero] links _Bool casts to [e != 0]);
   - pointer subtraction (2925-2928): upstream types [p - q] for any two
     pointers and casts [q] to the type of [p]; the corrected rule
     requires compatible pointee types, as the comparison [p == q]
     already does (issue #242). *)

From Stdlib Require Import ZArith Lia List Bool.
From AcslTypingVerified Require Import AcslTypes.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Integral types: size, signedness, range.                            *)
(* ------------------------------------------------------------------ *)

Definition c_bits (t : ctype) : option Z :=
  match t with
  | CInt k | CEnum k => Some (ik_bits k)
  | CBitField _ w => Some w
  | _ => None
  end.

Definition c_signed (t : ctype) : bool :=
  match ckind t with Some k => ik_signed k | None => false end.

(* implicit_conversion, integral case (bitsSizeOf / isSignedInteger). *)
Definition implicit_int_upstream (t1 t2 : ctype) : bool :=
  if ctype_eqb t1 t2 then true
  else match c_bits t1, c_bits t2 with
       | Some s1, Some s2 =>
           is_c_integral t1 && is_c_integral t2 &&
           ((s1 <? s2) || ((s1 =? s2) && Bool.eqb (c_signed t1) (c_signed t2)))
       | _, _ => false
       end.

(* Value-preserving rule: every value of t1 is a value of t2. *)
Definition implicit_int (t1 t2 : ctype) : bool :=
  match c_min t1, c_max t1, c_min t2, c_max t2 with
  | Some lo1, Some hi1, Some lo2, Some hi2 => (lo2 <=? lo1) && (hi1 <=? hi2)
  | _, _, _, _ => false
  end.

Theorem implicit_ok_preserves : forall t1 t2 v,
  implicit_int t1 t2 = true -> c_in_range t1 v = true -> c_in_range t2 v = true.
Proof.
  intros t1 t2 v H R. unfold implicit_int in H. unfold c_in_range in *.
  destruct (c_min t1), (c_max t1), (c_min t2), (c_max t2); try discriminate.
  apply andb_prop in H as [H1 H2]. apply andb_prop in R as [R1 R2].
  apply Z.leb_le in H1, H2, R1, R2. apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

(* On plain integer kinds the value-preserving conversion is the
   identity of the modular cast. *)
Theorem implicit_ok_cast_id : forall k1 k2 v,
  implicit_int (CInt k1) (CInt k2) = true -> in_range k1 v = true ->
  wrap k2 v = v.
Proof.
  intros k1 k2 v H R. apply wrap_id.
  rewrite <- c_in_range_int. apply (implicit_ok_preserves (CInt k1)); [exact H|].
  rewrite c_in_range_int. exact R.
Qed.

(* Upstream and the value-preserving rule agree on the conversions
   between signed kinds and between unsigned kinds. *)
Theorem implicit_upstream_agrees_same_sign : forall k1 k2,
  k1 <> IBool -> k2 <> IBool -> ik_signed k1 = ik_signed k2 ->
  implicit_int_upstream (CInt k1) (CInt k2) = true ->
  implicit_int (CInt k1) (CInt k2) = true.
Proof.
  intros k1 k2 H1 H2 Hs H.
  unfold implicit_int, c_min, c_max.
  destruct k1, k2; try congruence; simpl in Hs; try discriminate;
    vm_compute in H; try discriminate; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Arithmetic promotion and result types.                              *)
(* ------------------------------------------------------------------ *)

Fixpoint arith_promotion (t : ltype) : option ltype :=
  match t with
  | LInteger => Some LInteger
  | LReal => Some LReal
  | LC c => if is_c_integral c then Some LInteger
            else if is_c_float c then Some LReal else None
  | LSet u => match arith_promotion u with Some v => Some (LSet v) | None => None end
  | _ => None
  end.

Definition arith_join (a b : ltype) : option ltype :=
  match a, b with
  | LInteger, LInteger => Some LInteger
  | LInteger, LReal | LReal, LInteger | LReal, LReal => Some LReal
  | _, _ => None
  end.

(* Result type of + - * / % on two arithmetic logic terms. *)
Definition arith_binop_type (t1 t2 : ltype) : option ltype :=
  match arith_promotion t1, arith_promotion t2 with
  | Some a, Some b => arith_join a b
  | _, _ => None
  end.

Theorem arith_binop_integral : forall c1 c2,
  is_c_integral c1 = true -> is_c_integral c2 = true ->
  arith_binop_type (LC c1) (LC c2) = Some LInteger.
Proof.
  intros c1 c2 H1 H2. unfold arith_binop_type. simpl. rewrite H1, H2. reflexivity.
Qed.

Theorem arith_binop_float : forall c1 t2,
  is_c_float c1 = true -> is_c_integral c1 = false ->
  arith_promotion t2 = Some LInteger \/ arith_promotion t2 = Some LReal ->
  arith_binop_type (LC c1) t2 = Some LReal.
Proof.
  intros c1 t2 H1 H0 H2. unfold arith_binop_type. simpl. rewrite H0, H1.
  destruct H2 as [-> | ->]; reflexivity.
Qed.

(* In the logic, the sum of two C ints is their mathematical sum: no
   wrap-around (contrast with the C semantics, wrap IInt). *)
Theorem promoted_add_exact : forall a b,
  in_range IInt a = true -> in_range IInt b = true ->
  arith_binop_type (LC (CInt IInt)) (LC (CInt IInt)) = Some LInteger /\
  (a + b <> wrap IInt (a + b) <-> in_range IInt (a + b) = false).
Proof.
  intros a b Ha Hb. split; [reflexivity|].
  split.
  - intros H. destruct (in_range IInt (a + b)) eqn:E; [|reflexivity].
    exfalso. apply H. symmetry. apply wrap_id. exact E.
  - intros H E. rewrite E in H. rewrite wrap_in_range in H. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Casts (mk_cast_conf).                                               *)
(* ------------------------------------------------------------------ *)

Inductive cast_elab : Type :=
  | ENoop              (* coercion, value unchanged *)
  | ENeZero            (* e != 0 *)
  | ETruncate          (* \truncate *)
  | EWrap (k : ikind)  (* modular reduction into k *)
  | EError.

Definition elab_cast (explicit : bool) (src dst : ltype) : cast_elab :=
  match src, dst with
  | LBoolean, LBoolean => ENoop
  | _, LBoolean => if is_integral_ltype src then ENeZero else EError
  | LBoolean, LInteger => if explicit then ENoop else EError
  | _, LInteger =>
      if is_integral_ltype src then ENoop
      else if is_real_ltype src then (if explicit then ETruncate else EError)
      else EError
  | _, LReal => if is_arith_ltype src then ENoop else EError
  | _, LC (CInt k) =>
      if is_integral_ltype src then (if explicit then EWrap k else EError) else EError
  | _, _ => EError
  end.

Inductive lval : Type := VInt (z : Z) | VBool (b : bool).

Definition run_cast (c : cast_elab) (v : lval) : option lval :=
  match c, v with
  | ENoop, _ => Some v
  | ENeZero, VInt z => Some (VBool (negb (Z.eqb z 0)))
  | EWrap k, VInt z => Some (VInt (wrap k z))
  | EWrap _, VBool b => Some (VInt (if b then 1 else 0))
  | _, _ => None
  end.

(* The cast (_Bool)e of the logic agrees with the boolean conversion
   e != 0 (C99 6.3.1.2). *)
Theorem cast_bool_is_ne_zero : forall z,
  run_cast (elab_cast true LInteger (LC (CInt IBool))) (VInt z) =
  Some (VInt (if negb (Z.eqb z 0) then 1 else 0)).
Proof. intros z. simpl. destruct (Z.eqb z 0); reflexivity. Qed.

Theorem implicit_real_to_integer_rejected : forall c,
  is_c_float c = true -> is_c_integral c = false ->
  elab_cast false (LC c) LInteger = EError /\ elab_cast false LReal LInteger = EError.
Proof.
  intros c H1 H2. simpl. unfold is_integral_ltype, is_real_ltype. rewrite H1, H2.
  split; reflexivity.
Qed.

Theorem implicit_bool_to_integer_rejected :
  elab_cast false LBoolean LInteger = EError.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Pointer subtraction.                                                *)
(* ------------------------------------------------------------------ *)

Definition is_ptr_or_array (t : ctype) : bool :=
  match t with CPtr _ | CArray _ _ => true | _ => false end.

Definition pointee (t : ctype) : option ctype :=
  match t with CPtr u | CArray u _ => Some u | _ => None end.

(* Elaborated pointer difference: the type cast to (the pointer type of
   the first operand), or None if rejected. *)
Definition type_ptr_sub_upstream (t1 t2 : ctype) : option ltype :=
  if is_ptr_or_array t1 && is_ptr_or_array t2 then Some LInteger else None.

(* C11 6.5.6p3: both operands are pointers to compatible types. *)
Definition type_ptr_sub (t1 t2 : ctype) : option ltype :=
  match pointee t1, pointee t2 with
  | Some u1, Some u2 => if ctype_eqb u1 u2 then Some LInteger else None
  | _, _ => None
  end.

Lemma ctype_eqb_sound' : forall a b, ctype_eqb a b = true -> a = b.
Proof.
  fix IH 1. intros a b H. destruct a, b; simpl in H; try discriminate;
    try reflexivity.
  - destruct ikind_eq_dec; [subst; reflexivity | discriminate].
  - apply andb_prop in H as [H1 H2].
    destruct ikind_eq_dec; [subst | discriminate].
    apply Z.eqb_eq in H2. subst. reflexivity.
  - destruct ikind_eq_dec; [subst; reflexivity | discriminate].
  - destruct fkind_eq_dec; [subst; reflexivity | discriminate].
  - f_equal. apply IH. exact H.
  - apply andb_prop in H as [H1 H2]. f_equal; [apply IH; exact H1|].
    destruct len, len0; try discriminate; try reflexivity.
    apply Z.eqb_eq in H2. subst. reflexivity.
  - apply andb_prop in H as [H1 H2]. f_equal; [apply IH; exact H1|].
    revert args0 H2. induction args as [|x xs IHl]; intros [|y ys] H2;
      simpl in H2; try discriminate; try reflexivity.
    apply andb_prop in H2 as [H3 H4]. f_equal; [apply IH; exact H3|].
    apply IHl. exact H4.
Qed.

Theorem type_ptr_sub_compatible : forall t1 t2 ty,
  type_ptr_sub t1 t2 = Some ty ->
  ty = LInteger /\ exists u, pointee t1 = Some u /\ pointee t2 = Some u.
Proof.
  intros t1 t2 ty H. unfold type_ptr_sub in H.
  destruct (pointee t1) as [u1|] eqn:E1, (pointee t2) as [u2|] eqn:E2; try discriminate.
  destruct (ctype_eqb u1 u2) eqn:E; [|discriminate].
  apply ctype_eqb_sound' in E. subst. inversion H. split; [reflexivity|].
  exists u2. auto.
Qed.

(* The corrected rule accepts every subtraction of pointers to the same
   type, as upstream does. *)
Theorem type_ptr_sub_complete : forall u,
  type_ptr_sub (CPtr u) (CPtr u) = type_ptr_sub_upstream (CPtr u) (CPtr u).
Proof. intros u. unfold type_ptr_sub. simpl. rewrite ctype_eqb_refl. reflexivity. Qed.
