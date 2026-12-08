(** * CilTypes: C99 scalar types, target machdeps and integer conversions

    Model of the type layer of the Frama-C CIL front-end
    ([src/kernel/services/ast_queries/ast_types.ml],
    [src/kernel/internals/runtime/machdep.ml] and the conversion functions of
    [src/kernel/services/ast_queries/cil.ml]) for Frama-C [35.0~~dev].

    - [machdep]: sizes, alignments, signedness of plain [char], endianness;
      instantiated to [x86_64] (LP64, [gcc_x86_64]) and [x86_32] (ILP32,
      [gcc_x86_32]).
    - [ikind]: the twelve C99 integer kinds, ranks (6.3.1.1p1), ranges,
      conversion to an integer type (6.3.1.3, with the two's complement
      implementation-defined choice of gcc and clang).
    - [atype]: arithmetic types including bit-fields of width [w] of an
      integer kind; [integer_promotion] (6.3.1.1p2), [usual_arith_conv]
      (6.3.1.8), [literal_type] (6.4.4.1), [need_cast] and its value
      preservation. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Kinds                                                                     *)
(** ------------------------------------------------------------------------- *)

Inductive ikind : Type :=
  | IBool | IChar | ISChar | IUChar | IShort | IUShort
  | IInt | IUInt | ILong | IULong | ILongLong | IULongLong.

Inductive fkind : Type := FFloat | FDouble.

Definition ikind_eqb (a b : ikind) : bool :=
  match a, b with
  | IBool, IBool | IChar, IChar | ISChar, ISChar | IUChar, IUChar
  | IShort, IShort | IUShort, IUShort | IInt, IInt | IUInt, IUInt
  | ILong, ILong | IULong, IULong | ILongLong, ILongLong
  | IULongLong, IULongLong => true
  | _, _ => false
  end.

Lemma ikind_eqb_eq : forall a b, ikind_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; intro H; congruence. Qed.

Definition fkind_eqb (a b : fkind) : bool :=
  match a, b with FFloat, FFloat | FDouble, FDouble => true | _, _ => false end.

Definition all_ikinds : list ikind :=
  [IBool; IChar; ISChar; IUChar; IShort; IUShort; IInt; IUInt; ILong; IULong;
   ILongLong; IULongLong].

Lemma all_ikinds_complete : forall k, In k all_ikinds.
Proof. intros []; simpl; tauto. Qed.

(** ------------------------------------------------------------------------- *)
(** Machdeps ([machdep.ml], [share/machdeps/machdep_gcc_x86_{64,32}.yaml])     *)
(** ------------------------------------------------------------------------- *)

Record machdep : Type := mk_machdep {
  md_size_short : Z;
  md_size_int : Z;
  md_size_long : Z;
  md_size_longlong : Z;
  md_size_ptr : Z;
  md_size_float : Z;
  md_size_double : Z;
  md_align_short : Z;
  md_align_int : Z;
  md_align_long : Z;
  md_align_longlong : Z;
  md_align_ptr : Z;
  md_align_float : Z;
  md_align_double : Z;
  md_char_signed : bool;
  md_little_endian : bool
}.

(** [gcc_x86_64]: LP64. *)
Definition x86_64 : machdep :=
  mk_machdep 2 4 8 8 8 4 8  2 4 8 8 8 4 8  true true.

(** [gcc_x86_32]: ILP32, [long long] and [double] 4-aligned inside structs. *)
Definition x86_32 : machdep :=
  mk_machdep 2 4 4 8 4 4 8  2 4 4 4 4 4 4  true true.

Definition ik_size (md : machdep) (k : ikind) : Z :=
  match k with
  | IBool | IChar | ISChar | IUChar => 1
  | IShort | IUShort => md_size_short md
  | IInt | IUInt => md_size_int md
  | ILong | IULong => md_size_long md
  | ILongLong | IULongLong => md_size_longlong md
  end.

Definition ik_align (md : machdep) (k : ikind) : Z :=
  match k with
  | IBool | IChar | ISChar | IUChar => 1
  | IShort | IUShort => md_align_short md
  | IInt | IUInt => md_align_int md
  | ILong | IULong => md_align_long md
  | ILongLong | IULongLong => md_align_longlong md
  end.

Definition ik_bits (md : machdep) (k : ikind) : Z := 8 * ik_size md k.

Definition ik_signed (md : machdep) (k : ikind) : bool :=
  match k with
  | IChar => md_char_signed md
  | ISChar | IShort | IInt | ILong | ILongLong => true
  | _ => false
  end.

(** C99 6.3.1.1p1 integer conversion rank ([_Bool] lowest). *)
Definition rank (k : ikind) : Z :=
  match k with
  | IBool => 0
  | IChar | ISChar | IUChar => 1
  | IShort | IUShort => 2
  | IInt | IUInt => 3
  | ILong | IULong => 4
  | ILongLong | IULongLong => 5
  end.

Definition unsigned_of (k : ikind) : ikind :=
  match k with
  | IChar | ISChar => IUChar
  | IShort => IUShort
  | IInt => IUInt
  | ILong => IULong
  | ILongLong => IULongLong
  | k => k
  end.

(** ------------------------------------------------------------------------- *)
(** Ranges of integer kinds and of bit-fields                                 *)
(** ------------------------------------------------------------------------- *)

(** Range of a [w]-bit field (or object) of signedness [s]; [_Bool] is
    [0 .. 1]. *)
Definition bits_min (w : Z) (s : bool) : Z := if s then - 2 ^ (w - 1) else 0.
Definition bits_max (w : Z) (s : bool) : Z := if s then 2 ^ (w - 1) - 1 else 2 ^ w - 1.

Definition ik_min (md : machdep) (k : ikind) : Z :=
  match k with IBool => 0 | _ => bits_min (ik_bits md k) (ik_signed md k) end.
Definition ik_max (md : machdep) (k : ikind) : Z :=
  match k with IBool => 1 | _ => bits_max (ik_bits md k) (ik_signed md k) end.

Definition in_ik (md : machdep) (k : ikind) (v : Z) : bool :=
  (ik_min md k <=? v) && (v <=? ik_max md k).

(** Two's complement wrap of [v] into [w] bits. *)
Definition wrap_bits (w : Z) (s : bool) (v : Z) : Z :=
  if s then (v + 2 ^ (w - 1)) mod 2 ^ w - 2 ^ (w - 1) else v mod 2 ^ w.

(** Conversion to an integer kind (C99 6.3.1.2 for [_Bool], 6.3.1.3 for the
    others; the signed out-of-range case is the gcc/clang choice). *)
Definition conv_ik (md : machdep) (k : ikind) (v : Z) : Z :=
  match k with
  | IBool => if v =? 0 then 0 else 1
  | _ => wrap_bits (ik_bits md k) (ik_signed md k) v
  end.

Lemma pow2_pos : forall w, 0 <= w -> 0 < 2 ^ w.
Proof. intros w H. apply Z.pow_pos_nonneg; lia. Qed.

Lemma wrap_bits_in_range : forall w s v, 1 <= w ->
  bits_min w s <= wrap_bits w s v <= bits_max w s.
Proof.
  intros w s v Hw. unfold wrap_bits, bits_min, bits_max.
  assert (E : 2 ^ w = 2 * 2 ^ (w - 1)).
  { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
  assert (P : 0 < 2 ^ (w - 1)) by (apply pow2_pos; lia).
  destruct s.
  - pose proof (Z.mod_pos_bound (v + 2 ^ (w - 1)) (2 ^ w) ltac:(lia)). lia.
  - pose proof (Z.mod_pos_bound v (2 ^ w) ltac:(lia)). lia.
Qed.

Lemma wrap_bits_id : forall w s v, 1 <= w ->
  bits_min w s <= v <= bits_max w s -> wrap_bits w s v = v.
Proof.
  intros w s v Hw H. unfold wrap_bits, bits_min, bits_max in *.
  assert (E : 2 ^ w = 2 * 2 ^ (w - 1)).
  { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
  destruct s.
  - rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Definition md_wf (md : machdep) : Prop :=
  1 <= md_size_short md /\ 1 <= md_size_int md /\ 1 <= md_size_long md /\
  1 <= md_size_longlong md.

Lemma x86_64_wf : md_wf x86_64.
Proof. unfold md_wf; simpl; lia. Qed.

Lemma x86_32_wf : md_wf x86_32.
Proof. unfold md_wf; simpl; lia. Qed.

Lemma ik_bits_ge8 : forall md k, md_wf md -> 8 <= ik_bits md k.
Proof. intros md [] H; unfold md_wf, ik_bits, ik_size in *; lia. Qed.

Lemma conv_ik_nonbool : forall md k v, k <> IBool ->
  conv_ik md k v = wrap_bits (ik_bits md k) (ik_signed md k) v /\
  ik_min md k = bits_min (ik_bits md k) (ik_signed md k) /\
  ik_max md k = bits_max (ik_bits md k) (ik_signed md k).
Proof. intros md [] v H; try contradiction; repeat split; reflexivity. Qed.

Theorem conv_ik_in_range : forall md k v, md_wf md -> in_ik md k (conv_ik md k v) = true.
Proof.
  intros md k v Hwf. unfold in_ik.
  destruct (ikind_eqb k IBool) eqn:Eb.
  - apply ikind_eqb_eq in Eb; subst. simpl. destruct (v =? 0); reflexivity.
  - assert (Hk : k <> IBool) by (intro E; subst; discriminate).
    destruct (conv_ik_nonbool md k v Hk) as [C [Mi Ma]]. rewrite C, Mi, Ma.
    pose proof (wrap_bits_in_range (ik_bits md k) (ik_signed md k) v
                  ltac:(pose proof (ik_bits_ge8 md k Hwf); lia)) as H.
    apply andb_true_intro; split; apply Z.leb_le; apply H.
Qed.

Theorem conv_ik_id : forall md k v, md_wf md -> in_ik md k v = true -> conv_ik md k v = v.
Proof.
  intros md k v Hwf H. unfold in_ik in H. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1; apply Z.leb_le in H2.
  destruct (ikind_eqb k IBool) eqn:Eb.
  - apply ikind_eqb_eq in Eb; subst. simpl in *. destruct (Z.eqb_spec v 0); lia.
  - assert (Hk : k <> IBool) by (intro E; subst; discriminate).
    destruct (conv_ik_nonbool md k v Hk) as [C [Mi Ma]]. rewrite C.
    rewrite Mi in H1; rewrite Ma in H2.
    apply wrap_bits_id; [pose proof (ik_bits_ge8 md k Hwf); lia | lia].
Qed.

(** C99 6.3.1.2: conversion to [_Bool] of an integer. *)
Theorem bool_conv_int_spec : forall md v,
  conv_ik md IBool v = (if v =? 0 then 0 else 1).
Proof. reflexivity. Qed.

Theorem bool_conv_256 : forall md, conv_ik md IBool 256 = 1.
Proof. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Arithmetic types, bit-fields and promotions                               *)
(** ------------------------------------------------------------------------- *)

(** [ABit k w]: a bit-field of declared kind [k] and width [w] (the CIL type
    [TInt k] carrying the [FRAMA_C_BITFIELD_SIZE(w)] attribute). *)
Inductive atype : Type :=
  | AInt (k : ikind)
  | ABit (k : ikind) (w : Z)
  | AFloat (f : fkind).

Definition atype_eqb (a b : atype) : bool :=
  match a, b with
  | AInt k1, AInt k2 => ikind_eqb k1 k2
  | ABit k1 w1, ABit k2 w2 => ikind_eqb k1 k2 && (w1 =? w2)
  | AFloat f1, AFloat f2 => fkind_eqb f1 f2
  | _, _ => false
  end.

Definition is_integral (t : atype) : bool := match t with AFloat _ => false | _ => true end.

(** Range of values of an integer-typed object. *)
Definition at_min (md : machdep) (t : atype) : Z :=
  match t with
  | AInt k => ik_min md k
  | ABit IBool _ => 0
  | ABit k w => bits_min w (ik_signed md k)
  | AFloat _ => 0
  end.
Definition at_max (md : machdep) (t : atype) : Z :=
  match t with
  | AInt k => ik_max md k
  | ABit IBool _ => 1
  | ABit k w => bits_max w (ik_signed md k)
  | AFloat _ => 0
  end.
Definition in_at (md : machdep) (t : atype) (v : Z) : bool :=
  (at_min md t <=? v) && (v <=? at_max md t).

Definition int_bits (md : machdep) : Z := ik_bits md IInt.

(** C99 6.3.1.1p2 (and [Cil.integralPromotion]): kinds of rank below [int]
    become [int] when [int] holds all their values, [unsigned int]
    otherwise; a bit-field of width [w] becomes [int] when [w] is below the
    width of [int] (or equal and signed), [unsigned int] when it equals the
    width of [int] and is unsigned, and keeps its kind when wider. *)
Definition promote_ik (md : machdep) (k : ikind) : ikind :=
  if rank k <? rank IInt then
    if (ik_max md k <=? ik_max md IInt) then IInt else IUInt
  else k.

Definition integer_promotion (md : machdep) (t : atype) : atype :=
  match t with
  | AInt k => AInt (promote_ik md k)
  | ABit k w =>
      if w <? int_bits md then AInt IInt
      else if w =? int_bits md then
        (if ik_signed md k then AInt IInt else AInt IUInt)
      else AInt (promote_ik md k)
  | AFloat f => AFloat f
  end.

Definition promoted_kind (md : machdep) (t : atype) : ikind :=
  match integer_promotion md t with AInt k => k | _ => IInt end.

(** Usual arithmetic conversions on two promoted integer kinds (6.3.1.8). *)
Definition uac_kinds (md : machdep) (k1 k2 : ikind) : ikind :=
  if ikind_eqb k1 k2 then k1
  else if Bool.eqb (ik_signed md k1) (ik_signed md k2) then
    (if rank k1 <? rank k2 then k2 else k1)
  else
    let '(u, s) := if ik_signed md k1 then (k2, k1) else (k1, k2) in
    if rank s <=? rank u then u
    else if ik_max md u <=? ik_max md s then s
    else unsigned_of s.

Definition usual_arith_conv (md : machdep) (t1 t2 : atype) : atype :=
  match t1, t2 with
  | AFloat FDouble, _ | _, AFloat FDouble => AFloat FDouble
  | AFloat FFloat, _ | _, AFloat FFloat => AFloat FFloat
  | _, _ => AInt (uac_kinds md (promoted_kind md t1) (promoted_kind md t2))
  end.

(** Upstream [Cil.arithmeticConversion] on integer kinds (the cascade of
    [cil.ml:5044-5093], without [__int128] and [long double]). *)
Definition arith_conv_upstream (md : machdep) (k1 k2 : ikind) : ikind :=
  let bits := ik_bits md in
  let sgn := ik_signed md in
  match k1, k2 with
  | IULongLong, _ => k1
  | _, IULongLong => k2
  | ILongLong, _ => if (bits ILongLong <=? bits k2) && negb (sgn k2) then IULongLong else k1
  | _, ILongLong => if (bits ILongLong <=? bits k1) && negb (sgn k1) then IULongLong else k2
  | IULong, _ => k1
  | _, IULong => k2
  | ILong, IUInt => if bits ILong <=? bits IUInt then IULong else k1
  | IUInt, ILong => if bits ILong <=? bits IUInt then IULong else k2
  | ILong, _ => k1
  | _, ILong => k2
  | IUInt, _ => k1
  | _, IUInt => k2
  | _, _ => IInt
  end.

Definition promoted_kinds : list ikind := [IInt; IUInt; ILong; IULong; ILongLong; IULongLong].

Theorem arith_conv_upstream_agrees_x86_64 : forall k1 k2,
  In k1 promoted_kinds -> In k2 promoted_kinds ->
  arith_conv_upstream x86_64 k1 k2 = uac_kinds x86_64 k1 k2.
Proof.
  intros k1 k2 H1 H2; simpl in H1, H2.
  repeat (destruct H1 as [<-|H1]); try contradiction;
  repeat (destruct H2 as [<-|H2]); try contradiction; reflexivity.
Qed.

Theorem arith_conv_upstream_agrees_x86_32 : forall k1 k2,
  In k1 promoted_kinds -> In k2 promoted_kinds ->
  arith_conv_upstream x86_32 k1 k2 = uac_kinds x86_32 k1 k2.
Proof.
  intros k1 k2 H1 H2; simpl in H1, H2.
  repeat (destruct H1 as [<-|H1]); try contradiction;
  repeat (destruct H2 as [<-|H2]); try contradiction; reflexivity.
Qed.

Theorem uac_kinds_comm : forall md k1 k2,
  In k1 promoted_kinds -> In k2 promoted_kinds -> uac_kinds md k1 k2 = uac_kinds md k2 k1.
Proof.
  intros md k1 k2 H1 H2; simpl in H1, H2.
  repeat (destruct H1 as [<-|H1]); try contradiction;
  repeat (destruct H2 as [<-|H2]); try contradiction; reflexivity.
Qed.

Lemma promote_ik_in : forall md k, In (promote_ik md k) promoted_kinds.
Proof.
  intros md k. unfold promote_ik. destruct (rank k <? rank IInt) eqn:R.
  - destruct (ik_max md k <=? ik_max md IInt); simpl; repeat (first [left; reflexivity | right]).
  - destruct k; simpl in R; try discriminate; simpl; repeat (first [left; reflexivity | right]).
Qed.

Lemma promoted_kind_in : forall md t, In (promoted_kind md t) promoted_kinds.
Proof.
  intros md [k|k w|f]; unfold promoted_kind, integer_promotion.
  - apply promote_ik_in.
  - destruct (w <? int_bits md); [simpl; repeat (first [left; reflexivity | right])|].
    destruct (w =? int_bits md); [destruct (ik_signed md k); simpl; repeat (first [left; reflexivity | right])|].
    apply promote_ik_in.
  - simpl; repeat (first [left; reflexivity | right]).
Qed.

Theorem usual_arith_conv_comm : forall md t1 t2,
  usual_arith_conv md t1 t2 = usual_arith_conv md t2 t1.
Proof.
  intros md [k1|k1 w1|[]] [k2|k2 w2|[]]; simpl; try reflexivity;
  f_equal; apply uac_kinds_comm; apply promoted_kind_in.
Qed.

Theorem usual_arith_conv_float_dominates : forall md t,
  usual_arith_conv md (AFloat FDouble) t = AFloat FDouble /\
  usual_arith_conv md t (AFloat FDouble) = AFloat FDouble.
Proof. intros md [k|k w|[]]; split; reflexivity. Qed.

(** Promotion never loses a value of the source type. *)
Theorem integer_promotion_preserves_values_x86_64 : forall k v,
  in_at x86_64 (AInt k) v = true -> in_at x86_64 (integer_promotion x86_64 (AInt k)) v = true.
Proof.
  intros [] v H; unfold in_at in *; simpl in *;
  apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2;
  apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Theorem integer_promotion_preserves_values_x86_32 : forall k v,
  in_at x86_32 (AInt k) v = true -> in_at x86_32 (integer_promotion x86_32 (AInt k)) v = true.
Proof.
  intros [] v H; unfold in_at in *; simpl in *;
  apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2;
  apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Lemma pow_mono : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b H. apply Z.pow_le_mono_r; lia. Qed.

(** Bit-field promotion preserves values for every width that fits its
    declared kind, on [x86_64]. *)
Lemma bits_range_fits : forall (w : Z) (s : bool) (v w' : Z) (s' : bool),
  1 <= w -> (if s then w else w + 1) <= (if s' then w' else w' + 1) -> 1 <= w' ->
  (s = true \/ s' = false \/ True) ->
  bits_min w s <= v <= bits_max w s ->
  (s = true -> s' = true) ->
  bits_min w' s' <= v <= bits_max w' s'.
Proof.
  intros w s v w' s' Hw Hle Hw' _ H Hs. unfold bits_min, bits_max in *.
  assert (E1 : 2 ^ w = 2 * 2 ^ (w - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (E2 : 2 ^ w' = 2 * 2 ^ (w' - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  destruct s, s'.
  - assert (2 ^ (w - 1) <= 2 ^ (w' - 1)) by (apply pow_mono; lia). lia.
  - discriminate (Hs eq_refl).
  - assert (2 ^ w <= 2 ^ (w' - 1)) by (apply pow_mono; lia). lia.
  - assert (2 ^ w <= 2 ^ w') by (apply pow_mono; lia). lia.
Qed.

Lemma in_at_bit : forall md k w v, k <> IBool ->
  in_at md (ABit k w) v = true <-> bits_min w (ik_signed md k) <= v <= bits_max w (ik_signed md k).
Proof.
  intros md k w v Hk. unfold in_at.
  assert (E : at_min md (ABit k w) = bits_min w (ik_signed md k) /\
              at_max md (ABit k w) = bits_max w (ik_signed md k))
    by (destruct k; try contradiction; split; reflexivity).
  destruct E as [-> ->]. rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma in_at_int : forall md k v, k <> IBool ->
  in_at md (AInt k) v = true <-> bits_min (ik_bits md k) (ik_signed md k) <= v <= bits_max (ik_bits md k) (ik_signed md k).
Proof.
  intros md k v Hk. unfold in_at.
  assert (E : at_min md (AInt k) = bits_min (ik_bits md k) (ik_signed md k) /\
              at_max md (AInt k) = bits_max (ik_bits md k) (ik_signed md k))
    by (destruct k; try contradiction; split; reflexivity).
  destruct E as [-> ->]. rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Theorem bitfield_promotion_preserves_values : forall k w v,
  1 <= w <= ik_bits x86_64 k -> k <> IBool ->
  in_at x86_64 (ABit k w) v = true ->
  in_at x86_64 (integer_promotion x86_64 (ABit k w)) v = true.
Proof.
  intros k w v Hw Hk H. apply in_at_bit in H; [|exact Hk].
  assert (Hint : int_bits x86_64 = 32) by reflexivity.
  unfold integer_promotion. rewrite Hint.
  assert (Wint : ik_bits x86_64 IInt = 32) by reflexivity.
  assert (Sint : ik_signed x86_64 IInt = true) by reflexivity.
  assert (Suint : ik_signed x86_64 IUInt = false) by reflexivity.
  assert (Wuint : ik_bits x86_64 IUInt = 32) by reflexivity.
  destruct (w <? 32) eqn:Wlt.
  - apply Z.ltb_lt in Wlt. apply in_at_int; [discriminate|]. rewrite Wint, Sint.
    apply (bits_range_fits w (ik_signed x86_64 k) v 32 true);
      [lia | destruct (ik_signed x86_64 k); simpl; lia | lia | tauto | exact H | tauto].
  - destruct (w =? 32) eqn:Weq.
    + apply Z.eqb_eq in Weq; subst w.
      destruct (ik_signed x86_64 k) eqn:S.
      * apply in_at_int; [discriminate|]. rewrite Wint, Sint.
        apply (bits_range_fits 32 true v 32 true); [lia | simpl; lia | lia | tauto | exact H | tauto].
      * apply in_at_int; [discriminate|]. rewrite Wuint, Suint.
        apply (bits_range_fits 32 false v 32 false); [lia | simpl; lia | lia | tauto | exact H | discriminate].
    + apply Z.ltb_ge in Wlt. apply Z.eqb_neq in Weq.
      assert (Big : rank k >= rank IInt) by (destruct k; try contradiction; unfold ik_bits, ik_size, x86_64 in Hw; simpl in *; lia).
      assert (P : promote_ik x86_64 k = k).
      { unfold promote_ik. destruct (Z.ltb_spec (rank k) (rank IInt)); [lia|reflexivity]. }
      rewrite P. apply in_at_int; [exact Hk|].
      pose proof (ik_bits_ge8 x86_64 k x86_64_wf).
      apply (bits_range_fits w (ik_signed x86_64 k) v (ik_bits x86_64 k) (ik_signed x86_64 k));
        [lia | destruct (ik_signed x86_64 k); simpl; lia | lia | tauto | exact H | tauto].
Qed.

(** Worked instances of the brief: [unsigned int : 31] promotes to [int],
    [unsigned int : 32] to [unsigned int], [unsigned long long : 33] keeps
    its kind; [unsigned short] promotes to [int]. *)
Theorem promotion_examples :
  integer_promotion x86_64 (ABit IUInt 31) = AInt IInt /\
  integer_promotion x86_64 (ABit IUInt 32) = AInt IUInt /\
  integer_promotion x86_64 (ABit IULongLong 33) = AInt IULongLong /\
  integer_promotion x86_64 (ABit IBool 1) = AInt IInt /\
  integer_promotion x86_64 (AInt IUShort) = AInt IInt /\
  integer_promotion x86_64 (AInt IChar) = AInt IInt.
Proof. repeat split; reflexivity. Qed.

(** [-1 < 0u] is false, [-1L < 0u] is true on LP64 and false on ILP32. *)
Theorem uac_examples :
  uac_kinds x86_64 IInt IUInt = IUInt /\
  uac_kinds x86_64 ILong IUInt = ILong /\
  uac_kinds x86_32 ILong IUInt = IULong /\
  uac_kinds x86_64 ILongLong IULong = IULongLong /\
  uac_kinds x86_32 ILongLong IULong = ILongLong.
Proof. repeat split; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Integer literal typing (C99 6.4.4.1p5)                                    *)
(** ------------------------------------------------------------------------- *)

(** [lit_suffix]: [u] flag and number of [l]s (0, 1, 2). *)
Definition literal_candidates (decimal u : bool) (nl : Z) : list ikind :=
  match u, nl with
  | false, 0 => if decimal then [IInt; ILong; ILongLong]
                else [IInt; IUInt; ILong; IULong; ILongLong; IULongLong]
  | true, 0 => [IUInt; IULong; IULongLong]
  | false, 1 => if decimal then [ILong; ILongLong] else [ILong; IULong; ILongLong; IULongLong]
  | true, 1 => [IULong; IULongLong]
  | false, _ => if decimal then [ILongLong] else [ILongLong; IULongLong]
  | true, _ => [IULongLong]
  end.

Fixpoint first_fit (md : machdep) (v : Z) (l : list ikind) : option ikind :=
  match l with
  | [] => None
  | k :: r => if in_ik md k v then Some k else first_fit md v r
  end.

Definition literal_type (md : machdep) (v : Z) (decimal u : bool) (nl : Z) : option ikind :=
  first_fit md v (literal_candidates decimal u nl).

Lemma first_fit_sound : forall md v l k, first_fit md v l = Some k -> In k l /\ in_ik md k v = true.
Proof.
  intros md v l; induction l as [|a r IH]; simpl; intros k H; [discriminate|].
  destruct (in_ik md a v) eqn:E.
  - inversion H; subst. split; [left; reflexivity | exact E].
  - destruct (IH k H) as [H1 H2]. split; [right; exact H1 | exact H2].
Qed.

Lemma first_fit_first : forall md v l k pre post,
  l = pre ++ k :: post -> first_fit md v l = Some k ->
  NoDup l -> forall k', In k' pre -> in_ik md k' v = false.
Proof.
  intros md v l k pre; revert l. induction pre as [|a pre IH]; intros l post El Hf Hnd k' Hin.
  - destruct Hin.
  - subst l. simpl in Hf. destruct Hin as [<-|Hin].
    + destruct (in_ik md a v) eqn:E; [|reflexivity].
      inversion Hf; subst. inversion Hnd; subst. exfalso. apply H1.
      apply in_or_app. right. left. reflexivity.
    + destruct (in_ik md a v) eqn:E.
      * inversion Hf; subst. inversion Hnd; subst. exfalso. apply H1.
        apply in_or_app. right. left. reflexivity.
      * eapply IH; [reflexivity| exact Hf | inversion Hnd; assumption | exact Hin].
Qed.

Theorem literal_type_fits : forall md v d u nl k,
  literal_type md v d u nl = Some k -> in_ik md k v = true.
Proof. intros. eapply first_fit_sound; eauto. Qed.

(** The examples measured in the differential campaign ([sizeof] of the
    literal) on [x86_64]: [0x80000000] is [unsigned int], [2147483648] is
    [long], [4294967295] is [long], [0x7fffffffffffffff] is [long]. *)
Theorem literal_type_examples :
  literal_type x86_64 2147483648 false false 0 = Some IUInt /\
  literal_type x86_64 2147483648 true false 0 = Some ILong /\
  literal_type x86_64 4294967295 true false 0 = Some ILong /\
  literal_type x86_64 9223372036854775807 false false 0 = Some ILong /\
  literal_type x86_32 4294967295 true false 0 = Some ILongLong /\
  literal_type x86_32 4294967295 false false 0 = Some IUInt /\
  literal_type x86_64 18446744073709551615 true false 0 = None.
Proof. repeat split; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Casts: [need_cast]                                                        *)
(** ------------------------------------------------------------------------- *)

(** Upstream [Cil.need_cast] on arithmetic types: a cast is elided iff the
    types are equal (attributes removed). *)
Definition need_cast_upstream (t1 t2 : atype) : bool := negb (atype_eqb t1 t2).

(** Value of an integer object of type [t] converted to type [t']. *)
Definition conv_at (md : machdep) (t : atype) (v : Z) : Z :=
  match t with
  | AInt k => conv_ik md k v
  | ABit IBool _ => if v =? 0 then 0 else 1
  | ABit k w => wrap_bits w (ik_signed md k) v
  | AFloat _ => v
  end.

(** Verified cast elision on integer types: a cast from [t1] to [t2] can be
    dropped when every value of [t1] is a value of [t2] (value-preserving),
    which includes the equal-type case of upstream. *)
Definition range_included (md : machdep) (t1 t2 : atype) : bool :=
  is_integral t1 && is_integral t2 &&
  (at_min md t2 <=? at_min md t1) && (at_max md t1 <=? at_max md t2).

Definition need_cast (md : machdep) (t1 t2 : atype) : bool :=
  negb (atype_eqb t1 t2 || range_included md t1 t2).

Lemma atype_eqb_eq : forall a b, atype_eqb a b = true -> a = b.
Proof.
  intros [k1|k1 w1|[]] [k2|k2 w2|[]]; simpl; intro H; try discriminate; try reflexivity.
  - apply ikind_eqb_eq in H; subst; reflexivity.
  - apply andb_prop in H as [H1 H2]. apply ikind_eqb_eq in H1. apply Z.eqb_eq in H2. subst; reflexivity.
Qed.

Definition at_wf (md : machdep) (t : atype) : Prop :=
  match t with ABit _ w => 1 <= w | _ => True end.

Lemma conv_at_id : forall md t v, md_wf md -> at_wf md t -> in_at md t v = true -> conv_at md t v = v.
Proof.
  intros md [k|k w|f] v Hwf Hw H; unfold in_at in H; simpl in *.
  - apply conv_ik_id; [exact Hwf | exact H].
  - apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
    destruct k;
      try (destruct (Z.eqb_spec v 0); simpl in *; lia);
      (apply wrap_bits_id; [lia | split; assumption]).
  - reflexivity.
Qed.

(** [cast_elision_sound]: when [need_cast] says no cast is needed, the
    conversion is the identity on every value of the source type. *)
Theorem cast_elision_sound : forall md t1 t2 v,
  md_wf md -> at_wf md t2 -> is_integral t1 = true ->
  need_cast md t1 t2 = false -> in_at md t1 v = true -> conv_at md t2 v = v.
Proof.
  intros md t1 t2 v Hwf Hw2 Hi Hn Hv. unfold need_cast in Hn.
  apply negb_false_iff in Hn. apply orb_prop in Hn as [E|R].
  - apply atype_eqb_eq in E; subst. apply conv_at_id; assumption.
  - apply conv_at_id; [exact Hwf | exact Hw2|].
    unfold range_included in R. apply andb_prop in R as [R R4]. apply andb_prop in R as [R R3].
    apply Z.leb_le in R3; apply Z.leb_le in R4.
    unfold in_at in *. apply andb_prop in Hv as [V1 V2]. apply Z.leb_le in V1; apply Z.leb_le in V2.
    apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

(** Upstream elision is subsumed: whenever upstream drops a cast, so does
    the verified [need_cast]. *)
Theorem need_cast_upstream_sound : forall md t1 t2,
  need_cast_upstream t1 t2 = false -> need_cast md t1 t2 = false.
Proof.
  intros md t1 t2 H. unfold need_cast_upstream, need_cast in *.
  apply negb_false_iff in H. rewrite H. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** Conditional operator typing (6.5.15p5, arithmetic operands)               *)
(** ------------------------------------------------------------------------- *)

Definition ternary_type (md : machdep) (t2 t3 : atype) : atype := usual_arith_conv md t2 t3.

Theorem ternary_type_comm : forall md t2 t3, ternary_type md t2 t3 = ternary_type md t3 t2.
Proof. intros; apply usual_arith_conv_comm. Qed.

(** [(c ? s.u31 : 0u)] has type [unsigned int], [(c ? s.u31 : s.uc)] has type
    [int] (both bit-fields promote to [int]). *)
Theorem ternary_type_examples :
  ternary_type x86_64 (ABit IUInt 31) (AInt IUInt) = AInt IUInt /\
  ternary_type x86_64 (ABit IUInt 31) (ABit IUChar 3) = AInt IInt /\
  ternary_type x86_64 (AInt IInt) (AInt ILong) = AInt ILong.
Proof. repeat split; reflexivity. Qed.
