(** * EqCompCertBridge: Equality_core against upstream CompCert 3.18

    Direct formal bridge linking [EqualityVerified.EqTypes] to upstream
    CompCert 3.18 ([compcert.lib.Integers], [compcert.lib.Floats],
    [compcert.common.Values], [compcert.common.Memory],
    [compcert.cfrontend.Ctypes], [compcert.cfrontend.Cop],
    [compcert.cfrontend.Clight], and [compcert.cfrontend.ClightBigstep]),
    with zero manual CompCert mirrors.

    Contents:
    1. Value and expression bridge ([cval] <-> CompCert [Values.val],
       [scalar_ty] <-> [Ctypes.type], [sym_expr] <-> [Clight.expr]).
    2. IEEE-754 [-0.0] vs [+0.0] bit-level separation in [Floats.Float] and
       [Floats.Float32], and [Cop.sem_cmp Ceq] / [Oeq] guard soundness
       establishing bit-identical [Values.val] equality under explicit
       preconditions.
    3. Memory and [Sassign] frame separation ([Mem.store] preserves
       [Mem.load], [Cop] operations, and [Clight.eval_expr] on disjoint
       memory footprints; [bridge_sassign_sound] preserves disjoint
       equalities and establishes [lv = rhs] in the post-state).
    4. Clight big-step statement soundness ([ClightBigstep.exec_stmt])
       across [Sskip], [Sset], [Sassign], [Ssequence], [Sifthenelse]
       (including [Oeq] guard soundness on the true branch), and [Sloop]
       (inductive invariant preservation).
    5. Two concrete worked Clight programs proved end-to-end. *)

From Stdlib Require Import ZArith Lia Bool List Eqdep_dec.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EqualityVerified Require Import EqTypes EqCexp EqApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Value and expression bridge ([cval] <-> [Values.val])          *)
(** ========================================================================= *)

Definition cval_to_val (cv : cval) : option val :=
  match cv with
  | CVInt v 8 true => Some (Vint (Int.sign_ext 8 (Int.repr v)))
  | CVInt v 8 false => Some (Vint (Int.zero_ext 8 (Int.repr v)))
  | CVInt v 16 true => Some (Vint (Int.sign_ext 16 (Int.repr v)))
  | CVInt v 16 false => Some (Vint (Int.zero_ext 16 (Int.repr v)))
  | CVInt v 32 _ => Some (Vint (Int.repr v))
  | CVInt v 64 _ => Some (Vlong (Int64.repr v))
  | CVFloat bits64 true => Some (Vfloat (Float.of_bits (Int64.repr bits64)))
  | CVFloat bits32 false => Some (Vsingle (Float32.of_bits (Int.repr bits32)))
  | CVPtr (Z.pos b) ofs => Some (Vptr b (Ptrofs.repr ofs))
  | _ => None
  end.

Definition val_to_cval (ty : scalar_ty) (v : val) : option cval :=
  match ty, v with
  | TyInt 8 true, Vint i => Some (CVInt (Int.signed (Int.sign_ext 8 i)) 8 true)
  | TyInt 8 false, Vint i => Some (CVInt (Int.unsigned (Int.zero_ext 8 i)) 8 false)
  | TyInt 16 true, Vint i => Some (CVInt (Int.signed (Int.sign_ext 16 i)) 16 true)
  | TyInt 16 false, Vint i => Some (CVInt (Int.unsigned (Int.zero_ext 16 i)) 16 false)
  | TyInt 32 true, Vint i => Some (CVInt (Int.signed i) 32 true)
  | TyInt 32 false, Vint i => Some (CVInt (Int.unsigned i) 32 false)
  | TyInt 64 true, Vlong l => Some (CVInt (Int64.signed l) 64 true)
  | TyInt 64 false, Vlong l => Some (CVInt (Int64.unsigned l) 64 false)
  | TyFloat true, Vfloat f => Some (CVFloat (Int64.unsigned (Float.to_bits f)) true)
  | TyFloat false, Vsingle f => Some (CVFloat (Int.unsigned (Float32.to_bits f)) false)
  | TyPtr, Vptr b ofs => Some (CVPtr (Z.pos b) (Ptrofs.unsigned ofs))
  | _, _ => None
  end.

Definition ctype_to_scalar_ty (t : type) : option scalar_ty :=
  match t with
  | Tint I8 Signed _ => Some (TyInt 8 true)
  | Tint I8 Unsigned _ => Some (TyInt 8 false)
  | Tint I16 Signed _ => Some (TyInt 16 true)
  | Tint I16 Unsigned _ => Some (TyInt 16 false)
  | Tint I32 Signed _ => Some (TyInt 32 true)
  | Tint I32 Unsigned _ => Some (TyInt 32 false)
  | Tlong Signed _ => Some (TyInt 64 true)
  | Tlong Unsigned _ => Some (TyInt 64 false)
  | Tfloat F64 _ => Some (TyFloat true)
  | Tfloat F32 _ => Some (TyFloat false)
  | Tpointer _ _ => Some TyPtr
  | _ => None
  end.

Definition scalar_ty_to_ctype (st : scalar_ty) : option type :=
  match st with
  | TyInt 8 true => Some (Tint I8 Signed noattr)
  | TyInt 8 false => Some (Tint I8 Unsigned noattr)
  | TyInt 16 true => Some (Tint I16 Signed noattr)
  | TyInt 16 false => Some (Tint I16 Unsigned noattr)
  | TyInt 32 true => Some (Tint I32 Signed noattr)
  | TyInt 32 false => Some (Tint I32 Unsigned noattr)
  | TyInt 64 true => Some (Tlong Signed noattr)
  | TyInt 64 false => Some (Tlong Unsigned noattr)
  | TyFloat true => Some (Tfloat F64 noattr)
  | TyFloat false => Some (Tfloat F32 noattr)
  | TyPtr => Some (Tpointer Tvoid noattr)
  | _ => None
  end.

Theorem cval_to_val_of_val_to_cval_int32 : forall sg i cv,
  val_to_cval (TyInt 32 sg) (Vint i) = Some cv ->
  cval_to_val cv = Some (Vint i).
Proof.
  intros [|] i cv H; simpl in H; inversion H; subst; simpl; f_equal; f_equal.
  - apply Int.repr_signed.
  - apply Int.repr_unsigned.
Qed.

Theorem cval_to_val_of_val_to_cval_int64 : forall sg l cv,
  val_to_cval (TyInt 64 sg) (Vlong l) = Some cv ->
  cval_to_val cv = Some (Vlong l).
Proof.
  intros [|] l cv H; simpl in H; inversion H; subst; simpl; f_equal; f_equal.
  - apply Int64.repr_signed.
  - apply Int64.repr_unsigned.
Qed.

Theorem cval_to_val_of_val_to_cval_float : forall f cv,
  val_to_cval (TyFloat true) (Vfloat f) = Some cv ->
  cval_to_val cv = Some (Vfloat f).
Proof.
  intros f cv H; simpl in H; inversion H; subst; simpl.
  rewrite Int64.repr_unsigned, Float.of_to_bits. reflexivity.
Qed.

Theorem cval_to_val_of_val_to_cval_single : forall f cv,
  val_to_cval (TyFloat false) (Vsingle f) = Some cv ->
  cval_to_val cv = Some (Vsingle f).
Proof.
  intros f cv H; simpl in H; inversion H; subst; simpl.
  rewrite Int.repr_unsigned, Float32.of_to_bits. reflexivity.
Qed.

Theorem cval_to_val_of_val_to_cval_ptr : forall b ofs cv,
  val_to_cval TyPtr (Vptr b ofs) = Some cv ->
  cval_to_val cv = Some (Vptr b ofs).
Proof.
  intros b ofs cv H; simpl in H; inversion H; subst; simpl.
  rewrite Ptrofs.repr_unsigned. reflexivity.
Qed.

Theorem val_to_cval_of_cval_to_val_float : forall bits64,
  0 <= bits64 <= Int64.max_unsigned ->
  val_to_cval (TyFloat true) (Vfloat (Float.of_bits (Int64.repr bits64))) =
  Some (CVFloat bits64 true).
Proof.
  intros bits64 Hr. simpl.
  rewrite Float.to_of_bits.
  rewrite Int64.unsigned_repr by exact Hr.
  reflexivity.
Qed.

Theorem val_to_cval_of_cval_to_val_single : forall bits32,
  0 <= bits32 <= Int.max_unsigned ->
  val_to_cval (TyFloat false) (Vsingle (Float32.of_bits (Int.repr bits32))) =
  Some (CVFloat bits32 false).
Proof.
  intros bits32 Hr. simpl.
  rewrite Float32.to_of_bits.
  rewrite Int.unsigned_repr by exact Hr.
  reflexivity.
Qed.

Theorem val_to_cval_of_cval_to_val_ptr : forall b ofs,
  0 <= ofs <= Ptrofs.max_unsigned ->
  val_to_cval TyPtr (Vptr b (Ptrofs.repr ofs)) = Some (CVPtr (Z.pos b) ofs).
Proof.
  intros b ofs Hr. simpl.
  rewrite Ptrofs.unsigned_repr by exact Hr.
  reflexivity.
Qed.

(** Full-width value round-trip and injectivity: equal [cval] implies
    bit-identical CompCert [Values.val]. *)
Definition is_full_width_scalar (ty : scalar_ty) : Prop :=
  match ty with
  | TyInt bits _ => bits = 32 \/ bits = 64
  | TyFloat _ | TyPtr => True
  end.

Theorem cval_to_val_roundtrip : forall ty v cv,
  is_full_width_scalar ty ->
  val_to_cval ty v = Some cv ->
  cval_to_val cv = Some v.
Proof.
  intros ty v cv Hfull Hv.
  destruct ty as [bits sg | d |]; simpl in Hfull.
  - destruct Hfull as [Hbits | Hbits]; subst bits; destruct sg, v; try discriminate;
      first [eapply cval_to_val_of_val_to_cval_int32; exact Hv
            | eapply cval_to_val_of_val_to_cval_int64; exact Hv].
  - destruct d, v; try discriminate.
    + eapply cval_to_val_of_val_to_cval_float; exact Hv.
    + eapply cval_to_val_of_val_to_cval_single; exact Hv.
  - destruct v; try discriminate.
    eapply cval_to_val_of_val_to_cval_ptr; exact Hv.
Qed.

Theorem val_to_cval_injective : forall ty v1 v2 cv,
  is_full_width_scalar ty ->
  val_to_cval ty v1 = Some cv ->
  val_to_cval ty v2 = Some cv ->
  v1 = v2.
Proof.
  intros ty v1 v2 cv Hfull H1 H2.
  pose proof (cval_to_val_roundtrip ty v1 cv Hfull H1) as R1.
  pose proof (cval_to_val_roundtrip ty v2 cv Hfull H2) as R2.
  congruence.
Qed.

(** Syntactic translation of a core scalar Clight expression fragment to
    [EqTypes.sym_expr]. *)
Definition tr_unop (op : unary_operation) : option unop :=
  match op with
  | Oneg => Some UNeg
  | Onotint => Some UBitNot
  | Onotbool => Some ULNot
  | _ => None
  end.

Definition tr_binop (op : binary_operation) : option binop :=
  match op with
  | Oadd => Some BAdd
  | Osub => Some BSub
  | Omul => Some BMul
  | Odiv => Some BDiv
  | Omod => Some BMod
  | Oand => Some BBitAnd
  | Oor => Some BBitOr
  | Oxor => Some BBitXor
  | Oshl => Some BShl
  | Oshr => Some BShr
  | Oeq => Some BEq
  | One => Some BNe
  | Olt => Some BLt
  | Ole => Some BLe
  | Ogt => Some BGt
  | Oge => Some BGe
  end.

Fixpoint tr_clight_expr (a : expr) : option sym_expr :=
  match a with
  | Econst_int i ty =>
      match ctype_to_scalar_ty ty with
      | Some (TyInt bits sg) =>
          let z := if sg then Int.signed i else Int.unsigned i in
          Some (EConstInt z bits sg)
      | _ => None
      end
  | Econst_long l ty =>
      match ctype_to_scalar_ty ty with
      | Some (TyInt 64 sg) =>
          let z := if sg then Int64.signed l else Int64.unsigned l in
          Some (EConstInt z 64 sg)
      | _ => None
      end
  | Econst_float f (Tfloat F64 _) =>
      Some (EConstFloat (Int64.unsigned (Float.to_bits f)) true)
  | Econst_single f (Tfloat F32 _) =>
      Some (EConstFloat (Int.unsigned (Float32.to_bits f)) false)
  | Evar id ty =>
      match ctype_to_scalar_ty ty with
      | Some sty => Some (ELVar (Z.pos id) sty (attr_volatile (attr_of_type ty)))
      | None => None
      end
  | Ederef p ty =>
      match tr_clight_expr p, ctype_to_scalar_ty ty with
      | Some sp, Some sty => Some (ELMem sp sty (attr_volatile (attr_of_type ty)))
      | _, _ => None
      end
  | Eaddrof lv _ =>
      match tr_clight_expr lv with
      | Some slv => Some (EAddrOf slv)
      | None => None
      end
  | Eunop op a1 ty =>
      match tr_unop op, tr_clight_expr a1, ctype_to_scalar_ty ty with
      | Some sop, Some s1, Some sty => Some (EUnOp sop s1 sty)
      | _, _, _ => None
      end
  | Ebinop op a1 a2 ty =>
      match tr_binop op, tr_clight_expr a1, tr_clight_expr a2, ctype_to_scalar_ty ty with
      | Some sop, Some s1, Some s2, Some sty => Some (EBinOp sop s1 s2 sty)
      | _, _, _, _ => None
      end
  | Ecast a1 ty =>
      match tr_clight_expr a1, ctype_to_scalar_ty ty with
      | Some s1, Some sty => Some (ECast sty s1)
      | _, _ => None
      end
  | _ => None
  end.

Theorem tr_clight_const_float_agree : forall ge e le m st f a se cv,
  tr_clight_expr (Econst_float f (Tfloat F64 a)) = Some se ->
  eval_sym_expr st se = Some cv ->
  cval_to_val cv = Some (Vfloat f) /\ eval_expr ge e le m (Econst_float f (Tfloat F64 a)) (Vfloat f).
Proof.
  intros ge e le m st f a se cv Htr Hev.
  simpl in Htr. inversion Htr; subst.
  simpl in Hev. inversion Hev; subst.
  split.
  - simpl. rewrite Int64.repr_unsigned, Float.of_to_bits. reflexivity.
  - constructor.
Qed.

Theorem tr_clight_const_single_agree : forall ge e le m st f a se cv,
  tr_clight_expr (Econst_single f (Tfloat F32 a)) = Some se ->
  eval_sym_expr st se = Some cv ->
  cval_to_val cv = Some (Vsingle f) /\ eval_expr ge e le m (Econst_single f (Tfloat F32 a)) (Vsingle f).
Proof.
  intros ge e le m st f a se cv Htr Hev.
  simpl in Htr. inversion Htr; subst.
  simpl in Hev. inversion Hev; subst.
  split.
  - simpl. rewrite Int.repr_unsigned, Float32.of_to_bits. reflexivity.
  - constructor.
Qed.

(** ========================================================================= *)
(** Section 2: IEEE-754 [-0.0] vs [+0.0] separation and [Oeq] guard soundness *)
(** ========================================================================= *)

(** Concrete bit representations of [+0.0] and [-0.0] in CompCert [Floats]. *)
Theorem float_pos_zero_bits :
  Int64.unsigned (Float.to_bits Float.zero) = 0.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem float_neg_zero_bits :
  Int64.unsigned (Float.to_bits (Float.neg Float.zero)) = ieee_neg_zero true.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem float_neg_zero_bits_ne_pos_zero_bits :
  Float.to_bits (Float.neg Float.zero) <> Float.to_bits Float.zero.
Proof.
  intro H.
  assert (Hu : Int64.unsigned (Float.to_bits (Float.neg Float.zero)) =
               Int64.unsigned (Float.to_bits Float.zero)) by (rewrite H; reflexivity).
  rewrite float_neg_zero_bits, float_pos_zero_bits in Hu.
  vm_compute in Hu. discriminate.
Qed.

Theorem float_neg_zero_ne_pos_zero :
  Float.neg Float.zero <> Float.zero.
Proof.
  intro H. apply float_neg_zero_bits_ne_pos_zero_bits. rewrite H. reflexivity.
Qed.

(** Even though [Float.neg Float.zero <> Float.zero] at bit level, C99 [==]
    ([Cop.sem_cmp Ceq]) returns [Some Val.true]! *)
Theorem float_sem_cmp_neg_zero_pos_zero_true : forall m a1 a2,
  Cop.sem_cmp Ceq
    (Vfloat (Float.neg Float.zero)) (Tfloat F64 a1)
    (Vfloat Float.zero) (Tfloat F64 a2) m = Some Vtrue.
Proof.
  intros m a1 a2.
  unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.sem_binarith,
         classify_binarith, Cop.sem_cast, classify_cast.
  simpl. reflexivity.
Qed.

Theorem float32_pos_zero_bits :
  Int.unsigned (Float32.to_bits Float32.zero) = 0.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem float32_neg_zero_bits :
  Int.unsigned (Float32.to_bits (Float32.neg Float32.zero)) = ieee_neg_zero false.
Proof.
  vm_compute. reflexivity.
Qed.

Theorem float32_neg_zero_bits_ne_pos_zero_bits :
  Float32.to_bits (Float32.neg Float32.zero) <> Float32.to_bits Float32.zero.
Proof.
  intro H.
  assert (Hu : Int.unsigned (Float32.to_bits (Float32.neg Float32.zero)) =
               Int.unsigned (Float32.to_bits Float32.zero)) by (rewrite H; reflexivity).
  rewrite float32_neg_zero_bits, float32_pos_zero_bits in Hu.
  vm_compute in Hu. discriminate.
Qed.

Theorem float32_neg_zero_ne_pos_zero :
  Float32.neg Float32.zero <> Float32.zero.
Proof.
  intro H. apply float32_neg_zero_bits_ne_pos_zero_bits. rewrite H. reflexivity.
Qed.

Theorem float32_sem_cmp_neg_zero_pos_zero_true : forall m a1 a2,
  Cop.sem_cmp Ceq
    (Vsingle (Float32.neg Float32.zero)) (Tfloat F32 a1)
    (Vsingle Float32.zero) (Tfloat F32 a2) m = Some Vtrue.
Proof.
  intros m a1 a2.
  unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.sem_binarith,
         classify_binarith, Cop.sem_cast, classify_cast.
  simpl. reflexivity.
Qed.

(** Axiom-free proof that IEEE-754 [Bcompare = Some Eq] implies exact
    structural equality except on the signed-zero pair [(+0.0, -0.0)]. *)
Lemma Bcompare_eq_or_zeros : forall prec emax (x y : binary_float prec emax),
  Bcompare prec emax x y = Some Eq ->
  x = y \/
  (exists s1 s2, x = B754_zero prec emax s1 /\ y = B754_zero prec emax s2 /\ s1 <> s2).
Proof.
  intros prec emax x y Hcmp.
  destruct x as [sx | sx | sx plx Hx | sx mx ex Hx];
  destruct y as [sy | sy | sy ply Hy | sy my ey Hy];
  destruct sx, sy; simpl in Hcmp; try discriminate;
    try (left; reflexivity).
  - right. exists true, false. repeat split; discriminate.
  - right. exists false, true. repeat split; discriminate.
  - unfold Bcompare, BinarySingleNaN.Bcompare, B2BSN, BinarySingleNaN.B2SF,
           Corelib.Floats.SpecFloat.SFcompare in Hcmp.
    destruct (Z.compare ex ey) eqn:He;
    destruct (Pos.compare_cont Eq mx my) eqn:Hm; simpl in Hcmp; try discriminate.
    apply Z.compare_eq in He. subst ey.
    change (Pos.compare mx my = Eq) in Hm.
    apply Pos.compare_eq in Hm. subst my.
    left. f_equal. apply (UIP_dec Bool.bool_dec).
  - unfold Bcompare, BinarySingleNaN.Bcompare, B2BSN, BinarySingleNaN.B2SF,
           Corelib.Floats.SpecFloat.SFcompare in Hcmp.
    destruct (Z.compare ex ey) eqn:He;
    destruct (Pos.compare_cont Eq mx my) eqn:Hm; simpl in Hcmp; try discriminate.
    apply Z.compare_eq in He. subst ey.
    change (Pos.compare mx my = Eq) in Hm.
    apply Pos.compare_eq in Hm. subst my.
    left. f_equal. apply (UIP_dec Bool.bool_dec).
Qed.

Local Transparent Float.cmp Float.compare Float.neg Float.zero
                  Float32.cmp Float32.compare Float32.neg Float32.zero.

Lemma float_cmp_eq_or_signed_zeros : forall f1 f2 : float,
  Float.cmp Ceq f1 f2 = true ->
  f1 = f2 \/
  (f1 = Float.zero /\ f2 = Float.neg Float.zero) \/
  (f1 = Float.neg Float.zero /\ f2 = Float.zero).
Proof.
  intros f1 f2 Hcmp.
  unfold Float.cmp, Float.compare, cmp_of_comparison in Hcmp.
  destruct (Bcompare 53 1024 f1 f2) as [[] |] eqn:Eb; try discriminate.
  destruct (Bcompare_eq_or_zeros 53 1024 f1 f2 Eb) as [Heq | [s1 [s2 [H1 [H2 Hne]]]]].
  - left. exact Heq.
  - right. destruct s1, s2; try contradiction.
    + right. subst. split; reflexivity.
    + left. subst. split; reflexivity.
Qed.

Lemma float32_cmp_eq_or_signed_zeros : forall f1 f2 : float32,
  Float32.cmp Ceq f1 f2 = true ->
  f1 = f2 \/
  (f1 = Float32.zero /\ f2 = Float32.neg Float32.zero) \/
  (f1 = Float32.neg Float32.zero /\ f2 = Float32.zero).
Proof.
  intros f1 f2 Hcmp.
  unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hcmp.
  destruct (Bcompare 24 128 f1 f2) as [[] |] eqn:Eb; try discriminate.
  destruct (Bcompare_eq_or_zeros 24 128 f1 f2 Eb) as [Heq | [s1 [s2 [H1 [H2 Hne]]]]].
  - left. exact Heq.
  - right. destruct s1, s2; try contradiction.
    + right. subst. split; reflexivity.
    + left. subst. split; reflexivity.
Qed.

(** Explicit preconditions under which CompCert [Cop.sem_cmp Ceq v1 ty1 v2 ty2 m = Some Val.true]
    guarantees bit-identical [v1 = v2]:
    - Both operands have matching scalar category and width (no implicit
      integer-to-float or int-to-long widening conversion), and
    - For floating-point operands, [(v1, v2)] is not a signed-zero pair
      [(+0.0, -0.0)] or [(-0.0, +0.0)]. *)
Definition no_signed_zero_pair_f64 (f1 f2 : float) : Prop :=
  ~ ((f1 = Float.zero /\ f2 = Float.neg Float.zero) \/
     (f1 = Float.neg Float.zero /\ f2 = Float.zero)).

Definition no_signed_zero_pair_f32 (f1 f2 : float32) : Prop :=
  ~ ((f1 = Float32.zero /\ f2 = Float32.neg Float32.zero) \/
     (f1 = Float32.neg Float32.zero /\ f2 = Float32.zero)).

Inductive oeq_guard_precond : val -> type -> val -> type -> Prop :=
| ogp_int32 : forall i1 i2 s1 s2 a1 a2,
    oeq_guard_precond (Vint i1) (Tint I32 s1 a1) (Vint i2) (Tint I32 s2 a2)
| ogp_int64 : forall l1 l2 s1 s2 a1 a2,
    oeq_guard_precond (Vlong l1) (Tlong s1 a1) (Vlong l2) (Tlong s2 a2)
| ogp_float64 : forall f1 f2 a1 a2,
    no_signed_zero_pair_f64 f1 f2 ->
    oeq_guard_precond (Vfloat f1) (Tfloat F64 a1) (Vfloat f2) (Tfloat F64 a2)
| ogp_float32 : forall f1 f2 a1 a2,
    no_signed_zero_pair_f32 f1 f2 ->
    oeq_guard_precond (Vsingle f1) (Tfloat F32 a1) (Vsingle f2) (Tfloat F32 a2)
| ogp_ptr : forall v1 v2 t1 t2 a1 a2,
    oeq_guard_precond v1 (Tpointer t1 a1) v2 (Tpointer t2 a2).

Lemma val_of_bool_true_inv : forall b,
  Val.of_bool b = Vtrue -> b = true.
Proof.
  intros [|] H; [reflexivity |].
  unfold Val.of_bool, Vtrue, Vfalse in H.
  inversion H.
Qed.

Lemma cmplu_bool_eq_true : forall vp v1 v2,
  Val.cmplu_bool vp Ceq v1 v2 = Some true -> v1 = v2.
Proof.
  intros vp v1 v2 H.
  destruct v1, v2; simpl in H; try discriminate.
  - inversion H as [He]. unfold Int64.cmpu in He.
    apply Int64.same_if_eq in He. subst. reflexivity.
  - destruct (negb Archi.ptr64); [discriminate |].
    destruct (Int64.eq i Int64.zero && _); [discriminate | discriminate].
  - destruct (negb Archi.ptr64); [discriminate |].
    destruct (Int64.eq i0 Int64.zero && _); [discriminate | discriminate].
  - destruct (negb Archi.ptr64); [discriminate |].
    destruct (eq_block b b0) as [Hb | Hb].
    + subst b0. destruct (_ && _); [| discriminate].
      inversion H as [Ho]. unfold Ptrofs.cmpu in Ho.
      apply Ptrofs.same_if_eq in Ho. subst. reflexivity.
    + destruct (_ && _); discriminate.
Qed.

Lemma cmpu_bool_eq_true : forall vp v1 v2,
  Val.cmpu_bool vp Ceq v1 v2 = Some true -> v1 = v2.
Proof.
  intros vp v1 v2 H.
  destruct v1, v2; simpl in H; try discriminate.
  inversion H as [He]. unfold Int.cmpu in He.
  apply Int.same_if_eq in He. subst. reflexivity.
Qed.

(** Main [Cop.sem_cmp Ceq] guard soundness theorem: under [oeq_guard_precond],
    [Cop.sem_cmp Ceq v1 ty1 v2 ty2 m = Some Val.true] implies bit-identical
    [v1 = v2]. *)
Theorem bridge_sem_cmp_eq_sound : forall v1 ty1 v2 ty2 m,
  oeq_guard_precond v1 ty1 v2 ty2 ->
  Cop.sem_cmp Ceq v1 ty1 v2 ty2 m = Some Vtrue ->
  v1 = v2.
Proof.
  intros v1 ty1 v2 ty2 m Hpre Hcmp.
  inversion Hpre; subst.
  - (* 32-bit integers *)
    unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.sem_binarith,
           classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    destruct s1, s2; simpl in Hcmp; inversion Hcmp as [Hb];
      apply val_of_bool_true_inv in Hb;
      unfold Int.cmp, Int.cmpu in Hb;
      apply Int.same_if_eq in Hb; unfold cast_int_int in Hb; subst; reflexivity.
  - (* 64-bit integers *)
    unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.sem_binarith,
           classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    destruct s1, s2; simpl in Hcmp; inversion Hcmp as [Hb];
      apply val_of_bool_true_inv in Hb;
      unfold Int64.cmp, Int64.cmpu in Hb;
      apply Int64.same_if_eq in Hb; subst; reflexivity.
  - (* 64-bit IEEE-754 floats *)
    unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.sem_binarith,
           classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    simpl in Hcmp. inversion Hcmp as [Hb].
    apply val_of_bool_true_inv in Hb.
    destruct (float_cmp_eq_or_signed_zeros f1 f2 Hb) as [Heq | Hz].
    + subst. reflexivity.
    + contradiction.
  - (* 32-bit IEEE-754 singles *)
    unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.sem_binarith,
           classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    simpl in Hcmp. inversion Hcmp as [Hb].
    apply val_of_bool_true_inv in Hb.
    destruct (float32_cmp_eq_or_signed_zeros f1 f2 Hb) as [Heq | Hz].
    + subst. reflexivity.
    + contradiction.
  - (* pointers *)
    unfold Cop.sem_cmp, classify_cmp, typeconv, Cop.cmp_ptr in Hcmp.
    simpl in Hcmp.
    destruct Archi.ptr64;
      destruct (Val.cmplu_bool _ _ _ _) eqn:E || destruct (Val.cmpu_bool _ _ _ _) eqn:E;
      simpl in Hcmp; try discriminate;
      inversion Hcmp as [Hb]; apply val_of_bool_true_inv in Hb; subst;
      first [eapply cmplu_bool_eq_true; exact E | eapply cmpu_bool_eq_true; exact E].
Qed.

Lemma bool_val_vfalse_not_true : forall ty m,
  Cop.bool_val Vfalse ty m <> Some true.
Proof.
  intros ty m H.
  unfold Cop.bool_val in H.
  destruct (classify_bool ty); unfold Vfalse in H; simpl in H;
    try rewrite Int.eq_true in H; simpl in H; discriminate.
Qed.

Lemma val_of_bool_cases : forall b, Val.of_bool b = Vtrue \/ Val.of_bool b = Vfalse.
Proof. intros [|]; auto. Qed.

Lemma sem_cmp_eq_returns_bool : forall v1 ty1 v2 ty2 m v,
  oeq_guard_precond v1 ty1 v2 ty2 ->
  Cop.sem_cmp Ceq v1 ty1 v2 ty2 m = Some v ->
  v = Vtrue \/ v = Vfalse.
Proof.
  intros v1 ty1 v2 ty2 m v Hpre Hcmp.
  inversion Hpre; subst; unfold Cop.sem_cmp, classify_cmp, typeconv in Hcmp.
  - unfold Cop.sem_binarith, classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    destruct s1, s2; simpl in Hcmp; inversion Hcmp; subst; apply val_of_bool_cases.
  - unfold Cop.sem_binarith, classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    destruct s1, s2; simpl in Hcmp; inversion Hcmp; subst; apply val_of_bool_cases.
  - unfold Cop.sem_binarith, classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    simpl in Hcmp; inversion Hcmp; subst; apply val_of_bool_cases.
  - unfold Cop.sem_binarith, classify_binarith, Cop.sem_cast, classify_cast in Hcmp.
    simpl in Hcmp; inversion Hcmp; subst; apply val_of_bool_cases.
  - unfold Cop.cmp_ptr in Hcmp. simpl in Hcmp.
    destruct Archi.ptr64;
      [destruct (Val.cmplu_bool (Mem.valid_pointer m) Ceq v1 v2) as [[|] |]
      |destruct (Val.cmpu_bool (Mem.valid_pointer m) Ceq v1 v2) as [[|] |]];
      simpl in Hcmp; try discriminate; inversion Hcmp; auto.
Qed.

(** When a Clight [Ebinop Oeq a1 a2 ty] evaluates to a truthy boolean value
    in [(ge, e, le, m)] under [oeq_guard_precond], [a1] and [a2] evaluate to
    bit-identical [Values.val]. *)
Theorem bridge_eval_oeq_true_sound : forall ge e le m a1 a2 ty v,
  eval_expr ge e le m (Ebinop Oeq a1 a2 ty) v ->
  Cop.bool_val v ty m = Some true ->
  (forall v1 v2,
     eval_expr ge e le m a1 v1 ->
     eval_expr ge e le m a2 v2 ->
     oeq_guard_precond v1 (typeof a1) v2 (typeof a2)) ->
  exists v0, eval_expr ge e le m a1 v0 /\ eval_expr ge e le m a2 v0.
Proof.
  intros ge e le m a1 a2 ty v Hev Hbool Hpre.
  inversion Hev as [ | | | | | | | op' a1' a2' ty' v1 v2 v' H1 H2 Hbin | | | | a' loc ofs bf v' Hlv ]; subst.
  - simpl in Hbin.
    specialize (Hpre v1 v2 H1 H2).
    destruct (sem_cmp_eq_returns_bool v1 (typeof a1) v2 (typeof a2) m v Hpre Hbin) as [Hv | Hv];
      subst v; [| exfalso; eapply bool_val_vfalse_not_true; exact Hbool].
    pose proof (bridge_sem_cmp_eq_sound v1 (typeof a1) v2 (typeof a2) m Hpre Hbin) as Heq.
    subst v2. exists v1. split; assumption.
  - inversion Hlv.
Qed.

(** ========================================================================= *)
(** Section 3: Memory and [Sassign] frame separation ([Mem.store])            *)
(** ========================================================================= *)

(** Determinism of [Clight.eval_expr] and [Clight.eval_lvalue]. *)
Lemma deref_loc_det : forall ty m b ofs bf v1 v2,
  deref_loc ty m b ofs bf v1 ->
  deref_loc ty m b ofs bf v2 ->
  v1 = v2.
Proof.
  intros ty m b ofs bf v1 v2 H1 H2.
  inversion H1; inversion H2; subst; try congruence.
  match goal with
  | Ha : load_bitfield _ _ _ _ _ _ _ v1, Hb : load_bitfield _ _ _ _ _ _ _ v2 |- _ =>
      inversion Ha; inversion Hb; subst; congruence
  end.
Qed.

Lemma eval_expr_lvalue_det : forall ge e le m,
  (forall a v1, eval_expr ge e le m a v1 ->
     forall v2, eval_expr ge e le m a v2 -> v1 = v2) /\
  (forall a b1 o1 bf1, eval_lvalue ge e le m a b1 o1 bf1 ->
     forall b2 o2 bf2, eval_lvalue ge e le m a b2 o2 bf2 ->
     b1 = b2 /\ o1 = o2 /\ bf1 = bf2).
Proof.
  intros ge e le m.
  apply eval_expr_lvalue_ind.
  - intros i ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros f ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros f ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros i ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros id ty v Hle v2 H2. inversion H2; subst; [congruence | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros a ty loc ofs Hlv IH v2 H2.
    inversion H2 as [ | | | | | a' ty' loc' ofs' Hlv' | | | | | | a' loc' ofs' bf' v' Hlv' ]; subst;
      [| inversion Hlv'].
    destruct (IH _ _ _ Hlv') as [Hb [Ho _]]. subst. reflexivity.
  - intros op a ty v1 v Hev IH Hop v2 H2.
    inversion H2 as [ | | | | | | op' a' ty' v1' v' Hev' Hop' | | | | | a' loc' ofs' bf' v' Hlv' ]; subst;
      [| inversion Hlv'].
    pose proof (IH _ Hev') as Hv1. subst. congruence.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop v' H'.
    inversion H' as [ | | | | | | | op' a1' a2' ty' v1' v2' v'' Hev1' Hev2' Hop' | | | | a' loc' ofs' bf' v'' Hlv' ]; subst;
      [| inversion Hlv'].
    pose proof (IH1 _ Hev1') as Hv1. pose proof (IH2 _ Hev2') as Hv2. subst. congruence.
  - intros a ty v1 v Hev IH Hc v2 H2.
    inversion H2 as [ | | | | | | | | a' ty' v1' v' Hev' Hc' | | | a' loc' ofs' bf' v' Hlv' ]; subst;
      [| inversion Hlv'].
    pose proof (IH _ Hev') as Hv1. subst. congruence.
  - intros ty1 ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros ty1 ty v2 H2. inversion H2; subst; [reflexivity | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  - intros a loc ofs bf v Hlv IH Hd v2 H2.
    inversion H2 as [ | | | | | | | | | | | a' loc' ofs' bf' v' Hlv' Hd' ]; subst;
      try (inversion Hlv; fail).
    destruct (IH _ _ _ Hlv') as [Hb [Ho Hbf]]. subst.
    eapply deref_loc_det; eassumption.
  - intros id l ty He b2 o2 bf2 H2. inversion H2; subst; [repeat split; congruence | congruence].
  - intros id l ty He Hg b2 o2 bf2 H2. inversion H2; subst; [congruence | repeat split; congruence].
  - intros a ty l ofs Hev IH b2 o2 bf2 H2.
    inversion H2 as [ | | a' ty' l' ofs' Hev' | | ]; subst.
    pose proof (IH _ Hev') as Hv. inversion Hv; subst. repeat split.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo b2 o2 bf2 H2.
    inversion H2 as [ | | | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' Hco' Hfo' | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' ]; subst;
      try congruence.
    pose proof (IH _ Hev') as Hv. inversion Hv; subst.
    assert (id' = id) by congruence. subst id'.
    assert (co' = co) by congruence. subst co'.
    rewrite Hfo in Hfo'. inversion Hfo'; subst. repeat split.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo b2 o2 bf2 H2.
    inversion H2 as [ | | | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' | a' i' ty' l' ofs' id' co' att' delta' bf' Hev' Hty' Hco' Hfo' ]; subst;
      try congruence.
    pose proof (IH _ Hev') as Hv. inversion Hv; subst.
    assert (id' = id) by congruence. subst id'.
    assert (co' = co) by congruence. subst co'.
    rewrite Hfo in Hfo'. inversion Hfo'; subst. repeat split.
Qed.

Theorem eval_expr_det : forall ge e le m a v1 v2,
  eval_expr ge e le m a v1 ->
  eval_expr ge e le m a v2 ->
  v1 = v2.
Proof.
  intros ge e le m a v1 v2 H1 H2.
  exact (proj1 (eval_expr_lvalue_det ge e le m) a v1 H1 v2 H2).
Qed.

Theorem eval_lvalue_det : forall ge e le m a b1 o1 bf1 b2 o2 bf2,
  eval_lvalue ge e le m a b1 o1 bf1 ->
  eval_lvalue ge e le m a b2 o2 bf2 ->
  b1 = b2 /\ o1 = o2 /\ bf1 = bf2.
Proof.
  intros ge e le m a b1 o1 bf1 b2 o2 bf2 H1 H2.
  exact (proj2 (eval_expr_lvalue_det ge e le m) a b1 o1 bf1 H1 b2 o2 bf2 H2).
Qed.

(** [Mem.store] preserves permissions, hence [Mem.valid_pointer],
    [Mem.weak_valid_pointer], and all [Cop] operations. *)
Lemma valid_pointer_store_eq : forall chunk m b ofs v m' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  Mem.valid_pointer m' b' ofs' = Mem.valid_pointer m b' ofs'.
Proof.
  intros chunk m b ofs v m' b' ofs' Hst.
  destruct (Mem.valid_pointer m' b' ofs') eqn:E1;
  destruct (Mem.valid_pointer m b' ofs') eqn:E2; try reflexivity.
  - apply Mem.valid_pointer_nonempty_perm in E1.
    pose proof (Mem.perm_store_2 _ _ _ _ _ _ Hst _ _ _ _ E1) as Hp.
    apply Mem.valid_pointer_nonempty_perm in Hp. congruence.
  - apply Mem.valid_pointer_nonempty_perm in E2.
    pose proof (Mem.perm_store_1 _ _ _ _ _ _ Hst _ _ _ _ E2) as Hp.
    apply Mem.valid_pointer_nonempty_perm in Hp. congruence.
Qed.

Lemma weak_valid_pointer_store_eq : forall chunk m b ofs v m' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  Mem.weak_valid_pointer m' b' ofs' = Mem.weak_valid_pointer m b' ofs'.
Proof.
  intros chunk m b ofs v m' b' ofs' Hst.
  unfold Mem.weak_valid_pointer.
  rewrite !(valid_pointer_store_eq _ _ _ _ _ _ _ _ Hst).
  reflexivity.
Qed.

Lemma cmplu_bool_ext : forall (vp1 vp2 : block -> Z -> bool) c v1 v2,
  (forall b ofs, vp1 b ofs = vp2 b ofs) ->
  Val.cmplu_bool vp1 c v1 v2 = Val.cmplu_bool vp2 c v1 v2.
Proof.
  intros vp1 vp2 c v1 v2 Hext.
  destruct v1, v2; simpl; try reflexivity;
    repeat rewrite Hext; reflexivity.
Qed.

Lemma cmpu_bool_ext : forall (vp1 vp2 : block -> Z -> bool) c v1 v2,
  (forall b ofs, vp1 b ofs = vp2 b ofs) ->
  Val.cmpu_bool vp1 c v1 v2 = Val.cmpu_bool vp2 c v1 v2.
Proof.
  intros vp1 vp2 c v1 v2 Hext.
  destruct v1, v2; simpl; try reflexivity;
    repeat rewrite Hext; reflexivity.
Qed.

Lemma sem_cast_store_eq : forall chunk m b ofs v m' x t1 t2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_cast x t1 t2 m' = Cop.sem_cast x t1 t2 m.
Proof.
  intros chunk m b ofs v m' x t1 t2 Hst.
  unfold Cop.sem_cast.
  destruct (classify_cast t1 t2); destruct x; try reflexivity;
    rewrite (weak_valid_pointer_store_eq _ _ _ _ _ _ _ _ Hst); reflexivity.
Qed.

Lemma bool_val_store_eq : forall chunk m b ofs v m' x ty,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.bool_val x ty m' = Cop.bool_val x ty m.
Proof.
  intros chunk m b ofs v m' x ty Hst.
  unfold Cop.bool_val.
  destruct (classify_bool ty); destruct x; try reflexivity;
    rewrite (weak_valid_pointer_store_eq _ _ _ _ _ _ _ _ Hst); reflexivity.
Qed.

Lemma sem_unary_operation_store_eq : forall chunk m b ofs v m' op x ty,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_unary_operation op x ty m' = Cop.sem_unary_operation op x ty m.
Proof.
  intros chunk m b ofs v m' op x ty Hst.
  destruct op; simpl; try reflexivity.
  unfold Cop.sem_notbool. rewrite (bool_val_store_eq _ _ _ _ _ _ _ _ Hst). reflexivity.
Qed.

Lemma sem_binarith_store_eq : forall chunk m b ofs v m'
    sem_int sem_long sem_float sem_single v1 t1 v2 t2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_binarith sem_int sem_long sem_float sem_single v1 t1 v2 t2 m' =
  Cop.sem_binarith sem_int sem_long sem_float sem_single v1 t1 v2 t2 m.
Proof.
  intros chunk m b ofs v m' si sl sf ss v1 t1 v2 t2 Hst.
  unfold Cop.sem_binarith.
  rewrite !(sem_cast_store_eq _ _ _ _ _ _ _ _ _ Hst).
  reflexivity.
Qed.

Lemma cmp_ptr_store_eq : forall chunk m b ofs v m' c v1 v2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.cmp_ptr m' c v1 v2 = Cop.cmp_ptr m c v1 v2.
Proof.
  intros chunk m b ofs v m' c v1 v2 Hst.
  unfold Cop.cmp_ptr.
  destruct Archi.ptr64.
  - rewrite (cmplu_bool_ext (Mem.valid_pointer m') (Mem.valid_pointer m) c v1 v2
               (fun b' ofs' => valid_pointer_store_eq _ _ _ _ _ _ b' ofs' Hst)). reflexivity.
  - rewrite (cmpu_bool_ext (Mem.valid_pointer m') (Mem.valid_pointer m) c v1 v2
               (fun b' ofs' => valid_pointer_store_eq _ _ _ _ _ _ b' ofs' Hst)). reflexivity.
Qed.

Lemma sem_binary_operation_store_eq : forall chunk m b ofs v m' ge op v1 t1 v2 t2,
  Mem.store chunk m b ofs v = Some m' ->
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m' =
  Cop.sem_binary_operation ge op v1 t1 v2 t2 m.
Proof.
  intros chunk m b ofs v m' ge op v1 t1 v2 t2 Hst.
  destruct op; simpl;
    try (unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
                Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
                Cop.sem_cmp;
         repeat match goal with
         | |- context [Cop.sem_binarith _ _ _ _ _ _ _ _ m'] =>
             rewrite (sem_binarith_store_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
         | |- context [Cop.cmp_ptr m'] =>
             rewrite (cmp_ptr_store_eq _ _ _ _ _ _ _ _ _ Hst)
         | |- match ?x with _ => _ end = match ?x with _ => _ end => destruct x
         end; reflexivity).
Qed.

(** Memory cell disjointness and [Mem.load] / [Mem.store] frame separation. *)
Definition cell_disjoint (b1 : block) (ofs1 len1 : Z)
    (b2 : block) (ofs2 len2 : Z) : Prop :=
  b1 <> b2 \/ ofs1 + len1 <= ofs2 \/ ofs2 + len2 <= ofs1.

Theorem mem_load_store_disjoint : forall chunk m b ofs v m' chunk' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  cell_disjoint b' ofs' (size_chunk chunk') b ofs (size_chunk chunk) ->
  Mem.load chunk' m' b' ofs' = Mem.load chunk' m b' ofs'.
Proof.
  intros chunk m b ofs v m' chunk' b' ofs' Hst Hdisj.
  eapply Mem.load_store_other; eassumption.
Qed.

(** Footprint disjointness of a Clight expression (and lvalue) from a written
    memory cell [(bw, ofsw, lenw)] in state [(ge, e, le, m)]. *)
Inductive expr_disjoint_cell (ge : genv) (e : env) (le : temp_env) (m : mem)
    (bw : block) (ofsw lenw : Z) : expr -> Prop :=
| edc_const_int : forall i ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_int i ty)
| edc_const_float : forall f ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_float f ty)
| edc_const_single : forall f ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_single f ty)
| edc_const_long : forall i ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Econst_long i ty)
| edc_tempvar : forall id ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Etempvar id ty)
| edc_sizeof : forall ty1 ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Esizeof ty1 ty)
| edc_alignof : forall ty1 ty,
    expr_disjoint_cell ge e le m bw ofsw lenw (Ealignof ty1 ty)
| edc_addrof : forall a ty,
    lval_disjoint_cell ge e le m bw ofsw lenw a ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Eaddrof a ty)
| edc_unop : forall op a ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Eunop op a ty)
| edc_binop : forall op a1 a2 ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a1 ->
    expr_disjoint_cell ge e le m bw ofsw lenw a2 ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Ebinop op a1 a2 ty)
| edc_cast : forall a ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    expr_disjoint_cell ge e le m bw ofsw lenw (Ecast a ty)
| edc_lvalue_by_value : forall a chunk,
    access_mode (typeof a) = By_value chunk ->
    lval_disjoint_cell ge e le m bw ofsw lenw a ->
    (forall b ofs bf,
       eval_lvalue ge e le m a b ofs bf ->
       bf = Full /\ cell_disjoint b (Ptrofs.unsigned ofs) (size_chunk chunk) bw ofsw lenw) ->
    expr_disjoint_cell ge e le m bw ofsw lenw a
| edc_lvalue_by_ref : forall a,
    (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) ->
    lval_disjoint_cell ge e le m bw ofsw lenw a ->
    (forall b ofs bf, eval_lvalue ge e le m a b ofs bf -> bf = Full) ->
    expr_disjoint_cell ge e le m bw ofsw lenw a
with lval_disjoint_cell (ge : genv) (e : env) (le : temp_env) (m : mem)
    (bw : block) (ofsw lenw : Z) : expr -> Prop :=
| ldc_var : forall id ty,
    lval_disjoint_cell ge e le m bw ofsw lenw (Evar id ty)
| ldc_deref : forall a ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    lval_disjoint_cell ge e le m bw ofsw lenw (Ederef a ty)
| ldc_field : forall a i ty,
    expr_disjoint_cell ge e le m bw ofsw lenw a ->
    lval_disjoint_cell ge e le m bw ofsw lenw (Efield a i ty).

(** Forward preservation: [Mem.store] preserves [eval_expr] and [eval_lvalue]
    on any expression/lvalue disjoint from the written cell. *)
Lemma eval_expr_lvalue_store_preserve : forall ge e le m chunk bw ofsw vw m',
  Mem.store chunk m bw ofsw vw = Some m' ->
  (forall a v, eval_expr ge e le m a v ->
     expr_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_expr ge e le m' a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
     lval_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_lvalue ge e le m' a b ofs bf).
Proof.
  intros ge e le m chunk bw ofsw vw m' Hst.
  apply eval_expr_lvalue_ind.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros id ty v Hle _; constructor; exact Hle.
  - intros a ty loc ofs Hlv IH Hd.
    inversion Hd as [ | | | | | | | a' ty' Hdlv | | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    constructor. apply IH. exact Hdlv.
  - intros op a ty v1 v Hev IH Hop Hd.
    inversion Hd as [ | | | | | | | | op' a' ty' Hda | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite (sem_unary_operation_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop Hd.
    inversion Hd as [ | | | | | | | | | op' a1' a2' ty' Hda1 Hda2 | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH1. exact Hda1.
    + apply IH2. exact Hda2.
    + rewrite (sem_binary_operation_store_eq _ _ _ _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros a ty v1 v Hev IH Hc Hd.
    inversion Hd as [ | | | | | | | | | | a' ty' Hda | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite (sem_cast_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hc.
  - intros; constructor.
  - intros; constructor.
  - intros a loc ofs bf v Hlv IH Hderef Hd.
    inversion Hd as [ | | | | | | | | | | | a' ch' Hmode Hdlv Hdisj_all | a' Hmode Hdlv Hbf_all ]; subst;
      try (inversion Hlv; fail).
    + destruct (Hdisj_all _ _ _ Hlv) as [Hbf Hdisj]. subst bf.
      eapply eval_Elvalue; [apply IH; exact Hdlv |].
      inversion Hderef as [ch'' v'' Hmode'' Hld | | | ]; subst; try congruence.
      eapply deref_loc_value; [exact Hmode'' |].
      unfold Mem.loadv in *.
      assert (ch'' = ch') by congruence. subst ch''.
      rewrite (mem_load_store_disjoint _ _ _ _ _ _ _ _ _ Hst Hdisj). exact Hld.
    + pose proof (Hbf_all _ _ _ Hlv) as Hbf. subst bf.
      eapply eval_Elvalue; [apply IH; exact Hdlv |].
      destruct Hmode as [Href | Hcopy];
        inversion Hderef; subst; try congruence.
      * apply deref_loc_reference. assumption.
      * apply deref_loc_copy. assumption.
  - intros id l ty He _. eapply eval_Evar_local. exact He.
  - intros id l ty He Hg _. eapply eval_Evar_global; eassumption.
  - intros a ty l ofs Hev IH Hd.
    inversion Hd as [ | a' ty' Hda | ]; subst.
    constructor. apply IH. exact Hda.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_struct; eauto.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_union; eauto.
Qed.

(** Backward reflection: if an expression/lvalue disjoint from the written
    cell evaluates in [m'], it already evaluated to the same value in [m]. *)
Lemma eval_expr_lvalue_store_reflect : forall ge e le m chunk bw ofsw vw m',
  Mem.store chunk m bw ofsw vw = Some m' ->
  (forall a v, eval_expr ge e le m' a v ->
     expr_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_expr ge e le m a v) /\
  (forall a b ofs bf, eval_lvalue ge e le m' a b ofs bf ->
     lval_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
     eval_lvalue ge e le m a b ofs bf).
Proof.
  intros ge e le m chunk bw ofsw vw m' Hst.
  apply eval_expr_lvalue_ind.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros id ty v Hle _; constructor; exact Hle.
  - intros a ty loc ofs Hlv IH Hd.
    inversion Hd as [ | | | | | | | a' ty' Hdlv | | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    constructor. apply IH. exact Hdlv.
  - intros op a ty v1 v Hev IH Hop Hd.
    inversion Hd as [ | | | | | | | | op' a' ty' Hda | | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite <- (sem_unary_operation_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros op a1 a2 ty v1 v2 v Hev1 IH1 Hev2 IH2 Hop Hd.
    inversion Hd as [ | | | | | | | | | op' a1' a2' ty' Hda1 Hda2 | | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH1. exact Hda1.
    + apply IH2. exact Hda2.
    + rewrite <- (sem_binary_operation_store_eq _ _ _ _ _ _ _ _ _ _ _ _ Hst). exact Hop.
  - intros a ty v1 v Hev IH Hc Hd.
    inversion Hd as [ | | | | | | | | | | a' ty' Hda | a' ch' Hmode Hdlv _ | a' Hmode Hdlv _ ]; subst;
      try (inversion Hdlv; fail).
    econstructor.
    + apply IH. exact Hda.
    + rewrite <- (sem_cast_store_eq _ _ _ _ _ _ _ _ _ Hst). exact Hc.
  - intros; constructor.
  - intros; constructor.
  - intros a loc ofs bf v Hlv IH Hderef Hd.
    inversion Hd as [ | | | | | | | | | | | a' ch' Hmode Hdlv Hdisj_all | a' Hmode Hdlv Hbf_all ]; subst;
      try (inversion Hlv; fail).
    + pose proof (IH Hdlv) as Hlv_m.
      destruct (Hdisj_all _ _ _ Hlv_m) as [Hbf Hdisj]. subst bf.
      eapply eval_Elvalue; [exact Hlv_m |].
      inversion Hderef as [ch'' v'' Hmode'' Hld | | | ]; subst; try congruence.
      eapply deref_loc_value; [exact Hmode'' |].
      unfold Mem.loadv in *.
      assert (ch'' = ch') by congruence. subst ch''.
      rewrite <- (mem_load_store_disjoint _ _ _ _ _ _ _ _ _ Hst Hdisj). exact Hld.
    + pose proof (IH Hdlv) as Hlv_m.
      pose proof (Hbf_all _ _ _ Hlv_m) as Hbf. subst bf.
      eapply eval_Elvalue; [exact Hlv_m |].
      destruct Hmode as [Href | Hcopy];
        inversion Hderef; subst; try congruence.
      * apply deref_loc_reference. assumption.
      * apply deref_loc_copy. assumption.
  - intros id l ty He _. eapply eval_Evar_local. exact He.
  - intros id l ty He Hg _. eapply eval_Evar_global; eassumption.
  - intros a ty l ofs Hev IH Hd.
    inversion Hd as [ | a' ty' Hda | ]; subst.
    constructor. apply IH. exact Hda.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_struct; eauto.
  - intros a i ty l ofs id co att delta bf Hev IH Hty Hco Hfo Hd.
    inversion Hd as [ | | a' i' ty' Hda ]; subst.
    eapply eval_Efield_union; eauto.
Qed.

Theorem eval_expr_store_iff : forall ge e le m chunk bw ofsw vw m' a v,
  Mem.store chunk m bw ofsw vw = Some m' ->
  expr_disjoint_cell ge e le m bw ofsw (size_chunk chunk) a ->
  (eval_expr ge e le m' a v <-> eval_expr ge e le m a v).
Proof.
  intros ge e le m chunk bw ofsw vw m' a v Hst Hdisj.
  split; intro H.
  - exact (proj1 (eval_expr_lvalue_store_reflect ge e le m chunk bw ofsw vw m' Hst) a v H Hdisj).
  - exact (proj1 (eval_expr_lvalue_store_preserve ge e le m chunk bw ofsw vw m' Hst) a v H Hdisj).
Qed.

(** [Val.load_result] is the identity on full-width scalar values of the
    matching memory chunk. *)
Lemma load_result_id_int32 : forall i, Val.load_result Mint32 (Vint i) = Vint i.
Proof. reflexivity. Qed.

Lemma load_result_id_int64 : forall l, Val.load_result Mint64 (Vlong l) = Vlong l.
Proof. reflexivity. Qed.

Lemma load_result_id_float64 : forall f, Val.load_result Mfloat64 (Vfloat f) = Vfloat f.
Proof. reflexivity. Qed.

Lemma load_result_id_float32 : forall f, Val.load_result Mfloat32 (Vsingle f) = Vsingle f.
Proof. reflexivity. Qed.

Lemma load_result_id_ptr : forall b ofs,
  Archi.ptr64 = true ->
  Val.load_result Mptr (Vptr b ofs) = Vptr b ofs.
Proof.
  intros b ofs H64. unfold Mptr. rewrite H64. reflexivity.
Qed.

(** Clight expression equivalence relation: two expressions evaluate to the
    exact same set of CompCert [Values.val] (equivalently, by [eval_expr_det],
    whenever both evaluate, they yield bit-identical [Values.val]). *)
Definition clight_eq_rel (ge : genv) (e : env) (le : temp_env) (m : mem)
    (a1 a2 : expr) : Prop :=
  forall v, eval_expr ge e le m a1 v <-> eval_expr ge e le m a2 v.

Lemma clight_eq_rel_refl : forall ge e le m a,
  clight_eq_rel ge e le m a a.
Proof. intros ge e le m a v. tauto. Qed.

Lemma clight_eq_rel_sym : forall ge e le m a1 a2,
  clight_eq_rel ge e le m a1 a2 -> clight_eq_rel ge e le m a2 a1.
Proof. intros ge e le m a1 a2 H v. symmetry. apply H. Qed.

Lemma clight_eq_rel_trans : forall ge e le m a1 a2 a3,
  clight_eq_rel ge e le m a1 a2 ->
  clight_eq_rel ge e le m a2 a3 ->
  clight_eq_rel ge e le m a1 a3.
Proof. intros ge e le m a1 a2 a3 H12 H23 v. rewrite (H12 v). apply H23. Qed.

Lemma clight_eq_rel_of_same_val : forall ge e le m a1 a2 v,
  eval_expr ge e le m a1 v ->
  eval_expr ge e le m a2 v ->
  clight_eq_rel ge e le m a1 a2.
Proof.
  intros ge e le m a1 a2 v H1 H2 w. split; intro Hw.
  - pose proof (eval_expr_det ge e le m a1 v w H1 Hw). subst. exact H2.
  - pose proof (eval_expr_det ge e le m a2 v w H2 Hw). subst. exact H1.
Qed.

(** [bridge_sassign_sound]:
    After [Sassign lv rhs] executes via [ClightBigstep.exec_stmt]:
    1. Any existing equality [clight_eq_rel ge e le m a1 a2] between
       expressions disjoint from the written memory cell is preserved in [m'].
    2. When [lv] and [rhs] are non-aliasing (disjoint from the written cell),
       accessed by value with chunk [chunk] and [Full] bitfield, and
       type-compatible (no cast or load truncation: [v = v2] and
       [Val.load_result chunk v2 = v2]), [lv] and [rhs] evaluate to the
       identical [Values.val] in [m'], establishing [clight_eq_rel ge e le m' lv rhs]. *)
Theorem bridge_sassign_sound : forall fe ge e le m lv rhs t le' m' out
    loc ofs chunk v2,
  exec_stmt fe ge e le m (Sassign lv rhs) t le' m' out ->
  eval_lvalue ge e le m lv loc ofs Full ->
  eval_expr ge e le m rhs v2 ->
  access_mode (typeof lv) = By_value chunk ->
  le' = le /\ out = Out_normal /\
  (exists v,
     Cop.sem_cast v2 (typeof rhs) (typeof lv) m = Some v /\
     Mem.store chunk m loc (Ptrofs.unsigned ofs) v = Some m') /\
  (forall a1 a2,
     expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) a1 ->
     expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) a2 ->
     clight_eq_rel ge e le m a1 a2 ->
     clight_eq_rel ge e le m' a1 a2) /\
  (lval_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) lv ->
   expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) rhs ->
   Cop.sem_cast v2 (typeof rhs) (typeof lv) m = Some v2 ->
   Val.load_result chunk v2 = v2 ->
   eval_expr ge e le m' lv v2 /\
   eval_expr ge e le m' rhs v2 /\
   clight_eq_rel ge e le m' lv rhs).
Proof.
  intros fe ge e le m lv rhs t le' m' out loc ofs chunk v2 Hex Hlv Hrhs Hmode.
  inversion Hex as [ | e0 le0 m0 a1 a2 loc0 ofs0 bf0 v20 v0 m'0
                       Hlv0 Hrhs0 Hcast0 Hass0 | | | | | | | | | | | | | | ]; subst.
  destruct (eval_lvalue_det ge e le' m lv loc ofs Full loc0 ofs0 bf0 Hlv Hlv0)
    as [Hloc [Hofs Hbf]]. subst loc0 ofs0 bf0.
  pose proof (eval_expr_det ge e le' m rhs v2 v20 Hrhs Hrhs0) as Hv2. subst v20.
  inversion Hass0 as [v_s chunk_s m'_s Hmode_s Hstv | | ]; subst; [| congruence].
  assert (chunk_s = chunk) by congruence. subst chunk_s.
  unfold Mem.storev in Hstv. simpl in Hstv.
  destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus) as [Hmod | Hmod];
    [| discriminate].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [exists v0; split; [exact Hcast0 | exact Hstv] |].
  split.
  - intros e1 e2 Hd1 Hd2 Heq. unfold clight_eq_rel in *. intro w.
    rewrite (eval_expr_store_iff ge e le' m chunk loc (Ptrofs.unsigned ofs) v0 m' e1 w Hstv Hd1).
    rewrite (eval_expr_store_iff ge e le' m chunk loc (Ptrofs.unsigned ofs) v0 m' e2 w Hstv Hd2).
    apply Heq.
  - intros Hdlv Hdrhs Hcast_id Hlr.
    assert (Hv0 : v0 = v2) by congruence. subst v0.
    assert (Hev_lv : eval_expr ge e le' m' lv v2).
    { eapply eval_Elvalue.
      - exact (proj2 (eval_expr_lvalue_store_preserve ge e le' m chunk loc
                        (Ptrofs.unsigned ofs) v2 m' Hstv) lv loc ofs Full Hlv Hdlv).
      - eapply deref_loc_value; [exact Hmode |].
        unfold Mem.loadv. simpl.
        try (destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus); [| lia]).
        rewrite (Mem.load_store_same _ _ _ _ _ _ Hstv).
        rewrite Hlr. reflexivity. }
    assert (Hev_rhs : eval_expr ge e le' m' rhs v2).
    { exact (proj1 (eval_expr_lvalue_store_preserve ge e le' m chunk loc
                      (Ptrofs.unsigned ofs) v2 m' Hstv) rhs v2 Hrhs Hdrhs). }
    split; [exact Hev_lv |].
    split; [exact Hev_rhs |].
    eapply clight_eq_rel_of_same_val; eassumption.
Qed.

(** ========================================================================= *)
(** Section 4: Clight big-step statement soundness ([ClightBigstep.exec_stmt])*)
(** ========================================================================= *)

Definition clight_eq_class : Type := list expr.
Definition clight_eq_set : Type := list clight_eq_class.

Definition clight_gamma_eq_class (ge : genv) (e : env) (le : temp_env) (m : mem)
    (c : clight_eq_class) : Prop :=
  forall a1 a2, In a1 c -> In a2 c -> clight_eq_rel ge e le m a1 a2.

Definition clight_gamma_eq_set (ge : genv) (e : env) (le : temp_env) (m : mem)
    (s : clight_eq_set) : Prop :=
  Forall (fun c => clight_gamma_eq_class ge e le m c) s.

(** Syntactic check whether temporary [id] occurs in a Clight expression. *)
Fixpoint temp_in_expr (id : ident) (a : expr) : bool :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Evar _ _ | Esizeof _ _ | Ealignof _ _ => false
  | Etempvar id' _ => Pos.eqb id id'
  | Ederef a1 _ | Eaddrof a1 _ | Eunop _ a1 _ | Ecast a1 _ | Efield a1 _ _ =>
      temp_in_expr id a1
  | Ebinop _ a1 a2 _ => temp_in_expr id a1 || temp_in_expr id a2
  end.

Lemma eval_expr_lvalue_set_temp_other : forall ge e le m id v,
  (forall a w, eval_expr ge e le m a w ->
     temp_in_expr id a = false ->
     eval_expr ge e (PTree.set id v le) m a w) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
     temp_in_expr id a = false ->
     eval_lvalue ge e (PTree.set id v le) m a b ofs bf).
Proof.
  intros ge e le m id v.
  apply eval_expr_lvalue_ind; intros; simpl in *; try (constructor; fail).
  - constructor. rewrite PTree.gso; [exact H |].
    intro Heq. subst id0. rewrite Pos.eqb_refl in H0. discriminate.
  - constructor. apply H0. exact H1.
  - econstructor; [apply H0; exact H2 | exact H1].
  - apply orb_false_iff in H4 as [H4a H4b].
    econstructor; [apply H0; exact H4a | apply H2; exact H4b | exact H3].
  - econstructor; [apply H0; exact H2 | exact H1].
  - eapply eval_Elvalue; [apply H0; exact H2 | exact H1].
  - eapply eval_Evar_local. exact H.
  - eapply eval_Evar_global; eassumption.
  - constructor. apply H0. exact H1.
  - eapply eval_Efield_struct; eauto.
  - eapply eval_Efield_union; eauto.
Qed.

Lemma eval_expr_lvalue_set_temp_other_inv : forall ge e le m id v,
  (forall a w, eval_expr ge e (PTree.set id v le) m a w ->
     temp_in_expr id a = false ->
     eval_expr ge e le m a w) /\
  (forall a b ofs bf, eval_lvalue ge e (PTree.set id v le) m a b ofs bf ->
     temp_in_expr id a = false ->
     eval_lvalue ge e le m a b ofs bf).
Proof.
  intros ge e le m id v.
  apply eval_expr_lvalue_ind; intros; simpl in *; try (constructor; fail).
  - constructor. rewrite PTree.gso in H; [exact H |].
    intro Heq. subst id0. rewrite Pos.eqb_refl in H0. discriminate.
  - constructor. apply H0. exact H1.
  - econstructor; [apply H0; exact H2 | exact H1].
  - apply orb_false_iff in H4 as [H4a H4b].
    econstructor; [apply H0; exact H4a | apply H2; exact H4b | exact H3].
  - econstructor; [apply H0; exact H2 | exact H1].
  - eapply eval_Elvalue; [apply H0; exact H2 | exact H1].
  - eapply eval_Evar_local. exact H.
  - eapply eval_Evar_global; eassumption.
  - constructor. apply H0. exact H1.
  - eapply eval_Efield_struct; eauto.
  - eapply eval_Efield_union; eauto.
Qed.

Theorem eval_expr_set_temp_iff : forall ge e le m id v a w,
  temp_in_expr id a = false ->
  (eval_expr ge e (PTree.set id v le) m a w <-> eval_expr ge e le m a w).
Proof.
  intros ge e le m id v a w Hnot. split; intro H.
  - exact (proj1 (eval_expr_lvalue_set_temp_other_inv ge e le m id v) a w H Hnot).
  - exact (proj1 (eval_expr_lvalue_set_temp_other ge e le m id v) a w H Hnot).
Qed.

(** Operations on [clight_eq_set]. *)
Definition clight_filter_set (p : expr -> bool) (s : clight_eq_set) : clight_eq_set :=
  map (filter p) s.

Definition clight_kill_temp (id : ident) (s : clight_eq_set) : clight_eq_set :=
  clight_filter_set (fun a => negb (temp_in_expr id a)) s.

Definition clight_add_pair (a1 a2 : expr) (s : clight_eq_set) : clight_eq_set :=
  [a1; a2] :: s.

(** Semantic inclusion of Clight equality sets. *)
Definition clight_eq_set_entails (ge : genv) (e : env) (s1 s2 : clight_eq_set) : Prop :=
  forall le m, clight_gamma_eq_set ge e le m s1 -> clight_gamma_eq_set ge e le m s2.

Lemma clight_gamma_filter_set : forall ge e le m p s,
  clight_gamma_eq_set ge e le m s ->
  clight_gamma_eq_set ge e le m (clight_filter_set p s).
Proof.
  intros ge e le m p s Hs.
  unfold clight_gamma_eq_set, clight_filter_set in *.
  rewrite Forall_map.
  eapply Forall_impl; [| exact Hs].
  intros c Hc a1 a2 H1 H2.
  apply filter_In in H1 as [Hin1 _].
  apply filter_In in H2 as [Hin2 _].
  exact (Hc a1 a2 Hin1 Hin2).
Qed.

Lemma clight_gamma_add_pair : forall ge e le m a1 a2 s,
  clight_eq_rel ge e le m a1 a2 ->
  clight_gamma_eq_set ge e le m s ->
  clight_gamma_eq_set ge e le m (clight_add_pair a1 a2 s).
Proof.
  intros ge e le m a1 a2 s Heq Hs.
  constructor; [| exact Hs].
  intros x y Hx Hy.
  simpl in Hx, Hy.
  destruct Hx as [Hx | [Hx | []]]; destruct Hy as [Hy | [Hy | []]]; subst.
  - apply clight_eq_rel_refl.
  - exact Heq.
  - apply clight_eq_rel_sym. exact Heq.
  - apply clight_eq_rel_refl.
Qed.

(** Big-step outcome concretization and Hoare-style statement soundness. *)
Definition clight_out_gamma (ge : genv) (e : env)
    (post_norm post_cont post_brk : clight_eq_set)
    (le : temp_env) (m : mem) (out : outcome) : Prop :=
  match out with
  | Out_normal => clight_gamma_eq_set ge e le m post_norm
  | Out_continue => clight_gamma_eq_set ge e le m post_cont
  | Out_break => clight_gamma_eq_set ge e le m post_brk
  | Out_return _ => True
  end.

Definition clight_stmt_sound
    (fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop)
    (ge : genv) (e : env) (s : statement)
    (pre post_norm post_cont post_brk : clight_eq_set) : Prop :=
  forall le m t le' m' out,
    clight_gamma_eq_set ge e le m pre ->
    exec_stmt fe ge e le m s t le' m' out ->
    clight_out_gamma ge e post_norm post_cont post_brk le' m' out.

(** *** [Sskip] soundness *)
Theorem bridge_stmt_sskip : forall fe ge e pre scont sbrk,
  clight_stmt_sound fe ge e Sskip pre pre scont sbrk.
Proof.
  intros fe ge e pre scont sbrk le m t le' m' out Hpre Hex.
  inversion Hex; subst. exact Hpre.
Qed.

(** *** [Sbreak] and [Scontinue] soundness *)
Theorem bridge_stmt_sbreak : forall fe ge e pre snorm scont,
  clight_stmt_sound fe ge e Sbreak pre snorm scont pre.
Proof.
  intros fe ge e pre snorm scont le m t le' m' out Hpre Hex.
  inversion Hex; subst. exact Hpre.
Qed.

Theorem bridge_stmt_scontinue : forall fe ge e pre snorm sbrk,
  clight_stmt_sound fe ge e Scontinue pre snorm pre sbrk.
Proof.
  intros fe ge e pre snorm sbrk le m t le' m' out Hpre Hex.
  inversion Hex; subst. exact Hpre.
Qed.

(** *** [Sset] soundness: kills [id]-dependent expressions and establishes
    [Etempvar id ty = rhs] when [id] does not occur in [rhs]. *)
Definition clight_sset_post (id : ident) (ty : type) (rhs : expr)
    (pre : clight_eq_set) : clight_eq_set :=
  let killed := clight_kill_temp id pre in
  if temp_in_expr id rhs then killed
  else clight_add_pair (Etempvar id ty) rhs killed.

Theorem bridge_stmt_sset : forall fe ge e id ty rhs pre scont sbrk,
  clight_stmt_sound fe ge e (Sset id rhs) pre
    (clight_sset_post id ty rhs pre) scont sbrk.
Proof.
  intros fe ge e id ty rhs pre scont sbrk le m t le' m' out Hpre Hex.
  inversion Hex as [ | | e0 le0 m0 id0 a0 v0 Hev | | | | | | | | | | | | | ]; subst.
  simpl.
  assert (Hkill : clight_gamma_eq_set ge e (PTree.set id v0 le) m' (clight_kill_temp id pre)).
  { unfold clight_gamma_eq_set, clight_kill_temp, clight_filter_set.
    rewrite Forall_map.
    eapply Forall_impl; [| exact Hpre].
    intros c Hc a1 a2 H1 H2 w.
    apply filter_In in H1 as [Hin1 Hn1].
    apply filter_In in H2 as [Hin2 Hn2].
    apply negb_true_iff in Hn1. apply negb_true_iff in Hn2.
    rewrite (eval_expr_set_temp_iff ge e le m' id v0 a1 w Hn1).
    rewrite (eval_expr_set_temp_iff ge e le m' id v0 a2 w Hn2).
    exact (Hc a1 a2 Hin1 Hin2 w). }
  unfold clight_sset_post.
  destruct (temp_in_expr id rhs) eqn:Hfree.
  - exact Hkill.
  - apply clight_gamma_add_pair; [| exact Hkill].
    eapply clight_eq_rel_of_same_val with (v := v0).
    + constructor. apply PTree.gss.
    + apply (eval_expr_set_temp_iff ge e le m' id v0 rhs v0 Hfree). exact Hev.
Qed.

(** *** [Sassign] statement soundness over [clight_gamma_eq_set] *)
Theorem bridge_stmt_sassign : forall fe ge e le m lv rhs t le' m' out
    loc ofs chunk v2 pre kept,
  clight_gamma_eq_set ge e le m pre ->
  exec_stmt fe ge e le m (Sassign lv rhs) t le' m' out ->
  eval_lvalue ge e le m lv loc ofs Full ->
  eval_expr ge e le m rhs v2 ->
  access_mode (typeof lv) = By_value chunk ->
  (forall c, In c kept ->
     In c pre /\
     forall a, In a c ->
       expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) a) ->
  lval_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) lv ->
  expr_disjoint_cell ge e le m loc (Ptrofs.unsigned ofs) (size_chunk chunk) rhs ->
  Cop.sem_cast v2 (typeof rhs) (typeof lv) m = Some v2 ->
  Val.load_result chunk v2 = v2 ->
  le' = le /\ out = Out_normal /\
  clight_gamma_eq_set ge e le' m' (clight_add_pair lv rhs kept).
Proof.
  intros fe ge e le m lv rhs t le' m' out loc ofs chunk v2 pre kept
         Hpre Hex Hlv Hrhs Hmode Hkept Hdlv Hdrhs Hcast Hlr.
  destruct (bridge_sassign_sound fe ge e le m lv rhs t le' m' out loc ofs chunk v2
              Hex Hlv Hrhs Hmode) as (Hle & Hout & _ & Hpres & Hnew).
  subst le' out.
  destruct (Hnew Hdlv Hdrhs Hcast Hlr) as [_ [_ Heq_lv_rhs]].
  repeat split.
  apply clight_gamma_add_pair; [exact Heq_lv_rhs |].
  apply Forall_forall. intros c Hinc a1 a2 Ha1 Ha2.
  destruct (Hkept c Hinc) as [Hinpre Hdisj_c].
  unfold clight_gamma_eq_set in Hpre.
  rewrite Forall_forall in Hpre.
  exact (Hpres a1 a2 (Hdisj_c a1 Ha1) (Hdisj_c a2 Ha2) (Hpre c Hinpre a1 a2 Ha1 Ha2)).
Qed.

(** *** [Ssequence] soundness *)
Theorem bridge_stmt_ssequence : forall fe ge e s1 s2 pre mid post_norm post_cont post_brk,
  clight_stmt_sound fe ge e s1 pre mid post_cont post_brk ->
  clight_stmt_sound fe ge e s2 mid post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e (Ssequence s1 s2) pre post_norm post_cont post_brk.
Proof.
  intros fe ge e s1 s2 pre mid post_norm post_cont post_brk Hs1 Hs2
         le m t le' m' out Hpre Hex.
  inversion Hex as [ | | | | | ? ? ? ? ? t1 le1 m1 t2 le2 m2 out2 Hs1_ex Hs2_ex | ? ? ? ? ? t1 le1 m1 out1 Hs1_ex Hne | | | | | | | | | ]; subst.
  - pose proof (Hs1 _ _ _ _ _ _ Hpre Hs1_ex) as Hmid. simpl in Hmid.
    exact (Hs2 _ _ _ _ _ _ Hmid Hs2_ex).
  - pose proof (Hs1 _ _ _ _ _ _ Hpre Hs1_ex) as Ho.
    destruct out; try contradiction; exact Ho.
Qed.

(** *** [Sifthenelse] soundness (general and specialized to [Oeq] guards) *)
Theorem bridge_stmt_sifthenelse : forall fe ge e cond s1 s2 pre pre_t pre_f
    post_norm post_cont post_brk,
  (forall le m v b,
     clight_gamma_eq_set ge e le m pre ->
     eval_expr ge e le m cond v ->
     Cop.bool_val v (typeof cond) m = Some b ->
     clight_gamma_eq_set ge e le m (if b then pre_t else pre_f)) ->
  clight_stmt_sound fe ge e s1 pre_t post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e s2 pre_f post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e (Sifthenelse cond s1 s2) pre post_norm post_cont post_brk.
Proof.
  intros fe ge e cond s1 s2 pre pre_t pre_f post_norm post_cont post_brk
         Hguard Hs1 Hs2 le m t le' m' out Hpre Hex.
  inversion Hex as [ | | | | | | | ? ? ? ? ? ? v1 b ? ? ? ? Hevc Hbool Hbr | | | | | | | | ]; subst.
  pose proof (Hguard le m v1 b Hpre Hevc Hbool) as Hbr_g.
  destruct b.
  - exact (Hs1 _ _ _ _ _ _ Hbr_g Hbr).
  - exact (Hs2 _ _ _ _ _ _ Hbr_g Hbr).
Qed.

Theorem bridge_stmt_sifthenelse_oeq : forall fe ge e a1 a2 ty s1 s2 pre
    post_norm post_cont post_brk,
  (forall le m v1 v2,
     clight_gamma_eq_set ge e le m pre ->
     eval_expr ge e le m a1 v1 ->
     eval_expr ge e le m a2 v2 ->
     oeq_guard_precond v1 (typeof a1) v2 (typeof a2)) ->
  clight_stmt_sound fe ge e s1 (clight_add_pair a1 a2 pre) post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e s2 pre post_norm post_cont post_brk ->
  clight_stmt_sound fe ge e (Sifthenelse (Ebinop Oeq a1 a2 ty) s1 s2)
    pre post_norm post_cont post_brk.
Proof.
  intros fe ge e a1 a2 ty s1 s2 pre post_norm post_cont post_brk Hsafe Hs1 Hs2.
  eapply bridge_stmt_sifthenelse; [| exact Hs1 | exact Hs2].
  intros le m v b Hpre Hev Hbool.
  destruct b; [| exact Hpre].
  simpl in Hbool.
  destruct (bridge_eval_oeq_true_sound ge e le m a1 a2 ty v Hev Hbool
              (fun v1 v2 H1 H2 => Hsafe le m v1 v2 Hpre H1 H2)) as [v0 [H1 H2]].
  apply clight_gamma_add_pair; [| exact Hpre].
  eapply clight_eq_rel_of_same_val; eassumption.
Qed.

(** *** [Sloop] inductive invariant preservation *)
Lemma bridge_sloop_ind : forall fe ge e s1 s2 inv mid sbrk,
  clight_stmt_sound fe ge e s1 inv mid mid sbrk ->
  clight_stmt_sound fe ge e s2 mid inv inv sbrk ->
  forall le m t le' m' out,
    exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
    clight_gamma_eq_set ge e le m inv ->
    clight_out_gamma ge e sbrk inv inv le' m' out.
Proof.
  intros fe ge e s1 s2 inv mid sbrk Hs1 Hs2 le m t le' m' out Hex.
  remember (Sloop s1 s2) as stmt eqn:Hstmt.
  induction Hex; intros Hinv; try discriminate.
  - inversion Hstmt; subst s0 s3.
    pose proof (Hs1 _ _ _ _ _ _ Hinv Hex) as Ho1.
    inversion H; subst; exact Ho1.
  - inversion Hstmt; subst s0 s3.
    pose proof (Hs1 _ _ _ _ _ _ Hinv Hex1) as Ho1.
    assert (Hmid : clight_gamma_eq_set ge e le1 m1 mid).
    { inversion H; subst; exact Ho1. }
    pose proof (Hs2 _ _ _ _ _ _ Hmid Hex2) as Ho2.
    inversion H0; subst; exact Ho2.
  - inversion Hstmt; subst s0 s3.
    pose proof (Hs1 _ _ _ _ _ _ Hinv Hex1) as Ho1.
    assert (Hmid : clight_gamma_eq_set ge e le1 m1 mid).
    { inversion H; subst; exact Ho1. }
    pose proof (Hs2 _ _ _ _ _ _ Hmid Hex2) as Ho2. simpl in Ho2.
    exact (IHHex3 Hs1 Hs2 eq_refl Ho2).
Qed.

Lemma sloop_out_normal_or_return : forall fe ge e le m s1 s2 t le' m' out,
  exec_stmt fe ge e le m (Sloop s1 s2) t le' m' out ->
  out = Out_normal \/ exists ov, out = Out_return ov.
Proof.
  intros fe ge e le m s1 s2 t le' m' out Hex.
  remember (Sloop s1 s2) as stmt eqn:Hstmt.
  induction Hex; try discriminate.
  - inversion H; subst; [left; reflexivity | right; eexists; reflexivity].
  - inversion H0; subst; [left; reflexivity | right; eexists; reflexivity].
  - exact (IHHex3 Hstmt).
Qed.

Theorem bridge_stmt_sloop : forall fe ge e s1 s2 inv mid sbrk scont' sbrk',
  clight_stmt_sound fe ge e s1 inv mid mid sbrk ->
  clight_stmt_sound fe ge e s2 mid inv inv sbrk ->
  clight_stmt_sound fe ge e (Sloop s1 s2) inv sbrk scont' sbrk'.
Proof.
  intros fe ge e s1 s2 inv mid sbrk scont' sbrk' Hs1 Hs2 le m t le' m' out Hinv Hex.
  pose proof (bridge_sloop_ind fe ge e s1 s2 inv mid sbrk Hs1 Hs2 le m t le' m' out Hex Hinv) as Ho.
  destruct (sloop_out_normal_or_return _ _ _ _ _ _ _ _ _ _ _ Hex) as [Ho_eq | [ov Ho_eq]];
    subst out.
  - exact Ho.
  - exact I.
Qed.

(** ========================================================================= *)
(** Section 5: Concrete worked Clight examples proved end-to-end              *)
(** ========================================================================= *)

(** *** Example 1: [Ssequence] with [Sset] + [Sifthenelse (Oeq ...)]
    establishing transitive equality [x == y == z] on the true branch.

<<
    y = x;
    if (y == z) {
      w = x;
    } else {
      w = z;
    }
>>
    We prove end-to-end via [ClightBigstep.exec_stmt] that whenever this
    program executes with 32-bit signed integers [x, z] and takes the true
    branch, in the post-state [w], [x], [y], and [z] are all transitively
    equal ([clight_eq_rel] holds between [w] and [z], and [le' ! x = le' ! z]
    for the evaluated values). *)

Definition ex1_ty : type := Tint I32 Signed noattr.
Definition ex1_x : ident := 1%positive.
Definition ex1_y : ident := 2%positive.
Definition ex1_z : ident := 3%positive.
Definition ex1_w : ident := 4%positive.

Definition ex1_prog : statement :=
  Ssequence
    (Sset ex1_y (Etempvar ex1_x ex1_ty))
    (Sifthenelse
       (Ebinop Oeq (Etempvar ex1_y ex1_ty) (Etempvar ex1_z ex1_ty) ex1_ty)
       (Sset ex1_w (Etempvar ex1_x ex1_ty))
       (Sset ex1_w (Etempvar ex1_z ex1_ty))).

Theorem bridge_example1_transitive_eq : forall fe ge e le m t le' m' vx vz,
  le ! ex1_x = Some (Vint vx) ->
  le ! ex1_z = Some (Vint vz) ->
  exec_stmt fe ge e le m ex1_prog t le' m' Out_normal ->
  clight_eq_rel ge e le' m' (Etempvar ex1_w ex1_ty) (Etempvar ex1_z ex1_ty) /\
  le' ! ex1_w = Some (Vint vz).
Proof.
  intros fe ge e le m t le' m' vx vz Hx Hz Hex.
  unfold ex1_prog in Hex.
  inversion Hex as [ | | | | | e1 le1 m1 s1 s2 t1 le1' m1' t2 le2' m2' out1 H1 H2 | e1 le1 m1 s1 s2 t1 le1' m1' out1 H1 Hne | | | | | | | | | ]; subst;
    try (exfalso; apply Hne; reflexivity).
  (* Step 1: [Sset ex1_y (Etempvar ex1_x ex1_ty)] via [bridge_stmt_sset] *)
  pose proof (bridge_stmt_sset fe ge e ex1_y ex1_ty (Etempvar ex1_x ex1_ty) [] [] []
                le m t1 le1' m1' Out_normal (Forall_nil _) H1) as Hg1.
  simpl in Hg1.
  inversion H1 as [ | | ? ? ? ? ? vy Hevy | | | | | | | | | | | | | ]; subst.
  inversion Hevy as [ | | | | ? ? ? Hvy | | | | | | | ? ? ? ? ? Hlv_y ]; subst; [| inversion Hlv_y].
  assert (Hv_eq : vy = Vint vx) by congruence. subst vy.
  (* Step 2: [Sifthenelse (Oeq y z) (w = x) (w = z)] *)
  inversion H2 as [ | | | | | | | e2 le2 m2 cond st1 st2 vcond bcond t_if le_if m_if out_if Hevc Hbool Hbr | | | | | | | | ]; subst.
  destruct bcond.
  - (* True branch: [y == z] holds, so [y = z], and [y = x] from Step 1,
       hence transitively [x = z], and after [w = x], [w = z]! *)
    assert (Hpre_oeq : forall v1 v2,
              eval_expr ge e (PTree.set ex1_y (Vint vx) le) m1' (Etempvar ex1_y ex1_ty) v1 ->
              eval_expr ge e (PTree.set ex1_y (Vint vx) le) m1' (Etempvar ex1_z ex1_ty) v2 ->
              oeq_guard_precond v1 (typeof (Etempvar ex1_y ex1_ty))
                                v2 (typeof (Etempvar ex1_z ex1_ty))).
    { intros v1 v2 Hv1 Hv2.
      inversion Hv1 as [ | | | | ? ? ? Hgv1 | | | | | | | ? ? ? ? ? Hlv1 ]; subst; [| inversion Hlv1].
      inversion Hv2 as [ | | | | ? ? ? Hgv2 | | | | | | | ? ? ? ? ? Hlv2 ]; subst; [| inversion Hlv2].
      rewrite PTree.gss in Hgv1. inversion Hgv1; subst.
      rewrite PTree.gso in Hgv2 by discriminate.
      assert (v2 = Vint vz) by congruence. subst v2.
      constructor. }
    destruct (bridge_eval_oeq_true_sound ge e (PTree.set ex1_y (Vint vx) le) m1'
                (Etempvar ex1_y ex1_ty) (Etempvar ex1_z ex1_ty) ex1_ty vcond
                Hevc Hbool Hpre_oeq) as [v0 [Hy0 Hz0]].
    assert (Heq_yz : clight_eq_rel ge e (PTree.set ex1_y (Vint vx) le) m1'
                       (Etempvar ex1_y ex1_ty) (Etempvar ex1_z ex1_ty)).
    { eapply clight_eq_rel_of_same_val; eassumption. }
    (* From Step 1: [clight_eq_rel ... y x] *)
    inversion Hg1 as [| ? ? Hc_yx _]; subst.
    assert (Heq_yx : clight_eq_rel ge e (PTree.set ex1_y (Vint vx) le) m1'
                       (Etempvar ex1_y ex1_ty) (Etempvar ex1_x ex1_ty)).
    { apply Hc_yx; simpl; auto. }
    (* Transitivity: [x == y == z] *)
    assert (Heq_xz : clight_eq_rel ge e (PTree.set ex1_y (Vint vx) le) m1'
                       (Etempvar ex1_x ex1_ty) (Etempvar ex1_z ex1_ty)).
    { eapply clight_eq_rel_trans; [apply clight_eq_rel_sym; exact Heq_yx | exact Heq_yz]. }
    (* Now [w = x] via [bridge_stmt_sset] preserves [x == z] and adds [w == x] *)
    pose proof (bridge_stmt_sset fe ge e ex1_w ex1_ty (Etempvar ex1_x ex1_ty)
                  [[Etempvar ex1_x ex1_ty; Etempvar ex1_z ex1_ty]] [] []
                  (PTree.set ex1_y (Vint vx) le) m1' t2 le' m' Out_normal
                  (clight_gamma_add_pair _ _ _ _ _ _ [] Heq_xz (Forall_nil _)) Hbr) as Hg2.
    simpl in Hg2.
    inversion Hg2 as [| ? ? Hc_wx Hg2_tail]; subst.
    inversion Hg2_tail as [| ? ? Hc_xz _]; subst.
    assert (Heq_wz : clight_eq_rel ge e le' m' (Etempvar ex1_w ex1_ty) (Etempvar ex1_z ex1_ty)).
    { eapply clight_eq_rel_trans.
      - apply Hc_wx; simpl; auto.
      - apply Hc_xz; simpl; auto. }
    split; [exact Heq_wz |].
    inversion Hbr as [ | | ? ? ? ? ? vw _ | | | | | | | | | | | | | ]; subst.
    assert (Hz_post : eval_expr ge e (PTree.set ex1_w vw (PTree.set ex1_y (Vint vx) le)) m'
                        (Etempvar ex1_z ex1_ty) (Vint vz)).
    { constructor. rewrite !PTree.gso by discriminate. exact Hz. }
    apply Heq_wz in Hz_post.
    inversion Hz_post as [ | | | | ? ? ? Hgw | | | | | | | ? ? ? ? ? Hlv_w ]; subst;
      [exact Hgw | inversion Hlv_w].
  - (* False branch: [w = z] directly via [bridge_stmt_sset] *)
    pose proof (bridge_stmt_sset fe ge e ex1_w ex1_ty (Etempvar ex1_z ex1_ty)
                  [] [] [] (PTree.set ex1_y (Vint vx) le) m1' t2 le' m' Out_normal
                  (Forall_nil _) Hbr) as Hg2.
    simpl in Hg2.
    inversion Hg2 as [| ? ? Hc_wz _]; subst.
    assert (Heq_wz : clight_eq_rel ge e le' m' (Etempvar ex1_w ex1_ty) (Etempvar ex1_z ex1_ty)).
    { apply Hc_wz; simpl; auto. }
    split; [exact Heq_wz |].
    inversion Hbr as [ | | ? ? ? ? ? vw _ | | | | | | | | | | | | | ]; subst.
    assert (Hz_post : eval_expr ge e (PTree.set ex1_w vw (PTree.set ex1_y (Vint vx) le)) m'
                        (Etempvar ex1_z ex1_ty) (Vint vz)).
    { constructor. rewrite !PTree.gso by discriminate. exact Hz. }
    apply Heq_wz in Hz_post.
    inversion Hz_post as [ | | | | ? ? ? Hgw | | | | | | | ? ? ? ? ? Hlv_w ]; subst;
      [exact Hgw | inversion Hlv_w].
Qed.

(** *** Example 2: Memory [Sassign] preserving a disjoint equality and
    establishing [b == x] in the post-state memory [m'].

<<
    // Precondition: local variable [a] (block ba) equals temporary [t]
    b = x;   // local variable [b] (block bb, bb <> ba)
    // Postcondition: [a == t] is preserved AND [b == x] is established!
>> *)

Definition ex2_ty : type := Tint I32 Signed noattr.
Definition ex2_a : ident := 10%positive.
Definition ex2_b : ident := 11%positive.
Definition ex2_t : ident := 12%positive.
Definition ex2_x : ident := 13%positive.

Definition ex2_prog : statement :=
  Sassign (Evar ex2_b ex2_ty) (Etempvar ex2_x ex2_ty).

Theorem bridge_example2_memory_sassign : forall fe ge e le m t le' m' out
    ba bb vx,
  e ! ex2_a = Some (ba, ex2_ty) ->
  e ! ex2_b = Some (bb, ex2_ty) ->
  ba <> bb ->
  le ! ex2_x = Some (Vint vx) ->
  clight_gamma_eq_set ge e le m [[Evar ex2_a ex2_ty; Etempvar ex2_t ex2_ty]] ->
  exec_stmt fe ge e le m ex2_prog t le' m' out ->
  le' = le /\ out = Out_normal /\
  clight_gamma_eq_set ge e le' m'
    [[Evar ex2_b ex2_ty; Etempvar ex2_x ex2_ty];
     [Evar ex2_a ex2_ty; Etempvar ex2_t ex2_ty]].
Proof.
  intros fe ge e le m t le' m' out ba bb vx Ha Hb Hneq Hx Hpre Hex.
  assert (Hlv_b : eval_lvalue ge e le m (Evar ex2_b ex2_ty) bb Ptrofs.zero Full).
  { eapply eval_Evar_local. exact Hb. }
  assert (Hrhs_x : eval_expr ge e le m (Etempvar ex2_x ex2_ty) (Vint vx)).
  { constructor. exact Hx. }
  assert (Hdisj_a : expr_disjoint_cell ge e le m bb (Ptrofs.unsigned Ptrofs.zero)
                      (size_chunk Mint32) (Evar ex2_a ex2_ty)).
  { eapply edc_lvalue_by_value with (chunk := Mint32).
    - reflexivity.
    - constructor.
    - intros b0 ofs0 bf0 Hlv_a.
      inversion Hlv_a; subst; try congruence.
      assert (b0 = ba) by congruence. subst b0.
      split; [reflexivity | left; exact Hneq]. }
  assert (Hdisj_t : expr_disjoint_cell ge e le m bb (Ptrofs.unsigned Ptrofs.zero)
                      (size_chunk Mint32) (Etempvar ex2_t ex2_ty)).
  { constructor. }
  eapply (bridge_stmt_sassign fe ge e le m
            (Evar ex2_b ex2_ty) (Etempvar ex2_x ex2_ty)
            t le' m' out bb Ptrofs.zero Mint32 (Vint vx)
            [[Evar ex2_a ex2_ty; Etempvar ex2_t ex2_ty]]
            [[Evar ex2_a ex2_ty; Etempvar ex2_t ex2_ty]]);
    try assumption; try reflexivity.
  - intros c Hinc. split; [exact Hinc |].
    simpl in Hinc. destruct Hinc as [Hc | []]; subst c.
    intros expr0 Hin0. simpl in Hin0.
    destruct Hin0 as [He0 | [He0 | []]]; subst; assumption.
  - constructor.
  - constructor.
Qed.

(** CompCert 3.18 IEEE-754 float bit-exact keying bridge (#117):
    [Floats.Float.zero] (+0.0) and [Floats.Float.neg Floats.Float.zero] (-0.0)
    map via [Float.to_bits] to distinct [api_eq_encode_cexp] keys. *)
Theorem bridge_encode_compcert_signed_zero_distinct :
  forall k_pos d_pos k_neg d_neg,
    api_eq_encode_cexp (ECConstF64 (Int64.unsigned (Float.to_bits Float.zero))) = Some (k_pos, d_pos) ->
    api_eq_encode_cexp (ECConstF64 (Int64.unsigned (Float.to_bits (Float.neg Float.zero)))) = Some (k_neg, d_neg) ->
    k_pos <> k_neg.
Proof.
  intros kp dp kn dn H1 H2 Heq.
  inversion H1; inversion H2; subst.
  discriminate.
Qed.
