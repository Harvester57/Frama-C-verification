(** * EacslFloat: IEEE-754 floats versus exact rationals in E-ACSL

    ACSL compares floating-point values as real numbers.  E-ACSL lifts a
    float to an exact GMP rational ([__gmpq_set_d], exact) or compares in C
    doubles when the operands are exactly representable.  This module
    formalizes, over Flocq 4.2.2 [binary32] / [binary64]:
    - [bf_to_Q], the exact rational value of a finite float, and its
      correctness against Flocq's [B2R] ([bf_to_Q_exact]);
    - sound real comparisons ([q_cmp_sound]), signed zero, [\is_finite],
      [\is_NaN], and [(integer)] truncation ([q_trunc_exact]);
    - the translation of an exactly representable ACSL float literal
      ([translate_terms.ml:125-128]): upstream emits
      [Cil.kfloat FDouble r_nearest] with no source text, which the C printer
      writes with [%.12g] ([floating_point.ml:123-130],
      [cil_printer.ml:640-648]); the C compiler then reads back a different
      double.  [emit_literal_upstream] models this; the verified literal is
      the exact value ([emit_literal]). *)

From Stdlib Require Import ZArith Reals Lra Lia Bool QArith Qreals.
From Flocq Require Import Core IEEE754.BinarySingleNaN IEEE754.Bits.

Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** Section 1: Formats and bit-level conversions                              *)
(** ------------------------------------------------------------------------- *)

Definition f32 : Type := BinarySingleNaN.binary_float 24 128.
Definition f64 : Type := BinarySingleNaN.binary_float 53 1024.

Lemma f32_prec_gt_0 : FLX.Prec_gt_0 24. Proof. unfold FLX.Prec_gt_0; lia. Qed.
Lemma f32_prec_lt_emax : Prec_lt_emax 24 128. Proof. unfold Prec_lt_emax; lia. Qed.
Lemma f64_prec_gt_0 : FLX.Prec_gt_0 53. Proof. unfold FLX.Prec_gt_0; lia. Qed.
Lemma f64_prec_lt_emax : Prec_lt_emax 53 1024. Proof. unfold Prec_lt_emax; lia. Qed.

Definition f64_canonical_nan :
  { x : Binary.binary_float 53 1024 | Binary.is_nan 53 1024 x = true } :=
  exist _ (Binary.B754_nan 53 1024 false 2251799813685248%positive eq_refl) eq_refl.

Definition f32_canonical_nan :
  { x : Binary.binary_float 24 128 | Binary.is_nan 24 128 x = true } :=
  exist _ (Binary.B754_nan 24 128 false 4194304%positive eq_refl) eq_refl.

Definition f64_of_bits (z : Z) : f64 := Binary.B2BSN 53 1024 (Bits.b64_of_bits z).
Definition bits_of_f64 (x : f64) : Z := Bits.bits_of_b64 (Binary.BSN2B 53 1024 f64_canonical_nan x).
Definition f32_of_bits (z : Z) : f32 := Binary.B2BSN 24 128 (Bits.b32_of_bits z).
Definition bits_of_f32 (x : f32) : Z := Bits.bits_of_b32 (Binary.BSN2B 24 128 f32_canonical_nan x).

Definition b64_div (m : mode) (x y : f64) : f64 := @Bdiv 53 1024 f64_prec_gt_0 f64_prec_lt_emax m x y.
Definition b64_of_Z (z : Z) : f64 :=
  binary_normalize 53 1024 f64_prec_gt_0 f64_prec_lt_emax mode_NE z 0 false.

(** ------------------------------------------------------------------------- *)
(** Section 2: Exact rational value of a float                                *)
(** ------------------------------------------------------------------------- *)

Definition bf_to_Q {prec emax : Z} (x : BinarySingleNaN.binary_float prec emax) : option Q :=
  match x with
  | B754_zero _ => Some (0 # 1)%Q
  | B754_finite s m e _ =>
      if 0 <=? e then Some (Qmake (SpecFloat.cond_Zopp s (Zpos m) * Zpower radix2 e) 1)
      else Some (Qmake (SpecFloat.cond_Zopp s (Zpos m)) (Z.to_pos (Zpower radix2 (- e))))
  | _ => None
  end.

Lemma zpower_pos : forall e, 0 <= e -> 0 < Zpower radix2 e.
Proof. intros e He. apply Zpower_gt_0; lia. Qed.

Theorem bf_to_Q_exact : forall prec emax (x : BinarySingleNaN.binary_float prec emax) q,
  bf_to_Q x = Some q -> Q2R q = B2R x.
Proof.
  intros prec emax x q H. destruct x as [s|s| |s m e Hb]; cbn [bf_to_Q] in H; try discriminate.
  - inversion H; subst. unfold Q2R; cbn [Qnum Qden]. simpl. lra.
  - unfold B2R, F2R; cbn [Fnum Fexp].
    destruct (Z.leb_spec 0 e) as [He|He]; inversion H; subst; unfold Q2R; cbn [Qnum Qden].
    + rewrite <- (IZR_Zpower radix2 e He). change (Zpower radix2 e) with (2 ^ e).
      rewrite mult_IZR. field.
    + rewrite Z2Pos.id by (apply zpower_pos; lia).
      replace (IZR (2 ^ (- e))) with (bpow radix2 (- e))
        by (rewrite <- (IZR_Zpower radix2 (- e)) by lia; reflexivity).
      rewrite bpow_opp. field. apply Rgt_not_eq, bpow_gt_0.
Qed.

Definition is_finite_q {prec emax : Z} (x : BinarySingleNaN.binary_float prec emax) : bool :=
  match bf_to_Q x with Some _ => true | None => false end.

Theorem is_finite_q_spec : forall prec emax (x : BinarySingleNaN.binary_float prec emax),
  is_finite_q x = BinarySingleNaN.is_finite x.
Proof.
  intros prec emax x; destruct x as [s|s| |s m e Hb]; unfold is_finite_q, bf_to_Q; simpl;
    try reflexivity.
  destruct (0 <=? e); reflexivity.
Qed.

Theorem is_nan_not_finite : forall prec emax (x : BinarySingleNaN.binary_float prec emax),
  BinarySingleNaN.is_nan x = true -> is_finite_q x = false.
Proof. intros prec emax x; destruct x; simpl; intro H; try discriminate; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Section 3: Real comparisons (verified E-ACSL semantics)                   *)
(** ------------------------------------------------------------------------- *)

(** [x == y], [x < y], [x <= y] between floats compared as reals; [None] when
    an operand is not finite (no real value). *)
Definition q_eq {p1 e1 p2 e2 : Z} (x : BinarySingleNaN.binary_float p1 e1)
           (y : BinarySingleNaN.binary_float p2 e2) : option bool :=
  match bf_to_Q x, bf_to_Q y with
  | Some a, Some b => Some (Qeq_bool a b)
  | _, _ => None
  end.

Definition q_lt {p1 e1 p2 e2 : Z} (x : BinarySingleNaN.binary_float p1 e1)
           (y : BinarySingleNaN.binary_float p2 e2) : option bool :=
  match bf_to_Q x, bf_to_Q y with
  | Some a, Some b => Some (negb (Qle_bool b a))
  | _, _ => None
  end.

Theorem q_eq_sound : forall p1 e1 p2 e2 (x : BinarySingleNaN.binary_float p1 e1)
    (y : BinarySingleNaN.binary_float p2 e2) b,
  q_eq x y = Some b -> (b = true <-> B2R x = B2R y).
Proof.
  intros p1 e1 p2 e2 x y b H. unfold q_eq in H.
  destruct (bf_to_Q x) as [a|] eqn:Ha; [|discriminate].
  destruct (bf_to_Q y) as [c|] eqn:Hc; [|discriminate].
  inversion H; subst. rewrite <- (bf_to_Q_exact _ _ x a Ha), <- (bf_to_Q_exact _ _ y c Hc).
  rewrite Qeq_bool_iff. split; [apply Qeq_eqR | apply eqR_Qeq].
Qed.

Theorem q_lt_sound : forall p1 e1 p2 e2 (x : BinarySingleNaN.binary_float p1 e1)
    (y : BinarySingleNaN.binary_float p2 e2) b,
  q_lt x y = Some b -> (b = true <-> (B2R x < B2R y)%R).
Proof.
  intros p1 e1 p2 e2 x y b H. unfold q_lt in H.
  destruct (bf_to_Q x) as [a|] eqn:Ha; [|discriminate].
  destruct (bf_to_Q y) as [c|] eqn:Hc; [|discriminate].
  inversion H; subst. rewrite <- (bf_to_Q_exact _ _ x a Ha), <- (bf_to_Q_exact _ _ y c Hc).
  split; intro Hl.
  - apply Qlt_Rlt. apply Qnot_le_lt. intro Hle. apply Qle_bool_iff in Hle.
    rewrite Hle in Hl. discriminate.
  - apply Rlt_Qlt in Hl. destruct (Qle_bool c a) eqn:E; [|reflexivity].
    apply Qle_bool_iff in E. exfalso. apply (Qlt_not_le a c Hl E).
Qed.

Definition f64_pos_zero : f64 := B754_zero false.
Definition f64_neg_zero : f64 := B754_zero true.

Theorem signed_zero_real_equal : q_eq f64_neg_zero f64_pos_zero = Some true.
Proof. reflexivity. Qed.

Theorem signed_zero_bits_differ : bits_of_f64 f64_neg_zero <> bits_of_f64 f64_pos_zero.
Proof. vm_compute. discriminate. Qed.

Theorem nan_has_no_real_value : forall (x : f64) (y : f64),
  BinarySingleNaN.is_nan x = true -> q_eq x y = None.
Proof. intros x y H; destruct x; simpl in H; try discriminate; reflexivity. Qed.

(** [(integer)x]: truncation toward zero of the exact value. *)
Definition q_trunc (q : Q) : Z := Z.quot (Qnum q) (Zpos (Qden q)).

Theorem q_trunc_exact : forall q, q_trunc q = Ztrunc (Q2R q).
Proof.
  intros [n d]. unfold q_trunc, Q2R; cbn [Qnum Qden].
  rewrite <- Ztrunc_div by discriminate. reflexivity.
Qed.

Theorem float_trunc_exact : forall prec emax (x : BinarySingleNaN.binary_float prec emax) q,
  bf_to_Q x = Some q -> q_trunc q = Ztrunc (B2R x).
Proof. intros prec emax x q H. rewrite q_trunc_exact, (bf_to_Q_exact _ _ x q H). reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Section 4: Decimal printing of float constants                            *)
(** ------------------------------------------------------------------------- *)

(** [a * 10^k / b] (or [a / (b * 10^-k)]) as a numerator / denominator pair. *)
Definition scaled_nd (a b k : Z) : Z * Z :=
  if 0 <=? k then (a * 10 ^ k, b) else (a, b * 10 ^ (- k)).

Definition scaled (a b k : Z) : Z := let '(n, d) := scaled_nd a b k in n / d.

Fixpoint scale_up (fuel : nat) (digits a b k : Z) : Z :=
  match fuel with
  | O => k
  | S f => if scaled a b k <? 10 ^ (digits - 1) then scale_up f digits a b (k + 1) else k
  end.

Fixpoint scale_down (fuel : nat) (digits a b k : Z) : Z :=
  match fuel with
  | O => k
  | S f => if 10 ^ digits <=? scaled a b k then scale_down f digits a b (k - 1) else k
  end.

(** Round-half-even integer division [n / d], [d > 0]. *)
Definition div_rne (n d : Z) : Z :=
  let q := n / d in
  let r := n mod d in
  if d <? 2 * r then q + 1
  else if Z.eqb (2 * r) d then (if Z.even q then q else q + 1)
  else q.

(** [%.<digits>g]: round a rational to [digits] significant decimal digits
    (round-half-even on the exact value, as glibc [printf]). *)
Definition sig_round (digits : Z) (q : Q) : Q :=
  let n := Qnum q in
  let d := Zpos (Qden q) in
  if Z.eqb n 0 then (0 # 1)%Q
  else
    let a := Z.abs n in
    let k0 := 0 in
    let k := if 10 ^ digits <=? scaled a d k0 then scale_down 400 digits a d k0
             else scale_up 400 digits a d k0 in
    let '(nn, dd) := scaled_nd a d k in
    let m := div_rne nn dd in
    let sm := if n <? 0 then - m else m in
    if 0 <=? k then Qmake sm (Z.to_pos (10 ^ k)) else Qmake (sm * 10 ^ (- k)) 1.

Definition print_g12 (q : Q) : Q := sig_round 12 q.

(** The C compiler reads a decimal constant [n / d] back into the nearest
    double; this division is correctly rounded when [|n|, d < 2^53], which
    holds for every constant printed with 12 significant digits and a
    decimal exponent in [-4, 4]. *)
Definition c_read_decimal (q : Q) : f64 :=
  b64_div mode_NE (b64_of_Z (Qnum q)) (b64_of_Z (Zpos (Qden q))).

(** Upstream emission of an exactly representable literal: when the literal
    has no real value the original value is returned unchanged. *)
Definition emit_literal_upstream (l : f64) : f64 :=
  match bf_to_Q l with
  | Some q => c_read_decimal (print_g12 q)
  | None => l
  end.

(** Verified emission: the exact value (hexadecimal float constant, or an
    exact [mpq] built from the literal). *)
Definition emit_literal (l : f64) : f64 := l.

Theorem emit_literal_exact : forall l, bf_to_Q (emit_literal l) = bf_to_Q l.
Proof. reflexivity. Qed.

(** The C check [x == L] / [x != L] in doubles. *)
Definition c_feq (x y : f64) : bool :=
  match Bcompare x y with Some Eq => true | _ => false end.

(** Verified literal comparison: against the exact literal, the C equality
    of finite doubles is the ACSL real equality. *)
Theorem emit_literal_cmp_sound : forall x l,
  BinarySingleNaN.is_finite x = true -> BinarySingleNaN.is_finite l = true ->
  (c_feq x (emit_literal l) = true <-> B2R x = B2R l).
Proof.
  intros x l Hx Hl. unfold c_feq, emit_literal.
  rewrite (Bcompare_correct 53 1024 x l Hx Hl).
  destruct (Rcompare_spec (B2R x) (B2R l)); split; intro Hc; try discriminate; try reflexivity; lra.
Qed.

(** Concrete values: [0.1f] widened to double (bits [0x3FB99999A0000000]) and
    the double [3.141592653589793] (bits [0x400921FB54442D18]). *)
Definition f64_0_1f : f64 := f64_of_bits 4591870180174331904.
Definition f64_pi : f64 := f64_of_bits 4614256656552045848.

Theorem f64_0_1f_value :
  option_map (fun q => Qeq_bool q (Qmake 13421773 134217728)) (bf_to_Q f64_0_1f) = Some true.
Proof. vm_compute. reflexivity. Qed.

Theorem print_g12_0_1f :
  Qeq_bool (print_g12 (Qmake 13421773 134217728)) (Qmake 10000000149 100000000000) = true.
Proof. vm_compute. reflexivity. Qed.
