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

From Stdlib Require Import ZArith Reals Lra Lia Bool QArith Qreals List.
From Flocq Require Import Core IEEE754.BinarySingleNaN IEEE754.Bits.
Import ListNotations.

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

(** ------------------------------------------------------------------------- *)
(** Section 5: Real constant notation parsing and suffix validation (#43)     *)
(** ------------------------------------------------------------------------- *)

Definition is_dec_digit (c : Z) : bool := (48 <=? c) && (c <=? 57).

Definition dec_digit_val (c : Z) : Z := c - 48.

Definition is_hex_digit (c : Z) : bool :=
  ((48 <=? c) && (c <=? 57)) ||
  ((65 <=? c) && (c <=? 70)) ||
  ((97 <=? c) && (c <=? 102)).

Definition hex_digit_val (c : Z) : Z :=
  if (48 <=? c) && (c <=? 57) then c - 48
  else if (65 <=? c) && (c <=? 70) then c - 55
  else c - 87.

Fixpoint take_dec_digits (acc cnt : Z) (bs : list Z) : Z * Z * list Z :=
  match bs with
  | c :: tl =>
      if is_dec_digit c then take_dec_digits (10 * acc + dec_digit_val c) (cnt + 1) tl
      else (acc, cnt, bs)
  | [] => (acc, cnt, [])
  end.

Fixpoint take_hex_digits (acc cnt : Z) (bs : list Z) : Z * Z * list Z :=
  match bs with
  | c :: tl =>
      if is_hex_digit c then take_hex_digits (16 * acc + hex_digit_val c) (cnt + 1) tl
      else (acc, cnt, bs)
  | [] => (acc, cnt, [])
  end.

Definition parse_opt_sign (bs : list Z) : bool * list Z :=
  match bs with
  | 45 :: tl => (true, tl)
  | 43 :: tl => (false, tl)
  | _ => (false, bs)
  end.

Definition parse_exp_part (bs : list Z) : option (Z * list Z) :=
  let '(eneg, rest) := parse_opt_sign bs in
  let '(eval, ecnt, rest') := take_dec_digits 0 0 rest in
  if 0 <? ecnt then Some (if eneg then - eval else eval, rest')
  else None.

(** Recognized C/ACSL floating-point suffixes: f, F, l, L, d, D, f32, F32, f64, F64. *)
Definition is_float_suffix (bs : list Z) : bool :=
  match bs with
  | [c] => (Z.eqb c 102) || (Z.eqb c 70) ||
           (Z.eqb c 108) || (Z.eqb c 76) ||
           (Z.eqb c 100) || (Z.eqb c 68)
  | [c1; 51; 50] => (Z.eqb c1 102) || (Z.eqb c1 70)
  | [c1; 54; 52] => (Z.eqb c1 102) || (Z.eqb c1 70)
  | _ => false
  end.

Definition q_reduce (n d : Z) : Q :=
  let g := Z.gcd n d in
  if 0 <? g then Qmake (n / g) (Z.to_pos (d / g))
  else Qmake n (Z.to_pos d).

Definition eval_scaled_q (base : Z) (neg : bool) (mant shift : Z) : Q :=
  let sm := if neg then - mant else mant in
  if 0 <=? shift then q_reduce (sm * base ^ shift) 1
  else q_reduce sm (base ^ (- shift)).

Inductive real_const_status : Type :=
| RCOk : Q -> real_const_status
| RCSuffixed : real_const_status
| RCInvalid : real_const_status.

Definition parse_real_constant (bs : list Z) : real_const_status :=
  let '(neg, rest0) := parse_opt_sign bs in
  match rest0 with
  | 48 :: 120 :: hex_rest | 48 :: 88 :: hex_rest =>
      let '(ival, icnt, r1) := take_hex_digits 0 0 hex_rest in
      let '(mant, fcnt, r2) :=
        match r1 with
        | 46 :: frac_rest =>
            let '(fval, fcnt, r2) := take_hex_digits 0 0 frac_rest in
            (ival * 16 ^ fcnt + fval, fcnt, r2)
        | _ => (ival, 0, r1)
        end in
      if (icnt + fcnt) <=? 0 then RCInvalid
      else
        match r2 with
        | 112 :: exp_rest | 80 :: exp_rest =>
            match parse_exp_part exp_rest with
            | Some (exp_val, r3) =>
                match r3 with
                | [] => RCOk (eval_scaled_q 2 neg mant (exp_val - 4 * fcnt))
                | _ => if is_float_suffix r3 then RCSuffixed else RCInvalid
                end
            | None => RCInvalid
            end
        | [] =>
            if Z.eqb fcnt 0 then RCOk (eval_scaled_q 2 neg mant 0)
            else RCInvalid
        | _ => RCInvalid
        end
  | _ =>
      let '(ival, icnt, r1) := take_dec_digits 0 0 rest0 in
      let '(mant, fcnt, r2) :=
        match r1 with
        | 46 :: frac_rest =>
            let '(fval, fcnt, r2) := take_dec_digits 0 0 frac_rest in
            (ival * 10 ^ fcnt + fval, fcnt, r2)
        | _ => (ival, 0, r1)
        end in
      if (icnt + fcnt) <=? 0 then RCInvalid
      else
        let exp_res :=
          match r2 with
          | 101 :: exp_rest | 69 :: exp_rest => parse_exp_part exp_rest
          | _ => Some (0, r2)
          end in
        match exp_res with
        | Some (exp_val, r3) =>
            match r3 with
            | [] => RCOk (eval_scaled_q 10 neg mant (exp_val - fcnt))
            | _ => if is_float_suffix r3 then RCSuffixed else RCInvalid
            end
        | None => RCInvalid
        end
  end.

Lemma q_reduce_exact : forall n d, 0 < d -> Q2R (q_reduce n d) = (IZR n / IZR d)%R.
Proof.
  intros n d Hd. unfold q_reduce.
  set (g := Z.gcd n d).
  assert (Hg_div_d : (g | d)) by apply Z.gcd_divide_r.
  assert (Hg_div_n : (g | n)) by apply Z.gcd_divide_l.
  assert (Hg_nonneg : 0 <= g) by apply Z.gcd_nonneg.
  assert (Hg_pos : 0 < g).
  { destruct (Z.eq_dec g 0) as [Hz | Hnz]; [|lia].
    destruct Hg_div_d as [k Hk]. rewrite Hz in Hk. lia. }
  destruct (Z.ltb_spec 0 g) as [_|Hle]; [|lia].
  destruct Hg_div_n as [kn Hkn].
  destruct Hg_div_d as [kd Hkd].
  assert (Hkd_pos : 0 < kd) by nia.
  assert (Hng : n / g = kn) by (rewrite Hkn; apply Z.div_mul; lia).
  assert (Hdg : d / g = kd) by (rewrite Hkd; apply Z.div_mul; lia).
  unfold Q2R; cbn [Qnum Qden].
  rewrite Hng, Hdg, Z2Pos.id by exact Hkd_pos.
  rewrite Hkn, Hkd, !mult_IZR.
  assert (Hg_r : IZR g <> 0%R) by (apply not_0_IZR; lia).
  assert (Hkd_r : IZR kd <> 0%R) by (apply not_0_IZR; lia).
  field. split; assumption.
Qed.

Theorem eval_scaled_q_exact : forall base neg mant shift,
  0 < base ->
  Q2R (eval_scaled_q base neg mant shift) =
  ((if neg then - IZR mant else IZR mant) * powerRZ (IZR base) shift)%R.
Proof.
  intros base neg mant shift Hb. unfold eval_scaled_q.
  set (sm := if neg then - mant else mant).
  assert (Hsm : IZR sm = (if neg then - IZR mant else IZR mant)%R).
  { unfold sm. destruct neg; [apply opp_IZR | reflexivity]. }
  assert (Hb_r : IZR base <> 0%R) by (apply not_0_IZR; lia).
  destruct (Z.leb_spec 0 shift) as [Hs | Hs].
  - rewrite q_reduce_exact by lia.
    rewrite mult_IZR, Hsm.
    replace (IZR 1) with 1%R by reflexivity.
    rewrite Rdiv_1_r.
    f_equal.
    destruct shift as [|p|p]; [reflexivity | | lia].
    simpl. apply Zpower_pos_powerRZ.
  - assert (Hp : 0 < base ^ (- shift)) by (apply Z.pow_pos_nonneg; lia).
    rewrite q_reduce_exact by exact Hp.
    rewrite Hsm.
    destruct shift as [|p|p]; [lia | lia |].
    unfold powerRZ, Rdiv; simpl.
    rewrite Zpower_pos_powerRZ.
    destruct p; simpl; reflexivity.
Qed.

Theorem parse_0_1 :
  parse_real_constant [48; 46; 49] = RCOk (1 # 10)%Q.
Proof. vm_compute. reflexivity. Qed.

Theorem parse_1e_minus_5 :
  parse_real_constant [49; 101; 45; 53] = RCOk (1 # 100000)%Q.
Proof. vm_compute. reflexivity. Qed.

Theorem parse_hex_0x1_8p_minus_1 :
  parse_real_constant [48; 120; 49; 46; 56; 112; 45; 49] = RCOk (3 # 4)%Q.
Proof. vm_compute. reflexivity. Qed.

Theorem parse_0_1L_rejected :
  parse_real_constant [48; 46; 49; 76] = RCSuffixed.
Proof. vm_compute. reflexivity. Qed.

(** Upstream [decimal_to_fractional] returns suffixed strings unchanged,
    leaving ["0.1L"] for GMP base-10 parsing (which rejects or parses [0]),
    and fails on exponent or hexadecimal notation. *)
Definition is_upstream_float_suffix_byte (c : Z) : bool :=
  Z.eqb c 102 || Z.eqb c 70 || Z.eqb c 108 || Z.eqb c 76 || Z.eqb c 100 || Z.eqb c 68.

Definition decimal_to_fractional_upstream (bs : list Z) : option (list Z) :=
  if existsb is_upstream_float_suffix_byte bs then Some bs
  else
    match parse_real_constant bs with
    | RCOk _ =>
        if existsb (fun c => Z.eqb c 101 || Z.eqb c 69 || Z.eqb c 120 || Z.eqb c 88 || Z.eqb c 112 || Z.eqb c 80) bs
        then None
        else Some bs
    | _ => None
    end.

(** ------------------------------------------------------------------------- *)
(** Section 6: Rational-to-IEEE-754 nearest-even rounding (#52)               *)
(** ------------------------------------------------------------------------- *)

Definition q_to_bf (prec emax : Z) (Hprec : FLX.Prec_gt_0 prec) (Hemax : Prec_lt_emax prec emax)
    (q : Q) : BinarySingleNaN.binary_float prec emax :=
  let n := Qnum q in
  let dp := Zpos (Qden q) in
  if Z.eqb n 0 then B754_zero false
  else
    let neg := n <? 0 in
    let a := Z.abs n in
    let na := Z.log2 a in
    let nd := Z.log2 dp in
    let k :=
      if nd <=? na then
        if a <? dp * 2 ^ (na - nd) then na - nd - 1 else na - nd
      else
        if a * 2 ^ (nd - na) <? dp then na - nd - 1 else na - nd
    in
    let emin := 3 - emax - prec in
    if emax <=? k then B754_infinity neg
    else if k <=? emin - 2 then B754_zero neg
    else
      let target_exp := Z.max (k + 1 - prec) emin in
      let shift := target_exp - 1 in
      let '(quot, rem) :=
        if 0 <=? shift then Z.div_eucl a (dp * 2 ^ shift)
        else Z.div_eucl (a * 2 ^ (- shift)) dp
      in
      let m_sticky := 2 * quot + (if Z.eqb rem 0 then 0 else 1) in
      let m_signed := if neg then - m_sticky else m_sticky in
      binary_normalize prec emax Hprec Hemax mode_NE m_signed (shift - 1) neg.

Definition q_to_f64 (q : Q) : f64 := q_to_bf 53 1024 f64_prec_gt_0 f64_prec_lt_emax q.
Definition q_to_f32 (q : Q) : f32 := q_to_bf 24 128 f32_prec_gt_0 f32_prec_lt_emax q.

(** Upstream rational-to-float went through double as an intermediate step,
    causing double rounding (Boldo 2013, Sec 2.2) in addition to GMP truncation. *)
Definition q_to_f32_double_round_upstream (q : Q) : f32 :=
  let d := q_to_f64 q in
  match bf_to_Q d with
  | Some qd => q_to_f32 qd
  | None =>
      match d with
      | B754_infinity s => B754_infinity s
      | _ => B754_nan
      end
  end.

(** Cast policy from rational [R] to C target type:
    0 = IEEE binary32 (mpq_get_f, single nearest-even rounding),
    1 = IEEE binary64 (mpq_get_d, single nearest-even rounding),
    2 = unsupported float precision (e.g. long double),
    3 = unsupported non-float target. *)
Definition q_cast_decision (is_float : bool) (prec : Z) : Z :=
  if is_float then
    if Z.eqb prec 24 then 0
    else if Z.eqb prec 53 then 1
    else 2
  else 3.

Lemma zlog2_bounds : forall x, 0 < x -> 2 ^ (Z.log2 x) <= x < 2 ^ (Z.log2 x + 1).
Proof.
  intros x Hx.
  destruct (Z.eq_dec x 1) as [H1 | Hgt].
  - subst. simpl. lia.
  - assert (Hlog := Z.log2_spec x ltac:(lia)). exact Hlog.
Qed.

Lemma zfloor_interval : forall (z : Z) (x : R),
  (IZR z <= x < IZR (z + 1))%R -> Zfloor x = z.
Proof.
  intros z x H. apply Zfloor_imp. exact H.
Qed.

Lemma zceil_interval : forall (z : Z) (x : R),
  (IZR z < x <= IZR (z + 1))%R -> Zceil x = (z + 1)%Z.
Proof.
  intros z x [Hlo Hhi]. unfold Zceil.
  assert (Hopp : (IZR (- (z + 1)) <= - x < IZR (- (z + 1) + 1))%R).
  { rewrite !opp_IZR in *. replace (- (z + 1) + 1)%Z with (- z)%Z by lia.
    rewrite opp_IZR. lra. }
  rewrite (zfloor_interval (- (z + 1)) (- x) Hopp). lia.
Qed.

Lemma znearest_agree_lower : forall choice q0 x1 x2,
  (IZR q0 < x1 < IZR q0 + / 2)%R ->
  (IZR q0 < x2 < IZR q0 + / 2)%R ->
  Znearest choice x1 = Znearest choice x2.
Proof.
  intros choice q0 x1 x2 H1 H2.
  assert (Hf1 : Zfloor x1 = q0) by (apply zfloor_interval; rewrite plus_IZR; lra).
  assert (Hf2 : Zfloor x2 = q0) by (apply zfloor_interval; rewrite plus_IZR; lra).
  unfold Znearest. rewrite Hf1, Hf2.
  rewrite (Rcompare_Lt (x1 - IZR q0) (/ 2)) by lra.
  rewrite (Rcompare_Lt (x2 - IZR q0) (/ 2)) by lra.
  reflexivity.
Qed.

Lemma znearest_agree_upper : forall choice q0 x1 x2,
  (IZR q0 + / 2 < x1 < IZR (q0 + 1))%R ->
  (IZR q0 + / 2 < x2 < IZR (q0 + 1))%R ->
  Znearest choice x1 = Znearest choice x2.
Proof.
  intros choice q0 x1 x2 H1 H2.
  assert (Hf1 : Zfloor x1 = q0) by (apply zfloor_interval; lra).
  assert (Hf2 : Zfloor x2 = q0) by (apply zfloor_interval; lra).
  unfold Znearest. rewrite Hf1, Hf2.
  rewrite (Rcompare_Gt (x1 - IZR q0) (/ 2)) by lra.
  rewrite (Rcompare_Gt (x2 - IZR q0) (/ 2)) by lra.
  rewrite (zceil_interval q0 x1 ltac:(lra)), (zceil_interval q0 x2 ltac:(lra)).
  reflexivity.
Qed.

Lemma mag_between_bpow : forall (k : Z) (x : R),
  (bpow radix2 k <= x < bpow radix2 (k + 1))%R -> mag radix2 x = (k + 1)%Z :> Z.
Proof.
  intros k x [Hlo Hhi]. apply mag_unique_pos.
  replace (k + 1 - 1)%Z with k by lia. split; assumption.
Qed.

Theorem q_to_bf_correct : forall prec emax (Hprec : FLX.Prec_gt_0 prec)
    (Hemax : Prec_lt_emax prec emax) (q : Q),
  let fexp := SpecFloat.fexp prec emax in
  let r := round radix2 fexp ZnearestE (Q2R q) in
  let z := q_to_bf prec emax Hprec Hemax q in
  if Rlt_bool (Rabs r) (bpow radix2 emax)
  then B2R z = r /\ BinarySingleNaN.is_finite z = true
  else BinarySingleNaN.is_finite z = false.
Proof.
  intros prec emax Hprec Hemax q.
  set (fexp := SpecFloat.fexp prec emax).
  set (r := round radix2 fexp ZnearestE (Q2R q)).
  unfold FLX.Prec_gt_0 in Hprec. unfold Prec_lt_emax in Hemax.
  assert (Hve : Valid_exp fexp).
  { apply FLT.FLT_exp_valid. unfold FLX.Prec_gt_0. lia. }
  destruct q as [n d].
  unfold q_to_bf; cbn [Qnum Qden].
  destruct (Z.eqb_spec n 0) as [Hz | Hnz].
  - subst n. unfold r, Q2R; cbn [Qnum Qden].
    replace (0 * / IZR (Z.pos d))%R with 0%R by lra.
    rewrite round_0 by apply valid_rnd_N.
    rewrite Rabs_R0.
    case Rlt_bool_spec.
    + intro Hlt. split; reflexivity.
    + intro Hge. exfalso. pose proof (bpow_gt_0 radix2 emax). lra.
  - set (neg := n <? 0).
    set (a := Z.abs n).
    assert (Ha_pos : 0 < a) by (unfold a; lia).
    set (dp := Z.pos d).
    assert (Hdp_pos : 0 < dp) by (unfold dp; lia).
    set (na := Z.log2 a).
    set (nd := Z.log2 dp).
    pose proof (zlog2_bounds a Ha_pos) as [Hna_lo Hna_hi].
    pose proof (zlog2_bounds dp Hdp_pos) as [Hnd_lo Hnd_hi].
    fold na in Hna_lo, Hna_hi. fold nd in Hnd_lo, Hnd_hi.
    set (k :=
      if nd <=? na then
        if a <? dp * 2 ^ (na - nd) then na - nd - 1 else na - nd
      else
        if a * 2 ^ (nd - na) <? dp then na - nd - 1 else na - nd).
    assert (Hk_bounds : (bpow radix2 k <= IZR a / IZR dp < bpow radix2 (k + 1))%R).
    { assert (Hdp_r : (0 < IZR dp)%R) by (apply IZR_lt; lia).
      assert (Ha_r : (0 < IZR a)%R) by (apply IZR_lt; lia).
      assert (Hle_div : forall x, (x * IZR dp <= IZR a)%R -> (x <= IZR a / IZR dp)%R).
      { intros x Hx. apply Rmult_le_reg_r with (IZR dp); [exact Hdp_r|].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact Hx. }
      assert (Hlt_div : forall x, (IZR a < x * IZR dp)%R -> (IZR a / IZR dp < x)%R).
      { intros x Hx. apply Rmult_lt_reg_r with (IZR dp); [exact Hdp_r|].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact Hx. }
      assert (Hpow_eq : forall e, (0 <= e)%Z -> IZR (2 ^ e) = bpow radix2 e).
      { intros e He. change (2 ^ e) with (Zpower radix2 e).
        rewrite <- (IZR_Zpower radix2 e He). reflexivity. }
      unfold k. destruct (Z.leb_spec nd na) as [Hnd_na | Hna_nd].
      - destruct (Z.ltb_spec a (dp * 2 ^ (na - nd))) as [Hlt | Hge].
        + split.
          * apply Hle_div.
            assert (H2 : (bpow radix2 (na - nd - 1) * IZR dp < bpow radix2 (na - nd - 1) * bpow radix2 (nd + 1))%R).
            { apply Rmult_lt_compat_l; [apply bpow_gt_0|].
              apply IZR_lt in Hnd_hi. rewrite Hpow_eq in Hnd_hi by (pose proof (Z.log2_nonneg dp); lia). exact Hnd_hi. }
            rewrite <- bpow_plus in H2.
            replace (na - nd - 1 + (nd + 1))%Z with na in H2 by lia.
            apply IZR_le in Hna_lo. rewrite Hpow_eq in Hna_lo by (pose proof (Z.log2_nonneg a); lia). lra.
          * apply Hlt_div.
            replace (na - nd - 1 + 1)%Z with (na - nd)%Z by lia.
            apply IZR_lt in Hlt. rewrite mult_IZR, Hpow_eq in Hlt by lia. lra.
        + split.
          * apply Hle_div.
            apply IZR_le in Hge. rewrite mult_IZR, Hpow_eq in Hge by lia. lra.
          * apply Hlt_div.
            assert (H2 : (bpow radix2 (na - nd + 1) * bpow radix2 nd <= bpow radix2 (na - nd + 1) * IZR dp)%R).
            { apply Rmult_le_compat_l; [apply Rlt_le, bpow_gt_0|].
              apply IZR_le in Hnd_lo. rewrite Hpow_eq in Hnd_lo by (pose proof (Z.log2_nonneg dp); lia). exact Hnd_lo. }
            rewrite <- bpow_plus in H2. replace (na - nd + 1 + nd)%Z with (na + 1)%Z in H2 by lia.
            apply IZR_lt in Hna_hi. rewrite Hpow_eq in Hna_hi by (pose proof (Z.log2_nonneg a); lia). lra.
      - destruct (Z.ltb_spec (a * 2 ^ (nd - na)) dp) as [Hlt | Hge].
        + split.
          * apply Hle_div.
            assert (H2 : (bpow radix2 (na - nd - 1) * IZR dp < bpow radix2 (na - nd - 1) * bpow radix2 (nd + 1))%R).
            { apply Rmult_lt_compat_l; [apply bpow_gt_0|].
              apply IZR_lt in Hnd_hi. rewrite Hpow_eq in Hnd_hi by (pose proof (Z.log2_nonneg dp); lia). exact Hnd_hi. }
            rewrite <- bpow_plus in H2. replace (na - nd - 1 + (nd + 1))%Z with na in H2 by lia.
            apply IZR_le in Hna_lo. rewrite Hpow_eq in Hna_lo by (pose proof (Z.log2_nonneg a); lia). lra.
          * apply Hlt_div.
            replace (na - nd - 1 + 1)%Z with (na - nd)%Z by lia.
            apply IZR_lt in Hlt. rewrite mult_IZR, Hpow_eq in Hlt by lia.
            replace (bpow radix2 (na - nd))%R with (/ bpow radix2 (nd - na))%R
              by (rewrite <- bpow_opp; f_equal; lia).
            apply Rmult_lt_reg_r with (bpow radix2 (nd - na)); [apply bpow_gt_0|].
            rewrite (Rmult_comm (/ bpow radix2 (nd - na)) (IZR dp)), Rmult_assoc, Rinv_l, Rmult_1_r
              by (apply Rgt_not_eq, bpow_gt_0). lra.
        + split.
          * apply Hle_div.
            apply IZR_le in Hge. rewrite mult_IZR, Hpow_eq in Hge by lia.
            replace (bpow radix2 (na - nd))%R with (/ bpow radix2 (nd - na))%R
              by (rewrite <- bpow_opp; f_equal; lia).
            apply Rmult_le_reg_r with (bpow radix2 (nd - na)); [apply bpow_gt_0|].
            rewrite (Rmult_comm (/ bpow radix2 (nd - na)) (IZR dp)), Rmult_assoc, Rinv_l, Rmult_1_r
              by (apply Rgt_not_eq, bpow_gt_0). lra.
          * apply Hlt_div.
            assert (H2 : (bpow radix2 (na - nd + 1) * bpow radix2 nd <= bpow radix2 (na - nd + 1) * IZR dp)%R).
            { apply Rmult_le_compat_l; [apply Rlt_le, bpow_gt_0|].
              apply IZR_le in Hnd_lo. rewrite Hpow_eq in Hnd_lo by (pose proof (Z.log2_nonneg dp); lia). exact Hnd_lo. }
            rewrite <- bpow_plus in H2. replace (na - nd + 1 + nd)%Z with (na + 1)%Z in H2 by lia.
            apply IZR_lt in Hna_hi. rewrite Hpow_eq in Hna_hi by (pose proof (Z.log2_nonneg a); lia). lra. }
    assert (Hq_abs : Rabs (Q2R (n # d)) = (IZR a / IZR dp)%R).
    { unfold Q2R, a, dp; cbn [Qnum Qden].
      rewrite Rabs_mult, <- abs_IZR, (Rabs_pos_eq (/ IZR (Z.pos d))).
      - reflexivity.
      - apply Rlt_le, Rinv_0_lt_compat, IZR_lt; lia. }
    assert (Hq_sign : Q2R (n # d) = (if neg then - (IZR a / IZR dp) else IZR a / IZR dp)%R).
    { unfold neg, a, dp, Q2R; cbn [Qnum Qden].
      destruct (Z.ltb_spec n 0) as [Hn | Hn].
      - rewrite Z.abs_neq by lia. rewrite opp_IZR. lra.
      - rewrite Z.abs_eq by lia. lra. }
    set (emin := 3 - emax - prec).
    assert (Hround_abs : Rabs r = round radix2 fexp ZnearestE (IZR a / IZR dp)).
    { unfold r. rewrite <- round_NE_abs by exact Hve. rewrite Hq_abs. reflexivity. }
    assert (Hround_sign : r = (if neg then - round radix2 fexp ZnearestE (IZR a / IZR dp) else round radix2 fexp ZnearestE (IZR a / IZR dp))%R).
    { unfold r. rewrite Hq_sign. destruct neg; [apply round_NE_opp | reflexivity]. }
    destruct (Z.leb_spec emax k) as [Hk_hi | Hk_lo].
    + (* Overflow: k >= emax -> Rabs r >= 2^emax *)
      assert (Hge_emax : (bpow radix2 emax <= Rabs r)%R).
      { rewrite Hround_abs.
        assert (Hfmt : generic_format radix2 fexp (bpow radix2 emax)).
        { apply generic_format_bpow. unfold fexp, SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin. lia. }
        rewrite <- (round_generic radix2 fexp ZnearestE (bpow radix2 emax) Hfmt).
        apply round_le; [exact Hve | apply valid_rnd_N|].
        apply Rle_trans with (bpow radix2 k); [apply bpow_le; exact Hk_hi | exact (proj1 Hk_bounds)]. }
      rewrite Rlt_bool_false by exact Hge_emax. reflexivity.
    + destruct (Z.leb_spec k (emin - 2)) as [Hk_tiny | Hk_mid].
      * (* Underflow to 0: k <= emin - 2 -> a/dp < 2^(emin - 1) *)
        assert (Hr0 : r = 0%R).
        { rewrite Hround_sign.
          assert (Hr_pos0 : round radix2 fexp ZnearestE (IZR a / IZR dp) = 0%R).
          { assert (Hlt_half : (IZR a / IZR dp < bpow radix2 (emin - 1))%R).
            { eapply Rlt_le_trans; [exact (proj2 Hk_bounds) | apply bpow_le; lia]. }
            assert (Hmag : (mag radix2 (IZR a / IZR dp) <= emin - 1)%Z).
            { apply mag_le_bpow.
              - apply Rgt_not_eq, Rdiv_lt_0_compat; apply IZR_lt; lia.
              - rewrite Rabs_pos_eq; [exact Hlt_half | apply Rlt_le, Rdiv_lt_0_compat; apply IZR_lt; lia]. }
            assert (Hcexp : cexp radix2 fexp (IZR a / IZR dp) = emin).
            { unfold cexp, fexp, SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin. lia. }
            unfold round, scaled_mantissa. rewrite Hcexp.
            set (sm := ((IZR a / IZR dp) * bpow radix2 (- emin))%R).
            assert (Hsm_bounds : (0 < sm < / 2)%R).
            { unfold sm. split.
              - apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; apply IZR_lt; lia | apply bpow_gt_0].
              - replace (/ 2)%R with (bpow radix2 (emin - 1) * bpow radix2 (- emin))%R
                  by (rewrite <- bpow_plus; replace (emin - 1 + - emin)%Z with (-1)%Z by lia; reflexivity).
                apply Rmult_lt_compat_r; [apply bpow_gt_0 | exact Hlt_half]. }
            assert (Hf : Zfloor sm = 0%Z) by (apply zfloor_interval; simpl; lra).
            replace (ZnearestE sm) with 0%Z.
            - unfold F2R; simpl. lra.
            - symmetry. unfold Znearest. rewrite Hf.
              rewrite (Rcompare_Lt (sm - IZR 0) (/ 2)) by (simpl; lra). reflexivity. }
          rewrite Hr_pos0. destruct neg; lra. }
        assert (Hrabs0 : Rabs (round radix2 fexp ZnearestE (Q2R (n # d))) = 0%R)
          by (fold r; rewrite Hr0, Rabs_R0; reflexivity).
        rewrite Hrabs0.
        rewrite Rlt_bool_true by apply bpow_gt_0.
        split; [fold r; rewrite Hr0; reflexivity | reflexivity].
      * (* Normal / subnormal / borderline overflow: emin - 1 <= k < emax *)
        set (target_exp := Z.max (k + 1 - prec) emin).
        set (shift := target_exp - 1).
        set (qr := if 0 <=? shift then Z.div_eucl a (dp * 2 ^ shift) else Z.div_eucl (a * 2 ^ (- shift)) dp).
        destruct qr as [quot rem] eqn:Eqr.
        set (m_sticky := 2 * quot + (if Z.eqb rem 0 then 0 else 1)).
        set (m_signed := if neg then - m_sticky else m_sticky).
        assert (Hpow_eq : forall e, (0 <= e)%Z -> IZR (2 ^ e) = bpow radix2 e).
        { intros e He. change (2 ^ e) with (Zpower radix2 e).
          rewrite <- (IZR_Zpower radix2 e He). reflexivity. }
        assert (Hqr_spec : (0 <= rem /\ ((0 <= shift /\ rem < dp * 2 ^ shift) \/ (shift < 0 /\ rem < dp))) /\
          (IZR a / IZR dp = (IZR quot + IZR rem / (if 0 <=? shift then IZR (dp * 2 ^ shift) else IZR dp)) * bpow radix2 shift)%R).
        { unfold qr in Eqr. destruct (Z.leb_spec 0 shift) as [Hs | Hs].
          - assert (Hden_pos : 0 < dp * 2 ^ shift) by (pose proof (Z.pow_pos_nonneg 2 shift ltac:(lia) Hs); nia).
            pose proof (Z_div_mod a (dp * 2 ^ shift) ltac:(lia)) as Hdm.
            rewrite Eqr in Hdm. destruct Hdm as [Ha_eq Hrem].
            split; [split; [lia | left; split; [exact Hs | lia]] |].
            rewrite Ha_eq, plus_IZR, mult_IZR, mult_IZR, Hpow_eq by exact Hs.
            assert (Hdp_r : IZR dp <> 0%R) by (apply not_0_IZR; lia).
            assert (Hb_r : bpow radix2 shift <> 0%R) by (apply Rgt_not_eq, bpow_gt_0).
            field. split; assumption.
          - pose proof (Z_div_mod (a * 2 ^ (- shift)) dp ltac:(lia)) as Hdm.
            rewrite Eqr in Hdm. destruct Hdm as [Ha_eq Hrem].
            split; [split; [lia | right; split; [exact Hs | lia]] |].
            assert (Hmul := f_equal IZR Ha_eq).
            rewrite plus_IZR, !mult_IZR, Hpow_eq in Hmul by lia.
            assert (Hdp_r : IZR dp <> 0%R) by (apply not_0_IZR; lia).
            assert (Hb_r : bpow radix2 (- shift) <> 0%R) by (apply Rgt_not_eq, bpow_gt_0).
            replace (bpow radix2 shift) with (/ bpow radix2 (- shift))%R
              by (rewrite <- bpow_opp; f_equal; lia).
            apply Rmult_eq_reg_r with (bpow radix2 (- shift)); [|exact Hb_r].
            unfold Rdiv.
            replace (IZR a * / IZR dp * bpow radix2 (- shift))%R with ((IZR a * bpow radix2 (- shift)) * / IZR dp)%R by ring.
            rewrite Hmul. field. split; assumption. }
        destruct Hqr_spec as [Hrem_b Hq_decomp].
        set (x_approx := @F2R radix2 {| Fnum := m_signed; Fexp := shift - 1 |}).
        assert (Hround_eq : round radix2 fexp ZnearestE x_approx = r).
        { assert (Hx_pos : (IZR m_sticky * bpow radix2 (shift - 1) = (IZR quot + (if Z.eqb rem 0 then 0 else / 2)) * bpow radix2 shift)%R).
          { unfold m_sticky.
            replace (bpow radix2 shift) with (2 * bpow radix2 (shift - 1))%R
              by (change 2%R with (bpow radix2 1); rewrite <- bpow_plus; f_equal; lia).
            destruct (Z.eqb_spec rem 0); rewrite ?plus_IZR, ?mult_IZR;
              change (IZR 2) with 2%R; try change (IZR 1) with 1%R; try change (IZR 0) with 0%R; field. }
          assert (Hx_abs : Rabs x_approx = (IZR m_sticky * bpow radix2 (shift - 1))%R).
          { unfold x_approx, F2R; cbn [Fnum Fexp].
            unfold m_signed.
            assert (Hm_nn : 0 <= m_sticky).
            { unfold m_sticky.
              assert (Hq_nn : 0 <= quot).
              { unfold qr in Eqr. destruct (Z.leb_spec 0 shift) as [Hs | Hs].
                - assert (Hden_pos : 0 < dp * 2 ^ shift) by (pose proof (Z.pow_pos_nonneg 2 shift ltac:(lia) Hs); nia).
                  pose proof (Z.div_pos a (dp * 2 ^ shift) ltac:(lia) Hden_pos) as Hd.
                  unfold Z.div in Hd. rewrite Eqr in Hd. exact Hd.
                - pose proof (Z.pow_pos_nonneg 2 (- shift) ltac:(lia) ltac:(lia)).
                  pose proof (Z.div_pos (a * 2 ^ (- shift)) dp ltac:(nia) Hdp_pos) as Hd.
                  unfold Z.div in Hd. rewrite Eqr in Hd. exact Hd. }
              destruct (Z.eqb_spec rem 0); lia. }
            destruct neg.
            - rewrite opp_IZR, Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (IZR m_sticky)) by (apply IZR_le; lia).
              rewrite (Rabs_pos_eq (bpow radix2 (shift - 1))) by (apply Rlt_le, bpow_gt_0). reflexivity.
            - rewrite Rabs_mult, (Rabs_pos_eq (IZR m_sticky)) by (apply IZR_le; lia).
              rewrite (Rabs_pos_eq (bpow radix2 (shift - 1))) by (apply Rlt_le, bpow_gt_0). reflexivity. }
          assert (Hx_sign : x_approx = (if neg then - (IZR m_sticky * bpow radix2 (shift - 1)) else IZR m_sticky * bpow radix2 (shift - 1))%R).
          { unfold x_approx, F2R, m_signed; cbn [Fnum Fexp].
            destruct neg; [rewrite opp_IZR; ring | ring]. }
          rewrite Hround_sign.
          transitivity (if neg then - round radix2 fexp ZnearestE (Rabs x_approx) else round radix2 fexp ZnearestE (Rabs x_approx))%R.
          { rewrite Hx_abs. rewrite Hx_sign. destruct neg; [apply round_NE_opp | reflexivity]. }
          assert (Habs_eq : round radix2 fexp ZnearestE (Rabs x_approx) = round radix2 fexp ZnearestE (IZR a / IZR dp)).
          2: { rewrite Habs_eq. reflexivity. }
          rewrite Hx_abs, Hx_pos.
          destruct (Z.eqb_spec rem 0) as [Hzrem | Hnzrem].
          - rewrite Hzrem in Hq_decomp. unfold Rdiv in Hq_decomp. rewrite Rmult_0_l, Rplus_0_r in Hq_decomp.
            rewrite Rplus_0_r, <- Hq_decomp. reflexivity.
          - (* rem > 0: both (IZR a / IZR dp) and ((IZR quot + / 2) * bpow radix2 shift) lie in the same open half-ulp *)
            assert (Hrem_frac : (0 < IZR rem / (if 0 <=? shift then IZR (dp * 2 ^ shift) else IZR dp) < 1)%R).
            { destruct Hrem_b as [Hrem_nn [[Hs Hrem_hi] | [Hs Hrem_hi]]].
              - assert (Hleb : (0 <=? shift) = true) by (apply Z.leb_le; exact Hs).
                rewrite Hleb.
                assert (Hdpos : 0 < dp * 2 ^ shift) by lia.
                split; [apply Rdiv_lt_0_compat; apply IZR_lt; lia |
                  apply Rmult_lt_reg_r with (IZR (dp * 2 ^ shift));
                  [apply IZR_lt; lia | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply not_0_IZR; lia);
                   rewrite Rmult_1_l; apply IZR_lt; lia]].
              - assert (Hleb : (0 <=? shift) = false) by (apply Z.leb_gt; exact Hs).
                rewrite Hleb.
                split; [apply Rdiv_lt_0_compat; apply IZR_lt; lia |
                  apply Rmult_lt_reg_r with (IZR dp);
                  [apply IZR_lt; lia | unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply not_0_IZR; lia);
                   rewrite Rmult_1_l; apply IZR_lt; lia]]. }
            assert (Hshift_le_k : shift <= k).
            { unfold shift, target_exp. lia. }
            (* Since shift <= k, bpow radix2 k = IZR (2^(k - shift)) * bpow radix2 shift *)
            assert (Hk_mult : exists mk : Z, (1 <= mk)%Z /\ bpow radix2 k = (IZR mk * bpow radix2 shift)%R).
            { exists (2 ^ (k - shift))%Z.
              split; [pose proof (Z.pow_pos_nonneg 2 (k - shift) ltac:(lia) ltac:(lia)); lia |].
              rewrite Hpow_eq by lia. rewrite <- bpow_plus. f_equal. lia. }
            destruct Hk_mult as [mk [Hmk_pos Hbk_eq]].
            assert (Hquot_lo : mk <= quot).
            { assert (H1 : (IZR mk * bpow radix2 shift <= (IZR quot + IZR rem / (if 0 <=? shift then IZR (dp * 2 ^ shift) else IZR dp)) * bpow radix2 shift)%R).
              { rewrite <- Hbk_eq, <- Hq_decomp. exact (proj1 Hk_bounds). }
              apply Rmult_le_reg_r in H1; [|apply bpow_gt_0].
              assert (H2 : (IZR (mk - 1) < IZR quot)%R) by (rewrite minus_IZR; lra).
              apply lt_IZR in H2. lia. }
            assert (Hquot_hi : quot < 2 * mk).
            { assert (H1 : ((IZR quot + IZR rem / (if 0 <=? shift then IZR (dp * 2 ^ shift) else IZR dp)) * bpow radix2 shift < bpow radix2 (k + 1))%R).
              { rewrite <- Hq_decomp. exact (proj2 Hk_bounds). }
              replace (bpow radix2 (k + 1))%R with (2 * bpow radix2 k)%R in H1
                by (change 2%R with (bpow radix2 1); rewrite <- bpow_plus; f_equal; lia).
              rewrite Hbk_eq in H1.
              replace (2 * (IZR mk * bpow radix2 shift))%R with (IZR (2 * mk) * bpow radix2 shift)%R in H1
                by (rewrite mult_IZR; ring).
              apply Rmult_lt_reg_r in H1; [|apply bpow_gt_0].
              assert (H2 : (IZR quot < IZR (2 * mk))%R) by lra.
              apply lt_IZR in H2. exact H2. }
            assert (Hx_bounds : (bpow radix2 k <= (IZR quot + / 2) * bpow radix2 shift < bpow radix2 (k + 1))%R).
            { replace (bpow radix2 (k + 1))%R with (IZR (2 * mk) * bpow radix2 shift)%R
                by (rewrite mult_IZR, Rmult_assoc, <- Hbk_eq; change (IZR 2) with (bpow radix2 1); rewrite <- bpow_plus; f_equal; lia).
              rewrite Hbk_eq. split.
              - apply Rmult_le_compat_r; [apply Rlt_le, bpow_gt_0 | apply IZR_le in Hquot_lo; lra].
              - apply Rmult_lt_compat_r; [apply bpow_gt_0 |].
                assert (Hq2 : (quot <= 2 * mk - 1)%Z) by lia.
                apply IZR_le in Hq2. rewrite minus_IZR, mult_IZR in Hq2.
                rewrite mult_IZR. change (IZR 2) with 2%R in *. change (IZR 1) with 1%R in *. lra. }
            assert (Hmag1 : mag radix2 (IZR a / IZR dp) = (k + 1)%Z :> Z) by (apply mag_between_bpow; exact Hk_bounds).
            assert (Hmag2 : mag radix2 ((IZR quot + / 2) * bpow radix2 shift) = (k + 1)%Z :> Z) by (apply mag_between_bpow; exact Hx_bounds).
            assert (Hcexp_eq : forall x, mag radix2 x = (k + 1)%Z :> Z -> cexp radix2 fexp x = target_exp).
            { intros x Hmx. unfold cexp, fexp, SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin.
              rewrite Hmx. unfold target_exp, emin. lia. }
            unfold round, scaled_mantissa.
            rewrite (Hcexp_eq _ Hmag1), (Hcexp_eq _ Hmag2).
            f_equal. f_equal.
            set (c1 := ((IZR a / IZR dp) * bpow radix2 (- target_exp))%R).
            set (c2 := (((IZR quot + / 2) * bpow radix2 shift) * bpow radix2 (- target_exp))%R).
            assert (Hc1_eq : c1 = ((IZR quot + IZR rem / (if 0 <=? shift then IZR (dp * 2 ^ shift) else IZR dp)) * / 2)%R).
            { unfold c1. rewrite Hq_decomp, Rmult_assoc, <- bpow_plus.
              replace (shift + - target_exp)%Z with (-1)%Z by (unfold shift; lia). reflexivity. }
            assert (Hc2_eq : c2 = ((IZR quot + / 2) * / 2)%R).
            { unfold c2. rewrite Rmult_assoc, <- bpow_plus.
              replace (shift + - target_exp)%Z with (-1)%Z by (unfold shift; lia). reflexivity. }
            pose proof (Z_div_mod quot 2 ltac:(lia)) as Hqmod.
            destruct (Z.div_eucl quot 2) as [q0 r0].
            destruct Hqmod as [Hq_eq Hr0].
            rewrite Hc1_eq, Hc2_eq, Hq_eq, plus_IZR, mult_IZR.
            change (IZR 2) with 2%R.
            assert (Hr0_cases : r0 = 0 \/ r0 = 1) by lia.
            destruct Hr0_cases as [Hr0_0 | Hr0_1]; subst r0.
            + apply znearest_agree_lower with q0; change (IZR 0) with 0%R; lra.
            + apply znearest_agree_upper with q0; rewrite plus_IZR; change (IZR 1) with 1%R; lra. }
        pose proof (binary_normalize_correct prec emax Hprec Hemax mode_NE m_signed (shift - 1) neg) as Hbn.
        change (@F2R radix2 {| Fnum := m_signed; Fexp := shift - 1 |}) with x_approx in Hbn.
        fold fexp in Hbn. unfold round_mode in Hbn.
        rewrite Hround_eq in Hbn.
        fold r in Hbn. fold r.
        destruct (Rlt_bool (Rabs r) (bpow radix2 emax)).
        { destruct Hbn as [HB [Hf _]]. split; assumption. }
        { (* Overflow: binary_overflow prec emax mode_NE ... is B754_infinity *)
          unfold BinarySingleNaN.is_finite.
          destruct (binary_normalize prec emax Hprec Hemax mode_NE m_signed (shift - 1) neg);
            simpl in Hbn; try discriminate; reflexivity. }
Qed.

Theorem q_to_f64_correct : forall q,
  let r := round radix2 (SpecFloat.fexp 53 1024) ZnearestE (Q2R q) in
  if Rlt_bool (Rabs r) (bpow radix2 1024)
  then B2R (q_to_f64 q) = r /\ BinarySingleNaN.is_finite (q_to_f64 q) = true
  else BinarySingleNaN.is_finite (q_to_f64 q) = false.
Proof. intros q. apply q_to_bf_correct. Qed.

Theorem q_to_f32_correct : forall q,
  let r := round radix2 (SpecFloat.fexp 24 128) ZnearestE (Q2R q) in
  if Rlt_bool (Rabs r) (bpow radix2 128)
  then B2R (q_to_f32 q) = r /\ BinarySingleNaN.is_finite (q_to_f32 q) = true
  else BinarySingleNaN.is_finite (q_to_f32 q) = false.
Proof. intros q. apply q_to_bf_correct. Qed.

(** Boldo (2013) double-rounding witness: [2^24 + 3 - 2^-30] =
    [16777219 - 1/1073741824] rounds directly to [2^24 + 2] ([16777218])
    in binary32, whereas rounding first to binary64 yields [2^24 + 3] and
    then ties-to-even to [2^24 + 4] ([16777220]). *)
Definition q_double_round_witness : Q :=
  Qmake (16777219 * 1073741824 - 1) 1073741824.

Theorem double_rounding_differs :
  bits_of_f32 (q_to_f32 q_double_round_witness) <>
  bits_of_f32 (q_to_f32_double_round_upstream q_double_round_witness).
Proof. vm_compute. discriminate. Qed.

Theorem q_cast_decision_single_no_double_round :
  q_cast_decision true 24 = 0 /\ q_cast_decision true 53 = 1 /\
  q_cast_decision true 80 = 2 /\ q_cast_decision false 32 = 3.
Proof. repeat split; reflexivity. Qed.

Definition bf_sme {prec emax : Z} (x : BinarySingleNaN.binary_float prec emax)
    : option (bool * positive * Z) :=
  match x with B754_finite s m e _ => Some (s, m, e) | _ => None end.

Lemma bf_sme_B2R : forall prec emax (x : BinarySingleNaN.binary_float prec emax) s m e,
  bf_sme x = Some (s, m, e) ->
  B2R x = @F2R radix2 {| Fnum := SpecFloat.cond_Zopp s (Zpos m); Fexp := e |}.
Proof.
  intros prec emax x s m e H. destruct x; simpl in H; try discriminate.
  inversion H; subst. reflexivity.
Qed.

