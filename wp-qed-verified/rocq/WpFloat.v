From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core IEEE754.BinarySingleNaN IEEE754.Bits.

Open Scope Z_scope.

(** ========================================================================= *)
(** Verified WP Cfloat / cfloat.mlw / MemBytes IEEE-754 Float Simplifier      *)
(**                                                                           *)
(** Formalizes IEEE-754 binary32 (prec=24, emax=128) and binary64             *)
(** (prec=53, emax=1024) semantics via Flocq 4.2.2 BinarySingleNaN and Bits,  *)
(** preserving -0.0 vs +0.0, NaN, +/-inf, subnormals, and all rounding modes. *)
(** Every computational function operates purely on bool/Z/binary_float       *)
(** (Stdlib.Reals stays strictly in Prop proofs) for clean OCaml extraction.  *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** Section 1: Formats, Precision Witnesses, and Bit-Level Conversions        *)
(** ------------------------------------------------------------------------- *)

Definition f32 : Type := BinarySingleNaN.binary_float 24 128.
Definition f64 : Type := BinarySingleNaN.binary_float 53 1024.

Lemma f32_prec_gt_0 : FLX.Prec_gt_0 24. Proof. unfold FLX.Prec_gt_0; lia. Qed.
Lemma f32_prec_lt_emax : Prec_lt_emax 24 128. Proof. unfold Prec_lt_emax; lia. Qed.
Lemma f64_prec_gt_0 : FLX.Prec_gt_0 53. Proof. unfold FLX.Prec_gt_0; lia. Qed.
Lemma f64_prec_lt_emax : Prec_lt_emax 53 1024. Proof. unfold Prec_lt_emax; lia. Qed.

(** Canonical IEEE-754 quiet NaN payloads: binary32 0x7fc00000 (2^22),
    binary64 0x7ff8000000000000 (2^51). *)
Definition f32_qnan_payload : positive := 4194304%positive.
Definition f64_qnan_payload : positive := 2251799813685248%positive.

Definition f32_canonical_nan :
  { x : Binary.binary_float 24 128 | Binary.is_nan 24 128 x = true } :=
  exist _ (Binary.B754_nan 24 128 false f32_qnan_payload eq_refl) eq_refl.

Definition f64_canonical_nan :
  { x : Binary.binary_float 53 1024 | Binary.is_nan 53 1024 x = true } :=
  exist _ (Binary.B754_nan 53 1024 false f64_qnan_payload eq_refl) eq_refl.

Definition f32_of_bits (z : Z) : f32 := Binary.B2BSN 24 128 (Bits.b32_of_bits z).
Definition bits_of_f32 (x : f32) : Z := Bits.bits_of_b32 (Binary.BSN2B 24 128 f32_canonical_nan x).
Definition f64_of_bits (z : Z) : f64 := Binary.B2BSN 53 1024 (Bits.b64_of_bits z).
Definition bits_of_f64 (x : f64) : Z := Bits.bits_of_b64 (Binary.BSN2B 53 1024 f64_canonical_nan x).

(** Primitive constants and BinarySingleNaN operations. *)
Definition f32_zero (s : bool) : f32 := B754_zero s.
Definition f32_pos_zero : f32 := f32_zero false.
Definition f32_neg_zero : f32 := f32_zero true.
Definition f32_inf (s : bool) : f32 := B754_infinity s.
Definition f32_pos_inf : f32 := f32_inf false.
Definition f32_neg_inf : f32 := f32_inf true.
Definition f32_nan : f32 := B754_nan.
Definition f32_max_fin : f32 := @B754_finite 24 128 false 16777215%positive 104 eq_refl.

Definition f64_zero (s : bool) : f64 := B754_zero s.
Definition f64_pos_zero : f64 := f64_zero false.
Definition f64_neg_zero : f64 := f64_zero true.
Definition f64_inf (s : bool) : f64 := B754_infinity s.
Definition f64_pos_inf : f64 := f64_inf false.
Definition f64_neg_inf : f64 := f64_inf true.
Definition f64_nan : f64 := B754_nan.
Definition f64_max_fin : f64 := @B754_finite 53 1024 false 9007199254740991%positive 971 eq_refl.

Definition b32_opp (x : f32) : f32 := @Bopp 24 128 x.
Definition b32_plus (m : mode) (x y : f32) : f32 := @Bplus 24 128 f32_prec_gt_0 f32_prec_lt_emax m x y.
Definition b32_minus (m : mode) (x y : f32) : f32 := @Bminus 24 128 f32_prec_gt_0 f32_prec_lt_emax m x y.
Definition b32_mult (m : mode) (x y : f32) : f32 := @Bmult 24 128 f32_prec_gt_0 f32_prec_lt_emax m x y.
Definition b32_div (m : mode) (x y : f32) : f32 := @Bdiv 24 128 f32_prec_gt_0 f32_prec_lt_emax m x y.
Definition b32_compare (x y : f32) : option comparison := @Bcompare 24 128 x y.

Definition b64_opp (x : f64) : f64 := @Bopp 53 1024 x.
Definition b64_plus (m : mode) (x y : f64) : f64 := @Bplus 53 1024 f64_prec_gt_0 f64_prec_lt_emax m x y.
Definition b64_minus (m : mode) (x y : f64) : f64 := @Bminus 53 1024 f64_prec_gt_0 f64_prec_lt_emax m x y.
Definition b64_mult (m : mode) (x y : f64) : f64 := @Bmult 53 1024 f64_prec_gt_0 f64_prec_lt_emax m x y.
Definition b64_div (m : mode) (x y : f64) : f64 := @Bdiv 53 1024 f64_prec_gt_0 f64_prec_lt_emax m x y.
Definition b64_compare (x y : f64) : option comparison := @Bcompare 53 1024 x y.

Definition f32_sign (x : f32) : bool := @Bsign 24 128 x.
Definition f64_sign (x : f64) : bool := @Bsign 53 1024 x.

Definition cfloat_of_Z_mode (m : mode) (z : Z) : f32 :=
  binary_normalize 24 128 f32_prec_gt_0 f32_prec_lt_emax m z 0 false.

Definition cfloat_f64_of_Z_mode (m : mode) (z : Z) : f64 :=
  binary_normalize 53 1024 f64_prec_gt_0 f64_prec_lt_emax m z 0 false.

Definition f32_one : f32 := cfloat_of_Z_mode mode_NE 1.
Definition f32_neg_one : f32 := b32_opp f32_one.

Theorem bits_of_f32_range : forall x : f32, 0 <= bits_of_f32 x < 2 ^ 32.
Proof.
  intro x. unfold bits_of_f32, Bits.bits_of_b32.
  change (2 ^ 32) with (2 ^ (23 + 8 + 1)).
  apply Bits.bits_of_binary_float_range; lia.
Qed.

Theorem bits_of_f64_range : forall x : f64, 0 <= bits_of_f64 x < 2 ^ 64.
Proof.
  intro x. unfold bits_of_f64, Bits.bits_of_b64.
  change (2 ^ 64) with (2 ^ (52 + 11 + 1)).
  apply Bits.bits_of_binary_float_range; lia.
Qed.

Theorem f32_of_bits_of_f32 : forall x : f32, f32_of_bits (bits_of_f32 x) = x.
Proof.
  intro x. unfold f32_of_bits, bits_of_f32, Bits.b32_of_bits, Bits.bits_of_b32.
  rewrite Bits.binary_float_of_bits_of_binary_float. apply Binary.B2BSN_BSN2B.
Qed.

Theorem f64_of_bits_of_f64 : forall x : f64, f64_of_bits (bits_of_f64 x) = x.
Proof.
  intro x. unfold f64_of_bits, bits_of_f64, Bits.b64_of_bits, Bits.bits_of_b64.
  rewrite Bits.binary_float_of_bits_of_binary_float. apply Binary.B2BSN_BSN2B.
Qed.

Lemma bsn2b_b2bsn_non_nan : forall prec emax
  (nan : { y : Binary.binary_float prec emax | Binary.is_nan prec emax y = true })
  (b : Binary.binary_float prec emax),
  Binary.is_nan prec emax b = false ->
  Binary.BSN2B prec emax nan (Binary.B2BSN prec emax b) = b.
Proof.
  intros prec emax nan b Hnan. destruct b; simpl in *; try reflexivity; discriminate.
Qed.

Theorem bits_of_f32_of_bits_non_nan : forall z : Z,
  0 <= z < 2 ^ 32 -> is_nan (f32_of_bits z) = false -> bits_of_f32 (f32_of_bits z) = z.
Proof.
  intros z Hrange Hnan. unfold bits_of_f32, f32_of_bits in *.
  assert (Hbnan : Binary.is_nan 24 128 (Bits.b32_of_bits z) = false)
    by (destruct (Bits.b32_of_bits z); simpl in *; try reflexivity; discriminate).
  rewrite bsn2b_b2bsn_non_nan by exact Hbnan.
  apply Bits.bits_of_binary_float_of_bits. exact Hrange.
Qed.

Theorem bits_of_f64_of_bits_non_nan : forall z : Z,
  0 <= z < 2 ^ 64 -> is_nan (f64_of_bits z) = false -> bits_of_f64 (f64_of_bits z) = z.
Proof.
  intros z Hrange Hnan. unfold bits_of_f64, f64_of_bits in *.
  assert (Hbnan : Binary.is_nan 53 1024 (Bits.b64_of_bits z) = false)
    by (destruct (Bits.b64_of_bits z); simpl in *; try reflexivity; discriminate).
  rewrite bsn2b_b2bsn_non_nan by exact Hbnan.
  apply Bits.bits_of_binary_float_of_bits. exact Hrange.
Qed.

Theorem bits_of_f32_special_values :
  bits_of_f32 f32_pos_zero = 0 /\
  bits_of_f32 f32_neg_zero = 2147483648 /\
  bits_of_f32 f32_pos_inf = 2139095040 /\
  bits_of_f32 f32_neg_inf = 4286578688 /\
  bits_of_f32 f32_max_fin = 2139095039 /\
  bits_of_f32 f32_nan = 2143289344.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Section 2: Classification Predicates and IEEE-754 Equality                *)
(** ------------------------------------------------------------------------- *)

Definition f32_is_finite (x : f32) : bool := @is_finite 24 128 x.
Definition f32_is_nan (x : f32) : bool := @is_nan 24 128 x.
Definition f32_is_inf (x : f32) : bool := match x with B754_infinity _ => true | _ => false end.
Definition f32_is_pos_inf (x : f32) : bool := f32_is_inf x && negb (f32_sign x).
Definition f32_is_neg_inf (x : f32) : bool := f32_is_inf x && f32_sign x.
Definition f32_is_zero (x : f32) : bool :=
  match b32_compare x f32_pos_zero with Some Eq => true | _ => false end.
Definition f32_is_pos_zero (x : f32) : bool := f32_is_zero x && negb (f32_sign x).
Definition f32_is_neg_zero (x : f32) : bool := f32_is_zero x && f32_sign x.
Definition f32_feq (x y : f32) : bool :=
  match b32_compare x y with Some Eq => true | _ => false end.

Definition f64_is_finite (x : f64) : bool := @is_finite 53 1024 x.
Definition f64_is_nan (x : f64) : bool := @is_nan 53 1024 x.
Definition f64_is_inf (x : f64) : bool := match x with B754_infinity _ => true | _ => false end.
Definition f64_is_pos_inf (x : f64) : bool := f64_is_inf x && negb (f64_sign x).
Definition f64_is_neg_inf (x : f64) : bool := f64_is_inf x && f64_sign x.
Definition f64_is_zero (x : f64) : bool :=
  match b64_compare x f64_pos_zero with Some Eq => true | _ => false end.
Definition f64_is_pos_zero (x : f64) : bool := f64_is_zero x && negb (f64_sign x).
Definition f64_is_neg_zero (x : f64) : bool := f64_is_zero x && f64_sign x.
Definition f64_feq (x y : f64) : bool :=
  match b64_compare x y with Some Eq => true | _ => false end.

Theorem f32_classify_partition : forall x : f32,
  (f32_is_finite x = true /\ f32_is_inf x = false /\ f32_is_nan x = false) \/
  (f32_is_finite x = false /\ f32_is_pos_inf x = true /\ f32_is_neg_inf x = false /\ f32_is_nan x = false) \/
  (f32_is_finite x = false /\ f32_is_pos_inf x = false /\ f32_is_neg_inf x = true /\ f32_is_nan x = false) \/
  (f32_is_finite x = false /\ f32_is_inf x = false /\ f32_is_nan x = true).
Proof.
  destruct x as [s | s | | s m e Hb].
  - left; repeat split; reflexivity.
  - destruct s; [right; right; left | right; left]; repeat split; reflexivity.
  - right; right; right; repeat split; reflexivity.
  - left; repeat split; reflexivity.
Qed.

Theorem f64_classify_partition : forall x : f64,
  (f64_is_finite x = true /\ f64_is_inf x = false /\ f64_is_nan x = false) \/
  (f64_is_finite x = false /\ f64_is_pos_inf x = true /\ f64_is_neg_inf x = false /\ f64_is_nan x = false) \/
  (f64_is_finite x = false /\ f64_is_pos_inf x = false /\ f64_is_neg_inf x = true /\ f64_is_nan x = false) \/
  (f64_is_finite x = false /\ f64_is_inf x = false /\ f64_is_nan x = true).
Proof.
  destruct x as [s | s | | s m e Hb].
  - left; repeat split; reflexivity.
  - destruct s; [right; right; left | right; left]; repeat split; reflexivity.
  - right; right; right; repeat split; reflexivity.
  - left; repeat split; reflexivity.
Qed.

Theorem f32_is_zero_spec : forall x : f32,
  f32_is_zero x = true <-> (x = f32_pos_zero \/ x = f32_neg_zero).
Proof.
  intro x. unfold f32_is_zero, b32_compare, f32_pos_zero, f32_neg_zero, f32_zero.
  destruct x as [s | s | | s m e Hb]; simpl.
  - destruct s; split; intro H; try reflexivity; [right | left]; reflexivity.
  - destruct s; split; intro H; try discriminate; destruct H; discriminate.
  - split; intro H; [discriminate | destruct H; discriminate].
  - destruct s; split; intro H; try discriminate; destruct H; discriminate.
Qed.

Theorem f64_is_zero_spec : forall x : f64,
  f64_is_zero x = true <-> (x = f64_pos_zero \/ x = f64_neg_zero).
Proof.
  intro x. unfold f64_is_zero, b64_compare, f64_pos_zero, f64_neg_zero, f64_zero.
  destruct x as [s | s | | s m e Hb]; simpl.
  - destruct s; split; intro H; try reflexivity; [right | left]; reflexivity.
  - destruct s; split; intro H; try discriminate; destruct H; discriminate.
  - split; intro H; [discriminate | destruct H; discriminate].
  - destruct s; split; intro H; try discriminate; destruct H; discriminate.
Qed.

Theorem f32_is_zero_B2R : forall x : f32,
  f32_is_zero x = true <-> (f32_is_finite x = true /\ B2R x = 0%R).
Proof.
  intro x. rewrite f32_is_zero_spec. split; [intros [-> | ->]; split; reflexivity |].
  intros [Hfin Hzero]. destruct x as [s | s | | s m e Hb]; try discriminate.
  - destruct s; [right | left]; reflexivity.
  - exfalso. simpl in Hzero. unfold F2R in Hzero. simpl in Hzero.
    pose proof (bpow_gt_0 radix2 e) as Hbpow.
    destruct s; simpl in Hzero; [assert (IZR (Z.neg m) < 0)%R | assert (0 < IZR (Z.pos m))%R];
      try (apply IZR_lt; lia); nra.
Qed.

Theorem f32_is_neg_zero_spec : forall x : f32, f32_is_neg_zero x = true <-> x = f32_neg_zero.
Proof.
  intro x. unfold f32_is_neg_zero. rewrite andb_true_iff, f32_is_zero_spec.
  split; [intros [[-> | ->] Hs]; [discriminate | reflexivity] | intros ->; split; [right |]; reflexivity].
Qed.

Theorem f32_is_pos_zero_spec : forall x : f32, f32_is_pos_zero x = true <-> x = f32_pos_zero.
Proof.
  intro x. unfold f32_is_pos_zero. rewrite andb_true_iff, f32_is_zero_spec.
  split; [intros [[-> | ->] Hs]; [reflexivity | discriminate] | intros ->; split; [left |]; reflexivity].
Qed.

Theorem f64_is_neg_zero_spec : forall x : f64, f64_is_neg_zero x = true <-> x = f64_neg_zero.
Proof.
  intro x. unfold f64_is_neg_zero. rewrite andb_true_iff, f64_is_zero_spec.
  split; [intros [[-> | ->] Hs]; [discriminate | reflexivity] | intros ->; split; [right |]; reflexivity].
Qed.

Theorem f32_feq_nan : forall x : f32, f32_feq f32_nan x = false /\ f32_feq x f32_nan = false.
Proof. intro x. split; [reflexivity | destruct x; reflexivity]. Qed.

Theorem f32_feq_zeros : f32_feq f32_pos_zero f32_neg_zero = true.
Proof. reflexivity. Qed.

Theorem f32_feq_finite_B2R : forall x y : f32,
  f32_is_finite x = true -> f32_is_finite y = true -> (f32_feq x y = true <-> B2R x = B2R y).
Proof.
  intros x y Hx Hy. unfold f32_feq, b32_compare.
  rewrite Bcompare_correct by assumption.
  destruct (Rcompare_spec (B2R x) (B2R y)); split; intro Heq; try reflexivity; try discriminate; lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 3: Sign-Preserving Constant Folding & Upstream -0.0 Collapse      *)
(** ------------------------------------------------------------------------- *)

Definition cfloat_f32_neg (x : f32) : f32 := b32_opp x.
Definition cfloat_f32_add (x y : f32) : f32 := b32_plus mode_NE x y.
Definition cfloat_f32_sub (x y : f32) : f32 := b32_minus mode_NE x y.
Definition cfloat_f32_mul (x y : f32) : f32 := b32_mult mode_NE x y.
Definition cfloat_f32_div (x y : f32) : f32 := b32_div mode_NE x y.

Definition cfloat_f64_neg (x : f64) : f64 := b64_opp x.
Definition cfloat_f64_add (x y : f64) : f64 := b64_plus mode_NE x y.
Definition cfloat_f64_sub (x y : f64) : f64 := b64_minus mode_NE x y.
Definition cfloat_f64_mul (x y : f64) : f64 := b64_mult mode_NE x y.
Definition cfloat_f64_div (x y : f64) : f64 := b64_div mode_NE x y.

(** Faithful model of Frama-C Cfloat.ml:134,330,400-408: collapses -0.0 to
    +0.0 when representing float constants via Qed real literal Q.zero. *)
Definition cfloat_f32_fold_upstream (x : f32) : f32 :=
  if f32_is_neg_zero x then f32_pos_zero else x.

Theorem cfloat_f32_neg_pos_zero : cfloat_f32_neg f32_pos_zero = f32_neg_zero.
Proof. reflexivity. Qed.

Theorem cfloat_f32_neg_neg_zero : cfloat_f32_neg f32_neg_zero = f32_pos_zero.
Proof. reflexivity. Qed.

Theorem cfloat_f32_neg_involutive : forall x : f32, cfloat_f32_neg (cfloat_f32_neg x) = x.
Proof.
  intro x. unfold cfloat_f32_neg, b32_opp.
  destruct x as [s | s | | s m e Hb]; simpl; try rewrite negb_involutive; reflexivity.
Qed.

Theorem cfloat_f32_neg_B2R : forall x : f32, B2R (cfloat_f32_neg x) = (- B2R x)%R.
Proof. intro x. apply B2R_Bopp. Qed.

Theorem cfloat_f32_mul_neg_one_pos_zero : cfloat_f32_mul f32_neg_one f32_pos_zero = f32_neg_zero.
Proof. vm_compute. reflexivity. Qed.

Theorem cfloat_f32_div_one_neg_zero : cfloat_f32_div f32_one f32_neg_zero = f32_neg_inf.
Proof. vm_compute. reflexivity. Qed.

Theorem cfloat_f32_div_one_neg_zero_upstream :
  cfloat_f32_div f32_one (cfloat_f32_fold_upstream f32_neg_zero) = f32_pos_inf.
Proof. vm_compute. reflexivity. Qed.

Theorem cfloat_f32_fold_upstream_disagrees_div :
  cfloat_f32_div f32_one (cfloat_f32_fold_upstream f32_neg_zero) <>
  cfloat_f32_div f32_one f32_neg_zero.
Proof.
  rewrite cfloat_f32_div_one_neg_zero_upstream, cfloat_f32_div_one_neg_zero. discriminate.
Qed.

Theorem cfloat_f32_nan_propagates : forall x : f32,
  f32_is_nan (cfloat_f32_add f32_nan x) = true /\ f32_is_nan (cfloat_f32_add x f32_nan) = true /\
  f32_is_nan (cfloat_f32_sub f32_nan x) = true /\ f32_is_nan (cfloat_f32_sub x f32_nan) = true /\
  f32_is_nan (cfloat_f32_mul f32_nan x) = true /\ f32_is_nan (cfloat_f32_mul x f32_nan) = true /\
  f32_is_nan (cfloat_f32_div f32_nan x) = true /\ f32_is_nan (cfloat_f32_div x f32_nan) = true.
Proof. intro x; repeat split; destruct x; reflexivity. Qed.

Theorem cfloat_f32_add_correct : forall x y : f32,
  f32_is_finite x = true -> f32_is_finite y = true ->
  (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x + B2R y)) < bpow radix2 128)%R ->
  f32_is_finite (cfloat_f32_add x y) = true /\
  B2R (cfloat_f32_add x y) = round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x + B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bplus_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax mode_NE x y Hx Hy) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; split; assumption.
Qed.

Theorem cfloat_f32_sub_correct : forall x y : f32,
  f32_is_finite x = true -> f32_is_finite y = true ->
  (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x - B2R y)) < bpow radix2 128)%R ->
  f32_is_finite (cfloat_f32_sub x y) = true /\
  B2R (cfloat_f32_sub x y) = round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x - B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bminus_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax mode_NE x y Hx Hy) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; split; assumption.
Qed.

Theorem cfloat_f32_mul_correct : forall x y : f32,
  f32_is_finite x = true -> f32_is_finite y = true ->
  (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x * B2R y)) < bpow radix2 128)%R ->
  f32_is_finite (cfloat_f32_mul x y) = true /\
  B2R (cfloat_f32_mul x y) = round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x * B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bmult_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax mode_NE x y) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; unfold f32_is_finite in *; rewrite Hx, Hy in Hfin; split; assumption.
Qed.

Theorem cfloat_f32_div_correct : forall x y : f32,
  f32_is_finite x = true -> B2R y <> 0%R ->
  (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x / B2R y)) < bpow radix2 128)%R ->
  f32_is_finite (cfloat_f32_div x y) = true /\
  B2R (cfloat_f32_div x y) = round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R x / B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bdiv_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax mode_NE x y Hy) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; unfold f32_is_finite in *; rewrite Hx in Hfin; split; assumption.
Qed.

Theorem cfloat_f64_add_correct : forall x y : f64,
  f64_is_finite x = true -> f64_is_finite y = true ->
  (Rabs (round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R x + B2R y)) < bpow radix2 1024)%R ->
  f64_is_finite (cfloat_f64_add x y) = true /\
  B2R (cfloat_f64_add x y) = round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R x + B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bplus_correct 53 1024 f64_prec_gt_0 f64_prec_lt_emax mode_NE x y Hx Hy) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; split; assumption.
Qed.

Theorem cfloat_f64_mul_correct : forall x y : f64,
  f64_is_finite x = true -> f64_is_finite y = true ->
  (Rabs (round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R x * B2R y)) < bpow radix2 1024)%R ->
  f64_is_finite (cfloat_f64_mul x y) = true /\
  B2R (cfloat_f64_mul x y) = round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R x * B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bmult_correct 53 1024 f64_prec_gt_0 f64_prec_lt_emax mode_NE x y) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; unfold f64_is_finite in *; rewrite Hx, Hy in Hfin; split; assumption.
Qed.

Theorem cfloat_f64_div_correct : forall x y : f64,
  f64_is_finite x = true -> B2R y <> 0%R ->
  (Rabs (round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R x / B2R y)) < bpow radix2 1024)%R ->
  f64_is_finite (cfloat_f64_div x y) = true /\
  B2R (cfloat_f64_div x y) = round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R x / B2R y).
Proof.
  intros x y Hx Hy Hlt.
  pose proof (@Bdiv_correct 53 1024 f64_prec_gt_0 f64_prec_lt_emax mode_NE x y Hy) as Hc.
  unfold round_mode in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]]; unfold f64_is_finite in *; rewrite Hx in Hfin; split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 4: Guarded round(of_f32 b) Rewrite & Upstream Unconditional Bug   *)
(** ------------------------------------------------------------------------- *)

(** Fixed WP Cfloat.round rewrite: rejects NaN and +/-inf (None), canonicalizes
    -0.0 to +0.0, and returns Some b on every other finite float. *)
Definition cfloat_round_of_real_f32 (b : f32) : option f32 :=
  if f32_is_finite b then Some (if f32_is_neg_zero b then f32_pos_zero else b) else None.

Definition cfloat_round_of_real_f64 (b : f64) : option f64 :=
  if f64_is_finite b then Some (if f64_is_neg_zero b then f64_pos_zero else b) else None.

(** Faithful model of Frama-C Cfloat.ml:388-396: unconditionally rewrites
    to_f32(of_f32 b) -> b for all b, including NaN, +/-inf, and -0.0. *)
Definition cfloat_round_of_real_f32_upstream (b : f32) : f32 := b.
Definition cfloat_round_of_real_f64_upstream (b : f64) : f64 := b.

Theorem cfloat_round_of_real_f32_rejects_special :
  cfloat_round_of_real_f32 f32_nan = None /\
  cfloat_round_of_real_f32 f32_pos_inf = None /\
  cfloat_round_of_real_f32 f32_neg_inf = None.
Proof. repeat split; reflexivity. Qed.

Theorem cfloat_round_of_real_f32_neg_zero :
  cfloat_round_of_real_f32 f32_neg_zero = Some f32_pos_zero.
Proof. reflexivity. Qed.

Theorem cfloat_round_of_real_f32_exact_id : forall b : f32,
  f32_is_finite b = true -> f32_is_neg_zero b = false -> cfloat_round_of_real_f32 b = Some b.
Proof. intros b Hfin Hnz. unfold cfloat_round_of_real_f32; rewrite Hfin, Hnz; reflexivity. Qed.

Theorem cfloat_round_of_real_f32_sound : forall b res : f32,
  cfloat_round_of_real_f32 b = Some res ->
  f32_is_finite b = true /\ f32_is_finite res = true /\ B2R res = B2R b /\
  B2R res = round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R b) /\
  f32_feq res b = true /\ f32_is_neg_zero res = false.
Proof.
  intros b res H. unfold cfloat_round_of_real_f32 in H.
  destruct (f32_is_finite b) eqn:Hfin; [| discriminate]. injection H as <-.
  assert (Hround : round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R b) = B2R b)
    by (apply round_generic; [apply valid_rnd_N | apply generic_format_B2R]).
  destruct (f32_is_neg_zero b) eqn:Hnz.
  - apply f32_is_neg_zero_spec in Hnz. subst b.
    repeat split; try reflexivity; rewrite Hround; reflexivity.
  - repeat split; try assumption; try reflexivity.
    + rewrite Hround. reflexivity.
    + apply f32_feq_finite_B2R; [exact Hfin | exact Hfin | reflexivity].
Qed.

Theorem cfloat_round_of_real_f64_sound : forall b res : f64,
  cfloat_round_of_real_f64 b = Some res ->
  f64_is_finite b = true /\ f64_is_finite res = true /\ B2R res = B2R b /\
  B2R res = round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R b) /\
  f64_is_neg_zero res = false.
Proof.
  intros b res H. unfold cfloat_round_of_real_f64 in H.
  destruct (f64_is_finite b) eqn:Hfin; [| discriminate]. injection H as <-.
  assert (Hround : round radix2 (SpecFloat.fexp 53 1024) ZnearestE (B2R b) = B2R b)
    by (apply round_generic; [apply valid_rnd_N | apply generic_format_B2R]).
  destruct (f64_is_neg_zero b) eqn:Hnz.
  - apply f64_is_neg_zero_spec in Hnz. subst b.
    repeat split; try reflexivity; rewrite Hround; reflexivity.
  - repeat split; try assumption; try reflexivity; rewrite Hround; reflexivity.
Qed.

Theorem cfloat_round_of_real_f32_upstream_unsound :
  f32_is_nan (cfloat_round_of_real_f32_upstream f32_nan) = true /\
  f32_is_inf (cfloat_round_of_real_f32_upstream f32_pos_inf) = true /\
  cfloat_round_of_real_f32_upstream f32_neg_zero = f32_neg_zero /\
  cfloat_round_of_real_f32 f32_neg_zero = Some f32_pos_zero.
Proof. repeat split; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Section 5: Exact RNE Overflow Threshold & Directed Rounding Clamping      *)
(** ------------------------------------------------------------------------- *)

Definition f32_max_real_num : Z := (2 ^ 24 - 1) * 2 ^ 104.
Definition f32_rne_overflow_num : Z := (2 ^ 25 - 1) * 2 ^ 103.
Definition f32_rne_gap_witness : Z := f32_max_real_num + 2 ^ 102.

Definition cfloat_rne_overflows_Z (z : Z) : bool := f32_rne_overflow_num <=? Z.abs z.

(** Faithful model of Frama-C cfloat.mlw:61: treats |z| > F32.max_real as RNE
    overflow, missing the half-ULP gap [F32.max_real, F32.max_real + 2^103). *)
Definition cfloat_mlw_overflow_upstream (z : Z) : bool := f32_max_real_num <? Z.abs z.

(** Faithful model of Frama-C cfloat.mlw:76-80: overflows |z| > F32.max_real
    to +/-inf under RTZ instead of clamping to +/-F32.max_real. *)
Definition cfloat_mlw_rtz_upstream (z : Z) : f32 :=
  if f32_max_real_num <? z then f32_pos_inf
  else if z <? - f32_max_real_num then f32_neg_inf
  else cfloat_of_Z_mode mode_ZR z.

Theorem f32_threshold_constants :
  f32_max_real_num = 340282346638528859811704183484516925440 /\
  f32_rne_overflow_num = 340282356779733661637539395458142568448 /\
  f32_max_real_num < f32_rne_gap_witness /\ f32_rne_gap_witness < f32_rne_overflow_num.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma B2R_f32_max_fin : B2R f32_max_fin = IZR f32_max_real_num.
Proof. unfold f32_max_fin, f32_max_real_num; simpl; unfold F2R; simpl; rewrite <- mult_IZR; f_equal. Qed.

Theorem cfloat_of_Z_mode_correct : forall (m : mode) (z : Z),
  let r := IZR z in
  let y := round radix2 (SpecFloat.fexp 24 128) (round_mode m) r in
  let res := cfloat_of_Z_mode m z in
  if Rlt_bool (Rabs y) (bpow radix2 128) then B2R res = y /\ f32_is_finite res = true
  else B2SF res = binary_overflow 24 128 m (Rlt_bool r 0).
Proof.
  intros m z.
  pose proof (@binary_normalize_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax m z 0 false) as Hc.
  cbv zeta in Hc.
  assert (HF : @F2R radix2 {| Fnum := z; Fexp := 0 |} = IZR z) by (unfold F2R; simpl; ring).
  rewrite HF in Hc; unfold cfloat_of_Z_mode, f32_is_finite.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode m) (IZR z)))
                     (bpow radix2 128)); [destruct Hc as [H1 [H2 _]]; split; assumption | exact Hc].
Qed.

Theorem cfloat_of_Z_rne_gap_finite : cfloat_of_Z_mode mode_NE f32_rne_gap_witness = f32_max_fin.
Proof. apply B2SF_inj; vm_compute; reflexivity. Qed.

Theorem cfloat_of_Z_rne_just_below_threshold_finite :
  cfloat_of_Z_mode mode_NE (f32_rne_overflow_num - 1) = f32_max_fin.
Proof. apply B2SF_inj; vm_compute; reflexivity. Qed.

Theorem cfloat_of_Z_rne_threshold_inf : cfloat_of_Z_mode mode_NE f32_rne_overflow_num = f32_pos_inf.
Proof. vm_compute; reflexivity. Qed.

Lemma round_NE_Rabs : forall x : R,
  Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE x) =
  round radix2 (SpecFloat.fexp 24 128) ZnearestE (Rabs x).
Proof.
  intro x. destruct (Rle_or_lt 0 x) as [Hpos | Hneg].
  - rewrite (Rabs_pos_eq x) by exact Hpos; rewrite Rabs_pos_eq; [reflexivity |].
    rewrite <- (round_0 radix2 (SpecFloat.fexp 24 128) ZnearestE).
    apply round_le; [apply FLT.FLT_exp_valid, f32_prec_gt_0 | apply valid_rnd_N | exact Hpos].
  - rewrite (Rabs_left x) by exact Hneg; rewrite <- (Ropp_involutive x) at 1.
    rewrite round_NE_opp, Rabs_Ropp, Rabs_pos_eq; [reflexivity |].
    rewrite <- (round_0 radix2 (SpecFloat.fexp 24 128) ZnearestE).
    apply round_le; [apply FLT.FLT_exp_valid, f32_prec_gt_0 | apply valid_rnd_N | lra].
Qed.

Lemma round_NE_below_threshold_lt :
  (round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR (f32_rne_overflow_num - 1)) < bpow radix2 128)%R.
Proof.
  pose proof (cfloat_of_Z_mode_correct mode_NE (f32_rne_overflow_num - 1)) as Hc.
  rewrite cfloat_of_Z_rne_just_below_threshold_finite in Hc; unfold round_mode in Hc.
  destruct (Rlt_bool_spec
    (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR (f32_rne_overflow_num - 1))))
    (bpow radix2 128)) as [Hlt | Hge].
  - rewrite round_NE_Rabs, <- abs_IZR in Hlt.
    replace (Z.abs (f32_rne_overflow_num - 1)) with (f32_rne_overflow_num - 1) in Hlt
      by (vm_compute; reflexivity); exact Hlt.
  - exfalso; simpl in Hc; destruct (Rlt_bool (IZR (f32_rne_overflow_num - 1)) 0); discriminate.
Qed.

Lemma round_NE_at_threshold_ge :
  (bpow radix2 128 <= round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR f32_rne_overflow_num))%R.
Proof.
  pose proof (cfloat_of_Z_mode_correct mode_NE f32_rne_overflow_num) as Hc.
  rewrite cfloat_of_Z_rne_threshold_inf in Hc; unfold round_mode in Hc.
  destruct (Rlt_bool_spec
    (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR f32_rne_overflow_num)))
    (bpow radix2 128)) as [Hlt | Hge].
  - destruct Hc as [_ Hfin]; discriminate.
  - rewrite round_NE_Rabs, <- abs_IZR in Hge.
    replace (Z.abs f32_rne_overflow_num) with f32_rne_overflow_num in Hge
      by (vm_compute; reflexivity); exact Hge.
Qed.

Theorem cfloat_of_Z_rne_overflow_iff : forall z : Z,
  f32_is_inf (cfloat_of_Z_mode mode_NE z) = true <-> f32_rne_overflow_num <= Z.abs z.
Proof.
  intro z. pose proof (cfloat_of_Z_mode_correct mode_NE z) as Hc; unfold round_mode in Hc.
  destruct (Rlt_bool_spec
    (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR z))) (bpow radix2 128)) as [Hlt | Hge].
  - destruct Hc as [_ Hfin]; split; intro H.
    + destruct (cfloat_of_Z_mode mode_NE z); simpl in *; discriminate.
    + exfalso; rewrite round_NE_Rabs, <- abs_IZR in Hlt.
      assert (Hle : (round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR f32_rne_overflow_num) <=
                     round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR (Z.abs z)))%R)
        by (apply round_le; [apply FLT.FLT_exp_valid, f32_prec_gt_0 | apply valid_rnd_N | apply IZR_le; exact H]).
      pose proof round_NE_at_threshold_ge; lra.
  - split; intro H.
    + destruct (Z_le_gt_dec f32_rne_overflow_num (Z.abs z)) as [Hok | Hbad]; [exact Hok |].
      exfalso; rewrite round_NE_Rabs, <- abs_IZR in Hge.
      assert (Hle : (round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR (Z.abs z)) <=
                     round radix2 (SpecFloat.fexp 24 128) ZnearestE (IZR (f32_rne_overflow_num - 1)))%R)
        by (apply round_le; [apply FLT.FLT_exp_valid, f32_prec_gt_0 | apply valid_rnd_N | apply IZR_le; lia]).
      pose proof round_NE_below_threshold_lt; lra.
    + simpl in Hc; destruct (cfloat_of_Z_mode mode_NE z);
        destruct (Rlt_bool (IZR z) 0); simpl in *; try reflexivity; discriminate.
Qed.

Theorem cfloat_of_Z_rtz_always_finite : forall z : Z,
  f32_is_finite (cfloat_of_Z_mode mode_ZR z) = true.
Proof.
  intro z. pose proof (cfloat_of_Z_mode_correct mode_ZR z) as Hc; cbv zeta in Hc.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_ZR) (IZR z)))
                     (bpow radix2 128)).
  - exact (proj2 Hc).
  - destruct (cfloat_of_Z_mode mode_ZR z); simpl in *; try reflexivity;
      destruct (Rlt_bool (IZR z) 0); discriminate.
Qed.

Theorem cfloat_of_Z_rtz_2p128 : cfloat_of_Z_mode mode_ZR (2 ^ 128) = f32_max_fin.
Proof. apply B2SF_inj; vm_compute; reflexivity. Qed.

Theorem cfloat_of_Z_rtn_2p128 : cfloat_of_Z_mode mode_DN (2 ^ 128) = f32_max_fin.
Proof. apply B2SF_inj; vm_compute; reflexivity. Qed.

Theorem cfloat_of_Z_rtp_neg_2p128 : cfloat_of_Z_mode mode_UP (- (2 ^ 128)) = cfloat_f32_neg f32_max_fin.
Proof. apply B2SF_inj; vm_compute; reflexivity. Qed.

Theorem cfloat_mlw_overflow_upstream_wrong_on_gap :
  cfloat_mlw_overflow_upstream f32_rne_gap_witness = true /\
  cfloat_rne_overflows_Z f32_rne_gap_witness = false /\
  f32_is_finite (cfloat_of_Z_mode mode_NE f32_rne_gap_witness) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem cfloat_mlw_rtz_upstream_wrong_on_2p128 :
  cfloat_mlw_rtz_upstream (2 ^ 128) = f32_pos_inf /\
  cfloat_of_Z_mode mode_ZR (2 ^ 128) = f32_max_fin /\
  cfloat_mlw_rtz_upstream (2 ^ 128) <> cfloat_of_Z_mode mode_ZR (2 ^ 128).
Proof.
  split; [vm_compute; reflexivity |].
  split; [exact cfloat_of_Z_rtz_2p128 |].
  rewrite cfloat_of_Z_rtz_2p128; vm_compute; discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 6: Sound option fsign vs Upstream Total 2-Constructor Sign        *)
(** ------------------------------------------------------------------------- *)

Inductive fsign : Type := FPos : fsign | FNeg : fsign.

Definition cfloat_sign_f32 (x : f32) : option fsign :=
  if f32_is_nan x then None else if f32_sign x then Some FNeg else Some FPos.

Definition cfloat_sign_f64 (x : f64) : option fsign :=
  if f64_is_nan x then None else if f64_sign x then Some FNeg else Some FPos.

(** Faithful model of cfloat.mlw total 2-constructor sign_f32: returns FPos
    or FNeg even on NaN, contradicting ~is_positive(NaN) /\ ~is_negative(NaN). *)
Definition cfloat_sign_f32_upstream (x : f32) : fsign := if f32_sign x then FNeg else FPos.

Theorem cfloat_sign_f32_none_iff : forall x : f32, cfloat_sign_f32 x = None <-> f32_is_nan x = true.
Proof.
  intro x; unfold cfloat_sign_f32; destruct (f32_is_nan x);
    [split; intro; reflexivity | destruct (f32_sign x); split; intro H; discriminate].
Qed.

Theorem cfloat_sign_f64_none_iff : forall x : f64, cfloat_sign_f64 x = None <-> f64_is_nan x = true.
Proof.
  intro x; unfold cfloat_sign_f64; destruct (f64_is_nan x);
    [split; intro; reflexivity | destruct (f64_sign x); split; intro H; discriminate].
Qed.

Theorem cfloat_sign_f32_special_values :
  cfloat_sign_f32 f32_pos_zero = Some FPos /\ cfloat_sign_f32 f32_neg_zero = Some FNeg /\
  cfloat_sign_f32 f32_pos_inf = Some FPos /\ cfloat_sign_f32 f32_neg_inf = Some FNeg /\
  cfloat_sign_f32 f32_nan = None.
Proof. repeat split; reflexivity. Qed.

Theorem cfloat_sign_f32_neg_flips : forall x : f32,
  f32_is_nan x = false ->
  cfloat_sign_f32 (cfloat_f32_neg x) =
  match cfloat_sign_f32 x with Some FPos => Some FNeg | Some FNeg => Some FPos | None => None end.
Proof.
  intros x Hnan; destruct x as [s | s | | s m e Hb]; simpl in *; try discriminate; destruct s; reflexivity.
Qed.

Theorem cfloat_sign_f32_finite_B2R : forall x : f32,
  f32_is_finite x = true ->
  (cfloat_sign_f32 x = Some FPos -> (0 <= B2R x)%R) /\
  (cfloat_sign_f32 x = Some FNeg -> (B2R x <= 0)%R).
Proof.
  intros x Hfin; destruct x as [s | s | | s m e Hb]; try discriminate.
  - destruct s; split; intro H; try discriminate; simpl; lra.
  - destruct s; split; intro H; try discriminate; simpl; unfold F2R; simpl;
      pose proof (bpow_gt_0 radix2 e) as Hbpow;
      [assert (IZR (Z.neg m) < 0)%R | assert (0 < IZR (Z.pos m))%R]; try (apply IZR_lt; lia); nra.
Qed.

Theorem cfloat_sign_f32_upstream_nan_contradiction :
  forall sign_fn : f32 -> fsign,
  (forall x, sign_fn x = FPos -> f32_is_nan x = false) ->
  (forall x, sign_fn x = FNeg -> f32_is_nan x = false) -> False.
Proof.
  intros sign_fn Hpos Hneg; destruct (sign_fn f32_nan) eqn:Hs;
    [specialize (Hpos f32_nan Hs) | specialize (Hneg f32_nan Hs)]; discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 7: Sound C99 Boolean Conversion on Floats                         *)
(** ------------------------------------------------------------------------- *)

(** C99 6.3.1.2: (_Bool)x is false iff x == 0 (+0.0 or -0.0), and true for
    every nonzero finite float, +/-inf, and NaN. *)
Definition cfloat_f32_to_bool (x : f32) : bool := negb (f32_is_zero x).
Definition cfloat_f64_to_bool (x : f64) : bool := negb (f64_is_zero x).
Definition cfloat_f32_to_bool_struct_upstream (x : f32) : bool := negb (f32_is_pos_zero x).

Theorem cfloat_f32_to_bool_spec : forall x : f32, cfloat_f32_to_bool x = negb (f32_is_zero x).
Proof. reflexivity. Qed.

Theorem cfloat_f32_to_bool_false_iff : forall x : f32,
  cfloat_f32_to_bool x = false <-> (x = f32_pos_zero \/ x = f32_neg_zero).
Proof. intro x; unfold cfloat_f32_to_bool; rewrite negb_false_iff; apply f32_is_zero_spec. Qed.

Theorem cfloat_f32_to_bool_special_values :
  cfloat_f32_to_bool f32_pos_zero = false /\ cfloat_f32_to_bool f32_neg_zero = false /\
  cfloat_f32_to_bool f32_nan = true /\ cfloat_f32_to_bool f32_pos_inf = true /\
  cfloat_f32_to_bool f32_neg_inf = true.
Proof. repeat split; reflexivity. Qed.

Theorem cfloat_f32_to_bool_finite_nonzero : forall x : f32,
  f32_is_finite x = true -> B2R x <> 0%R -> cfloat_f32_to_bool x = true.
Proof.
  intros x Hfin Hnz; unfold cfloat_f32_to_bool; destruct (f32_is_zero x) eqn:Hz; [| reflexivity].
  apply f32_is_zero_B2R in Hz; destruct Hz as [_ H0]; contradiction.
Qed.

Theorem cfloat_f32_to_bool_struct_upstream_wrong_neg_zero :
  cfloat_f32_to_bool_struct_upstream f32_neg_zero = true /\ cfloat_f32_to_bool f32_neg_zero = false.
Proof. split; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** Section 8: Single-Rounding Casts (f64 <-> f32, Z -> f32) vs Double Round  *)
(** ------------------------------------------------------------------------- *)

Definition cfloat_f64_to_f32_mode (m : mode) (x : f64) : f32 :=
  match x with
  | B754_nan => f32_nan
  | B754_infinity s => f32_inf s
  | B754_zero s => f32_zero s
  | B754_finite s mant exp _ =>
      binary_normalize 24 128 f32_prec_gt_0 f32_prec_lt_emax m
        (Zaux.cond_Zopp s (Z.pos mant)) exp s
  end.

Definition cfloat_f32_to_f64_mode (m : mode) (x : f32) : f64 :=
  match x with
  | B754_nan => f64_nan
  | B754_infinity s => f64_inf s
  | B754_zero s => f64_zero s
  | B754_finite s mant exp _ =>
      binary_normalize 53 1024 f64_prec_gt_0 f64_prec_lt_emax m
        (Zaux.cond_Zopp s (Z.pos mant)) exp s
  end.

Definition cfloat_f64_to_f32 (x : f64) : f32 := cfloat_f64_to_f32_mode mode_NE x.
Definition cfloat_f32_to_f64 (x : f32) : f64 := cfloat_f32_to_f64_mode mode_NE x.
Definition cfloat_z_to_f32_single (z : Z) : f32 := cfloat_of_Z_mode mode_NE z.
Definition cfloat_z_to_f64 (z : Z) : f64 := cfloat_f64_of_Z_mode mode_NE z.
Definition cfloat_z_to_f32_double_upstream (z : Z) : f32 := cfloat_f64_to_f32 (cfloat_z_to_f64 z).
Definition f32_double_rounding_witness : Z := 2 ^ 54 + 2 ^ 30 + 1.

Lemma fexp_f64_le_f32 : forall k : Z, SpecFloat.fexp 53 1024 k <= SpecFloat.fexp 24 128 k.
Proof. intro k; unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin; lia. Qed.

Theorem cfloat_f32_to_f64_exact : forall (m : mode) (x : f32),
  f32_is_finite x = true ->
  f64_is_finite (cfloat_f32_to_f64_mode m x) = true /\
  B2R (cfloat_f32_to_f64_mode m x) = B2R x /\
  f64_sign (cfloat_f32_to_f64_mode m x) = f32_sign x.
Proof.
  intros m x Hfin; destruct x as [s | s | | s mant exp Hb]; try discriminate;
    [repeat split; reflexivity |].
  unfold cfloat_f32_to_f64_mode.
  pose proof (@binary_normalize_correct 53 1024 f64_prec_gt_0 f64_prec_lt_emax
    m (Zaux.cond_Zopp s (Z.pos mant)) exp s) as Hc; cbv zeta in Hc.
  set (r := @F2R radix2 {| Fnum := Zaux.cond_Zopp s (Z.pos mant); Fexp := exp |}) in *.
  assert (Hr_eq : r = B2R (B754_finite s mant exp Hb)) by reflexivity.
  assert (Hgen64 : generic_format radix2 (SpecFloat.fexp 53 1024) r)
    by (eapply generic_inclusion_mag; [intro; apply fexp_f64_le_f32 | rewrite Hr_eq; apply generic_format_B2R]).
  assert (Hround : round radix2 (SpecFloat.fexp 53 1024) (round_mode m) r = r)
    by (apply round_generic; [apply valid_rnd_round_mode | exact Hgen64]).
  assert (Hlt : (Rabs r < bpow radix2 1024)%R)
    by (rewrite Hr_eq; eapply Rlt_trans; [apply abs_B2R_lt_emax | apply bpow_lt; lia]).
  rewrite Hround in Hc; rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin64 Hsign64]]; repeat split; try assumption.
  unfold f64_sign, f32_sign; rewrite Hsign64; simpl; unfold r, F2R; simpl.
  pose proof (bpow_gt_0 radix2 exp) as Hbpow.
  destruct s; simpl; [rewrite Rcompare_Lt | rewrite Rcompare_Gt]; try reflexivity;
    [assert (IZR (Z.neg mant) < 0)%R | assert (0 < IZR (Z.pos mant))%R]; try (apply IZR_lt; lia); nra.
Qed.

Theorem cfloat_f64_to_f32_correct : forall (m : mode) (x : f64),
  f64_is_finite x = true ->
  (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode m) (B2R x)) < bpow radix2 128)%R ->
  f32_is_finite (cfloat_f64_to_f32_mode m x) = true /\
  B2R (cfloat_f64_to_f32_mode m x) = round radix2 (SpecFloat.fexp 24 128) (round_mode m) (B2R x).
Proof.
  intros m x Hfin Hlt; destruct x as [s | s | | s mant exp Hb]; try discriminate.
  - simpl in *; rewrite round_0; [split; reflexivity | apply valid_rnd_round_mode].
  - unfold cfloat_f64_to_f32_mode.
    pose proof (@binary_normalize_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax
      m (Zaux.cond_Zopp s (Z.pos mant)) exp s) as Hc; cbv zeta in Hc.
    change (@F2R radix2 {| Fnum := Zaux.cond_Zopp s (Z.pos mant); Fexp := exp |})
      with (B2R (B754_finite s mant exp Hb)) in Hc.
    rewrite Rlt_bool_true in Hc by exact Hlt; destruct Hc as [Hbr [Hfin32 _]]; split; assumption.
Qed.

Theorem cfloat_f64_to_f32_f32_to_f64_id : forall x : f32,
  cfloat_f64_to_f32 (cfloat_f32_to_f64 x) = x.
Proof.
  intro x; unfold cfloat_f64_to_f32, cfloat_f32_to_f64.
  destruct x as [s | s | | s mant exp Hb]; try reflexivity.
  pose proof (cfloat_f32_to_f64_exact mode_NE (B754_finite s mant exp Hb) eq_refl)
    as [Hfin64 [Hbr64 Hsign64]].
  set (y := cfloat_f32_to_f64_mode mode_NE (B754_finite s mant exp Hb)) in *.
  assert (Hround : round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE) (B2R y) = B2R y)
    by (apply round_generic; [apply valid_rnd_round_mode | rewrite Hbr64; apply generic_format_B2R]).
  assert (Hlt : (Rabs (round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE) (B2R y)) < bpow radix2 128)%R)
    by (rewrite Hround, Hbr64; apply abs_B2R_lt_emax).
  pose proof (cfloat_f64_to_f32_correct mode_NE y Hfin64 Hlt) as [Hfin32 Hbr32].
  rewrite Hround, Hbr64 in Hbr32.
  apply B2R_inj; [| reflexivity | exact Hbr32].
  destruct (cfloat_f64_to_f32_mode mode_NE y) eqn:Hz; try discriminate; try reflexivity.
  exfalso; simpl in Hbr32; unfold F2R in Hbr32; simpl in Hbr32.
  pose proof (bpow_gt_0 radix2 exp) as Hbpow.
  destruct s; simpl in Hbr32; [assert (IZR (Z.neg mant) < 0)%R | assert (0 < IZR (Z.pos mant))%R];
    try (apply IZR_lt; lia); nra.
Qed.

Theorem cfloat_z_to_f32_double_rounding_disagrees :
  bits_of_f32 (cfloat_z_to_f32_single f32_double_rounding_witness) = 1518338049 /\
  bits_of_f32 (cfloat_z_to_f32_double_upstream f32_double_rounding_witness) = 1518338048 /\
  cfloat_z_to_f32_single f32_double_rounding_witness <>
  cfloat_z_to_f32_double_upstream f32_double_rounding_witness.
Proof.
  repeat split; try (vm_compute; reflexivity).
  intro H.
  assert (Hbits : bits_of_f32 (cfloat_z_to_f32_single f32_double_rounding_witness) =
                  bits_of_f32 (cfloat_z_to_f32_double_upstream f32_double_rounding_witness))
    by (f_equal; exact H).
  vm_compute in Hbits; discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** Section 9: Sound MemBytes Guarded Float Codec (0 <= i < 2^32)             *)
(** ------------------------------------------------------------------------- *)

Definition membytes_f32_of_int (i : Z) : option f32 :=
  if (0 <=? i) && (i <? 2 ^ 32) then Some (f32_of_bits i) else None.
Definition membytes_int_of_f32 (x : f32) : Z := bits_of_f32 x.

Definition membytes_f64_of_int (i : Z) : option f64 :=
  if (0 <=? i) && (i <? 2 ^ 64) then Some (f64_of_bits i) else None.
Definition membytes_int_of_f64 (x : f64) : Z := bits_of_f64 x.

(** Faithful model of Frama-C MemBytes.ml unconditional float codec: decodes
    arbitrary integers without checking 0 <= i < 2^32, contradicting the
    joint axioms encode(decode(i)) = i and 0 <= encode(x) < 2^32. *)
Definition membytes_codec_upstream (i : Z) : f32 := f32_of_bits i.

Theorem membytes_int_of_f32_range : forall x : f32, 0 <= membytes_int_of_f32 x < 2 ^ 32.
Proof. exact bits_of_f32_range. Qed.

Theorem membytes_int_of_f64_range : forall x : f64, 0 <= membytes_int_of_f64 x < 2 ^ 64.
Proof. exact bits_of_f64_range. Qed.

Theorem membytes_f32_roundtrip_float : forall x : f32,
  membytes_f32_of_int (membytes_int_of_f32 x) = Some x.
Proof.
  intro x; unfold membytes_f32_of_int, membytes_int_of_f32.
  pose proof (bits_of_f32_range x) as [Hlo Hhi].
  rewrite (proj2 (Z.leb_le 0 (bits_of_f32 x)) Hlo),
          (proj2 (Z.ltb_lt (bits_of_f32 x) (2 ^ 32)) Hhi); simpl.
  f_equal; apply f32_of_bits_of_f32.
Qed.

Theorem membytes_f64_roundtrip_float : forall x : f64,
  membytes_f64_of_int (membytes_int_of_f64 x) = Some x.
Proof.
  intro x; unfold membytes_f64_of_int, membytes_int_of_f64.
  pose proof (bits_of_f64_range x) as [Hlo Hhi].
  rewrite (proj2 (Z.leb_le 0 (bits_of_f64 x)) Hlo),
          (proj2 (Z.ltb_lt (bits_of_f64 x) (2 ^ 64)) Hhi); simpl.
  f_equal; apply f64_of_bits_of_f64.
Qed.

Theorem membytes_f32_of_int_oob : forall i : Z,
  (i < 0 \/ 2 ^ 32 <= i) -> membytes_f32_of_int i = None.
Proof.
  intros i [Hlo | Hhi]; unfold membytes_f32_of_int;
    [rewrite (proj2 (Z.leb_gt 0 i) Hlo); reflexivity |].
  destruct (0 <=? i); [rewrite (proj2 (Z.ltb_ge i (2 ^ 32)) Hhi) |]; reflexivity.
Qed.

Theorem membytes_f32_roundtrip_int_non_nan : forall (i : Z) (x : f32),
  membytes_f32_of_int i = Some x -> f32_is_nan x = false -> membytes_int_of_f32 x = i.
Proof.
  intros i x Hsome Hnan; unfold membytes_f32_of_int in Hsome.
  destruct ((0 <=? i) && (i <? 2 ^ 32)) eqn:Hrng; [| discriminate].
  apply andb_true_iff in Hrng; destruct Hrng as [Hlo Hhi].
  apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi; injection Hsome as <-.
  apply bits_of_f32_of_bits_non_nan; [lia | exact Hnan].
Qed.

Theorem membytes_codec_upstream_oob_breaks_roundtrip :
  membytes_int_of_f32 (membytes_codec_upstream (-1)) <> -1 /\
  membytes_int_of_f32 (membytes_codec_upstream (2 ^ 32)) <> 2 ^ 32.
Proof.
  split; intro H;
    pose proof (membytes_int_of_f32_range (membytes_codec_upstream (-1)));
    pose proof (membytes_int_of_f32_range (membytes_codec_upstream (2 ^ 32))); lia.
Qed.

Theorem membytes_upstream_axioms_inconsistent :
  forall (enc : f32 -> Z) (dec : Z -> f32),
  (forall i : Z, enc (dec i) = i) -> (forall x : f32, 0 <= enc x < 2 ^ 32) -> False.
Proof.
  intros enc dec Hrt Hrng; pose proof (Hrng (dec (-1))) as H1; rewrite Hrt in H1; lia.
Qed.
