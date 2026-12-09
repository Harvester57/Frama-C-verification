From Stdlib Require Import ZArith Bool List Lia Reals Lra.
From Flocq Require Import Core.Core IEEE754.Binary IEEE754.Bits.
From KernelStdlibAuxVerified Require Import KsaBase.
Import ListNotations.

Open Scope Z_scope.

(** * KsaLibcMath: Verified Models and Soundness Proofs for Frama-C Libc Math,
      Fenv, Float, Complex, Stdatomic, and GCC Atomic Builtins (Stage 47)

    Covers share/libc/{math.h,math.c,fenv.h,fenv.c,float.h,complex.h,
    stdatomic.h,stdatomic.c,__fc_gcc_builtins.h} and all 7 confirmed live
    defects (GH #378-#384):
      - KSA-MATH-01 (#378): frexp/frexpf/frexpl missing \abs in bounded_result
      - KSA-MATH-02 (#379): fmod/fmodf overlapping domain_error & nan_argument
      - KSA-MATH-03 (#380): sqrt/sqrtf exact real equality vs IEEE-754 rounding
      - KSA-MATH-04 (#381): atan2* errno frame, expf ERANGE, powf binary32 ovf
      - KSA-MATH-05 (#382): __finite(double) mask, FLT64_MANT_DIG, FLT_* type
      - KSA-FENV-01 (#383): FE_DFL_ENV deref, feraiseexcept assigns, fetestexcept
      - KSA-ATOMIC-01 (#384): atomic_load sign, atomic_store sizeof & double eval,
                              atomic_flag \from, big-endian CAS, __atomic_fetch_sub_8

    Extraction hygiene:
      All computable definitions (verified and *_upstream) operate purely on Z,
      bool, nat, list, and algebraic types (zero R, binary_float, or Classical).
      Flocq 4.2.2 IEEE-754 binary32/binary64/Bits theorems live strictly in Prop.
*)

(** ** 1. Common IEEE-754 Bit-Level Primitives and Constants (Extraction-Clean) *)

Definition ERRNO_OK : Z := 0.
Definition ERRNO_EDOM : Z := 33.
Definition ERRNO_ERANGE : Z := 34.

Inductive fp_class : Type :=
| FPZero
| FPSubnormal
| FPNormal
| FPInf
| FPNaN.

Definition fp_class_eqb (c1 c2 : fp_class) : bool :=
  match c1, c2 with
  | FPZero, FPZero => true
  | FPSubnormal, FPSubnormal => true
  | FPNormal, FPNormal => true
  | FPInf, FPInf => true
  | FPNaN, FPNaN => true
  | _, _ => false
  end.

Theorem fp_class_eqb_iff : forall c1 c2,
  fp_class_eqb c1 c2 = true <-> c1 = c2.
Proof.
  intros [] []; simpl; split; intro H; try reflexivity; try discriminate.
Qed.

Definition fp_is_finite_cls (c : fp_class) : bool :=
  match c with
  | FPZero | FPSubnormal | FPNormal => true
  | FPInf | FPNaN => false
  end.

Definition fp_is_inf_cls (c : fp_class) : bool :=
  match c with
  | FPInf => true
  | _ => false
  end.

Definition fp_is_nan_cls (c : fp_class) : bool :=
  match c with
  | FPNaN => true
  | _ => false
  end.

Definition fp_is_zero_cls (c : fp_class) : bool :=
  match c with
  | FPZero => true
  | _ => false
  end.

Definition f64_sign (bits : Z) : bool :=
  Z.eqb (Z.land (Z.shiftr bits 63) 1) 1.

Definition f64_exp (bits : Z) : Z :=
  Z.land (Z.shiftr bits 52) 2047.

Definition f64_mant (bits : Z) : Z :=
  Z.land bits 4503599627370495.

Definition f64_classify (bits : Z) : fp_class :=
  let e := f64_exp bits in
  let m := f64_mant bits in
  if Z.eqb e 2047 then
    if Z.eqb m 0 then FPInf else FPNaN
  else if Z.eqb e 0 then
    if Z.eqb m 0 then FPZero else FPSubnormal
  else FPNormal.

Definition f32_sign (bits : Z) : bool :=
  Z.eqb (Z.land (Z.shiftr bits 31) 1) 1.

Definition f32_exp (bits : Z) : Z :=
  Z.land (Z.shiftr bits 23) 255.

Definition f32_mant (bits : Z) : Z :=
  Z.land bits 8388607.

Definition f32_classify (bits : Z) : fp_class :=
  let e := f32_exp bits in
  let m := f32_mant bits in
  if Z.eqb e 255 then
    if Z.eqb m 0 then FPInf else FPNaN
  else if Z.eqb e 0 then
    if Z.eqb m 0 then FPZero else FPSubnormal
  else FPNormal.

(** Concrete IEEE-754 bit patterns used as witnesses. *)
Definition F64_POS_ZERO      : Z := 0.
Definition F64_MIN_SUBNORMAL : Z := 1.                       (* 0x1p-1074 *)
Definition F64_POS_HALF      : Z := 4602678819172646912.     (* 0x3FE0000000000000 = +0.5 *)
Definition F64_POS_ONE       : Z := 4607182418800017408.     (* 0x3FF0000000000000 = +1.0 *)
Definition F64_POS_TWO       : Z := 4611686018427387904.     (* 0x4000000000000000 = +2.0 *)
Definition F64_DBL_MAX       : Z := 9218868437227405311.     (* 0x7FEFFFFFFFFFFFFF *)
Definition F64_POS_INF       : Z := 9218868437227405312.     (* 0x7FF0000000000000 *)
Definition F64_QNAN          : Z := 9221120237041090560.     (* 0x7FF8000000000000 *)
Definition F64_NEG_HALF      : Z := 13826050856027422720.    (* 0xBFE0000000000000 = -0.5 *)
Definition F64_NEG_TWO       : Z := 13835058055282163712.    (* 0xC000000000000000 = -2.0 *)

Definition F32_POS_TWO       : Z := 1073741824.              (* 0x40000000 = +2.0f *)
Definition F32_SQRT2_RNE     : Z := 1068827891.              (* 0x3FB504F3 = 0x1.6a09e6p+0f *)
Definition F32_FLT_MAX       : Z := 2139095039.              (* 0x7F7FFFFF *)
Definition F32_NEG_HALF      : Z := 3204448256.              (* 0xBF000000 = -0.5f *)
Definition F32_NEG_TWO       : Z := 3221225472.              (* 0xC0000000 = -2.0f *)
Definition F32_EXPF_LO_UP    : Z := 3268407732.              (* 0xC2CFF1B4 = -0x1.9fe368p6f *)
Definition F32_EXPF_LO_VER   : Z := 3266227279.              (* 0xC2AEAC4F = -0x1.5d589ep6f *)
Definition F32_EXPF_HI       : Z := 1118925335.              (* 0x42B17217 = +0x1.62e42ep6f *)

(** ** 2. KSA-MATH-01 (#378): frexp / frexpf / frexpl Magnitude & Sign Contract *)

(** Bit-level executable postcondition checkers for normal nonzero inputs.
    In binary64, 0.5 <= |r| < 1.0 iff biased exponent = 1022.
    In binary32, 0.5 <= |r| < 1.0 iff biased exponent = 126. *)
Definition frexp_check_post_upstream (x_bits r_bits : Z) : bool :=
  negb (f64_sign r_bits) && Z.eqb (f64_exp r_bits) 1022.

Definition frexp_check_post_verified (x_bits r_bits : Z) : bool :=
  Bool.eqb (f64_sign r_bits) (f64_sign x_bits) && Z.eqb (f64_exp r_bits) 1022.

Definition frexpf_check_post_upstream (x_bits r_bits : Z) : bool :=
  negb (f32_sign r_bits) && Z.eqb (f32_exp r_bits) 126.

Definition frexpf_check_post_verified (x_bits r_bits : Z) : bool :=
  Bool.eqb (f32_sign r_bits) (f32_sign x_bits) && Z.eqb (f32_exp r_bits) 126.

(** Bit-level normal binary64 frexp decomposition: replaces biased exponent
    with 1022 (preserving sign bit and 52-bit significand) and returns exp - 1022. *)
Definition frexp_b64_normal_bits (x_bits : Z) : Z * Z :=
  let s := if f64_sign x_bits then 1 else 0 in
  let m := f64_mant x_bits in
  let e := f64_exp x_bits in
  let r_bits := Z.lor (Z.shiftl s 63) (Z.lor (Z.shiftl 1022 52) m) in
  (r_bits, e - 1022).

Theorem refute_frexp_check_post_upstream_bits :
  frexp_check_post_verified F64_NEG_TWO F64_NEG_HALF = true /\
  frexp_check_post_upstream F64_NEG_TWO F64_NEG_HALF = false /\
  frexpf_check_post_verified F32_NEG_TWO F32_NEG_HALF = true /\
  frexpf_check_post_upstream F32_NEG_TWO F32_NEG_HALF = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem frexp_b64_normal_bits_neg_two :
  frexp_b64_normal_bits F64_NEG_TWO = (F64_NEG_HALF, 2).
Proof.
  vm_compute. reflexivity.
Qed.

Theorem frexp_b64_normal_bits_sound : forall x_bits,
  0 <= x_bits < Z.pow 2 64 ->
  f64_classify x_bits = FPNormal ->
  frexp_check_post_verified x_bits (fst (frexp_b64_normal_bits x_bits)) = true.
Proof.
  intros x_bits Hrng _.
  unfold frexp_check_post_verified, frexp_b64_normal_bits. cbn [fst].
  unfold f64_sign, f64_exp, f64_mant.
  set (sb := Z.eqb (Z.land (Z.shiftr x_bits 63) 1) 1).
  assert (Hm_rng : 0 <= Z.land x_bits 4503599627370495 < Z.pow 2 52).
  { change 4503599627370495 with (Z.ones 52).
    rewrite Z.land_ones by lia.
    apply Z.mod_pos_bound. lia. }
  assert (Hsign_bit :
    Z.land (Z.shiftr (Z.lor (Z.shiftl (if sb then 1 else 0) 63)
                            (Z.lor (Z.shiftl 1022 52) (Z.land x_bits 4503599627370495))) 63) 1
    = (if sb then 1 else 0)).
  { apply Z.bits_inj'. intros i Hi.
    rewrite !Z.land_spec, Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
    destruct (Z.eq_dec i 0) as [-> | Hi0].
    - change (Z.testbit 1 0) with true.
      rewrite andb_true_r.
      replace (0 + 63 - 63) with 0 by lia.
      replace (0 + 63 - 52) with 11 by lia.
      assert (H1022 : Z.testbit 1022 11 = false) by reflexivity.
      rewrite H1022.
      assert (Hm63 : Z.testbit (Z.land x_bits 4503599627370495) (0 + 63) = false).
      { apply Z.bits_above_log2; [lia |].
        destruct (Z.eq_dec (Z.land x_bits 4503599627370495) 0) as [Hz | Hnz].
        - rewrite Hz. simpl. lia.
        - assert (Hlt : Z.log2 (Z.land x_bits 4503599627370495) < 52).
          { apply Z.log2_lt_pow2; lia. }
          lia. }
      rewrite Hm63, !orb_false_r.
      destruct sb; reflexivity.
    - assert (Hb1 : Z.testbit 1 i = false).
      { destruct i; try lia; simpl; destruct p; reflexivity. }
      rewrite Hb1, andb_false_r.
      destruct sb; [symmetry; exact Hb1 | rewrite Z.bits_0; reflexivity]. }
  assert (Hexp_bits :
    Z.land (Z.shiftr (Z.lor (Z.shiftl (if sb then 1 else 0) 63)
                            (Z.lor (Z.shiftl 1022 52) (Z.land x_bits 4503599627370495))) 52) 2047
    = 1022).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.land_spec, Z.shiftr_spec, !Z.lor_spec, !Z.shiftl_spec by lia.
    destruct (Z_lt_ge_dec i 11) as [Hlt11 | Hge11].
    - assert (Hmask : Z.testbit 2047 i = true).
      { change 2047 with (Z.ones 11). rewrite Z.ones_spec_low by lia. reflexivity. }
      rewrite Hmask, andb_true_r.
      assert (Hs0 : Z.testbit (if sb then 1 else 0) (i + 52 - 63) = false).
      { rewrite Z.testbit_neg_r by lia. reflexivity. }
      assert (Hm0 : Z.testbit (Z.land x_bits 4503599627370495) (i + 52) = false).
      { destruct (Z.eq_dec (Z.land x_bits 4503599627370495) 0) as [Hz | Hnz].
        - rewrite Hz, Z.bits_0. reflexivity.
        - apply Z.bits_above_log2; [lia |].
          assert (Hlg : Z.log2 (Z.land x_bits 4503599627370495) < 52) by (apply Z.log2_lt_pow2; lia).
          lia. }
      rewrite Hs0, Hm0, orb_false_l, orb_false_r.
      replace (i + 52 - 52) with i by lia. reflexivity.
    - assert (Hmask : Z.testbit 2047 i = false).
      { change 2047 with (Z.ones 11). rewrite Z.ones_spec_high by lia. reflexivity. }
      rewrite Hmask, andb_false_r.
      symmetry. apply Z.bits_above_log2; [lia |].
      change (Z.log2 1022) with 9. lia. }
  rewrite Hsign_bit, Hexp_bits.
  destruct sb; reflexivity.
Qed.

(** Flocq 4.2.2 Prop-level IEEE-754 frexp contract and soundness theorems. *)
Definition frexp_post_upstream {prec emax : Z}
  (r : binary_float prec emax) : Prop :=
  is_finite prec emax r = true /\
  (1 / 2 <= B2R prec emax r < 1)%R.

Definition frexp_post_verified {prec emax : Z}
  (x r : binary_float prec emax) : Prop :=
  is_finite prec emax r = true /\
  (1 / 2 <= Rabs (B2R prec emax r) < 1)%R /\
  Bsign prec emax r = Bsign prec emax x.

Definition b64_neg_two : binary64 :=
  B754_finite 53 1024 true 4503599627370496 (-51) eq_refl.
Definition b64_neg_half : binary64 :=
  B754_finite 53 1024 true 4503599627370496 (-53) eq_refl.
Definition b32_neg_two : binary32 :=
  B754_finite 24 128 true 8388608 (-22) eq_refl.
Definition b32_neg_half : binary32 :=
  B754_finite 24 128 true 8388608 (-24) eq_refl.

Lemma IZR_Zpow2 : forall n, 0 <= n -> IZR (Z.pow 2 n) = bpow radix2 n.
Proof.
  intros n Hn. pattern n. apply natlike_ind; [reflexivity | | exact Hn].
  intros k Hk IH.
  replace (Z.succ k) with (k + 1) by lia.
  rewrite Z.pow_add_r by lia.
  rewrite mult_IZR, IH, bpow_plus. simpl. lra.
Qed.

Lemma B2R_b64_neg_half : B2R 53 1024 b64_neg_half = (- (1 / 2))%R.
Proof.
  unfold b64_neg_half. cbn [B2R cond_Zopp]. unfold F2R. cbn [Fnum Fexp].
  rewrite opp_IZR.
  change 4503599627370496 with (Z.pow 2 52).
  rewrite IZR_Zpow2 by lia.
  rewrite <- Ropp_mult_distr_l, <- bpow_plus.
  replace (52 + -53) with (-1) by lia.
  simpl. unfold Z.pow_pos. simpl. lra.
Qed.

Lemma B2R_b64_neg_two : B2R 53 1024 b64_neg_two = (- 2)%R.
Proof.
  unfold b64_neg_two. cbn [B2R cond_Zopp]. unfold F2R. cbn [Fnum Fexp].
  rewrite opp_IZR.
  change 4503599627370496 with (Z.pow 2 52).
  rewrite IZR_Zpow2 by lia.
  rewrite <- Ropp_mult_distr_l, <- bpow_plus.
  replace (52 + -51) with 1 by lia.
  simpl. lra.
Qed.

Lemma B2R_b32_neg_half : B2R 24 128 b32_neg_half = (- (1 / 2))%R.
Proof.
  unfold b32_neg_half. cbn [B2R cond_Zopp]. unfold F2R. cbn [Fnum Fexp].
  rewrite opp_IZR.
  change 8388608 with (Z.pow 2 23).
  rewrite IZR_Zpow2 by lia.
  rewrite <- Ropp_mult_distr_l, <- bpow_plus.
  replace (23 + -24) with (-1) by lia.
  simpl. unfold Z.pow_pos. simpl. lra.
Qed.

Theorem b64_neg_bits_match :
  bits_of_b64 b64_neg_two = F64_NEG_TWO /\
  bits_of_b64 b64_neg_half = F64_NEG_HALF /\
  bits_of_b32 b32_neg_two = F32_NEG_TWO /\
  bits_of_b32 b32_neg_half = F32_NEG_HALF.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem refute_frexp_post_upstream_b64 :
  frexp_post_verified b64_neg_two b64_neg_half /\
  (B2R 53 1024 b64_neg_two = B2R 53 1024 b64_neg_half * bpow radix2 2)%R /\
  ~ frexp_post_upstream b64_neg_half.
Proof.
  unfold frexp_post_verified.
  split; [split; [reflexivity | split; [split | reflexivity]] | split].
  - rewrite B2R_b64_neg_half, Rabs_Ropp, Rabs_pos_eq; lra.
  - rewrite B2R_b64_neg_half, Rabs_Ropp, Rabs_pos_eq; lra.
  - rewrite B2R_b64_neg_two, B2R_b64_neg_half. simpl. lra.
  - intros [_ [Hlo _]]. rewrite B2R_b64_neg_half in Hlo. lra.
Qed.

Theorem refute_frexp_post_upstream_b32 :
  frexp_post_verified b32_neg_two b32_neg_half /\
  ~ frexp_post_upstream b32_neg_half.
Proof.
  unfold frexp_post_verified.
  split; [split; [reflexivity | split; [split | reflexivity]] |].
  - rewrite B2R_b32_neg_half, Rabs_Ropp, Rabs_pos_eq; lra.
  - rewrite B2R_b32_neg_half, Rabs_Ropp, Rabs_pos_eq; lra.
  - intros [_ [Hlo _]]. rewrite B2R_b32_neg_half in Hlo. lra.
Qed.

Theorem frexp_normalized_mantissa_sound :
  forall (prec emax : Z) (s : bool) (m : positive) (e : Z)
         (Hx : SpecFloat.bounded prec emax m e = true)
         (Hr : SpecFloat.bounded prec emax m (- prec) = true),
  (0 < prec)%Z ->
  (Z.pow 2 (prec - 1) <= Z.pos m < Z.pow 2 prec)%Z ->
  let x := B754_finite prec emax s m e Hx in
  let r := B754_finite prec emax s m (- prec) Hr in
  frexp_post_verified x r /\
  (B2R prec emax x = B2R prec emax r * bpow radix2 (e + prec))%R.
Proof.
  intros prec emax s m e Hx Hr Hprec [Hmlo Hmhi] x r.
  assert (Hpow_pos : (0 < bpow radix2 (- prec))%R) by apply bpow_gt_0.
  assert (Hbpow_m1 : (IZR (Z.pow 2 (prec - 1)) = bpow radix2 (prec - 1))%R)
    by (apply IZR_Zpow2; lia).
  assert (Hbpow_p : (IZR (Z.pow 2 prec) = bpow radix2 prec)%R)
    by (apply IZR_Zpow2; lia).
  assert (Habs_r : (Rabs (B2R prec emax r) = IZR (Z.pos m) * bpow radix2 (- prec))%R).
  { unfold r. simpl. unfold F2R. simpl.
    rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 (- prec))) by (apply Rlt_le; exact Hpow_pos).
    destruct s; simpl.
    - change (Z.neg m) with (- Z.pos m).
      rewrite opp_IZR, Rabs_Ropp, Rabs_pos_eq; [reflexivity | apply IZR_le; lia].
    - rewrite Rabs_pos_eq; [reflexivity | apply IZR_le; lia]. }
  unfold frexp_post_verified.
  split; [split; [reflexivity | split; [split | reflexivity]] |].
  - rewrite Habs_r.
    apply IZR_le in Hmlo. rewrite Hbpow_m1 in Hmlo.
    apply Rle_trans with (bpow radix2 (prec - 1) * bpow radix2 (- prec))%R.
    + rewrite <- bpow_plus. replace (prec - 1 + - prec) with (-1) by lia.
      simpl. unfold Z.pow_pos. simpl. lra.
    + apply Rmult_le_compat_r; [apply Rlt_le; exact Hpow_pos | exact Hmlo].
  - rewrite Habs_r.
    apply IZR_lt in Hmhi. rewrite Hbpow_p in Hmhi.
    apply Rlt_le_trans with (bpow radix2 prec * bpow radix2 (- prec))%R.
    + apply Rmult_lt_compat_r; [exact Hpow_pos | exact Hmhi].
    + rewrite <- bpow_plus. replace (prec + - prec) with 0 by lia.
      simpl. lra.
  - unfold x, r. simpl. unfold F2R. simpl.
    rewrite Rmult_assoc, <- bpow_plus.
    replace (- prec + (e + prec)) with e by lia.
    reflexivity.
Qed.

(** ** 3. KSA-MATH-02 (#379): fmod / fmodf Disjoint and Complete Behaviors *)

Inductive fmod_behavior : Type :=
| FmodNormal
| FmodDomainError
| FmodNanArg.

Definition fmod_behaviors_upstream (cx cy : fp_class) : list fmod_behavior :=
  (if fp_is_finite_cls cx && negb (fp_is_nan_cls cy) && negb (fp_is_zero_cls cy)
   then [FmodNormal] else []) ++
  (if fp_is_inf_cls cx || fp_is_zero_cls cy
   then [FmodDomainError] else []) ++
  (if fp_is_nan_cls cx || fp_is_nan_cls cy
   then [FmodNanArg] else []).

Definition fmod_behaviors_verified (cx cy : fp_class) : list fmod_behavior :=
  (if fp_is_finite_cls cx && negb (fp_is_nan_cls cy) && negb (fp_is_zero_cls cy)
   then [FmodNormal] else []) ++
  (if negb (fp_is_nan_cls cx) && negb (fp_is_nan_cls cy) &&
      (fp_is_inf_cls cx || fp_is_zero_cls cy)
   then [FmodDomainError] else []) ++
  (if fp_is_nan_cls cx || fp_is_nan_cls cy
   then [FmodNanArg] else []).

Definition fmod_errno_verified (cx cy : fp_class) (old_errno : Z) : Z :=
  if negb (fp_is_nan_cls cx) && negb (fp_is_nan_cls cy) &&
     (fp_is_inf_cls cx || fp_is_zero_cls cy)
  then ERRNO_EDOM
  else old_errno.

Theorem fmod_behaviors_verified_complete_disjoint : forall cx cy,
  length (fmod_behaviors_verified cx cy) = 1%nat.
Proof.
  intros [] []; reflexivity.
Qed.

Theorem refute_fmod_behaviors_upstream_nan_zero :
  fmod_behaviors_upstream FPNaN FPZero = [FmodDomainError; FmodNanArg].
Proof.
  reflexivity.
Qed.

Theorem refute_fmod_behaviors_upstream_inf_nan :
  fmod_behaviors_upstream FPInf FPNaN = [FmodDomainError; FmodNanArg].
Proof.
  reflexivity.
Qed.

(** Contract-level Flocq binary_float bridge via KsaBase.contract_spec. *)
Definition bf_is_zero {prec emax : Z} (x : binary_float prec emax) : bool :=
  match x with
  | B754_zero _ _ _ => true
  | _ => false
  end.

Definition bf_is_inf {prec emax : Z} (x : binary_float prec emax) : bool :=
  match x with
  | B754_infinity _ _ _ => true
  | _ => false
  end.

Definition fmod_state (prec emax : Z) : Type :=
  (binary_float prec emax * binary_float prec emax * Z)%type.

Definition fmod_c99_step (prec emax : Z)
  (s s' : fmod_state prec emax) (r : binary_float prec emax) : Prop :=
  let '(x, y, e) := s in
  let '(x', y', e') := s' in
  x' = x /\ y' = y /\
  if is_nan prec emax x || is_nan prec emax y then
    is_nan prec emax r = true /\ e' = e
  else if bf_is_inf x || bf_is_zero y then
    is_nan prec emax r = true /\ e' = ERRNO_EDOM
  else
    is_finite prec emax r = true /\ e' = e.

Definition fmod_bhv_normal (prec emax : Z)
  : behavior_spec (fmod_state prec emax) (binary_float prec emax) :=
  mk_behavior_spec
    (fun s => let '(x, y, _) := s in
      is_finite prec emax x = true /\ is_nan prec emax y = false /\ bf_is_zero y = false)
    (fun s s' r => let '(_, _, e) := s in let '(_, _, e') := s' in
      is_finite prec emax r = true /\ e' = e).

Definition fmod_bhv_domain_upstream (prec emax : Z)
  : behavior_spec (fmod_state prec emax) (binary_float prec emax) :=
  mk_behavior_spec
    (fun s => let '(x, y, _) := s in bf_is_inf x = true \/ bf_is_zero y = true)
    (fun _ s' r => let '(_, _, e') := s' in
      is_nan prec emax r = true /\ e' = ERRNO_EDOM).

Definition fmod_bhv_domain_verified (prec emax : Z)
  : behavior_spec (fmod_state prec emax) (binary_float prec emax) :=
  mk_behavior_spec
    (fun s => let '(x, y, _) := s in
      is_nan prec emax x = false /\ is_nan prec emax y = false /\
      (bf_is_inf x = true \/ bf_is_zero y = true))
    (fun _ s' r => let '(_, _, e') := s' in
      is_nan prec emax r = true /\ e' = ERRNO_EDOM).

Definition fmod_bhv_nan (prec emax : Z)
  : behavior_spec (fmod_state prec emax) (binary_float prec emax) :=
  mk_behavior_spec
    (fun s => let '(x, y, _) := s in
      is_nan prec emax x = true \/ is_nan prec emax y = true)
    (fun s s' r => let '(_, _, e) := s in let '(_, _, e') := s' in
      is_nan prec emax r = true /\ e' = e).

Definition fmod_contract_upstream (prec emax : Z)
  : contract_spec (fmod_state prec emax) (binary_float prec emax) :=
  mk_contract_spec
    (fun _ => True)
    (fun _ => [mk_byte_range LOC_ERRNO 0 4])
    (fun _ _ _ => True)
    [fmod_bhv_normal prec emax;
     fmod_bhv_domain_upstream prec emax;
     fmod_bhv_nan prec emax].

Definition fmod_contract_verified (prec emax : Z)
  : contract_spec (fmod_state prec emax) (binary_float prec emax) :=
  mk_contract_spec
    (fun _ => True)
    (fun _ => [mk_byte_range LOC_ERRNO 0 4])
    (fun _ _ _ => True)
    [fmod_bhv_normal prec emax;
     fmod_bhv_domain_verified prec emax;
     fmod_bhv_nan prec emax].

Theorem fmod_contract_verified_sound : forall prec emax,
  contract_sound_rel (fmod_c99_step prec emax) (fmod_contract_verified prec emax).
Proof.
  intros prec emax [[x y] e] [[x' y'] e'] r _ [_ [_ Hstep]].
  split; [exact I |].
  unfold fmod_contract_verified, behaviors_sound. simpl.
  apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]].
  - intros [Hfx [Hny Hnz]].
    assert (Hnx : is_nan prec emax x = false) by (destruct x; simpl in *; congruence).
    assert (Hix : bf_is_inf x = false) by (destruct x; simpl in *; congruence).
    rewrite Hnx, Hny, Hix, Hnz in Hstep. exact Hstep.
  - intros [Hnx [Hny Hdom]].
    rewrite Hnx, Hny in Hstep. simpl in Hstep.
    destruct Hdom as [Hix | Hzy]; [rewrite Hix in Hstep | rewrite Hzy, orb_true_r in Hstep];
      exact Hstep.
  - intros [Hnx | Hny]; [rewrite Hnx in Hstep | rewrite Hny, orb_true_r in Hstep];
      exact Hstep.
Qed.

Theorem refute_fmod_contract_upstream_nan_zero :
  ~ contract_sound_rel (fmod_c99_step 53 1024) (fmod_contract_upstream 53 1024).
Proof.
  set (xnan := B754_nan 53 1024 false xH eq_refl).
  set (yzero := B754_zero 53 1024 false).
  apply (overlapping_contradictory_behaviors_unsound
           (fmod_state 53 1024) (binary64)
           (fmod_c99_step 53 1024) (fmod_contract_upstream 53 1024)
           (fmod_bhv_domain_upstream 53 1024) (fmod_bhv_nan 53 1024)
           (xnan, yzero, ERRNO_OK) (xnan, yzero, ERRNO_OK) xnan).
  - simpl. right. left. reflexivity.
  - simpl. right. right. left. reflexivity.
  - exact I.
  - simpl. repeat split; reflexivity.
  - simpl. right. reflexivity.
  - simpl. left. reflexivity.
  - simpl. intros [_ H1] [_ H2]. unfold ERRNO_EDOM, ERRNO_OK in *. lia.
Qed.

Theorem refute_fmod_contract_upstream_inf_nan :
  ~ contract_sound_rel (fmod_c99_step 53 1024) (fmod_contract_upstream 53 1024).
Proof.
  set (xinf := B754_infinity 53 1024 false).
  set (ynan := B754_nan 53 1024 false xH eq_refl).
  apply (overlapping_contradictory_behaviors_unsound
           (fmod_state 53 1024) (binary64)
           (fmod_c99_step 53 1024) (fmod_contract_upstream 53 1024)
           (fmod_bhv_domain_upstream 53 1024) (fmod_bhv_nan 53 1024)
           (xinf, ynan, ERRNO_OK) (xinf, ynan, ERRNO_OK) ynan).
  - simpl. right. left. reflexivity.
  - simpl. right. right. left. reflexivity.
  - exact I.
  - simpl. repeat split; reflexivity.
  - simpl. left. reflexivity.
  - simpl. right. reflexivity.
  - simpl. intros [_ H1] [_ H2]. unfold ERRNO_EDOM, ERRNO_OK in *. lia.
Qed.

(** ** 4. KSA-MATH-03 (#380): sqrt / sqrtf Rounded IEEE-754 Postcondition *)

(** Executable rational exact-square check (models upstream \result == sqrt(x)
    when comparing dyadic fractions r_num / r_den against x_num / x_den). *)
Definition sqrt_exact_eq_upstream (x_num x_den r_num r_den : Z) : bool :=
  Z.eqb (r_num * r_num * x_den) (x_num * r_den * r_den).

Definition sqrt_rounded_post_verified (x_num x_den r_num r_den : Z) : bool :=
  Z.leb 0 x_num && Z.ltb 0 x_den && Z.leb 0 r_num && Z.ltb 0 r_den &&
  (if Z.eqb r_num 0 then Z.eqb x_num 0
   else
     Z.leb ((2 * r_num - 1) * (2 * r_num - 1) * x_den) (4 * x_num * r_den * r_den) &&
     Z.leb (4 * x_num * r_den * r_den) ((2 * r_num + 1) * (2 * r_num + 1) * x_den)).

Lemma sqrt_rounded_post_verified_iff : forall x_num x_den r_num r_den,
  sqrt_rounded_post_verified x_num x_den r_num r_den = true <->
  (0 <= x_num /\ 0 < x_den /\ 0 <= r_num /\ 0 < r_den /\
   (r_num = 0 -> x_num = 0) /\
   (0 < r_num ->
     (2 * r_num - 1) * (2 * r_num - 1) * x_den <= 4 * x_num * r_den * r_den /\
     4 * x_num * r_den * r_den <= (2 * r_num + 1) * (2 * r_num + 1) * x_den)).
Proof.
  intros x_num x_den r_num r_den.
  unfold sqrt_rounded_post_verified.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt.
  destruct (Z.eqb r_num 0) eqn:Hr0.
  - apply Z.eqb_eq in Hr0. subst r_num.
    rewrite Z.eqb_eq. split.
    + intros [[[[Hx Hxd] Hr] Hrd] Hx0]. repeat split; try lia; intro; assumption.
    + intros [Hx [Hxd [Hr [Hrd [Hz _]]]]]. repeat split; try lia; auto.
  - apply Z.eqb_neq in Hr0.
    rewrite andb_true_iff, !Z.leb_le. split.
    + intros [[[[Hx Hxd] Hr] Hrd] [Hlo Hhi]].
      repeat split; try lia.
    + intros [Hx [Hxd [Hr [Hrd [_ Hpos]]]]].
      assert (Hgt : 0 < r_num) by lia.
      destruct (Hpos Hgt) as [Hlo Hhi].
      repeat split; assumption.
Qed.

(** Elementary number theory (Closed): no integer square equals 2 * 4^k. *)
Lemma no_int_sq_eq_two_pow_odd : forall k m,
  0 <= k -> m * m <> 2 * Z.pow 2 (2 * k).
Proof.
  intros k m Hk. revert m.
  pattern k. apply natlike_ind; [| | exact Hk].
  - intros m Heq. change (2 * Z.pow 2 (2 * 0)) with 2 in Heq.
    assert (Habs : Z.abs m * Z.abs m = 2).
    { rewrite <- Z.abs_mul, Heq. reflexivity. }
    assert (Hgt : Z.abs m <= 1 \/ Z.abs m >= 2) by lia.
    destruct Hgt as [Hle | Hge]; nia.
  - intros k' Hk' IH m Heq.
    assert (Heven_sq : Z.even (m * m) = true).
    { rewrite Heq, Z.even_mul. reflexivity. }
    rewrite Z.even_mul in Heven_sq.
    assert (Heven_m : Z.even m = true) by (destruct (Z.even m); simpl in *; congruence).
    apply Z.even_spec in Heven_m. destruct Heven_m as [m' Hm'].
    subst m.
    apply (IH m').
    replace (2 * Z.succ k') with (2 * k' + 2) in Heq by lia.
    rewrite Z.pow_add_r in Heq by lia.
    change (Z.pow 2 2) with 4 in Heq.
    lia.
Qed.

Theorem refute_sqrtf_two_exact_upstream_rational :
  sqrt_exact_eq_upstream 2 1 11863283 8388608 = false /\
  sqrt_rounded_post_verified 2 1 11863283 8388608 = true /\
  sqrt_rounded_post_verified 2 1 11863284 8388608 = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** Flocq 4.2.2 Prop-level IEEE-754 sqrt contract and irrationality refutation. *)
Definition sqrt_post_upstream {prec emax : Z}
  (x r : binary_float prec emax) : Prop :=
  is_finite prec emax r = true /\
  B2R prec emax r = R_sqrt.sqrt (B2R prec emax x).

Definition b64_pos_two : binary64 :=
  B754_finite 53 1024 false 4503599627370496 (-51) eq_refl.
Definition b32_pos_two : binary32 :=
  B754_finite 24 128 false 8388608 (-22) eq_refl.
Definition b32_sqrt2_rne : binary32 :=
  B754_finite 24 128 false 11863283 (-23) eq_refl.

Lemma B2R_b64_pos_two : B2R 53 1024 b64_pos_two = 2%R.
Proof.
  unfold b64_pos_two. cbn [B2R cond_Zopp]. unfold F2R. cbn [Fnum Fexp].
  change 4503599627370496 with (Z.pow 2 52).
  rewrite IZR_Zpow2 by lia.
  rewrite <- bpow_plus. replace (52 + -51) with 1 by lia.
  simpl. lra.
Qed.

Lemma B2R_b32_pos_two : B2R 24 128 b32_pos_two = 2%R.
Proof.
  unfold b32_pos_two. cbn [B2R cond_Zopp]. unfold F2R. cbn [Fnum Fexp].
  change 8388608 with (Z.pow 2 23).
  rewrite IZR_Zpow2 by lia.
  rewrite <- bpow_plus. replace (23 + -22) with 1 by lia.
  simpl. lra.
Qed.

Theorem no_binary_float_sqrt_two : forall prec emax (r : binary_float prec emax),
  B2R prec emax r <> R_sqrt.sqrt 2%R.
Proof.
  intros prec emax r Heq.
  assert (Hsq : (B2R prec emax r * B2R prec emax r = 2)%R).
  { rewrite Heq. apply R_sqrt.sqrt_sqrt. lra. }
  destruct r as [s | s | s pl Hpl | s m e Hb]; simpl in Hsq; try lra.
  unfold F2R in Hsq. simpl in Hsq.
  set (M := cond_Zopp s (Z.pos m)) in *.
  assert (Hpow_sq : (IZR M * IZR M * bpow radix2 (2 * e) = 2)%R).
  { replace (2 * e) with (e + e) by lia.
    rewrite bpow_plus. lra. }
  destruct (Z_le_gt_dec 0 e) as [He_ge | He_lt].
  - assert (Hpow_z : (bpow radix2 (2 * e) = IZR (Z.pow 2 (2 * e)))%R)
      by (symmetry; apply IZR_Zpow2; lia).
    rewrite Hpow_z, <- !mult_IZR in Hpow_sq.
    apply eq_IZR in Hpow_sq.
    destruct (Z.eq_dec e 0) as [-> | Hnz].
    + change (Z.pow 2 (2 * 0)) with 1 in Hpow_sq.
      apply (no_int_sq_eq_two_pow_odd 0 M); [lia |].
      change (2 * Z.pow 2 (2 * 0)) with 2. lia.
    + assert (H4 : 4 <= Z.pow 2 (2 * e)).
      { change 4 with (Z.pow 2 2). apply Z.pow_le_mono_r; lia. }
      assert (HnzM : M * M >= 1).
      { destruct (Z.eq_dec M 0) as [HM0 | HMnz]; [subst; lia | nia]. }
      nia.
  - set (k := - e).
    assert (Hk : 0 <= k) by lia.
    assert (Hmul : (IZR M * IZR M * bpow radix2 (2 * e) * bpow radix2 (2 * k)
                    = 2 * bpow radix2 (2 * k))%R).
    { rewrite Hpow_sq. reflexivity. }
    rewrite Rmult_assoc, <- bpow_plus in Hmul.
    replace (2 * e + 2 * k) with 0 in Hmul by lia.
    change (bpow radix2 0) with 1%R in Hmul.
    rewrite Rmult_1_r in Hmul.
    assert (Hpow_z : (bpow radix2 (2 * k) = IZR (Z.pow 2 (2 * k)))%R)
      by (symmetry; apply IZR_Zpow2; lia).
    rewrite Hpow_z in Hmul.
    change 2%R with (IZR 2) in Hmul.
    rewrite <- !mult_IZR in Hmul.
    apply eq_IZR in Hmul.
    exact (no_int_sq_eq_two_pow_odd k M Hk Hmul).
Qed.

Theorem refute_sqrt_post_upstream_b32 : forall (r : binary32),
  ~ sqrt_post_upstream b32_pos_two r.
Proof.
  intros r [_ Heq].
  rewrite B2R_b32_pos_two in Heq.
  exact (no_binary_float_sqrt_two 24 128 r Heq).
Qed.

Theorem refute_sqrt_post_upstream_b64 : forall (r : binary64),
  ~ sqrt_post_upstream b64_pos_two r.
Proof.
  intros r [_ Heq].
  rewrite B2R_b64_pos_two in Heq.
  exact (no_binary_float_sqrt_two 53 1024 r Heq).
Qed.

Definition b32_default_nan (_ : binary32) : {x : binary32 | is_nan 24 128 x = true} :=
  exist _ (B754_nan 24 128 false xH eq_refl) eq_refl.

Theorem sqrt_post_verified_b32_sound :
  forall (m : BinarySingleNaN.mode) (x : binary32),
    match x with
    | B754_zero _ _ _ | B754_finite _ _ false _ _ _ => True
    | _ => False
    end ->
    let r := Bsqrt 24 128 eq_refl eq_refl b32_default_nan m x in
    is_finite 24 128 r = true /\
    B2R 24 128 r =
      round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode m)
        (R_sqrt.sqrt (B2R 24 128 x)).
Proof.
  intros m x Hnonneg r.
  destruct (Bsqrt_correct 24 128 eq_refl eq_refl b32_default_nan m x) as [Hval [Hfin _]].
  split.
  - unfold r. rewrite Hfin. destruct x as [s | s | s pl Hpl | s mx ex Hb];
      try contradiction; [reflexivity | destruct s; [contradiction | reflexivity]].
  - exact Hval.
Qed.

Definition b64_default_nan (_ : binary64) : {x : binary64 | is_nan 53 1024 x = true} :=
  exist _ (B754_nan 53 1024 false xH eq_refl) eq_refl.

Theorem sqrt_post_verified_b64_sound :
  forall (m : BinarySingleNaN.mode) (x : binary64),
    match x with
    | B754_zero _ _ _ | B754_finite _ _ false _ _ _ => True
    | _ => False
    end ->
    let r := Bsqrt 53 1024 eq_refl eq_refl b64_default_nan m x in
    is_finite 53 1024 r = true /\
    B2R 53 1024 r =
      round radix2 (SpecFloat.fexp 53 1024) (BinarySingleNaN.round_mode m)
        (R_sqrt.sqrt (B2R 53 1024 x)).
Proof.
  intros m x Hnonneg r.
  destruct (Bsqrt_correct 53 1024 eq_refl eq_refl b64_default_nan m x) as [Hval [Hfin _]].
  split.
  - unfold r. rewrite Hfin. destruct x as [s | s | s pl Hpl | s mx ex Hb];
      try contradiction; [reflexivity | destruct s; [contradiction | reflexivity]].
  - exact Hval.
Qed.

Theorem refute_sqrtf_two_concrete_b32 :
  bits_of_b32 (Bsqrt 24 128 eq_refl eq_refl b32_default_nan BinarySingleNaN.mode_NE b32_pos_two) =
  F32_SQRT2_RNE /\
  bits_of_b32 b32_sqrt2_rne = F32_SQRT2_RNE /\
  ~ sqrt_post_upstream b32_pos_two b32_sqrt2_rne.
Proof.
  split; [vm_compute; reflexivity | split; [vm_compute; reflexivity |]].
  apply refute_sqrt_post_upstream_b32.
Qed.

(** ** 5. KSA-MATH-04 (#381): atan2* errno, expf ERANGE, powf binary32 Overflow *)

(** 5a. atan2* assigns frame completeness *)
Definition atan2_assigns_upstream : zone := [].
Definition atan2_assigns_verified : zone := [mk_byte_range LOC_ERRNO 0 4].

Definition atan2_underflow_errno (y_bits x_bits old_errno : Z) : Z :=
  if fp_class_eqb (f64_classify y_bits) FPSubnormal && Z.leb 1024 (f64_exp x_bits)
  then ERRNO_ERANGE
  else old_errno.

Definition mem_write_errno (s : mem_state) (e : Z) : mem_state :=
  fun b off =>
    if Z.eqb b LOC_ERRNO && Z.eqb off 0 then Some e else s b off.

Theorem refute_atan2_assigns_upstream :
  let s1 : mem_state := fun b off =>
    if Z.eqb b LOC_ERRNO && Z.eqb off 0 then Some ERRNO_OK else None in
  let e_new := atan2_underflow_errno F64_MIN_SUBNORMAL F64_POS_TWO ERRNO_OK in
  let s2 := mem_write_errno s1 e_new in
  e_new = ERRNO_ERANGE /\ ~ frame_sound atan2_assigns_upstream s1 s2.
Proof.
  simpl. split.
  - vm_compute. reflexivity.
  - intro Hframe.
    specialize (Hframe LOC_ERRNO 0 eq_refl).
    unfold mem_write_errno, LOC_ERRNO in Hframe. simpl in Hframe.
    inversion Hframe.
Qed.

Theorem atan2_assigns_verified_sound : forall s e,
  frame_sound atan2_assigns_verified s (mem_write_errno s e).
Proof.
  intros s e b off Hnot.
  unfold atan2_assigns_verified, zone_mem, in_byte_range in Hnot. simpl in Hnot.
  rewrite orb_false_r in Hnot.
  unfold mem_write_errno.
  destruct (Z.eqb b LOC_ERRNO) eqn:Hb; [| reflexivity].
  destruct (Z.eqb off 0) eqn:Hoff; [| reflexivity].
  apply Z.eqb_eq in Hoff. subst off.
  simpl in Hnot. discriminate.
Qed.

(** 5b. expf subnormal underflow ERANGE threshold *)
Definition f32_ordered_key (bits : Z) : Z :=
  let mag := Z.land bits 2147483647 in
  if f32_sign bits then - mag else mag.

Definition expf_no_error_guard_upstream (x_bits : Z) : bool :=
  fp_is_finite_cls (f32_classify x_bits) &&
  Z.leb (f32_ordered_key F32_EXPF_LO_UP) (f32_ordered_key x_bits) &&
  Z.leb (f32_ordered_key x_bits) (f32_ordered_key F32_EXPF_HI).

Definition expf_no_error_guard_verified (x_bits : Z) : bool :=
  fp_is_finite_cls (f32_classify x_bits) &&
  Z.leb (f32_ordered_key F32_EXPF_LO_VER) (f32_ordered_key x_bits) &&
  Z.leb (f32_ordered_key x_bits) (f32_ordered_key F32_EXPF_HI).

Theorem refute_expf_no_error_guard_upstream :
  expf_no_error_guard_upstream F32_EXPF_LO_UP = true /\
  expf_no_error_guard_verified F32_EXPF_LO_UP = false.
Proof.
  vm_compute. split; reflexivity.
Qed.

Theorem expf_no_error_guard_verified_subset : forall x_bits,
  expf_no_error_guard_verified x_bits = true ->
  expf_no_error_guard_upstream x_bits = true.
Proof.
  intros x_bits H.
  unfold expf_no_error_guard_verified, expf_no_error_guard_upstream in *.
  rewrite !andb_true_iff, !Z.leb_le in *.
  destruct H as [[Hfin Hlo] Hhi].
  assert (Hord : f32_ordered_key F32_EXPF_LO_UP <= f32_ordered_key F32_EXPF_LO_VER).
  { vm_compute. discriminate. }
  repeat split; [exact Hfin | lia | exact Hhi].
Qed.

(** Mathematical IEEE-754 underflow refutation (Stdlib.Reals / Flocq):
    exp(F32_EXPF_LO_UP) = exp(-0x1.9fe368p6f) < 2^-126 = FLT_MIN, proving that
    upstream's no-error lower bound lies strictly inside the binary32 subnormal
    ERANGE underflow region. *)
Lemma exp_pow_nat : forall (x : R) (n : nat),
  (exp x ^ n = exp (INR n * x))%R.
Proof.
  intros x n. induction n as [| n IH].
  - simpl. rewrite Rmult_0_l, exp_0. reflexivity.
  - rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, exp_plus, <- IH.
    simpl. ring.
Qed.

Theorem refute_expf_lo_up_underflows_flt_min :
  (exp (B2R 24 128 (b32_of_bits F32_EXPF_LO_UP)) < / (2 ^ 126))%R.
Proof.
  assert (Hbits : bits_of_b32 (B754_finite 24 128 true 13627828 (-17) eq_refl) = F32_EXPF_LO_UP)
    by (vm_compute; reflexivity).
  rewrite <- Hbits.
  unfold b32_of_bits, bits_of_b32.
  rewrite binary_float_of_bits_of_binary_float.
  assert (Hb : (B2R 24 128 (B754_finite 24 128 true 13627828 (-17) eq_refl) < -103)%R).
  { unfold B2R, Defs.F2R. simpl.
    unfold bpow, Z.pow_pos. simpl. lra. }
  assert (Hstep : (5 / 4 < exp (1 / 4))%R) by (pose proof (exp_ineq1 (1 / 4)%R ltac:(lra)); lra).
  assert (Hpow_lt : forall n (a b : R), (0 < a -> a < b -> a ^ S n < b ^ S n)%R).
  { induction n as [| n IH]; intros a b Ha Hab; simpl; [lra |].
    eapply Rlt_trans; [apply Rmult_lt_compat_l; [exact Ha | exact (IH a b Ha Hab)] |].
    apply Rmult_lt_compat_r; [apply Rmult_lt_0_compat; [lra | apply pow_lt; lra] | exact Hab]. }
  assert (Hpow : ((5 / 4) ^ 412 < exp 103)%R).
  { replace 103%R with (INR 412 * (1 / 4))%R by (rewrite INR_IZR_INZ; simpl; lra).
    rewrite <- exp_pow_nat. exact (Hpow_lt 411%nat (5 / 4)%R (exp (1 / 4)) ltac:(lra) Hstep). }
  assert (H2126 : (2 ^ 126 < (5 / 4) ^ 412)%R).
  { unfold Rdiv. rewrite Rpow_mult_distr, pow_inv by lra.
    apply (Rmult_lt_reg_r (4 ^ 412)%R); [apply pow_lt; lra |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply Rgt_not_eq, pow_lt; lra).
    change 2%R with (IZR 2). change 4%R with (IZR 4). change 5%R with (IZR 5).
    rewrite !pow_IZR, <- mult_IZR. apply IZR_lt, Z.ltb_lt. vm_compute. reflexivity. }
  assert (Hlt : (exp (B2R 24 128 (B754_finite 24 128 true 13627828 (-17) eq_refl)) < exp (- 103%R))%R)
    by (apply exp_increasing; lra).
  rewrite exp_Ropp in Hlt. eapply Rlt_trans; [exact Hlt |].
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; [apply pow_lt; lra | apply exp_pos] |].
  eapply Rlt_trans; [exact H2126 | exact Hpow].
Qed.

(** 5c. powf binary32 overflow guard vs binary64 DBL_MAX *)
Definition powf_finite_guard_upstream (mag_exp : Z) : bool :=
  Z.ltb mag_exp 1024.

Definition powf_finite_guard_verified (mag_exp : Z) : bool :=
  Z.ltb mag_exp 128.

Theorem refute_powf_finite_guard_upstream :
  powf_finite_guard_upstream 132 = true /\
  powf_finite_guard_verified 132 = false.
Proof.
  split; reflexivity.
Qed.

Theorem powf_finite_guard_verified_sound : forall mag_exp,
  powf_finite_guard_verified mag_exp = true ->
  mag_exp < 128 /\ powf_finite_guard_upstream mag_exp = true.
Proof.
  intros mag_exp H.
  unfold powf_finite_guard_verified, powf_finite_guard_upstream in *.
  rewrite Z.ltb_lt in *. lia.
Qed.

Theorem refute_powf_ten_40_exceeds_binary32 :
  (forall r : binary32,
     is_finite 24 128 r = true ->
     (Rabs (B2R 24 128 r) < IZR (Z.pow 10 40))%R) /\
  (IZR (Z.pow 10 40) < bpow radix2 1023)%R.
Proof.
  assert (Hpow_gt : Z.pow 2 128 < Z.pow 10 40) by (vm_compute; reflexivity).
  assert (Hpow_lt : Z.pow 10 40 < Z.pow 2 133) by (vm_compute; reflexivity).
  assert (Hpow_mono : Z.pow 2 133 <= Z.pow 2 1023) by (apply Z.pow_le_mono_r; lia).
  split.
  - intros r Hfin.
    apply Rlt_trans with (bpow radix2 128)%R.
    + apply abs_B2R_lt_emax.
    + rewrite <- IZR_Zpow2 by lia. apply IZR_lt. exact Hpow_gt.
  - rewrite <- IZR_Zpow2 by lia. apply IZR_lt. lia.
Qed.

(** ** 6. KSA-MATH-05 (#382): __finite(double) Mask & float.h / complex.h *)

(** Matches share/libc/math.c:44-55 (little-endian u.w[3] = (bits >> 48) & 0xFFFF). *)
Definition finite_double_upstream (bits : Z) : bool :=
  negb (Z.eqb (Z.shiftr (Z.land (Z.shiftr bits 48) 32640) 7) 255).

Definition finite_double_verified (bits : Z) : bool :=
  negb (Z.eqb (Z.land (Z.shiftr bits 52) 2047) 2047).

Definition finite_double_verified_w3 (bits : Z) : bool :=
  negb (Z.eqb (Z.shiftr (Z.land (Z.shiftr bits 48) 32752) 4) 2047).

Theorem finite_double_verified_w3_equiv : forall bits,
  finite_double_verified_w3 bits = finite_double_verified bits.
Proof.
  intro bits. unfold finite_double_verified_w3, finite_double_verified.
  f_equal. f_equal.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.shiftr_spec, Z.land_spec, Z.shiftr_spec, Z.land_spec, Z.shiftr_spec by lia.
  replace (i + 4 + 48) with (i + 52) by lia.
  assert (Hmask : Z.testbit 32752 (i + 4) = Z.testbit 2047 i).
  { change 32752 with (Z.shiftl 2047 4).
    rewrite Z.shiftl_spec by lia.
    replace (i + 4 - 4) with i by lia. reflexivity. }
  rewrite Hmask. reflexivity.
Qed.

Lemma join_bits_extract_exp : forall s m e,
  0 <= m < Z.pow 2 52 ->
  0 <= e < 2048 ->
  Z.land (Z.shiftr (join_bits 52 11 s m e) 52) 2047 = e.
Proof.
  intros s m e Hm He.
  unfold join_bits.
  change (Z.pow 2 11) with 2048.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  rewrite Z.add_comm, Z.div_add, Z.div_small by lia.
  rewrite Z.add_0_l.
  change 2047 with (Z.ones 11).
  rewrite Z.land_ones by lia.
  change (Z.pow 2 11) with 2048.
  destruct s.
  - replace (2048 + e) with (e + 1 * 2048) by lia.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
  - rewrite Z.add_0_l, Z.mod_small by lia. reflexivity.
Qed.

Lemma digits2_pos_bounds : forall p,
  Z.pow 2 (Z.pos (Digits.digits2_pos p) - 1) <= Z.pos p < Z.pow 2 (Z.pos (Digits.digits2_pos p)).
Proof.
  induction p as [p IH | p IH |].
  - cbn [SpecFloat.digits2_pos].
    rewrite Pos2Z.inj_succ.
    assert (Hpos : 1 <= Z.pos (Digits.digits2_pos p)) by lia.
    replace (Z.succ (Z.pos (Digits.digits2_pos p)) - 1)
      with ((Z.pos (Digits.digits2_pos p) - 1) + 1) by lia.
    replace (Z.succ (Z.pos (Digits.digits2_pos p)))
      with (Z.pos (Digits.digits2_pos p) + 1) by lia.
    rewrite !Z.pow_add_r by lia. change (Z.pow 2 1) with 2. lia.
  - cbn [SpecFloat.digits2_pos].
    rewrite Pos2Z.inj_succ.
    assert (Hpos : 1 <= Z.pos (Digits.digits2_pos p)) by lia.
    replace (Z.succ (Z.pos (Digits.digits2_pos p)) - 1)
      with ((Z.pos (Digits.digits2_pos p) - 1) + 1) by lia.
    replace (Z.succ (Z.pos (Digits.digits2_pos p)))
      with (Z.pos (Digits.digits2_pos p) + 1) by lia.
    rewrite !Z.pow_add_r by lia. change (Z.pow 2 1) with 2. lia.
  - cbn [SpecFloat.digits2_pos].
    change (Z.pow 2 (1 - 1)) with 1. change (Z.pow 2 1) with 2. lia.
Qed.

(** Full Flocq 4.2.2 IEEE754.Bits soundness of __finite(double) over all binary64. *)
Theorem finite_double_verified_iff_flocq : forall (x : binary64),
  finite_double_verified (bits_of_b64 x) = is_finite 53 1024 x.
Proof.
  intros [sx | sx | sx pl Hpl | sx mx ex Hb];
    unfold finite_double_verified, bits_of_b64;
    cbn [bits_of_binary_float is_finite].
  - rewrite join_bits_extract_exp by lia. reflexivity.
  - change (Z.pow 2 11 - 1) with 2047.
    rewrite join_bits_extract_exp by lia. reflexivity.
  - change (Z.pow 2 11 - 1) with 2047.
    assert (Hpl_rng : 0 <= Z.pos pl < Z.pow 2 52).
    { unfold nan_pl in Hpl. rewrite Z.ltb_lt in Hpl.
      destruct (digits2_pos_bounds pl) as [_ Hlt].
      split; [lia |].
      apply Z.lt_le_trans with (Z.pow 2 (Z.pos (Digits.digits2_pos pl))); [exact Hlt |].
      apply Z.pow_le_mono_r; lia. }
    rewrite join_bits_extract_exp by lia. reflexivity.
  - unfold SpecFloat.bounded in Hb. rewrite andb_true_iff in Hb.
    destruct Hb as [Hcan Hex].
    rewrite Z.leb_le in Hex.
    unfold SpecFloat.canonical_mantissa in Hcan. rewrite Z.eqb_eq in Hcan.
    unfold SpecFloat.fexp, FLT_exp, SpecFloat.emin in Hcan.
    change (52 + 1) with 53 in *.
    change (Z.pow 2 (11 - 1)) with 1024 in *.
    change (3 - 1024 - 53) with (-1074) in *.
    change (Z.pow 2 52) with 4503599627370496.
    change (SpecFloat.emin 53 1024) with (-1074).
    set (d := Z.pos (Digits.digits2_pos mx)) in *.
    assert (Hd_rng : Z.pow 2 (d - 1) <= Z.pos mx < Z.pow 2 d) by apply digits2_pos_bounds.
    assert (Hex_lo : -1074 <= ex) by lia.
    destruct (Z.leb 0 (Z.pos mx - 4503599627370496)) eqn:Hnorm.
    + rewrite Z.leb_le in Hnorm.
      assert (Hd_le : d <= 53).
      { destruct (Z_le_gt_dec d 53); [lia |].
        assert (Hgt : ex + d - 53 > -1074) by lia.
        lia. }
      assert (Hm_lt : Z.pos mx - 4503599627370496 < Z.pow 2 52).
      { assert (Hpow : Z.pow 2 d <= Z.pow 2 53) by (apply Z.pow_le_mono_r; lia).
        change (Z.pow 2 53) with 9007199254740992 in Hpow.
        change (Z.pow 2 52) with 4503599627370496. lia. }
      rewrite join_bits_extract_exp by (change (Z.pow 2 52) with 4503599627370496; lia).
      destruct (Z.eqb (ex - -1074 + 1) 2047) eqn:Heq; [rewrite Z.eqb_eq in Heq; lia | reflexivity].
    + rewrite Z.leb_gt in Hnorm.
      rewrite join_bits_extract_exp by (change (Z.pow 2 52) with 4503599627370496; lia).
      reflexivity.
Qed.

Definition b64_dbl_max : binary64 :=
  B754_finite 53 1024 false 9007199254740991 971 eq_refl.

Theorem refute_finite_double_upstream_dbl_max :
  bits_of_b64 b64_dbl_max = F64_DBL_MAX /\
  is_finite 53 1024 b64_dbl_max = true /\
  finite_double_verified (bits_of_b64 b64_dbl_max) = true /\
  finite_double_upstream (bits_of_b64 b64_dbl_max) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem finite_double_upstream_false_on_seven_binades : forall bits,
  2040 <= f64_exp bits <= 2046 ->
  finite_double_verified bits = true /\
  finite_double_upstream bits = false.
Proof.
  intros bits Hexp.
  unfold finite_double_verified, finite_double_upstream, f64_exp in *.
  split.
  - destruct (Z.eqb (Z.land (Z.shiftr bits 52) 2047) 2047) eqn:Heq;
      [rewrite Z.eqb_eq in Heq; lia | reflexivity].
  - assert (Htop8 : Z.shiftr (Z.land (Z.shiftr bits 48) 32640) 7 = 255).
    { assert (Hshift : Z.shiftr (Z.land (Z.shiftr bits 48) 32640) 7 =
                       Z.shiftr (Z.land (Z.shiftr bits 52) 2047) 3).
      { apply Z.bits_inj'. intros i Hi.
        rewrite !Z.shiftr_spec, !Z.land_spec, !Z.shiftr_spec by lia.
        replace (i + 7 + 48) with (i + 3 + 52) by lia.
        assert (Hmask : Z.testbit 32640 (i + 7) = Z.testbit 2047 (i + 3)).
        { change 32640 with (Z.shiftl 255 7).
          rewrite Z.shiftl_spec by lia.
          replace (i + 7 - 7) with i by lia.
          destruct (Z_lt_ge_dec i 8) as [Hlt | Hge].
          - change 255 with (Z.ones 8). change 2047 with (Z.ones 11).
            rewrite !Z.ones_spec_low by lia. reflexivity.
          - change 255 with (Z.ones 8). change 2047 with (Z.ones 11).
            rewrite !Z.ones_spec_high by lia. reflexivity. }
        rewrite Hmask. reflexivity. }
      rewrite Hshift, Z.shiftr_div_pow2 by lia.
      change (Z.pow 2 3) with 8.
      symmetry. apply Z.div_unique with (r := Z.land (Z.shiftr bits 52) 2047 - 2040); lia. }
    rewrite Htop8. reflexivity.
Qed.

(** float.h & complex.h models *)
Definition flt64_mant_dig_upstream : Z := 64.
Definition flt64_mant_dig_verified : Z := 53.

Inductive float_macro_id : Type :=
| FM_FLT_MAX
| FM_FLT_MIN
| FM_FLT_EPSILON
| FM_FLT_TRUE_MIN
| FM_DBL_MAX.

Definition float_macro_kind_upstream (_ : float_macro_id) : c_float_kind :=
  CFKDouble.

Definition float_macro_kind_verified (m : float_macro_id) : c_float_kind :=
  match m with
  | FM_DBL_MAX => CFKDouble
  | FM_FLT_MAX | FM_FLT_MIN | FM_FLT_EPSILON | FM_FLT_TRUE_MIN => CFKFloat
  end.

Definition complex_h_supported : bool := false.

Theorem refute_flt64_mant_dig_upstream :
  flt64_mant_dig_upstream <> 53 /\
  flt64_mant_dig_verified = 53.
Proof.
  unfold flt64_mant_dig_upstream, flt64_mant_dig_verified. split; lia.
Qed.

Theorem refute_flt_macro_size_upstream : forall m,
  m <> FM_DBL_MAX ->
  c_float_size (float_macro_kind_upstream m) = 8 /\
  c_float_size (float_macro_kind_verified m) = 4.
Proof.
  intros [] H; try contradiction; split; reflexivity.
Qed.

(** ** 7. KSA-FENV-01 (#383): fenv.h / fenv.c Sentinel, Assigns, and Masking *)

Definition FE_ALL_EXCEPT : Z := 255.
Definition FE_DIVBYZERO : Z := 4.
Definition FE_DEFAULT_STATE : Z := 0.

Inductive fenv_ptr : Type :=
| FenvDflSentinel
| FenvValidPtr (env_val : Z)
| FenvNullPtr.

Definition fesetenv_upstream (p : fenv_ptr) : ksa_res Z :=
  match p with
  | FenvValidPtr v => KOk v
  | FenvDflSentinel => KErr KErrCrash
  | FenvNullPtr => KErr KErrCrash
  end.

Definition fesetenv_verified (p : fenv_ptr) : ksa_res Z :=
  match p with
  | FenvValidPtr v => KOk v
  | FenvDflSentinel => KOk FE_DEFAULT_STATE
  | FenvNullPtr => KErr KErrCrash
  end.

Definition feupdateenv_upstream (cur : Z) (p : fenv_ptr) : ksa_res Z :=
  match p with
  | FenvValidPtr v => KOk (Z.lor v (Z.land cur FE_ALL_EXCEPT))
  | FenvDflSentinel => KErr KErrCrash
  | FenvNullPtr => KErr KErrCrash
  end.

Definition feupdateenv_verified (cur : Z) (p : fenv_ptr) : ksa_res Z :=
  match p with
  | FenvValidPtr v => KOk (Z.lor v (Z.land cur FE_ALL_EXCEPT))
  | FenvDflSentinel => KOk (Z.lor FE_DEFAULT_STATE (Z.land cur FE_ALL_EXCEPT))
  | FenvNullPtr => KErr KErrCrash
  end.

Definition feraiseexcept_assigns_upstream : zone := [].
Definition feraiseexcept_assigns_verified : zone := [mk_byte_range LOC_FENV_STATE 0 4].

Definition feraiseexcept_step (cur excepts : Z) : Z :=
  Z.lor cur (Z.land excepts FE_ALL_EXCEPT).

Definition mem_write_fenv (s : mem_state) (v : Z) : mem_state :=
  fun b off =>
    if Z.eqb b LOC_FENV_STATE && Z.eqb off 0 then Some v else s b off.

Definition fetestexcept_upstream (hw_state _ : Z) : Z :=
  Z.land FE_ALL_EXCEPT hw_state.

Definition fetestexcept_verified (hw_state excepts : Z) : Z :=
  Z.land (Z.land FE_ALL_EXCEPT hw_state) excepts.

Theorem refute_fesetenv_upstream_dfl :
  fesetenv_upstream FenvDflSentinel = KErr KErrCrash /\
  fesetenv_verified FenvDflSentinel = KOk FE_DEFAULT_STATE.
Proof.
  split; reflexivity.
Qed.

Theorem refute_feupdateenv_upstream_dfl : forall cur,
  feupdateenv_upstream cur FenvDflSentinel = KErr KErrCrash /\
  feupdateenv_verified cur FenvDflSentinel =
    KOk (Z.lor FE_DEFAULT_STATE (Z.land cur FE_ALL_EXCEPT)).
Proof.
  intro cur. split; reflexivity.
Qed.

Theorem refute_feraiseexcept_assigns_upstream :
  let s1 : mem_state := fun b off =>
    if Z.eqb b LOC_FENV_STATE && Z.eqb off 0 then Some FE_DEFAULT_STATE else None in
  let v_new := feraiseexcept_step FE_DEFAULT_STATE FE_DIVBYZERO in
  let s2 := mem_write_fenv s1 v_new in
  v_new = FE_DIVBYZERO /\ ~ frame_sound feraiseexcept_assigns_upstream s1 s2.
Proof.
  simpl. split; [reflexivity |].
  intro Hframe.
  specialize (Hframe LOC_FENV_STATE 0 eq_refl).
  unfold mem_write_fenv, LOC_FENV_STATE in Hframe. simpl in Hframe.
  inversion Hframe.
Qed.

Theorem feraiseexcept_assigns_verified_sound : forall s v,
  frame_sound feraiseexcept_assigns_verified s (mem_write_fenv s v).
Proof.
  intros s v b off Hnot.
  unfold feraiseexcept_assigns_verified, zone_mem, in_byte_range in Hnot. simpl in Hnot.
  rewrite orb_false_r in Hnot.
  unfold mem_write_fenv.
  destruct (Z.eqb b LOC_FENV_STATE) eqn:Hb; [| reflexivity].
  destruct (Z.eqb off 0) eqn:Hoff; [| reflexivity].
  apply Z.eqb_eq in Hoff. subst off.
  simpl in Hnot. discriminate.
Qed.

Theorem fetestexcept_verified_zero : forall hw_state,
  fetestexcept_verified hw_state 0 = 0.
Proof.
  intro hw_state. unfold fetestexcept_verified. apply Z.land_0_r.
Qed.

Theorem fetestexcept_verified_masked : forall hw_state excepts,
  Z.land (fetestexcept_verified hw_state excepts) excepts =
  fetestexcept_verified hw_state excepts.
Proof.
  intros hw_state excepts. unfold fetestexcept_verified.
  rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
Qed.

Theorem refute_fetestexcept_upstream_zero :
  fetestexcept_upstream 1 0 = 1 /\ fetestexcept_verified 1 0 = 0.
Proof.
  split; reflexivity.
Qed.

(** ** 8. KSA-ATOMIC-01 (#384): stdatomic.h / stdatomic.c & __fc_gcc_builtins.h *)

(** 8a. atomic_load signedness preservation *)
Definition atomic_load_upstream (k : c_int_kind) (raw_bits : Z) : Z :=
  Z.land raw_bits (Z.pow 2 (c_int_bits k) - 1).

Definition atomic_load_verified (k : c_int_kind) (raw_bits : Z) : Z :=
  let bits := c_int_bits k in
  let u := Z.land raw_bits (Z.pow 2 bits - 1) in
  if c_int_signed k then
    if Z.leb (Z.pow 2 (bits - 1)) u then u - Z.pow 2 bits else u
  else u.

Theorem atomic_load_verified_in_range : forall k raw_bits,
  c_int_in_range k (atomic_load_verified k raw_bits) = true.
Proof.
  intros k raw_bits.
  rewrite c_int_in_range_iff.
  unfold atomic_load_verified, c_int_min, c_int_max.
  assert (Hbits : 1 <= c_int_bits k) by (destruct k; simpl; lia).
  assert (Hu : 0 <= Z.land raw_bits (Z.pow 2 (c_int_bits k) - 1) < Z.pow 2 (c_int_bits k)).
  { replace (Z.pow 2 (c_int_bits k) - 1) with (Z.ones (c_int_bits k))
      by (unfold Z.ones; rewrite Z.shiftl_1_l; reflexivity).
    rewrite Z.land_ones by lia.
    apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
  assert (Hpow_split : Z.pow 2 (c_int_bits k) = 2 * Z.pow 2 (c_int_bits k - 1)).
  { replace (c_int_bits k) with (1 + (c_int_bits k - 1)) at 1 by lia.
    rewrite Z.pow_add_r by lia. reflexivity. }
  destruct k; cbn [c_int_signed];
    try (destruct (Z.leb _ _) eqn:Hle; [rewrite Z.leb_le in Hle | rewrite Z.leb_gt in Hle]);
    try lia.
  - change (c_int_bits CIKBool) with 1 in *.
    change (Z.pow 2 1) with 2 in *. lia.
Qed.

Theorem refute_atomic_load_upstream_signed :
  atomic_load_upstream CIKInt 4294967295 = 4294967295 /\
  Z.ltb (atomic_load_upstream CIKInt 4294967295) 0 = false /\
  atomic_load_verified CIKInt 4294967295 = -1 /\
  Z.ltb (atomic_load_verified CIKInt 4294967295) 0 = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** 8b. atomic_store pointee size vs pointer size and single evaluation of obj *)
Definition atomic_store_size_upstream (ptr_sz _ : Z) : Z := ptr_sz.
Definition atomic_store_size_verified (_ obj_sz : Z) : Z := obj_sz.

(** Returns (final_ptr_index, written_slot_index) for atomic_store(p++, val). *)
Definition atomic_store_postinc_upstream (idx : Z) : Z * Z := (idx + 2, idx + 1).
Definition atomic_store_postinc_verified (idx : Z) : Z * Z := (idx + 1, idx).

Theorem refute_atomic_store_size_upstream :
  atomic_store_size_upstream 8 1 = 8 /\
  atomic_store_size_verified 8 1 = 1 /\
  in_byte_range 10 4 (mk_byte_range 10 0 (atomic_store_size_upstream 8 1)) = true /\
  in_byte_range 10 4 (mk_byte_range 10 0 (atomic_store_size_verified 8 1)) = false.
Proof.
  repeat split; reflexivity.
Qed.

Theorem atomic_store_size_verified_no_clobber : forall base ptr_sz obj_sz off,
  obj_sz <= off ->
  in_byte_range base off (mk_byte_range base 0 (atomic_store_size_verified ptr_sz obj_sz)) = false.
Proof.
  intros base ptr_sz obj_sz off Hoff.
  unfold atomic_store_size_verified, in_byte_range. simpl.
  destruct (Z.ltb off obj_sz) eqn:Hlt; [rewrite Z.ltb_lt in Hlt; lia |].
  rewrite andb_false_r. reflexivity.
Qed.

Theorem refute_atomic_store_postinc_upstream :
  atomic_store_postinc_upstream 0 = (2, 1) /\
  atomic_store_postinc_verified 0 = (1, 0).
Proof.
  split; reflexivity.
Qed.

(** 8c. atomic_flag_test_and_set \from dependencies *)
Inductive flag_dep : Type :=
| DepPtrAddr
| DepPointeeVal.

Definition flag_test_and_set_from_upstream : list flag_dep := [DepPtrAddr].
Definition flag_test_and_set_from_verified : list flag_dep := [DepPtrAddr; DepPointeeVal].

Theorem refute_flag_from_upstream :
  ~ In DepPointeeVal flag_test_and_set_from_upstream /\
  In DepPointeeVal flag_test_and_set_from_verified.
Proof.
  simpl. split.
  - intros [H | H]; [discriminate | exact H].
  - right. left. reflexivity.
Qed.

(** 8d. Big-endian CAS desired byte-offset extraction (stdatomic.c:79-108) *)
Definition u64_byte (v shift : Z) : Z :=
  Z.land (Z.shiftr v shift) 255.

Definition u64_to_be_bytes (v : Z) : list Z :=
  [u64_byte v 56; u64_byte v 48; u64_byte v 40; u64_byte v 32;
   u64_byte v 24; u64_byte v 16; u64_byte v 8;  u64_byte v 0].

Fixpoint be_bytes_to_z_acc (acc : Z) (bs : list Z) : Z :=
  match bs with
  | [] => acc
  | b :: rest => be_bytes_to_z_acc (acc * 256 + b) rest
  end.

Definition be_bytes_to_z (bs : list Z) : Z :=
  be_bytes_to_z_acc 0 bs.

Definition be_cas_desired_bytes_upstream (desired : Z) (obj_sz : nat) : list Z :=
  firstn obj_sz (u64_to_be_bytes desired).

Definition be_cas_desired_bytes_verified (desired : Z) (obj_sz : nat) : list Z :=
  skipn (8 - obj_sz)%nat (u64_to_be_bytes desired).

Theorem refute_be_cas_upstream_u32 :
  be_bytes_to_z (be_cas_desired_bytes_upstream 2 4%nat) = 0 /\
  be_bytes_to_z (be_cas_desired_bytes_verified 2 4%nat) = 2.
Proof.
  vm_compute. split; reflexivity.
Qed.

Lemma byte_decomp_step : forall v k,
  0 <= k ->
  Z.land (Z.shiftr v (8 * k)) 255 = (v / Z.pow 2 (8 * k)) mod 256.
Proof.
  intros v k Hk.
  rewrite Z.shiftr_div_pow2 by lia.
  change 255 with (Z.ones 8).
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.

Theorem be_cas_verified_u32_exact : forall v,
  0 <= v < Z.pow 2 32 ->
  be_bytes_to_z (be_cas_desired_bytes_verified v 4%nat) = v.
Proof.
  intros v Hv.
  unfold be_cas_desired_bytes_verified, u64_to_be_bytes, be_bytes_to_z.
  cbn [skipn Nat.sub be_bytes_to_z_acc]. unfold u64_byte.
  assert (H0 : Z.land (Z.shiftr v 0) 255 = v mod 256).
  { rewrite Z.shiftr_0_r. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
  assert (H8 : Z.land (Z.shiftr v 8) 255 = (v / 256) mod 256).
  { exact (byte_decomp_step v 1 ltac:(lia)). }
  assert (H16 : Z.land (Z.shiftr v 16) 255 = (v / 65536) mod 256).
  { exact (byte_decomp_step v 2 ltac:(lia)). }
  assert (H24 : Z.land (Z.shiftr v 24) 255 = (v / 16777216) mod 256).
  { exact (byte_decomp_step v 3 ltac:(lia)). }
  rewrite H0, H8, H16, H24.
  assert (Hq1 : v = 256 * (v / 256) + v mod 256) by (apply Z.div_mod; lia).
  assert (Hq2 : v / 256 = 256 * ((v / 256) / 256) + (v / 256) mod 256) by (apply Z.div_mod; lia).
  assert (Hq3 : v / 65536 = 256 * ((v / 65536) / 256) + (v / 65536) mod 256) by (apply Z.div_mod; lia).
  assert (Hd2 : (v / 256) / 256 = v / 65536) by (rewrite Z.div_div by lia; reflexivity).
  assert (Hd3 : (v / 65536) / 256 = v / 16777216) by (rewrite Z.div_div by lia; reflexivity).
  assert (Htop : (v / 16777216) mod 256 = v / 16777216).
  { apply Z.mod_small.
    split; [apply Z.div_pos; lia |].
    apply Z.div_lt_upper_bound; [lia |].
    change (Z.pow 2 32) with 4294967296 in Hv. lia. }
  rewrite Htop. lia.
Qed.

Theorem be_cas_verified_u8_u16_exact :
  (forall v, 0 <= v < 256 ->
     be_bytes_to_z (be_cas_desired_bytes_verified v 1%nat) = v) /\
  (forall v, 0 <= v < 65536 ->
     be_bytes_to_z (be_cas_desired_bytes_verified v 2%nat) = v).
Proof.
  split; intros v Hv;
    unfold be_cas_desired_bytes_verified, u64_to_be_bytes, be_bytes_to_z;
    cbn [skipn Nat.sub be_bytes_to_z_acc]; unfold u64_byte.
  - rewrite Z.shiftr_0_r. change 255 with (Z.ones 8).
    rewrite Z.land_ones by lia.
    change (Z.pow 2 8) with 256. rewrite Z.mod_small by lia. lia.
  - assert (H0 : Z.land (Z.shiftr v 0) 255 = v mod 256).
    { rewrite Z.shiftr_0_r. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
    assert (H8 : Z.land (Z.shiftr v 8) 255 = (v / 256) mod 256).
    { exact (byte_decomp_step v 1 ltac:(lia)). }
    rewrite H0, H8.
    assert (Htop : (v / 256) mod 256 = v / 256).
    { apply Z.mod_small. split; [apply Z.div_pos; lia |].
      apply Z.div_lt_upper_bound; lia. }
    assert (Hq : v = 256 * (v / 256) + v mod 256) by (apply Z.div_mod; lia).
    rewrite Htop. lia.
Qed.

(** 8e. __atomic_fetch_sub_8 symbol resolution (__fc_gcc_builtins.h:718) *)
(* ASCII bytes for "__atomic_fetch_sub_8" and typo "__atomic_fetch_sub__8". *)
Definition sym_atomic_fetch_sub_8_expected : bstring :=
  [95; 95; 97; 116; 111; 109; 105; 99; 95; 102; 101; 116; 99; 104; 95; 115; 117; 98; 95; 56].

Definition sym_atomic_fetch_sub_8_upstream : bstring :=
  [95; 95; 97; 116; 111; 109; 105; 99; 95; 102; 101; 116; 99; 104; 95; 115; 117; 98; 95; 95; 56].

Definition gcc_atomic_fetch_sub_syms_upstream : list bstring :=
  [sym_atomic_fetch_sub_8_upstream].

Definition gcc_atomic_fetch_sub_syms_verified : list bstring :=
  [sym_atomic_fetch_sub_8_expected].

Fixpoint bstring_mem (s : bstring) (xs : list bstring) : bool :=
  match xs with
  | [] => false
  | y :: ys => bstring_eqb s y || bstring_mem s ys
  end.

Definition resolve_gcc_atomic_symbol_upstream (sym : bstring) : bool :=
  bstring_mem sym gcc_atomic_fetch_sub_syms_upstream.

Definition resolve_gcc_atomic_symbol_verified (sym : bstring) : bool :=
  bstring_mem sym gcc_atomic_fetch_sub_syms_verified.

Theorem refute_atomic_fetch_sub_8_upstream :
  resolve_gcc_atomic_symbol_upstream sym_atomic_fetch_sub_8_expected = false /\
  resolve_gcc_atomic_symbol_verified sym_atomic_fetch_sub_8_expected = true.
Proof.
  vm_compute. split; reflexivity.
Qed.
