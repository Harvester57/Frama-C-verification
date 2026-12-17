(** Formal bridge anchoring [Fval_core] abstract transfer functions directly to
    upstream CompCert 3.18 [compcert.lib.Floats] and [compcert.lib.IEEE754_extra]
    C99 IEEE-754 floating-point semantics across both [Floats.Float]
    (IEEE-754 binary64, [Binary.binary_float 53 1024]) and [Floats.Float32]
    (IEEE-754 binary32, [Binary.binary_float 24 128]).

    All 48 top-level soundness theorems connect payload-bearing CompCert values
    via [gamma_cc64 v x := gamma v (Binary.B2BSN 53 1024 x)] and
    [gamma_cc32 v x := gamma v (Binary.B2BSN 24 128 x)]:
    - 14 forward arithmetic theorems ([neg], [abs], [sqrt], [add], [sub], [mul],
      [div] for [Float] and [Float32])
    - 6 comparison theorems ([forward_comp], [backward_comp_left_true],
      [backward_comp_left_false] across all 6 CompCert [Integers.comparison] ops)
    - 4 backward arithmetic theorems ([backward_add], [backward_sub])
    - 8 precision-conversion theorems ([Float.of_single], [Float.to_single],
      [Float32.of_double], [Float32.to_double] for [forward_cast] and [backward_cast])
    - 16 C99 §6.3.1.4 integer conversion theorems ([of_int], [of_intu], [of_long],
      [of_longu], [to_int], [to_intu], [to_long], [to_longu] with exact [to_* = Some n]
      undefined-behavior guards against CompCert [Integers.Int] and [Integers.Int64]). *)

From Stdlib Require Import ZArith Lia Bool Eqdep_dec.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN IEEE754.Bits.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Import Integers Floats IEEE754_extra.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast FvalExt FvalBits FvalApi.

Open Scope Z_scope.

(** Concrete interpretations of [fval] at upstream CompCert payload-bearing floats. *)

Definition gamma_cc64 (v : fval (prec_of Double) (emax_of Double)) (x : float) : Prop :=
  gamma v (Binary.B2BSN (prec_of Double) (emax_of Double) x).

Definition gamma_cc32 (v : fval (prec_of Single) (emax_of Single)) (x : float32) : Prop :=
  gamma v (Binary.B2BSN (prec_of Single) (emax_of Single) x).

Definition cc_to_rel (c : Integers.comparison) : relation :=
  match c with
  | Ceq => Eq
  | Cne => Ne
  | Clt => Lt
  | Cle => Le
  | Cgt => Gt
  | Cge => Ge
  end.

(** ========================================================================= *)
(** Part 0: Proof-irrelevance-free UIP on [Datatypes.comparison] and          *)
(**         [Binary.B2BSN] homomorphism lemmas for upstream CompCert 3.18     *)
(** ========================================================================= *)

Lemma comparison_eq_dec : forall x y : Datatypes.comparison, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Lemma prec_gt_0_uip : forall prec (H1 H2 : FLX.Prec_gt_0 prec), H1 = H2.
Proof.
  intros prec H1 H2.
  apply (UIP_dec comparison_eq_dec).
Qed.

Lemma prec_lt_emax_uip : forall prec emax (H1 H2 : Prec_lt_emax prec emax), H1 = H2.
Proof.
  intros prec emax H1 H2.
  apply (UIP_dec comparison_eq_dec).
Qed.

Lemma B2BSN_Bopp : forall prec emax opp_nan (x : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (Binary.Bopp prec emax opp_nan x) =
  flt_neg prec emax (Binary.B2BSN prec emax x).
Proof.
  intros prec emax opp_nan [s | s | s pl H | s m e H]; reflexivity.
Qed.

Lemma B2BSN_Babs : forall prec emax abs_nan (x : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (Binary.Babs prec emax abs_nan x) =
  flt_abs prec emax (Binary.B2BSN prec emax x).
Proof.
  intros prec emax abs_nan [s | s | s pl H | s m e H]; reflexivity.
Qed.

Lemma B2BSN_Bsqrt : forall prec emax
  (Hp1 : FLX.Prec_gt_0 prec) (Hm1 : Prec_lt_emax prec emax)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  sqrt_nan m (x : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (@Binary.Bsqrt prec emax Hp1 Hm1 sqrt_nan m x) =
  flt_sqrt prec emax Hprec Hmax m (Binary.B2BSN prec emax x).
Proof.
  intros prec emax Hp1 Hm1 Hprec Hmax sqrt_nan m x.
  rewrite (prec_gt_0_uip prec Hp1 (prec_gt_0_of_gt_1 prec Hprec)).
  rewrite (prec_lt_emax_uip prec emax Hm1 (prec_lt_emax_of_lt prec emax Hmax)).
  unfold Binary.Bsqrt, flt_sqrt.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bplus : forall prec emax
  (Hp1 : FLX.Prec_gt_0 prec) (Hm1 : Prec_lt_emax prec emax)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  plus_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (@Binary.Bplus prec emax Hp1 Hm1 plus_nan m x y) =
  flt_add prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hp1 Hm1 Hprec Hmax plus_nan m x y.
  rewrite (prec_gt_0_uip prec Hp1 (prec_gt_0_of_gt_1 prec Hprec)).
  rewrite (prec_lt_emax_uip prec emax Hm1 (prec_lt_emax_of_lt prec emax Hmax)).
  unfold Binary.Bplus, flt_add.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bminus : forall prec emax
  (Hp1 : FLX.Prec_gt_0 prec) (Hm1 : Prec_lt_emax prec emax)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  minus_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (@Binary.Bminus prec emax Hp1 Hm1 minus_nan m x y) =
  flt_sub prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hp1 Hm1 Hprec Hmax minus_nan m x y.
  rewrite (prec_gt_0_uip prec Hp1 (prec_gt_0_of_gt_1 prec Hprec)).
  rewrite (prec_lt_emax_uip prec emax Hm1 (prec_lt_emax_of_lt prec emax Hmax)).
  unfold Binary.Bminus, flt_sub.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bmult : forall prec emax
  (Hp1 : FLX.Prec_gt_0 prec) (Hm1 : Prec_lt_emax prec emax)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  mult_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (@Binary.Bmult prec emax Hp1 Hm1 mult_nan m x y) =
  flt_mul prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hp1 Hm1 Hprec Hmax mult_nan m x y.
  rewrite (prec_gt_0_uip prec Hp1 (prec_gt_0_of_gt_1 prec Hprec)).
  rewrite (prec_lt_emax_uip prec emax Hm1 (prec_lt_emax_of_lt prec emax Hmax)).
  unfold Binary.Bmult, flt_mul.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma B2BSN_Bdiv : forall prec emax
  (Hp1 : FLX.Prec_gt_0 prec) (Hm1 : Prec_lt_emax prec emax)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  div_nan m (x y : Binary.binary_float prec emax),
  Binary.B2BSN prec emax (@Binary.Bdiv prec emax Hp1 Hm1 div_nan m x y) =
  flt_div prec emax Hprec Hmax m
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax Hp1 Hm1 Hprec Hmax div_nan m x y.
  rewrite (prec_gt_0_uip prec Hp1 (prec_gt_0_of_gt_1 prec Hprec)).
  rewrite (prec_lt_emax_uip prec emax Hm1 (prec_lt_emax_of_lt prec emax Hmax)).
  unfold Binary.Bdiv, flt_div.
  apply Binary.B2BSN_BSN2B.
Qed.

Lemma cmp_of_comparison_eq_flt_rel_eval : forall prec emax c
  (x y : Binary.binary_float prec emax),
  Floats.cmp_of_comparison c (Binary.Bcompare prec emax x y) =
  flt_rel_eval prec emax (cc_to_rel c)
    (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof.
  intros prec emax c x y.
  unfold Floats.cmp_of_comparison, flt_rel_eval, cc_to_rel.
  change (Binary.Bcompare prec emax x y)
    with (flt_ieee_compare prec emax (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y)).
  destruct (flt_ieee_compare prec emax (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y))
    as [[] |]; destruct c; reflexivity.
Qed.

Lemma B2BSN_Bconv : forall prec1 emax1 prec2 emax2
  (Hp2 : FLX.Prec_gt_0 prec2) (Hm2 : Prec_lt_emax prec2 emax2)
  (Hprec2 : 1 < prec2) (Hmax2 : prec2 < emax2)
  conv_nan md (x : Binary.binary_float prec1 emax1),
  Binary.B2BSN prec2 emax2
    (@IEEE754_extra.Bconv prec1 emax1 prec2 emax2 Hp2 Hm2 conv_nan md x) =
  flt_conv prec1 emax1 prec2 emax2 Hprec2 Hmax2 md (Binary.B2BSN prec1 emax1 x).
Proof.
  intros prec1 emax1 prec2 emax2 Hp2 Hm2 Hprec2 Hmax2 conv_nan md x.
  rewrite (prec_gt_0_uip prec2 Hp2 (prec_gt_0_of_gt_1 prec2 Hprec2)).
  rewrite (prec_lt_emax_uip prec2 emax2 Hm2 (prec_lt_emax_of_lt prec2 emax2 Hmax2)).
  destruct x as [s | s | s pl H | s m e H]; simpl; try reflexivity.
  unfold Binary.binary_normalize.
  apply Binary.B2BSN_BSN2B'.
Qed.

Lemma B2BSN_BofZ : forall prec emax
  (Hp : FLX.Prec_gt_0 prec) (Hm : Prec_lt_emax prec emax)
  (Hprec : 1 < prec) (Hmax : prec < emax) (n : Z),
  Binary.B2BSN prec emax (@IEEE754_extra.BofZ prec emax Hp Hm n) =
  flt_of_Z prec emax Hprec Hmax mode_NE n.
Proof.
  intros prec emax Hp Hm Hprec Hmax n.
  rewrite (prec_gt_0_uip prec Hp (prec_gt_0_of_gt_1 prec Hprec)).
  rewrite (prec_lt_emax_uip prec emax Hm (prec_lt_emax_of_lt prec emax Hmax)).
  unfold IEEE754_extra.BofZ, Binary.binary_normalize, flt_of_Z.
  apply Binary.B2BSN_BSN2B'.
Qed.

Lemma ZofB_eq_flt_trunc_to_Z : forall prec emax (x : Binary.binary_float prec emax),
  IEEE754_extra.ZofB prec emax x = flt_trunc_to_Z prec emax (Binary.B2BSN prec emax x).
Proof.
  intros prec emax [s | s | s pl H | s m e H]; try reflexivity.
  unfold flt_trunc_to_Z, Binary.B2BSN.
  rewrite flt_trunc_to_Z_mag_eq.
  unfold scaled_int_val, IEEE754_extra.ZofB.
  destruct e as [| p | p].
  - f_equal. change (Z.leb 0 0) with true. rewrite Z.pow_0_r, Z.mul_1_r. destruct s; reflexivity.
  - f_equal. change (Z.leb 0 (Z.pos p)) with true.
    change (Zaux.radix_val radix2) with 2.
    change (2 ^ Z.pos p) with (Z.pow_pos 2 p).
    destruct s; unfold Zaux.cond_Zopp; lia.
  - change (Zaux.radix_val radix2) with 2. destruct s; reflexivity.
Qed.

Lemma ZofB_range_spec : forall prec emax (x : Binary.binary_float prec emax) zmin zmax z,
  IEEE754_extra.ZofB_range prec emax x zmin zmax = Some z <->
  (flt_trunc_to_Z prec emax (Binary.B2BSN prec emax x) = Some z /\ zmin <= z <= zmax).
Proof.
  intros prec emax x zmin zmax z.
  unfold IEEE754_extra.ZofB_range.
  rewrite ZofB_eq_flt_trunc_to_Z.
  destruct (flt_trunc_to_Z prec emax (Binary.B2BSN prec emax x)) as [z0|].
  - destruct (Z.leb_spec zmin z0) as [Hlo | Hlo];
    destruct (Z.leb_spec z0 zmax) as [Hhi | Hhi]; simpl;
      split; intro Hz; try discriminate; try (inversion Hz; subst; split; [reflexivity | lia]);
      destruct Hz as [Heq Hrng]; inversion Heq; subst; try lia; reflexivity.
  - split; [discriminate | intros [H _]; discriminate].
Qed.

(** Concrete upstream [Float] and [Float32] homomorphism lemmas. *)

Local Transparent
  Float.neg Float.abs Float.sqrt Float.add Float.sub Float.mul Float.div
  Float.compare Float.cmp Float.of_single Float.to_single
  Float.of_int Float.of_intu Float.of_long Float.of_longu
  Float.to_int Float.to_intu Float.to_long Float.to_longu
  Float32.neg Float32.abs Float32.sqrt Float32.add Float32.sub Float32.mul Float32.div
  Float32.compare Float32.cmp Float32.of_double Float32.to_double
  Float32.of_int Float32.of_intu Float32.of_long Float32.of_longu
  Float32.to_int Float32.to_intu Float32.to_long Float32.to_longu.

Lemma Float_neg_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.neg x) =
  flt_neg (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. unfold Float.neg. apply B2BSN_Bopp. Qed.

Lemma Float_abs_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.abs x) =
  flt_abs (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. unfold Float.abs. apply B2BSN_Babs. Qed.

Lemma Float_sqrt_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.sqrt x) =
  flt_sqrt (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. unfold Float.sqrt. apply B2BSN_Bsqrt. Qed.

Lemma Float_add_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.add x y) =
  flt_add (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. unfold Float.add. apply B2BSN_Bplus. Qed.

Lemma Float_sub_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.sub x y) =
  flt_sub (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. unfold Float.sub. apply B2BSN_Bminus. Qed.

Lemma Float_mul_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.mul x y) =
  flt_mul (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. unfold Float.mul. apply B2BSN_Bmult. Qed.

Lemma Float_div_B2BSN : forall (x y : float),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.div x y) =
  flt_div (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros x y. unfold Float.div. apply B2BSN_Bdiv. Qed.

Lemma Float_cmp_B2BSN : forall c (x y : float),
  Float.cmp c x y =
  flt_rel_eval (prec_of Double) (emax_of Double) (cc_to_rel c)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x)
    (Binary.B2BSN (prec_of Double) (emax_of Double) y).
Proof. intros c x y. unfold Float.cmp, Float.compare. apply cmp_of_comparison_eq_flt_rel_eval. Qed.

Lemma Float_of_single_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_single x) =
  flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. unfold Float.of_single. apply B2BSN_Bconv. Qed.

Lemma Float_to_single_B2BSN : forall (x : float),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float.to_single x) =
  flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Double) (emax_of Double) x).
Proof. intro x. unfold Float.to_single. apply B2BSN_Bconv. Qed.

Lemma Float_of_int_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_int n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int.signed n).
Proof. intro n. unfold Float.of_int. apply B2BSN_BofZ. Qed.

Lemma Float_of_intu_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_intu n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int.unsigned n).
Proof. intro n. unfold Float.of_intu. apply B2BSN_BofZ. Qed.

Lemma Float_of_long_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_long n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int64.signed n).
Proof. intro n. unfold Float.of_long. apply B2BSN_BofZ. Qed.

Lemma Float_of_longu_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Double) (emax_of Double) (Float.of_longu n) =
  flt_of_Z (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE (Int64.unsigned n).
Proof. intro n. unfold Float.of_longu. apply B2BSN_BofZ. Qed.

Lemma Float_to_int_spec : forall (x : float) (n : Int.int),
  Float.to_int x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int.signed n) /\
  Int.min_signed <= Int.signed n <= Int.max_signed.
Proof.
  intros x n H. unfold Float.to_int in H.
  destruct (IEEE754_extra.ZofB_range 53 1024 x Int.min_signed Int.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int.signed_repr by exact Hrng. split; assumption.
Qed.

Lemma Float_to_intu_spec : forall (x : float) (n : Int.int),
  Float.to_intu x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int.unsigned n) /\
  0 <= Int.unsigned n <= Int.max_unsigned.
Proof.
  intros x n H. unfold Float.to_intu in H.
  destruct (IEEE754_extra.ZofB_range 53 1024 x 0 Int.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int.unsigned_repr by exact Hrng. split; assumption.
Qed.

Lemma Float_to_long_spec : forall (x : float) (n : Int64.int),
  Float.to_long x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int64.signed n) /\
  Int64.min_signed <= Int64.signed n <= Int64.max_signed.
Proof.
  intros x n H. unfold Float.to_long in H.
  destruct (IEEE754_extra.ZofB_range 53 1024 x Int64.min_signed Int64.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int64.signed_repr by exact Hrng. split; assumption.
Qed.

Lemma Float_to_longu_spec : forall (x : float) (n : Int64.int),
  Float.to_longu x = Some n ->
  flt_trunc_to_Z (prec_of Double) (emax_of Double)
    (Binary.B2BSN (prec_of Double) (emax_of Double) x) = Some (Int64.unsigned n) /\
  0 <= Int64.unsigned n <= Int64.max_unsigned.
Proof.
  intros x n H. unfold Float.to_longu in H.
  destruct (IEEE754_extra.ZofB_range 53 1024 x 0 Int64.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int64.unsigned_repr by exact Hrng. split; assumption.
Qed.

Lemma Float32_neg_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.neg x) =
  flt_neg (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. unfold Float32.neg. apply B2BSN_Bopp. Qed.

Lemma Float32_abs_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.abs x) =
  flt_abs (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. unfold Float32.abs. apply B2BSN_Babs. Qed.

Lemma Float32_sqrt_B2BSN : forall (x : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.sqrt x) =
  flt_sqrt (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x).
Proof. intro x. unfold Float32.sqrt. apply B2BSN_Bsqrt. Qed.

Lemma Float32_add_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.add x y) =
  flt_add (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. unfold Float32.add. apply B2BSN_Bplus. Qed.

Lemma Float32_sub_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.sub x y) =
  flt_sub (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. unfold Float32.sub. apply B2BSN_Bminus. Qed.

Lemma Float32_mul_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.mul x y) =
  flt_mul (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. unfold Float32.mul. apply B2BSN_Bmult. Qed.

Lemma Float32_div_B2BSN : forall (x y : float32),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.div x y) =
  flt_div (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros x y. unfold Float32.div. apply B2BSN_Bdiv. Qed.

Lemma Float32_cmp_B2BSN : forall c (x y : float32),
  Float32.cmp c x y =
  flt_rel_eval (prec_of Single) (emax_of Single) (cc_to_rel c)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x)
    (Binary.B2BSN (prec_of Single) (emax_of Single) y).
Proof. intros c x y. unfold Float32.cmp, Float32.compare. apply cmp_of_comparison_eq_flt_rel_eval. Qed.

Lemma Float32_of_int_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_int n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int.signed n).
Proof. intro n. unfold Float32.of_int. apply B2BSN_BofZ. Qed.

Lemma Float32_of_intu_B2BSN : forall (n : Int.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_intu n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int.unsigned n).
Proof. intro n. unfold Float32.of_intu. apply B2BSN_BofZ. Qed.

Lemma Float32_of_long_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_long n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int64.signed n).
Proof. intro n. unfold Float32.of_long. apply B2BSN_BofZ. Qed.

Lemma Float32_of_longu_B2BSN : forall (n : Int64.int),
  Binary.B2BSN (prec_of Single) (emax_of Single) (Float32.of_longu n) =
  flt_of_Z (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE (Int64.unsigned n).
Proof. intro n. unfold Float32.of_longu. apply B2BSN_BofZ. Qed.

Lemma Float32_to_int_spec : forall (x : float32) (n : Int.int),
  Float32.to_int x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int.signed n) /\
  Int.min_signed <= Int.signed n <= Int.max_signed.
Proof.
  intros x n H. unfold Float32.to_int in H.
  destruct (IEEE754_extra.ZofB_range 24 128 x Int.min_signed Int.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int.signed_repr by exact Hrng. split; assumption.
Qed.

Lemma Float32_to_intu_spec : forall (x : float32) (n : Int.int),
  Float32.to_intu x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int.unsigned n) /\
  0 <= Int.unsigned n <= Int.max_unsigned.
Proof.
  intros x n H. unfold Float32.to_intu in H.
  destruct (IEEE754_extra.ZofB_range 24 128 x 0 Int.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int.unsigned_repr by exact Hrng. split; assumption.
Qed.

Lemma Float32_to_long_spec : forall (x : float32) (n : Int64.int),
  Float32.to_long x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int64.signed n) /\
  Int64.min_signed <= Int64.signed n <= Int64.max_signed.
Proof.
  intros x n H. unfold Float32.to_long in H.
  destruct (IEEE754_extra.ZofB_range 24 128 x Int64.min_signed Int64.max_signed)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int64.signed_repr by exact Hrng. split; assumption.
Qed.

Lemma Float32_to_longu_spec : forall (x : float32) (n : Int64.int),
  Float32.to_longu x = Some n ->
  flt_trunc_to_Z (prec_of Single) (emax_of Single)
    (Binary.B2BSN (prec_of Single) (emax_of Single) x) = Some (Int64.unsigned n) /\
  0 <= Int64.unsigned n <= Int64.max_unsigned.
Proof.
  intros x n H. unfold Float32.to_longu in H.
  destruct (IEEE754_extra.ZofB_range 24 128 x 0 Int64.max_unsigned)
    as [z|] eqn:Hz; simpl in H; [| discriminate].
  inversion H; subst; clear H.
  apply ZofB_range_spec in Hz. destruct Hz as [Htr Hrng].
  rewrite Int64.unsigned_repr by exact Hrng. split; assumption.
Qed.

(** ========================================================================= *)
(** Part 1: Forward arithmetic bridge (14 theorems: Float + Float32)          *)
(** ========================================================================= *)

Theorem compcert_float_neg_sound : forall v (x : float),
  wf v -> gamma_cc64 v x ->
  gamma_cc64 (FvalApi.neg v) (Float.neg x).
Proof.
  intros v x Hwf Hx. unfold gamma_cc64 in *. rewrite Float_neg_B2BSN.
  apply FvalArith.neg_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float_abs_sound : forall v (x : float),
  wf v -> gamma_cc64 v x ->
  gamma_cc64 (FvalApi.abs Double v) (Float.abs x).
Proof.
  intros v x Hwf Hx. unfold gamma_cc64 in *. rewrite Float_abs_B2BSN.
  apply FvalArith.abs_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float_sqrt_sound : forall v (x : float),
  wf v -> gamma_cc64 v x ->
  gamma_cc64 (FvalApi.sqrt Double v) (Float.sqrt x).
Proof.
  intros v x Hwf Hx. unfold gamma_cc64 in *. rewrite Float_sqrt_B2BSN.
  apply FvalArith.sqrt_sound; assumption.
Qed.

Theorem compcert_float_add_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.add Double v1 v2) (Float.add x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc64 in *. rewrite Float_add_B2BSN.
  apply FvalArith.add_sound; assumption.
Qed.

Theorem compcert_float_sub_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.sub Double v1 v2) (Float.sub x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc64 in *. rewrite Float_sub_B2BSN.
  apply FvalArith.sub_sound; assumption.
Qed.

Theorem compcert_float_mul_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.mul Double v1 v2) (Float.mul x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc64 in *. rewrite Float_mul_B2BSN.
  apply FvalArith.mul_sound; assumption.
Qed.

Theorem compcert_float_div_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.div Double v1 v2) (Float.div x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc64 in *. rewrite Float_div_B2BSN.
  apply FvalArith.div_sound; assumption.
Qed.

Theorem compcert_float32_neg_sound : forall v (x : float32),
  wf v -> gamma_cc32 v x ->
  gamma_cc32 (FvalArith.neg (prec_of Single) (emax_of Single) v) (Float32.neg x).
Proof.
  intros v x Hwf Hx. unfold gamma_cc32 in *. rewrite Float32_neg_B2BSN.
  apply FvalArith.neg_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float32_abs_sound : forall v (x : float32),
  wf v -> gamma_cc32 v x ->
  gamma_cc32 (FvalApi.abs Single v) (Float32.abs x).
Proof.
  intros v x Hwf Hx. unfold gamma_cc32 in *. rewrite Float32_abs_B2BSN.
  apply FvalArith.abs_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float32_sqrt_sound : forall v (x : float32),
  wf v -> gamma_cc32 v x ->
  gamma_cc32 (FvalApi.sqrt Single v) (Float32.sqrt x).
Proof.
  intros v x Hwf Hx. unfold gamma_cc32 in *. rewrite Float32_sqrt_B2BSN.
  apply FvalArith.sqrt_sound; assumption.
Qed.

Theorem compcert_float32_add_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.add Single v1 v2) (Float32.add x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc32 in *. rewrite Float32_add_B2BSN.
  apply FvalArith.add_sound; assumption.
Qed.

Theorem compcert_float32_sub_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.sub Single v1 v2) (Float32.sub x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc32 in *. rewrite Float32_sub_B2BSN.
  apply FvalArith.sub_sound; assumption.
Qed.

Theorem compcert_float32_mul_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.mul Single v1 v2) (Float32.mul x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc32 in *. rewrite Float32_mul_B2BSN.
  apply FvalArith.mul_sound; assumption.
Qed.

Theorem compcert_float32_div_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.div Single v1 v2) (Float32.div x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy. unfold gamma_cc32 in *. rewrite Float32_div_B2BSN.
  apply FvalArith.div_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 2: Forward & backward comparison bridge (6 theorems, all 6 ops)      *)
(** ========================================================================= *)

Theorem compcert_float_forward_comp_sound : forall c v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  (FvalApi.forward_comp (cc_to_rel c) v1 v2 = True -> Float.cmp c x y = true) /\
  (FvalApi.forward_comp (cc_to_rel c) v1 v2 = False -> Float.cmp c x y = false).
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy.
  pose proof (FvalBackward.forward_comp_sound (prec_of Double) (emax_of Double)
                (cc_to_rel c) v1 v2 (prec_of_gt_1 Double) (prec_of_lt_emax Double) H1 H2) as Hs.
  unfold FvalApi.forward_comp, default_prec, default_emax.
  rewrite Float_cmp_B2BSN.
  destruct (FvalBackward.forward_comp (prec_of Double) (emax_of Double) (cc_to_rel c) v1 v2).
  - split; [intros _; apply Hs; assumption | discriminate].
  - split; [discriminate | intros _; apply Hs; assumption].
  - split; discriminate.
Qed.

Theorem compcert_float_backward_comp_left_true_sound : forall c v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  Float.cmp c x y = true ->
  exists v1', FvalApi.backward_comp_left_true (cc_to_rel c) Double v1 v2 = Value v1' /\
              gamma_cc64 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_true_sound with
    (y := Binary.B2BSN (prec_of Double) (emax_of Double) y); assumption.
Qed.

Theorem compcert_float_backward_comp_left_false_sound : forall c v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  Float.cmp c x y = false ->
  exists v1', FvalApi.backward_comp_left_false (cc_to_rel c) Double v1 v2 = Value v1' /\
              gamma_cc64 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_false_sound with
    (y := Binary.B2BSN (prec_of Double) (emax_of Double) y); assumption.
Qed.

Theorem compcert_float32_forward_comp_sound : forall c v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  (FvalBackward.forward_comp (prec_of Single) (emax_of Single) (cc_to_rel c) v1 v2 = True ->
   Float32.cmp c x y = true) /\
  (FvalBackward.forward_comp (prec_of Single) (emax_of Single) (cc_to_rel c) v1 v2 = False ->
   Float32.cmp c x y = false).
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy.
  pose proof (FvalBackward.forward_comp_sound (prec_of Single) (emax_of Single)
                (cc_to_rel c) v1 v2 (prec_of_gt_1 Single) (prec_of_lt_emax Single) H1 H2) as Hs.
  rewrite Float32_cmp_B2BSN.
  destruct (FvalBackward.forward_comp (prec_of Single) (emax_of Single) (cc_to_rel c) v1 v2).
  - split; [intros _; apply Hs; assumption | discriminate].
  - split; [discriminate | intros _; apply Hs; assumption].
  - split; discriminate.
Qed.

Theorem compcert_float32_backward_comp_left_true_sound : forall c v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  Float32.cmp c x y = true ->
  exists v1', FvalApi.backward_comp_left_true (cc_to_rel c) Single v1 v2 = Value v1' /\
              gamma_cc32 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float32_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_true_sound with
    (y := Binary.B2BSN (prec_of Single) (emax_of Single) y); assumption.
Qed.

Theorem compcert_float32_backward_comp_left_false_sound : forall c v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  Float32.cmp c x y = false ->
  exists v1', FvalApi.backward_comp_left_false (cc_to_rel c) Single v1 v2 = Value v1' /\
              gamma_cc32 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float32_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_false_sound with
    (y := Binary.B2BSN (prec_of Single) (emax_of Single) y); assumption.
Qed.

(** ========================================================================= *)
(** Part 3: Backward addition & subtraction bridge (4 theorems)               *)
(** ========================================================================= *)

Theorem compcert_float_backward_add_sound : forall left right result (x y : float),
  wf left -> wf right -> wf result ->
  gamma_cc64 left x -> gamma_cc64 right y ->
  gamma_cc64 result (Float.add x y) ->
  exists l' r',
    FvalApi.backward_add Double left right result = Value (l', r') /\
    gamma_cc64 l' x /\ gamma_cc64 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc64 in *. rewrite Float_add_B2BSN in Hz.
  apply FvalBackward.backward_add_sound; assumption.
Qed.

Theorem compcert_float_backward_sub_sound : forall left right result (x y : float),
  wf left -> wf right -> wf result ->
  gamma_cc64 left x -> gamma_cc64 right y ->
  gamma_cc64 result (Float.sub x y) ->
  exists l' r',
    FvalApi.backward_sub Double left right result = Value (l', r') /\
    gamma_cc64 l' x /\ gamma_cc64 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc64 in *. rewrite Float_sub_B2BSN in Hz.
  apply FvalBackward.backward_sub_sound; assumption.
Qed.

Theorem compcert_float32_backward_add_sound : forall left right result (x y : float32),
  wf left -> wf right -> wf result ->
  gamma_cc32 left x -> gamma_cc32 right y ->
  gamma_cc32 result (Float32.add x y) ->
  exists l' r',
    FvalApi.backward_add Single left right result = Value (l', r') /\
    gamma_cc32 l' x /\ gamma_cc32 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc32 in *. rewrite Float32_add_B2BSN in Hz.
  apply FvalBackward.backward_add_sound; assumption.
Qed.

Theorem compcert_float32_backward_sub_sound : forall left right result (x y : float32),
  wf left -> wf right -> wf result ->
  gamma_cc32 left x -> gamma_cc32 right y ->
  gamma_cc32 result (Float32.sub x y) ->
  exists l' r',
    FvalApi.backward_sub Single left right result = Value (l', r') /\
    gamma_cc32 l' x /\ gamma_cc32 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc32 in *. rewrite Float32_sub_B2BSN in Hz.
  apply FvalBackward.backward_sub_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 4: Float <-> Float32 conversion bridge (8 theorems: forward+backward)*)
(** ========================================================================= *)

Theorem compcert_float_of_single_forward_sound : forall v (x : float32),
  gamma_cc32 v x ->
  gamma_cc64 (FvalApi.forward_cast Single Double v) (Float.of_single x).
Proof.
  intros v x Hx. unfold gamma_cc64, gamma_cc32 in *. rewrite Float_of_single_B2BSN.
  apply (FvalApi.forward_cast_sound Single Double v
           (Binary.B2BSN (prec_of Single) (emax_of Single) x) Hx).
Qed.

Theorem compcert_float_of_single_backward_sound : forall v (x : float32),
  wf v ->
  gamma_cc64 v (Float.of_single x) ->
  exists v', FvalApi.backward_cast Single Double v = Value v' /\ gamma_cc32 v' x.
Proof.
  intros v x Hwf Hx. unfold gamma_cc64, gamma_cc32 in *. rewrite Float_of_single_B2BSN in Hx.
  apply (FvalApi.backward_cast_sound Single Double v
           (Binary.B2BSN (prec_of Single) (emax_of Single) x) Hwf Hx).
Qed.

Theorem compcert_float_to_single_forward_sound : forall v (x : float),
  gamma_cc64 v x ->
  gamma_cc32 (FvalApi.forward_cast Double Single v) (Float.to_single x).
Proof.
  intros v x Hx. unfold gamma_cc64, gamma_cc32 in *. rewrite Float_to_single_B2BSN.
  apply (FvalApi.forward_cast_sound Double Single v
           (Binary.B2BSN (prec_of Double) (emax_of Double) x) Hx).
Qed.

Theorem compcert_float_to_single_backward_sound : forall v (x : float),
  wf v ->
  gamma_cc32 v (Float.to_single x) ->
  exists v', FvalApi.backward_cast Double Single v = Value v' /\ gamma_cc64 v' x.
Proof.
  intros v x Hwf Hx. unfold gamma_cc64, gamma_cc32 in *. rewrite Float_to_single_B2BSN in Hx.
  apply (FvalApi.backward_cast_sound Double Single v
           (Binary.B2BSN (prec_of Double) (emax_of Double) x) Hwf Hx).
Qed.

Theorem compcert_float32_of_double_forward_sound : forall v (x : float),
  gamma_cc64 v x ->
  gamma_cc32 (FvalApi.forward_cast Double Single v) (Float32.of_double x).
Proof.
  intros v x Hx. apply compcert_float_to_single_forward_sound. exact Hx.
Qed.

Theorem compcert_float32_of_double_backward_sound : forall v (x : float),
  wf v ->
  gamma_cc32 v (Float32.of_double x) ->
  exists v', FvalApi.backward_cast Double Single v = Value v' /\ gamma_cc64 v' x.
Proof.
  intros v x Hwf Hx. apply compcert_float_to_single_backward_sound; assumption.
Qed.

Theorem compcert_float32_to_double_forward_sound : forall v (x : float32),
  gamma_cc32 v x ->
  gamma_cc64 (FvalApi.forward_cast Single Double v) (Float32.to_double x).
Proof.
  intros v x Hx. apply compcert_float_of_single_forward_sound. exact Hx.
Qed.

Theorem compcert_float32_to_double_backward_sound : forall v (x : float32),
  wf v ->
  gamma_cc64 v (Float32.to_double x) ->
  exists v', FvalApi.backward_cast Single Double v = Value v' /\ gamma_cc32 v' x.
Proof.
  intros v x Hwf Hx. apply compcert_float_of_single_backward_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 5: C99 §6.3.1.4 Integer <-> Float conversion bridge (16 theorems)    *)
(** ========================================================================= *)

Theorem compcert_float_of_int_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.signed n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_int n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc64. rewrite Float_of_int_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_of_intu_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.unsigned n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_intu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc64. rewrite Float_of_intu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_of_long_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.signed n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_long n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc64. rewrite Float_of_long_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_of_longu_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.unsigned n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_longu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc64. rewrite Float_of_longu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_to_int_sound : forall v (x : float) (n : Int.int),
  wf v -> gamma_cc64 v x ->
  Float.to_int x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double true 32 v = Value (lo, hi) /\
    lo <= Int.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_int_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float_to_intu_sound : forall v (x : float) (n : Int.int),
  wf v -> gamma_cc64 v x ->
  Float.to_intu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double false 32 v = Value (lo, hi) /\
    lo <= Int.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_intu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float_to_long_sound : forall v (x : float) (n : Int64.int),
  wf v -> gamma_cc64 v x ->
  Float.to_long x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double true 64 v = Value (lo, hi) /\
    lo <= Int64.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_long_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float_to_longu_sound : forall v (x : float) (n : Int64.int),
  wf v -> gamma_cc64 v x ->
  Float.to_longu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double false 64 v = Value (lo, hi) /\
    lo <= Int64.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_longu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float32_of_int_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.signed n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_int n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc32. rewrite Float32_of_int_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_of_intu_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.unsigned n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_intu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc32. rewrite Float32_of_intu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_of_long_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.signed n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_long n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc32. rewrite Float32_of_long_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_of_longu_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.unsigned n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_longu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi. unfold gamma_cc32. rewrite Float32_of_longu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_to_int_sound : forall v (x : float32) (n : Int.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_int x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single true 32 v = Value (lo, hi) /\
    lo <= Int.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_int_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float32_to_intu_sound : forall v (x : float32) (n : Int.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_intu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single false 32 v = Value (lo, hi) /\
    lo <= Int.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_intu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float32_to_long_sound : forall v (x : float32) (n : Int64.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_long x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single true 64 v = Value (lo, hi) /\
    lo <= Int64.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_long_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

Theorem compcert_float32_to_longu_sound : forall v (x : float32) (n : Int64.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_longu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single false 64 v = Value (lo, hi) /\
    lo <= Int64.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_longu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption; try (apply prec_of_gt_1); try (apply prec_of_lt_emax); lia.
Qed.

(** ========================================================================= *)
(** Part 6: Upstream CompCert 3.18 IEEE-754 bit-level & subdivide bridges     *)
(**   All theorems in this section are purely discrete (Closed under the      *)
(**   global context).                                                        *)
(** ========================================================================= *)

Local Transparent Float32.to_bits Float.to_bits.

Lemma compcert_float32_to_bits_signed_eq : forall (f : float32),
  Int.signed (Float32.to_bits f) = fb_sbits32 (bits_of_b32 f).
Proof.
  intro f.
  unfold Float32.to_bits, Int.signed, fb_sbits32, bits_of_b32.
  pose proof (bits_of_binary_float_range 23 8 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (23 + 8 + 1)) with fb32_mod_bits in Hrg.
  assert (Hmod : Int.modulus = fb32_mod_bits) by reflexivity.
  assert (Hhalf : Int.half_modulus = fb32_sign_bit) by reflexivity.
  rewrite Int.unsigned_repr by (unfold Int.max_unsigned; rewrite Hmod; unfold fb32_mod_bits in *; lia).
  rewrite Hhalf, Hmod.
  destruct (Coqlib.zlt (bits_of_binary_float 23 8 f) fb32_sign_bit) as [Hlt | Hge];
  destruct (Z.ltb_spec (bits_of_binary_float 23 8 f) fb32_sign_bit); lia.
Qed.

Lemma compcert_float_to_bits_signed_eq : forall (f : float),
  Int64.signed (Float.to_bits f) = fb_sbits64 (bits_of_b64 f).
Proof.
  intro f.
  unfold Float.to_bits, Int64.signed, fb_sbits64, bits_of_b64.
  pose proof (bits_of_binary_float_range 52 11 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (52 + 11 + 1)) with fb64_mod_bits in Hrg.
  assert (Hmod : Int64.modulus = fb64_mod_bits) by reflexivity.
  assert (Hhalf : Int64.half_modulus = fb64_sign_bit) by reflexivity.
  rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned; rewrite Hmod; unfold fb64_mod_bits in *; lia).
  rewrite Hhalf, Hmod.
  destruct (Coqlib.zlt (bits_of_binary_float 52 11 f) fb64_sign_bit) as [Hlt | Hge];
  destruct (Z.ltb_spec (bits_of_binary_float 52 11 f) fb64_sign_bit); lia.
Qed.

Theorem compcert_float32_bits_of_float32_list_exact : forall v (f : float32),
  wf v ->
  (gamma_cc32 v f <->
   in_z_ranges (FvalApi.bits_of_float32_list v) (Int.signed (Float32.to_bits f))).
Proof.
  intros v f Hwf.
  rewrite compcert_float32_to_bits_signed_eq.
  unfold gamma_cc32, FvalApi.bits_of_float32_list.
  pose proof (bits_of_binary_float_range 23 8 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (23 + 8 + 1)) with fb32_mod_bits in Hrg.
  pose proof (bits_of_float32_list_sound v (bits_of_b32 f) Hwf Hrg) as Hs.
  unfold fb_flt32_of_bits, b32_of_bits, bits_of_b32 in Hs.
  rewrite binary_float_of_bits_of_binary_float in Hs.
  exact Hs.
Qed.

Theorem compcert_float32_bits_of_float32_list_sound : forall v (f : float32),
  wf v ->
  gamma_cc32 v f ->
  in_z_ranges (FvalApi.bits_of_float32_list v) (Int.signed (Float32.to_bits f)).
Proof.
  intros v f Hwf Hg.
  apply (proj1 (compcert_float32_bits_of_float32_list_exact v f Hwf)). exact Hg.
Qed.

Theorem compcert_float_bits_of_float64_list_exact : forall v (f : float),
  wf v ->
  (gamma_cc64 v f <->
   in_z_ranges (FvalApi.bits_of_float64_list v) (Int64.signed (Float.to_bits f))).
Proof.
  intros v f Hwf.
  rewrite compcert_float_to_bits_signed_eq.
  unfold gamma_cc64, FvalApi.bits_of_float64_list.
  pose proof (bits_of_binary_float_range 52 11 ltac:(lia) ltac:(lia) f) as Hrg.
  change (2 ^ (52 + 11 + 1)) with fb64_mod_bits in Hrg.
  pose proof (bits_of_float64_list_sound v (bits_of_b64 f) Hwf Hrg) as Hs.
  unfold fb_flt64_of_bits, b64_of_bits, bits_of_b64 in Hs.
  rewrite binary_float_of_bits_of_binary_float in Hs.
  exact Hs.
Qed.

Theorem compcert_float_bits_of_float64_list_sound : forall v (f : float),
  wf v ->
  gamma_cc64 v f ->
  in_z_ranges (FvalApi.bits_of_float64_list v) (Int64.signed (Float.to_bits f)).
Proof.
  intros v f Hwf Hg.
  apply (proj1 (compcert_float_bits_of_float64_list_exact v f Hwf)). exact Hg.
Qed.

Theorem compcert_float32_subdivide_exact : forall v v1 v2 (f : float32),
  wf v ->
  FvalApi.subdivide Single v = Some (v1, v2) ->
  (gamma_cc32 v f <-> (gamma_cc32 v1 f \/ gamma_cc32 v2 f)).
Proof.
  intros v v1 v2 f Hwf Hsub.
  unfold gamma_cc32, FvalApi.subdivide in *. simpl in Hsub.
  eapply FvalExt.fval_subdivide_sound; eassumption.
Qed.

Theorem compcert_float_subdivide_exact : forall v v1 v2 (f : float),
  wf v ->
  FvalApi.subdivide Double v = Some (v1, v2) ->
  (gamma_cc64 v f <-> (gamma_cc64 v1 f \/ gamma_cc64 v2 f)).
Proof.
  intros v v1 v2 f Hwf Hsub.
  unfold gamma_cc64, FvalApi.subdivide in *. simpl in Hsub.
  eapply FvalExt.fval_subdivide_sound; eassumption.
Qed.
