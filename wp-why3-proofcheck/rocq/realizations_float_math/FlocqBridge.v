(** * FlocqBridge: Flocq 4.2.2 IEEE-754 Binary32/Binary64 Semantic Bridge

    Provides a self-contained, axiom-clean IEEE-754 semantic layer over
    [Flocq.IEEE754.BinarySingleNaN] for realizing [frama_c_wp/cfloat.mlw]:
    - Binary32 ([prec = 24], [emax = 128]) and Binary64 ([prec = 53],
      [emax = 1024]) types, predicates, comparisons, arithmetic, and casts.
    - Exact real-to-float rounding [bf_of_R] built purely from Flocq's
      [Generic_fmt.round], [cexp], [scaled_mantissa], [Ztrunc], and
      [binary_normalize] using only standard [Stdlib.Reals] decidability
      (zero custom axioms).
    - Exact [max_real] <-> [bpow radix2 emax] equivalence for [FLT_exp]
      generic formats, and propositional equality between [bf_of_R] and
      [bf_conv] on finite nonzero floats (preserving signed-zero underflow). *)

From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core IEEE754.BinarySingleNaN.

(* ========================================================================= *)
(* Section 1: Rounding Modes and Format Witnesses                            *)
(* ========================================================================= *)

Module Rounding.
  Inductive mode : Type :=
  | RNE : mode
  | RNA : mode
  | RTP : mode
  | RTN : mode
  | RTZ : mode.
End Rounding.

Definition to_flocq_mode (m : Rounding.mode) : BinarySingleNaN.mode :=
  match m with
  | Rounding.RNE => mode_NE
  | Rounding.RNA => mode_NA
  | Rounding.RTP => mode_UP
  | Rounding.RTN => mode_DN
  | Rounding.RTZ => mode_ZR
  end.

Definition bf32 : Type := BinarySingleNaN.binary_float 24 128.
Definition bf64 : Type := BinarySingleNaN.binary_float 53 1024.

Lemma bf32_prec_gt_0 : FLX.Prec_gt_0 24.
Proof. unfold FLX.Prec_gt_0; lia. Qed.

Lemma bf32_prec_lt_emax : Prec_lt_emax 24 128.
Proof. unfold Prec_lt_emax; lia. Qed.

Lemma bf64_prec_gt_0 : FLX.Prec_gt_0 53.
Proof. unfold FLX.Prec_gt_0; lia. Qed.

Lemma bf64_prec_lt_emax : Prec_lt_emax 53 1024.
Proof. unfold Prec_lt_emax; lia. Qed.

(* ========================================================================= *)
(* Section 2: Generic IEEE-754 Classification, Comparison, and Casts         *)
(* ========================================================================= *)

Definition bf_is_finite {prec emax : Z} (x : binary_float prec emax) : Prop :=
  @is_finite prec emax x = true.

Definition bf_is_nan {prec emax : Z} (x : binary_float prec emax) : Prop :=
  @is_nan prec emax x = true.

Definition bf_is_infinite {prec emax : Z} (x : binary_float prec emax) : Prop :=
  match x with
  | B754_infinity _ => True
  | _ => False
  end.

Definition bf_is_positive {prec emax : Z} (x : binary_float prec emax) : Prop :=
  @is_nan prec emax x = false /\ @Bsign prec emax x = false.

Definition bf_is_negative {prec emax : Z} (x : binary_float prec emax) : Prop :=
  @is_nan prec emax x = false /\ @Bsign prec emax x = true.

Definition bf_is_plus_infinity {prec emax : Z} (x : binary_float prec emax) : Prop :=
  bf_is_infinite x /\ bf_is_positive x.

Definition bf_is_minus_infinity {prec emax : Z} (x : binary_float prec emax) : Prop :=
  bf_is_infinite x /\ bf_is_negative x.

Definition bf_is_zero {prec emax : Z} (x : binary_float prec emax) : Prop :=
  match x with
  | B754_zero _ => True
  | _ => False
  end.

Definition bf_eqb {prec emax : Z} (x y : binary_float prec emax) : bool :=
  match @Bcompare prec emax x y with
  | Some Eq => true
  | _ => false
  end.

Definition bf_leb {prec emax : Z} (x y : binary_float prec emax) : bool :=
  match @Bcompare prec emax x y with
  | Some Lt | Some Eq => true
  | _ => false
  end.

Definition bf_ltb {prec emax : Z} (x y : binary_float prec emax) : bool :=
  match @Bcompare prec emax x y with
  | Some Lt => true
  | _ => false
  end.

Definition bf_eq {prec emax : Z} (x y : binary_float prec emax) : Prop :=
  bf_eqb x y = true.

Definition bf_le {prec emax : Z} (x y : binary_float prec emax) : Prop :=
  bf_leb x y = true.

Definition bf_lt {prec emax : Z} (x y : binary_float prec emax) : Prop :=
  bf_ltb x y = true.

Definition bf_conv (p1 e1 p2 e2 : Z) (Hp2 : FLX.Prec_gt_0 p2) (He2 : Prec_lt_emax p2 e2)
  (m : BinarySingleNaN.mode) (x : binary_float p1 e1) : binary_float p2 e2 :=
  match x with
  | B754_nan => B754_nan
  | B754_infinity s => B754_infinity s
  | B754_zero s => B754_zero s
  | B754_finite s mant exp _ =>
      binary_normalize p2 e2 Hp2 He2 m (Zaux.cond_Zopp s (Z.pos mant)) exp s
  end.

(* ========================================================================= *)
(* Section 3: max_real, in_range, and FLT Generic Format Bounds              *)
(* ========================================================================= *)

Open Scope R_scope.

Definition max_real_Z (prec emax : Z) : Z :=
  ((Z.pow 2 prec - 1) * Z.pow 2 (emax - prec))%Z.

Definition max_real (prec emax : Z) : R :=
  IZR (max_real_Z prec emax).

Definition in_range (prec emax : Z) (x : R) : Prop :=
  - max_real prec emax <= x <= max_real prec emax.

Definition flt_round (prec emax : Z) (m : Rounding.mode) (x : R) : R :=
  round radix2 (SpecFloat.fexp prec emax) (round_mode (to_flocq_mode m)) x.

Lemma max_real_eq_bpow : forall prec emax : Z,
  (0 < prec)%Z -> (prec < emax)%Z ->
  max_real prec emax = bpow radix2 emax - bpow radix2 (emax - prec).
Proof.
  intros prec emax Hp Hpe.
  unfold max_real, max_real_Z.
  rewrite mult_IZR, minus_IZR.
  replace (IZR (2 ^ prec)) with (bpow radix2 prec)
    by (symmetry; apply (IZR_Zpower radix2); lia).
  replace (IZR (2 ^ (emax - prec))) with (bpow radix2 (emax - prec))
    by (symmetry; apply (IZR_Zpower radix2); lia).
  rewrite Rmult_minus_distr_r, Rmult_1_l, <- bpow_plus.
  replace (prec + (emax - prec))%Z with emax by lia.
  reflexivity.
Qed.

Lemma max_real_pos : forall prec emax : Z,
  (0 < prec)%Z -> (prec < emax)%Z -> 0 < max_real prec emax.
Proof.
  intros prec emax Hp Hpe.
  rewrite max_real_eq_bpow by assumption.
  assert (Hlt : bpow radix2 (emax - prec) < bpow radix2 emax) by (apply bpow_lt; lia).
  lra.
Qed.

Lemma max_real_lt_bpow : forall prec emax : Z,
  (0 < prec)%Z -> (prec < emax)%Z -> max_real prec emax < bpow radix2 emax.
Proof.
  intros prec emax Hp Hpe.
  rewrite max_real_eq_bpow by assumption.
  pose proof (bpow_gt_0 radix2 (emax - prec)). lra.
Qed.

Lemma generic_format_max_real : forall prec emax : Z,
  FLX.Prec_gt_0 prec -> Prec_lt_emax prec emax ->
  generic_format radix2 (SpecFloat.fexp prec emax) (max_real prec emax).
Proof.
  intros prec emax Hprec Hmax.
  unfold FLX.Prec_gt_0 in Hprec. unfold Prec_lt_emax in Hmax.
  unfold SpecFloat.fexp. unfold SpecFloat.emin.
  apply FLT.generic_format_FLT.
  exists (Float radix2 (2 ^ prec - 1)%Z (emax - prec)).
  repeat split.
  - unfold max_real, max_real_Z, F2R; simpl.
    rewrite mult_IZR. f_equal.
    apply (IZR_Zpower radix2). lia.
  - cbn [Fnum]. assert (Hp1 : (1 <= 2 ^ prec)%Z) by (pose proof (Z.pow_pos_nonneg 2 prec ltac:(lia) ltac:(lia)); lia).
    rewrite Z.abs_eq by lia.
    change (Zpower radix2 prec) with (2 ^ prec)%Z.
    lia.
  - cbn [Fexp]. lia.
Qed.

Lemma generic_format_neg_max_real : forall prec emax : Z,
  FLX.Prec_gt_0 prec -> Prec_lt_emax prec emax ->
  generic_format radix2 (SpecFloat.fexp prec emax) (- max_real prec emax).
Proof.
  intros prec emax Hprec Hmax.
  apply generic_format_opp.
  apply generic_format_max_real; assumption.
Qed.

Lemma generic_format_lt_bpow_iff_le_max_real : forall prec emax : Z,
  FLX.Prec_gt_0 prec -> Prec_lt_emax prec emax ->
  forall y : R,
  generic_format radix2 (SpecFloat.fexp prec emax) y ->
  (Rabs y < bpow radix2 emax <-> Rabs y <= max_real prec emax).
Proof.
  intros prec emax Hprec Hmax y Hgen.
  unfold FLX.Prec_gt_0 in Hprec. unfold Prec_lt_emax in Hmax.
  split.
  - intro Hlt.
    destruct (Rle_or_lt (Rabs y) (bpow radix2 (emax - 1))) as [Hsmall | Hbig].
    + rewrite max_real_eq_bpow by lia.
      assert (Hhalf : bpow radix2 emax = 2 * bpow radix2 (emax - 1)).
      { replace emax with (1 + (emax - 1))%Z at 1 by lia.
        rewrite bpow_plus. simpl. lra. }
      assert (Hsub : bpow radix2 (emax - prec) <= bpow radix2 (emax - 1))
        by (apply bpow_le; lia).
      lra.
    + set (z := Rabs y) in *.
      assert (Hgz : generic_format radix2 (SpecFloat.fexp prec emax) z)
        by (apply generic_format_abs; exact Hgen).
      assert (Hmag : mag radix2 z = emax :> Z).
      { apply mag_unique_pos. split; [lra | exact Hlt]. }
      assert (Hcexp : cexp radix2 (SpecFloat.fexp prec emax) z = (emax - prec)%Z).
      { unfold cexp. rewrite Hmag. unfold SpecFloat.fexp; unfold FLT.FLT_exp, SpecFloat.emin. lia. }
      unfold generic_format in Hgz.
      rewrite Hcexp in Hgz.
      set (m := Ztrunc (scaled_mantissa radix2 (SpecFloat.fexp prec emax) z)) in *.
      unfold F2R in Hgz; simpl in Hgz.
      assert (Hbp : 0 < bpow radix2 (emax - prec)) by apply bpow_gt_0.
      assert (Hm_lt : IZR m < IZR (2 ^ prec)).
      { apply (Rmult_lt_reg_r (bpow radix2 (emax - prec))); [exact Hbp |].
        rewrite <- Hgz.
        replace (IZR (2 ^ prec)) with (bpow radix2 prec)
          by (symmetry; apply (IZR_Zpower radix2); lia).
        rewrite <- bpow_plus.
        replace (prec + (emax - prec))%Z with emax by lia.
        exact Hlt. }
      apply lt_IZR in Hm_lt.
      assert (Hm_le : (m <= 2 ^ prec - 1)%Z) by lia.
      rewrite Hgz.
      unfold max_real, max_real_Z.
      rewrite mult_IZR.
      replace (IZR (2 ^ (emax - prec))) with (bpow radix2 (emax - prec))
        by (symmetry; apply (IZR_Zpower radix2); lia).
      apply Rmult_le_compat_r; [lra | apply IZR_le; exact Hm_le].
  - intro Hle.
    pose proof (max_real_lt_bpow prec emax Hprec Hmax). lra.
Qed.

Lemma in_range_iff_Rabs_le : forall prec emax x,
  in_range prec emax x <-> Rabs x <= max_real prec emax.
Proof.
  intros prec emax x. unfold in_range.
  split; [intros [H1 H2]; apply Rabs_le; split; assumption
        | intro H; unfold Rabs in H; destruct (Rcase_abs x); lra].
Qed.

Lemma in_range_round : forall prec emax,
  FLX.Prec_gt_0 prec -> Prec_lt_emax prec emax ->
  forall m x, in_range prec emax x -> in_range prec emax (flt_round prec emax m x).
Proof.
  intros prec emax Hprec Hmax m x [Hlo Hhi].
  unfold in_range, flt_round.
  assert (Hval : Valid_exp (SpecFloat.fexp prec emax))
    by (apply FLT.FLT_exp_valid; exact Hprec).
  assert (Hrnd : Valid_rnd (round_mode (to_flocq_mode m)))
    by apply valid_rnd_round_mode.
  split.
  - rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode (to_flocq_mode m)) (- max_real prec emax))
      by (apply generic_format_neg_max_real; assumption).
    apply round_le; assumption.
  - rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode (to_flocq_mode m)) (max_real prec emax))
      by (apply generic_format_max_real; assumption).
    apply round_le; assumption.
Qed.

(* ========================================================================= *)
(* Section 4: Axiom-Clean Real-to-Float Rounding [bf_of_R]                   *)
(* ========================================================================= *)

Definition bf_of_R (prec emax : Z) (Hprec : FLX.Prec_gt_0 prec) (Hmax : Prec_lt_emax prec emax)
  (m : BinarySingleNaN.mode) (x : R) : binary_float prec emax :=
  if Req_EM_T x 0 then
    B754_zero false
  else
    let y := round radix2 (SpecFloat.fexp prec emax) (round_mode m) x in
    let e := cexp radix2 (SpecFloat.fexp prec emax) y in
    let mant := Ztrunc (scaled_mantissa radix2 (SpecFloat.fexp prec emax) y) in
    binary_normalize prec emax Hprec Hmax m mant e (Rlt_bool x 0).

Lemma B2R_finite_nonzero_sign : forall prec emax (x : binary_float prec emax),
  bf_is_finite x -> B2R x <> 0 ->
  Rlt_bool (B2R x) 0 = Bsign x.
Proof.
  intros prec emax x Hfin Hnz.
  destruct x as [s | s | | s m e Hb]; try discriminate.
  - exfalso. apply Hnz. reflexivity.
  - simpl. unfold F2R; simpl.
    pose proof (bpow_gt_0 radix2 e) as Hbp.
    destruct s; simpl.
    + apply Rlt_bool_true.
      assert (IZR (Z.neg m) < 0) by (apply IZR_lt; lia). nra.
    + apply Rlt_bool_false.
      assert (0 < IZR (Z.pos m)) by (apply IZR_lt; lia). nra.
Qed.

Theorem bf_of_R_correct : forall prec emax Hprec Hmax m x,
  let y := round radix2 (SpecFloat.fexp prec emax) (round_mode m) x in
  let res := bf_of_R prec emax Hprec Hmax m x in
  if Rlt_bool (Rabs y) (bpow radix2 emax) then
    B2R res = y /\
    is_finite res = true /\
    Bsign res = match Rcompare y 0 with
                | Eq => if Req_EM_T x 0 then false else Rlt_bool x 0
                | Lt => true
                | Gt => false
                end
  else
    B2SF res = binary_overflow prec emax m (Rlt_bool y 0).
Proof.
  intros prec emax Hprec Hmax m x.
  cbv zeta.
  unfold bf_of_R.
  destruct (Req_EM_T x 0) as [Hx0 | Hxnz].
  - subst x.
    rewrite round_0 by apply valid_rnd_round_mode.
    rewrite Rabs_R0.
    rewrite Rlt_bool_true by apply bpow_gt_0.
    rewrite Rcompare_Eq by reflexivity.
    repeat split; reflexivity.
  - set (y := round radix2 (SpecFloat.fexp prec emax) (round_mode m) x).
    set (e := cexp radix2 (SpecFloat.fexp prec emax) y).
    set (mant := Ztrunc (scaled_mantissa radix2 (SpecFloat.fexp prec emax) y)).
    assert (Hgen : generic_format radix2 (SpecFloat.fexp prec emax) y).
    { apply generic_format_round;
        [apply FLT.FLT_exp_valid; exact Hprec | apply valid_rnd_round_mode]. }
    assert (HF2R : F2R (Float radix2 mant e) = y) by (symmetry; exact Hgen).
    assert (Hry : round radix2 (SpecFloat.fexp prec emax) (round_mode m) y = y)
      by (apply round_generic; [apply valid_rnd_round_mode | exact Hgen]).
    pose proof (@binary_normalize_correct prec emax Hprec Hmax m mant e (Rlt_bool x 0)) as Hc.
    cbv zeta in Hc.
    rewrite HF2R, Hry in Hc.
    destruct (Rlt_bool (Rabs y) (bpow radix2 emax)).
    + destruct Hc as [Hbr [Hfin Hsign]].
      repeat split; try assumption.
    + exact Hc.
Qed.

Lemma bf_of_R_range_finite_and_round : forall prec emax Hprec Hmax m x,
  in_range prec emax x ->
  bf_is_finite (bf_of_R prec emax Hprec Hmax (to_flocq_mode m) x) /\
  B2R (bf_of_R prec emax Hprec Hmax (to_flocq_mode m) x) = flt_round prec emax m x.
Proof.
  intros prec emax Hprec Hmax m x Hrng.
  pose proof (in_range_round prec emax Hprec Hmax m x Hrng) as Hrr.
  pose proof (bf_of_R_correct prec emax Hprec Hmax (to_flocq_mode m) x) as Hc.
  cbv zeta in Hc.
  unfold flt_round in *.
  assert (Hlt : Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode (to_flocq_mode m)) x) < bpow radix2 emax).
  { assert (Hgen : generic_format radix2 (SpecFloat.fexp prec emax)
      (round radix2 (SpecFloat.fexp prec emax) (round_mode (to_flocq_mode m)) x))
      by (apply generic_format_round;
          [apply FLT.FLT_exp_valid; exact Hprec | apply valid_rnd_round_mode]).
    apply (proj2 (generic_format_lt_bpow_iff_le_max_real prec emax Hprec Hmax _ Hgen)).
    apply Rabs_le; exact Hrr. }
  rewrite Rlt_bool_true in Hc by exact Hlt.
  destruct Hc as [Hbr [Hfin _]].
  split; assumption.
Qed.

Lemma bf_of_R_RNE_plus_infinity : forall prec emax Hprec Hmax x,
  flt_round prec emax Rounding.RNE x > max_real prec emax ->
  bf_is_plus_infinity (bf_of_R prec emax Hprec Hmax mode_NE x).
Proof.
  intros prec emax Hprec Hmax x Hgt.
  pose proof (bf_of_R_correct prec emax Hprec Hmax mode_NE x) as Hc.
  cbv zeta in Hc.
  unfold flt_round in Hgt; change (to_flocq_mode Rounding.RNE) with mode_NE in Hgt.
  set (y := round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) x) in *.
  assert (Hgen : generic_format radix2 (SpecFloat.fexp prec emax) y).
  { apply generic_format_round;
      [apply FLT.FLT_exp_valid; exact Hprec | apply valid_rnd_round_mode]. }
  assert (Hmpos : 0 < max_real prec emax)
    by (apply max_real_pos; [exact Hprec | exact Hmax]).
  assert (Hge : bpow radix2 emax <= Rabs y).
  { destruct (Rlt_or_le (Rabs y) (bpow radix2 emax)) as [Hlt | Hle]; [| exact Hle].
    exfalso.
    apply (proj1 (generic_format_lt_bpow_iff_le_max_real prec emax Hprec Hmax y Hgen)) in Hlt.
    rewrite Rabs_pos_eq in Hlt by lra. lra. }
  rewrite Rlt_bool_false in Hc by exact Hge.
  rewrite Rlt_bool_false in Hc by lra.
  simpl in Hc.
  destruct (bf_of_R prec emax Hprec Hmax mode_NE x); simpl in Hc; try discriminate.
  inversion Hc; subst.
  split; [exact I | split; reflexivity].
Qed.

Lemma bf_of_R_RNE_minus_infinity : forall prec emax Hprec Hmax x,
  flt_round prec emax Rounding.RNE x < - max_real prec emax ->
  bf_is_minus_infinity (bf_of_R prec emax Hprec Hmax mode_NE x).
Proof.
  intros prec emax Hprec Hmax x Hlt_neg.
  pose proof (bf_of_R_correct prec emax Hprec Hmax mode_NE x) as Hc.
  cbv zeta in Hc.
  unfold flt_round in Hlt_neg; change (to_flocq_mode Rounding.RNE) with mode_NE in Hlt_neg.
  set (y := round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) x) in *.
  assert (Hgen : generic_format radix2 (SpecFloat.fexp prec emax) y).
  { apply generic_format_round;
      [apply FLT.FLT_exp_valid; exact Hprec | apply valid_rnd_round_mode]. }
  assert (Hmpos : 0 < max_real prec emax)
    by (apply max_real_pos; [exact Hprec | exact Hmax]).
  assert (Hge : bpow radix2 emax <= Rabs y).
  { destruct (Rlt_or_le (Rabs y) (bpow radix2 emax)) as [Hlt | Hle]; [| exact Hle].
    exfalso.
    apply (proj1 (generic_format_lt_bpow_iff_le_max_real prec emax Hprec Hmax y Hgen)) in Hlt.
    rewrite Rabs_left in Hlt by lra. lra. }
  rewrite Rlt_bool_false in Hc by exact Hge.
  rewrite Rlt_bool_true in Hc by lra.
  simpl in Hc.
  destruct (bf_of_R prec emax Hprec Hmax mode_NE x); simpl in Hc; try discriminate.
  inversion Hc; subst.
  split; [exact I | split; reflexivity].
Qed.

Lemma bf_eq_finite_iff : forall prec emax (x y : binary_float prec emax),
  bf_is_finite x -> bf_is_finite y ->
  (bf_eq x y <-> B2R x = B2R y).
Proof.
  intros prec emax x y Hx Hy.
  unfold bf_eq, bf_eqb.
  rewrite Bcompare_correct by assumption.
  destruct (Rcompare_spec (B2R x) (B2R y)); split; intro Heq;
    try reflexivity; try discriminate; lra.
Qed.

Lemma bf_of_R_finite_eq : forall prec emax Hprec Hmax (f : binary_float prec emax),
  bf_is_finite f ->
  bf_eq (bf_of_R prec emax Hprec Hmax mode_NE (B2R f)) f.
Proof.
  intros prec emax Hprec Hmax f Hfin.
  assert (Hgen : generic_format radix2 (SpecFloat.fexp prec emax) (B2R f))
    by apply generic_format_B2R.
  assert (Hlt : Rabs (B2R f) < bpow radix2 emax)
    by apply abs_B2R_lt_emax.
  assert (Hle : Rabs (B2R f) <= max_real prec emax)
    by (apply (proj1 (generic_format_lt_bpow_iff_le_max_real prec emax Hprec Hmax (B2R f) Hgen)); exact Hlt).
  assert (Hrng : in_range prec emax (B2R f)).
  { unfold in_range. unfold Rabs in Hle. destruct (Rcase_abs (B2R f)); lra. }
  pose proof (bf_of_R_range_finite_and_round prec emax Hprec Hmax Rounding.RNE (B2R f) Hrng) as [Hfin' Hbr'].
  simpl in Hfin', Hbr'.
  apply (proj2 (bf_eq_finite_iff prec emax _ f Hfin' Hfin)).
  rewrite Hbr'. unfold flt_round.
  apply round_generic; [apply valid_rnd_round_mode | exact Hgen].
Qed.

Lemma bf_is_zero_of_finite_B2R : forall prec emax (f : binary_float prec emax),
  bf_is_finite f -> 0 = B2R f -> bf_is_zero f.
Proof.
  intros prec emax f Hfin H0.
  destruct f as [s | s | | s m e Hb]; try discriminate.
  - exact I.
  - exfalso. simpl in H0. unfold F2R in H0; simpl in H0.
    pose proof (bpow_gt_0 radix2 e) as Hbp.
    destruct s; simpl in H0.
    + assert (IZR (Z.neg m) < 0) by (apply IZR_lt; lia). nra.
    + assert (0 < IZR (Z.pos m)) by (apply IZR_lt; lia). nra.
Qed.

Lemma bf_finite_B2R_Bsign_inj : forall prec emax (x y : binary_float prec emax),
  is_finite x = true -> is_finite y = true ->
  B2R x = B2R y -> Bsign x = Bsign y -> x = y.
Proof.
  intros prec emax x y Hx Hy Hbr Hbs.
  destruct x as [sx | sx | | sx mx ex Hbx];
  destruct y as [sy | sy | | sy my ey Hby];
    try discriminate; simpl in *.
  - congruence.
  - exfalso. unfold F2R in Hbr; simpl in Hbr.
    pose proof (bpow_gt_0 radix2 ey) as Hbp.
    destruct sy; simpl in Hbr;
      [assert (IZR (Z.neg my) < 0) | assert (0 < IZR (Z.pos my))];
      try (apply IZR_lt; lia); nra.
  - exfalso. unfold F2R in Hbr; simpl in Hbr.
    pose proof (bpow_gt_0 radix2 ex) as Hbp.
    destruct sx; simpl in Hbr;
      [assert (IZR (Z.neg mx) < 0) | assert (0 < IZR (Z.pos mx))];
      try (apply IZR_lt; lia); nra.
  - apply B2R_inj; [reflexivity | reflexivity | exact Hbr].
Qed.

Theorem bf_of_R_eq_bf_conv : forall p1 e1 p2 e2 Hp2 He2 m (f : binary_float p1 e1),
  bf_is_finite f -> B2R f <> 0 ->
  bf_of_R p2 e2 Hp2 He2 m (B2R f) = bf_conv p1 e1 p2 e2 Hp2 He2 m f.
Proof.
  intros p1 e1 p2 e2 Hp2 He2 m f Hfin Hnz.
  pose proof (B2R_finite_nonzero_sign p1 e1 f Hfin Hnz) as Hsign_eq.
  destruct f as [s | s | | s mant exp Hb]; try discriminate.
  - exfalso. apply Hnz. reflexivity.
  - cbn [Bsign] in Hsign_eq.
    pose proof (bf_of_R_correct p2 e2 Hp2 He2 m (B2R (B754_finite s mant exp Hb))) as H1.
    cbv zeta in H1.
    unfold bf_conv.
    pose proof (@binary_normalize_correct p2 e2 Hp2 He2 m (Zaux.cond_Zopp s (Z.pos mant)) exp s) as H2.
    cbv zeta in H2.
    change (@F2R radix2 {| Fnum := Zaux.cond_Zopp s (Z.pos mant); Fexp := exp |})
      with (B2R (B754_finite s mant exp Hb)) in H2.
    set (y := round radix2 (SpecFloat.fexp p2 e2) (round_mode m) (B2R (B754_finite s mant exp Hb))) in *.
    destruct (Rlt_bool (Rabs y) (bpow radix2 e2)) eqn:Hlt.
    + destruct H1 as [Hbr1 [Hfin1 Hbs1]].
      destruct H2 as [Hbr2 [Hfin2 Hbs2]].
      apply bf_finite_B2R_Bsign_inj; try assumption.
      * congruence.
      * rewrite Hbs1, Hbs2.
        destruct (Req_EM_T (B2R (B754_finite s mant exp Hb)) 0) as [Heq | _];
          [exfalso; exact (Hnz Heq) |].
        rewrite Hsign_eq.
        assert (Hval : Valid_exp (SpecFloat.fexp p2 e2)) by (apply FLT.FLT_exp_valid; exact Hp2).
        assert (Hrnd : Valid_rnd (round_mode m)) by apply valid_rnd_round_mode.
        destruct (Rcompare_spec (B2R (B754_finite s mant exp Hb)) 0) as [Hneg | Heq0 | Hpos].
        -- rewrite (Rlt_bool_true _ 0 Hneg) in Hsign_eq. subst s.
           assert (Hy_le : y <= 0).
           { unfold y. rewrite <- (round_0 radix2 (SpecFloat.fexp p2 e2) (round_mode m)).
             apply round_le; try assumption; lra. }
           destruct (Rcompare_spec y 0); try reflexivity; lra.
        -- exfalso. exact (Hnz Heq0).
        -- rewrite (Rlt_bool_false (B2R (B754_finite s mant exp Hb)) 0 ltac:(lra)) in Hsign_eq. subst s.
           assert (Hy_ge : 0 <= y).
           { unfold y. rewrite <- (round_0 radix2 (SpecFloat.fexp p2 e2) (round_mode m)).
             apply round_le; try assumption; lra. }
           destruct (Rcompare_spec y 0); try reflexivity; lra.
    + apply B2SF_inj.
      rewrite H1, H2.
      f_equal.
      apply Rlt_bool_false_iff in Hlt || idtac.
      assert (Hge : bpow radix2 e2 <= Rabs y).
      { destruct (Rlt_bool_spec (Rabs y) (bpow radix2 e2)); [discriminate | exact H]. }
      pose proof (bpow_gt_0 radix2 e2) as Hbp.
      assert (Hval : Valid_exp (SpecFloat.fexp p2 e2)) by (apply FLT.FLT_exp_valid; exact Hp2).
      assert (Hrnd : Valid_rnd (round_mode m)) by apply valid_rnd_round_mode.
      destruct (Rlt_or_le (B2R (B754_finite s mant exp Hb)) 0) as [Hneg | Hpos].
      * assert (Hy_le : y <= 0).
        { unfold y. rewrite <- (round_0 radix2 (SpecFloat.fexp p2 e2) (round_mode m)).
          apply round_le; try assumption; lra. }
        assert (Hy_lt : y < 0).
        { destruct (Rlt_or_le y 0); [exact H |].
          exfalso. assert (y = 0) by lra. rewrite H0, Rabs_R0 in Hge. lra. }
        rewrite (Rlt_bool_true y 0 Hy_lt), (Rlt_bool_true (B2R (B754_finite s mant exp Hb)) 0 Hneg). reflexivity.
      * assert (Hy_ge : 0 <= y).
        { unfold y. rewrite <- (round_0 radix2 (SpecFloat.fexp p2 e2) (round_mode m)).
          apply round_le; try assumption; lra. }
        assert (Hy_gt : 0 < y).
        { destruct (Rlt_or_le 0 y); [exact H |].
          exfalso. assert (y = 0) by lra. rewrite H0, Rabs_R0 in Hge. lra. }
        rewrite (Rlt_bool_false y 0 ltac:(lra)), (Rlt_bool_false (B2R (B754_finite s mant exp Hb)) 0 Hpos). reflexivity.
Qed.

Close Scope R_scope.
