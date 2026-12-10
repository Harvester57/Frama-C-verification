(** * CfloatRealization: Complete Rocq 9.2 / Flocq 4.2.2 Realization of frama_c_wp/cfloat.mlw

    Covers 100% of [plugins/wp/share/why3/frama_c_wp/cfloat.mlw] (patched
    8,248 B version with #162/#164/#165/#166 fixes plus the #441 [is_finite]
    guard fix on [real_0_is_zero_f32] and [real_0_is_zero_f64]):
    - 18 named [Theorem] declarations realizing all 18 Why3 axioms.
    - 2 named [Lemma] declarations realizing [real_0_is_zero_f32] and
      [real_0_is_zero_f64] with the #441 [is_finite] guard against Flocq [B2R].
    - Full Flocq 4.2.2 definitions for [F32], [F64], [Cnv], [Rounding],
      [to_f32], [to_f64], [to_fq32], [to_fq64], [round_float], [round_double],
      comparisons, arithmetic, square root, models, and NaN-safe [sign].

    Zero [Admitted], zero custom axioms (only standard [Stdlib.Reals] axioms). *)

From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core IEEE754.BinarySingleNaN.
From WpWhy3FloatMath Require Import FlocqBridge.

Module Cfloat.

  Module Rounding := FlocqBridge.Rounding.

  Module F32.
    Definition t : Type := bf32.
    Definition t_real (f : t) : R := @B2R 24 128 f.
    Definition t_isFinite (f : t) : Prop := bf_is_finite f.
    Definition is_nan (f : t) : Prop := bf_is_nan f.
    Definition is_infinite (f : t) : Prop := bf_is_infinite f.
    Definition is_plus_infinity (f : t) : Prop := bf_is_plus_infinity f.
    Definition is_minus_infinity (f : t) : Prop := bf_is_minus_infinity f.
    Definition is_zero (f : t) : Prop := bf_is_zero f.
    Definition is_positive (f : t) : Prop := bf_is_positive f.
    Definition is_negative (f : t) : Prop := bf_is_negative f.
    Definition max_real : R := FlocqBridge.max_real 24 128.
    Definition in_range (x : R) : Prop := FlocqBridge.in_range 24 128 x.
    Definition round (m : Rounding.mode) (x : R) : R := flt_round 24 128 m x.
    Definition eq (x y : t) : Prop := bf_eq x y.
    Definition eqb (x y : t) : bool := bf_eqb x y.
    Definition le (x y : t) : Prop := bf_le x y.
    Definition leb (x y : t) : bool := bf_leb x y.
    Definition lt (x y : t) : Prop := bf_lt x y.
    Definition ltb (x y : t) : bool := bf_ltb x y.
    Definition neg (x : t) : t := @Bopp 24 128 x.
    Definition add (m : Rounding.mode) (x y : t) : t :=
      @Bplus 24 128 bf32_prec_gt_0 bf32_prec_lt_emax (to_flocq_mode m) x y.
    Definition sub (m : Rounding.mode) (x y : t) : t :=
      @Bminus 24 128 bf32_prec_gt_0 bf32_prec_lt_emax (to_flocq_mode m) x y.
    Definition mul (m : Rounding.mode) (x y : t) : t :=
      @Bmult 24 128 bf32_prec_gt_0 bf32_prec_lt_emax (to_flocq_mode m) x y.
    Definition div (m : Rounding.mode) (x y : t) : t :=
      @Bdiv 24 128 bf32_prec_gt_0 bf32_prec_lt_emax (to_flocq_mode m) x y.
    Definition sqrt (m : Rounding.mode) (x : t) : t :=
      @Bsqrt 24 128 bf32_prec_gt_0 bf32_prec_lt_emax (to_flocq_mode m) x.
  End F32.

  Module F64.
    Definition t : Type := bf64.
    Definition t_real (d : t) : R := @B2R 53 1024 d.
    Definition t_isFinite (d : t) : Prop := bf_is_finite d.
    Definition is_nan (d : t) : Prop := bf_is_nan d.
    Definition is_infinite (d : t) : Prop := bf_is_infinite d.
    Definition is_plus_infinity (d : t) : Prop := bf_is_plus_infinity d.
    Definition is_minus_infinity (d : t) : Prop := bf_is_minus_infinity d.
    Definition is_zero (d : t) : Prop := bf_is_zero d.
    Definition is_positive (d : t) : Prop := bf_is_positive d.
    Definition is_negative (d : t) : Prop := bf_is_negative d.
    Definition max_real : R := FlocqBridge.max_real 53 1024.
    Definition in_range (x : R) : Prop := FlocqBridge.in_range 53 1024 x.
    Definition round (m : Rounding.mode) (x : R) : R := flt_round 53 1024 m x.
    Definition eq (x y : t) : Prop := bf_eq x y.
    Definition eqb (x y : t) : bool := bf_eqb x y.
    Definition le (x y : t) : Prop := bf_le x y.
    Definition leb (x y : t) : bool := bf_leb x y.
    Definition lt (x y : t) : Prop := bf_lt x y.
    Definition ltb (x y : t) : bool := bf_ltb x y.
    Definition neg (x : t) : t := @Bopp 53 1024 x.
    Definition add (m : Rounding.mode) (x y : t) : t :=
      @Bplus 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax (to_flocq_mode m) x y.
    Definition sub (m : Rounding.mode) (x y : t) : t :=
      @Bminus 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax (to_flocq_mode m) x y.
    Definition mul (m : Rounding.mode) (x y : t) : t :=
      @Bmult 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax (to_flocq_mode m) x y.
    Definition div (m : Rounding.mode) (x y : t) : t :=
      @Bdiv 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax (to_flocq_mode m) x y.
    Definition sqrt (m : Rounding.mode) (x : t) : t :=
      @Bsqrt 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax (to_flocq_mode m) x.
  End F64.

  Module Cnv.
    Definition to_float64 (m : Rounding.mode) (f : F32.t) : F64.t :=
      bf_conv 24 128 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax (to_flocq_mode m) f.
    Definition to_float32 (m : Rounding.mode) (d : F64.t) : F32.t :=
      bf_conv 53 1024 24 128 bf32_prec_gt_0 bf32_prec_lt_emax (to_flocq_mode m) d.
  End Cnv.

  (* Types (cfloat.mlw:26-29) *)

  Definition f32 : Type := F32.t.
  Definition f64 : Type := F64.t.

  Inductive sign : Type :=
  | Positive : sign
  | Negative : sign
  | NaN_Sign : sign.

  (* C-Float Conversion (cfloat.mlw:33-34) *)

  Definition of_f32 (f : f32) : R := F32.t_real f.
  Definition of_f64 (d : f64) : R := F64.t_real d.

  (* C-Float Classification (cfloat.mlw:38-48) *)

  Definition is_finite_f32 (f : f32) : Prop := F32.t_isFinite f.
  Definition is_NaN_f32 (f : f32) : Prop := F32.is_nan f.
  Definition is_infinite_f32 (f : f32) : Prop := F32.is_infinite f.
  Definition is_positive_infinite_f32 (f : f32) : Prop := F32.is_plus_infinity f.
  Definition is_negative_infinite_f32 (f : f32) : Prop := F32.is_minus_infinity f.

  Definition is_finite_f64 (d : f64) : Prop := F64.t_isFinite d.
  Definition is_NaN_f64 (d : f64) : Prop := F64.is_nan d.
  Definition is_infinite_f64 (d : f64) : Prop := F64.is_infinite d.
  Definition is_positive_infinite_f64 (d : f64) : Prop := F64.is_plus_infinity d.
  Definition is_negative_infinite_f64 (d : f64) : Prop := F64.is_minus_infinity d.

  (* To_float (cfloat.mlw:52-71) *)

  Definition to_f32 (x : R) : f32 :=
    bf_of_R 24 128 bf32_prec_gt_0 bf32_prec_lt_emax mode_NE x.

  Definition to_f64 (x : R) : f64 :=
    bf_of_R 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax mode_NE x.

  Definition to_fq32 (x : R) : f32 := to_f32 x.
  Definition to_fq64 (x : R) : f64 := to_f64 x.

  Open Scope R_scope.

  Theorem to_float_is_finite_32 : forall f : f32,
    is_finite_f32 f -> F32.eq (to_f32 (of_f32 f)) f.
  Proof.
    intros f Hfin.
    apply (bf_of_R_finite_eq 24 128 bf32_prec_gt_0 bf32_prec_lt_emax f Hfin).
  Qed.

  Theorem to_f32_range_round : forall x : R,
    F32.in_range x -> of_f32 (to_f32 x) = F32.round Rounding.RNE x.
  Proof.
    intros x Hrng.
    exact (proj2 (bf_of_R_range_finite_and_round 24 128 bf32_prec_gt_0 bf32_prec_lt_emax Rounding.RNE x Hrng)).
  Qed.

  Theorem to_f32_range_finite : forall x : R,
    F32.in_range x -> is_finite_f32 (to_f32 x).
  Proof.
    intros x Hrng.
    exact (proj1 (bf_of_R_range_finite_and_round 24 128 bf32_prec_gt_0 bf32_prec_lt_emax Rounding.RNE x Hrng)).
  Qed.

  Theorem to_f32_minus_infinity : forall x : R,
    F32.round Rounding.RNE x < - F32.max_real ->
    is_negative_infinite_f32 (to_f32 x).
  Proof.
    intros x Hlt.
    exact (bf_of_R_RNE_minus_infinity 24 128 bf32_prec_gt_0 bf32_prec_lt_emax x Hlt).
  Qed.

  Theorem to_f32_plus_infinity : forall x : R,
    F32.round Rounding.RNE x > F32.max_real ->
    is_positive_infinite_f32 (to_f32 x).
  Proof.
    intros x Hgt.
    exact (bf_of_R_RNE_plus_infinity 24 128 bf32_prec_gt_0 bf32_prec_lt_emax x Hgt).
  Qed.

  Theorem to_float_is_finite_64 : forall f : f64,
    is_finite_f64 f -> F64.eq (to_f64 (of_f64 f)) f.
  Proof.
    intros f Hfin.
    apply (bf_of_R_finite_eq 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax f Hfin).
  Qed.

  Theorem to_f64_range_round : forall x : R,
    F64.in_range x -> of_f64 (to_f64 x) = F64.round Rounding.RNE x.
  Proof.
    intros x Hrng.
    exact (proj2 (bf_of_R_range_finite_and_round 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax Rounding.RNE x Hrng)).
  Qed.

  Theorem to_f64_range_finite : forall x : R,
    F64.in_range x -> is_finite_f64 (to_f64 x).
  Proof.
    intros x Hrng.
    exact (proj1 (bf_of_R_range_finite_and_round 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax Rounding.RNE x Hrng)).
  Qed.

  Theorem to_f64_minus_infinity : forall x : R,
    F64.round Rounding.RNE x < - F64.max_real ->
    is_negative_infinite_f64 (to_f64 x).
  Proof.
    intros x Hlt.
    exact (bf_of_R_RNE_minus_infinity 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax x Hlt).
  Qed.

  Theorem to_f64_plus_infinity : forall x : R,
    F64.round Rounding.RNE x > F64.max_real ->
    is_positive_infinite_f64 (to_f64 x).
  Proof.
    intros x Hgt.
    exact (bf_of_R_RNE_plus_infinity 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax x Hgt).
  Qed.

  (* round_float / round_double with #166 directed-mode clamping (cfloat.mlw:83-109) *)

  Definition round_float (m : Rounding.mode) (r : R) : f32 :=
    let rr := F32.round m r in
    if Rle_lt_dec (- F32.max_real) rr then
      if Rle_lt_dec rr F32.max_real then
        to_f32 rr
      else
        match m with
        | Rounding.RTZ | Rounding.RTN => to_f32 F32.max_real
        | _ => to_f32 rr
        end
    else
      match m with
      | Rounding.RTZ | Rounding.RTP => to_f32 (- F32.max_real)
      | _ => to_f32 rr
      end.

  Definition round_double (m : Rounding.mode) (r : R) : f64 :=
    let rr := F64.round m r in
    if Rle_lt_dec (- F64.max_real) rr then
      if Rle_lt_dec rr F64.max_real then
        to_f64 rr
      else
        match m with
        | Rounding.RTZ | Rounding.RTN => to_f64 F64.max_real
        | _ => to_f64 rr
        end
    else
      match m with
      | Rounding.RTZ | Rounding.RTP => to_f64 (- F64.max_real)
      | _ => to_f64 rr
      end.

  (* Signed zeros (cfloat.mlw:112-116, with #441 is_finite guard on lemmas) *)

  Theorem is_zero_to_f32_zero : F32.is_zero (to_f32 0).
  Proof.
    unfold to_f32, bf_of_R. destruct (Req_EM_T 0 0); [exact I | contradiction].
  Qed.

  Theorem is_zero_to_f64_zero : F64.is_zero (to_f64 0).
  Proof.
    unfold to_f64, bf_of_R. destruct (Req_EM_T 0 0); [exact I | contradiction].
  Qed.

  Lemma real_0_is_zero_f32 : forall f : f32,
    is_finite_f32 f -> 0 = of_f32 f -> F32.is_zero f.
  Proof.
    intros f Hfin H0.
    exact (bf_is_zero_of_finite_B2R 24 128 f Hfin H0).
  Qed.

  Lemma real_0_is_zero_f64 : forall f : f64,
    is_finite_f64 f -> 0 = of_f64 f -> F64.is_zero f.
  Proof.
    intros f Hfin H0.
    exact (bf_is_zero_of_finite_B2R 53 1024 f Hfin H0).
  Qed.

  (* Conversions (cfloat.mlw:120-125, #162/#164 guards) *)

  Theorem f32_to_f64 : forall f : f32,
    is_finite_f32 f -> of_f32 f <> 0 ->
    to_f64 (of_f32 f) = Cnv.to_float64 Rounding.RNE f.
  Proof.
    intros f Hfin Hnz.
    exact (bf_of_R_eq_bf_conv 24 128 53 1024 bf64_prec_gt_0 bf64_prec_lt_emax mode_NE f Hfin Hnz).
  Qed.

  Theorem f64_to_f32 : forall f : f64,
    is_finite_f64 f -> of_f64 f <> 0 ->
    to_f32 (of_f64 f) = Cnv.to_float32 Rounding.RNE f.
  Proof.
    intros f Hfin Hnz.
    exact (bf_of_R_eq_bf_conv 53 1024 24 128 bf32_prec_gt_0 bf32_prec_lt_emax mode_NE f Hfin Hnz).
  Qed.

  (* Finite Constants (cfloat.mlw:129) *)

  Definition finite (x : R) : Prop :=
    is_finite_f32 (to_f32 x) /\ is_finite_f64 (to_f64 x).

  (* Comparisons (cfloat.mlw:133-158) *)

  Definition eq_f32 (x y : f32) : Prop := F32.eq x y.
  Definition eq_f64 (x y : f64) : Prop := F64.eq x y.
  Definition eq_f32b (x y : f32) : bool := F32.eqb x y.
  Definition eq_f64b (x y : f64) : bool := F64.eqb x y.

  Definition ne_f32 (x y : f32) : Prop := ~ eq_f32 x y.
  Definition ne_f64 (x y : f64) : Prop := ~ eq_f64 x y.
  Definition ne_f32b (x y : f32) : bool := negb (eq_f32b x y).
  Definition ne_f64b (x y : f64) : bool := negb (eq_f64b x y).

  Definition le_f32 (x y : f32) : Prop := F32.le x y.
  Definition le_f64 (x y : f64) : Prop := F64.le x y.
  Definition le_f32b (x y : f32) : bool := F32.leb x y.
  Definition le_f64b (x y : f64) : bool := F64.leb x y.

  Definition lt_f32 (x y : f32) : Prop := F32.lt x y.
  Definition lt_f64 (x y : f64) : Prop := F64.lt x y.
  Definition lt_f32b (x y : f32) : bool := F32.ltb x y.
  Definition lt_f64b (x y : f64) : bool := F64.ltb x y.

  (* Arithmetic & Square Root (cfloat.mlw:162-188) *)

  Definition neg_f32 (x : f32) : f32 := F32.neg x.
  Definition neg_f64 (x : f64) : f64 := F64.neg x.

  Definition add_f32 (x y : f32) : f32 := F32.add Rounding.RNE x y.
  Definition add_f64 (x y : f64) : f64 := F64.add Rounding.RNE x y.

  Definition sub_f32 (x y : f32) : f32 := F32.sub Rounding.RNE x y.
  Definition sub_f64 (x y : f64) : f64 := F64.sub Rounding.RNE x y.

  Definition mul_f32 (x y : f32) : f32 := F32.mul Rounding.RNE x y.
  Definition mul_f64 (x y : f64) : f64 := F64.mul Rounding.RNE x y.

  Definition div_f32 (x y : f32) : f32 := F32.div Rounding.RNE x y.
  Definition div_f64 (x y : f64) : f64 := F64.div Rounding.RNE x y.

  Definition sqrt_f32 (x : f32) : f32 := F32.sqrt Rounding.RNE x.
  Definition sqrt_f64 (x : f64) : f64 := F64.sqrt Rounding.RNE x.

  (* Models (cfloat.mlw:192-198) *)

  Definition model_f32 (f : f32) : R := of_f32 f.
  Definition delta_f32 (f : f32) : R := Rabs (of_f32 f - model_f32 f).
  Definition error_f32 (f : f32) : R := delta_f32 f / Rabs (model_f32 f).

  Definition model_f64 (f : f64) : R := of_f64 f.
  Definition delta_f64 (f : f64) : R := Rabs (of_f64 f - model_f64 f).
  Definition error_f64 (f : f64) : R := delta_f64 f / Rabs (model_f64 f).

  (* Sign (cfloat.mlw:202-214, #165 NaN-safe sign) *)

  Definition sign_f32 (f : f32) : sign :=
    match f with
    | B754_nan => NaN_Sign
    | B754_zero s | B754_infinity s | B754_finite s _ _ _ =>
        if s then Negative else Positive
    end.

  Theorem positive_f32_sign : forall f : f32,
    F32.is_positive f <-> sign_f32 f = Positive.
  Proof.
    intro f. destruct f as [s | s | | s m e Hb]; simpl;
      unfold F32.is_positive, bf_is_positive; simpl.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - split; intro H; [destruct H; discriminate | discriminate].
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
  Qed.

  Theorem negative_f32_sign : forall f : f32,
    F32.is_negative f <-> sign_f32 f = Negative.
  Proof.
    intro f. destruct f as [s | s | | s m e Hb]; simpl;
      unfold F32.is_negative, bf_is_negative; simpl.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - split; intro H; [destruct H; discriminate | discriminate].
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
  Qed.

  Definition sign_f64 (f : f64) : sign :=
    match f with
    | B754_nan => NaN_Sign
    | B754_zero s | B754_infinity s | B754_finite s _ _ _ =>
        if s then Negative else Positive
    end.

  Theorem positive_f64_sign : forall f : f64,
    F64.is_positive f <-> sign_f64 f = Positive.
  Proof.
    intro f. destruct f as [s | s | | s m e Hb]; simpl;
      unfold F64.is_positive, bf_is_positive; simpl.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - split; intro H; [destruct H; discriminate | discriminate].
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
  Qed.

  Theorem negative_f64_sign : forall f : f64,
    F64.is_negative f <-> sign_f64 f = Negative.
  Proof.
    intro f. destruct f as [s | s | | s m e Hb]; simpl;
      unfold F64.is_negative, bf_is_negative; simpl.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
    - split; intro H; [destruct H; discriminate | discriminate].
    - destruct s; split; intro H; try (destruct H; discriminate); try discriminate;
        split; reflexivity.
  Qed.

  Close Scope R_scope.

End Cfloat.
