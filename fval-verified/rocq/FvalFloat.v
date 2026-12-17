From Stdlib Require Import ZArith Reals Lra Lia Bool List Eqdep_dec.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.

Open Scope Z_scope.

(** Precision selector matching the shared OCaml FVAL_CORE signature. *)

Inductive fprec : Type :=
| Single : fprec
| Double : fprec
| Long_Double : fprec
| Real : fprec.

Definition prec_of (p : fprec) : Z :=
  match p with
  | Single => 24
  | Double | Long_Double | Real => 53
  end.

Definition emax_of (p : fprec) : Z :=
  match p with
  | Single => 128
  | Double | Long_Double | Real => 1024
  end.

Definition is_exact_prec (p : fprec) : bool :=
  match p with
  | Single | Double => true
  | Long_Double | Real => false
  end.

Lemma prec_of_gt_1 : forall p, 1 < prec_of p.
Proof. destruct p; unfold prec_of; lia. Qed.

Lemma prec_of_lt_emax : forall p, prec_of p < emax_of p.
Proof. destruct p; unfold prec_of, emax_of; lia. Qed.

Lemma prec_gt_0_of_gt_1 : forall prec, 1 < prec -> FLX.Prec_gt_0 prec.
Proof. intros prec H. unfold FLX.Prec_gt_0. lia. Qed.

Lemma prec_lt_emax_of_lt : forall prec emax, prec < emax -> Prec_lt_emax prec emax.
Proof. intros prec emax H. unfold Prec_lt_emax. exact H. Qed.

(** Concrete IEEE-754 single-NaN floating-point type. *)

Definition flt (prec emax : Z) : Type := BinarySingleNaN.binary_float prec emax.

Definition flt_of (p : fprec) : Type := flt (prec_of p) (emax_of p).

Inductive relation : Type :=
| Lt | Le | Gt | Ge | Eq | Ne.

(** ========================================================================= *)
(** Part 1: Purely discrete IEEE-754 order, constants, adjacency, rounding    *)
(** ========================================================================= *)

Definition flt_emin (prec emax : Z) : Z := 3 - emax - prec.

Definition flt_half_mant (prec : Z) : Z := Z.pow 2 (prec - 1).

Definition flt_full_mant (prec : Z) : Z := Z.pow 2 prec.

Definition flt_max_mag (prec emax : Z) : Z :=
  (2 * emax - 1) * Z.pow 2 (prec - 1) - 1.

Lemma zpow2_pos : forall k, 0 <= k -> 0 < Z.pow 2 k.
Proof. intros k Hk. apply Z.pow_pos_nonneg; lia. Qed.

Lemma zpow2_succ : forall k, 0 <= k -> Z.pow 2 (k + 1) = 2 * Z.pow 2 k.
Proof. intros k Hk. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. Qed.

Lemma flt_full_eq_2_half : forall prec,
  1 < prec -> flt_full_mant prec = 2 * flt_half_mant prec.
Proof.
  intros prec Hprec.
  unfold flt_full_mant, flt_half_mant.
  replace prec with ((prec - 1) + 1) at 1 by lia.
  apply zpow2_succ. lia.
Qed.

Lemma flt_half_mant_ge_2 : forall prec,
  1 < prec -> 2 <= flt_half_mant prec.
Proof.
  intros prec Hprec.
  unfold flt_half_mant.
  change 2 with (Z.pow 2 1).
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma zpower_radix2_eq : forall k, 0 <= k -> Zpower radix2 k = Z.pow 2 k.
Proof.
  intros k Hk.
  destruct k as [| p | p]; [reflexivity | reflexivity | lia].
Qed.

Lemma zdigits2_pos_bounds : forall m,
  0 < m ->
  Z.pow 2 (Zdigits radix2 m - 1) <= m < Z.pow 2 (Zdigits radix2 m).
Proof.
  intros m Hm.
  pose proof (Zdigits_correct radix2 m) as [H1 H2].
  rewrite Z.abs_eq in H1, H2 by lia.
  split; assumption.
Qed.

Lemma zdigits2_unique : forall m p,
  0 < m -> 0 < p ->
  Z.pow 2 (p - 1) <= m < Z.pow 2 p ->
  Zdigits radix2 m = p.
Proof.
  intros m p Hm Hp [H1 H2].
  apply Zdigits_unique.
  rewrite Z.abs_eq by lia.
  split; assumption.
Qed.

Lemma zdigits2_le_iff : forall m p,
  0 < m -> 0 <= p ->
  (Zdigits radix2 m <= p <-> m < Z.pow 2 p).
Proof.
  intros m p Hm Hp.
  pose proof (zdigits2_pos_bounds m Hm) as [H1 H2].
  pose proof (Zdigits_gt_0 radix2 m ltac:(lia)) as Hd.
  split; intros H.
  - eapply Z.lt_le_trans; [exact H2 |].
    apply Z.pow_le_mono_r; lia.
  - destruct (Z_le_gt_dec (Zdigits radix2 m) p) as [Hle | Hgt]; [exact Hle |].
    assert (Hpow : Z.pow 2 p <= Z.pow 2 (Zdigits radix2 m - 1)).
    { apply Z.pow_le_mono_r; lia. }
    lia.
Qed.

Lemma bounded_elim : forall prec emax m e,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax m e = true ->
  flt_emin prec emax <= e <= emax - prec /\
  Z.pos m < Z.pow 2 prec /\
  (e = flt_emin prec emax \/ Z.pow 2 (prec - 1) <= Z.pos m).
Proof.
  intros prec emax m e Hprec Hmax Hb.
  unfold SpecFloat.bounded, SpecFloat.canonical_mantissa in Hb.
  rewrite andb_true_iff, Z.eqb_eq, Z.leb_le in Hb.
  destruct Hb as [Hfexp He_hi].
  unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin in Hfexp.
  change (Z.pos (SpecFloat.digits2_pos m)) with (SpecFloat.Zdigits2 (Z.pos m)) in Hfexp.
  rewrite Zdigits2_Zdigits in Hfexp.
  unfold flt_emin in *.
  pose proof (zdigits2_pos_bounds (Z.pos m) ltac:(lia)) as [Hd1 Hd2].
  pose proof (Zdigits_gt_0 radix2 (Z.pos m) ltac:(lia)) as Hdpos.
  assert (He_lo : 3 - emax - prec <= e) by lia.
  assert (Hd_le : Zdigits radix2 (Z.pos m) <= prec) by lia.
  assert (Hm_lt : Z.pos m < Z.pow 2 prec).
  { apply zdigits2_le_iff; lia. }
  repeat split; try lia.
  destruct (Z.eq_dec e (3 - emax - prec)) as [Heq | Hneq]; [left; exact Heq |].
  right.
  assert (Hd_eq : Zdigits radix2 (Z.pos m) = prec) by lia.
  rewrite Hd_eq in Hd1. exact Hd1.
Qed.

Lemma bounded_intro : forall prec emax m e,
  1 < prec -> prec < emax ->
  flt_emin prec emax <= e <= emax - prec ->
  Z.pos m < Z.pow 2 prec ->
  (e = flt_emin prec emax \/ Z.pow 2 (prec - 1) <= Z.pos m) ->
  SpecFloat.bounded prec emax m e = true.
Proof.
  intros prec emax m e Hprec Hmax [He_lo He_hi] Hm_lt Hnorm.
  unfold SpecFloat.bounded, SpecFloat.canonical_mantissa.
  rewrite andb_true_iff, Z.eqb_eq, Z.leb_le.
  split; [| exact He_hi].
  unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin, flt_emin in *.
  change (Z.pos (SpecFloat.digits2_pos m)) with (SpecFloat.Zdigits2 (Z.pos m)).
  rewrite Zdigits2_Zdigits.
  assert (Hd_le : Zdigits radix2 (Z.pos m) <= prec).
  { apply zdigits2_le_iff; lia. }
  destruct Hnorm as [Hsub | Hn].
  - subst e. lia.
  - assert (Hd_eq : Zdigits radix2 (Z.pos m) = prec).
    { apply zdigits2_unique; lia. }
    rewrite Hd_eq. lia.
Qed.

Lemma B754_finite_eq : forall prec emax s1 m1 e1 H1 s2 m2 e2 H2,
  s1 = s2 -> m1 = m2 -> e1 = e2 ->
  @B754_finite prec emax s1 m1 e1 H1 = @B754_finite prec emax s2 m2 e2 H2.
Proof.
  intros prec emax s1 m1 e1 H1 s2 m2 e2 H2 -> -> ->.
  f_equal. apply UIP_dec. exact bool_dec.
Qed.

(** Constants and classifiers (extraction-friendly wrappers). *)

Definition flt_zero (prec emax : Z) (s : bool) : flt prec emax :=
  @B754_zero prec emax s.

Definition flt_pos_zero (prec emax : Z) : flt prec emax :=
  flt_zero prec emax false.

Definition flt_neg_zero (prec emax : Z) : flt prec emax :=
  flt_zero prec emax true.

Definition flt_inf (prec emax : Z) (s : bool) : flt prec emax :=
  @B754_infinity prec emax s.

Definition flt_pos_inf (prec emax : Z) : flt prec emax :=
  flt_inf prec emax false.

Definition flt_neg_inf (prec emax : Z) : flt prec emax :=
  flt_inf prec emax true.

Definition flt_nan (prec emax : Z) : flt prec emax :=
  @B754_nan prec emax.

Lemma flt_max_fin_bounded : forall prec emax,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax (Z.to_pos (Z.pow 2 prec - 1)) (emax - prec) = true.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_full_mant, flt_half_mant in *.
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - rewrite Z2Pos.id by lia. lia.
  - right. rewrite Z2Pos.id by lia. lia.
Qed.

Definition flt_max_fin (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  : flt prec emax :=
  @B754_finite prec emax false (Z.to_pos (Z.pow 2 prec - 1)) (emax - prec)
    (flt_max_fin_bounded prec emax Hprec Hmax).

Lemma flt_min_sub_bounded : forall prec emax,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax 1%positive (flt_emin prec emax) = true.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_full_mant, flt_half_mant in *.
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - lia.
  - left. reflexivity.
Qed.

Definition flt_min_sub (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  : flt prec emax :=
  @B754_finite prec emax false 1%positive (flt_emin prec emax)
    (flt_min_sub_bounded prec emax Hprec Hmax).

Definition flt_neg (prec emax : Z) (x : flt prec emax) : flt prec emax :=
  Bopp x.

Definition flt_abs (prec emax : Z) (x : flt prec emax) : flt prec emax :=
  Babs x.

Definition flt_min_fin (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  : flt prec emax :=
  flt_neg prec emax (flt_max_fin prec emax Hprec Hmax).

Definition flt_is_nan (prec emax : Z) (x : flt prec emax) : bool :=
  match x with
  | B754_nan => true
  | _ => false
  end.

Definition flt_is_inf (prec emax : Z) (x : flt prec emax) : bool :=
  match x with
  | B754_infinity _ => true
  | _ => false
  end.

Definition flt_is_finite (prec emax : Z) (x : flt prec emax) : bool :=
  is_finite x.

Definition flt_sign (prec emax : Z) (x : flt prec emax) : bool :=
  Bsign x.

Lemma flt_is_nan_iff : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = true <-> x = flt_nan prec emax.
Proof.
  intros prec emax x. destruct x; simpl; split; intro H; try discriminate; try reflexivity.
Qed.

Lemma flt_is_inf_iff : forall prec emax (x : flt prec emax),
  flt_is_inf prec emax x = true <-> (x = flt_neg_inf prec emax \/ x = flt_pos_inf prec emax).
Proof.
  intros prec emax x.
  destruct x as [[] | [] | | s m e H]; simpl; split; intro Hx;
    try discriminate; try (destruct Hx; discriminate);
    try (left; reflexivity); try (right; reflexivity); reflexivity.
Qed.

Lemma flt_is_finite_spec : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true <->
  (flt_is_nan prec emax x = false /\ flt_is_inf prec emax x = false).
Proof.
  intros prec emax x. destruct x; simpl; intuition discriminate.
Qed.

Lemma flt_neg_invol : forall prec emax (x : flt prec emax),
  flt_neg prec emax (flt_neg prec emax x) = x.
Proof.
  intros prec emax x. destruct x; simpl; try reflexivity; rewrite negb_involutive; reflexivity.
Qed.

Lemma flt_neg_is_nan : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax (flt_neg prec emax x) = flt_is_nan prec emax x.
Proof. intros prec emax x. destruct x; reflexivity. Qed.

Lemma flt_abs_is_nan : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax (flt_abs prec emax x) = flt_is_nan prec emax x.
Proof. intros prec emax x. destruct x; reflexivity. Qed.

Lemma flt_abs_neg_zero : forall prec emax,
  flt_abs prec emax (flt_neg_zero prec emax) = flt_pos_zero prec emax.
Proof. intros prec emax. reflexivity. Qed.

(** Total order strictly distinguishing -0.0 < +0.0 on non-NaNs, with NaN < -inf
    matching Float_shim.f_total_compare bit-for-bit. *)

Definition flt_total_compare (prec emax : Z) (x y : flt prec emax) : comparison :=
  match x, y with
  | B754_nan, B754_nan => Datatypes.Eq
  | B754_nan, _ => Datatypes.Lt
  | _, B754_nan => Datatypes.Gt
  | B754_infinity true, B754_infinity true => Datatypes.Eq
  | B754_infinity true, _ => Datatypes.Lt
  | _, B754_infinity true => Datatypes.Gt
  | B754_infinity false, B754_infinity false => Datatypes.Eq
  | B754_infinity false, _ => Datatypes.Gt
  | _, B754_infinity false => Datatypes.Lt
  | B754_zero s1, B754_zero s2 =>
      match s1, s2 with
      | true, true => Datatypes.Eq
      | true, false => Datatypes.Lt
      | false, true => Datatypes.Gt
      | false, false => Datatypes.Eq
      end
  | B754_zero _, B754_finite true _ _ _ => Datatypes.Gt
  | B754_zero _, B754_finite false _ _ _ => Datatypes.Lt
  | B754_finite true _ _ _, B754_zero _ => Datatypes.Lt
  | B754_finite false _ _ _, B754_zero _ => Datatypes.Gt
  | B754_finite true m1 e1 _, B754_finite true m2 e2 _ =>
      match Z.compare e2 e1 with
      | Datatypes.Eq => Pos.compare m2 m1
      | c => c
      end
  | B754_finite true _ _ _, B754_finite false _ _ _ => Datatypes.Lt
  | B754_finite false _ _ _, B754_finite true _ _ _ => Datatypes.Gt
  | B754_finite false m1 e1 _, B754_finite false m2 e2 _ =>
      match Z.compare e1 e2 with
      | Datatypes.Eq => Pos.compare m1 m2
      | c => c
      end
  end.

Definition flt_leb (prec emax : Z) (x y : flt prec emax) : bool :=
  match flt_total_compare prec emax x y with
  | Datatypes.Gt => false
  | _ => true
  end.

Definition flt_ltb (prec emax : Z) (x y : flt prec emax) : bool :=
  match flt_total_compare prec emax x y with
  | Datatypes.Lt => true
  | _ => false
  end.

Definition flt_eqb (prec emax : Z) (x y : flt prec emax) : bool :=
  match flt_total_compare prec emax x y with
  | Datatypes.Eq => true
  | _ => false
  end.

Definition flt_min (prec emax : Z) (x y : flt prec emax) : flt prec emax :=
  if flt_leb prec emax x y then x else y.

Definition flt_max (prec emax : Z) (x y : flt prec emax) : flt prec emax :=
  if flt_leb prec emax x y then y else x.

Definition flt_le {prec emax : Z} (x y : flt prec emax) : Prop :=
  flt_is_nan prec emax x = false /\
  flt_is_nan prec emax y = false /\
  flt_total_compare prec emax x y <> Datatypes.Gt.

Definition flt_lt {prec emax : Z} (x y : flt prec emax) : Prop :=
  flt_is_nan prec emax x = false /\
  flt_is_nan prec emax y = false /\
  flt_total_compare prec emax x y = Datatypes.Lt.

(** Order-isomorphic integer rank bijection on floats (NaN at -(M_max + 2)). *)

Definition mag_rank (prec emax : Z) (m : positive) (e : Z) : Z :=
  (e - flt_emin prec emax) * flt_half_mant prec + Z.pos m.

Definition flt_rank (prec emax : Z) (x : flt prec emax) : Z :=
  match x with
  | B754_nan => - (flt_max_mag prec emax + 2)
  | B754_infinity true => - (flt_max_mag prec emax + 1)
  | B754_finite true m e _ => - mag_rank prec emax m e
  | B754_zero true => 0
  | B754_zero false => 1
  | B754_finite false m e _ => 1 + mag_rank prec emax m e
  | B754_infinity false => flt_max_mag prec emax + 2
  end.

Lemma mag_rank_bounds : forall prec emax m e,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax m e = true ->
  1 <= mag_rank prec emax m e <= flt_max_mag prec emax.
Proof.
  intros prec emax m e Hprec Hmax Hb.
  pose proof (bounded_elim prec emax m e Hprec Hmax Hb) as [[He_lo He_hi] [Hm_lt _]].
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold mag_rank, flt_max_mag, flt_emin, flt_full_mant, flt_half_mant in *.
  nia.
Qed.

Lemma flt_max_mag_ge_1 : forall prec emax,
  1 < prec -> prec < emax ->
  1 <= flt_max_mag prec emax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_max_mag, flt_half_mant in *.
  nia.
Qed.

Lemma flt_rank_bounds : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  - (flt_max_mag prec emax + 1) <= flt_rank prec emax x <= flt_max_mag prec emax + 2.
Proof.
  intros prec emax x Hprec Hmax Hnn.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  destruct x as [[] | [] | | [] m e H]; unfold flt_rank; simpl in Hnn; try discriminate; try lia.
  - pose proof (mag_rank_bounds prec emax m e Hprec Hmax H). lia.
  - pose proof (mag_rank_bounds prec emax m e Hprec Hmax H). lia.
Qed.

Lemma mag_rank_compare : forall prec emax m1 e1 m2 e2,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax m1 e1 = true ->
  SpecFloat.bounded prec emax m2 e2 = true ->
  (match Z.compare e1 e2 with Datatypes.Eq => Pos.compare m1 m2 | c => c end) =
  Z.compare (mag_rank prec emax m1 e1) (mag_rank prec emax m2 e2).
Proof.
  intros prec emax m1 e1 m2 e2 Hprec Hmax H1 H2.
  pose proof (bounded_elim prec emax m1 e1 Hprec Hmax H1) as [[He1_lo He1_hi] [Hm1_lt Hn1]].
  pose proof (bounded_elim prec emax m2 e2 Hprec Hmax H2) as [[He2_lo He2_hi] [Hm2_lt Hn2]].
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold mag_rank, flt_full_mant, flt_half_mant in *.
  destruct (Z.compare_spec e1 e2) as [Heq | Hlt | Hgt].
  - subst e2.
    destruct (Pos.compare_spec m1 m2) as [Hm | Hm | Hm]; symmetry.
    + subst m2. apply Z.compare_eq_iff. lia.
    + apply Z.compare_lt_iff. lia.
    + apply Z.compare_gt_iff. lia.
  - assert (Hm2_ge : Z.pow 2 (prec - 1) <= Z.pos m2).
    { destruct Hn2; [lia | assumption]. }
    symmetry. apply Z.compare_lt_iff. nia.
  - assert (Hm1_ge : Z.pow 2 (prec - 1) <= Z.pos m1).
    { destruct Hn1; [lia | assumption]. }
    symmetry. apply Z.compare_gt_iff. nia.
Qed.

Lemma flt_total_compare_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_total_compare prec emax x y =
  Z.compare (flt_rank prec emax x) (flt_rank prec emax y).
Proof.
  intros prec emax x y Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmax_pos.
  destruct x as [[] | [] | | [] m1 e1 H1], y as [[] | [] | | [] m2 e2 H2];
    unfold flt_total_compare, flt_rank;
    try (pose proof (mag_rank_bounds prec emax m1 e1 Hprec Hmax H1));
    try (pose proof (mag_rank_bounds prec emax m2 e2 Hprec Hmax H2));
    try (symmetry; apply Z.compare_eq_iff; lia);
    try (symmetry; apply Z.compare_lt_iff; lia);
    try (symmetry; apply Z.compare_gt_iff; lia).
  - rewrite (mag_rank_compare prec emax m2 e2 m1 e1 Hprec Hmax H2 H1).
    destruct (Z.compare_spec (mag_rank prec emax m2 e2) (mag_rank prec emax m1 e1));
      symmetry; [apply Z.compare_eq_iff | apply Z.compare_lt_iff | apply Z.compare_gt_iff]; lia.
  - rewrite (mag_rank_compare prec emax m1 e1 m2 e2 Hprec Hmax H1 H2).
    destruct (Z.compare_spec (mag_rank prec emax m1 e1) (mag_rank prec emax m2 e2));
      symmetry; [apply Z.compare_eq_iff | apply Z.compare_lt_iff | apply Z.compare_gt_iff]; lia.
Qed.

Lemma flt_rank_inj : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_rank prec emax x = flt_rank prec emax y -> x = y.
Proof.
  intros prec emax x y Hprec Hmax Heq.
  assert (Hc : flt_total_compare prec emax x y = Datatypes.Eq).
  { rewrite flt_total_compare_rank by assumption.
    apply Z.compare_eq_iff. exact Heq. }
  destruct x as [[] | [] | | [] m1 e1 H1], y as [[] | [] | | [] m2 e2 H2];
    simpl in Hc; try discriminate; try reflexivity.
  - destruct (Z.compare_spec e2 e1) as [He | | ]; try discriminate.
    apply Pos.compare_eq in Hc.
    apply B754_finite_eq; congruence.
  - destruct (Z.compare_spec e1 e2) as [He | | ]; try discriminate.
    apply Pos.compare_eq in Hc.
    apply B754_finite_eq; congruence.
Qed.

Lemma flt_eqb_eq : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_eqb prec emax x y = true <-> x = y.
Proof.
  intros prec emax x y Hprec Hmax.
  unfold flt_eqb.
  rewrite flt_total_compare_rank by assumption.
  destruct (Z.compare_spec (flt_rank prec emax x) (flt_rank prec emax y)) as [Heq | Hlt | Hgt].
  - split; [intros _; apply flt_rank_inj; assumption | intros _; reflexivity].
  - split; [discriminate | intros ->; lia].
  - split; [discriminate | intros ->; lia].
Qed.

Lemma flt_le_rank_iff : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y <->
  (flt_is_nan prec emax x = false /\
   flt_is_nan prec emax y = false /\
   flt_rank prec emax x <= flt_rank prec emax y).
Proof.
  intros prec emax x y Hprec Hmax.
  unfold flt_le.
  rewrite flt_total_compare_rank by assumption.
  destruct (Z.compare_spec (flt_rank prec emax x) (flt_rank prec emax y));
    intuition (try discriminate; lia).
Qed.

Lemma flt_lt_rank_iff : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_lt x y <->
  (flt_is_nan prec emax x = false /\
   flt_is_nan prec emax y = false /\
   flt_rank prec emax x < flt_rank prec emax y).
Proof.
  intros prec emax x y Hprec Hmax.
  unfold flt_lt.
  rewrite flt_total_compare_rank by assumption.
  destruct (Z.compare_spec (flt_rank prec emax x) (flt_rank prec emax y));
    intuition (try discriminate; lia).
Qed.

Lemma flt_leb_le : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  (flt_leb prec emax x y = true <-> flt_le x y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_leb, flt_le.
  destruct (flt_total_compare prec emax x y); intuition discriminate.
Qed.

Lemma flt_ltb_lt : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  (flt_ltb prec emax x y = true <-> flt_lt x y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_ltb, flt_lt.
  destruct (flt_total_compare prec emax x y); intuition discriminate.
Qed.

(** Total order laws on non-NaNs. *)

Theorem flt_le_refl : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_le x x.
Proof.
  intros prec emax x Hprec Hmax Hx.
  apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia.
Qed.

Theorem flt_le_antisym : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y -> flt_le y x -> x = y.
Proof.
  intros prec emax x y Hprec Hmax Hxy Hyx.
  apply flt_le_rank_iff in Hxy; try assumption.
  apply flt_le_rank_iff in Hyx; try assumption.
  apply flt_rank_inj; try assumption; lia.
Qed.

Theorem flt_le_trans : forall prec emax (x y z : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y -> flt_le y z -> flt_le x z.
Proof.
  intros prec emax x y z Hprec Hmax Hxy Hyz.
  apply flt_le_rank_iff in Hxy; try assumption.
  apply flt_le_rank_iff in Hyz; try assumption.
  apply flt_le_rank_iff; try assumption.
  intuition lia.
Qed.

Theorem flt_le_total : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_le x y \/ flt_le y x.
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  destruct (Z_le_gt_dec (flt_rank prec emax x) (flt_rank prec emax y)).
  - left. apply flt_le_rank_iff; try assumption. intuition.
  - right. apply flt_le_rank_iff; try assumption. intuition lia.
Qed.

Theorem flt_lt_le_weak : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_lt x y -> flt_le x y.
Proof.
  intros prec emax x y Hprec Hmax H.
  apply flt_lt_rank_iff in H; try assumption.
  apply flt_le_rank_iff; try assumption. intuition lia.
Qed.

Theorem flt_neg_zero_lt_pos_zero : forall prec emax,
  1 < prec -> prec < emax ->
  flt_lt (flt_neg_zero prec emax) (flt_pos_zero prec emax).
Proof.
  intros prec emax Hprec Hmax.
  apply flt_lt_rank_iff; try assumption. simpl. repeat split; try reflexivity; lia.
Qed.

Lemma flt_neg_rank : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_rank prec emax (flt_neg prec emax x) = 1 - flt_rank prec emax x.
Proof.
  intros prec emax x Hx.
  destruct x as [[] | [] | | [] m e H]; simpl in Hx; try discriminate;
    cbn [flt_neg Bopp negb flt_rank]; lia.
Qed.

Theorem flt_neg_antitone : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y -> flt_le (flt_neg prec emax y) (flt_neg prec emax x).
Proof.
  intros prec emax x y Hprec Hmax Hxy.
  apply flt_le_rank_iff in Hxy; try assumption.
  destruct Hxy as [Hx [Hy Hr]].
  apply flt_le_rank_iff; try assumption.
  rewrite !flt_neg_is_nan, !flt_neg_rank by assumption.
  repeat split; try assumption; lia.
Qed.

Lemma flt_sign_le_neg_zero : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  (flt_sign prec emax x = true <-> flt_le x (flt_neg_zero prec emax)).
Proof.
  intros prec emax x Hprec Hmax Hx.
  rewrite flt_le_rank_iff by assumption.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmax_pos.
  destruct x as [[] | [] | | [] m e H];
    unfold flt_sign, flt_neg_zero, flt_zero, flt_is_nan, flt_rank, Bsign in *;
    try discriminate;
    try (pose proof (mag_rank_bounds prec emax m e Hprec Hmax H));
    intuition (try discriminate; lia).
Qed.

Lemma flt_sign_ge_pos_zero : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  (flt_sign prec emax x = false <-> flt_le (flt_pos_zero prec emax) x).
Proof.
  intros prec emax x Hprec Hmax Hx.
  rewrite flt_le_rank_iff by assumption.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmax_pos.
  destruct x as [[] | [] | | [] m e H];
    unfold flt_sign, flt_pos_zero, flt_zero, flt_is_nan, flt_rank, Bsign in *;
    try discriminate;
    try (pose proof (mag_rank_bounds prec emax m e Hprec Hmax H));
    intuition (try discriminate; lia).
Qed.

Lemma flt_neg_inf_le : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_le (flt_neg_inf prec emax) x.
Proof.
  intros prec emax x Hprec Hmax Hx.
  apply flt_le_rank_iff; try assumption.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx).
  simpl. repeat split; try assumption; lia.
Qed.

Lemma flt_le_pos_inf : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_le x (flt_pos_inf prec emax).
Proof.
  intros prec emax x Hprec Hmax Hx.
  apply flt_le_rank_iff; try assumption.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx).
  simpl. repeat split; try assumption; lia.
Qed.

Lemma flt_max_fin_rank : forall prec emax Hprec Hmax,
  flt_rank prec emax (flt_max_fin prec emax Hprec Hmax) = flt_max_mag prec emax + 1.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  cbn [flt_max_fin flt_rank].
  unfold mag_rank, flt_max_mag, flt_emin, flt_full_mant, flt_half_mant in *.
  rewrite Z2Pos.id by lia. nia.
Qed.

Lemma flt_min_fin_rank : forall prec emax Hprec Hmax,
  flt_rank prec emax (flt_min_fin prec emax Hprec Hmax) = - flt_max_mag prec emax.
Proof.
  intros prec emax Hprec Hmax.
  unfold flt_min_fin. rewrite flt_neg_rank by reflexivity.
  rewrite flt_max_fin_rank. lia.
Qed.

Lemma flt_finite_bounds : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_finite prec emax x = true <->
  (flt_le (flt_min_fin prec emax Hprec Hmax) x /\
   flt_le x (flt_max_fin prec emax Hprec Hmax)).
Proof.
  intros prec emax Hprec Hmax x.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  rewrite !flt_le_rank_iff by assumption.
  rewrite flt_max_fin_rank, flt_min_fin_rank.
  destruct x as [[] | [] | | [] m e H];
    cbn [flt_is_finite is_finite flt_is_nan flt_min_fin flt_max_fin flt_neg Bopp flt_rank];
    try (pose proof (mag_rank_bounds prec emax m e Hprec Hmax H));
    intuition (try discriminate; try reflexivity; lia).
Qed.

Lemma flt_min_le_l : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_le (flt_min prec emax x y) x.
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_min.
  destruct (flt_leb prec emax x y) eqn:Hle.
  - apply flt_le_refl; assumption.
  - destruct (flt_le_total prec emax x y Hprec Hmax Hx Hy) as [H | H]; [| exact H].
    apply flt_leb_le in H; try assumption. congruence.
Qed.

Lemma flt_min_le_r : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_le (flt_min prec emax x y) y.
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_min.
  destruct (flt_leb prec emax x y) eqn:Hle.
  - apply flt_leb_le; assumption.
  - apply flt_le_refl; assumption.
Qed.

Lemma flt_le_min : forall prec emax (z x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le z x -> flt_le z y -> flt_le z (flt_min prec emax x y).
Proof.
  intros prec emax z x y Hprec Hmax H1 H2.
  unfold flt_min. destruct (flt_leb prec emax x y); assumption.
Qed.

Lemma flt_max_ge_l : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_le x (flt_max prec emax x y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_max.
  destruct (flt_leb prec emax x y) eqn:Hle.
  - apply flt_leb_le; assumption.
  - apply flt_le_refl; assumption.
Qed.

Lemma flt_max_ge_r : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_le y (flt_max prec emax x y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_max.
  destruct (flt_leb prec emax x y) eqn:Hle.
  - apply flt_le_refl; assumption.
  - destruct (flt_le_total prec emax x y Hprec Hmax Hx Hy) as [H | H]; [| exact H].
    apply flt_leb_le in H; try assumption. congruence.
Qed.

Lemma flt_max_le : forall prec emax (x y z : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x z -> flt_le y z -> flt_le (flt_max prec emax x y) z.
Proof.
  intros prec emax x y z Hprec Hmax H1 H2.
  unfold flt_max. destruct (flt_leb prec emax x y); assumption.
Qed.

Lemma flt_min_is_nan : forall prec emax (x y : flt prec emax),
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_is_nan prec emax (flt_min prec emax x y) = false.
Proof. intros prec emax x y Hx Hy. unfold flt_min. destruct (flt_leb prec emax x y); assumption. Qed.

Lemma flt_max_is_nan : forall prec emax (x y : flt prec emax),
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_is_nan prec emax (flt_max prec emax x y) = false.
Proof. intros prec emax x y Hx Hy. unfold flt_max. destruct (flt_leb prec emax x y); assumption. Qed.

(** IEEE-754 comparison and relational evaluator. *)

Definition flt_ieee_compare (prec emax : Z) (x y : flt prec emax) : option comparison :=
  Bcompare x y.

Definition flt_rel_eval (prec emax : Z) (op : relation) (x y : flt prec emax) : bool :=
  match flt_ieee_compare prec emax x y with
  | None =>
      match op with
      | Ne => true
      | _ => false
      end
  | Some Datatypes.Lt =>
      match op with
      | Lt | Le | Ne => true
      | _ => false
      end
  | Some Datatypes.Eq =>
      match op with
      | Le | Ge | Eq => true
      | _ => false
      end
  | Some Datatypes.Gt =>
      match op with
      | Gt | Ge | Ne => true
      | _ => false
      end
  end.

Lemma flt_ieee_compare_nan_l : forall prec emax (y : flt prec emax),
  flt_ieee_compare prec emax (flt_nan prec emax) y = None.
Proof. intros. reflexivity. Qed.

Lemma flt_ieee_compare_nan_r : forall prec emax (x : flt prec emax),
  flt_ieee_compare prec emax x (flt_nan prec emax) = None.
Proof. intros prec emax x. destruct x; reflexivity. Qed.

Lemma flt_ieee_compare_non_nan : forall prec emax (x y : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_ieee_compare prec emax x y =
  Some (match x, y with
        | B754_zero _, B754_zero _ => Datatypes.Eq
        | _, _ => flt_total_compare prec emax x y
        end).
Proof.
  intros prec emax x y Hx Hy.
  unfold flt_ieee_compare, Bcompare, flt_total_compare.
  destruct x as [[] | [] | | [] m1 e1 H1], y as [[] | [] | | [] m2 e2 H2];
    simpl in *; try discriminate; try reflexivity.
  - rewrite Z.compare_antisym, Pos.compare_antisym.
    destruct (Z.compare e2 e1), (Pos.compare m2 m1); reflexivity.
Qed.

Lemma flt_le_implies_ieee_le : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y ->
  flt_ieee_compare prec emax x y = Some Datatypes.Lt \/
  flt_ieee_compare prec emax x y = Some Datatypes.Eq.
Proof.
  intros prec emax x y Hprec Hmax [Hx [Hy Hc]].
  rewrite flt_ieee_compare_non_nan by assumption.
  destruct (flt_total_compare prec emax x y) eqn:E;
    [| | exfalso; apply Hc; reflexivity];
    destruct x, y; try (left; reflexivity); try (right; reflexivity).
Qed.

(** Exact inverse of [flt_rank], powering [flt_next] and [flt_prev]. *)

Lemma of_mag_rank_sub_bounded : forall prec emax r,
  1 < prec -> prec < emax ->
  1 <= r < flt_half_mant prec ->
  SpecFloat.bounded prec emax (Z.to_pos r) (flt_emin prec emax) = true.
Proof.
  intros prec emax r Hprec Hmax [Hr1 Hr2].
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_full_mant, flt_half_mant in *.
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - rewrite Z2Pos.id by lia. lia.
  - left. reflexivity.
Qed.

Lemma of_mag_rank_norm_bounded : forall prec emax r,
  1 < prec -> prec < emax ->
  flt_half_mant prec <= r <= flt_max_mag prec emax ->
  let H := flt_half_mant prec in
  let q := Z.div r H in
  let rem := Z.modulo r H in
  SpecFloat.bounded prec emax (Z.to_pos (H + rem)) (flt_emin prec emax + (q - 1)) = true.
Proof.
  intros prec emax r Hprec Hmax [Hr1 Hr2] H q rem.
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  assert (HH : 0 < H) by (unfold H; lia).
  pose proof (Z.div_mod r H ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound r H HH) as Hrem.
  fold q rem in Hdm, Hrem.
  assert (Hq_lo : 1 <= q) by nia.
  assert (Hq_hi : q <= 2 * emax - 2).
  { unfold flt_max_mag in Hr2. change (Z.pow 2 (prec - 1)) with H in Hr2. nia. }
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - rewrite Z2Pos.id by lia. unfold flt_full_mant in Hfull. change (flt_half_mant prec) with H in Hfull. lia.
  - right. rewrite Z2Pos.id by lia. change (Z.pow 2 (prec - 1)) with H. lia.
Qed.

Definition flt_of_mag_rank (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (s : bool) (r : Z) : flt prec emax :=
  match Z_le_gt_dec 1 r with
  | right _ => flt_zero prec emax s
  | left Hr1 =>
      match Z_lt_ge_dec r (flt_half_mant prec) with
      | left Hr_sub =>
          @B754_finite prec emax s (Z.to_pos r) (flt_emin prec emax)
            (of_mag_rank_sub_bounded prec emax r Hprec Hmax (conj Hr1 Hr_sub))
      | right Hr_ge =>
          match Z_le_gt_dec r (flt_max_mag prec emax) with
          | left Hr_hi =>
              let H := flt_half_mant prec in
              let q := Z.div r H in
              let rem := Z.modulo r H in
              @B754_finite prec emax s (Z.to_pos (H + rem)) (flt_emin prec emax + (q - 1))
                (of_mag_rank_norm_bounded prec emax r Hprec Hmax (conj (Z.ge_le _ _ Hr_ge) Hr_hi))
          | right _ => flt_inf prec emax s
          end
      end
  end.

Lemma flt_of_mag_rank_spec : forall prec emax Hprec Hmax s r,
  1 <= r <= flt_max_mag prec emax ->
  flt_is_nan prec emax (flt_of_mag_rank prec emax Hprec Hmax s r) = false /\
  flt_rank prec emax (flt_of_mag_rank prec emax Hprec Hmax s r) =
    if s then - r else 1 + r.
Proof.
  intros prec emax Hprec Hmax s r [Hr1 Hr2].
  unfold flt_of_mag_rank.
  destruct (Z_le_gt_dec 1 r); [| lia].
  destruct (Z_lt_ge_dec r (flt_half_mant prec)) as [Hsub | Hnorm].
  - destruct s; cbn [flt_is_nan flt_rank]; split; try reflexivity;
      unfold mag_rank; rewrite Z2Pos.id by lia; lia.
  - destruct (Z_le_gt_dec r (flt_max_mag prec emax)); [| lia].
    pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
    pose proof (Z.div_mod r (flt_half_mant prec) ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound r (flt_half_mant prec) ltac:(lia)) as Hrem.
    destruct s; cbn [flt_is_nan flt_rank]; split; try reflexivity;
      unfold mag_rank; rewrite Z2Pos.id by lia; nia.
Qed.

Definition flt_of_rank (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (k : Z) : flt prec emax :=
  if Z.leb k (- (flt_max_mag prec emax + 1)) then flt_neg_inf prec emax
  else if Z.ltb k 0 then flt_of_mag_rank prec emax Hprec Hmax true (- k)
  else if Z.eqb k 0 then flt_neg_zero prec emax
  else if Z.eqb k 1 then flt_pos_zero prec emax
  else if Z.leb k (flt_max_mag prec emax + 1) then flt_of_mag_rank prec emax Hprec Hmax false (k - 1)
  else flt_pos_inf prec emax.

Lemma flt_of_rank_spec : forall prec emax Hprec Hmax k,
  - (flt_max_mag prec emax + 1) <= k <= flt_max_mag prec emax + 2 ->
  flt_is_nan prec emax (flt_of_rank prec emax Hprec Hmax k) = false /\
  flt_rank prec emax (flt_of_rank prec emax Hprec Hmax k) = k.
Proof.
  intros prec emax Hprec Hmax k [Hk1 Hk2].
  unfold flt_of_rank.
  destruct (Z.leb_spec k (- (flt_max_mag prec emax + 1))) as [H1 | H1].
  - simpl. split; [reflexivity | lia].
  - destruct (Z.ltb_spec k 0) as [H2 | H2].
    + pose proof (flt_of_mag_rank_spec prec emax Hprec Hmax true (- k) ltac:(lia)) as [Hn Hr].
      split; [exact Hn | lia].
    + destruct (Z.eqb_spec k 0) as [H3 | H3].
      * subst k. simpl. split; reflexivity.
      * destruct (Z.eqb_spec k 1) as [H4 | H4].
        -- subst k. simpl. split; reflexivity.
        -- destruct (Z.leb_spec k (flt_max_mag prec emax + 1)) as [H5 | H5].
           ++ pose proof (flt_of_mag_rank_spec prec emax Hprec Hmax false (k - 1) ltac:(lia)) as [Hn Hr].
              split; [exact Hn | lia].
           ++ simpl. split; [reflexivity | lia].
Qed.

(** Exact adjacent floats: [flt_next], [flt_prev], [flt_next_ieee], [flt_prev_ieee]. *)

Definition flt_next (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  if flt_is_nan prec emax x then flt_nan prec emax
  else flt_of_rank prec emax Hprec Hmax
         (Z.min (flt_max_mag prec emax + 2) (flt_rank prec emax x + 1)).

Definition flt_prev (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  if flt_is_nan prec emax x then flt_nan prec emax
  else flt_of_rank prec emax Hprec Hmax
         (Z.max (- (flt_max_mag prec emax + 1)) (flt_rank prec emax x - 1)).

Definition flt_next_ieee (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  if flt_eqb prec emax x (flt_neg_zero prec emax) then
    flt_next prec emax Hprec Hmax (flt_pos_zero prec emax)
  else
    flt_next prec emax Hprec Hmax x.

Definition flt_prev_ieee (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  if flt_eqb prec emax x (flt_pos_zero prec emax) then
    flt_prev prec emax Hprec Hmax (flt_neg_zero prec emax)
  else
    flt_prev prec emax Hprec Hmax x.

Lemma flt_next_rank : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax (flt_next prec emax Hprec Hmax x) = false /\
  flt_rank prec emax (flt_next prec emax Hprec Hmax x) =
    Z.min (flt_max_mag prec emax + 2) (flt_rank prec emax x + 1).
Proof.
  intros prec emax Hprec Hmax x Hx.
  unfold flt_next. rewrite Hx.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx) as Hb.
  apply flt_of_rank_spec. lia.
Qed.

Lemma flt_prev_rank : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax (flt_prev prec emax Hprec Hmax x) = false /\
  flt_rank prec emax (flt_prev prec emax Hprec Hmax x) =
    Z.max (- (flt_max_mag prec emax + 1)) (flt_rank prec emax x - 1).
Proof.
  intros prec emax Hprec Hmax x Hx.
  unfold flt_prev. rewrite Hx.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx) as Hb.
  apply flt_of_rank_spec. lia.
Qed.

Theorem flt_next_pos_inf : forall prec emax Hprec Hmax,
  flt_next prec emax Hprec Hmax (flt_pos_inf prec emax) = flt_pos_inf prec emax.
Proof.
  intros prec emax Hprec Hmax.
  apply flt_rank_inj; try assumption.
  pose proof (flt_next_rank prec emax Hprec Hmax (flt_pos_inf prec emax) eq_refl) as [_ Hr].
  rewrite Hr. cbn [flt_pos_inf flt_inf flt_rank]. lia.
Qed.

Theorem flt_next_neg_inf : forall prec emax Hprec Hmax,
  flt_next prec emax Hprec Hmax (flt_neg_inf prec emax) = flt_min_fin prec emax Hprec Hmax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
  apply flt_rank_inj; try assumption.
  pose proof (flt_next_rank prec emax Hprec Hmax (flt_neg_inf prec emax) eq_refl) as [_ Hr].
  rewrite Hr, flt_min_fin_rank. cbn [flt_neg_inf flt_inf flt_rank]. lia.
Qed.

Theorem flt_next_neg_zero : forall prec emax Hprec Hmax,
  flt_next prec emax Hprec Hmax (flt_neg_zero prec emax) = flt_pos_zero prec emax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
  apply flt_rank_inj; try assumption.
  pose proof (flt_next_rank prec emax Hprec Hmax (flt_neg_zero prec emax) eq_refl) as [_ Hr].
  rewrite Hr. cbn [flt_neg_zero flt_pos_zero flt_zero flt_rank]. lia.
Qed.

Theorem flt_next_pos_zero : forall prec emax Hprec Hmax,
  flt_next prec emax Hprec Hmax (flt_pos_zero prec emax) = flt_min_sub prec emax Hprec Hmax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
  apply flt_rank_inj; try assumption.
  pose proof (flt_next_rank prec emax Hprec Hmax (flt_pos_zero prec emax) eq_refl) as [_ Hr].
  rewrite Hr. cbn [flt_pos_zero flt_zero flt_min_sub flt_rank]. unfold mag_rank. lia.
Qed.

Theorem flt_next_max_fin : forall prec emax Hprec Hmax,
  flt_next prec emax Hprec Hmax (flt_max_fin prec emax Hprec Hmax) = flt_pos_inf prec emax.
Proof.
  intros prec emax Hprec Hmax.
  apply flt_rank_inj; try assumption.
  pose proof (flt_next_rank prec emax Hprec Hmax (flt_max_fin prec emax Hprec Hmax) eq_refl) as [_ Hr].
  rewrite Hr, flt_max_fin_rank. cbn [flt_pos_inf flt_inf flt_rank]. lia.
Qed.

Theorem flt_next_adjacent : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_lt x y -> flt_le (flt_next prec emax Hprec Hmax x) y.
Proof.
  intros prec emax Hprec Hmax x y Hlt.
  apply flt_lt_rank_iff in Hlt; try assumption.
  destruct Hlt as [Hx [Hy Hr]].
  pose proof (flt_next_rank prec emax Hprec Hmax x Hx) as [Hnx Hnr].
  apply flt_le_rank_iff; try assumption.
  repeat split; try assumption; lia.
Qed.

Theorem flt_next_no_between : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_lt x y -> flt_lt y (flt_next prec emax Hprec Hmax x) -> Logic.False.
Proof.
  intros prec emax Hprec Hmax x y H1 H2.
  pose proof (flt_next_adjacent prec emax Hprec Hmax x y H1) as Hle.
  apply flt_le_rank_iff in Hle; try assumption.
  apply flt_lt_rank_iff in H2; try assumption.
  lia.
Qed.

Theorem flt_next_gt : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  x <> flt_pos_inf prec emax ->
  flt_lt x (flt_next prec emax Hprec Hmax x).
Proof.
  intros prec emax Hprec Hmax x Hx Hni.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx) as Hb.
  pose proof (flt_next_rank prec emax Hprec Hmax x Hx) as [Hnx Hnr].
  assert (Hlt : flt_rank prec emax x < flt_max_mag prec emax + 2).
  { destruct (Z.eq_dec (flt_rank prec emax x) (flt_max_mag prec emax + 2)) as [Heq | Hneq]; [| lia].
    exfalso. apply Hni. apply flt_rank_inj; assumption. }
  apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia.
Qed.

Theorem flt_prev_neg_inf : forall prec emax Hprec Hmax,
  flt_prev prec emax Hprec Hmax (flt_neg_inf prec emax) = flt_neg_inf prec emax.
Proof.
  intros prec emax Hprec Hmax.
  apply flt_rank_inj; try assumption.
  pose proof (flt_prev_rank prec emax Hprec Hmax (flt_neg_inf prec emax) eq_refl) as [_ Hr].
  rewrite Hr. cbn [flt_neg_inf flt_inf flt_rank]. lia.
Qed.

Theorem flt_prev_pos_inf : forall prec emax Hprec Hmax,
  flt_prev prec emax Hprec Hmax (flt_pos_inf prec emax) = flt_max_fin prec emax Hprec Hmax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
  apply flt_rank_inj; try assumption.
  pose proof (flt_prev_rank prec emax Hprec Hmax (flt_pos_inf prec emax) eq_refl) as [_ Hr].
  rewrite Hr, flt_max_fin_rank. cbn [flt_pos_inf flt_inf flt_rank]. lia.
Qed.

Theorem flt_prev_pos_zero : forall prec emax Hprec Hmax,
  flt_prev prec emax Hprec Hmax (flt_pos_zero prec emax) = flt_neg_zero prec emax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
  apply flt_rank_inj; try assumption.
  pose proof (flt_prev_rank prec emax Hprec Hmax (flt_pos_zero prec emax) eq_refl) as [_ Hr].
  rewrite Hr. cbn [flt_pos_zero flt_neg_zero flt_zero flt_rank]. lia.
Qed.

Theorem flt_prev_adjacent : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_lt y x -> flt_le y (flt_prev prec emax Hprec Hmax x).
Proof.
  intros prec emax Hprec Hmax x y Hlt.
  apply flt_lt_rank_iff in Hlt; try assumption.
  destruct Hlt as [Hy [Hx Hr]].
  pose proof (flt_prev_rank prec emax Hprec Hmax x Hx) as [Hpx Hpr].
  apply flt_le_rank_iff; try assumption.
  repeat split; try assumption; lia.
Qed.

Theorem flt_prev_no_between : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_lt (flt_prev prec emax Hprec Hmax x) y -> flt_lt y x -> Logic.False.
Proof.
  intros prec emax Hprec Hmax x y H1 H2.
  pose proof (flt_prev_adjacent prec emax Hprec Hmax x y H2) as Hle.
  apply flt_le_rank_iff in Hle; try assumption.
  apply flt_lt_rank_iff in H1; try assumption.
  lia.
Qed.

Theorem flt_prev_lt : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  x <> flt_neg_inf prec emax ->
  flt_lt (flt_prev prec emax Hprec Hmax x) x.
Proof.
  intros prec emax Hprec Hmax x Hx Hni.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx) as Hb.
  pose proof (flt_prev_rank prec emax Hprec Hmax x Hx) as [Hpx Hpr].
  assert (Hgt : - (flt_max_mag prec emax + 1) < flt_rank prec emax x).
  { destruct (Z.eq_dec (flt_rank prec emax x) (- (flt_max_mag prec emax + 1))) as [Heq | Hneq]; [| lia].
    exfalso. apply Hni. apply flt_rank_inj; assumption. }
  apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia.
Qed.

Theorem flt_next_prev_eq : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  x <> flt_neg_inf prec emax ->
  flt_next prec emax Hprec Hmax (flt_prev prec emax Hprec Hmax x) = x.
Proof.
  intros prec emax Hprec Hmax x Hx Hni.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx) as Hb.
  pose proof (flt_prev_rank prec emax Hprec Hmax x Hx) as [Hpx Hpr].
  pose proof (flt_next_rank prec emax Hprec Hmax _ Hpx) as [_ Hnr].
  assert (Hgt : - (flt_max_mag prec emax + 1) < flt_rank prec emax x).
  { destruct (Z.eq_dec (flt_rank prec emax x) (- (flt_max_mag prec emax + 1))) as [Heq | Hneq]; [| lia].
    exfalso. apply Hni. apply flt_rank_inj; assumption. }
  apply flt_rank_inj; try assumption. lia.
Qed.

Theorem flt_prev_next_eq : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  x <> flt_pos_inf prec emax ->
  flt_prev prec emax Hprec Hmax (flt_next prec emax Hprec Hmax x) = x.
Proof.
  intros prec emax Hprec Hmax x Hx Hni.
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hx) as Hb.
  pose proof (flt_next_rank prec emax Hprec Hmax x Hx) as [Hnx Hnr].
  pose proof (flt_prev_rank prec emax Hprec Hmax _ Hnx) as [_ Hpr].
  assert (Hlt : flt_rank prec emax x < flt_max_mag prec emax + 2).
  { destruct (Z.eq_dec (flt_rank prec emax x) (flt_max_mag prec emax + 2)) as [Heq | Hneq]; [| lia].
    exfalso. apply Hni. apply flt_rank_inj; assumption. }
  apply flt_rank_inj; try assumption. lia.
Qed.

Theorem flt_prev_eq_neg_next_neg : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_prev prec emax Hprec Hmax x =
  flt_neg prec emax (flt_next prec emax Hprec Hmax (flt_neg prec emax x)).
Proof.
  intros prec emax Hprec Hmax x.
  destruct (flt_is_nan prec emax x) eqn:Hx.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - apply flt_rank_inj; try assumption.
    pose proof (flt_prev_rank prec emax Hprec Hmax x Hx) as [_ Hpr].
    assert (Hnx : flt_is_nan prec emax (flt_neg prec emax x) = false).
    { rewrite flt_neg_is_nan. exact Hx. }
    pose proof (flt_next_rank prec emax Hprec Hmax (flt_neg prec emax x) Hnx) as [Hnnx Hnr].
    rewrite flt_neg_rank by exact Hnnx.
    rewrite Hnr, Hpr, flt_neg_rank by exact Hx.
    lia.
Qed.

Theorem flt_next_ieee_adjacent : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_ieee_compare prec emax x y = Some Datatypes.Lt ->
  flt_le (flt_next_ieee prec emax Hprec Hmax x) y.
Proof.
  intros prec emax Hprec Hmax x y Hx Hy Hlt.
  unfold flt_next_ieee.
  destruct (flt_eqb prec emax x (flt_neg_zero prec emax)) eqn:Heq.
  - apply flt_eqb_eq in Heq; try assumption. subst x.
    apply flt_next_adjacent; try assumption.
    rewrite flt_ieee_compare_non_nan in Hlt by assumption.
    destruct y as [[] | [] | | [] m e H]; cbn [flt_total_compare flt_neg_zero flt_zero] in Hlt; try discriminate.
    + apply flt_lt_rank_iff; try assumption.
      pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
      cbn [flt_is_nan flt_pos_zero flt_zero flt_rank]. repeat split; try reflexivity; lia.
    + apply flt_lt_rank_iff; try assumption.
      pose proof (mag_rank_bounds prec emax m e Hprec Hmax H).
      cbn [flt_is_nan flt_pos_zero flt_zero flt_rank]. repeat split; try reflexivity; lia.
  - apply flt_next_adjacent; try assumption.
    rewrite flt_ieee_compare_non_nan in Hlt by assumption.
    unfold flt_lt. repeat split; try assumption.
    destruct x, y; simpl in *; try discriminate; congruence.
Qed.

Theorem flt_prev_ieee_adjacent : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_ieee_compare prec emax y x = Some Datatypes.Lt ->
  flt_le y (flt_prev_ieee prec emax Hprec Hmax x).
Proof.
  intros prec emax Hprec Hmax x y Hx Hy Hlt.
  unfold flt_prev_ieee.
  destruct (flt_eqb prec emax x (flt_pos_zero prec emax)) eqn:Heq.
  - apply flt_eqb_eq in Heq; try assumption. subst x.
    apply flt_prev_adjacent; try assumption.
    rewrite flt_ieee_compare_non_nan in Hlt by assumption.
    destruct y as [[] | [] | | [] m e H]; cbn [flt_total_compare flt_pos_zero flt_zero] in Hlt; try discriminate.
    + apply flt_lt_rank_iff; try assumption.
      pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
      cbn [flt_is_nan flt_neg_zero flt_zero flt_rank]. repeat split; try reflexivity; lia.
    + apply flt_lt_rank_iff; try assumption.
      pose proof (mag_rank_bounds prec emax m e Hprec Hmax H).
      cbn [flt_is_nan flt_neg_zero flt_zero flt_rank]. repeat split; try reflexivity; lia.
  - apply flt_prev_adjacent; try assumption.
    rewrite flt_ieee_compare_non_nan in Hlt by assumption.
    unfold flt_lt. repeat split; try assumption.
    destruct y, x; simpl in *; try discriminate; congruence.
Qed.

(** Exact discrete round-to-integral: [flt_floor], [flt_ceil], [flt_trunc], [flt_round]. *)

Lemma small_pos_Z_bounded : forall prec emax q,
  1 < prec -> prec < emax ->
  1 <= q < Z.pow 2 prec ->
  let p := Zdigits radix2 q in
  SpecFloat.bounded prec emax (Z.to_pos (q * Z.pow 2 (prec - p))) (p - prec) = true.
Proof.
  intros prec emax q Hprec Hmax [Hq1 Hq2] p.
  pose proof (Zdigits_gt_0 radix2 q ltac:(lia)) as Hp_pos.
  pose proof (zdigits2_pos_bounds q ltac:(lia)) as [Hb1 Hb2].
  fold p in Hp_pos, Hb1, Hb2.
  assert (Hp_le : p <= prec).
  { apply zdigits2_le_iff; lia. }
  pose proof (zpow2_pos (prec - p) ltac:(lia)) as Hshift_pos.
  assert (Hm_pos : 0 < q * Z.pow 2 (prec - p)) by nia.
  assert (Hm_lo : Z.pow 2 (prec - 1) <= q * Z.pow 2 (prec - p)).
  { replace (prec - 1) with ((p - 1) + (prec - p)) by lia.
    rewrite Z.pow_add_r by lia. nia. }
  assert (Hm_hi : q * Z.pow 2 (prec - p) < Z.pow 2 prec).
  { replace prec with (p + (prec - p)) at 2 by lia.
    rewrite Z.pow_add_r by lia. nia. }
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - rewrite Z2Pos.id by lia. exact Hm_hi.
  - right. rewrite Z2Pos.id by lia. exact Hm_lo.
Qed.

Definition flt_of_small_nonneg_Z (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (s : bool) (q : Z) : flt prec emax :=
  match Z_le_gt_dec 1 q with
  | right _ => flt_zero prec emax s
  | left Hq1 =>
      match Z_lt_ge_dec q (Z.pow 2 prec) with
      | right _ => flt_inf prec emax s
      | left Hq2 =>
          let p := Zdigits radix2 q in
          @B754_finite prec emax s
            (Z.to_pos (q * Z.pow 2 (prec - p))) (p - prec)
            (small_pos_Z_bounded prec emax q Hprec Hmax (conj Hq1 Hq2))
      end
  end.

Inductive int_round_mode : Type :=
| IRM_Floor | IRM_Ceil | IRM_Trunc | IRM_Round.

Definition round_int_mag (rm : int_round_mode) (s : bool) (q r d : Z) : Z :=
  match rm with
  | IRM_Trunc => q
  | IRM_Floor => if s then (if Z.eqb r 0 then q else q + 1) else q
  | IRM_Ceil => if s then q else (if Z.eqb r 0 then q else q + 1)
  | IRM_Round => if Z.leb d (2 * r) then q + 1 else q
  end.

Definition flt_round_integral (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (rm : int_round_mode) (x : flt prec emax) : flt prec emax :=
  match x with
  | B754_nan => flt_nan prec emax
  | B754_infinity s => flt_inf prec emax s
  | B754_zero s => flt_zero prec emax s
  | B754_finite s m e H =>
      if Z.leb 0 e then x
      else
        let d := Z.pow 2 (- e) in
        let q := Z.div (Z.pos m) d in
        let r := Z.modulo (Z.pos m) d in
        let q' := round_int_mag rm s q r d in
        flt_of_small_nonneg_Z prec emax Hprec Hmax s q'
  end.

Definition flt_floor (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  flt_round_integral prec emax Hprec Hmax IRM_Floor x.

Definition flt_ceil (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  flt_round_integral prec emax Hprec Hmax IRM_Ceil x.

Definition flt_trunc (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  flt_round_integral prec emax Hprec Hmax IRM_Trunc x.

Definition flt_round (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  flt_round_integral prec emax Hprec Hmax IRM_Round x.

Definition pos_fin_le_Z (m1 : positive) (e1 : Z) (m2 : positive) (e2 : Z) : Prop :=
  if Z.leb e1 e2 then
    Z.pos m1 <= Z.pos m2 * Z.pow 2 (e2 - e1)
  else
    Z.pos m1 * Z.pow 2 (e1 - e2) <= Z.pos m2.

Lemma pos_fin_compare_iff_Z : forall prec emax m1 e1 H1 m2 e2 H2,
  1 < prec -> prec < emax ->
  (flt_le (@B754_finite prec emax false m1 e1 H1) (@B754_finite prec emax false m2 e2 H2) <->
   pos_fin_le_Z m1 e1 m2 e2).
Proof.
  intros prec emax m1 e1 H1 m2 e2 H2 Hprec Hmax.
  pose proof (bounded_elim prec emax m1 e1 Hprec Hmax H1) as [[He1_lo He1_hi] [Hm1_lt Hn1]].
  pose proof (bounded_elim prec emax m2 e2 Hprec Hmax H2) as [[He2_lo He2_hi] [Hm2_lt Hn2]].
  unfold flt_le, flt_total_compare, pos_fin_le_Z. cbn [flt_is_nan].
  destruct (Z.compare_spec e1 e2) as [Heq | Hlt | Hgt].
  - subst e2. rewrite Z.leb_refl, Z.sub_diag, Z.pow_0_r, Z.mul_1_r.
    destruct (Pos.compare_spec m1 m2); intuition (try discriminate; try reflexivity; lia).
  - assert (Hleb : Z.leb e1 e2 = true) by (apply Z.leb_le; lia).
    rewrite Hleb.
    assert (Hm2_ge : Z.pow 2 (prec - 1) <= Z.pos m2) by (destruct Hn2; [lia | assumption]).
    assert (Hpow : 2 <= Z.pow 2 (e2 - e1)).
    { change 2 with (Z.pow 2 1). apply Z.pow_le_mono_r; lia. }
    pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
    pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
    unfold flt_full_mant, flt_half_mant in Hfull, Hhalf.
    split; [intros _ | intros _; repeat split; try reflexivity; discriminate].
    assert (Hmul : Z.pow 2 (prec - 1) * 2 <= Z.pos m2 * Z.pow 2 (e2 - e1))
      by (apply Z.mul_le_mono_nonneg; lia).
    lia.
  - assert (Hleb : Z.leb e1 e2 = false) by (apply Z.leb_gt; lia).
    rewrite Hleb.
    assert (Hm1_ge : Z.pow 2 (prec - 1) <= Z.pos m1) by (destruct Hn1; [lia | assumption]).
    assert (Hpow : 2 <= Z.pow 2 (e1 - e2)).
    { change 2 with (Z.pow 2 1). apply Z.pow_le_mono_r; lia. }
    pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
    pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
    unfold flt_full_mant, flt_half_mant in Hfull, Hhalf.
    split; [intros [_ [_ Hc]]; exfalso; apply Hc; reflexivity | intros Hle].
    assert (Hmul : Z.pow 2 (prec - 1) * 2 <= Z.pos m1 * Z.pow 2 (e1 - e2))
      by (apply Z.mul_le_mono_nonneg; lia).
    lia.
Qed.

Definition scaled_int_val (m : positive) (e : Z) : Z :=
  if Z.leb 0 e then Z.pos m * Z.pow 2 e else Z.div (Z.pos m) (Z.pow 2 (- e)).

Lemma flt_round_integral_is_nan : forall prec emax Hprec Hmax rm (x : flt prec emax),
  flt_is_nan prec emax (flt_round_integral prec emax Hprec Hmax rm x) =
  flt_is_nan prec emax x.
Proof.
  intros prec emax Hprec Hmax rm x.
  destruct x as [[] | [] | | s m e H]; simpl; try reflexivity.
  destruct (Z.leb 0 e); [reflexivity |].
  unfold flt_of_small_nonneg_Z.
  destruct (Z_le_gt_dec 1 _); [| reflexivity].
  destruct (Z_lt_ge_dec _ _); reflexivity.
Qed.

Lemma flt_round_integral_sign : forall prec emax Hprec Hmax rm (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_sign prec emax (flt_round_integral prec emax Hprec Hmax rm x) =
  flt_sign prec emax x.
Proof.
  intros prec emax Hprec Hmax rm x Hx.
  destruct x as [[] | [] | | s m e H]; simpl in *; try discriminate; try reflexivity.
  destruct (Z.leb 0 e); [reflexivity |].
  unfold flt_of_small_nonneg_Z.
  destruct (Z_le_gt_dec 1 _); [| reflexivity].
  destruct (Z_lt_ge_dec _ _); reflexivity.
Qed.

Lemma flt_round_integral_preserves_inf : forall prec emax Hprec Hmax rm s,
  flt_round_integral prec emax Hprec Hmax rm (flt_inf prec emax s) = flt_inf prec emax s.
Proof. intros. reflexivity. Qed.

Lemma flt_round_integral_preserves_zero : forall prec emax Hprec Hmax rm s,
  flt_round_integral prec emax Hprec Hmax rm (flt_zero prec emax s) = flt_zero prec emax s.
Proof. intros. reflexivity. Qed.

Lemma flt_round_integral_small_bound : forall prec emax rm s m e,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax m e = true ->
  e < 0 ->
  let d := Z.pow 2 (- e) in
  0 <= round_int_mag rm s (Z.div (Z.pos m) d) (Z.modulo (Z.pos m) d) d < Z.pow 2 prec.
Proof.
  intros prec emax rm s m e Hprec Hmax Hb He d.
  pose proof (bounded_elim prec emax m e Hprec Hmax Hb) as [_ [Hm_lt _]].
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_full_mant, flt_half_mant in *.
  assert (Hd : 2 <= d).
  { unfold d. change 2 with (Z.pow 2 1). apply Z.pow_le_mono_r; lia. }
  pose proof (Z.div_mod (Z.pos m) d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.pos m) d ltac:(lia)) as Hmod.
  assert (Hq : 0 <= Z.div (Z.pos m) d < Z.pow 2 (prec - 1)) by nia.
  unfold round_int_mag.
  destruct rm; repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  end; lia.
Qed.

Lemma flt_of_small_nonneg_Z_val_le : forall prec emax Hprec Hmax q1 q2,
  0 <= q1 <= q2 -> q2 < Z.pow 2 prec ->
  flt_le (flt_of_small_nonneg_Z prec emax Hprec Hmax false q1)
         (flt_of_small_nonneg_Z prec emax Hprec Hmax false q2).
Proof.
  intros prec emax Hprec Hmax q1 q2 [Hq1 Hq12] Hq2.
  unfold flt_of_small_nonneg_Z.
  destruct (Z_le_gt_dec 1 q1) as [H1 | H1];
  destruct (Z_le_gt_dec 1 q2) as [H2 | H2]; try lia.
  - destruct (Z_lt_ge_dec q1 (Z.pow 2 prec)); [| lia].
    destruct (Z_lt_ge_dec q2 (Z.pow 2 prec)); [| lia].
    apply pos_fin_compare_iff_Z; try assumption.
    unfold pos_fin_le_Z.
    set (p1 := Zdigits radix2 q1).
    set (p2 := Zdigits radix2 q2).
    pose proof (Zdigits_gt_0 radix2 q1 ltac:(lia)) as Hp1_pos.
    pose proof (Zdigits_gt_0 radix2 q2 ltac:(lia)) as Hp2_pos.
    assert (Hp1_le : p1 <= prec) by (apply zdigits2_le_iff; lia).
    assert (Hp2_le : p2 <= prec) by (apply zdigits2_le_iff; lia).
    pose proof (zpow2_pos (prec - p1) ltac:(lia)).
    pose proof (zpow2_pos (prec - p2) ltac:(lia)).
    rewrite !Z2Pos.id by nia.
    destruct (Z.leb_spec (p1 - prec) (p2 - prec)) as [Hp | Hp].
    + rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
      replace (prec - p2 + (p2 - prec - (p1 - prec))) with (prec - p1) by lia.
      nia.
    + rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
      replace (prec - p1 + (p1 - prec - (p2 - prec))) with (prec - p2) by lia.
      nia.
  - destruct (Z_lt_ge_dec q2 (Z.pow 2 prec)); [| lia].
    apply flt_le_rank_iff; try assumption.
    pose proof (mag_rank_bounds prec emax _ _ Hprec Hmax
      (small_pos_Z_bounded prec emax q2 Hprec Hmax (conj H2 l))).
    cbn [flt_is_nan flt_zero flt_rank]. repeat split; try reflexivity; lia.
  - apply flt_le_refl; try assumption; reflexivity.
Qed.

Lemma flt_of_small_nonneg_Z_le_large : forall prec emax Hprec Hmax q m e H,
  0 <= q < Z.pow 2 prec ->
  0 <= e ->
  q <= Z.pos m * Z.pow 2 e ->
  flt_le (flt_of_small_nonneg_Z prec emax Hprec Hmax false q)
         (@B754_finite prec emax false m e H).
Proof.
  intros prec emax Hprec Hmax q m e H [Hq0 Hq_hi] He Hle.
  unfold flt_of_small_nonneg_Z.
  destruct (Z_le_gt_dec 1 q) as [Hq1 | Hq1].
  - destruct (Z_lt_ge_dec q (Z.pow 2 prec)); [| lia].
    apply pos_fin_compare_iff_Z; try assumption.
    unfold pos_fin_le_Z.
    set (p := Zdigits radix2 q).
    pose proof (Zdigits_gt_0 radix2 q ltac:(lia)) as Hp_pos.
    assert (Hp_le : p <= prec) by (apply zdigits2_le_iff; lia).
    pose proof (zpow2_pos (prec - p) ltac:(lia)).
    rewrite Z2Pos.id by nia.
    assert (Hleb : Z.leb (p - prec) e = true) by (apply Z.leb_le; lia).
    rewrite Hleb.
    replace (e - (p - prec)) with (e + (prec - p)) by lia.
    rewrite Z.pow_add_r by lia. nia.
  - apply flt_le_rank_iff; try assumption.
    pose proof (mag_rank_bounds prec emax m e Hprec Hmax H).
    cbn [flt_is_nan flt_zero flt_rank]. repeat split; try reflexivity; lia.
Qed.

Lemma round_int_mag_pos_mono : forall rm s m1 e1 m2 e2,
  e1 < 0 -> e2 < 0 ->
  pos_fin_le_Z m1 e1 m2 e2 ->
  round_int_mag rm s (Z.div (Z.pos m1) (Z.pow 2 (- e1)))
                     (Z.modulo (Z.pos m1) (Z.pow 2 (- e1))) (Z.pow 2 (- e1))
  <=
  round_int_mag rm s (Z.div (Z.pos m2) (Z.pow 2 (- e2)))
                     (Z.modulo (Z.pos m2) (Z.pow 2 (- e2))) (Z.pow 2 (- e2)).
Proof.
  intros rm s m1 e1 m2 e2 He1 He2 Hle.
  set (d1 := Z.pow 2 (- e1)).
  set (d2 := Z.pow 2 (- e2)).
  assert (Hd1 : 2 <= d1) by (unfold d1; change 2 with (Z.pow 2 1); apply Z.pow_le_mono_r; lia).
  assert (Hd2 : 2 <= d2) by (unfold d2; change 2 with (Z.pow 2 1); apply Z.pow_le_mono_r; lia).
  assert (Hcross : Z.pos m1 * d2 <= Z.pos m2 * d1).
  { unfold pos_fin_le_Z in Hle.
    destruct (Z.leb_spec e1 e2) as [H12 | H12].
    - assert (Hd1_eq : d1 = d2 * Z.pow 2 (e2 - e1)).
      { unfold d1, d2. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      nia.
    - assert (Hd2_eq : d2 = d1 * Z.pow 2 (e1 - e2)).
      { unfold d1, d2. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      nia. }
  pose proof (Z.div_mod (Z.pos m1) d1 ltac:(lia)) as Hdm1.
  pose proof (Z.mod_pos_bound (Z.pos m1) d1 ltac:(lia)) as Hr1.
  pose proof (Z.div_mod (Z.pos m2) d2 ltac:(lia)) as Hdm2.
  pose proof (Z.mod_pos_bound (Z.pos m2) d2 ltac:(lia)) as Hr2.
  set (q1 := Z.div (Z.pos m1) d1) in *.
  set (r1 := Z.modulo (Z.pos m1) d1) in *.
  set (q2 := Z.div (Z.pos m2) d2) in *.
  set (r2 := Z.modulo (Z.pos m2) d2) in *.
  assert (Hq12 : q1 <= q2).
  { assert (Hmul : d1 * d2 * (q1 - q2) <= r2 * d1 - r1 * d2) by nia.
    assert (Hbound : r2 * d1 - r1 * d2 < d1 * d2) by nia.
    assert (Hd12 : 0 < d1 * d2) by nia.
    nia. }
  assert (Hq_eq_r : q1 = q2 -> r1 * d2 <= r2 * d1) by (intros Heq; subst q2; nia).
  unfold round_int_mag. fold d1 d2. fold q1 r1 q2 r2.
  destruct rm.
  - destruct s; [| exact Hq12].
    destruct (Z.eqb_spec r1 0); destruct (Z.eqb_spec r2 0); try lia;
      (destruct (Z.eq_dec q1 q2) as [Heq |]; [specialize (Hq_eq_r Heq); nia | lia]).
  - destruct s; [exact Hq12 |].
    destruct (Z.eqb_spec r1 0); destruct (Z.eqb_spec r2 0); try lia;
      (destruct (Z.eq_dec q1 q2) as [Heq |]; [specialize (Hq_eq_r Heq); nia | lia]).
  - exact Hq12.
  - destruct (Z.leb_spec d1 (2 * r1)); destruct (Z.leb_spec d2 (2 * r2)); try lia;
      (destruct (Z.eq_dec q1 q2) as [Heq |]; [specialize (Hq_eq_r Heq); nia | lia]).
Qed.

Lemma flt_round_integral_neg_sym : forall prec emax Hprec Hmax rm (x : flt prec emax),
  let rm' := match rm with
             | IRM_Floor => IRM_Ceil
             | IRM_Ceil => IRM_Floor
             | IRM_Trunc => IRM_Trunc
             | IRM_Round => IRM_Round
             end in
  flt_round_integral prec emax Hprec Hmax rm (flt_neg prec emax x) =
  flt_neg prec emax (flt_round_integral prec emax Hprec Hmax rm' x).
Proof.
  intros prec emax Hprec Hmax rm x rm'.
  destruct x as [s | s | | s m e H]; simpl; try reflexivity.
  destruct (Z.leb 0 e); [reflexivity |].
  assert (Hmag : round_int_mag rm (negb s) (Z.pos m / 2 ^ (- e)) (Z.pos m mod 2 ^ (- e)) (2 ^ (- e)) =
                 round_int_mag rm' s (Z.pos m / 2 ^ (- e)) (Z.pos m mod 2 ^ (- e)) (2 ^ (- e))).
  { unfold rm', round_int_mag. destruct rm, s; reflexivity. }
  rewrite Hmag.
  unfold flt_of_small_nonneg_Z.
  destruct (Z_le_gt_dec 1 _); [| reflexivity].
  destruct (Z_lt_ge_dec _ _); reflexivity.
Qed.

Lemma flt_round_integral_pos_mono : forall prec emax Hprec Hmax rm (x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) x ->
  flt_le x y ->
  flt_le (flt_round_integral prec emax Hprec Hmax rm x)
         (flt_round_integral prec emax Hprec Hmax rm y).
Proof.
  intros prec emax Hprec Hmax rm x y Hpx Hxy.
  assert (Hy_pos : flt_le (flt_pos_zero prec emax) y)
    by (eapply flt_le_trans; eassumption).
  destruct Hpx as [_ [Hx Hpx_cmp]]. destruct Hy_pos as [_ [Hy Hy_cmp]].
  assert (Hsx : flt_sign prec emax x = false).
  { apply flt_sign_ge_pos_zero; try assumption.
    unfold flt_le. repeat split; assumption. }
  assert (Hsy : flt_sign prec emax y = false).
  { apply flt_sign_ge_pos_zero; try assumption.
    unfold flt_le. repeat split; assumption. }
  destruct x as [[] | [] | | [] m1 e1 H1]; cbn [flt_is_nan flt_sign Bsign] in Hx, Hsx; try discriminate.
  - change (flt_round_integral prec emax Hprec Hmax rm (B754_zero false)) with (flt_pos_zero prec emax).
    assert (Hry : flt_is_nan prec emax (flt_round_integral prec emax Hprec Hmax rm y) = false).
    { rewrite flt_round_integral_is_nan. exact Hy. }
    apply flt_sign_ge_pos_zero; try assumption.
    rewrite flt_round_integral_sign by exact Hy. exact Hsy.
  - assert (Hy_inf : y = flt_pos_inf prec emax).
    { apply flt_le_antisym; try assumption.
      apply flt_le_pos_inf; assumption. }
    subst y. apply flt_le_refl; try assumption; reflexivity.
  - destruct y as [[] | [] | | [] m2 e2 H2]; cbn [flt_is_nan flt_sign Bsign] in Hy, Hsy; try discriminate.
    + exfalso. apply flt_le_rank_iff in Hxy; try assumption.
      pose proof (mag_rank_bounds prec emax m1 e1 Hprec Hmax H1).
      cbn [flt_rank] in Hxy. lia.
    + change (flt_round_integral prec emax Hprec Hmax rm (B754_infinity false)) with (flt_pos_inf prec emax).
      apply flt_le_pos_inf; try assumption.
      rewrite flt_round_integral_is_nan. reflexivity.
    + apply pos_fin_compare_iff_Z in Hxy; try assumption.
      cbn [flt_round_integral].
      destruct (Z.leb_spec 0 e1) as [He1 | He1];
      destruct (Z.leb_spec 0 e2) as [He2 | He2].
      * apply pos_fin_compare_iff_Z; assumption.
      * exfalso.
        pose proof (pos_fin_compare_iff_Z prec emax m1 e1 H1 m2 e2 H2 Hprec Hmax) as [_ Hback].
        specialize (Hback Hxy).
        apply flt_le_rank_iff in Hback; try assumption.
        cbn [flt_rank] in Hback.
        pose proof (mag_rank_compare prec emax m1 e1 m2 e2 Hprec Hmax H1 H2) as Hmc.
        assert (Hgt : Z.compare e1 e2 = Datatypes.Gt) by (apply Z.compare_gt_iff; lia).
        rewrite Hgt in Hmc. symmetry in Hmc. apply Z.compare_gt_iff in Hmc. lia.
      * pose proof (flt_round_integral_small_bound prec emax rm false m1 e1 Hprec Hmax H1 ltac:(lia)) as Hq1.
        apply flt_of_small_nonneg_Z_le_large; try assumption.
        unfold pos_fin_le_Z in Hxy.
        assert (Hleb : Z.leb e1 e2 = true) by (apply Z.leb_le; lia).
        rewrite Hleb in Hxy.
        set (d1 := Z.pow 2 (- e1)) in *.
        assert (Hd1 : 2 <= d1) by (unfold d1; change 2 with (Z.pow 2 1); apply Z.pow_le_mono_r; lia).
        pose proof (Z.div_mod (Z.pos m1) d1 ltac:(lia)) as Hdm1.
        pose proof (Z.mod_pos_bound (Z.pos m1) d1 ltac:(lia)) as Hr1.
        assert (Hpow_eq : Z.pow 2 (e2 - e1) = Z.pow 2 e2 * d1).
        { unfold d1. rewrite <- Z.pow_add_r by lia. reflexivity. }
        rewrite Hpow_eq in Hxy.
        unfold round_int_mag. fold d1.
        destruct rm; try nia;
          [destruct (Z.eqb_spec (Z.pos m1 mod d1) 0); nia
          | destruct (Z.leb_spec d1 (2 * (Z.pos m1 mod d1))); nia].
      * pose proof (flt_round_integral_small_bound prec emax rm false m1 e1 Hprec Hmax H1 ltac:(lia)) as Hq1.
        pose proof (flt_round_integral_small_bound prec emax rm false m2 e2 Hprec Hmax H2 ltac:(lia)) as Hq2.
        pose proof (round_int_mag_pos_mono rm false m1 e1 m2 e2 ltac:(lia) ltac:(lia) Hxy) as Hmono.
        cbv zeta in Hq1, Hq2.
        apply flt_of_small_nonneg_Z_val_le; lia.
Qed.

Theorem flt_round_integral_mono : forall prec emax Hprec Hmax rm (x y : flt prec emax),
  flt_le x y ->
  flt_le (flt_round_integral prec emax Hprec Hmax rm x)
         (flt_round_integral prec emax Hprec Hmax rm y).
Proof.
  intros prec emax Hprec Hmax rm x y Hxy.
  destruct Hxy as [Hx [Hy Hcmp]].
  assert (Hle_xy : flt_le x y) by (repeat split; assumption).
  destruct (flt_sign prec emax x) eqn:Hsx; destruct (flt_sign prec emax y) eqn:Hsy.
  - set (rm' := match rm with
                | IRM_Floor => IRM_Ceil
                | IRM_Ceil => IRM_Floor
                | IRM_Trunc => IRM_Trunc
                | IRM_Round => IRM_Round
                end).
    assert (Hny_pos : flt_le (flt_pos_zero prec emax) (flt_neg prec emax y)).
    { apply flt_sign_ge_pos_zero; try assumption.
      - rewrite flt_neg_is_nan. exact Hy.
      - destruct y; simpl in *; try discriminate; rewrite Hsy; reflexivity. }
    assert (Hnxy : flt_le (flt_neg prec emax y) (flt_neg prec emax x))
      by (apply flt_neg_antitone; assumption).
    pose proof (flt_round_integral_pos_mono prec emax Hprec Hmax rm' _ _ Hny_pos Hnxy) as Hm.
    apply flt_neg_antitone in Hm; try assumption.
    assert (Hrew : forall z,
      flt_neg prec emax (flt_round_integral prec emax Hprec Hmax rm' (flt_neg prec emax z)) =
      flt_round_integral prec emax Hprec Hmax rm z).
    { intro z.
      pose proof (flt_round_integral_neg_sym prec emax Hprec Hmax rm' z) as Hsym.
      replace (match rm' with
               | IRM_Floor => IRM_Ceil
               | IRM_Ceil => IRM_Floor
               | IRM_Trunc => IRM_Trunc
               | IRM_Round => IRM_Round
               end) with rm in Hsym by (unfold rm'; destruct rm; reflexivity).
      rewrite Hsym, flt_neg_invol. reflexivity. }
    rewrite !Hrew in Hm. exact Hm.
  - eapply flt_le_trans; [exact Hprec | exact Hmax | |].
    + apply flt_sign_le_neg_zero; try assumption.
      * rewrite flt_round_integral_is_nan. exact Hx.
      * rewrite flt_round_integral_sign by exact Hx. exact Hsx.
    + eapply flt_le_trans; [exact Hprec | exact Hmax |
        apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption] |].
      apply flt_sign_ge_pos_zero; try assumption.
      * rewrite flt_round_integral_is_nan. exact Hy.
      * rewrite flt_round_integral_sign by exact Hy. exact Hsy.
  - exfalso.
    apply flt_sign_ge_pos_zero in Hsx; try assumption.
    apply flt_sign_le_neg_zero in Hsy; try assumption.
    pose proof (flt_le_trans prec emax _ _ _ Hprec Hmax Hsx Hle_xy) as H1.
    pose proof (flt_le_trans prec emax _ _ _ Hprec Hmax H1 Hsy) as H2.
    apply flt_le_rank_iff in H2; try assumption.
    destruct H2 as [_ [_ H2]]. vm_compute in H2. apply H2; reflexivity.
  - apply flt_round_integral_pos_mono; try assumption.
    apply flt_sign_ge_pos_zero; assumption.
Qed.

Theorem flt_floor_mono : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_le x y -> flt_le (flt_floor prec emax Hprec Hmax x) (flt_floor prec emax Hprec Hmax y).
Proof. intros. apply flt_round_integral_mono; assumption. Qed.

Theorem flt_ceil_mono : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_le x y -> flt_le (flt_ceil prec emax Hprec Hmax x) (flt_ceil prec emax Hprec Hmax y).
Proof. intros. apply flt_round_integral_mono; assumption. Qed.

Theorem flt_trunc_mono : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_le x y -> flt_le (flt_trunc prec emax Hprec Hmax x) (flt_trunc prec emax Hprec Hmax y).
Proof. intros. apply flt_round_integral_mono; assumption. Qed.

Theorem flt_round_mono : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_le x y -> flt_le (flt_round prec emax Hprec Hmax x) (flt_round prec emax Hprec Hmax y).
Proof. intros. apply flt_round_integral_mono; assumption. Qed.

(** Exact truncation toward zero to [option Z]. *)

Definition flt_trunc_to_Z (prec emax : Z) (x : flt prec emax) : option Z :=
  match x with
  | B754_nan => None
  | B754_infinity _ => None
  | B754_zero _ => Some 0
  | B754_finite s m e _ =>
      let mag := if Z.leb 0 e then Z.shiftl (Z.pos m) e else Z.shiftr (Z.pos m) (- e) in
      Some (if s then - mag else mag)
  end.

Lemma flt_trunc_to_Z_finite_iff : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true <-> exists z, flt_trunc_to_Z prec emax x = Some z.
Proof.
  intros prec emax x.
  destruct x; simpl; split; intro H;
    try discriminate; try (destruct H; discriminate); try reflexivity; eexists; reflexivity.
Qed.

Lemma flt_trunc_to_Z_mag_eq : forall m e,
  (if Z.leb 0 e then Z.shiftl (Z.pos m) e else Z.shiftr (Z.pos m) (- e)) =
  scaled_int_val m e.
Proof.
  intros m e. unfold scaled_int_val.
  destruct (Z.leb_spec 0 e).
  - rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
  - rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Theorem flt_trunc_to_Z_mono : forall prec emax (x y : flt prec emax) zx zy,
  1 < prec -> prec < emax ->
  flt_le x y ->
  flt_trunc_to_Z prec emax x = Some zx ->
  flt_trunc_to_Z prec emax y = Some zy ->
  zx <= zy.
Proof.
  intros prec emax x y zx zy Hprec Hmax Hxy Htx Hty.
  assert (Hpos_mono : forall m1 e1 H1 m2 e2 H2,
    flt_le (@B754_finite prec emax false m1 e1 H1) (@B754_finite prec emax false m2 e2 H2) ->
    scaled_int_val m1 e1 <= scaled_int_val m2 e2).
  { intros m1 e1 H1 m2 e2 H2 Hle.
    apply pos_fin_compare_iff_Z in Hle; try assumption.
    unfold scaled_int_val, pos_fin_le_Z in *.
    destruct (Z.leb_spec 0 e1) as [He1 | He1];
    destruct (Z.leb_spec 0 e2) as [He2 | He2].
    - destruct (Z.leb_spec e1 e2).
      + pose proof (zpow2_pos e1 ltac:(lia)).
        replace (Z.pow 2 e2) with (Z.pow 2 (e2 - e1) * Z.pow 2 e1)
          by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        nia.
      + pose proof (zpow2_pos e2 ltac:(lia)).
        replace (Z.pow 2 e1) with (Z.pow 2 (e1 - e2) * Z.pow 2 e2)
          by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        nia.
    - assert (Hleb : Z.leb e1 e2 = false) by (apply Z.leb_gt; lia).
      rewrite Hleb in Hle.
      assert (Hd : 0 < Z.pow 2 (- e2)) by (apply zpow2_pos; lia).
      pose proof (Z.div_mod (Z.pos m2) (Z.pow 2 (- e2)) ltac:(lia)).
      pose proof (Z.mod_pos_bound (Z.pos m2) (Z.pow 2 (- e2)) Hd).
      replace (Z.pow 2 (e1 - e2)) with (Z.pow 2 e1 * Z.pow 2 (- e2)) in Hle
        by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
      nia.
    - assert (Hleb : Z.leb e1 e2 = true) by (apply Z.leb_le; lia).
      rewrite Hleb in Hle.
      assert (Hd : 0 < Z.pow 2 (- e1)) by (apply zpow2_pos; lia).
      pose proof (Z.div_mod (Z.pos m1) (Z.pow 2 (- e1)) ltac:(lia)).
      pose proof (Z.mod_pos_bound (Z.pos m1) (Z.pow 2 (- e1)) Hd).
      replace (Z.pow 2 (e2 - e1)) with (Z.pow 2 e2 * Z.pow 2 (- e1)) in Hle
        by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
      nia.
    - pose proof (round_int_mag_pos_mono IRM_Trunc false m1 e1 m2 e2 ltac:(lia) ltac:(lia) Hle).
      exact H. }
  assert (Hnn : forall m e, 0 <= scaled_int_val m e).
  { intros m e. unfold scaled_int_val.
    destruct (Z.leb_spec 0 e).
    - pose proof (zpow2_pos e ltac:(lia)). nia.
    - apply Z.div_pos; [lia | apply zpow2_pos; lia]. }
  destruct x as [[] | [] | | [] m1 e1 H1], y as [[] | [] | | [] m2 e2 H2];
    cbn [flt_trunc_to_Z] in Htx, Hty; try discriminate;
    inversion Htx; subst zx; inversion Hty; subst zy;
    rewrite ?flt_trunc_to_Z_mag_eq;
    try lia;
    try (pose proof (Hnn m1 e1); lia);
    try (pose proof (Hnn m2 e2); lia);
    try (exfalso; apply flt_le_rank_iff in Hxy; try assumption;
         cbn [flt_rank] in Hxy;
         try (pose proof (mag_rank_bounds prec emax m1 e1 Hprec Hmax H1));
         try (pose proof (mag_rank_bounds prec emax m2 e2 Hprec Hmax H2));
         lia).
  - apply flt_neg_antitone in Hxy; try assumption. cbn [flt_neg Bopp negb] in Hxy.
    pose proof (Hpos_mono m2 e2 H2 m1 e1 H1 Hxy). lia.
  - pose proof (Hnn m1 e1). pose proof (Hnn m2 e2). lia.
  - apply Hpos_mono with (H1 := H1) (H2 := H2). exact Hxy.
Qed.

(** ========================================================================= *)
(** Part 2: Flocq arithmetic/conversion wrappers and monotonicity in [flt_le] *)
(** ========================================================================= *)

Definition flt_add (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : mode) (x y : flt prec emax) : flt prec emax :=
  @Bplus prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m x y.

Definition flt_sub (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : mode) (x y : flt prec emax) : flt prec emax :=
  @Bminus prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m x y.

Definition flt_mul (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : mode) (x y : flt prec emax) : flt prec emax :=
  @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m x y.

Definition flt_div (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : mode) (x y : flt prec emax) : flt prec emax :=
  @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m x y.

Definition flt_sqrt (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : mode) (x : flt prec emax) : flt prec emax :=
  @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m x.

Definition flt_conv (p1 e1 p2 e2 : Z) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (m : mode) (x : flt p1 e1) : flt p2 e2 :=
  match x with
  | B754_nan => @B754_nan p2 e2
  | B754_infinity s => @B754_infinity p2 e2 s
  | B754_zero s => @B754_zero p2 e2 s
  | B754_finite s mant exp _ =>
      binary_normalize p2 e2 (prec_gt_0_of_gt_1 p2 Hprec2) (prec_lt_emax_of_lt p2 e2 Hmax2)
        m (Zaux.cond_Zopp s (Z.pos mant)) exp s
  end.

Definition flt_of_Z (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : mode) (z : Z) : flt prec emax :=
  binary_normalize prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
    m z 0 false.

(** Compatibility between [flt_le] / [flt_lt] and Flocq's [B2R] / [Bcompare]. *)

Lemma flt_le_B2R : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax y = true ->
  flt_le x y -> (B2R x <= B2R y)%R.
Proof.
  intros prec emax x y Hprec Hmax Hfx Hfy Hle.
  pose proof (Bcompare_correct prec emax x y Hfx Hfy) as Hbc.
  pose proof (flt_le_implies_ieee_le prec emax x y Hprec Hmax Hle) as [Hlt | Heq];
    unfold flt_ieee_compare in *; rewrite Hbc in *.
  - injection Hlt as Hlt. apply Rcompare_Lt_inv in Hlt. lra.
  - injection Heq as Heq. apply Rcompare_Eq_inv in Heq. lra.
Qed.

Lemma B2R_lt_flt_lt : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax y = true ->
  (B2R x < B2R y)%R -> flt_lt x y.
Proof.
  intros prec emax x y Hprec Hmax Hfx Hfy Hlt.
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  assert (Hny : flt_is_nan prec emax y = false) by (apply flt_is_finite_spec in Hfy; tauto).
  pose proof (Bcompare_correct prec emax x y Hfx Hfy) as Hbc.
  rewrite Rcompare_Lt in Hbc by exact Hlt.
  pose proof (flt_ieee_compare_non_nan prec emax x y Hnx Hny) as Hie.
  unfold flt_ieee_compare in Hie. rewrite Hbc in Hie.
  unfold flt_lt. repeat split; try assumption.
  destruct x, y; simpl in *; try discriminate; try congruence.
Qed.

Lemma B2R_le_flt_le : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax y = true ->
  (B2R x <= B2R y)%R ->
  (B2R x = 0%R -> flt_sign prec emax x = false -> flt_sign prec emax y = false) ->
  flt_le x y.
Proof.
  intros prec emax x y Hprec Hmax Hfx Hfy Hle Hzero.
  destruct (Rle_lt_or_eq_dec _ _ Hle) as [Hlt | Heq].
  - apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply B2R_lt_flt_lt; assumption].
  - assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
    assert (Hny : flt_is_nan prec emax y = false) by (apply flt_is_finite_spec in Hfy; tauto).
    pose proof (Bcompare_correct prec emax x y Hfx Hfy) as Hbc.
    rewrite Heq, Rcompare_Eq in Hbc by reflexivity.
    pose proof (flt_ieee_compare_non_nan prec emax x y Hnx Hny) as Hie.
    unfold flt_ieee_compare in Hie. rewrite Hbc in Hie.
    destruct x as [[] | | | [] mx ex Hx], y as [[] | | | [] my ey Hy];
      cbn [flt_is_finite is_finite flt_is_nan flt_sign Bsign flt_total_compare B2R] in *;
      try discriminate;
      try (apply flt_le_refl; try assumption; reflexivity).
    + apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption].
    + exfalso. specialize (Hzero eq_refl eq_refl). discriminate.
    + unfold flt_le, flt_total_compare. repeat split; try reflexivity.
      injection Hie as Hc. rewrite <- Hc. discriminate.
    + unfold flt_le, flt_total_compare. repeat split; try reflexivity.
      injection Hie as Hc. rewrite <- Hc. discriminate.
Qed.

Lemma flt_sub_eq_add_neg : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_sub prec emax Hprec Hmax m x y =
  flt_add prec emax Hprec Hmax m x (flt_neg prec emax y).
Proof.
  intros prec emax Hprec Hmax m x y.
  unfold flt_sub, flt_add, flt_neg, Bminus.
  destruct x, y; reflexivity.
Qed.

Lemma binary_overflow_eq : forall prec emax Hprec Hmax m s (x : flt prec emax),
  B2SF x = binary_overflow prec emax m s ->
  x = if overflow_to_inf m s then flt_inf prec emax s
      else if s then flt_min_fin prec emax Hprec Hmax
      else flt_max_fin prec emax Hprec Hmax.
Proof.
  intros prec emax Hprec Hmax m s x Hsf.
  apply B2SF_inj. rewrite Hsf.
  unfold binary_overflow.
  destruct (overflow_to_inf m s); [reflexivity |].
  destruct s; reflexivity.
Qed.

Lemma valid_exp_fexp : forall prec emax,
  1 < prec -> prec < emax ->
  Valid_exp (SpecFloat.fexp prec emax).
Proof.
  intros prec emax Hprec Hmax.
  apply FLT.FLT_exp_valid. unfold FLX.Prec_gt_0. lia.
Qed.

Lemma B2R_sign_pos : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  (0 < B2R x)%R -> flt_sign prec emax x = false.
Proof.
  intros prec emax x Hfx Hpos.
  destruct x as [[] | | | [] m e H]; simpl in *; try discriminate; try lra.
  pose proof (F2R_lt_0 radix2 (Float radix2 (Z.neg m) e) ltac:(simpl; lia)). lra.
Qed.

Lemma B2R_sign_neg : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  (B2R x < 0)%R -> flt_sign prec emax x = true.
Proof.
  intros prec emax x Hfx Hneg.
  destruct x as [[] | | | [] m e H]; simpl in *; try discriminate; try lra.
  pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos m) e) ltac:(simpl; lia)). lra.
Qed.

Lemma B2R_zero_iff : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  (B2R x = 0%R <-> x = flt_neg_zero prec emax \/ x = flt_pos_zero prec emax).
Proof.
  intros prec emax x Hfx.
  destruct x as [[] | | | [] m e H]; simpl in *; try discriminate; split; intro H0;
    try (left; reflexivity); try (right; reflexivity); try reflexivity;
    try (destruct H0; discriminate).
  - pose proof (F2R_lt_0 radix2 (Float radix2 (Z.neg m) e) ltac:(simpl; lia)). lra.
  - pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos m) e) ltac:(simpl; lia)). lra.
Qed.

Definition is_flocq_rounded (prec emax : Z) (m : mode) (r : R) (s_zero : bool)
  (x : flt prec emax) : Prop :=
  let rnd := round radix2 (SpecFloat.fexp prec emax) (round_mode m) r in
  if Rlt_bool (Rabs rnd) (bpow radix2 emax) then
    B2R x = rnd /\ flt_is_finite prec emax x = true /\
    (rnd = 0%R -> flt_sign prec emax x = s_zero)
  else
    B2SF x = binary_overflow prec emax m (Rlt_bool r 0).

Lemma flocq_round_result_le : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax)
  m r1 r2 sz1 sz2 (x1 x2 : flt prec emax),
  is_flocq_rounded prec emax m r1 sz1 x1 ->
  is_flocq_rounded prec emax m r2 sz2 x2 ->
  (r1 <= r2)%R ->
  (round radix2 (SpecFloat.fexp prec emax) (round_mode m) r1 = 0%R ->
   round radix2 (SpecFloat.fexp prec emax) (round_mode m) r2 = 0%R ->
   sz1 = false -> sz2 = false) ->
  flt_le x1 x2.
Proof.
  intros prec emax Hprec Hmax m r1 r2 sz1 sz2 x1 x2 H1 H2 Hr12 Hsz.
  unfold is_flocq_rounded in H1, H2.
  set (rnd1 := round radix2 (SpecFloat.fexp prec emax) (round_mode m) r1) in *.
  set (rnd2 := round radix2 (SpecFloat.fexp prec emax) (round_mode m) r2) in *.
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m) as Hvr.
  assert (Hrnd12 : (rnd1 <= rnd2)%R) by (apply round_le; assumption).
  assert (Hrnd0 : round radix2 (SpecFloat.fexp prec emax) (round_mode m) 0 = 0%R)
    by (apply round_0; exact Hvr).
  destruct (Rlt_bool_spec (Rabs rnd1) (bpow radix2 emax)) as [Hb1 | Hb1];
  destruct (Rlt_bool_spec (Rabs rnd2) (bpow radix2 emax)) as [Hb2 | Hb2].
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    apply B2R_le_flt_le; try assumption; [lra |].
    intros Hz1 Hsign1.
    assert (Hrnd1_0 : rnd1 = 0%R) by lra.
    destruct (Rle_lt_or_eq_dec _ _ Hrnd12) as [Hlt | Heq].
    + apply B2R_sign_pos; [exact Hf2 | lra].
    + assert (Hrnd2_0 : rnd2 = 0%R) by lra.
      rewrite Hs1 in Hsign1 by exact Hrnd1_0.
      rewrite Hs2 by exact Hrnd2_0.
      apply Hsz; assumption.
  - destruct H1 as [Hr1 [Hf1 _]].
    assert (Hr2_pos : (0 <= r2)%R).
    { destruct (Rle_lt_dec 0 r2) as [Hge | Hlt]; [exact Hge |].
      assert (Hrnd2_le0 : (rnd2 <= 0)%R).
      { rewrite <- Hrnd0. apply round_le; try assumption; lra. }
      unfold Rabs in Hb1, Hb2.
      destruct (Rcase_abs rnd1), (Rcase_abs rnd2); lra. }
    rewrite Rlt_bool_false in H2 by exact Hr2_pos.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    subst x2.
    destruct (overflow_to_inf m false).
    + apply flt_le_pos_inf; try assumption. apply flt_is_finite_spec in Hf1; tauto.
    + apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hf1; tauto.
  - destruct H2 as [Hr2 [Hf2 _]].
    assert (Hr1_neg : (r1 < 0)%R).
    { destruct (Rlt_le_dec r1 0) as [Hlt | Hge]; [exact Hlt |].
      assert (Hrnd1_ge0 : (0 <= rnd1)%R).
      { rewrite <- Hrnd0. apply round_le; try assumption; lra. }
      unfold Rabs in Hb1, Hb2.
      destruct (Rcase_abs rnd1), (Rcase_abs rnd2); lra. }
    rewrite Rlt_bool_true in H1 by exact Hr1_neg.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    subst x1.
    destruct (overflow_to_inf m true).
    + apply flt_neg_inf_le; try assumption. apply flt_is_finite_spec in Hf2; tauto.
    + apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hf2; tauto.
  - destruct (Rlt_bool_spec r1 0) as [Hr1n | Hr1p];
    destruct (Rlt_bool_spec r2 0) as [Hr2n | Hr2p].
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
      apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
      subst x1 x2. apply flt_le_refl; try assumption.
      destruct (overflow_to_inf m true); reflexivity.
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
      apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
      subst x1 x2.
      eapply flt_le_trans; [exact Hprec | exact Hmax | |].
      * apply flt_sign_le_neg_zero; try assumption;
          destruct (overflow_to_inf m true); reflexivity.
      * eapply flt_le_trans; [exact Hprec | exact Hmax |
          apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption] |].
        apply flt_sign_ge_pos_zero; try assumption;
          destruct (overflow_to_inf m false); reflexivity.
    + lra.
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
      apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
      subst x1 x2. apply flt_le_refl; try assumption.
      destruct (overflow_to_inf m false); reflexivity.
Qed.

Lemma Bplus_is_flocq_rounded : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax y = true ->
  let sz := match Rcompare (B2R x + B2R y) 0 with
            | Datatypes.Eq => match m with mode_DN => (flt_sign prec emax x || flt_sign prec emax y)%bool
                              | _ => (flt_sign prec emax x && flt_sign prec emax y)%bool end
            | Datatypes.Lt => true
            | Datatypes.Gt => false
            end in
  is_flocq_rounded prec emax m (B2R x + B2R y)%R sz (flt_add prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m x y Hfx Hfy sz.
  unfold is_flocq_rounded, flt_add.
  pose proof (Bplus_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m x y Hfx Hfy) as Hc.
  destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (B2R x + B2R y)))
                          (bpow radix2 emax)) as [Hb | Hb].
  - destruct Hc as [Hr [Hf Hs]].
    repeat split; try assumption. intros _. exact Hs.
  - destruct Hc as [Hsf Hseq].
    rewrite Hsf. f_equal.
    destruct (Rlt_bool_spec (B2R x + B2R y) 0) as [Hneg | Hpos].
    + destruct (Bsign x) eqn:Hsx; [reflexivity |].
      assert (Hsy : Bsign y = false) by congruence.
      exfalso.
      assert (Hxge : (0 <= B2R x)%R).
      { destruct (Rle_lt_dec 0 (B2R x)); [assumption |].
        pose proof (B2R_sign_neg prec emax x Hfx r). unfold flt_sign in *. congruence. }
      assert (Hyge : (0 <= B2R y)%R).
      { destruct (Rle_lt_dec 0 (B2R y)); [assumption |].
        pose proof (B2R_sign_neg prec emax y Hfy r). unfold flt_sign in *. congruence. }
      lra.
    + destruct (Bsign x) eqn:Hsx; [| reflexivity].
      assert (Hsy : Bsign y = true) by congruence.
      exfalso.
      assert (Hxle : (B2R x <= 0)%R).
      { destruct (Rle_lt_dec (B2R x) 0); [assumption |].
        pose proof (B2R_sign_pos prec emax x Hfx r). unfold flt_sign in *. congruence. }
      assert (Hyle : (B2R y <= 0)%R).
      { destruct (Rle_lt_dec (B2R y) 0); [assumption |].
        pose proof (B2R_sign_pos prec emax y Hfy r). unfold flt_sign in *. congruence. }
      assert (Hsum0 : (B2R x + B2R y = 0)%R) by lra.
      rewrite Hsum0, round_0 in Hb by apply valid_rnd_round_mode.
      rewrite Rabs_R0 in Hb. pose proof (bpow_gt_0 radix2 emax). lra.
Qed.

Theorem flt_add_mono : forall prec emax Hprec Hmax m (x1 x2 y1 y2 : flt prec emax),
  flt_le x1 x2 -> flt_le y1 y2 ->
  flt_is_nan prec emax (flt_add prec emax Hprec Hmax m x1 y1) = false ->
  flt_is_nan prec emax (flt_add prec emax Hprec Hmax m x2 y2) = false ->
  flt_le (flt_add prec emax Hprec Hmax m x1 y1) (flt_add prec emax Hprec Hmax m x2 y2).
Proof.
  intros prec emax Hprec Hmax m x1 x2 y1 y2 Hx Hy Hn1 Hn2.
  destruct (flt_is_finite prec emax x1) eqn:Hfx1;
  destruct (flt_is_finite prec emax y1) eqn:Hfy1;
  destruct (flt_is_finite prec emax x2) eqn:Hfx2;
  destruct (flt_is_finite prec emax y2) eqn:Hfy2.
  { (* all four finite *)
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m x1 y1 Hfx1 Hfy1) as Hr1.
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m x2 y2 Hfx2 Hfy2) as Hr2.
    pose proof (flt_le_B2R prec emax x1 x2 Hprec Hmax Hfx1 Hfx2 Hx) as Hrx.
    pose proof (flt_le_B2R prec emax y1 y2 Hprec Hmax Hfy1 Hfy2 Hy) as Hry.
    eapply flocq_round_result_le; [exact Hprec | exact Hmax | exact Hr1 | exact Hr2 | lra |].
    intros Hrnd1 Hrnd2 Hsz1.
    destruct (Rcompare_spec (B2R x1 + B2R y1) 0) as [Hlt1 | Heq1 | Hgt1];
    destruct (Rcompare_spec (B2R x2 + B2R y2) 0) as [Hlt2 | Heq2 | Hgt2];
      try discriminate; try reflexivity; try lra.
    assert (Hxe : B2R x1 = B2R x2) by lra.
    assert (Hye : B2R y1 = B2R y2) by lra.
    assert (Hsx : flt_sign prec emax x1 = false -> flt_sign prec emax x2 = false).
    { intro Hsx1.
      pose proof Hx as [Ex1 [Ex2 _]].
      apply flt_sign_ge_pos_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | | exact Hx].
      apply flt_sign_ge_pos_zero; assumption. }
    assert (Hsy : flt_sign prec emax y1 = false -> flt_sign prec emax y2 = false).
    { intro Hsy1.
      pose proof Hy as [Ey1 [Ey2 _]].
      apply flt_sign_ge_pos_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | | exact Hy].
      apply flt_sign_ge_pos_zero; assumption. }
    destruct m;
      destruct (flt_sign prec emax x1) eqn:E1; destruct (flt_sign prec emax y1) eqn:E2;
      simpl in Hsz1; try discriminate;
      try (rewrite (Hsx eq_refl); rewrite ?andb_false_l);
      try (rewrite (Hsy eq_refl); rewrite ?andb_false_r);
      reflexivity. }
  (* at least one operand is infinite *)
  all: pose proof Hx as [Hnx1 [Hnx2 _]]; pose proof Hy as [Hny1 [Hny2 _]];
       destruct x1 as [sx1 | [] | |]; try discriminate;
       destruct y1 as [sy1 | [] | |]; try discriminate;
       destruct x2 as [sx2 | [] | |]; try discriminate;
       destruct y2 as [sy2 | [] | |]; try discriminate;
       cbn [flt_is_finite is_finite flt_add Bplus] in *;
       try (cbn [flt_is_nan] in Hnx1, Hnx2, Hny1, Hny2, Hn1, Hn2; discriminate);
       change (@B754_infinity prec emax true) with (flt_neg_inf prec emax) in *;
       change (@B754_infinity prec emax false) with (flt_pos_inf prec emax) in *;
       try (apply flt_neg_inf_le; try assumption; exact Hn2);
       try (apply flt_le_pos_inf; try assumption; exact Hn1);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnx2) Hx) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny2) Hy) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hx (flt_neg_inf_le prec emax _ Hprec Hmax Hnx1)) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hy (flt_neg_inf_le prec emax _ Hprec Hmax Hny1)) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate).
Qed.

Lemma round_NE_opp_aux : forall prec emax r,
  round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (- r)%R =
  (- round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) r)%R.
Proof.
  intros prec emax r.
  unfold round_mode. apply Round_NE.round_NE_opp.
Qed.

Lemma flt_mul_neg_l : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_mul prec emax Hprec Hmax mode_NE (flt_neg prec emax x) y =
  flt_neg prec emax (flt_mul prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax x y.
  unfold flt_mul, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) as H1.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy)) as H2.
  rewrite B2R_Bopp, <- Ropp_mult_distr_l, round_NE_opp_aux, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb (negb sx) sy = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE)
               (B2R (B754_finite sx mx ex Hx) * B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite andb] in Hf1, Hf2.
    set (r1 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy)) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2).
    cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct (xorb sx sy); reflexivity.
Qed.

Lemma flt_mul_neg_r : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_mul prec emax Hprec Hmax mode_NE x (flt_neg prec emax y) =
  flt_neg prec emax (flt_mul prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax x y.
  unfold flt_mul, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) as H1.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy))) as H2.
  rewrite B2R_Bopp, <- Ropp_mult_distr_r, round_NE_opp_aux, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb sx (negb sy) = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE)
               (B2R (B754_finite sx mx ex Hx) * B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite andb] in Hf1, Hf2.
    set (r1 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy))) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2).
    cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct (xorb sx sy); reflexivity.
Qed.

Lemma flt_div_neg_l : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_div prec emax Hprec Hmax mode_NE (flt_neg prec emax x) y =
  flt_neg prec emax (flt_div prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax x y.
  unfold flt_div, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  assert (Hy_nz : B2R (B754_finite sy my ey Hy) <> 0%R).
  { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy) Hy_nz) as H1.
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy) Hy_nz) as H2.
  rewrite B2R_Bopp in H2.
  replace ((- B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy))%R)
    with (- (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy)))%R in H2 by lra.
  rewrite round_NE_opp_aux, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb (negb sx) sy = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE)
               (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite] in Hf1, Hf2.
    set (r1 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy)) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2).
    cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct (xorb sx sy); reflexivity.
Qed.

Lemma flt_div_neg_r : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_div prec emax Hprec Hmax mode_NE x (flt_neg prec emax y) =
  flt_neg prec emax (flt_div prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax x y.
  unfold flt_div, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  assert (Hy_nz : B2R (B754_finite sy my ey Hy) <> 0%R).
  { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
  assert (Hny_nz : B2R (Bopp (B754_finite sy my ey Hy)) <> 0%R).
  { rewrite B2R_Bopp. lra. }
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy) Hy_nz) as H1.
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) mode_NE
                (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy)) Hny_nz) as H2.
  rewrite B2R_Bopp in H2.
  replace ((B2R (B754_finite sx mx ex Hx) / - B2R (B754_finite sy my ey Hy))%R)
    with (- (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy)))%R in H2
    by (field; exact Hy_nz).
  rewrite round_NE_opp_aux, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb sx (negb sy) = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE)
               (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite] in Hf1, Hf2.
    set (r1 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 mode_NE (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy))) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2).
    cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct (xorb sx sy); reflexivity.
Qed.

Theorem flt_mul_pos_mono : forall prec emax Hprec Hmax m (x1 x2 y1 y2 : flt prec emax),
  flt_le (flt_pos_zero prec emax) x1 -> flt_le x1 x2 ->
  flt_le (flt_pos_zero prec emax) y1 -> flt_le y1 y2 ->
  flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m x1 y1) = false ->
  flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m x2 y2) = false ->
  flt_le (flt_mul prec emax Hprec Hmax m x1 y1) (flt_mul prec emax Hprec Hmax m x2 y2).
Proof.
  intros prec emax Hprec Hmax m x1 x2 y1 y2 Hpx1 Hx Hpy1 Hy Hn1 Hn2.
  assert (Hpx2 : flt_le (flt_pos_zero prec emax) x2) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx1 | exact Hx]).
  assert (Hpy2 : flt_le (flt_pos_zero prec emax) y2) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy1 | exact Hy]).
  pose proof Hx as [Hnx1 [Hnx2 _]]. pose proof Hy as [Hny1 [Hny2 _]].
  assert (Hsx1 : flt_sign prec emax x1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsx2 : flt_sign prec emax x2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy1 : flt_sign prec emax y1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy2 : flt_sign prec emax y2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hpos_fin : forall a b,
    flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    is_flocq_rounded prec emax m (B2R a * B2R b)%R false (flt_mul prec emax Hprec Hmax m a b)).
  { intros a b Hfa Hfb Hsa Hsb.
    unfold is_flocq_rounded, flt_mul.
    pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m a b) as Hc.
    assert (Hra : (0 <= B2R a)%R).
    { destruct a as [[] | | | [] ma ea Ha]; simpl in *; try discriminate; try lra.
      pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos ma) ea) ltac:(simpl; lia)). lra. }
    assert (Hrb : (0 <= B2R b)%R).
    { destruct b as [[] | | | [] mb eb Hb]; simpl in *; try discriminate; try lra.
      pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos mb) eb) ltac:(simpl; lia)). lra. }
    unfold flt_sign in Hsa, Hsb. rewrite Hsa, Hsb in Hc. simpl in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (B2R a * B2R b)))
                       (bpow radix2 emax)).
    - destruct Hc as [Hr [Hf Hs]].
      unfold flt_is_finite in Hfa, Hfb. rewrite Hfa, Hfb in Hf. simpl in Hf.
      repeat split; try assumption. intros _.
      apply Hs.
      set (r := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m a b) in *.
      destruct r; simpl in *; congruence.
    - rewrite Rlt_bool_false by nra. exact Hc. }
  assert (Hmul_sign_false : forall a b,
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m a b) = false ->
    flt_le (flt_pos_zero prec emax) (flt_mul prec emax Hprec Hmax m a b)).
  { intros a b Hsa Hsb Hnab.
    apply flt_sign_ge_pos_zero; try assumption.
    destruct a as [[] | [] | | [] ma ea Ha]; destruct b as [[] | [] | | [] mb eb Hb];
      cbn [flt_sign flt_mul] in *;
      try (cbn [Bsign Bmult] in *; discriminate);
      try (cbn [Bsign Bmult]; reflexivity).
    pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb)) as Hc.
    cbn [Bsign xorb] in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m)
                 (B2R (B754_finite false ma ea Ha) * B2R (B754_finite false mb eb Hb))))
               (bpow radix2 emax)).
    - destruct Hc as [_ [Hf Hs]]. apply Hs.
      set (r := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb)) in *.
      destruct r; simpl in *; congruence.
    - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hc.
      unfold flt_sign, flt_mul, flt_div. rewrite Hc. destruct (overflow_to_inf m false); reflexivity. }
  destruct (flt_is_finite prec emax x1) eqn:Hfx1;
  destruct (flt_is_finite prec emax y1) eqn:Hfy1;
  destruct (flt_is_finite prec emax x2) eqn:Hfx2;
  destruct (flt_is_finite prec emax y2) eqn:Hfy2.
  { pose proof (Hpos_fin x1 y1 Hfx1 Hfy1 Hsx1 Hsy1) as Hr1.
    pose proof (Hpos_fin x2 y2 Hfx2 Hfy2 Hsx2 Hsy2) as Hr2.
    pose proof (flt_le_B2R prec emax x1 x2 Hprec Hmax Hfx1 Hfx2 Hx) as Hrx.
    pose proof (flt_le_B2R prec emax y1 y2 Hprec Hmax Hfy1 Hfy2 Hy) as Hry.
    assert (Hrx1 : (0 <= B2R x1)%R) by (pose proof (flt_le_B2R prec emax (flt_pos_zero prec emax) x1 Hprec Hmax eq_refl Hfx1 Hpx1); simpl in *; lra).
    assert (Hry1 : (0 <= B2R y1)%R) by (pose proof (flt_le_B2R prec emax (flt_pos_zero prec emax) y1 Hprec Hmax eq_refl Hfy1 Hpy1); simpl in *; lra).
    eapply flocq_round_result_le; [exact Hprec | exact Hmax | exact Hr1 | exact Hr2 | nra |].
    intros _ _ _. reflexivity. }
  all: destruct x1 as [[] | [] | | []]; try discriminate;
       destruct y1 as [[] | [] | | []]; try discriminate;
       destruct x2 as [[] | [] | | []]; try discriminate;
       destruct y2 as [[] | [] | | []]; try discriminate;
       cbn [flt_is_finite is_finite flt_mul Bmult] in *;
       try (cbn [flt_is_nan] in Hn1, Hn2; discriminate);
       change (@B754_infinity prec emax false) with (flt_pos_inf prec emax) in *;
       change (@B754_zero prec emax false) with (flt_pos_zero prec emax) in *;
       try (apply flt_le_pos_inf; try assumption; exact Hn1);
       try (apply flt_le_refl; try assumption; reflexivity);
       try (apply Hmul_sign_false; assumption);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnx2) Hx) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny2) Hy) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate).
Qed.

Theorem flt_div_pos_mono : forall prec emax Hprec Hmax m (x1 x2 y1 y2 : flt prec emax),
  flt_le (flt_pos_zero prec emax) x1 -> flt_le x1 x2 ->
  flt_le (flt_pos_zero prec emax) y2 -> flt_le y2 y1 ->
  flt_is_nan prec emax (flt_div prec emax Hprec Hmax m x1 y1) = false ->
  flt_is_nan prec emax (flt_div prec emax Hprec Hmax m x2 y2) = false ->
  flt_le (flt_div prec emax Hprec Hmax m x1 y1) (flt_div prec emax Hprec Hmax m x2 y2).
Proof.
  intros prec emax Hprec Hmax m x1 x2 y1 y2 Hpx1 Hx Hpy2 Hy Hn1 Hn2.
  assert (Hpx2 : flt_le (flt_pos_zero prec emax) x2) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx1 | exact Hx]).
  assert (Hpy1 : flt_le (flt_pos_zero prec emax) y1) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy2 | exact Hy]).
  pose proof Hx as [Hnx1 [Hnx2 _]]. pose proof Hy as [Hny2 [Hny1 _]].
  assert (Hsx1 : flt_sign prec emax x1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsx2 : flt_sign prec emax x2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy1 : flt_sign prec emax y1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy2 : flt_sign prec emax y2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hpos_fin : forall a b,
    flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    (0 < B2R b)%R ->
    is_flocq_rounded prec emax m (B2R a / B2R b)%R false (flt_div prec emax Hprec Hmax m a b)).
  { intros a b Hfa Hfb Hsa Hsb Hrb.
    unfold is_flocq_rounded, flt_div.
    pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m a b ltac:(lra)) as Hc.
    assert (Hra : (0 <= B2R a)%R).
    { destruct a as [[] | | | [] ma ea Ha]; simpl in *; try discriminate; try lra.
      pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos ma) ea) ltac:(simpl; lia)). lra. }
    unfold flt_sign in Hsa, Hsb. rewrite Hsa, Hsb in Hc. simpl in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (B2R a / B2R b)))
                       (bpow radix2 emax)).
    - destruct Hc as [Hr [Hf Hs]].
      unfold flt_is_finite in Hfa. rewrite Hfa in Hf.
      repeat split; try assumption. intros _.
      apply Hs.
      set (r := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m a b) in *.
      destruct r; simpl in *; congruence.
    - rewrite Rlt_bool_false by (unfold Rdiv; apply Rmult_le_pos; [exact Hra | left; apply Rinv_0_lt_compat; exact Hrb]). exact Hc. }
  assert (Hdiv_sign_false : forall a b,
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    flt_is_nan prec emax (flt_div prec emax Hprec Hmax m a b) = false ->
    flt_le (flt_pos_zero prec emax) (flt_div prec emax Hprec Hmax m a b)).
  { intros a b Hsa Hsb Hnab.
    apply flt_sign_ge_pos_zero; try assumption.
    destruct a as [[] | [] | | [] ma ea Ha]; destruct b as [[] | [] | | [] mb eb Hb];
      cbn [flt_sign flt_div] in *;
      try (cbn [Bsign Bdiv] in *; discriminate);
      try (cbn [Bsign Bdiv]; reflexivity).
    assert (Hb_nz : B2R (B754_finite false mb eb Hb) <> 0%R).
    { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
    pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb) Hb_nz) as Hc.
    cbn [Bsign xorb] in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m)
                 (B2R (B754_finite false ma ea Ha) / B2R (B754_finite false mb eb Hb))))
               (bpow radix2 emax)).
    - destruct Hc as [_ [Hf Hs]]. apply Hs.
      set (r := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb)) in *.
      destruct r; simpl in *; congruence.
    - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hc.
      unfold flt_sign, flt_mul, flt_div. rewrite Hc. destruct (overflow_to_inf m false); reflexivity. }
  destruct x1 as [[] | [] | | [] m1 e1 H1]; try discriminate;
  destruct y1 as [[] | [] | | [] my1 ey1 Hy1]; try discriminate;
  destruct x2 as [[] | [] | | [] m2 e2 H2]; try discriminate;
  destruct y2 as [[] | [] | | [] my2 ey2 Hy2]; try discriminate;
    try (cbn [flt_div Bdiv flt_is_nan] in Hn1; discriminate);
    try (cbn [flt_div Bdiv flt_is_nan] in Hn2; discriminate);
    try (apply flt_le_refl; try assumption; exact Hn1);
    try (match goal with |- flt_le _ ?rhs =>
           assert (HrhsI : rhs = flt_pos_inf prec emax) by reflexivity;
           rewrite HrhsI; apply flt_le_pos_inf; try assumption; exact Hn1
         end);
    try (match goal with |- flt_le ?lhs _ =>
           assert (Hlhs0 : lhs = flt_pos_zero prec emax) by reflexivity;
           rewrite Hlhs0; apply Hdiv_sign_false; assumption
         end);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnx2) Hx) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny1) Hy) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hx Hpx1) as Heq; unfold flt_pos_zero, flt_zero in Heq; discriminate);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hy Hpy2) as Heq; unfold flt_pos_zero, flt_zero in Heq; discriminate).
  (* The remaining case: x1 = +fin, y1 = +fin, x2 = +fin, y2 = +fin *)
  assert (Hry1 : (0 < B2R (B754_finite false my1 ey1 Hy1))%R)
    by (simpl; apply F2R_gt_0; simpl; lia).
  assert (Hry2 : (0 < B2R (B754_finite false my2 ey2 Hy2))%R)
    by (simpl; apply F2R_gt_0; simpl; lia).
  pose proof (Hpos_fin (B754_finite false m1 e1 H1) (B754_finite false my1 ey1 Hy1) eq_refl eq_refl eq_refl eq_refl Hry1) as Hr1.
  pose proof (Hpos_fin (B754_finite false m2 e2 H2) (B754_finite false my2 ey2 Hy2) eq_refl eq_refl eq_refl eq_refl Hry2) as Hr2.
  pose proof (flt_le_B2R prec emax (B754_finite false m1 e1 H1) (B754_finite false m2 e2 H2) Hprec Hmax eq_refl eq_refl Hx) as Hrx.
  pose proof (flt_le_B2R prec emax (B754_finite false my2 ey2 Hy2) (B754_finite false my1 ey1 Hy1) Hprec Hmax eq_refl eq_refl Hy) as Hry.
  assert (Hrx1 : (0 < B2R (B754_finite false m1 e1 H1))%R)
    by (simpl; apply F2R_gt_0; simpl; lia).
  assert (Hdiv_le : (B2R (B754_finite false m1 e1 H1) / B2R (B754_finite false my1 ey1 Hy1) <=
                     B2R (B754_finite false m2 e2 H2) / B2R (B754_finite false my2 ey2 Hy2))%R).
  { unfold Rdiv.
    apply Rmult_le_compat; try lra.
    - left. apply Rinv_0_lt_compat. exact Hry1.
    - apply Rinv_le_contravar; assumption. }
  eapply flocq_round_result_le; [exact Hprec | exact Hmax | exact Hr1 | exact Hr2 | exact Hdiv_le |].
  intros _ _ _. reflexivity.
Qed.

Lemma flt_sqrt_neg_zero : forall prec emax Hprec Hmax m,
  flt_sqrt prec emax Hprec Hmax m (flt_neg_zero prec emax) = flt_neg_zero prec emax.
Proof. intros. reflexivity. Qed.

Lemma flt_sqrt_neg_is_nan : forall prec emax Hprec Hmax m (x : flt prec emax),
  flt_lt x (flt_neg_zero prec emax) ->
  flt_sqrt prec emax Hprec Hmax m x = flt_nan prec emax.
Proof.
  intros prec emax Hprec Hmax m x Hlt.
  apply flt_lt_rank_iff in Hlt; try assumption.
  destruct x as [[] | [] | | [] mx ex Hx]; cbn [flt_is_nan flt_neg_zero flt_zero flt_rank] in Hlt;
    try discriminate; try reflexivity;
    try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax); lia);
    try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hx); lia);
    lia.
Qed.

Theorem flt_sqrt_mono : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_le (flt_neg_zero prec emax) x -> flt_le x y ->
  flt_le (flt_sqrt prec emax Hprec Hmax m x) (flt_sqrt prec emax Hprec Hmax m y).
Proof.
  intros prec emax Hprec Hmax m x y Hzx Hxy.
  assert (Hzy : flt_le (flt_neg_zero prec emax) y) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hzx | exact Hxy]).
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m) as Hvr.
  destruct x as [[] | [] | | [] mx ex Hx];
    try (exfalso; destruct (proj1 (flt_le_rank_iff _ _ _ _ Hprec Hmax) Hzx) as [_ [_ Hr]];
         cbn [flt_neg_zero flt_zero flt_rank] in Hr;
         try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax));
         try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hx));
         lia);
    try (destruct Hzx as [_ [Hnx _]]; discriminate);
  destruct y as [[] | [] | | [] my ey Hy];
    try (exfalso; destruct (proj1 (flt_le_rank_iff _ _ _ _ Hprec Hmax) Hzy) as [_ [_ Hr]];
         cbn [flt_neg_zero flt_zero flt_rank] in Hr;
         try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax));
         try (pose proof (mag_rank_bounds prec emax my ey Hprec Hmax Hy));
         lia);
    try (destruct Hzy as [_ [Hny _]]; discriminate);
    try (exfalso; destruct (proj1 (flt_le_rank_iff _ _ _ _ Hprec Hmax) Hxy) as [_ [_ Hr]];
         cbn [flt_rank] in Hr;
         try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax));
         try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hx));
         try (pose proof (mag_rank_bounds prec emax my ey Hprec Hmax Hy));
         lia).
  - (* -0, -0 *) apply flt_le_refl; try assumption; reflexivity.
  - (* -0, +0 *) apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption].
  - (* -0, +inf *) apply flt_le_pos_inf; try assumption; reflexivity.
  - (* -0, +fin *)
    pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false my ey Hy)) as [Hr [Hf Hs]].
    set (r := @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false my ey Hy)) in *.
    assert (Hn : is_nan r = false) by (destruct r; simpl in *; congruence).
    specialize (Hs Hn).
    eapply flt_le_trans; [exact Hprec | exact Hmax |
      apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption] |].
    apply flt_sign_ge_pos_zero; [exact Hprec | exact Hmax | apply flt_is_finite_spec; exact Hf | exact Hs].
  - (* +0, +0 *) apply flt_le_refl; try assumption; reflexivity.
  - (* +0, +inf *) apply flt_le_pos_inf; try assumption; reflexivity.
  - (* +0, +fin *)
    pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false my ey Hy)) as [Hr [Hf Hs]].
    set (r := @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false my ey Hy)) in *.
    assert (Hn : is_nan r = false) by (destruct r; simpl in *; congruence).
    specialize (Hs Hn).
    apply flt_sign_ge_pos_zero; [exact Hprec | exact Hmax | apply flt_is_finite_spec; exact Hf | exact Hs].
  - (* +inf, +inf *) apply flt_le_refl; try assumption; reflexivity.
  - (* +fin, +inf *)
    pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false mx ex Hx)) as [_ [Hf _]].
    apply flt_le_pos_inf; try assumption.
    apply flt_is_finite_spec; exact Hf.
  - (* +fin, +fin *)
    pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false mx ex Hx)) as [Hr1 [Hf1 Hs1]].
    pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false my ey Hy)) as [Hr2 [Hf2 Hs2]].
    set (r2 := @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m (B754_finite false my ey Hy)) in *.
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs2 Hn2).
    pose proof (flt_le_B2R prec emax (B754_finite false mx ex Hx) (B754_finite false my ey Hy) Hprec Hmax eq_refl eq_refl Hxy) as Hle.
    apply B2R_le_flt_le; [exact Hprec | exact Hmax | exact Hf1 | exact Hf2 | |].
    + unfold flt_sqrt. fold r2. rewrite Hr1, Hr2.
      apply round_le; [exact Hve | exact Hvr | apply sqrt_le_1_alt; exact Hle].
    + intros _ _. exact Hs2.
Qed.

Lemma flt_of_Z_is_flocq_rounded : forall prec emax Hprec Hmax m z,
  is_flocq_rounded prec emax m (IZR z) false (flt_of_Z prec emax Hprec Hmax m z).
Proof.
  intros prec emax Hprec Hmax m z.
  unfold is_flocq_rounded, flt_of_Z.
  pose proof (binary_normalize_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m z 0 false) as Hc.
  simpl in Hc. unfold F2R in Hc. simpl in Hc. rewrite Rmult_1_r in Hc.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (IZR z)))
                     (bpow radix2 emax)).
  - destruct Hc as [Hr [Hf Hs]].
    repeat split; try assumption.
    intro Hrnd0.
    unfold flt_sign. rewrite Hs.
    destruct (Rcompare_spec (IZR z) 0) as [Hlt | Heq | Hgt]; try reflexivity.
    (* If IZR z < 0, then z <= -1, so round (IZR z) <= -1 <> 0! *)
    exfalso.
    assert (Hz : z <= -1) by (apply lt_IZR in Hlt; lia).
    pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
    pose proof (valid_rnd_round_mode m) as Hvr.
    assert (Hm1 : generic_format radix2 (SpecFloat.fexp prec emax) (IZR (-1))).
    { replace (IZR (-1)) with (- bpow radix2 0)%R by (simpl; lra).
      apply generic_format_opp, generic_format_bpow.
      unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin. lia. }
    assert (Hle : (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (IZR z) <= IZR (-1))%R).
    { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode m) (IZR (-1)) Hm1).
      apply round_le; [exact Hve | exact Hvr | apply IZR_le; exact Hz]. }
    simpl in Hle. lra.
  - exact Hc.
Qed.

Theorem flt_of_Z_is_not_nan : forall prec emax Hprec Hmax m z,
  flt_is_nan prec emax (flt_of_Z prec emax Hprec Hmax m z) = false.
Proof.
  intros prec emax Hprec Hmax m z.
  pose proof (flt_of_Z_is_flocq_rounded prec emax Hprec Hmax m z) as Hr.
  unfold is_flocq_rounded in Hr.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (IZR z)))
                     (bpow radix2 emax)).
  - destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf; tauto.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
    rewrite Hr. destruct (overflow_to_inf m _); [reflexivity | destruct (Rlt_bool _ _); reflexivity].
Qed.

Theorem flt_of_Z_mono : forall prec emax Hprec Hmax m z1 z2,
  z1 <= z2 ->
  flt_le (flt_of_Z prec emax Hprec Hmax m z1) (flt_of_Z prec emax Hprec Hmax m z2).
Proof.
  intros prec emax Hprec Hmax m z1 z2 Hle.
  eapply flocq_round_result_le;
    [exact Hprec | exact Hmax
    | apply flt_of_Z_is_flocq_rounded
    | apply flt_of_Z_is_flocq_rounded
    | apply IZR_le; exact Hle
    | intros _ _ _; reflexivity].
Qed.

Lemma flt_conv_is_nan : forall p1 e1 p2 e2 Hprec2 Hmax2 m (x : flt p1 e1),
  flt_is_nan p2 e2 (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x) = flt_is_nan p1 e1 x.
Proof.
  intros p1 e1 p2 e2 Hprec2 Hmax2 m x.
  destruct x as [s | s | | s mx ex Hx]; simpl; try reflexivity.
  pose proof (binary_normalize_correct p2 e2 (prec_gt_0_of_gt_1 p2 Hprec2)
                (prec_lt_emax_of_lt p2 e2 Hmax2) m (Zaux.cond_Zopp s (Z.pos mx)) ex s) as Hc.
  cbv zeta in Hc.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp p2 e2) (round_mode m)
               (F2R (Float radix2 (Zaux.cond_Zopp s (Z.pos mx)) ex))))
             (bpow radix2 e2)).
  - destruct Hc as [_ [Hf _]].
    set (z := binary_normalize p2 e2 _ _ _ _ _ _) in *.
    destruct z; simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec2) (Hmax := Hmax2) in Hc.
    rewrite Hc. destruct (overflow_to_inf m _); [reflexivity | destruct (Rlt_bool _ _); reflexivity].
Qed.

Lemma flt_conv_is_flocq_rounded : forall p1 e1 p2 e2 Hprec2 Hmax2 m (x : flt p1 e1),
  flt_is_finite p1 e1 x = true ->
  is_flocq_rounded p2 e2 m (B2R x) (flt_sign p1 e1 x)
    (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x).
Proof.
  intros p1 e1 p2 e2 Hprec2 Hmax2 m x Hfx.
  unfold is_flocq_rounded.
  destruct x as [s | | | s mx ex Hx]; cbn [flt_is_finite is_finite] in Hfx; try discriminate.
  - cbn [B2R flt_sign Bsign flt_conv].
    rewrite round_0 by apply valid_rnd_round_mode.
    rewrite Rabs_R0, Rlt_bool_true by apply bpow_gt_0.
    repeat split; try reflexivity.
  - cbn [B2R flt_sign Bsign flt_conv].
    pose proof (binary_normalize_correct p2 e2 (prec_gt_0_of_gt_1 p2 Hprec2)
                  (prec_lt_emax_of_lt p2 e2 Hmax2) m (Zaux.cond_Zopp s (Z.pos mx)) ex s) as Hc.
    cbv zeta in Hc.
    change (SpecFloat.cond_Zopp s (Z.pos mx)) with (Zaux.cond_Zopp s (Z.pos mx)).
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp p2 e2) (round_mode m)
                 (F2R (Float radix2 (Zaux.cond_Zopp s (Z.pos mx)) ex))))
               (bpow radix2 e2)).
    + destruct Hc as [Hr [Hf Hs]].
      repeat split; try assumption. intros _.
      unfold flt_sign. rewrite Hs. destruct s; simpl.
      * rewrite Rcompare_Lt; [reflexivity | apply F2R_lt_0; simpl; lia].
      * rewrite Rcompare_Gt; [reflexivity | apply F2R_gt_0; simpl; lia].
    + exact Hc.
Qed.

Theorem flt_conv_mono : forall p1 e1 p2 e2 (Hprec1 : 1 < p1) (Hmax1 : p1 < e1)
  (Hprec2 : 1 < p2) (Hmax2 : p2 < e2) m (x y : flt p1 e1),
  flt_le x y ->
  flt_le (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x)
         (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m y).
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 m x y Hxy.
  pose proof Hxy as [Hnx [Hny _]].
  destruct (flt_is_finite p1 e1 x) eqn:Hfx; destruct (flt_is_finite p1 e1 y) eqn:Hfy.
  - eapply flocq_round_result_le;
      [exact Hprec2 | exact Hmax2
      | apply flt_conv_is_flocq_rounded; exact Hfx
      | apply flt_conv_is_flocq_rounded; exact Hfy
      | apply flt_le_B2R; assumption |].
    intros _ _ Hsx.
    apply flt_sign_ge_pos_zero; try assumption.
    eapply flt_le_trans; [exact Hprec1 | exact Hmax1 | | exact Hxy].
    apply flt_sign_ge_pos_zero; assumption.
  - destruct y as [| [] | |]; cbn [flt_is_finite is_finite] in Hfy; try discriminate.
    + exfalso. pose proof (flt_le_antisym p1 e1 _ _ Hprec1 Hmax1 Hxy (flt_neg_inf_le p1 e1 _ Hprec1 Hmax1 Hnx)) as Heq.
      destruct x; unfold flt_neg_inf, flt_inf in Heq; discriminate.
    + change (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m (B754_infinity false)) with (flt_pos_inf p2 e2).
      apply flt_le_pos_inf; try assumption. rewrite flt_conv_is_nan. exact Hnx.
  - destruct x as [| [] | |]; cbn [flt_is_finite is_finite] in Hfx; try discriminate.
    + change (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m (B754_infinity true)) with (flt_neg_inf p2 e2).
      apply flt_neg_inf_le; try assumption. rewrite flt_conv_is_nan. exact Hny.
    + exfalso. pose proof (flt_le_antisym p1 e1 _ _ Hprec1 Hmax1 (flt_le_pos_inf p1 e1 _ Hprec1 Hmax1 Hny) Hxy) as Heq.
      destruct y; unfold flt_pos_inf, flt_inf in Heq; discriminate.
  - destruct x as [| [] | |]; destruct y as [| [] | |];
      cbn [flt_is_finite is_finite flt_conv] in *; try discriminate;
      change (@B754_infinity p2 e2 true) with (flt_neg_inf p2 e2);
      change (@B754_infinity p2 e2 false) with (flt_pos_inf p2 e2).
    + apply flt_le_refl; try assumption; reflexivity.
    + apply flt_neg_inf_le; try assumption; reflexivity.
    + exfalso. pose proof (flt_le_antisym p1 e1 _ _ Hprec1 Hmax1 (flt_le_pos_inf p1 e1 _ Hprec1 Hmax1 Hny) Hxy) as Heq.
      unfold flt_pos_inf, flt_inf in Heq; discriminate.
    + apply flt_le_refl; try assumption; reflexivity.
Qed.

(** ========================================================================= *)
(** Part 3: Outward directed-rounding mode inequalities & negation symmetries *)
(**   Supports [Long_Double] and [Real] outward-rounded binary64 intervals.   *)
(** ========================================================================= *)

Definition opp_mode (m : mode) : mode :=
  match m with
  | mode_NE => mode_NE
  | mode_ZR => mode_ZR
  | mode_DN => mode_UP
  | mode_UP => mode_DN
  | mode_NA => mode_NA
  end.

Lemma opp_mode_invol : forall m, opp_mode (opp_mode m) = m.
Proof. intros []; reflexivity. Qed.

Lemma round_mode_DN_le : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) m r,
  (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) r <=
   round radix2 (SpecFloat.fexp prec emax) (round_mode m) r)%R.
Proof.
  intros prec emax Hprec Hmax m r.
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m) as Hvr.
  cbn [round_mode].
  destruct (round_DN_pt radix2 (SpecFloat.fexp prec emax) r) as [Hdn_f [Hdn_le _]].
  rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode m)
                (round radix2 (SpecFloat.fexp prec emax) Zfloor r) Hdn_f).
  apply round_le; assumption.
Qed.

Lemma round_mode_le_UP : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) m r,
  (round radix2 (SpecFloat.fexp prec emax) (round_mode m) r <=
   round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) r)%R.
Proof.
  intros prec emax Hprec Hmax m r.
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m) as Hvr.
  cbn [round_mode].
  destruct (round_UP_pt radix2 (SpecFloat.fexp prec emax) r) as [Hup_f [Hup_ge _]].
  rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode m)
                (round radix2 (SpecFloat.fexp prec emax) Zceil r) Hup_f).
  apply round_le; assumption.
Qed.

Lemma round_opp_mode : forall prec emax m r,
  round radix2 (SpecFloat.fexp prec emax) (round_mode m) (- r) =
  (- round radix2 (SpecFloat.fexp prec emax) (round_mode (opp_mode m)) r)%R.
Proof.
  intros prec emax [] r; simpl.
  - apply Round_NE.round_NE_opp.
  - apply round_ZR_opp.
  - apply round_DN_opp.
  - apply round_UP_opp.
  - apply round_NA_opp.
Qed.

Lemma flocq_round_result_mode_le : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax)
  m1 m2 r1 r2 sz1 sz2 (x1 x2 : flt prec emax),
  (m1 = mode_DN \/ m2 = mode_UP) ->
  is_flocq_rounded prec emax m1 r1 sz1 x1 ->
  is_flocq_rounded prec emax m2 r2 sz2 x2 ->
  (r1 <= r2)%R ->
  (round radix2 (SpecFloat.fexp prec emax) (round_mode m1) r1 = 0%R ->
   round radix2 (SpecFloat.fexp prec emax) (round_mode m2) r2 = 0%R ->
   sz1 = false -> sz2 = false) ->
  flt_le x1 x2.
Proof.
  intros prec emax Hprec Hmax m1 m2 r1 r2 sz1 sz2 x1 x2 Hmode H1 H2 Hr12 Hsz.
  unfold is_flocq_rounded in H1, H2.
  set (rnd1 := round radix2 (SpecFloat.fexp prec emax) (round_mode m1) r1) in *.
  set (rnd2 := round radix2 (SpecFloat.fexp prec emax) (round_mode m2) r2) in *.
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m1) as Hvr1.
  pose proof (valid_rnd_round_mode m2) as Hvr2.
  assert (Hrnd12 : (rnd1 <= rnd2)%R).
  { destruct Hmode as [-> | ->].
    - eapply Rle_trans; [apply round_mode_DN_le; assumption | apply round_le; assumption].
    - eapply Rle_trans; [apply round_le; [exact Hve | exact Hvr1 | exact Hr12] |
                         apply round_mode_le_UP; assumption]. }
  assert (Hrnd1_0 : round radix2 (SpecFloat.fexp prec emax) (round_mode m1) 0 = 0%R)
    by (apply round_0; exact Hvr1).
  assert (Hrnd2_0 : round radix2 (SpecFloat.fexp prec emax) (round_mode m2) 0 = 0%R)
    by (apply round_0; exact Hvr2).
  destruct (Rlt_bool_spec (Rabs rnd1) (bpow radix2 emax)) as [Hb1 | Hb1];
  destruct (Rlt_bool_spec (Rabs rnd2) (bpow radix2 emax)) as [Hb2 | Hb2].
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    apply B2R_le_flt_le; try assumption; [lra |].
    intros Hz1 Hsign1.
    assert (Hrz1 : rnd1 = 0%R) by lra.
    destruct (Rle_lt_or_eq_dec _ _ Hrnd12) as [Hlt | Heq].
    + apply B2R_sign_pos; [exact Hf2 | lra].
    + assert (Hrz2 : rnd2 = 0%R) by lra.
      rewrite Hs1 in Hsign1 by exact Hrz1.
      rewrite Hs2 by exact Hrz2.
      apply Hsz; assumption.
  - destruct H1 as [Hr1 [Hf1 _]].
    assert (Hr2_pos : (0 <= r2)%R).
    { destruct (Rle_lt_dec 0 r2) as [Hge | Hlt]; [exact Hge |].
      assert (Hrnd2_le0 : (rnd2 <= 0)%R) by (rewrite <- Hrnd2_0; apply round_le; try assumption; lra).
      unfold Rabs in Hb1, Hb2. destruct (Rcase_abs rnd1), (Rcase_abs rnd2); lra. }
    rewrite Rlt_bool_false in H2 by exact Hr2_pos.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    subst x2.
    destruct (overflow_to_inf m2 false).
    + apply flt_le_pos_inf; try assumption. apply flt_is_finite_spec in Hf1; tauto.
    + apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hf1; tauto.
  - destruct H2 as [Hr2 [Hf2 _]].
    assert (Hr1_neg : (r1 < 0)%R).
    { destruct (Rlt_le_dec r1 0) as [Hlt | Hge]; [exact Hlt |].
      assert (Hrnd1_ge0 : (0 <= rnd1)%R) by (rewrite <- Hrnd1_0; apply round_le; try assumption; lra).
      unfold Rabs in Hb1, Hb2. destruct (Rcase_abs rnd1), (Rcase_abs rnd2); lra. }
    rewrite Rlt_bool_true in H1 by exact Hr1_neg.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    subst x1.
    destruct (overflow_to_inf m1 true).
    + apply flt_neg_inf_le; try assumption. apply flt_is_finite_spec in Hf2; tauto.
    + apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hf2; tauto.
  - destruct (Rlt_bool_spec r1 0) as [Hr1n | Hr1p];
    destruct (Rlt_bool_spec r2 0) as [Hr2n | Hr2p].
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
      apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
      subst x1 x2.
      destruct Hmode as [-> | ->]; simpl.
      * apply flt_neg_inf_le; try assumption. destruct (overflow_to_inf m2 true); reflexivity.
      * destruct (overflow_to_inf m1 true);
          [apply flt_neg_inf_le; try assumption; reflexivity |
           apply flt_le_refl; try assumption; reflexivity].
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
      apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
      subst x1 x2.
      eapply flt_le_trans; [exact Hprec | exact Hmax | |].
      * apply flt_sign_le_neg_zero; try assumption; destruct (overflow_to_inf m1 true); reflexivity.
      * eapply flt_le_trans; [exact Hprec | exact Hmax |
          apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption] |].
        apply flt_sign_ge_pos_zero; try assumption; destruct (overflow_to_inf m2 false); reflexivity.
    + lra.
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
      apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
      subst x1 x2.
      destruct Hmode as [-> | ->]; simpl.
      * destruct (overflow_to_inf m2 false);
          [apply flt_le_pos_inf; try assumption; reflexivity |
           apply flt_le_refl; try assumption; reflexivity].
      * apply flt_le_pos_inf; try assumption. destruct (overflow_to_inf m1 false); reflexivity.
Qed.

Theorem flt_add_mode_le : forall prec emax Hprec Hmax m1 m2 (x1 x2 y1 y2 : flt prec emax),
  (m1 = mode_DN \/ m2 = mode_UP) ->
  flt_le x1 x2 -> flt_le y1 y2 ->
  flt_is_nan prec emax (flt_add prec emax Hprec Hmax m1 x1 y1) = false ->
  flt_is_nan prec emax (flt_add prec emax Hprec Hmax m2 x2 y2) = false ->
  flt_le (flt_add prec emax Hprec Hmax m1 x1 y1) (flt_add prec emax Hprec Hmax m2 x2 y2).
Proof.
  intros prec emax Hprec Hmax m1 m2 x1 x2 y1 y2 Hmode Hx Hy Hn1 Hn2.
  destruct (flt_is_finite prec emax x1) eqn:Hfx1;
  destruct (flt_is_finite prec emax y1) eqn:Hfy1;
  destruct (flt_is_finite prec emax x2) eqn:Hfx2;
  destruct (flt_is_finite prec emax y2) eqn:Hfy2.
  { pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m1 x1 y1 Hfx1 Hfy1) as Hr1.
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m2 x2 y2 Hfx2 Hfy2) as Hr2.
    pose proof (flt_le_B2R prec emax x1 x2 Hprec Hmax Hfx1 Hfx2 Hx) as Hrx.
    pose proof (flt_le_B2R prec emax y1 y2 Hprec Hmax Hfy1 Hfy2 Hy) as Hry.
    eapply flocq_round_result_mode_le;
      [exact Hprec | exact Hmax | exact Hmode | exact Hr1 | exact Hr2 | lra |].
    intros _ _ Hsz1.
    destruct (Rcompare_spec (B2R x1 + B2R y1) 0) as [Hlt1 | Heq1 | Hgt1];
    destruct (Rcompare_spec (B2R x2 + B2R y2) 0) as [Hlt2 | Heq2 | Hgt2];
      try discriminate; try reflexivity; try lra.
    assert (Hsx : flt_sign prec emax x1 = false -> flt_sign prec emax x2 = false).
    { intro Hsx1. pose proof Hx as [Ex1 [Ex2 _]].
      apply flt_sign_ge_pos_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | | exact Hx].
      apply flt_sign_ge_pos_zero; assumption. }
    assert (Hsy : flt_sign prec emax y1 = false -> flt_sign prec emax y2 = false).
    { intro Hsy1. pose proof Hy as [Ey1 [Ey2 _]].
      apply flt_sign_ge_pos_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | | exact Hy].
      apply flt_sign_ge_pos_zero; assumption. }
    destruct Hmode as [-> | ->]; [destruct m2 | destruct m1];
      destruct (flt_sign prec emax x1) eqn:E1; destruct (flt_sign prec emax y1) eqn:E2;
      simpl in Hsz1; try discriminate;
      try (rewrite (Hsx eq_refl); rewrite ?andb_false_l);
      try (rewrite (Hsy eq_refl); rewrite ?andb_false_r);
      reflexivity. }
  all: pose proof Hx as [Hnx1 [Hnx2 _]]; pose proof Hy as [Hny1 [Hny2 _]];
       destruct x1 as [sx1 | [] | |]; try discriminate;
       destruct y1 as [sy1 | [] | |]; try discriminate;
       destruct x2 as [sx2 | [] | |]; try discriminate;
       destruct y2 as [sy2 | [] | |]; try discriminate;
       cbn [flt_is_finite is_finite flt_add Bplus] in *;
       try (cbn [flt_is_nan] in Hnx1, Hnx2, Hny1, Hny2, Hn1, Hn2; discriminate);
       change (@B754_infinity prec emax true) with (flt_neg_inf prec emax) in *;
       change (@B754_infinity prec emax false) with (flt_pos_inf prec emax) in *;
       try (apply flt_neg_inf_le; try assumption; exact Hn2);
       try (apply flt_le_pos_inf; try assumption; exact Hn1);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnx2) Hx) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny2) Hy) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hx (flt_neg_inf_le prec emax _ Hprec Hmax Hnx1)) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hy (flt_neg_inf_le prec emax _ Hprec Hmax Hny1)) as Heq; unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq; discriminate).
Qed.

Lemma flt_mul_neg_l_mode : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_mul prec emax Hprec Hmax m (flt_neg prec emax x) y =
  flt_neg prec emax (flt_mul prec emax Hprec Hmax (opp_mode m) x y).
Proof.
  intros prec emax Hprec Hmax m x y.
  unfold flt_mul, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) (opp_mode m)
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) as H1.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m
                (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy)) as H2.
  rewrite B2R_Bopp, <- Ropp_mult_distr_l, round_opp_mode, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb (negb sx) sy = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode (opp_mode m))
               (B2R (B754_finite sx mx ex Hx) * B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite andb] in Hf1, Hf2.
    set (r1 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 (opp_mode m) (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 m (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy)) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2). cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct m, (xorb sx sy); reflexivity.
Qed.

Lemma flt_mul_neg_r_mode : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_mul prec emax Hprec Hmax m x (flt_neg prec emax y) =
  flt_neg prec emax (flt_mul prec emax Hprec Hmax (opp_mode m) x y).
Proof.
  intros prec emax Hprec Hmax m x y.
  unfold flt_mul, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) (opp_mode m)
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) as H1.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m
                (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy))) as H2.
  rewrite B2R_Bopp, <- Ropp_mult_distr_r, round_opp_mode, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb sx (negb sy) = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode (opp_mode m))
               (B2R (B754_finite sx mx ex Hx) * B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite andb] in Hf1, Hf2.
    set (r1 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 (opp_mode m) (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 m (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy))) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2). cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct m, (xorb sx sy); reflexivity.
Qed.

Lemma flt_div_neg_l_mode : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_div prec emax Hprec Hmax m (flt_neg prec emax x) y =
  flt_neg prec emax (flt_div prec emax Hprec Hmax (opp_mode m) x y).
Proof.
  intros prec emax Hprec Hmax m x y.
  unfold flt_div, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  assert (Hy_nz : B2R (B754_finite sy my ey Hy) <> 0%R).
  { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) (opp_mode m)
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy) Hy_nz) as H1.
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m
                (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy) Hy_nz) as H2.
  rewrite B2R_Bopp in H2.
  replace (- B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy))%R
    with (- (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy)))%R in H2 by lra.
  rewrite round_opp_mode, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb (negb sx) sy = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode (opp_mode m))
               (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite] in Hf1, Hf2.
    set (r1 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 (opp_mode m) (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 m (Bopp (B754_finite sx mx ex Hx)) (B754_finite sy my ey Hy)) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2). cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct m, (xorb sx sy); reflexivity.
Qed.

Lemma flt_div_neg_r_mode : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_div prec emax Hprec Hmax m x (flt_neg prec emax y) =
  flt_neg prec emax (flt_div prec emax Hprec Hmax (opp_mode m) x y).
Proof.
  intros prec emax Hprec Hmax m x y.
  unfold flt_div, flt_neg.
  destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
    try (destruct sx, sy; reflexivity);
    try (destruct sx; reflexivity);
    try (destruct sy; reflexivity);
    try reflexivity.
  assert (Hy_nz : B2R (B754_finite sy my ey Hy) <> 0%R).
  { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
  assert (Hny_nz : B2R (Bopp (B754_finite sy my ey Hy)) <> 0%R).
  { rewrite B2R_Bopp. lra. }
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) (opp_mode m)
                (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy) Hy_nz) as H1.
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m
                (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy)) Hny_nz) as H2.
  rewrite B2R_Bopp in H2.
  replace (B2R (B754_finite sx mx ex Hx) / - B2R (B754_finite sy my ey Hy))%R
    with (- (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy)))%R in H2
    by (field; exact Hy_nz).
  rewrite round_opp_mode, Rabs_Ropp in H2.
  rewrite !Bsign_Bopp in H2 by reflexivity. cbn [Bsign] in H2.
  assert (Hxorb : xorb sx (negb sy) = negb (xorb sx sy)) by (destruct sx, sy; reflexivity).
  rewrite Hxorb in H2.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode (opp_mode m))
               (B2R (B754_finite sx mx ex Hx) / B2R (B754_finite sy my ey Hy))))
             (bpow radix2 emax)).
  - destruct H1 as [Hr1 [Hf1 Hs1]], H2 as [Hr2 [Hf2 Hs2]].
    cbn [is_finite] in Hf1, Hf2.
    set (r1 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 (opp_mode m) (B754_finite sx mx ex Hx) (B754_finite sy my ey Hy)) in *.
    set (r2 := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax)
                 m (B754_finite sx mx ex Hx) (Bopp (B754_finite sy my ey Hy))) in *.
    assert (Hn1 : is_nan r1 = false) by (destruct r1; simpl in *; congruence).
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs1 Hn1). specialize (Hs2 Hn2). cbn [Bsign] in Hs1.
    apply flt_le_antisym; try assumption;
      apply B2R_le_flt_le; try assumption;
      unfold flt_is_finite; rewrite ?is_finite_Bopp, ?B2R_Bopp, ?Hr1, ?Hr2; try exact Hf1; try exact Hf2; try lra;
      intros _ Hsign; unfold flt_sign in *; rewrite ?Bsign_Bopp in *; rewrite ?Hs1, ?Hs2 in *;
      destruct (xorb sx sy); simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H1.
    apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in H2.
    cbn [Bsign] in H1. rewrite H1, H2. destruct m, (xorb sx sy); reflexivity.
Qed.

Theorem flt_mul_pos_mode_le : forall prec emax Hprec Hmax m1 m2 (x1 x2 y1 y2 : flt prec emax),
  (m1 = mode_DN \/ m2 = mode_UP) ->
  flt_le (flt_pos_zero prec emax) x1 -> flt_le x1 x2 ->
  flt_le (flt_pos_zero prec emax) y1 -> flt_le y1 y2 ->
  flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m1 x1 y1) = false ->
  flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m2 x2 y2) = false ->
  flt_le (flt_mul prec emax Hprec Hmax m1 x1 y1) (flt_mul prec emax Hprec Hmax m2 x2 y2).
Proof.
  intros prec emax Hprec Hmax m1 m2 x1 x2 y1 y2 Hmode Hpx1 Hx Hpy1 Hy Hn1 Hn2.
  assert (Hpx2 : flt_le (flt_pos_zero prec emax) x2) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx1 | exact Hx]).
  assert (Hpy2 : flt_le (flt_pos_zero prec emax) y2) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy1 | exact Hy]).
  pose proof Hx as [Hnx1 [Hnx2 _]]. pose proof Hy as [Hny1 [Hny2 _]].
  assert (Hsx1 : flt_sign prec emax x1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsx2 : flt_sign prec emax x2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy1 : flt_sign prec emax y1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy2 : flt_sign prec emax y2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hpos_fin : forall m a b,
    flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    is_flocq_rounded prec emax m (B2R a * B2R b)%R false (flt_mul prec emax Hprec Hmax m a b)).
  { intros m a b Hfa Hfb Hsa Hsb.
    unfold is_flocq_rounded, flt_mul.
    pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m a b) as Hc.
    assert (Hra : (0 <= B2R a)%R).
    { destruct a as [[] | | | [] ma ea Ha]; simpl in *; try discriminate; try lra.
      pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos ma) ea) ltac:(simpl; lia)). lra. }
    assert (Hrb : (0 <= B2R b)%R).
    { destruct b as [[] | | | [] mb eb Hb]; simpl in *; try discriminate; try lra.
      pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos mb) eb) ltac:(simpl; lia)). lra. }
    unfold flt_sign in Hsa, Hsb. rewrite Hsa, Hsb in Hc. simpl in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (B2R a * B2R b)))
                       (bpow radix2 emax)).
    - destruct Hc as [Hr [Hf Hs]].
      unfold flt_is_finite in Hfa, Hfb. rewrite Hfa, Hfb in Hf. simpl in Hf.
      repeat split; try assumption. intros _.
      apply Hs.
      set (r := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m a b) in *.
      destruct r; simpl in *; congruence.
    - rewrite Rlt_bool_false by nra. exact Hc. }
  assert (Hmul_sign_false : forall m a b,
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m a b) = false ->
    flt_le (flt_pos_zero prec emax) (flt_mul prec emax Hprec Hmax m a b)).
  { intros m a b Hsa Hsb Hnab.
    apply flt_sign_ge_pos_zero; try assumption.
    destruct a as [[] | [] | | [] ma ea Ha]; destruct b as [[] | [] | | [] mb eb Hb];
      cbn [flt_sign flt_mul] in *;
      try (cbn [Bsign Bmult] in *; discriminate);
      try (cbn [Bsign Bmult]; reflexivity).
    pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb)) as Hc.
    cbn [Bsign xorb] in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m)
                 (B2R (B754_finite false ma ea Ha) * B2R (B754_finite false mb eb Hb))))
               (bpow radix2 emax)).
    - destruct Hc as [_ [Hf Hs]]. apply Hs.
      set (r := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb)) in *.
      destruct r; simpl in *; congruence.
    - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hc.
      unfold flt_sign, flt_mul. rewrite Hc. destruct (overflow_to_inf m false); reflexivity. }
  destruct (flt_is_finite prec emax x1) eqn:Hfx1;
  destruct (flt_is_finite prec emax y1) eqn:Hfy1;
  destruct (flt_is_finite prec emax x2) eqn:Hfx2;
  destruct (flt_is_finite prec emax y2) eqn:Hfy2.
  { pose proof (Hpos_fin m1 x1 y1 Hfx1 Hfy1 Hsx1 Hsy1) as Hr1.
    pose proof (Hpos_fin m2 x2 y2 Hfx2 Hfy2 Hsx2 Hsy2) as Hr2.
    pose proof (flt_le_B2R prec emax x1 x2 Hprec Hmax Hfx1 Hfx2 Hx) as Hrx.
    pose proof (flt_le_B2R prec emax y1 y2 Hprec Hmax Hfy1 Hfy2 Hy) as Hry.
    assert (Hrx1 : (0 <= B2R x1)%R) by (pose proof (flt_le_B2R prec emax (flt_pos_zero prec emax) x1 Hprec Hmax eq_refl Hfx1 Hpx1); simpl in *; lra).
    assert (Hry1 : (0 <= B2R y1)%R) by (pose proof (flt_le_B2R prec emax (flt_pos_zero prec emax) y1 Hprec Hmax eq_refl Hfy1 Hpy1); simpl in *; lra).
    eapply flocq_round_result_mode_le; [exact Hprec | exact Hmax | exact Hmode | exact Hr1 | exact Hr2 | nra |].
    intros _ _ _. reflexivity. }
  all: destruct x1 as [[] | [] | | []]; try discriminate;
       destruct y1 as [[] | [] | | []]; try discriminate;
       destruct x2 as [[] | [] | | []]; try discriminate;
       destruct y2 as [[] | [] | | []]; try discriminate;
       cbn [flt_is_finite is_finite flt_mul Bmult] in *;
       try (cbn [flt_is_nan] in Hn1, Hn2; discriminate);
       change (@B754_infinity prec emax false) with (flt_pos_inf prec emax) in *;
       change (@B754_zero prec emax false) with (flt_pos_zero prec emax) in *;
       try (apply flt_le_pos_inf; try assumption; exact Hn1);
       try (apply flt_le_refl; try assumption; reflexivity);
       try (apply Hmul_sign_false; assumption);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnx2) Hx) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate);
       try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny2) Hy) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate).
Qed.

Theorem flt_div_pos_mode_le : forall prec emax Hprec Hmax m1 m2 (x1 x2 y1 y2 : flt prec emax),
  (m1 = mode_DN \/ m2 = mode_UP) ->
  flt_le (flt_pos_zero prec emax) x1 -> flt_le x1 x2 ->
  flt_le (flt_pos_zero prec emax) y2 -> flt_le y2 y1 ->
  flt_is_nan prec emax (flt_div prec emax Hprec Hmax m1 x1 y1) = false ->
  flt_is_nan prec emax (flt_div prec emax Hprec Hmax m2 x2 y2) = false ->
  flt_le (flt_div prec emax Hprec Hmax m1 x1 y1) (flt_div prec emax Hprec Hmax m2 x2 y2).
Proof.
  intros prec emax Hprec Hmax m1 m2 x1 x2 y1 y2 Hmode Hpx1 Hx Hpy2 Hy Hn1 Hn2.
  assert (Hpx2 : flt_le (flt_pos_zero prec emax) x2) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx1 | exact Hx]).
  assert (Hpy1 : flt_le (flt_pos_zero prec emax) y1) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy2 | exact Hy]).
  pose proof Hx as [Hnx1 [Hnx2 _]]. pose proof Hy as [Hny2 [Hny1 _]].
  assert (Hsx1 : flt_sign prec emax x1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsx2 : flt_sign prec emax x2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy1 : flt_sign prec emax y1 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy2 : flt_sign prec emax y2 = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hdiv_sign_false : forall m a b,
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    flt_is_nan prec emax (flt_div prec emax Hprec Hmax m a b) = false ->
    flt_le (flt_pos_zero prec emax) (flt_div prec emax Hprec Hmax m a b)).
  { intros m a b Hsa Hsb Hnab.
    apply flt_sign_ge_pos_zero; try assumption.
    destruct a as [[] | [] | | [] ma ea Ha]; destruct b as [[] | [] | | [] mb eb Hb];
      cbn [flt_sign flt_div] in *;
      try (cbn [Bsign Bdiv] in *; discriminate);
      try (cbn [Bsign Bdiv]; reflexivity).
    assert (Hb_nz : B2R (B754_finite false mb eb Hb) <> 0%R).
    { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
    pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb) Hb_nz) as Hc.
    cbn [Bsign xorb] in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m)
                 (B2R (B754_finite false ma ea Ha) / B2R (B754_finite false mb eb Hb))))
               (bpow radix2 emax)).
    - destruct Hc as [_ [Hf Hs]]. apply Hs.
      set (r := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m
                  (B754_finite false ma ea Ha) (B754_finite false mb eb Hb)) in *.
      destruct r; simpl in *; congruence.
    - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hc.
      unfold flt_sign, flt_div. rewrite Hc. destruct (overflow_to_inf m false); reflexivity. }
  destruct x1 as [[] | [] | | [] mx1 ex1 Hx1]; try discriminate;
  destruct y1 as [[] | [] | | [] my1 ey1 Hy1]; try discriminate;
  destruct x2 as [[] | [] | | [] mx2 ex2 Hx2]; try discriminate;
  destruct y2 as [[] | [] | | [] my2 ey2 Hy2]; try discriminate;
    try (cbn [flt_div Bdiv flt_is_nan] in Hn1; discriminate);
    try (cbn [flt_div Bdiv flt_is_nan] in Hn2; discriminate);
    try (apply flt_le_refl; try assumption; exact Hn1);
    try (match goal with |- flt_le _ ?rhs =>
           assert (HrhsI : rhs = flt_pos_inf prec emax) by reflexivity;
           rewrite HrhsI; apply flt_le_pos_inf; try assumption; exact Hn1
         end);
    try (match goal with |- flt_le ?lhs _ =>
           assert (Hlhs0 : lhs = flt_pos_zero prec emax) by reflexivity;
           rewrite Hlhs0; apply Hdiv_sign_false; assumption
         end);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnx2) Hx) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny1) Hy) as Heq; unfold flt_pos_inf, flt_inf in Heq; discriminate);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hx Hpx1) as Heq; unfold flt_pos_zero, flt_zero in Heq; discriminate);
    try (exfalso; pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hy Hpy2) as Heq; unfold flt_pos_zero, flt_zero in Heq; discriminate).
  assert (Hy1_pos : (0 < B2R (B754_finite false my1 ey1 Hy1))%R)
    by (simpl; apply F2R_gt_0; simpl; lia).
  assert (Hy2_pos : (0 < B2R (B754_finite false my2 ey2 Hy2))%R)
    by (simpl; apply F2R_gt_0; simpl; lia).
  assert (Hx1_pos : (0 <= B2R (B754_finite false mx1 ex1 Hx1))%R)
    by (simpl; pose proof (F2R_gt_0 radix2 (Float radix2 (Z.pos mx1) ex1) ltac:(simpl; lia)); lra).
  assert (Hrx : (B2R (B754_finite false mx1 ex1 Hx1) <= B2R (B754_finite false mx2 ex2 Hx2))%R)
    by (apply flt_le_B2R with (prec := prec) (emax := emax); try assumption; reflexivity).
  assert (Hry : (B2R (B754_finite false my2 ey2 Hy2) <= B2R (B754_finite false my1 ey1 Hy1))%R)
    by (apply flt_le_B2R with (prec := prec) (emax := emax); try assumption; reflexivity).
  assert (Hdiv_le : (B2R (B754_finite false mx1 ex1 Hx1) / B2R (B754_finite false my1 ey1 Hy1) <=
                     B2R (B754_finite false mx2 ex2 Hx2) / B2R (B754_finite false my2 ey2 Hy2))%R).
  { unfold Rdiv. apply Rmult_le_compat; try lra.
    - left. apply Rinv_0_lt_compat. exact Hy1_pos.
    - apply Rinv_le_contravar; assumption. }
  assert (Hdiv_fin : forall m (a b : flt prec emax),
    flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
    flt_sign prec emax a = false -> flt_sign prec emax b = false ->
    (0 <= B2R a)%R -> (0 < B2R b)%R ->
    is_flocq_rounded prec emax m (B2R a / B2R b)%R false (flt_div prec emax Hprec Hmax m a b)).
  { intros m a b Hfa Hfb Hsa Hsb Hra Hrb.
    unfold is_flocq_rounded, flt_div.
    pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m a b ltac:(lra)) as Hc.
    unfold flt_sign in Hsa, Hsb. rewrite Hsa, Hsb in Hc. simpl in Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m) (B2R a / B2R b)))
                       (bpow radix2 emax)).
    - destruct Hc as [Hr [Hf Hs]].
      unfold flt_is_finite in Hfa. rewrite Hfa in Hf.
      repeat split; try assumption. intros _.
      apply Hs.
      set (r := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m a b) in *.
      destruct r; simpl in *; congruence.
    - rewrite Rlt_bool_false.
      + exact Hc.
      + unfold Rdiv. apply Rmult_le_pos; [exact Hra | left; apply Rinv_0_lt_compat; exact Hrb]. }
  pose proof (Hdiv_fin m1 (B754_finite false mx1 ex1 Hx1) (B754_finite false my1 ey1 Hy1) eq_refl eq_refl eq_refl eq_refl Hx1_pos Hy1_pos) as Hr1.
  pose proof (Hdiv_fin m2 (B754_finite false mx2 ex2 Hx2) (B754_finite false my2 ey2 Hy2) eq_refl eq_refl eq_refl eq_refl ltac:(lra) Hy2_pos) as Hr2.
  eapply flocq_round_result_mode_le; [exact Hprec | exact Hmax | exact Hmode | exact Hr1 | exact Hr2 | exact Hdiv_le |].
  intros _ _ _. reflexivity.
Qed.

Theorem flt_sqrt_mode_le : forall prec emax Hprec Hmax m1 m2 (x y : flt prec emax),
  (m1 = mode_DN \/ m2 = mode_UP) ->
  flt_le (flt_neg_zero prec emax) x -> flt_le x y ->
  flt_le (flt_sqrt prec emax Hprec Hmax m1 x) (flt_sqrt prec emax Hprec Hmax m2 y).
Proof.
  intros prec emax Hprec Hmax m1 m2 x y Hmode Hzx Hxy.
  assert (Hzy : flt_le (flt_neg_zero prec emax) y) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hzx | exact Hxy]).
  pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
  pose proof (valid_rnd_round_mode m1) as Hvr1.
  pose proof (valid_rnd_round_mode m2) as Hvr2.
  destruct x as [[] | [] | | [] mx ex Hx];
    try (exfalso; destruct (proj1 (flt_le_rank_iff _ _ _ _ Hprec Hmax) Hzx) as [_ [_ Hr]];
         cbn [flt_neg_zero flt_zero flt_rank] in Hr;
         try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax));
         try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hx));
         lia);
    try (destruct Hzx as [_ [Hnx _]]; discriminate);
  destruct y as [[] | [] | | [] my ey Hy];
    try (exfalso; destruct (proj1 (flt_le_rank_iff _ _ _ _ Hprec Hmax) Hzy) as [_ [_ Hr]];
         cbn [flt_neg_zero flt_zero flt_rank] in Hr;
         try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax));
         try (pose proof (mag_rank_bounds prec emax my ey Hprec Hmax Hy));
         lia);
    try (destruct Hzy as [_ [Hny _]]; discriminate);
    try (exfalso; destruct (proj1 (flt_le_rank_iff _ _ _ _ Hprec Hmax) Hxy) as [_ [_ Hr]];
         cbn [flt_rank] in Hr;
         try (pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax));
         try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hx));
         try (pose proof (mag_rank_bounds prec emax my ey Hprec Hmax Hy));
         lia).
  - apply flt_le_refl; try assumption; reflexivity.
  - apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption].
  - apply flt_le_pos_inf; try assumption; reflexivity.
  - pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m2 (B754_finite false my ey Hy)) as [Hr [Hf Hs]].
    set (r := @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m2 (B754_finite false my ey Hy)) in *.
    assert (Hn : is_nan r = false) by (destruct r; simpl in *; congruence).
    specialize (Hs Hn).
    eapply flt_le_trans; [exact Hprec | exact Hmax |
      apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption] |].
    apply flt_sign_ge_pos_zero; [exact Hprec | exact Hmax | apply flt_is_finite_spec; exact Hf | exact Hs].
  - apply flt_le_refl; try assumption; reflexivity.
  - apply flt_le_pos_inf; try assumption; reflexivity.
  - pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m2 (B754_finite false my ey Hy)) as [Hr [Hf Hs]].
    set (r := @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m2 (B754_finite false my ey Hy)) in *.
    assert (Hn : is_nan r = false) by (destruct r; simpl in *; congruence).
    specialize (Hs Hn).
    apply flt_sign_ge_pos_zero; [exact Hprec | exact Hmax | apply flt_is_finite_spec; exact Hf | exact Hs].
  - apply flt_le_refl; try assumption; reflexivity.
  - pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m1 (B754_finite false mx ex Hx)) as [_ [Hf _]].
    apply flt_le_pos_inf; try assumption. apply flt_is_finite_spec; exact Hf.
  - pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m1 (B754_finite false mx ex Hx)) as [Hr1 [Hf1 Hs1]].
    pose proof (Bsqrt_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                  (prec_lt_emax_of_lt prec emax Hmax) m2 (B754_finite false my ey Hy)) as [Hr2 [Hf2 Hs2]].
    set (r2 := @Bsqrt prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m2 (B754_finite false my ey Hy)) in *.
    assert (Hn2 : is_nan r2 = false) by (destruct r2; simpl in *; congruence).
    specialize (Hs2 Hn2).
    pose proof (flt_le_B2R prec emax (B754_finite false mx ex Hx) (B754_finite false my ey Hy) Hprec Hmax eq_refl eq_refl Hxy) as Hle.
    apply B2R_le_flt_le; [exact Hprec | exact Hmax | exact Hf1 | exact Hf2 | |].
    + unfold flt_sqrt. fold r2. rewrite Hr1, Hr2.
      destruct Hmode as [-> | ->].
      * eapply Rle_trans; [apply round_mode_DN_le; assumption |
                           apply round_le; [exact Hve | exact Hvr2 | apply sqrt_le_1_alt; exact Hle]].
      * eapply Rle_trans; [apply round_le; [exact Hve | exact Hvr1 | apply sqrt_le_1_alt; exact Hle] |
                           apply round_mode_le_UP; assumption].
    + intros _ _. exact Hs2.
Qed.

Theorem flt_of_Z_mode_le : forall prec emax Hprec Hmax m1 m2 z1 z2,
  (m1 = mode_DN \/ m2 = mode_UP) ->
  z1 <= z2 ->
  flt_le (flt_of_Z prec emax Hprec Hmax m1 z1) (flt_of_Z prec emax Hprec Hmax m2 z2).
Proof.
  intros prec emax Hprec Hmax m1 m2 z1 z2 Hmode Hle.
  eapply flocq_round_result_mode_le;
    [exact Hprec | exact Hmax | exact Hmode
    | apply flt_of_Z_is_flocq_rounded
    | apply flt_of_Z_is_flocq_rounded
    | apply IZR_le; exact Hle
    | intros _ _ _; reflexivity].
Qed.

Lemma flt_prev_le : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_le (flt_prev prec emax Hprec Hmax x) x.
Proof.
  intros prec emax Hprec Hmax x Hnx.
  pose proof (flt_prev_rank prec emax Hprec Hmax x Hnx) as [Hnp Hr].
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hnx) as [Hlo _].
  apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia.
Qed.

Lemma flt_next_ge : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_le x (flt_next prec emax Hprec Hmax x).
Proof.
  intros prec emax Hprec Hmax x Hnx.
  pose proof (flt_next_rank prec emax Hprec Hmax x Hnx) as [Hnn Hr].
  pose proof (flt_rank_bounds prec emax x Hprec Hmax Hnx) as [_ Hhi].
  apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia.
Qed.


