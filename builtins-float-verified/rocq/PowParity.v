From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes.

Open Scope Z_scope.

(** * Integer and parity tests on floats.

    Upstream [pow] ([float_interval.ml:878-929]) splits the exponent interval
    into its even and its odd integers ([split_by_parity], lines 258-293) and
    tests whether it holds a finite non-integer
    ([contains_finite_noninteger], lines 378-382).  This module gives the
    extractable tests (built from [flt_ceil], [flt_trunc_to_Z], [flt_add] and
    the total order only, so that the extracted OCaml never matches on a
    float) and proves what they mean on the real value [B2R] of a float. *)

(** ------------------------------------------------------------------------- *)
(** Small integers are exact.                                                  *)
(** ------------------------------------------------------------------------- *)

Lemma generic_format_small_int : forall prec emax z,
  1 < prec -> prec < emax -> Z.abs z <= Z.pow 2 prec ->
  generic_format radix2 (SpecFloat.fexp prec emax) (IZR z).
Proof.
  intros prec emax z Hp Hm Hz.
  assert (Hprec : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
  change (SpecFloat.fexp prec emax) with (FLT_exp (SpecFloat.emin prec emax) prec).
  unfold SpecFloat.emin.
  pose proof (zpow2_pos (prec - 1) ltac:(lia)) as Hh.
  assert (H2 : Z.pow 2 prec = 2 * Z.pow 2 (prec - 1)).
  { replace prec with ((prec - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. lia. }
  destruct (Z.eq_dec (Z.abs z) (Z.pow 2 prec)) as [Heq | Hne].
  - apply generic_format_FLT.
    apply (FLT_spec radix2 _ prec _ (Float radix2 (Z.sgn z * Z.pow 2 (prec - 1)) 1)).
    + unfold F2R. cbn [Fnum Fexp].
      change (bpow radix2 1) with (IZR 2). rewrite <- (mult_IZR _ 2). apply f_equal.
      destruct (Z.sgn_spec z) as [[Hz0 E] | [[Hz0 E] | [Hz0 E]]]; rewrite E; lia.
    + cbn [Fnum]. try change (Zpower radix2 prec) with (Z.pow 2 prec).
      destruct (Z.sgn_spec z) as [[_ ->] | [[_ ->] | [_ ->]]]; lia.
    + cbn [Fexp]. lia.
  - apply generic_format_FLT.
    apply (FLT_spec radix2 _ prec _ (Float radix2 z 0)).
    + unfold F2R. cbn [Fnum Fexp bpow]. lra.
    + cbn [Fnum]. try change (Zpower radix2 prec) with (Z.pow 2 prec). lia.
    + cbn [Fexp]. lia.
Qed.

Lemma bpow_prec_lt_emax : forall prec emax,
  1 < prec -> prec < emax -> (IZR (Z.pow 2 prec) < bpow radix2 emax)%R.
Proof.
  intros prec emax Hp Hm.
  rewrite <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia.
  apply bpow_lt. exact Hm.
Qed.

Lemma rounded_small_int : forall prec emax m z sz (x : flt prec emax),
  1 < prec -> prec < emax -> Z.abs z <= Z.pow 2 prec ->
  is_flocq_rounded prec emax m (IZR z) sz x ->
  B2R x = IZR z /\ flt_is_finite prec emax x = true.
Proof.
  intros prec emax m z sz x Hp Hm Hz H. unfold is_flocq_rounded in H.
  pose proof (valid_exp_fexp prec emax Hp Hm) as Hv.
  rewrite round_generic in H by (try apply valid_rnd_round_mode; apply generic_format_small_int; assumption).
  rewrite Rlt_bool_true in H.
  - destruct H as [H1 [H2 _]]. split; assumption.
  - rewrite <- abs_IZR. eapply Rle_lt_trans; [apply IZR_le; exact Hz |].
    apply bpow_prec_lt_emax; assumption.
Qed.

Lemma flt_of_Z_exact : forall prec emax Hp Hm z,
  Z.abs z <= Z.pow 2 prec ->
  B2R (flt_of_Z prec emax Hp Hm mode_NE z) = IZR z /\
  flt_is_finite prec emax (flt_of_Z prec emax Hp Hm mode_NE z) = true.
Proof.
  intros prec emax Hp Hm z Hz.
  eapply rounded_small_int; [exact Hp | exact Hm | exact Hz | apply flt_of_Z_is_flocq_rounded].
Qed.

Lemma flt_add_exact : forall prec emax Hp Hm (u v : flt prec emax) z,
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  (B2R u + B2R v = IZR z)%R -> Z.abs z <= Z.pow 2 prec ->
  B2R (flt_add prec emax Hp Hm mode_NE u v) = IZR z /\
  flt_is_finite prec emax (flt_add prec emax Hp Hm mode_NE u v) = true.
Proof.
  intros prec emax Hp Hm u v z Hu Hv Hs Hz.
  pose proof (Bplus_is_flocq_rounded prec emax Hp Hm mode_NE u v Hu Hv) as H.
  cbv zeta in H. rewrite Hs in H.
  eapply rounded_small_int; [exact Hp | exact Hm | exact Hz | exact H].
Qed.

Lemma flt_neg_B2R : forall prec emax (x : flt prec emax),
  B2R (flt_neg prec emax x) = (- B2R x)%R.
Proof. intros. unfold flt_neg. apply B2R_Bopp. Qed.

Lemma flt_neg_finite : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax (flt_neg prec emax x) = flt_is_finite prec emax x.
Proof. intros prec emax [] ; reflexivity. Qed.

Lemma flt_sub_exact : forall prec emax Hp Hm (u v : flt prec emax) z,
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  (B2R u - B2R v = IZR z)%R -> Z.abs z <= Z.pow 2 prec ->
  B2R (flt_sub prec emax Hp Hm mode_NE u v) = IZR z /\
  flt_is_finite prec emax (flt_sub prec emax Hp Hm mode_NE u v) = true.
Proof.
  intros prec emax Hp Hm u v z Hu Hv Hs Hz. rewrite flt_sub_eq_add_neg.
  apply flt_add_exact; try assumption.
  - rewrite flt_neg_finite. exact Hv.
  - rewrite flt_neg_B2R. lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** Integer floats.                                                            *)
(** ------------------------------------------------------------------------- *)

(** Integer value of a finite integer float (0 elsewhere). *)
Definition flt_int_val (prec emax : Z) (x : flt prec emax) : Z :=
  match flt_trunc_to_Z prec emax x with Some z => z | None => 0 end.

(** [x] is a finite integer ([F.ceil x = x]). *)
Definition flt_is_int (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : bool :=
  flt_is_finite prec emax x && flt_eqb prec emax (flt_ceil prec emax Hprec Hmax x) x.

(** [x] is an odd integer (upstream [is_odd], float_interval.ml:253-256). *)
Definition flt_is_odd (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : bool :=
  flt_is_int prec emax Hprec Hmax x && Z.eqb (Z.modulo (flt_int_val prec emax x) 2) 1.

(** [x] is an even integer or an infinity: the exponents on which upstream
    considers [pow] of a negative base monotone with a non-negative result. *)
Definition flt_is_even_inf (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : bool :=
  flt_is_inf prec emax x ||
  (flt_is_int prec emax Hprec Hmax x && negb (flt_is_odd prec emax Hprec Hmax x)).

Lemma flt_of_small_nonneg_Z_B2R : forall prec emax Hp Hm s q,
  1 <= q < Z.pow 2 prec ->
  B2R (flt_of_small_nonneg_Z prec emax Hp Hm s q) = IZR (cond_Zopp s q) /\
  flt_is_finite prec emax (flt_of_small_nonneg_Z prec emax Hp Hm s q) = true /\
  Bsign (flt_of_small_nonneg_Z prec emax Hp Hm s q) = s.
Proof.
  intros prec emax Hp Hm s q [Hq1 Hq2]. unfold flt_of_small_nonneg_Z.
  destruct (Z_le_gt_dec 1 q) as [H1 | H1]; [| lia].
  destruct (Z_lt_ge_dec q (Z.pow 2 prec)) as [H2 | H2]; [| lia].
  cbn [B2R Bsign flt_is_finite is_finite]. split; [| split; reflexivity].
  set (p := Zdigits radix2 q).
  assert (Hpp : p <= prec) by (apply zdigits2_le_iff; lia).
  pose proof (zpow2_pos (prec - p) ltac:(lia)) as Hk.
  rewrite Z2Pos.id by nia.
  unfold F2R. cbn [Fnum Fexp].
  assert (E : cond_Zopp s (q * Z.pow 2 (prec - p)) = cond_Zopp s q * Z.pow 2 (prec - p))
    by (destruct s; simpl; lia).
  rewrite E, mult_IZR, <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia.
  rewrite Rmult_assoc, <- bpow_plus. replace (prec - p + (p - prec)) with 0 by lia.
  simpl. lra.
Qed.

Lemma B2R_finite_val : forall prec emax s m e H,
  B2R (@B754_finite prec emax s m e H) = (IZR (cond_Zopp s (Z.pos m)) * bpow radix2 e)%R.
Proof. reflexivity. Qed.

Lemma int_val_finite : forall prec emax s m e H,
  flt_int_val prec emax (@B754_finite prec emax s m e H) =
  cond_Zopp s (scaled_int_val m e).
Proof.
  intros. unfold flt_int_val. cbn [flt_trunc_to_Z]. rewrite flt_trunc_to_Z_mag_eq.
  destruct s; reflexivity.
Qed.

(** A finite float whose value is the integer [z] has integer value [z]. *)
Lemma flt_int_val_of_B2R : forall prec emax (x : flt prec emax) z,
  flt_is_finite prec emax x = true -> B2R x = IZR z -> flt_int_val prec emax x = z.
Proof.
  intros prec emax x z Hf Hx.
  destruct x as [s | s | | s m e H]; try discriminate.
  - simpl in Hx. apply eq_IZR in Hx. subst z. reflexivity.
  - rewrite int_val_finite. rewrite B2R_finite_val in Hx. unfold scaled_int_val.
    destruct (Z.leb_spec 0 e) as [He | He].
    + rewrite <- (IZR_Zpower radix2 e He), <- mult_IZR, zpower_radix2_eq in Hx by lia.
      apply eq_IZR in Hx. rewrite <- Hx. destruct s; cbn [cond_Zopp]; ring.
    + set (d := Z.pow 2 (- e)).
      assert (Hd : 0 < d) by (apply zpow2_pos; lia).
      assert (Hm : cond_Zopp s (Z.pos m) = z * d).
      { apply eq_IZR. rewrite mult_IZR. unfold d. rewrite <- zpower_radix2_eq by lia.
        rewrite IZR_Zpower by lia. rewrite <- Hx, Rmult_assoc, <- bpow_plus.
        replace (e + - e) with 0 by lia. simpl. lra. }
      destruct s; simpl in Hm |- *.
      * replace (Z.pos m) with ((- z) * d) by lia. rewrite Z.div_mul by lia. lia.
      * rewrite Hm, Z.div_mul by lia. reflexivity.
Qed.

Lemma round_int_mag_exact : forall rm s q d, 0 < d -> round_int_mag rm s q 0 d = q.
Proof.
  intros [] [] q d Hd; unfold round_int_mag; simpl; try reflexivity.
  - destruct (Z.leb_spec d 0); lia.
  - destruct (Z.leb_spec d 0); lia.
Qed.

(** Rounding to an integral value leaves an integer float unchanged. *)
Lemma flt_round_integral_of_int : forall prec emax Hp Hm rm (x : flt prec emax) z,
  flt_is_finite prec emax x = true -> B2R x = IZR z ->
  flt_round_integral prec emax Hp Hm rm x = x.
Proof.
  intros prec emax Hp Hm rm x z Hf Hx.
  destruct x as [s | s | | s m e H]; try discriminate; [reflexivity |].
  unfold flt_round_integral.
  destruct (Z.leb_spec 0 e) as [He | He]; [reflexivity |].
  set (d := Z.pow 2 (- e)).
  assert (Hd : 0 < d) by (apply zpow2_pos; lia).
  rewrite B2R_finite_val in Hx.
  assert (Hm' : cond_Zopp s (Z.pos m) = z * d).
  { apply eq_IZR. rewrite mult_IZR. unfold d. rewrite <- zpower_radix2_eq by lia.
    rewrite IZR_Zpower by lia. rewrite <- Hx, Rmult_assoc, <- bpow_plus.
    replace (e + - e) with 0 by lia. simpl. lra. }
  assert (Hmd : Z.pos m = Z.abs z * d) by (destruct s; simpl in Hm'; lia).
  pose proof (flt_round_integral_small_bound prec emax rm s m e Hp Hm H He) as Hb.
  cbv zeta in Hb. fold d in Hb.
  rewrite Hmd, Z.mod_mul, Z.div_mul in Hb |- * by lia.
  rewrite round_int_mag_exact in Hb |- * by exact Hd.
  assert (Hz1 : 1 <= Z.abs z) by nia.
  destruct (flt_of_small_nonneg_Z_B2R prec emax Hp Hm s (Z.abs z) (conj Hz1 (proj2 Hb)))
    as [V [F S]].
  apply B2R_Bsign_inj; [exact F | reflexivity | |].
  - rewrite V, B2R_finite_val. rewrite Hm'. destruct s; simpl in Hm' |- *.
    + replace (- Z.abs z) with z by lia. rewrite mult_IZR. unfold d.
      rewrite <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia.
      rewrite Rmult_assoc, <- bpow_plus. replace (- e + e) with 0 by lia. simpl. lra.
    + replace (Z.abs z) with z by lia. rewrite mult_IZR. unfold d.
      rewrite <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia.
      rewrite Rmult_assoc, <- bpow_plus. replace (- e + e) with 0 by lia. simpl. lra.
  - rewrite S. reflexivity.
Qed.

(** The result of rounding a finite float to an integral value is a finite
    integer float. *)
Lemma flt_round_integral_is_int_val : forall prec emax Hp Hm rm (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax (flt_round_integral prec emax Hp Hm rm x) = true /\
  B2R (flt_round_integral prec emax Hp Hm rm x) =
  IZR (flt_int_val prec emax (flt_round_integral prec emax Hp Hm rm x)).
Proof.
  intros prec emax Hp Hm rm x Hf.
  assert (Gen : forall y : flt prec emax, flt_is_finite prec emax y = true ->
            (exists z, B2R y = IZR z) ->
            flt_is_finite prec emax y = true /\ B2R y = IZR (flt_int_val prec emax y)).
  { intros y Hy [z Hz]. split; [exact Hy |]. rewrite (flt_int_val_of_B2R prec emax y z Hy Hz). exact Hz. }
  apply Gen.
  - destruct x as [s | s | | s m e H]; try discriminate; [reflexivity |].
    unfold flt_round_integral. destruct (Z.leb 0 e) eqn:He; [reflexivity |].
    apply Z.leb_gt in He.
    pose proof (flt_round_integral_small_bound prec emax rm s m e Hp Hm H He) as Hb. cbv zeta in Hb.
    set (q := round_int_mag rm s _ _ _) in *.
    destruct (Z_le_gt_dec 1 q) as [Hq | Hq].
    + exact (proj1 (proj2 (flt_of_small_nonneg_Z_B2R prec emax Hp Hm s q (conj Hq (proj2 Hb))))).
    + unfold flt_of_small_nonneg_Z. destruct (Z_le_gt_dec 1 q); [lia | reflexivity].
  - destruct x as [s | s | | s m e H]; try discriminate; [exists 0; reflexivity |].
    unfold flt_round_integral. destruct (Z.leb 0 e) eqn:He.
    + apply Z.leb_le in He. exists (cond_Zopp s (Z.pos m) * Z.pow 2 e).
      rewrite B2R_finite_val, mult_IZR, <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia. reflexivity.
    + apply Z.leb_gt in He.
      pose proof (flt_round_integral_small_bound prec emax rm s m e Hp Hm H He) as Hb. cbv zeta in Hb.
      set (q := round_int_mag rm s _ _ _) in *.
      destruct (Z_le_gt_dec 1 q) as [Hq | Hq].
      * exists (cond_Zopp s q).
        exact (proj1 (flt_of_small_nonneg_Z_B2R prec emax Hp Hm s q (conj Hq (proj2 Hb)))).
      * exists 0. unfold flt_of_small_nonneg_Z. destruct (Z_le_gt_dec 1 q); [lia | reflexivity].
Qed.

Lemma flt_is_int_spec : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_int prec emax Hp Hm x = true <->
  flt_is_finite prec emax x = true /\ B2R x = IZR (flt_int_val prec emax x).
Proof.
  intros prec emax Hp Hm x. unfold flt_is_int. split.
  - intro H. apply andb_true_iff in H as [Hf He].
    apply (flt_eqb_eq prec emax _ _ Hp Hm) in He.
    pose proof (flt_round_integral_is_int_val prec emax Hp Hm IRM_Ceil x Hf) as [_ V].
    unfold flt_ceil in He. rewrite He in V. split; assumption.
  - intros [Hf Hx]. rewrite Hf. simpl.
    unfold flt_ceil. rewrite (flt_round_integral_of_int prec emax Hp Hm IRM_Ceil x _ Hf Hx).
    apply flt_eqb_eq; [exact Hp | exact Hm | reflexivity].
Qed.

Lemma flt_is_int_of_B2R : forall prec emax Hp Hm (x : flt prec emax) z,
  flt_is_finite prec emax x = true -> B2R x = IZR z ->
  flt_is_int prec emax Hp Hm x = true /\ flt_int_val prec emax x = z.
Proof.
  intros prec emax Hp Hm x z Hf Hx.
  pose proof (flt_int_val_of_B2R prec emax x z Hf Hx) as E.
  split; [| exact E]. apply flt_is_int_spec. rewrite E. split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** Constants and comparison of integer floats.                                *)
(** ------------------------------------------------------------------------- *)

(** [Cst.max_odd_integer] (2^53 - 1, 2^24 - 1). *)
Definition f_max_odd (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  flt_of_Z prec emax Hprec Hmax mode_NE (Z.pow 2 prec - 1).

(** [Cst.ceil_of_max_non_integer] (2^52, 2^23). *)
Definition f_half_int (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  flt_of_Z prec emax Hprec Hmax mode_NE (Z.pow 2 (prec - 1)).

Lemma pow2_split : forall prec, 1 < prec ->
  0 < Z.pow 2 (prec - 1) /\ Z.pow 2 prec = 2 * Z.pow 2 (prec - 1).
Proof.
  intros prec Hp. split; [apply zpow2_pos; lia |].
  replace prec with ((prec - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma f_one_val : forall prec emax Hp Hm,
  B2R (f_one prec emax Hp Hm) = 1%R /\ flt_is_finite prec emax (f_one prec emax Hp Hm) = true.
Proof.
  intros. unfold f_one. pose proof (pow2_split prec Hp).
  apply (flt_of_Z_exact prec emax Hp Hm 1). simpl. lia.
Qed.

Lemma f_max_odd_val : forall prec emax Hp Hm,
  B2R (f_max_odd prec emax Hp Hm) = IZR (Z.pow 2 prec - 1) /\
  flt_is_finite prec emax (f_max_odd prec emax Hp Hm) = true.
Proof.
  intros. unfold f_max_odd. pose proof (pow2_split prec Hp).
  apply flt_of_Z_exact. lia.
Qed.

Lemma f_half_int_val : forall prec emax Hp Hm,
  B2R (f_half_int prec emax Hp Hm) = IZR (Z.pow 2 (prec - 1)) /\
  flt_is_finite prec emax (f_half_int prec emax Hp Hm) = true.
Proof.
  intros. unfold f_half_int. pose proof (pow2_split prec Hp).
  apply flt_of_Z_exact. lia.
Qed.

Lemma finite_not_nan : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true -> flt_is_nan prec emax x = false.
Proof. intros prec emax x H. apply flt_is_finite_spec in H. tauto. Qed.

Lemma finite_not_inf : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true -> flt_is_inf prec emax x = false.
Proof. intros prec emax x H. apply flt_is_finite_spec in H. tauto. Qed.

(** Two finite floats ordered by value are ordered, but for the two zeros. *)
Lemma val_le_flt_le : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  (B2R u <= B2R v)%R ->
  flt_le u v \/ (B2R u = 0 /\ B2R v = 0)%R.
Proof.
  intros prec emax u v Hp Hm Hu Hv Huv.
  destruct (Rle_lt_or_eq_dec _ _ Huv) as [Hlt | Heq].
  - left. apply flt_lt_le_weak; [exact Hp | exact Hm |]. apply B2R_lt_flt_lt; assumption.
  - destruct (Req_dec (B2R u) 0) as [Hz | Hz]; [right; lra |].
    left. apply B2R_le_flt_le; try assumption. intro. contradiction.
Qed.

Lemma val_lt_flt_le : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  (B2R u < B2R v)%R -> flt_le u v.
Proof.
  intros. apply flt_lt_le_weak; [assumption | assumption |]. apply B2R_lt_flt_lt; assumption.
Qed.

Lemma val_ne0_flt_le : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  (B2R u <= B2R v)%R -> (B2R u <> 0 \/ B2R v <> 0)%R -> flt_le u v.
Proof.
  intros prec emax u v Hp Hm Hu Hv Huv Hz.
  destruct (val_le_flt_le prec emax u v Hp Hm Hu Hv Huv) as [H | [H1 H2]]; [exact H |].
  exfalso. destruct Hz; contradiction.
Qed.

(** ------------------------------------------------------------------------- *)
(** Zeros, odd and even integers.                                              *)
(** ------------------------------------------------------------------------- *)

Lemma is_zero_cases : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  is_zero_flt prec emax x = true -> x = flt_pos_zero prec emax \/ x = flt_neg_zero prec emax.
Proof.
  intros prec emax x Hp Hm H. unfold is_zero_flt in H. apply orb_true_iff in H.
  destruct H as [H | H]; apply (flt_eqb_eq prec emax _ _ Hp Hm) in H; [left | right]; exact H.
Qed.

Lemma zero_int : forall prec emax Hp Hm (x : flt prec emax),
  is_zero_flt prec emax x = true ->
  flt_is_int prec emax Hp Hm x = true /\ flt_int_val prec emax x = 0 /\
  flt_is_finite prec emax x = true /\ B2R x = 0%R.
Proof.
  intros prec emax Hp Hm x H.
  destruct (is_zero_cases prec emax x Hp Hm H) as [-> | ->].
  - destruct (flt_is_int_of_B2R prec emax Hp Hm (flt_pos_zero prec emax) 0
      (ltac:(reflexivity)) (ltac:(reflexivity))) as [I V].
    repeat split; try assumption; reflexivity.
  - destruct (flt_is_int_of_B2R prec emax Hp Hm (flt_neg_zero prec emax) 0
      (ltac:(reflexivity)) (ltac:(reflexivity))) as [I V].
    repeat split; try assumption; reflexivity.
Qed.

Lemma B2R_zero_is_zero : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true -> B2R x = 0%R -> is_zero_flt prec emax x = true.
Proof.
  intros prec emax x Hf H. apply (B2R_zero_iff prec emax x Hf) in H.
  destruct H as [-> | ->]; reflexivity.
Qed.

Lemma odd_spec : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_odd prec emax Hp Hm x = true <->
  flt_is_int prec emax Hp Hm x = true /\ Z.odd (flt_int_val prec emax x) = true.
Proof.
  intros. unfold flt_is_odd. rewrite andb_true_iff, Z.eqb_eq, Zmod_odd.
  destruct (Z.odd _); intuition discriminate.
Qed.

Lemma odd_int : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_odd prec emax Hp Hm x = true -> flt_is_int prec emax Hp Hm x = true.
Proof. intros. apply odd_spec in H. tauto. Qed.

Lemma zero_not_odd : forall prec emax Hp Hm (x : flt prec emax),
  is_zero_flt prec emax x = true -> flt_is_odd prec emax Hp Hm x = false.
Proof.
  intros prec emax Hp Hm x H. destruct (zero_int prec emax Hp Hm x H) as [_ [V _]].
  destruct (flt_is_odd prec emax Hp Hm x) eqn:E; [| reflexivity].
  apply odd_spec in E. rewrite V in E. destruct E as [_ E]. discriminate.
Qed.

Lemma even_of_int : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_int prec emax Hp Hm x = true -> flt_is_odd prec emax Hp Hm x = false ->
  flt_is_even_inf prec emax Hp Hm x = true.
Proof.
  intros prec emax Hp Hm x H1 H2. unfold flt_is_even_inf. rewrite H1, H2. apply orb_true_r.
Qed.

Lemma zero_even : forall prec emax Hp Hm (x : flt prec emax),
  is_zero_flt prec emax x = true -> flt_is_even_inf prec emax Hp Hm x = true.
Proof.
  intros. apply even_of_int; [apply zero_int; exact H | apply zero_not_odd; exact H].
Qed.

Lemma inf_even : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_inf prec emax x = true -> flt_is_even_inf prec emax Hp Hm x = true.
Proof. intros. unfold flt_is_even_inf. rewrite H. reflexivity. Qed.

Lemma even_inf_cases : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_even_inf prec emax Hp Hm x = true ->
  flt_is_inf prec emax x = true \/
  (flt_is_int prec emax Hp Hm x = true /\ flt_is_odd prec emax Hp Hm x = false).
Proof.
  intros prec emax Hp Hm x H. unfold flt_is_even_inf in H.
  apply orb_true_iff in H. destruct H as [H | H]; [left; exact H | right].
  apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H2. tauto.
Qed.

(** Value of an integer float, and of [b + 1] / [e - 1] when exact. *)
Lemma int_val_B2R : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_int prec emax Hp Hm x = true ->
  flt_is_finite prec emax x = true /\ B2R x = IZR (flt_int_val prec emax x).
Proof. intros. apply (proj1 (flt_is_int_spec prec emax Hp Hm x)). exact H. Qed.

Lemma add_one_exact : forall prec emax Hp Hm (b : flt prec emax),
  flt_is_int prec emax Hp Hm b = true ->
  Z.abs (flt_int_val prec emax b + 1) <= Z.pow 2 prec ->
  let s := flt_add prec emax Hp Hm mode_NE b (f_one prec emax Hp Hm) in
  flt_is_int prec emax Hp Hm s = true /\ flt_int_val prec emax s = flt_int_val prec emax b + 1 /\
  flt_is_finite prec emax s = true /\ B2R s = IZR (flt_int_val prec emax b + 1).
Proof.
  intros prec emax Hp Hm b Hb Hz s.
  destruct (int_val_B2R prec emax Hp Hm b Hb) as [Fb Vb].
  destruct (f_one_val prec emax Hp Hm) as [V1 F1].
  destruct (flt_add_exact prec emax Hp Hm b (f_one prec emax Hp Hm) (flt_int_val prec emax b + 1) Fb F1)
    as [Vs Fs]; [rewrite Vb, V1, plus_IZR; reflexivity | exact Hz |].
  fold s in Vs, Fs.
  destruct (flt_is_int_of_B2R prec emax Hp Hm s _ Fs Vs) as [I E]. tauto.
Qed.

Lemma sub_one_exact : forall prec emax Hp Hm (e : flt prec emax),
  flt_is_int prec emax Hp Hm e = true ->
  Z.abs (flt_int_val prec emax e - 1) <= Z.pow 2 prec ->
  let s := flt_sub prec emax Hp Hm mode_NE e (f_one prec emax Hp Hm) in
  flt_is_int prec emax Hp Hm s = true /\ flt_int_val prec emax s = flt_int_val prec emax e - 1 /\
  flt_is_finite prec emax s = true /\ B2R s = IZR (flt_int_val prec emax e - 1).
Proof.
  intros prec emax Hp Hm e He Hz s.
  destruct (int_val_B2R prec emax Hp Hm e He) as [Fe Ve].
  destruct (f_one_val prec emax Hp Hm) as [V1 F1].
  destruct (flt_sub_exact prec emax Hp Hm e (f_one prec emax Hp Hm) (flt_int_val prec emax e - 1) Fe F1)
    as [Vs Fs]; [rewrite Ve, V1, minus_IZR; reflexivity | exact Hz |].
  fold s in Vs, Fs.
  destruct (flt_is_int_of_B2R prec emax Hp Hm s _ Fs Vs) as [I E]. tauto.
Qed.

(** An integer float of magnitude at least 2^prec is even; an odd one is
    below [Cst.max_odd_integer] in magnitude. *)
Lemma int_big_even : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_int prec emax Hp Hm x = true ->
  Z.pow 2 prec <= Z.abs (flt_int_val prec emax x) ->
  Z.odd (flt_int_val prec emax x) = false.
Proof.
  intros prec emax Hp Hm x Hi Hbig.
  destruct (int_val_B2R prec emax Hp Hm x Hi) as [Hf _].
  pose proof (pow2_split prec Hp) as [Hh H2].
  destruct x as [s | s | | s m e H]; try discriminate.
  - simpl in Hbig. lia.
  - rewrite int_val_finite in Hbig |- *.
    pose proof (bounded_elim prec emax m e Hp Hm H) as [_ [Hmb _]].
    unfold scaled_int_val in Hbig |- *.
    destruct (Z.leb_spec 0 e) as [He | He].
    + destruct (Z.eq_dec e 0) as [-> | He0].
      * simpl in Hbig. destruct s; simpl in Hbig; lia.
      * replace (Z.pow 2 e) with (2 * Z.pow 2 (e - 1))
          by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
        replace (Z.pos m * (2 * Z.pow 2 (e - 1))) with (2 * (Z.pos m * Z.pow 2 (e - 1))) by ring.
        destruct s; cbn [cond_Zopp]; [rewrite Z.odd_opp |]; rewrite Z.odd_mul; reflexivity.
    + set (d := Z.pow 2 (- e)) in *.
      assert (Hd : 1 <= d) by (pose proof (zpow2_pos (- e) ltac:(lia)); unfold d; lia).
      assert (Hq : 0 <= Z.pos m / d <= Z.pos m).
      { split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia]. }
      destruct s; cbn [cond_Zopp] in Hbig; lia.
Qed.

Lemma odd_small : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_odd prec emax Hp Hm x = true ->
  Z.abs (flt_int_val prec emax x) <= Z.pow 2 prec - 1.
Proof.
  intros prec emax Hp Hm x H. apply odd_spec in H as [Hi Ho].
  destruct (Z_lt_le_dec (Z.abs (flt_int_val prec emax x)) (Z.pow 2 prec)) as [Hl | Hl]; [lia |].
  rewrite (int_big_even prec emax Hp Hm x Hi Hl) in Ho. discriminate.
Qed.

(** A finite float of magnitude at least 2^(prec-1) is an integer. *)
Lemma big_is_int : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  (IZR (Z.pow 2 (prec - 1)) <= Rabs (B2R x))%R ->
  flt_is_int prec emax Hp Hm x = true.
Proof.
  intros prec emax Hp Hm x Hf Hbig.
  pose proof (pow2_split prec Hp) as [Hh H2].
  destruct x as [s | s | | s m e H]; try discriminate.
  - simpl in Hbig. rewrite Rabs_R0 in Hbig. apply le_IZR in Hbig. lia.
  - pose proof (bounded_elim prec emax m e Hp Hm H) as [_ [Hmb _]].
    destruct (Z.leb_spec 0 e) as [He | He].
    + apply (flt_is_int_of_B2R prec emax Hp Hm _ (cond_Zopp s (Z.pos m) * Z.pow 2 e) Hf).
      rewrite B2R_finite_val, mult_IZR, <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia.
      reflexivity.
    + exfalso. rewrite B2R_finite_val, Rabs_mult, (Rabs_pos_eq (bpow radix2 e)) in Hbig
        by apply bpow_ge_0.
      assert (Ha : Rabs (IZR (cond_Zopp s (Z.pos m))) = IZR (Z.pos m))
        by (rewrite <- abs_IZR; f_equal; destruct s; simpl; lia).
      rewrite Ha in Hbig.
      assert (Hb : (bpow radix2 e <= / 2)%R).
      { replace (/ 2)%R with (bpow radix2 (-1)) by (simpl; lra). apply bpow_le. lia. }
      assert (Hm2 : (IZR (Z.pos m) < 2 * IZR (Z.pow 2 (prec - 1)))%R)
        by (rewrite <- mult_IZR; apply IZR_lt; lia).
      assert (Hpos : (0 < IZR (Z.pos m))%R) by (apply IZR_lt; lia).
      assert (IZR (Z.pos m) * bpow radix2 e <= IZR (Z.pos m) * / 2)%R
        by (apply Rmult_le_compat_l; lra).
      lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** Rounding to an integral value ([F.ceil], [F.floor]).                       *)
(** ------------------------------------------------------------------------- *)

Lemma round_integral_int_or_inf : forall prec emax Hp Hm rm (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_int prec emax Hp Hm (flt_round_integral prec emax Hp Hm rm x) = true \/
  flt_is_inf prec emax (flt_round_integral prec emax Hp Hm rm x) = true.
Proof.
  intros prec emax Hp Hm rm x Hn.
  destruct (flt_is_finite prec emax x) eqn:Hf.
  - left. apply flt_is_int_spec. apply flt_round_integral_is_int_val. exact Hf.
  - right. destruct x as [s | s | | s m e H]; try discriminate; reflexivity.
Qed.

Lemma round_integral_fix : forall prec emax Hp Hm rm (y : flt prec emax),
  flt_is_int prec emax Hp Hm y = true \/ flt_is_inf prec emax y = true ->
  flt_round_integral prec emax Hp Hm rm y = y.
Proof.
  intros prec emax Hp Hm rm y [H | H].
  - apply flt_is_int_spec in H as [Hf Hv]. apply (flt_round_integral_of_int prec emax Hp Hm rm y _ Hf Hv).
  - destruct y as [s | s | | s m e H']; try discriminate; reflexivity.
Qed.

Lemma ceil_le_int : forall prec emax Hp Hm (yb y : flt prec emax),
  flt_le yb y -> flt_is_int prec emax Hp Hm y = true \/ flt_is_inf prec emax y = true ->
  flt_le (flt_ceil prec emax Hp Hm yb) y.
Proof.
  intros prec emax Hp Hm yb y Hle Hy.
  pose proof (flt_ceil_mono prec emax Hp Hm yb y Hle) as H.
  unfold flt_ceil in H at 2. rewrite (round_integral_fix prec emax Hp Hm IRM_Ceil y Hy) in H. exact H.
Qed.

Lemma int_le_floor : forall prec emax Hp Hm (y ye : flt prec emax),
  flt_le y ye -> flt_is_int prec emax Hp Hm y = true \/ flt_is_inf prec emax y = true ->
  flt_le y (flt_floor prec emax Hp Hm ye).
Proof.
  intros prec emax Hp Hm y ye Hle Hy.
  pose proof (flt_floor_mono prec emax Hp Hm y ye Hle) as H.
  unfold flt_floor in H at 1. rewrite (round_integral_fix prec emax Hp Hm IRM_Floor y Hy) in H. exact H.
Qed.

(** ------------------------------------------------------------------------- *)
(** IEEE comparisons ([Cmp.equal_ieee], [Cmp.lt_ieee]: -0 = +0).              *)
(** ------------------------------------------------------------------------- *)

Definition flt_eq_ieee (prec emax : Z) (x y : flt prec emax) : bool :=
  flt_eqb prec emax x y || (is_zero_flt prec emax x && is_zero_flt prec emax y).

Definition flt_lt_ieee (prec emax : Z) (x y : flt prec emax) : bool :=
  flt_ltb prec emax x y && negb (is_zero_flt prec emax x && is_zero_flt prec emax y).

Lemma lt_ieee_of_le : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax -> flt_le u v -> flt_lt_ieee prec emax v u = false.
Proof.
  intros prec emax u v Hp Hm H. unfold flt_lt_ieee. rewrite flt_ltb_rank by assumption.
  apply (flt_le_rank prec emax _ _ Hp Hm) in H as [_ [_ H]].
  replace (flt_rank prec emax v <? flt_rank prec emax u) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma lt_ieee_false : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax u = false -> flt_is_nan prec emax v = false ->
  flt_lt_ieee prec emax u v = false ->
  flt_le v u \/ (is_zero_flt prec emax u = true /\ is_zero_flt prec emax v = true).
Proof.
  intros prec emax u v Hp Hm Hu Hv H. unfold flt_lt_ieee in H.
  destruct (flt_ltb prec emax u v) eqn:E.
  - right. simpl in H. apply negb_false_iff, andb_true_iff in H. exact H.
  - left. rewrite flt_ltb_rank in E by assumption. apply Z.ltb_ge in E.
    apply (flt_le_rank prec emax _ _ Hp Hm). repeat split; assumption.
Qed.

Lemma eq_ieee_squeeze : forall prec emax (b e y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_eq_ieee prec emax b e = true -> flt_le b y -> flt_le y e ->
  (y = b /\ e = b) \/
  (is_zero_flt prec emax b = true /\ is_zero_flt prec emax e = true /\ is_zero_flt prec emax y = true).
Proof.
  intros prec emax b e y Hp Hm H Hb He. unfold flt_eq_ieee in H. apply orb_true_iff in H.
  destruct H as [H | H].
  - left. apply (flt_eqb_eq prec emax _ _ Hp Hm) in H. subst e.
    split; [apply flt_le_antisym; assumption | reflexivity].
  - right. apply andb_true_iff in H as [Zb Ze]. split; [exact Zb | split; [exact Ze |]].
    rewrite rank_is_zero in Zb, Ze |- * by assumption.
    apply (flt_le_rank prec emax _ _ Hp Hm) in Hb as [_ [_ Hb]].
    apply (flt_le_rank prec emax _ _ Hp Hm) in He as [_ [_ He]].
    apply orb_true_iff in Zb, Ze. apply orb_true_iff.
    destruct Zb as [Zb | Zb]; destruct Ze as [Ze | Ze]; apply Z.eqb_eq in Zb, Ze;
      destruct (Z.eq_dec (flt_rank prec emax y) 1); [left | right | left | right | left | right | left | right];
      apply Z.eqb_eq; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** [split_by_parity] (float_interval.ml:258-293).                             *)
(** ------------------------------------------------------------------------- *)

Definition split_by_parity (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (yb ye : flt prec emax)
  : option (flt prec emax * flt prec emax) * option (flt prec emax * flt prec emax) :=
  let b := flt_ceil prec emax Hprec Hmax yb in
  let e := flt_floor prec emax Hprec Hmax ye in
  if flt_lt_ieee prec emax e b then (None, None)
  else if flt_eq_ieee prec emax b e then
    if flt_is_odd prec emax Hprec Hmax b then (None, Some (b, e)) else (Some (b, e), None)
  else
    let one := f_one prec emax Hprec Hmax in
    let mo := f_max_odd prec emax Hprec Hmax in
    let ob := flt_is_odd prec emax Hprec Hmax b in
    let oe := flt_is_odd prec emax Hprec Hmax e in
    let min_even := if ob then flt_add prec emax Hprec Hmax mode_NE b one else b in
    let min_odd := if ob then b
                   else flt_max prec emax (flt_neg prec emax mo) (flt_add prec emax Hprec Hmax mode_NE b one) in
    let max_even := if oe then flt_sub prec emax Hprec Hmax mode_NE e one else e in
    let max_odd := if oe then e
                   else flt_min prec emax mo (flt_sub prec emax Hprec Hmax mode_NE e one) in
    (Some (min_even, max_even),
     if flt_lt_ieee prec emax max_odd min_odd then None else Some (min_odd, max_odd)).

(** [contains_finite_noninteger] (float_interval.ml:378-382). *)
Definition contains_finite_nonint (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (yb ye : flt prec emax) : bool :=
  let c := f_half_int prec emax Hprec Hmax in
  negb ((flt_eq_ieee prec emax (flt_ceil prec emax Hprec Hmax yb) yb && flt_eq_ieee prec emax yb ye)
        || flt_leb prec emax ye (flt_neg prec emax c) || flt_leb prec emax c yb).

(** ------------------------------------------------------------------------- *)
(** Auxiliary facts on [b + 1], [e - 1] and the constants.                     *)
(** ------------------------------------------------------------------------- *)

Lemma add_finite_not_nan : forall prec emax Hp Hm (u v : flt prec emax),
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  flt_is_nan prec emax (flt_add prec emax Hp Hm mode_NE u v) = false.
Proof.
  intros prec emax Hp Hm u v Hu Hv.
  pose proof (Bplus_is_flocq_rounded prec emax Hp Hm mode_NE u v Hu Hv) as H.
  cbv zeta in H. unfold is_flocq_rounded in H.
  destruct (Rlt_bool _ _).
  - destruct H as [_ [F _]]. apply finite_not_nan. exact F.
  - destruct (flt_add prec emax Hp Hm mode_NE u v); try reflexivity.
    unfold binary_overflow, overflow_to_inf in H. simpl in H.
    destruct (Rlt_bool _ _); discriminate.
Qed.

Lemma sub_finite_not_nan : forall prec emax Hp Hm (u v : flt prec emax),
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  flt_is_nan prec emax (flt_sub prec emax Hp Hm mode_NE u v) = false.
Proof.
  intros. rewrite flt_sub_eq_add_neg. apply add_finite_not_nan; [assumption |].
  rewrite flt_neg_finite. assumption.
Qed.

Lemma add_one_inf : forall prec emax Hp Hm s,
  flt_add prec emax Hp Hm mode_NE (flt_inf prec emax s) (f_one prec emax Hp Hm) = flt_inf prec emax s.
Proof.
  intros prec emax Hp Hm s. destruct (f_one_val prec emax Hp Hm) as [_ F].
  destruct (f_one prec emax Hp Hm); try discriminate; reflexivity.
Qed.

Lemma sub_one_inf : forall prec emax Hp Hm s,
  flt_sub prec emax Hp Hm mode_NE (flt_inf prec emax s) (f_one prec emax Hp Hm) = flt_inf prec emax s.
Proof.
  intros prec emax Hp Hm s. destruct (f_one_val prec emax Hp Hm) as [_ F].
  destruct (f_one prec emax Hp Hm); try discriminate; reflexivity.
Qed.

Lemma odd_pred_pow2 : forall prec, 1 < prec -> Z.odd (Z.pow 2 prec - 1) = true.
Proof.
  intros prec Hp. pose proof (pow2_split prec Hp) as [_ H2].
  replace (Z.pow 2 prec - 1) with (1 + 2 * (Z.pow 2 (prec - 1) - 1)) by lia.
  rewrite Z.odd_add_mul_2. reflexivity.
Qed.

Lemma odd_succ_neg : forall z, Z.odd (z + 1) = negb (Z.odd z).
Proof. intro z. rewrite Z.odd_add. destruct (Z.odd z); reflexivity. Qed.

Lemma odd_pred_neg : forall z, Z.odd (z - 1) = negb (Z.odd z).
Proof. intro z. rewrite Z.odd_sub. destruct (Z.odd z); reflexivity. Qed.

Lemma mo_facts : forall prec emax Hp Hm,
  let mo := f_max_odd prec emax Hp Hm in
  flt_is_odd prec emax Hp Hm mo = true /\ flt_is_odd prec emax Hp Hm (flt_neg prec emax mo) = true /\
  flt_is_finite prec emax mo = true /\ flt_is_finite prec emax (flt_neg prec emax mo) = true /\
  B2R mo = IZR (Z.pow 2 prec - 1) /\ B2R (flt_neg prec emax mo) = IZR (- (Z.pow 2 prec - 1)).
Proof.
  intros prec emax Hp Hm mo. destruct (f_max_odd_val prec emax Hp Hm) as [V F]. fold mo in V, F.
  assert (Vn : B2R (flt_neg prec emax mo) = IZR (- (Z.pow 2 prec - 1)))
    by (rewrite flt_neg_B2R, V, opp_IZR; reflexivity).
  assert (Fn : flt_is_finite prec emax (flt_neg prec emax mo) = true) by (rewrite flt_neg_finite; exact F).
  destruct (flt_is_int_of_B2R prec emax Hp Hm mo _ F V) as [I E].
  destruct (flt_is_int_of_B2R prec emax Hp Hm _ _ Fn Vn) as [In En].
  repeat split; try assumption; apply odd_spec; split; try assumption.
  - rewrite E. apply odd_pred_pow2. exact Hp.
  - rewrite En, Z.odd_opp. apply odd_pred_pow2. exact Hp.
Qed.

Lemma odd_nonzero : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_odd prec emax Hp Hm x = true -> B2R x <> 0%R.
Proof.
  intros prec emax Hp Hm x H Hz. apply odd_spec in H as [I O].
  destruct (int_val_B2R prec emax Hp Hm x I) as [F V]. rewrite V in Hz. apply eq_IZR in Hz.
  rewrite Hz in O. discriminate.
Qed.

(** Upper and lower bounds of the odd integers. *)
Lemma odd_ge_neg_mo : forall prec emax Hp Hm (y : flt prec emax),
  flt_is_odd prec emax Hp Hm y = true ->
  flt_le (flt_neg prec emax (f_max_odd prec emax Hp Hm)) y.
Proof.
  intros prec emax Hp Hm y Hy.
  destruct (mo_facts prec emax Hp Hm) as [_ [_ [_ [Fn [_ Vn]]]]].
  pose proof (odd_small prec emax Hp Hm y Hy) as Hs.
  destruct (int_val_B2R prec emax Hp Hm y (odd_int prec emax Hp Hm y Hy)) as [Fy Vy].
  apply val_ne0_flt_le; try assumption.
  - rewrite Vn, Vy. apply IZR_le. lia.
  - right. apply (odd_nonzero prec emax Hp Hm y Hy).
Qed.

Lemma odd_le_mo : forall prec emax Hp Hm (y : flt prec emax),
  flt_is_odd prec emax Hp Hm y = true ->
  flt_le y (f_max_odd prec emax Hp Hm).
Proof.
  intros prec emax Hp Hm y Hy.
  destruct (mo_facts prec emax Hp Hm) as [_ [_ [F [_ [V _]]]]].
  pose proof (odd_small prec emax Hp Hm y Hy) as Hs.
  destruct (int_val_B2R prec emax Hp Hm y (odd_int prec emax Hp Hm y Hy)) as [Fy Vy].
  apply val_ne0_flt_le; try assumption.
  - rewrite V, Vy. apply IZR_le. lia.
  - left. apply (odd_nonzero prec emax Hp Hm y Hy).
Qed.

(** Integer values of two distinct-parity integer floats differ. *)
Lemma parity_ne : forall prec emax Hp Hm (u v : flt prec emax),
  flt_is_int prec emax Hp Hm u = true -> flt_is_int prec emax Hp Hm v = true ->
  flt_is_odd prec emax Hp Hm u = true -> flt_is_odd prec emax Hp Hm v = false ->
  flt_int_val prec emax u <> flt_int_val prec emax v.
Proof.
  intros prec emax Hp Hm u v Iu Iv Ou Ov E.
  apply odd_spec in Ou as [_ Ou]. rewrite E in Ou.
  assert (flt_is_odd prec emax Hp Hm v = true) by (apply odd_spec; split; assumption).
  congruence.
Qed.

Lemma int_le_val : forall prec emax Hp Hm (u v : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_int prec emax Hp Hm u = true -> flt_is_int prec emax Hp Hm v = true ->
  flt_le u v -> flt_int_val prec emax u <= flt_int_val prec emax v.
Proof.
  intros prec emax Hp Hm u v _ _ Iu Iv H.
  destruct (int_val_B2R prec emax Hp Hm u Iu) as [Fu Vu].
  destruct (int_val_B2R prec emax Hp Hm v Iv) as [Fv Vv].
  pose proof (flt_le_B2R prec emax u v Hp Hm Fu Fv H) as R. rewrite Vu, Vv in R.
  apply le_IZR. exact R.
Qed.

Lemma add_one_not_nan : forall prec emax Hp Hm (b : flt prec emax),
  flt_is_nan prec emax b = false ->
  flt_is_nan prec emax (flt_add prec emax Hp Hm mode_NE b (f_one prec emax Hp Hm)) = false.
Proof.
  intros prec emax Hp Hm b Hb. destruct (flt_is_finite prec emax b) eqn:Hf.
  - apply add_finite_not_nan; [exact Hf | apply f_one_val].
  - destruct b as [s | s | | s m e H]; try discriminate.
    change (B754_infinity s) with (flt_inf prec emax s). rewrite add_one_inf. reflexivity.
Qed.

Lemma sub_one_not_nan : forall prec emax Hp Hm (b : flt prec emax),
  flt_is_nan prec emax b = false ->
  flt_is_nan prec emax (flt_sub prec emax Hp Hm mode_NE b (f_one prec emax Hp Hm)) = false.
Proof.
  intros prec emax Hp Hm b Hb. destruct (flt_is_finite prec emax b) eqn:Hf.
  - apply sub_finite_not_nan; [exact Hf | apply f_one_val].
  - destruct b as [s | s | | s m e H]; try discriminate.
    change (B754_infinity s) with (flt_inf prec emax s). rewrite sub_one_inf. reflexivity.
Qed.

Lemma le_neg_inf_eq : forall prec emax (y : flt prec emax),
  1 < prec -> prec < emax -> flt_le y (flt_neg_inf prec emax) -> y = flt_neg_inf prec emax.
Proof.
  intros prec emax y Hp Hm H. apply flt_le_antisym; [exact Hp | exact Hm | exact H |].
  apply flt_neg_inf_le; [exact Hp | exact Hm | exact (flt_le_nan_l _ _ _ _ H)].
Qed.

Lemma pos_inf_le_eq : forall prec emax (y : flt prec emax),
  1 < prec -> prec < emax -> flt_le (flt_pos_inf prec emax) y -> y = flt_pos_inf prec emax.
Proof.
  intros prec emax y Hp Hm H. apply flt_le_antisym; [exact Hp | exact Hm | | exact H].
  apply flt_le_pos_inf; [exact Hp | exact Hm | exact (flt_le_nan_r _ _ _ _ H)].
Qed.

Lemma ceil_floor_int_or_inf : forall prec emax Hp Hm (yb ye : flt prec emax),
  flt_is_nan prec emax yb = false -> flt_is_nan prec emax ye = false ->
  (flt_is_int prec emax Hp Hm (flt_ceil prec emax Hp Hm yb) = true \/
   flt_is_inf prec emax (flt_ceil prec emax Hp Hm yb) = true) /\
  (flt_is_int prec emax Hp Hm (flt_floor prec emax Hp Hm ye) = true \/
   flt_is_inf prec emax (flt_floor prec emax Hp Hm ye) = true) /\
  flt_is_nan prec emax (flt_ceil prec emax Hp Hm yb) = false /\
  flt_is_nan prec emax (flt_floor prec emax Hp Hm ye) = false.
Proof.
  intros prec emax Hp Hm yb ye Hb He. unfold flt_ceil, flt_floor.
  rewrite !flt_round_integral_is_nan.
  repeat split; try assumption; apply round_integral_int_or_inf; assumption.
Qed.

Lemma not_odd_val : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_int prec emax Hp Hm x = true -> flt_is_odd prec emax Hp Hm x = false ->
  Z.odd (flt_int_val prec emax x) = false.
Proof.
  intros prec emax Hp Hm x I O. destruct (Z.odd (flt_int_val prec emax x)) eqn:E; [| reflexivity].
  assert (flt_is_odd prec emax Hp Hm x = true) by (apply odd_spec; split; assumption). congruence.
Qed.

(** Every even integer (or infinity) of [[yb, ye]] lies, up to the sign of a
    zero, between the bounds of the even part computed by [split_by_parity]. *)
Theorem split_even_cover : forall prec emax Hp Hm (yb ye y : flt prec emax),
  flt_le yb y -> flt_le y ye -> flt_is_even_inf prec emax Hp Hm y = true ->
  exists lo hi, fst (split_by_parity prec emax Hp Hm yb ye) = Some (lo, hi) /\
    (flt_le lo y \/ (is_zero_flt prec emax lo = true /\ is_zero_flt prec emax y = true)) /\
    (flt_le y hi \/ (is_zero_flt prec emax y = true /\ is_zero_flt prec emax hi = true)).
Proof.
  intros prec emax Hp Hm yb ye y Hby Hye Hy.
  assert (Hyi : flt_is_int prec emax Hp Hm y = true \/ flt_is_inf prec emax y = true)
    by (destruct (even_inf_cases prec emax Hp Hm y Hy) as [H | [H _]]; [right | left]; exact H).
  assert (Hyo : flt_is_odd prec emax Hp Hm y = false).
  { destruct (even_inf_cases prec emax Hp Hm y Hy) as [H | [_ H]]; [| exact H].
    destruct (flt_is_odd prec emax Hp Hm y) eqn:E; [| reflexivity].
    apply odd_int in E. destruct (int_val_B2R prec emax Hp Hm y E) as [F _].
    rewrite (finite_not_inf _ _ _ F) in H. discriminate. }
  pose proof (flt_le_nan_r _ _ _ _ Hby) as Hny.
  pose proof (ceil_le_int prec emax Hp Hm yb y Hby Hyi) as Hb.
  pose proof (int_le_floor prec emax Hp Hm y ye Hye Hyi) as He.
  destruct (ceil_floor_int_or_inf prec emax Hp Hm yb ye (flt_le_nan_l _ _ _ _ Hby) (flt_le_nan_r _ _ _ _ Hye))
    as [Hbi [Hei [Hnb Hne]]].
  unfold split_by_parity.
  set (b := flt_ceil prec emax Hp Hm yb) in *. set (e := flt_floor prec emax Hp Hm ye) in *.
  rewrite (lt_ieee_of_le prec emax b e Hp Hm (flt_le_trans prec emax b y e Hp Hm Hb He)).
  destruct (flt_eq_ieee prec emax b e) eqn:Eq.
  - destruct (eq_ieee_squeeze prec emax b e y Hp Hm Eq Hb He) as [[Eb Ee] | [Zb [Ze Zy]]].
    + rewrite Ee, <- Eb, Hyo. exists y, y. split; [reflexivity |].
      split; left; apply flt_le_refl; assumption.
    + rewrite (zero_not_odd prec emax Hp Hm b Zb). exists b, e. split; [reflexivity |].
      split; right; split; assumption.
  - cbv zeta. eexists _, _. split; [reflexivity |]. split.
    + destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [| left; exact Hb].
      pose proof (odd_int prec emax Hp Hm b Ob) as Ib.
      pose proof (odd_small prec emax Hp Hm b Ob) as Sb.
      destruct (add_one_exact prec emax Hp Hm b Ib ltac:(lia)) as [Is [Vs [Fs Rs]]].
      destruct Hyi as [Iy | Infy].
      * pose proof (int_le_val prec emax Hp Hm b y Hp Hm Ib Iy Hb) as Hv.
        pose proof (parity_ne prec emax Hp Hm b y Ib Iy Ob Hyo) as Hn.
        destruct (int_val_B2R prec emax Hp Hm y Iy) as [Fy Vy].
        destruct (val_le_flt_le prec emax _ y Hp Hm Fs Fy) as [H | [H1 H2]].
        -- rewrite Rs, Vy. apply IZR_le. lia.
        -- left. exact H.
        -- right. split; apply B2R_zero_is_zero; assumption.
      * apply flt_is_inf_iff in Infy. destruct Infy as [-> | ->].
        -- exfalso. apply (le_neg_inf_eq prec emax b Hp Hm) in Hb.
           destruct (int_val_B2R prec emax Hp Hm b Ib) as [F _]. rewrite Hb in F. discriminate.
        -- left. apply flt_le_pos_inf; [exact Hp | exact Hm | apply finite_not_nan; exact Fs].
    + destruct (flt_is_odd prec emax Hp Hm e) eqn:Oe; [| left; exact He].
      pose proof (odd_int prec emax Hp Hm e Oe) as Ie.
      pose proof (odd_small prec emax Hp Hm e Oe) as Se.
      destruct (sub_one_exact prec emax Hp Hm e Ie ltac:(lia)) as [Is [Vs [Fs Rs]]].
      destruct Hyi as [Iy | Infy].
      * pose proof (int_le_val prec emax Hp Hm y e Hp Hm Iy Ie He) as Hv.
        pose proof (parity_ne prec emax Hp Hm e y Ie Iy Oe Hyo) as Hn.
        destruct (int_val_B2R prec emax Hp Hm y Iy) as [Fy Vy].
        destruct (val_le_flt_le prec emax y _ Hp Hm Fy Fs) as [H | [H1 H2]].
        -- rewrite Rs, Vy. apply IZR_le. lia.
        -- left. exact H.
        -- right. split; apply B2R_zero_is_zero; assumption.
      * apply flt_is_inf_iff in Infy. destruct Infy as [-> | ->].
        -- left. apply flt_neg_inf_le; [exact Hp | exact Hm | apply finite_not_nan; exact Fs].
        -- exfalso. apply (pos_inf_le_eq prec emax e Hp Hm) in He.
           destruct (int_val_B2R prec emax Hp Hm e Ie) as [F _]. rewrite He in F. discriminate.
Qed.

(** Every odd integer of [[yb, ye]] lies between the bounds of the odd part. *)
Theorem split_odd_cover : forall prec emax Hp Hm (yb ye y : flt prec emax),
  flt_le yb y -> flt_le y ye -> flt_is_odd prec emax Hp Hm y = true ->
  exists lo hi, snd (split_by_parity prec emax Hp Hm yb ye) = Some (lo, hi) /\
    flt_le lo y /\ flt_le y hi.
Proof.
  intros prec emax Hp Hm yb ye y Hby Hye Hy.
  pose proof (odd_int prec emax Hp Hm y Hy) as Iy.
  pose proof (odd_small prec emax Hp Hm y Hy) as Sy.
  pose proof (odd_nonzero prec emax Hp Hm y Hy) as Zy.
  destruct (int_val_B2R prec emax Hp Hm y Iy) as [Fy Vy].
  assert (Hyi : flt_is_int prec emax Hp Hm y = true \/ flt_is_inf prec emax y = true) by (left; exact Iy).
  pose proof (flt_le_nan_r _ _ _ _ Hby) as Hny.
  pose proof (ceil_le_int prec emax Hp Hm yb y Hby Hyi) as Hb.
  pose proof (int_le_floor prec emax Hp Hm y ye Hye Hyi) as He.
  destruct (ceil_floor_int_or_inf prec emax Hp Hm yb ye (flt_le_nan_l _ _ _ _ Hby) (flt_le_nan_r _ _ _ _ Hye))
    as [Hbi [Hei [Hnb Hne]]].
  destruct (f_one_val prec emax Hp Hm) as [V1 F1].
  pose proof (pow2_split prec Hp) as [Hh H2].
  unfold split_by_parity.
  set (b := flt_ceil prec emax Hp Hm yb) in *. set (e := flt_floor prec emax Hp Hm ye) in *.
  rewrite (lt_ieee_of_le prec emax b e Hp Hm (flt_le_trans prec emax b y e Hp Hm Hb He)).
  destruct (flt_eq_ieee prec emax b e) eqn:Eq.
  - destruct (eq_ieee_squeeze prec emax b e y Hp Hm Eq Hb He) as [[Eb Ee] | [Zb [Ze Zy']]].
    + rewrite Ee, <- Eb, Hy. exists y, y. split; [reflexivity |].
      split; apply flt_le_refl; assumption.
    + exfalso. rewrite (zero_not_odd prec emax Hp Hm y Zy') in Hy. discriminate.
  - cbv zeta.
    set (one := f_one prec emax Hp Hm) in *. set (mo := f_max_odd prec emax Hp Hm).
    assert (Lo : flt_le (if flt_is_odd prec emax Hp Hm b then b
                         else flt_max prec emax (flt_neg prec emax mo) (flt_add prec emax Hp Hm mode_NE b one)) y).
    { destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [exact Hb |].
      apply flt_max_le; [exact Hp | exact Hm | apply odd_ge_neg_mo; exact Hy |].
      destruct Hbi as [Ib | Infb].
      - pose proof (int_le_val prec emax Hp Hm b y Hp Hm Ib Iy Hb) as Hv.
        pose proof (parity_ne prec emax Hp Hm y b Iy Ib Hy Ob) as Hn.
        destruct (int_val_B2R prec emax Hp Hm b Ib) as [Fb Vb].
        destruct (Z_lt_le_dec (flt_int_val prec emax b) (- Z.pow 2 prec)) as [Hl | Hl].
        + destruct (flt_of_Z_exact prec emax Hp Hm (- Z.pow 2 prec) ltac:(lia)) as [Vm Fm].
          set (m2p := flt_of_Z prec emax Hp Hm mode_NE (- Z.pow 2 prec)) in *.
          assert (Hbm : flt_le b m2p) by (apply val_lt_flt_le; try assumption; rewrite Vb, Vm; apply IZR_lt; lia).
          destruct (flt_add_exact prec emax Hp Hm m2p one (- Z.pow 2 prec + 1) Fm F1) as [Vt Ft];
            [rewrite Vm, V1, plus_IZR; reflexivity | lia |].
          apply (flt_le_trans prec emax _ (flt_add prec emax Hp Hm mode_NE m2p one) _ Hp Hm).
          * apply flt_add_mono; [exact Hbm | apply flt_le_refl; [exact Hp | exact Hm | apply finite_not_nan; exact F1]
                                 | apply add_finite_not_nan; assumption | apply finite_not_nan; exact Ft].
          * apply val_ne0_flt_le; try assumption; [| right; exact Zy].
            rewrite Vt, Vy. apply IZR_le. lia.
        + destruct (add_one_exact prec emax Hp Hm b Ib ltac:(lia)) as [Is [Vs [Fs Rs]]].
          fold one in Rs, Fs.
          apply val_ne0_flt_le; try assumption; [| right; exact Zy].
          rewrite Rs, Vy. apply IZR_le. lia.
      - apply flt_is_inf_iff in Infb. destruct Infb as [Eb | Eb]; rewrite Eb in *.
        + change (flt_neg_inf prec emax) with (flt_inf prec emax true). rewrite add_one_inf.
          apply flt_neg_inf_le; assumption.
        + exfalso. apply (pos_inf_le_eq prec emax y Hp Hm) in Hb. rewrite Hb in Fy. discriminate. }
    assert (Hi : flt_le y (if flt_is_odd prec emax Hp Hm e then e
                           else flt_min prec emax mo (flt_sub prec emax Hp Hm mode_NE e one))).
    { destruct (flt_is_odd prec emax Hp Hm e) eqn:Oe; [exact He |].
      apply flt_le_min; [exact Hp | exact Hm | apply odd_le_mo; exact Hy |].
      destruct Hei as [Ie | Infe].
      - pose proof (int_le_val prec emax Hp Hm y e Hp Hm Iy Ie He) as Hv.
        pose proof (parity_ne prec emax Hp Hm y e Iy Ie Hy Oe) as Hn.
        destruct (int_val_B2R prec emax Hp Hm e Ie) as [Fe Ve].
        destruct (Z_le_gt_dec (flt_int_val prec emax e) (Z.pow 2 prec)) as [Hl | Hl].
        + destruct (sub_one_exact prec emax Hp Hm e Ie ltac:(lia)) as [Is [Vs [Fs Rs]]].
          fold one in Rs, Fs.
          apply val_ne0_flt_le; try assumption; [| left; exact Zy].
          rewrite Rs, Vy. apply IZR_le. lia.
        + destruct (flt_of_Z_exact prec emax Hp Hm (Z.pow 2 prec) ltac:(lia)) as [Vp Fp].
          set (p2p := flt_of_Z prec emax Hp Hm mode_NE (Z.pow 2 prec)) in *.
          assert (Hpe : flt_le p2p e) by (apply val_lt_flt_le; try assumption; rewrite Vp, Ve; apply IZR_lt; lia).
          destruct (flt_sub_exact prec emax Hp Hm p2p one (Z.pow 2 prec - 1) Fp F1) as [Vt Ft];
            [rewrite Vp, V1, minus_IZR; reflexivity | lia |].
          apply (flt_le_trans prec emax _ (flt_sub prec emax Hp Hm mode_NE p2p one) _ Hp Hm).
          * apply val_ne0_flt_le; try assumption; [| left; exact Zy].
            rewrite Vt, Vy. apply IZR_le. lia.
          * rewrite !flt_sub_eq_add_neg. rewrite flt_sub_eq_add_neg in Ft.
            assert (Fn : flt_is_finite prec emax (flt_neg prec emax one) = true) by (rewrite flt_neg_finite; exact F1).
            apply flt_add_mono; [exact Hpe | apply flt_le_refl; [exact Hp | exact Hm | apply finite_not_nan; exact Fn]
                                 | apply finite_not_nan; exact Ft | apply add_finite_not_nan; assumption].
      - apply flt_is_inf_iff in Infe. destruct Infe as [Ee | Ee]; rewrite Ee in *.
        + exfalso. apply (le_neg_inf_eq prec emax y Hp Hm) in He. rewrite He in Fy. discriminate.
        + change (flt_pos_inf prec emax) with (flt_inf prec emax false). rewrite sub_one_inf.
          apply flt_le_pos_inf; assumption. }
    rewrite (lt_ieee_of_le prec emax _ _ Hp Hm (flt_le_trans prec emax _ y _ Hp Hm Lo Hi)).
    eexists _, _. split; [reflexivity | split; [exact Lo | exact Hi]].
Qed.

(** The bounds of the even part are even integers or infinities. *)
Theorem split_even_ends : forall prec emax Hp Hm (yb ye lo hi : flt prec emax),
  flt_is_nan prec emax yb = false -> flt_is_nan prec emax ye = false ->
  fst (split_by_parity prec emax Hp Hm yb ye) = Some (lo, hi) ->
  flt_is_even_inf prec emax Hp Hm lo = true /\ flt_is_even_inf prec emax Hp Hm hi = true.
Proof.
  intros prec emax Hp Hm yb ye lo hi Nb Ne H.
  destruct (ceil_floor_int_or_inf prec emax Hp Hm yb ye Nb Ne) as [Hbi [Hei [Hnb Hne]]].
  assert (EvenOf : forall x : flt prec emax,
            flt_is_int prec emax Hp Hm x = true \/ flt_is_inf prec emax x = true ->
            flt_is_odd prec emax Hp Hm x = false -> flt_is_even_inf prec emax Hp Hm x = true).
  { intros x [I | I] O; [apply even_of_int; assumption | apply inf_even; exact I]. }
  unfold split_by_parity in H.
  set (b := flt_ceil prec emax Hp Hm yb) in *. set (e := flt_floor prec emax Hp Hm ye) in *.
  destruct (flt_lt_ieee prec emax e b); [discriminate |].
  destruct (flt_eq_ieee prec emax b e) eqn:Eq.
  - destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [discriminate |].
    injection H as <- <-. split; [apply EvenOf; assumption |].
    unfold flt_eq_ieee in Eq. apply orb_true_iff in Eq. destruct Eq as [Eq | Eq].
    + apply (flt_eqb_eq prec emax _ _ Hp Hm) in Eq. rewrite <- Eq. apply EvenOf; assumption.
    + apply andb_true_iff in Eq as [_ Ze]. apply zero_even. exact Ze.
  - cbv zeta in H. cbn [fst] in H. injection H as <- <-. split.
    + destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [| apply EvenOf; assumption].
      pose proof (odd_int prec emax Hp Hm b Ob) as Ib.
      pose proof (odd_small prec emax Hp Hm b Ob) as Sb.
      destruct (add_one_exact prec emax Hp Hm b Ib ltac:(lia)) as [Is [Vs _]].
      apply even_of_int; [exact Is |].
      destruct (flt_is_odd prec emax Hp Hm (flt_add prec emax Hp Hm mode_NE b (f_one prec emax Hp Hm))) eqn:E;
        [| reflexivity].
      apply odd_spec in E as [_ E]. apply odd_spec in Ob as [_ Ob].
      rewrite Vs, odd_succ_neg, Ob in E. discriminate.
    + destruct (flt_is_odd prec emax Hp Hm e) eqn:Oe; [| apply EvenOf; assumption].
      pose proof (odd_int prec emax Hp Hm e Oe) as Ie.
      pose proof (odd_small prec emax Hp Hm e Oe) as Se.
      destruct (sub_one_exact prec emax Hp Hm e Ie ltac:(lia)) as [Is [Vs _]].
      apply even_of_int; [exact Is |].
      destruct (flt_is_odd prec emax Hp Hm (flt_sub prec emax Hp Hm mode_NE e (f_one prec emax Hp Hm))) eqn:E;
        [| reflexivity].
      apply odd_spec in E as [_ E]. apply odd_spec in Oe as [_ Oe].
      rewrite Vs, odd_pred_neg, Oe in E. discriminate.
Qed.

(** The bounds of the odd part are odd integers. *)
Theorem split_odd_ends : forall prec emax Hp Hm (yb ye lo hi : flt prec emax),
  flt_is_nan prec emax yb = false -> flt_is_nan prec emax ye = false ->
  snd (split_by_parity prec emax Hp Hm yb ye) = Some (lo, hi) ->
  flt_is_odd prec emax Hp Hm lo = true /\ flt_is_odd prec emax Hp Hm hi = true.
Proof.
  intros prec emax Hp Hm yb ye lo hi Nb Ne H.
  destruct (ceil_floor_int_or_inf prec emax Hp Hm yb ye Nb Ne) as [Hbi [Hei [Hnb Hne]]].
  destruct (f_one_val prec emax Hp Hm) as [V1 F1].
  pose proof (pow2_split prec Hp) as [Hh H2].
  destruct (mo_facts prec emax Hp Hm) as [Omo [Onmo [Fmo [Fnmo [Vmo Vnmo]]]]].
  unfold split_by_parity in H.
  set (b := flt_ceil prec emax Hp Hm yb) in *. set (e := flt_floor prec emax Hp Hm ye) in *.
  destruct (flt_lt_ieee prec emax e b) eqn:Lt; [discriminate |].
  destruct (flt_eq_ieee prec emax b e) eqn:Eq.
  - destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [| discriminate].
    injection H as <- <-. split; [exact Ob |].
    unfold flt_eq_ieee in Eq. apply orb_true_iff in Eq. destruct Eq as [Eq | Eq].
    + apply (flt_eqb_eq prec emax _ _ Hp Hm) in Eq. rewrite <- Eq. exact Ob.
    + apply andb_true_iff in Eq as [Zb _]. rewrite (zero_not_odd prec emax Hp Hm b Zb) in Ob. discriminate.
  - cbv zeta in H. cbn [snd] in H.
    set (one := f_one prec emax Hp Hm) in *. set (mo := f_max_odd prec emax Hp Hm) in *.
    (* b < e *)
    assert (Hbe : flt_le b e).
    { destruct (lt_ieee_false prec emax e b Hp Hm Hne Hnb Lt) as [L | [Ze Zb]]; [exact L |].
      unfold flt_eq_ieee in Eq. rewrite Zb, Ze, orb_true_r in Eq. discriminate. }
    assert (Hne' : b <> e).
    { intro E. unfold flt_eq_ieee in Eq. rewrite E in Eq.
      rewrite (proj2 (flt_eqb_eq prec emax e e Hp Hm) eq_refl) in Eq. discriminate. }
    set (min_odd := if flt_is_odd prec emax Hp Hm b then b
                    else flt_max prec emax (flt_neg prec emax mo) (flt_add prec emax Hp Hm mode_NE b one)) in H.
    set (max_odd := if flt_is_odd prec emax Hp Hm e then e
                    else flt_min prec emax mo (flt_sub prec emax Hp Hm mode_NE e one)) in H.
    destruct (flt_lt_ieee prec emax max_odd min_odd) eqn:L; [discriminate |].
    injection H as <- <-.
    assert (Nb1 : flt_is_nan prec emax (flt_add prec emax Hp Hm mode_NE b one) = false)
      by (apply add_one_not_nan; exact Hnb).
    assert (Ne1 : flt_is_nan prec emax (flt_sub prec emax Hp Hm mode_NE e one) = false)
      by (apply sub_one_not_nan; exact Hne).
    assert (OddLe : forall x, flt_is_odd prec emax Hp Hm x = true -> flt_le x mo)
      by (intros; apply odd_le_mo; assumption).
    assert (OddGe : forall x, flt_is_odd prec emax Hp Hm x = true -> flt_le (flt_neg prec emax mo) x)
      by (intros; apply odd_ge_neg_mo; assumption).
    assert (Fmax : flt_le max_odd mo).
    { unfold max_odd. destruct (flt_is_odd prec emax Hp Hm e) eqn:Oe; [apply OddLe; exact Oe |].
      apply flt_min_le_l; [exact Hp | exact Hm | apply finite_not_nan; exact Fmo | exact Ne1]. }
    assert (Fmin : flt_le (flt_neg prec emax mo) min_odd).
    { unfold min_odd. destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [apply OddGe; exact Ob |].
      apply flt_max_ge_l; [exact Hp | exact Hm | apply finite_not_nan; exact Fnmo | exact Nb1]. }
    assert (Nmax : flt_is_nan prec emax max_odd = false) by exact (flt_le_nan_l _ _ _ _ Fmax).
    assert (Nmin : flt_is_nan prec emax min_odd = false) by exact (flt_le_nan_r _ _ _ _ Fmin).
    pose proof (lt_ieee_false prec emax max_odd min_odd Hp Hm Nmax Nmin L) as Fle.
    split.
    + (* min_odd is odd *)
      unfold min_odd in Fle |- *. destruct (flt_is_odd prec emax Hp Hm b) eqn:Ob; [exact Ob |].
      unfold flt_max in Fle |- *.
      destruct (flt_leb prec emax (flt_neg prec emax mo) (flt_add prec emax Hp Hm mode_NE b one)) eqn:Lb;
        [| exact Onmo].
      apply flt_leb_true in Lb; [| exact Hp | exact Hm | apply finite_not_nan; exact Fnmo | exact Nb1].
      destruct Hbi as [Ib | Infb].
      * destruct (int_val_B2R prec emax Hp Hm b Ib) as [Fb Vb].
        pose proof (not_odd_val prec emax Hp Hm b Ib Ob) as Pb.
        destruct (Z_lt_le_dec (flt_int_val prec emax b) (- Z.pow 2 prec)) as [Hl | Hl].
        -- destruct (flt_of_Z_exact prec emax Hp Hm (- Z.pow 2 prec) ltac:(lia)) as [Vm Fm].
           set (m2p := flt_of_Z prec emax Hp Hm mode_NE (- Z.pow 2 prec)) in *.
           assert (Hbm : flt_le b m2p) by (apply val_lt_flt_le; try assumption; rewrite Vb, Vm; apply IZR_lt; lia).
           destruct (flt_add_exact prec emax Hp Hm m2p one (- Z.pow 2 prec + 1) Fm F1) as [Vt Ft];
             [rewrite Vm, V1, plus_IZR; reflexivity | lia |].
           assert (H1 : flt_le (flt_add prec emax Hp Hm mode_NE b one) (flt_add prec emax Hp Hm mode_NE m2p one)).
           { apply flt_add_mono; [exact Hbm | apply flt_le_refl; [exact Hp | exact Hm | apply finite_not_nan; exact F1]
                                  | exact Nb1 | apply finite_not_nan; exact Ft]. }
           assert (H3 : flt_le (flt_add prec emax Hp Hm mode_NE m2p one) (flt_neg prec emax mo)).
           { apply val_ne0_flt_le; try assumption; [rewrite Vt, Vnmo; apply IZR_le; lia |].
             left. rewrite Vt. apply not_0_IZR. lia. }
           assert (E : flt_add prec emax Hp Hm mode_NE b one = flt_neg prec emax mo).
           { apply flt_le_antisym; [exact Hp | exact Hm | | exact Lb].
             eapply flt_le_trans; [exact Hp | exact Hm | exact H1 | exact H3]. }
           rewrite E. exact Onmo.
        -- destruct (Z_le_gt_dec (flt_int_val prec emax b) (Z.pow 2 prec - 2)) as [Hu | Hu].
           ++ destruct (add_one_exact prec emax Hp Hm b Ib ltac:(lia)) as [Is [Vs _]].
              fold one in Is, Vs. apply odd_spec. split; [exact Is |].
              rewrite Vs, odd_succ_neg, Pb. reflexivity.
           ++ exfalso.
              assert (Hb2 : Z.pow 2 prec <= flt_int_val prec emax b).
              { destruct (Z.eq_dec (flt_int_val prec emax b) (Z.pow 2 prec - 1)) as [E | E]; [| lia].
                rewrite E, odd_pred_pow2 in Pb by exact Hp. discriminate. }
              destruct (flt_of_Z_exact prec emax Hp Hm (Z.pow 2 prec) ltac:(lia)) as [Vp Fp].
              set (p2p := flt_of_Z prec emax Hp Hm mode_NE (Z.pow 2 prec)) in *.
              assert (Fz : flt_is_finite prec emax (flt_pos_zero prec emax) = true) by reflexivity.
              assert (Hpb : flt_le p2p b).
              { apply val_ne0_flt_le; try assumption; [rewrite Vp, Vb; apply IZR_le; lia |].
                left. rewrite Vp. apply not_0_IZR. lia. }
              assert (Hz1 : flt_le (flt_pos_zero prec emax) one).
              { apply val_ne0_flt_le; try assumption; [rewrite V1; simpl; lra | right; rewrite V1; lra]. }
              destruct (flt_add_exact prec emax Hp Hm p2p (flt_pos_zero prec emax) (Z.pow 2 prec) Fp Fz)
                as [Vt Ft]; [rewrite Vp; simpl; lra | lia |].
              assert (H1 : flt_le (flt_add prec emax Hp Hm mode_NE p2p (flt_pos_zero prec emax))
                                  (flt_add prec emax Hp Hm mode_NE b one)).
              { apply flt_add_mono; [exact Hpb | exact Hz1 | apply finite_not_nan; exact Ft | exact Nb1]. }
              destruct Fle as [Fle | [Zmax Zmin]].
              ** pose proof (flt_le_trans prec emax _ _ _ Hp Hm H1
                   (flt_le_trans prec emax _ _ _ Hp Hm Fle Fmax)) as C.
                 pose proof (flt_le_B2R prec emax _ _ Hp Hm Ft Fmo C) as R.
                 rewrite Vt, Vmo in R. apply le_IZR in R. lia.
              ** destruct (zero_int prec emax Hp Hm _ Zmin) as [_ [_ [Fz' Vz']]].
                 pose proof (flt_le_B2R prec emax _ _ Hp Hm Ft Fz' H1) as R.
                 rewrite Vt, Vz' in R. apply le_IZR in R. lia.
      * exfalso. apply flt_is_inf_iff in Infb. destruct Infb as [Eb | Eb].
        -- rewrite Eb in Lb. change (flt_neg_inf prec emax) with (flt_inf prec emax true) in Lb.
           rewrite add_one_inf in Lb.
           apply (flt_le_rank prec emax _ _ Hp Hm) in Lb as [_ [_ R]].
           change (flt_inf prec emax true) with (flt_neg_inf prec emax) in R.
           pose proof (flt_rank_bounds prec emax (flt_neg prec emax mo) Hp Hm (finite_not_nan _ _ _ Fnmo)) as RB.
           rewrite rank_neg_inf in R.
           assert (E : flt_rank prec emax (flt_neg prec emax mo) = flt_rank prec emax (flt_neg_inf prec emax))
             by (rewrite rank_neg_inf; lia).
           apply flt_rank_inj in E; [| exact Hp | exact Hm]. rewrite E in Fnmo. discriminate.
        -- apply Hne'. rewrite Eb in Hbe |- *. symmetry. apply pos_inf_le_eq; assumption.
    + (* max_odd is odd *)
      unfold max_odd in Fle |- *. destruct (flt_is_odd prec emax Hp Hm e) eqn:Oe; [exact Oe |].
      unfold flt_min in Fle |- *.
      destruct (flt_leb prec emax mo (flt_sub prec emax Hp Hm mode_NE e one)) eqn:Le; [exact Omo |].
      destruct Hei as [Ie | Infe].
      * destruct (int_val_B2R prec emax Hp Hm e Ie) as [Fe Ve].
        pose proof (not_odd_val prec emax Hp Hm e Ie Oe) as Pe.
        destruct (Z_le_gt_dec (Z.pow 2 prec) (flt_int_val prec emax e)) as [Hl | Hl].
        -- exfalso.
           destruct (flt_of_Z_exact prec emax Hp Hm (Z.pow 2 prec) ltac:(lia)) as [Vp Fp].
           set (p2p := flt_of_Z prec emax Hp Hm mode_NE (Z.pow 2 prec)) in *.
           assert (Hpe : flt_le p2p e).
           { apply val_ne0_flt_le; try assumption; [rewrite Vp, Ve; apply IZR_le; lia |].
             left. rewrite Vp. apply not_0_IZR. lia. }
           destruct (flt_sub_exact prec emax Hp Hm p2p one (Z.pow 2 prec - 1) Fp F1) as [Vt Ft];
             [rewrite Vp, V1, minus_IZR; reflexivity | lia |].
           assert (H1 : flt_le (flt_sub prec emax Hp Hm mode_NE p2p one) (flt_sub prec emax Hp Hm mode_NE e one)).
           { rewrite !flt_sub_eq_add_neg. rewrite flt_sub_eq_add_neg in Ft, Ne1.
             assert (Fn : flt_is_finite prec emax (flt_neg prec emax one) = true) by (rewrite flt_neg_finite; exact F1).
             apply flt_add_mono; [exact Hpe | apply flt_le_refl; [exact Hp | exact Hm | apply finite_not_nan; exact Fn]
                                  | apply finite_not_nan; exact Ft | exact Ne1]. }
           assert (H0 : flt_le mo (flt_sub prec emax Hp Hm mode_NE p2p one)).
           { apply val_ne0_flt_le; try assumption; [rewrite Vt, Vmo; lra |].
             left. rewrite Vmo. apply not_0_IZR. lia. }
           pose proof (flt_le_trans prec emax _ _ _ Hp Hm H0 H1) as C.
           rewrite (flt_leb_rank prec emax _ _ Hp Hm) in Le.
           apply (flt_le_rank prec emax _ _ Hp Hm) in C as [_ [_ C]].
           apply Z.leb_gt in Le. lia.
        -- destruct (Z_le_gt_dec (flt_int_val prec emax e) (- Z.pow 2 prec)) as [Hl2 | Hl2].
           ++ exfalso.
              destruct (flt_of_Z_exact prec emax Hp Hm (- Z.pow 2 prec) ltac:(lia)) as [Vm Fm].
              set (m2p := flt_of_Z prec emax Hp Hm mode_NE (- Z.pow 2 prec)) in *.
              assert (Fz : flt_is_finite prec emax (flt_neg_zero prec emax) = true) by reflexivity.
              assert (Hem : flt_le e m2p).
              { apply val_ne0_flt_le; try assumption; [rewrite Vm, Ve; apply IZR_le; lia |].
                right. rewrite Vm. apply not_0_IZR. lia. }
              destruct (flt_add_exact prec emax Hp Hm m2p (flt_neg_zero prec emax) (- Z.pow 2 prec) Fm Fz)
                as [Vt Ft]; [rewrite Vm; simpl; lra | lia |].
              assert (Hn1 : flt_le (flt_neg prec emax one) (flt_neg_zero prec emax)).
              { assert (Fn : flt_is_finite prec emax (flt_neg prec emax one) = true) by (rewrite flt_neg_finite; exact F1).
                apply val_ne0_flt_le; try assumption; [rewrite flt_neg_B2R, V1; simpl; lra |].
                left. rewrite flt_neg_B2R, V1. lra. }
              assert (H1 : flt_le (flt_sub prec emax Hp Hm mode_NE e one)
                                  (flt_add prec emax Hp Hm mode_NE m2p (flt_neg_zero prec emax))).
              { rewrite flt_sub_eq_add_neg. rewrite flt_sub_eq_add_neg in Ne1.
                apply flt_add_mono; [exact Hem | exact Hn1 | exact Ne1 | apply finite_not_nan; exact Ft]. }
              destruct Fle as [Fle | [Zmax Zmin]].
              ** pose proof (flt_le_trans prec emax _ _ _ Hp Hm Fmin
                   (flt_le_trans prec emax _ _ _ Hp Hm Fle H1)) as C.
                 pose proof (flt_le_B2R prec emax _ _ Hp Hm Fnmo Ft C) as R.
                 rewrite Vnmo, Vt in R. apply le_IZR in R. lia.
              ** destruct (zero_int prec emax Hp Hm _ Zmax) as [_ [_ [Fz' Vz']]].
                 pose proof (flt_le_B2R prec emax _ _ Hp Hm Fz' Ft H1) as R.
                 rewrite Vt, Vz' in R. apply le_IZR in R. lia.
           ++ destruct (sub_one_exact prec emax Hp Hm e Ie ltac:(lia)) as [Is [Vs _]].
              fold one in Is, Vs. apply odd_spec. split; [exact Is |].
              rewrite Vs, odd_pred_neg, Pe. reflexivity.
      * exfalso. apply flt_is_inf_iff in Infe. destruct Infe as [Ee | Ee].
        -- apply Hne'. rewrite Ee in Hbe |- *. apply le_neg_inf_eq; assumption.
        -- rewrite Ee in Le. change (flt_pos_inf prec emax) with (flt_inf prec emax false) in Le.
           rewrite sub_one_inf in Le.
           rewrite (flt_leb_rank prec emax _ _ Hp Hm) in Le. apply Z.leb_gt in Le.
           pose proof (flt_le_pos_inf prec emax mo Hp Hm (finite_not_nan _ _ _ Fmo)) as R.
           apply (flt_le_rank prec emax _ _ Hp Hm) in R as [_ [_ R]].
           change (flt_inf prec emax false) with (flt_pos_inf prec emax) in Le. lia.
Qed.

(** A finite non-integer of [[yb, ye]] is detected. *)
Theorem nonint_cover : forall prec emax Hp Hm (yb ye y : flt prec emax),
  flt_le yb y -> flt_le y ye -> flt_is_finite prec emax y = true ->
  flt_is_int prec emax Hp Hm y = false ->
  contains_finite_nonint prec emax Hp Hm yb ye = true.
Proof.
  intros prec emax Hp Hm yb ye y Hby Hye Fy Iy.
  destruct (f_half_int_val prec emax Hp Hm) as [Vc Fc].
  assert (Fnc : flt_is_finite prec emax (flt_neg prec emax (f_half_int prec emax Hp Hm)) = true)
    by (rewrite flt_neg_finite; exact Fc).
  assert (Nz : is_zero_flt prec emax y = false).
  { destruct (is_zero_flt prec emax y) eqn:Z; [| reflexivity].
    destruct (zero_int prec emax Hp Hm y Z) as [I _]. congruence. }
  unfold contains_finite_nonint. apply negb_true_iff.
  apply orb_false_iff. split; [apply orb_false_iff; split |].
  - destruct (flt_eq_ieee prec emax yb ye) eqn:E2; [| apply andb_false_r].
    destruct (eq_ieee_squeeze prec emax yb ye y Hp Hm E2 Hby Hye) as [[Ey _] | [_ [_ Zy]]];
      [| congruence].
    rewrite <- Ey. rewrite andb_true_r.
    destruct (flt_eq_ieee prec emax (flt_ceil prec emax Hp Hm y) y) eqn:E1; [| reflexivity].
    exfalso. unfold flt_eq_ieee in E1. rewrite Nz, andb_false_r, orb_false_r in E1.
    unfold flt_is_int in Iy. rewrite Fy, E1 in Iy. discriminate.
  - destruct (flt_leb prec emax ye (flt_neg prec emax (f_half_int prec emax Hp Hm))) eqn:L; [| reflexivity].
    exfalso. apply flt_leb_true in L; [| exact Hp | exact Hm | exact (flt_le_nan_r _ _ _ _ Hye)
                                       | apply finite_not_nan; exact Fnc].
    pose proof (flt_le_B2R prec emax _ _ Hp Hm Fy Fnc (flt_le_trans prec emax _ _ _ Hp Hm Hye L)) as R.
    rewrite flt_neg_B2R, Vc in R.
    pose proof (pow2_split prec Hp) as [Hh _].
    assert (Hh' : (0 < IZR (Z.pow 2 (prec - 1)))%R) by (apply IZR_lt; lia).
    assert (B : (IZR (Z.pow 2 (prec - 1)) <= Rabs (B2R y))%R)
      by (rewrite Rabs_left1; lra).
    rewrite (big_is_int prec emax Hp Hm y Fy B) in Iy. discriminate.
  - destruct (flt_leb prec emax (f_half_int prec emax Hp Hm) yb) eqn:L; [| reflexivity].
    exfalso. apply flt_leb_true in L; [| exact Hp | exact Hm | apply finite_not_nan; exact Fc
                                       | exact (flt_le_nan_l _ _ _ _ Hby)].
    pose proof (flt_le_B2R prec emax _ _ Hp Hm Fc Fy (flt_le_trans prec emax _ _ _ Hp Hm L Hby)) as R.
    rewrite Vc in R.
    pose proof (pow2_split prec Hp) as [Hh _].
    assert (B : (IZR (Z.pow 2 (prec - 1)) <= Rabs (B2R y))%R).
    { rewrite Rabs_pos_eq; [lra |]. apply Rle_trans with (2 := R). apply IZR_le. lia. }
    rewrite (big_is_int prec emax Hp Hm y Fy B) in Iy. discriminate.
Qed.
