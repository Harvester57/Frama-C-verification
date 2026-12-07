From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core.Core Sterbenz.

Open Scope R_scope.

(** * The rounding-error semantics of [IEEE754.Make] (Eva, 34.0~beta).

    [plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml] abstracts a
    floating-point value by its real value ([exact]), its absolute error and
    its relative error.  It is instantiated by the Numerors domain
    ([-eva-domains numerors]).  Two of its decisions are modelled here over
    the reals, with Flocq's [FLT] rounding to nearest-even:

    - [elementary] (IEEE754.ml:176-238): the bound of the rounding error of one
      correctly rounded operation, from [machine_epsilon] and [machine_delta];
    - [is_linear_exact] (IEEE754.ml:381-394): when an addition or subtraction
      is exact (Sterbenz lemma or a zero operand), no elementary error is
      added.

    These definitions are proof-only (not extracted): the scalars of the
    domain are rationals and the theorems are about real rounding. *)

Definition emin (prec emax : Z) : Z := (3 - emax - prec)%Z.
Definition fexp (prec emax : Z) : Z -> Z := FLT_exp (emin prec emax) prec.
Definition rnd (prec emax : Z) (x : R) : R :=
  round radix2 (fexp prec emax) (Znearest (fun z => negb (Z.even z))) x.
Definition fmt (prec emax : Z) (x : R) : Prop := generic_format radix2 (fexp prec emax) x.

(** [Typed_float.unit_in_the_last_place_of] = 2^-sig_size (2^-53, 2^-24). *)
Definition ulp_one (prec : Z) : R := bpow radix2 (- prec).
(** [smallest_denormal_float_of]. *)
Definition delta (prec emax : Z) : R := bpow radix2 (emin prec emax).
(** [smallest_normal_float_of]. *)
Definition smallest_normal (prec emax : Z) : R := bpow radix2 (emin prec emax + prec - 1).
(** [Scalar.pow2 (Scalar.log2 upper).lower] for [upper > 0]. *)
Definition floor_pow2 (upper : R) : R := bpow radix2 (mag radix2 upper - 1).

(** Upstream, applied to the absolute bounds [0 <= lower <= upper]. *)
Definition machine_epsilon_upstream (prec : Z) (lower upper : R) : R :=
  if Rle_bool (ulp_one prec) upper || Rle_bool lower (- ulp_one prec) then ulp_one prec else 0.

Definition machine_delta_upstream (prec emax : Z) (lower upper : R) : R :=
  if (Rle_bool lower (- ulp_one prec) && Rle_bool (- ulp_one prec) upper)
     || (Rle_bool lower (ulp_one prec) && Rle_bool (ulp_one prec) upper)
  then delta prec emax else 0.

Definition elementary_abs_upstream (prec emax : Z) (lower upper : R) : R :=
  Rmax (floor_pow2 upper * machine_epsilon_upstream prec lower upper)
       (machine_delta_upstream prec emax lower upper).

(** Fix of bug_ieee754_elementary_threshold: compare with the smallest normal. *)
Definition machine_epsilon_fixed (prec emax : Z) (lower upper : R) : R :=
  if Rle_bool (smallest_normal prec emax) upper then ulp_one prec else 0.

Definition machine_delta_fixed (prec emax : Z) (lower upper : R) : R :=
  if Rlt_bool lower (smallest_normal prec emax) then delta prec emax else 0.

Definition elementary_abs_fixed (prec emax : Z) (lower upper : R) : R :=
  Rmax (floor_pow2 upper * machine_epsilon_fixed prec emax lower upper)
       (machine_delta_fixed prec emax lower upper).

Lemma elementary_abs_fixed_nonneg : forall prec emax lower upper,
  0 <= elementary_abs_fixed prec emax lower upper.
Proof.
  intros. unfold elementary_abs_fixed, machine_delta_fixed, delta.
  destruct (Rlt_bool lower _); [| apply Rmax_r].
  eapply Rle_trans; [| apply Rmax_r]. apply bpow_ge_0.
Qed.

Theorem elementary_abs_fixed_sound : forall prec emax x lower upper,
  (1 < prec)%Z -> (prec < emax)%Z ->
  0 <= lower -> lower <= Rabs x <= upper ->
  Rabs (rnd prec emax x - x) <= elementary_abs_fixed prec emax lower upper.
Proof.
  intros prec emax x lower upper Hp Hm Hl [Hlx Hxu].
  assert (Hprec : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
  destruct (Req_dec x 0) as [Hx0 | Hx0].
  { subst x. unfold rnd. rewrite (round_0 radix2 (fexp prec emax) (Znearest (fun z => negb (Z.even z)))).
    rewrite Rminus_0_r, Rabs_R0. apply elementary_abs_fixed_nonneg. }
  eapply Rle_trans.
  { apply (error_le_half_ulp radix2 (fexp prec emax)). }
  destruct (Rle_or_lt (smallest_normal prec emax) (Rabs x)) as [Hn | Hs].
  - (* normal: /2 ulp x = 2^(mag x - 1 - prec) <= 2^(mag upper - 1) * 2^-prec *)
    assert (Hmag : (emin prec emax + prec <= mag radix2 x)%Z).
    { apply mag_ge_bpow. unfold smallest_normal in Hn.
      replace (emin prec emax + prec - 1)%Z with (emin prec emax + prec - 1)%Z by lia. exact Hn. }
    rewrite ulp_neq_0 by exact Hx0. unfold cexp, fexp, FLT_exp.
    rewrite Z.max_l by lia.
    assert (Hmu : (mag radix2 x <= mag radix2 upper)%Z).
    { apply mag_le_abs; [exact Hx0 |]. rewrite (Rabs_pos_eq upper); [exact Hxu |].
      eapply Rle_trans; [apply Rabs_pos | exact Hxu]. }
    unfold elementary_abs_fixed, machine_epsilon_fixed.
    rewrite (Rle_bool_true _ _ (Rle_trans _ _ _ Hn Hxu)).
    eapply Rle_trans; [| apply Rmax_l]. unfold floor_pow2, ulp_one.
    rewrite <- bpow_plus.
    replace (/ 2) with (bpow radix2 (-1)) by (simpl; lra).
    rewrite <- bpow_plus. apply bpow_le. lia.
  - (* subnormal: /2 ulp x = 2^(emin - 1) <= delta *)
    assert (Hsmall : Rabs x < bpow radix2 (emin prec emax + prec)).
    { eapply Rlt_le_trans; [exact Hs |]. unfold smallest_normal. apply bpow_le. lia. }
    unfold fexp. rewrite (ulp_FLT_small radix2 (emin prec emax) prec x Hsmall).
    unfold elementary_abs_fixed, machine_delta_fixed.
    rewrite (Rlt_bool_true _ _ (Rle_lt_trans _ _ _ Hlx Hs)).
    eapply Rle_trans; [| apply Rmax_r]. unfold delta.
    pose proof (bpow_gt_0 radix2 (emin prec emax)). lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** Sterbenz exactness ([is_linear_exact]).                                    *)
(** ------------------------------------------------------------------------- *)

(** Intervals as (lower, upper) pairs. *)
Definition itv : Type := (R * R)%type.
Definition neg_itv (i : itv) : itv := (- snd i, - fst i).
Definition in_itv (i : itv) (x : R) : Prop := fst i <= x <= snd i.

Definition is_linear_exact (l r : itv) : Prop :=
  (snd r / 2 <= fst l /\ snd l <= fst r * 2) \/
  (snd l / 2 <= fst r /\ snd r <= fst l * 2) \/
  (fst l = 0 /\ snd l = 0) \/
  (fst r = 0 /\ snd r = 0).

(** Upstream decides on the real values ([exact l], [exact r]); the fixed
    version decides on the floating-point bounds ([exact + absolute]). *)
Theorem linear_exact_sound : forall prec emax (l r : itv) a b,
  (1 < prec)%Z -> (prec < emax)%Z ->
  fmt prec emax a -> fmt prec emax b -> in_itv l a -> in_itv r b ->
  is_linear_exact l r -> rnd prec emax (a - b) = a - b.
Proof.
  intros prec emax l r a b Hp Hm Ha Hb [Ha1 Ha2] [Hb1 Hb2] H.
  assert (Hprec : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
  assert (Hv : Valid_exp (fexp prec emax)) by (unfold fexp; apply FLT_exp_valid; exact Hprec).
  assert (Hmono : Monotone_exp (fexp prec emax)) by (unfold fexp; apply FLT_exp_monotone).
  unfold rnd. apply round_generic; [apply valid_rnd_N |].
  destruct H as [[H1 H2] | [[H1 H2] | [[H1 H2] | [H1 H2]]]].
  - apply (@sterbenz radix2 (fexp prec emax) Hv Hmono a b Ha Hb). lra.
  - replace (a - b) with (- (b - a)) by ring. apply generic_format_opp.
    apply (@sterbenz radix2 (fexp prec emax) Hv Hmono b a Hb Ha). lra.
  - replace (a - b) with (- b) by (assert (a = 0) by lra; subst; ring).
    apply generic_format_opp. exact Hb.
  - replace (a - b) with a by (assert (b = 0) by lra; subst; ring). exact Ha.
Qed.

Theorem addition_exact_sound : forall prec emax (l r : itv) a b,
  (1 < prec)%Z -> (prec < emax)%Z ->
  fmt prec emax a -> fmt prec emax b -> in_itv l a -> in_itv r b ->
  is_linear_exact l (neg_itv r) -> rnd prec emax (a + b) = a + b.
Proof.
  intros prec emax l r a b Hp Hm Ha Hb Hla Hrb H.
  replace (a + b) with (a - (- b)) by ring.
  apply (linear_exact_sound prec emax l (neg_itv r)); try assumption.
  - assert (Hprec : Prec_gt_0 prec) by (unfold Prec_gt_0; lia). apply generic_format_opp. exact Hb.
  - unfold in_itv, neg_itv in *. simpl. lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** A value with an odd mantissa below the canonical exponent is not a float.  *)
(** ------------------------------------------------------------------------- *)


Lemma not_fmt_odd : forall prec emax k e c x,
  Z.odd k = true -> (e < c)%Z ->
  cexp radix2 (fexp prec emax) x = c -> x = IZR k * bpow radix2 e ->
  ~ fmt prec emax x.
Proof.
  intros prec emax k e c x Hk Hec Hc Hx Hf.
  pose proof (scaled_mantissa_generic radix2 (fexp prec emax) x Hf) as Hs.
  unfold scaled_mantissa in Hs. rewrite Hc, Hx in Hs.
  set (n := Ztrunc _) in Hs.
  assert (Hk' : IZR k = IZR n * bpow radix2 (c - e)).
  { rewrite <- Hs. rewrite !Rmult_assoc, <- !bpow_plus.
    replace (e + (- c + (c - e)))%Z with 0%Z by lia. simpl. ring. }
  destruct (c - e)%Z as [| p | p] eqn:Hd; [lia | | lia].
  rewrite <- (IZR_Zpower radix2 (Zpos p)) in Hk' by lia.
  rewrite <- mult_IZR in Hk'. apply eq_IZR in Hk'.
  change (Zpower radix2 (Zpos p)) with (Z.pow 2 (Zpos p)) in Hk'.
  rewrite Hk', Z.odd_mul, Z.odd_pow in Hk by lia.
  rewrite andb_false_r in Hk. discriminate.
Qed.

Lemma rnd_ne_of_not_fmt : forall prec emax x,
  (1 < prec)%Z -> ~ fmt prec emax x -> 0 < Rabs (rnd prec emax x - x).
Proof.
  intros prec emax x Hp Hn.
  assert (Hprec : Prec_gt_0 prec) by (unfold Prec_gt_0; lia).
  assert (Hv : Valid_exp (fexp prec emax)) by (unfold fexp; apply FLT_exp_valid; exact Hprec).
  apply Rabs_pos_lt. intro E. apply Hn.
  replace x with (rnd prec emax x) by lra.
  unfold fmt, rnd. apply (generic_format_round radix2 (fexp prec emax) (Znearest (fun z => negb (Z.even z)))). 
Qed.

Lemma mag_of_bounds : forall x e,
  bpow radix2 (e - 1) <= x < bpow radix2 e -> mag radix2 x = e :> Z.
Proof.
  intros x e H. apply mag_unique_pos. exact H.
Qed.

Lemma scaled_le : forall a b e, (a <= b)%Z -> IZR a * bpow radix2 e <= IZR b * bpow radix2 e.
Proof.
  intros a b e H. apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; exact H].
Qed.

Lemma scaled_lt : forall a b e, (a < b)%Z -> IZR a * bpow radix2 e < IZR b * bpow radix2 e.
Proof.
  intros a b e H. apply Rmult_lt_compat_r; [apply bpow_gt_0 | apply IZR_lt; exact H].
Qed.

Lemma bpow_as_scaled : forall k e, (0 <= k)%Z ->
  bpow radix2 (k + e) = IZR (Zpower radix2 k) * bpow radix2 e.
Proof. intros k e H. rewrite bpow_plus, IZR_Zpower by exact H. reflexivity. Qed.
