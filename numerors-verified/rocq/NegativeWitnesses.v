From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool.
From Flocq Require Import Core.Core.
From IvalVerified Require IvalSpec.
From NumerorsVerified Require Import
  NumScalar FieldInterval ErrorModel NumerorsValue NumerorsTransfer UpstreamModels.

(** * Negative witnesses: Frama-C 34.0~beta / master defects in the Numerors
    domain refuted, fixes proved.

    WITNESS bug_elementary_log2_zero issue=#130
    WITNESS bug_pow2_scaling_underflow issue=#131
    WITNESS bug_backward_compare_on_reals issue=#132
    WITNESS bug_int_to_float_cast_exact issue=#133
    WITNESS bug_sqrt_infinite_bound_hang issue=#134
    WITNESS bug_sqrt_absolute_scale issue=#135
    WITNESS bug_double_interval_real_bounds issue=#136
    WITNESS bug_represents_double_rounding issue=#137
    WITNESS bug_cast_singleton_real_rounding issue=#138
    WITNESS bug_sterbenz_zero_endpoint issue=#139

    Each [refute_buggy_<id>] theorem shows the upstream model violates the
    specification on a concrete witness; each [fixed_<id>_satisfies_spec]
    theorem shows the verified version does not.  #108 and #109 (the
    elementary thresholds and the real-value Sterbenz test) are proved in
    builtins-float-verified and fixed here by [elementary_abs] and
    [linear_exact]. *)

Open Scope R_scope.

Lemma Q2R_scaled : forall m k, Q2R (Qmake m (Pos.pow 2 k)) = IZR m * bpow radix2 (- Zpos k).
Proof.
  intros m k. rewrite Q2R_make, bpow_opp.
  replace (Zpos (Pos.pow 2 k)) with (2 ^ Zpos k)%Z by (rewrite Pos2Z.inj_pow; reflexivity).
  rewrite <- bpow_Zpow by lia. reflexivity.
Qed.

Lemma exact_value_sound : forall q fm, is_float fm (Q2R q) ->
  gamma_value (VRepr (mk_repr (singleton q) zero zero fm)) (Q2R q) (Q2R q).
Proof.
  intros q fm H. split; [apply singleton_sound |].
  split; [rewrite Rminus_diag; apply gamma_zero |].
  split; [intros Z; unfold Rdiv; rewrite Rminus_diag, Rmult_0_l; apply gamma_zero | exact H].
Qed.

Lemma Q2R_lt_of : forall a b, qlt a b = true -> Q2R a < Q2R b.
Proof. intros a b H. apply qlt_spec. exact H. Qed.

(** ------------------------------------------------------------------------- *)
(** bug_elementary_log2_zero (IEEE754.ml:217-226, rational.ml log2, #130).    *)
(** [double x = 1e-400; x * 3.0]: the literal rounds to +0, so its real value *)
(** is 1e-400 and its absolute error -1e-400; the product is not flagged      *)
(** exact and its float interval is [0 .. 0].                                  *)
(** ------------------------------------------------------------------------- *)

Definition e400 : Q := Qmake 1 (Pos.pow 10 400).
Definition approx_x400 : itv := add (singleton e400) (singleton (qneg e400)).
Definition approx_y400 : itv := mul approx_x400 (singleton 3%Q).

Theorem refute_buggy_elementary_log2_zero :
  mul_exact_upstream (singleton e400) (singleton 3%Q) = false /\
  elementary_upstream F64 approx_y400 = None.
Proof. split; vm_compute; reflexivity. Qed.

Theorem fixed_elementary_log2_zero_satisfies_spec :
  elementary_abs F64 approx_y400 = zero /\
  forall x, gamma approx_y400 x -> gamma (elementary_abs F64 approx_y400) (rnd F64 x - x).
Proof.
  split; [vm_compute; reflexivity |]. intros x H. apply elementary_abs_sound. exact H.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_pow2_scaling_underflow (IEEE754.ml:444-450, 470-476, #131).          *)
(** [3 * 2^-1074] (a subnormal float) times [0.5].                            *)
(** ------------------------------------------------------------------------- *)

Definition x3 : Q := Qmake 3 (Pos.pow 2 1074).
Definition half : Q := Qmake 1 2.

Lemma x3_R : Q2R x3 = IZR 3 * bpow radix2 (-1074).
Proof. apply Q2R_scaled. Qed.

Lemma half_R : Q2R half = IZR 1 * bpow radix2 (-1).
Proof. apply (Q2R_scaled 1 1). Qed.

Lemma x3_half_R : Q2R x3 * Q2R half = IZR 3 * bpow radix2 (-1075).
Proof.
  rewrite x3_R, half_R. rewrite Rmult_1_l, Rmult_assoc, <- bpow_plus. reflexivity.
Qed.

Lemma x3_half_not_float : ~ is_float F64 (Q2R x3 * Q2R half).
Proof.
  rewrite x3_half_R. apply (not_float_odd F64 3 (-1075) (-1074)); [reflexivity | lia | | reflexivity].
  unfold cexp, fexp, FLT_exp. simpl (emin_of F64). simpl (prec_of F64).
  rewrite (mag_of_bounds _ (-1073)).
  - reflexivity.
  - split.
    + replace (-1073 - 1)%Z with (1 + -1075)%Z by lia. rewrite bpow_as_scaled by lia.
      apply scaled_le. vm_compute. discriminate.
    + replace (-1073)%Z with (2 + -1075)%Z by lia. rewrite bpow_as_scaled by lia.
      apply scaled_lt. vm_compute. reflexivity.
Qed.

Theorem refute_buggy_pow2_scaling_underflow :
  mul_exact_upstream (singleton x3) (singleton half) = true /\
  rnd F64 (Q2R x3 * Q2R half) <> Q2R x3 * Q2R half.
Proof.
  split; [vm_compute; reflexivity |]. apply rnd_moves_non_float. exact x3_half_not_float.
Qed.

Lemma x3_float : is_float F64 (Q2R x3).
Proof. rewrite x3_R. apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia]. Qed.

Lemma half_float : is_float F64 (Q2R half).
Proof. rewrite half_R. apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia]. Qed.

Theorem fixed_pow2_scaling_underflow_satisfies_spec :
  normal_range F64 (mul (singleton x3) (singleton half)) = false /\
  gamma_value (mul_v (VRepr (mk_repr (singleton x3) zero zero F64))
                     (VRepr (mk_repr (singleton half) zero zero F64)))
              (Q2R x3 * Q2R half) (rnd F64 (Q2R x3 * Q2R half)).
Proof.
  split; [vm_compute; reflexivity |].
  apply mul_v_sound; try reflexivity; try apply x3_float; try apply half_float;
    apply exact_value_sound; [apply x3_float | apply half_float].
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_backward_compare_on_reals (IEEE754.ml:651-671, #132).                *)
(** [a = 1e16 + 1.0] (real 1e16+1, float 1e16, error in [-1 .. 1]) and        *)
(** [b = 1e16]: every execution takes the false branch of [a > b] and of      *)
(** [a != b].                                                                 *)
(** ------------------------------------------------------------------------- *)

Definition e16 : Q := inject_Z (10 ^ 16).
Definition e16p1 : Q := inject_Z (10 ^ 16 + 1).
Definition ra : repr := mk_repr (singleton e16p1) (mk_itv (Some (-1)%Q) (Some 1%Q)) top F64.
Definition rb : repr := mk_repr (singleton e16) zero zero F64.

Lemma e16_float : is_float F64 (Q2R e16).
Proof.
  unfold e16. rewrite Q2R_inject_Z. replace (IZR (10 ^ 16)) with (IZR (5 ^ 16) * bpow radix2 16).
  - apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia].
  - rewrite bpow_Zpow by lia. rewrite <- mult_IZR. f_equal.
Qed.

Lemma ra_sound : gamma_repr ra (Q2R e16p1) (Q2R e16).
Proof.
  split; [apply singleton_sound |]. split.
  - unfold e16, e16p1. rewrite !Q2R_inject_Z, plus_IZR. split; simpl; unfold Q2R; simpl; lra.
  - split; [intros _; apply top_sound | exact e16_float].
Qed.

Lemma rb_sound : gamma_repr rb (Q2R e16) (Q2R e16).
Proof. exact (exact_value_sound e16 F64 e16_float). Qed.

Theorem refute_buggy_backward_compare_on_reals :
  backward_gt_false_upstream ra rb = None /\
  gamma_repr ra (Q2R e16p1) (Q2R e16) /\ gamma_repr rb (Q2R e16) (Q2R e16) /\
  ~ (Q2R e16 > Q2R e16).
Proof.
  split; [vm_compute; reflexivity |]. split; [exact ra_sound |]. split; [exact rb_sound | lra].
Qed.

Theorem refute_buggy_backward_compare_on_reals_ne :
  backward_ne_false_upstream ra rb = None /\
  gamma_repr ra (Q2R e16p1) (Q2R e16) /\ gamma_repr rb (Q2R e16) (Q2R e16).
Proof. split; [vm_compute; reflexivity |]. split; [exact ra_sound | exact rb_sound]. Qed.

Theorem fixed_backward_compare_on_reals_satisfies_spec :
  (exists l r, backward_le_v (VRepr ra) (VRepr rb) = Some (l, r) /\
               gamma_value l (Q2R e16p1) (Q2R e16) /\ gamma_value r (Q2R e16) (Q2R e16)) /\
  (exists l r, backward_eq_v (VRepr ra) (VRepr rb) = Some (l, r) /\
               gamma_value l (Q2R e16p1) (Q2R e16) /\ gamma_value r (Q2R e16) (Q2R e16)).
Proof.
  split.
  - apply backward_le_v_sound; [exact ra_sound | exact rb_sound | lra].
  - apply backward_eq_v_sound; [exact ra_sound | exact rb_sound | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_int_to_float_cast_exact (domain.ml:127-140, #133).                    *)
(** [(float) 16777217].                                                       *)
(** ------------------------------------------------------------------------- *)

Definition n24 : Z := (2 ^ 24 + 1)%Z.
Definition iv24 : IvalSpec.itv := IvalSpec.inject_singleton n24.

Lemma iv24_gamma : IvalSpec.gamma iv24 n24.
Proof. unfold IvalSpec.gamma, iv24, IvalSpec.inject_singleton. simpl. repeat split; lia. Qed.

Lemma n24_not_float : ~ is_float F32 (IZR n24).
Proof.
  apply (not_float_odd F32 n24 0 1); [reflexivity | lia | | rewrite Rmult_1_r; reflexivity].
  unfold cexp, fexp, FLT_exp. simpl (emin_of F32). simpl (prec_of F32).
  rewrite (mag_of_bounds _ 25).
  - reflexivity.
  - split.
    + replace (25 - 1)%Z with (24 + 0)%Z by lia. rewrite bpow_as_scaled by lia. simpl (bpow radix2 0).
      rewrite Rmult_1_r. apply IZR_le. vm_compute. discriminate.
    + replace 25%Z with (25 + 0)%Z by lia. rewrite bpow_as_scaled by lia. simpl (bpow radix2 0).
      rewrite Rmult_1_r. apply IZR_lt. vm_compute. reflexivity.
Qed.

Theorem refute_buggy_int_to_float_cast_exact :
  IvalSpec.gamma iv24 n24 /\
  ~ gamma_value (int_cast_upstream F32 iv24) (IZR n24) (rnd F32 (IZR n24)).
Proof.
  split; [exact iv24_gamma |]. intros [_ [Ha _]].
  destruct Ha as [L U]. simpl in L, U. rewrite RMicromega.Q2R_0 in L, U.
  apply (rnd_moves_non_float F32 (IZR n24) n24_not_float). lra.
Qed.

Theorem fixed_int_to_float_cast_exact_satisfies_spec :
  gamma_value (int_cast_v F32 iv24) (IZR n24) (rnd F32 (IZR n24)).
Proof. apply int_cast_v_sound. exact iv24_gamma. Qed.

(** ------------------------------------------------------------------------- *)
(** bug_sqrt_infinite_bound_hang (rational.ml sqrt, #134).                    *)
(** [Q.inf] is [1/0]: no iteration of the refinement loop ever stops.         *)
(** ------------------------------------------------------------------------- *)

Theorem refute_buggy_sqrt_infinite_bound_hang : forall fuel scaling,
  rsqrt_upstream fuel 1 0 scaling = None.
Proof.
  induction fuel as [| k IH]; intros s; [reflexivity |].
  simpl rsqrt_upstream. replace (1 * 0 * s * s)%Z with 0%Z by ring.
  replace (0 * s)%Z with 0%Z by ring. simpl. apply IH.
Qed.

Definition upper_unbounded : itv := mk_itv (Some 1%Q) None.

Theorem fixed_sqrt_infinite_bound_hang_satisfies_spec :
  hi (sqrt_itv upper_unbounded) = None /\
  forall x, gamma upper_unbounded x -> gamma (sqrt_itv upper_unbounded) (sqrt x).
Proof.
  split; [reflexivity |]. intros x H. apply sqrt_sound; [exact H |].
  destruct H as [H _]. simpl in H. unfold Q2R in H. simpl in H. lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_sqrt_absolute_scale (IEEE754.ml:348-352, #135).                       *)
(** [x = 1/16], absolute error [a = 1/2]: [sqrt (x + a) - sqrt x = 1/2], the  *)
(** upstream formula gives [1/8], and the rounding error of a result in       *)
(** [[1/2, 1)] is far below the gap.                                          *)
(** ------------------------------------------------------------------------- *)

Theorem refute_buggy_sqrt_absolute_scale :
  sqrt_prop_upstream (/ 16) (/ 2) = / 8 /\
  sqrt (/ 16 + / 2) - sqrt (/ 16) = / 2 /\
  Q2R (elem_bound F64 (Qmake 3 4) (Qmake 3 4)) < 3 / 8.
Proof.
  split; [| split].
  - unfold sqrt_prop_upstream. replace (1 + / 2 / / 16) with (3 * 3) by field.
    rewrite sqrt_square by lra. field.
  - replace (/ 16 + / 2) with ((3 / 4) * (3 / 4)) by field.
    replace (/ 16) with ((/ 4) * (/ 4)) by field.
    rewrite !sqrt_square by lra. field.
  - assert (H : qlt (elem_bound F64 (Qmake 3 4) (Qmake 3 4)) (Qmake 3 8) = true) by (vm_compute; reflexivity).
    apply Q2R_lt_of in H. unfold Q2R at 2 in H. simpl in H. lra.
Qed.

Theorem fixed_sqrt_absolute_scale_satisfies_spec : forall a x f,
  gamma_value (VRepr a) x f ->
  gamma_value (sqrt_v (VRepr a)) (sqrt x) (rnd (format a) (sqrt f)) /\
  (0 < x -> 0 <= f -> sqrt f - sqrt x = (f - x) / (sqrt f + sqrt x)).
Proof.
  intros a x f H. split; [exact (sqrt_v_sound (VRepr a) x f H) |]. apply sqrt_diff.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_double_interval_real_bounds (value.ml:41-42, #136).                   *)
(** [Frama_C_double_interval(0.0, (double)0.1f)] returns [fl32(0.1)].         *)
(** ------------------------------------------------------------------------- *)

Definition f01 : Q := Qmake 13421773 (Pos.pow 2 27).
Definition tenth : Q := Qmake 1 10.
Definition r_zero : repr := mk_repr zero zero zero F64.
Definition r_b : repr := mk_repr (singleton tenth) (singleton (qsub f01 tenth)) top F64.

Lemma f01_float : is_float F64 (Q2R f01).
Proof.
  unfold f01. rewrite Q2R_scaled. apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma r_b_sound : gamma_repr r_b (Q2R tenth) (Q2R f01).
Proof.
  split; [apply singleton_sound |]. split.
  - rewrite <- qsub_R. apply singleton_sound.
  - split; [intros _; apply top_sound | exact f01_float].
Qed.

Lemma r_zero_sound : gamma_repr r_zero 0 0.
Proof.
  split; [apply gamma_zero |]. split; [rewrite Rminus_0_r; apply gamma_zero |].
  split; [intros X; lra | apply generic_format_0].
Qed.

Theorem refute_buggy_double_interval_real_bounds :
  gamma_repr r_zero 0 0 /\ gamma_repr r_b (Q2R tenth) (Q2R f01) /\
  0 <= Q2R f01 <= Q2R f01 /\ is_float F64 (Q2R f01) /\
  ~ gamma_value (double_interval_upstream r_zero r_b) (Q2R f01) (Q2R f01).
Proof.
  assert (Lt : Q2R tenth < Q2R f01) by (apply Q2R_lt_of; vm_compute; reflexivity).
  assert (P : 0 < Q2R tenth) by (unfold Q2R; simpl; lra).
  split; [exact r_zero_sound |]. split; [exact r_b_sound |].
  split; [lra |]. split; [exact f01_float |].
  intros [[_ U] _]. simpl in U. rewrite qmax_R in U. unfold zero, singleton in U. simpl in U.
  rewrite RMicromega.Q2R_0 in U. rewrite Rmax_right in U by lra. lra.
Qed.

Theorem fixed_double_interval_real_bounds_satisfies_spec :
  gamma_value (double_interval_v (VRepr r_zero) (VRepr r_b)) (Q2R f01) (Q2R f01).
Proof.
  apply (double_interval_v_sound _ _ 0 0 (Q2R tenth) (Q2R f01));
    [exact r_zero_sound | exact r_b_sound | | exact f01_float].
  assert (Lt : Q2R tenth < Q2R f01) by (apply Q2R_lt_of; vm_compute; reflexivity).
  assert (P : 0 < Q2R tenth) by (unfold Q2R; simpl; lra). lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_represents_double_rounding (rational.ml represents, #137).            *)
(** [q = 1 + 2^-24 + 10^-35] as a binary32 literal: binary64 first rounds it  *)
(** to the binary32 midpoint [1 + 2^-24], which then rounds to even ([1]).    *)
(** ------------------------------------------------------------------------- *)

Definition u_mid : R := 1 + bpow radix2 (-24).
Definition w_up : R := 1 + bpow radix2 (-23).
Definition q_dr : R := u_mid + / IZR (10 ^ 35).

Lemma bpow_small : forall e, (e < 0)%Z -> 0 < bpow radix2 e < 1.
Proof.
  intros e H. split; [apply bpow_gt_0 |]. replace 1 with (bpow radix2 0) by reflexivity.
  apply bpow_lt. exact H.
Qed.

Lemma tiny_pos : 0 < / IZR (10 ^ 35).
Proof. apply Rinv_0_lt_compat. apply IZR_lt. lia. Qed.

Lemma tiny_lt_53 : / IZR (10 ^ 35) < bpow radix2 (-53).
Proof.
  replace (-53)%Z with (Z.opp 53) by reflexivity. rewrite bpow_opp, bpow_Zpow by lia.
  apply Rinv_lt_contravar.
  - apply Rmult_lt_0_compat; apply IZR_lt; lia.
  - apply IZR_lt. vm_compute. reflexivity.
Qed.

Lemma mag_one_range : forall x, 1 <= x < 2 -> mag radix2 x = 1%Z :> Z.
Proof.
  intros x H. apply mag_of_bounds. simpl. unfold Z.pow_pos. simpl. lra.
Qed.

Lemma ulp_one_range : forall f x, 1 <= x < 2 ->
  ulp radix2 (fexp f) x = bpow radix2 (1 - prec_of f).
Proof.
  intros f x H. rewrite ulp_neq_0 by lra. unfold cexp. rewrite mag_one_range by exact H.
  unfold fexp, FLT_exp. rewrite Z.max_l; [reflexivity | destruct f; unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma u_mid_range : 1 < u_mid < 2.
Proof. unfold u_mid. pose proof (bpow_small (-24) ltac:(lia)). lra. Qed.

Lemma w_up_range : 1 < w_up < 2.
Proof. unfold w_up. pose proof (bpow_small (-23) ltac:(lia)). lra. Qed.

Lemma u_mid_scaled : u_mid = IZR (2 ^ 24 + 1) * bpow radix2 (-24).
Proof.
  unfold u_mid. rewrite plus_IZR, Rmult_plus_distr_r, <- bpow_Zpow by lia.
  rewrite <- bpow_plus. simpl (24 + -24)%Z. simpl (bpow radix2 0). lra.
Qed.

Lemma w_up_scaled : w_up = IZR (2 ^ 23 + 1) * bpow radix2 (-23).
Proof.
  unfold w_up. rewrite plus_IZR, Rmult_plus_distr_r, <- bpow_Zpow by lia.
  rewrite <- bpow_plus. simpl (23 + -23)%Z. simpl (bpow radix2 0). lra.
Qed.

Lemma u_mid_f64 : is_float F64 u_mid.
Proof.
  rewrite u_mid_scaled. apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma w_up_f32 : is_float F32 w_up.
Proof.
  rewrite w_up_scaled. apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma one_f32 : is_float F32 1.
Proof.
  replace 1 with (IZR 1 * bpow radix2 0) by (simpl; lra).
  apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma pred_in_range : forall f x, 1 < x < 2 ->
  pred radix2 (fexp f) x = x - bpow radix2 (1 - prec_of f).
Proof.
  intros f x H. rewrite pred_eq_pos by lra. unfold pred_pos.
  rewrite mag_one_range by lra. simpl (1 - 1)%Z.
  rewrite Req_bool_false by (simpl; lra). rewrite ulp_one_range by lra. reflexivity.
Qed.

Lemma succ_in_range : forall f x, 1 <= x < 2 ->
  succ radix2 (fexp f) x = x + bpow radix2 (1 - prec_of f).
Proof.
  intros f x H. rewrite succ_eq_pos by lra. rewrite ulp_one_range by exact H. reflexivity.
Qed.

Lemma rnd64_q_dr : rnd F64 q_dr = u_mid.
Proof.
  pose proof tiny_pos as T. pose proof tiny_lt_53 as T53. pose proof u_mid_range as U.
  assert (B52 : bpow radix2 (-52) = 2 * bpow radix2 (-53)).
  { replace (-52)%Z with (1 + -53)%Z by lia. rewrite bpow_plus. reflexivity. }
  unfold rnd, q_dr. apply Rle_antisym.
  - apply (round_N_le_midp radix2 (fexp F64) (fun z => negb (Z.even z))); [exact u_mid_f64 |].
    rewrite succ_in_range by lra. simpl (1 - prec_of F64)%Z. lra.
  - apply (round_N_ge_midp radix2 (fexp F64) (fun z => negb (Z.even z))); [exact u_mid_f64 |].
    rewrite pred_in_range by lra. simpl (1 - prec_of F64)%Z. lra.
Qed.

Lemma rnd32_u_mid : rnd F32 u_mid = 1.
Proof.
  pose proof u_mid_range as U. pose proof w_up_range as W. pose proof (bpow_gt_0 radix2 (-24)) as P24.
  assert (B23 : bpow radix2 (-23) = 2 * bpow radix2 (-24)).
  { replace (-23)%Z with (1 + -24)%Z by lia. rewrite bpow_plus. reflexivity. }
  assert (DN : round radix2 (fexp F32) Zfloor u_mid = 1).
  { apply (round_DN_eq radix2 (fexp F32)); [exact one_f32 |]. rewrite succ_in_range by lra.
    simpl (1 - prec_of F32)%Z. unfold u_mid. lra. }
  assert (UP : round radix2 (fexp F32) Zceil u_mid = w_up).
  { apply (round_UP_eq radix2 (fexp F32)); [exact w_up_f32 |]. rewrite pred_in_range by lra.
    simpl (1 - prec_of F32)%Z. unfold u_mid, w_up. lra. }
  unfold rnd. rewrite round_N_middle; rewrite ?DN, ?UP.
  - assert (SM : Zfloor (scaled_mantissa radix2 (fexp F32) u_mid) = (2 ^ 23)%Z).
    { apply Zfloor_imp. unfold scaled_mantissa, cexp. rewrite mag_one_range by lra.
      unfold fexp, FLT_exp, emin_of, emax_of, prec_of.
      rewrite u_mid_scaled, Rmult_assoc, <- bpow_plus.
      replace (-24 + - Z.max (1 - 24) (3 - 128 - 24))%Z with (-1)%Z by lia.
      replace (bpow radix2 (-1)) with (/ 2) by (simpl; lra).
      change (2 ^ 24)%Z with 16777216%Z. change (2 ^ 23)%Z with 8388608%Z.
      rewrite !plus_IZR. split; lra. }
    rewrite SM. reflexivity.
  - unfold u_mid, w_up. lra.
Qed.

Lemma rnd32_q_dr : rnd F32 q_dr = w_up.
Proof.
  pose proof tiny_pos as T. pose proof tiny_lt_53 as T53. pose proof w_up_range as W. pose proof (bpow_gt_0 radix2 (-24)) as P24.
  assert (B23 : bpow radix2 (-23) = 2 * bpow radix2 (-24)).
  { replace (-23)%Z with (1 + -24)%Z by lia. rewrite bpow_plus. reflexivity. }
  assert (B24 : bpow radix2 (-53) < bpow radix2 (-24)) by (apply bpow_lt; lia).
  unfold rnd, q_dr. apply Rle_antisym.
  - apply (round_N_le_midp radix2 (fexp F32) (fun z => negb (Z.even z))); [exact w_up_f32 |].
    rewrite succ_in_range by lra. simpl (1 - prec_of F32)%Z. unfold u_mid, w_up. lra.
  - apply (round_N_ge_midp radix2 (fexp F32) (fun z => negb (Z.even z))); [exact w_up_f32 |].
    rewrite pred_in_range by lra. simpl (1 - prec_of F32)%Z. unfold u_mid, w_up. lra.
Qed.

Theorem refute_buggy_represents_double_rounding :
  represents_upstream F32 q_dr = 1 /\ rnd F32 q_dr = w_up /\ w_up <> 1.
Proof.
  split; [simpl; rewrite rnd64_q_dr; exact rnd32_u_mid |].
  split; [exact rnd32_q_dr | pose proof w_up_range; lra].
Qed.

(** The verified constant rounds the rational once and abstracts that value. *)
Definition q_dr_Q : Q := Qplus (Qplus 1 (Qmake 1 (Pos.pow 2 24))) (Qmake 1 (Pos.pow 10 35)).

Lemma q_dr_Q_R : Q2R q_dr_Q = q_dr.
Proof.
  unfold q_dr_Q, q_dr, u_mid. rewrite !Q2R_plus, (Q2R_scaled 1 24), !Q2R_make.
  replace (IZR (Zpos (Pos.pow 10 35))) with (IZR (10 ^ 35)) by (rewrite Pos2Z.inj_pow; reflexivity).
  change (Z.opp 24) with (-24)%Z. unfold Rdiv. rewrite Rinv_1. ring.
Qed.

Theorem fixed_represents_double_rounding_satisfies_spec :
  gamma_value (constant_v F32 q_dr_Q) q_dr w_up.
Proof. rewrite <- q_dr_Q_R, <- rnd32_q_dr, <- q_dr_Q_R. apply constant_v_sound. Qed.

(** ------------------------------------------------------------------------- *)
(** bug_cast_singleton_real_rounding (IEEE754.ml:601-611, 637-640, #138).    *)
(** Two binary64 values with the same real value [1/160] and different      *)
(** errors, both representable in binary32: the upstream cast gives both the *)
(** same absolute error, so one of the two pairs is lost.                    *)
(** ------------------------------------------------------------------------- *)

Definition r160 : Q := Qmake 1 160.
Definition g1 : Q := Qmake 838861 (Pos.pow 2 27).
Definition g2 : Q := Qmake 838860 (Pos.pow 2 27).

Definition single_repr (r g : Q) : repr :=
  mk_repr (singleton r) (singleton (qsub g r)) top F64.

Lemma g_f32 : forall m, (Z.abs m < 2 ^ 24)%Z -> is_float F32 (Q2R (Qmake m (Pos.pow 2 27))).
Proof.
  intros m H. rewrite Q2R_scaled. apply float_of_scaled; [exact H | unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma single_repr_sound : forall r m, (Z.abs m < 2 ^ 24)%Z ->
  gamma_repr (single_repr r (Qmake m (Pos.pow 2 27))) (Q2R r) (Q2R (Qmake m (Pos.pow 2 27))).
Proof.
  intros r m H. split; [apply singleton_sound |]. split.
  - rewrite <- qsub_R. apply singleton_sound.
  - split; [intros _; apply top_sound | apply float32_is_float64; apply g_f32; exact H].
Qed.

Theorem refute_buggy_cast_singleton_real_rounding :
  gamma_repr (single_repr r160 g1) (Q2R r160) (Q2R g1) /\
  gamma_repr (single_repr r160 g2) (Q2R r160) (Q2R g2) /\
  (rnd F32 (Q2R g1) - Q2R r160 <> cast_singleton_upstream_abs (Q2R r160) \/
   rnd F32 (Q2R g2) - Q2R r160 <> cast_singleton_upstream_abs (Q2R r160)).
Proof.
  split; [apply single_repr_sound; lia |]. split; [apply single_repr_sound; lia |].
  rewrite !rnd_generic by (apply g_f32; lia).
  assert (D : Q2R g1 <> Q2R g2).
  { unfold g1, g2. rewrite !Q2R_scaled. pose proof (bpow_gt_0 radix2 (- Zpos 27)).
    intro E. apply Rmult_eq_reg_r in E; [| lra]. apply eq_IZR in E. discriminate. }
  destruct (Req_dec (Q2R g1 - Q2R r160) (cast_singleton_upstream_abs (Q2R r160))) as [E | E].
  - right. intro E'. apply D. lra.
  - left. exact E.
Qed.

Theorem fixed_cast_singleton_real_rounding_satisfies_spec :
  gamma_value (cast_v F32 (VRepr (single_repr r160 g1))) (Q2R r160) (rnd F32 (Q2R g1)) /\
  gamma_value (cast_v F32 (VRepr (single_repr r160 g2))) (Q2R r160) (rnd F32 (Q2R g2)).
Proof.
  split; apply (cast_v_sound F64 F32 _ (Q2R r160)); try reflexivity;
    try (apply float32_is_float64; apply g_f32; lia); apply single_repr_sound; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_sterbenz_zero_endpoint (master IEEE754.ml:375-395, #139).            *)
(** [l] in [0 .. 4], [r] in [0 .. 1]: [3 - fl(0.1)] is rounded.               *)
(** ------------------------------------------------------------------------- *)

Definition itv04 : itv := mk_itv (Some 0%Q) (Some 4%Q).
Definition itv01 : itv := mk_itv (Some 0%Q) (Some 1%Q).
Definition d01 : Z := 3602879701896397%Z.
Definition k3 : Z := (3 * 2 ^ 55 - d01)%Z.

Lemma d01_float : is_float F64 (IZR d01 * bpow radix2 (-55)).
Proof. apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia]. Qed.

Lemma three_float : is_float F64 3.
Proof.
  replace 3 with (IZR 3 * bpow radix2 0) by (simpl; lra).
  apply float_of_scaled; [vm_compute; reflexivity | unfold emin_of, emax_of, prec_of; lia].
Qed.

Lemma diff_scaled : 3 - IZR d01 * bpow radix2 (-55) = IZR k3 * bpow radix2 (-55).
Proof.
  unfold k3. rewrite minus_IZR, mult_IZR, Rmult_minus_distr_r.
  rewrite <- bpow_Zpow by lia. rewrite Rmult_assoc, <- bpow_plus. simpl (55 + -55)%Z.
  simpl (bpow radix2 0). lra.
Qed.

Lemma diff_not_float : ~ is_float F64 (3 - IZR d01 * bpow radix2 (-55)).
Proof.
  rewrite diff_scaled. apply (not_float_odd F64 k3 (-55) (-51)); [reflexivity | lia | | reflexivity].
  unfold cexp, fexp, FLT_exp. simpl (emin_of F64). simpl (prec_of F64).
  rewrite (mag_of_bounds _ 2).
  - reflexivity.
  - split.
    + replace (2 - 1)%Z with (56 + -55)%Z by lia. rewrite bpow_as_scaled by lia.
      apply scaled_le. vm_compute. discriminate.
    + replace 2%Z with (57 + -55)%Z by lia. rewrite bpow_as_scaled by lia.
      apply scaled_lt. vm_compute. reflexivity.
Qed.

Lemma d01_range : 0 <= IZR d01 * bpow radix2 (-55) <= 1.
Proof.
  split; [apply Rmult_le_pos; [apply IZR_le; unfold d01; lia | apply bpow_ge_0] |].
  replace 1 with (IZR (2 ^ 55) * bpow radix2 (-55)).
  - apply scaled_le. vm_compute. discriminate.
  - rewrite <- bpow_Zpow by lia. rewrite <- bpow_plus. reflexivity.
Qed.

Theorem refute_buggy_sterbenz_zero_endpoint :
  linear_exact_master itv04 itv01 = true /\
  gamma itv04 3 /\ gamma itv01 (IZR d01 * bpow radix2 (-55)) /\
  is_float F64 3 /\ is_float F64 (IZR d01 * bpow radix2 (-55)) /\
  rnd F64 (3 - IZR d01 * bpow radix2 (-55)) <> 3 - IZR d01 * bpow radix2 (-55).
Proof.
  pose proof d01_range as R. pose proof d01_float as F. pose proof diff_not_float as N.
  remember (IZR d01 * bpow radix2 (-55)) as y eqn:Ey.
  split; [vm_compute; reflexivity |].
  split; [split; simpl; unfold Q2R; simpl; lra |].
  split; [split; simpl; unfold Q2R; simpl; lra |].
  split; [exact three_float |]. split; [exact F |].
  apply rnd_moves_non_float. exact N.
Qed.

Theorem fixed_sterbenz_zero_endpoint_satisfies_spec :
  linear_exact itv04 itv01 = false /\
  forall l r x y, is_float F64 x -> is_float F64 y -> gamma l x -> gamma r y ->
    linear_exact l r = true -> rnd F64 (x - y) = x - y.
Proof.
  split; [vm_compute; reflexivity |]. intros l r x y Hx Hy Hl Hr H.
  exact (linear_exact_sound F64 l r x y Hx Hy Hl Hr H).
Qed.
