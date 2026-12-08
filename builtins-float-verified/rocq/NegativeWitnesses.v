From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes FloatBuiltins FloatPow SplitMiscBuiltins IEEE754Helpers.
Import ListNotations.
Open Scope Z_scope.

(** * Negative witnesses: Frama-C 34.0~beta defects refuted, fixes proved.

    WITNESS bug_pow_nan_special_values issue=#106
    WITNESS bug_split_level_overflow issue=#107
    WITNESS bug_ieee754_elementary_threshold issue=#108
    WITNESS bug_ieee754_exactness_on_reals issue=#109
    WITNESS bug_watch_outside_fatal issue=#110

    Each [refute_buggy_<id>] theorem shows the upstream model violates the
    specification on a concrete witness; each [fixed_<id>_satisfies_spec]
    theorem shows the verified version does not. *)

(** ------------------------------------------------------------------------- *)
(** bug_pow_nan_special_values (float_interval.ml:918-929, issue #106).        *)
(** ------------------------------------------------------------------------- *)

Definition D53 : Z := prec_of Double.
Definition D1024 : Z := emax_of Double.
Definition HpD : 1 < D53 := prec_of_gt_1 Double.
Definition HmD : D53 < D1024 := prec_of_lt_emax Double.

Definition one_d : flt D53 D1024 := f_one D53 D1024 HpD HmD.
Definition nan_d : flt D53 D1024 := flt_nan D53 D1024.
Definition pzero_d : flt D53 D1024 := flt_pos_zero D53 D1024.

(** [y] in [-0 .. 1] and [x] in [+0 .. 1]. *)
Definition y_zero_one : fval D53 D1024 := FItv (flt_neg_zero D53 D1024) one_d false.
Definition x_zero_one : fval D53 D1024 := FItv pzero_d one_d false.

Lemma one_d_not_nan : flt_is_nan D53 D1024 one_d = false.
Proof. vm_compute. reflexivity. Qed.

Lemma pzero_is_zero : is_zero_flt D53 D1024 pzero_d = true.
Proof. vm_compute. reflexivity. Qed.

(** pow(NaN, y) with y in [-0 .. 1]: upstream returns NaN only, although
    pow(NaN, +0) = 1 for every libm satisfying Annex F. *)
Theorem refute_buggy_pow_nan_special_values : forall pw : bin_fn D53 D1024,
  pow_zero_spec one_d pw ->
  ~ gamma (pow_shape D53 D1024 HpD HmD pw FNaN y_zero_one) (pw nan_d pzero_d).
Proof.
  intros pw PZ H.
  assert (E : pow_shape D53 D1024 HpD HmD pw FNaN y_zero_one = FNaN) by (vm_compute; reflexivity).
  rewrite E in H. unfold gamma in H. rewrite (PZ nan_d pzero_d pzero_is_zero) in H.
  rewrite one_d_not_nan in H. discriminate.
Qed.

(** pow(x, NaN) with x in [+0 .. 1]: upstream returns NaN only, although
    pow(1, NaN) = 1. *)
Theorem refute_buggy_pow_nan_special_values_one : forall pw : bin_fn D53 D1024,
  pow_one_spec one_d pw ->
  ~ gamma (pow_shape D53 D1024 HpD HmD pw x_zero_one FNaN) (pw one_d nan_d).
Proof.
  intros pw P1 H.
  assert (E : pow_shape D53 D1024 HpD HmD pw x_zero_one FNaN = FNaN) by (vm_compute; reflexivity).
  rewrite E in H. unfold gamma in H. rewrite (P1 nan_d) in H.
  rewrite one_d_not_nan in H. discriminate.
Qed.

Ltac solve_flt_le := unfold flt_le; vm_compute; repeat split; try reflexivity; discriminate.

Theorem fixed_pow_nan_special_values_satisfies_spec : forall pw : bin_fn D53 D1024,
  pow_zero_spec one_d pw -> pow_one_spec one_d pw -> pow_nan_spec one_d pw ->
  pow_mono_spec HpD HmD pw ->
  gamma (pow D53 D1024 HpD HmD pw FNaN y_zero_one) (pw nan_d pzero_d) /\
  gamma (pow D53 D1024 HpD HmD pw x_zero_one FNaN) (pw one_d nan_d).
Proof.
  intros pw PZ P1 PN PM. split; apply pow_sound; try assumption; try exact I.
  - unfold y_zero_one, wf. solve_flt_le.
  - reflexivity.
  - unfold gamma, y_zero_one. vm_compute. split; repeat split; try reflexivity; discriminate.
  - unfold x_zero_one, wf. solve_flt_le.
  - unfold gamma, x_zero_one. vm_compute. split; repeat split; try reflexivity; discriminate.
  - reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_split_level_overflow (builtins_split.ml:159-171, issue #107).         *)
(** ------------------------------------------------------------------------- *)

Theorem refute_buggy_split_level_overflow : forall s,
  aux_split_upstream (2 ^ 62) s = SplitCrash.
Proof. intros s. reflexivity. Qed.

Theorem refute_buggy_split_level_overflow_max_int64 : forall s,
  aux_split_upstream (2 ^ 63 - 1) s = SplitCrash.
Proof. intros s. reflexivity. Qed.

Theorem fixed_split_level_overflow_satisfies_spec : forall s c,
  gamma_sv s c ->
  exists l, aux_split (2 ^ 62) s = SplitStates l /\
            (exists p, In p l /\ gamma_sv p c) /\
            (forall p c', In p l -> gamma_sv p c' -> gamma_sv s c').
Proof.
  intros s c H. exists (split_v (2 ^ 62) s). split; [reflexivity |]. split.
  - apply split_v_cover. exact H.
  - intros p c' Hp Hc'. exact (split_v_pieces_included (2 ^ 62) s p c' Hp Hc').
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_watch_outside_fatal (builtins_watchpoint.ml:36-51, issue #110).       *)
(** ------------------------------------------------------------------------- *)

Theorem refute_buggy_watch_outside_fatal : forall (S : Type) (st : S),
  add_watch_upstream None (Some 2%Z) st = WatchFatal.
Proof. reflexivity. Qed.

Theorem fixed_watch_outside_fatal_satisfies_spec : forall (S : Type) size count (st : S),
  add_watch size count st = WatchStates [st].
Proof. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** bug_ieee754_elementary_threshold (IEEE754.ml:176-193, issue #108).        *)
(** x4 = 3 * fl(1e-20), the real value of the product before rounding.        *)
(** ------------------------------------------------------------------------- *)

Open Scope R_scope.

Definition K4 : Z := 19938419936773737.
Definition x4 : R := IZR K4 * bpow radix2 (-119).

Lemma x4_bounds : bpow radix2 (-65) <= x4 < bpow radix2 (-64).
Proof.
  unfold x4. split.
  - replace (-65)%Z with (54 + -119)%Z by lia. rewrite bpow_as_scaled by lia.
    apply scaled_le. vm_compute. discriminate.
  - replace (-64)%Z with (55 + -119)%Z by lia. rewrite bpow_as_scaled by lia.
    apply scaled_lt. vm_compute. reflexivity.
Qed.

Lemma x4_pos : 0 < x4.
Proof. pose proof x4_bounds. pose proof (bpow_gt_0 radix2 (-65)). lra. Qed.

Lemma x4_below_ulp_one : x4 < ulp_one 53.
Proof.
  unfold ulp_one, x4. replace (- (53))%Z with (66 + -119)%Z by lia.
  rewrite bpow_as_scaled by lia. apply scaled_lt. vm_compute. reflexivity.
Qed.

Lemma x4_not_fmt : ~ fmt 53 1024 x4.
Proof.
  apply (not_fmt_odd 53 1024 K4 (-119) (-117)).
  - vm_compute. reflexivity.
  - lia.
  - unfold cexp, fexp, FLT_exp, emin. rewrite (mag_of_bounds x4 (-64) x4_bounds). reflexivity.
  - reflexivity.
Qed.

Theorem refute_buggy_ieee754_elementary_threshold :
  elementary_abs_upstream 53 1024 (Rabs x4) (Rabs x4) = 0 /\
  0 < Rabs (rnd 53 1024 x4 - x4).
Proof.
  pose proof x4_pos as Hp. pose proof x4_below_ulp_one as Hu.
  pose proof (bpow_gt_0 radix2 (- (53))) as Hb.
  rewrite (Rabs_pos_eq x4) by lra. split.
  - unfold elementary_abs_upstream, machine_epsilon_upstream, machine_delta_upstream.
    unfold ulp_one in *.
    rewrite (Rle_bool_false _ _ Hu), (Rle_bool_false x4 (- bpow radix2 (- (53)))) by lra.
    simpl.
    rewrite andb_false_r. simpl. rewrite Rmult_0_r. apply Rmax_left. lra.
  - apply rnd_ne_of_not_fmt; [lia | exact x4_not_fmt].
Qed.

Theorem fixed_ieee754_elementary_threshold_satisfies_spec :
  Rabs (rnd 53 1024 x4 - x4) <= elementary_abs_fixed 53 1024 (Rabs x4) (Rabs x4) /\
  0 < elementary_abs_fixed 53 1024 (Rabs x4) (Rabs x4).
Proof.
  pose proof x4_pos as Hp. split.
  - apply elementary_abs_fixed_sound; [lia | lia | apply Rabs_pos | split; apply Rle_refl].
  - rewrite (Rabs_pos_eq x4) by lra.
    unfold elementary_abs_fixed, machine_epsilon_fixed.
    assert (Hn : smallest_normal 53 1024 <= x4).
    { pose proof x4_bounds as [H1 _]. eapply Rle_trans; [| exact H1].
      unfold smallest_normal, emin. apply bpow_le. lia. }
    rewrite (Rle_bool_true _ _ Hn).
    eapply Rlt_le_trans; [| apply Rmax_l].
    apply Rmult_lt_0_compat; apply bpow_gt_0.
Qed.

(** ------------------------------------------------------------------------- *)
(** bug_ieee754_exactness_on_reals (IEEE754.ml:381-394, issue #109).          *)
(** a5 = 1e10, r5 = fl(0.1) - fl32(0.1) = -53687091 * 2^-55: the real value   *)
(** of r5 is 0 (0.1 - 0.1), its floating-point value is not.                  *)
(** ------------------------------------------------------------------------- *)

Definition a5 : R := IZR 10000000000.
Definition r5 : R := IZR (-53687091) * bpow radix2 (-55).
Definition K5 : Z := 360287970189639679946312909.

Lemma x5_scaled : a5 + r5 = IZR K5 * bpow radix2 (-55).
Proof.
  unfold a5, r5, K5.
  replace 360287970189639679946312909%Z with (10000000000 * Zpower radix2 55 + -53687091)%Z
    by (vm_compute; reflexivity).
  rewrite plus_IZR, mult_IZR, IZR_Zpower by lia.
  rewrite Rmult_plus_distr_r, Rmult_assoc, <- bpow_plus.
  replace (55 + -55)%Z with 0%Z by lia. simpl. ring.
Qed.

Lemma x5_bounds : bpow radix2 (34 - 1) <= a5 + r5 < bpow radix2 34.
Proof.
  rewrite x5_scaled. split.
  - replace (34 - 1)%Z with (88 + -55)%Z by lia. rewrite bpow_as_scaled by lia.
    apply scaled_le. vm_compute. discriminate.
  - replace 34%Z with (89 + -55)%Z by lia. rewrite bpow_as_scaled by lia.
    apply scaled_lt. vm_compute. reflexivity.
Qed.

Lemma x5_not_fmt : ~ fmt 53 1024 (a5 + r5).
Proof.
  apply (not_fmt_odd 53 1024 K5 (-55) (-19)).
  - vm_compute. reflexivity.
  - lia.
  - unfold cexp, fexp, FLT_exp, emin. rewrite (mag_of_bounds (a5 + r5) 34 x5_bounds). reflexivity.
  - exact x5_scaled.
Qed.

(** Upstream decides from the real values: [exact l = [1e10]], [exact r = [0]],
    hence "exact" (zero operand), although [1e10 + r5] is rounded. *)
Theorem refute_buggy_ieee754_exactness_on_reals :
  is_linear_exact (a5, a5) (neg_itv (0, 0)) /\
  0 < Rabs (rnd 53 1024 (a5 + r5) - (a5 + r5)).
Proof.
  split.
  - right. right. right. simpl. split; lra.
  - apply rnd_ne_of_not_fmt; [lia | exact x5_not_fmt].
Qed.

(** The fixed decision reads the floating-point bounds and keeps the error. *)
Theorem fixed_ieee754_exactness_on_reals_satisfies_spec :
  ~ is_linear_exact (a5, a5) (neg_itv (r5, r5)).
Proof.
  pose proof (bpow_gt_0 radix2 (-55)) as Hb0.
  assert (Hb1 : bpow radix2 (-55) < 1) by (replace 1 with (bpow radix2 0) by reflexivity; apply bpow_lt; lia).
  unfold is_linear_exact, neg_itv, a5, r5. simpl.
  rewrite Ropp_mult_distr_l, <- opp_IZR. simpl Z.opp.
  intros [[H1 H2] | [[H1 H2] | [[H1 H2] | [H1 H2]]]]; nra.
Qed.
