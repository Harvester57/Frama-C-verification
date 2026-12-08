(** * RteFloat: exact values of IEEE-754 floats, truncation, float-to-int

    Floats are CompCert's [Floats.float] (binary64) and [Floats.float32]
    (binary32), i.e. Flocq 4.2.2 [Binary.binary_float] with NaN payloads.
    This module gives:

    - [bf_to_Q]: the exact rational value of a finite float ([None] for
      NaN and infinities), computable and extractable;
    - [Qtrunc]: truncation toward zero, and [zofb_qtrunc]: CompCert's
      [IEEE754_extra.ZofB] is [Qtrunc] of the exact value;
    - [f2i_bounds_exact]: the RTE [Float_to_int] interval
      [lo - 1 < x < hi + 1] holds exactly when the truncation of [x] lies
      in [[lo, hi]] (C99 6.3.1.4p1), for every range containing 0;
    - the concrete rounding witnesses behind issue #194.

    The Reals connection ([bf_to_Q_B2R]) is the only part that depends on
    the Stdlib.Reals axioms. *)

From Stdlib Require Import ZArith Bool Lia QArith Qreals Reals Lra.
From Flocq Require Import Core IEEE754.Binary.
From compcert Require Import IEEE754_extra Floats.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Exact rational value                                                    *)
(* ========================================================================= *)

Definition dy_to_Q (s : bool) (m : positive) (e : Z) : Q :=
  match e with
  | Z0 => Qmake (if s then Z.neg m else Z.pos m) 1
  | Zpos p => Qmake ((if s then Z.neg m else Z.pos m) * Z.pow_pos 2 p) 1
  | Zneg p => Qmake (if s then Z.neg m else Z.pos m) (Pos.pow 2 p)
  end.

Definition bf_to_Q {prec emax : Z} (x : binary_float prec emax) : option Q :=
  match x with
  | B754_zero _ _ _ => Some (Qmake 0 1)
  | B754_finite _ _ s m e _ => Some (dy_to_Q s m e)
  | _ => None
  end.

Definition f64_to_Q (x : float) : option Q := bf_to_Q x.
Definition f32_to_Q (x : float32) : option Q := bf_to_Q x.

Lemma bf_to_Q_finite : forall prec emax (x : binary_float prec emax),
  is_finite prec emax x = true <-> exists q, bf_to_Q x = Some q.
Proof.
  intros prec emax [s|s|s pl Hpl|s m e He]; simpl; split; intros H; try discriminate;
    try (eexists; reflexivity); try (destruct H; discriminate); reflexivity.
Qed.

(** Truncation toward zero of a rational. *)
Definition Qtrunc (q : Q) : Z := Z.quot (Qnum q) (Z.pos (Qden q)).

Definition Qltb (a b : Q) : bool := negb (Qle_bool b a).

Lemma Qltb_spec : forall a b, Qltb a b = true <-> (a < b)%Q.
Proof.
  intros a b; unfold Qltb; rewrite negb_true_iff.
  split; intros H.
  - apply Qnot_le_lt; intros H'; apply Qle_bool_iff in H'; congruence.
  - destruct (Qle_bool b a) eqn:E; auto. apply Qle_bool_iff in E. exfalso; apply (Qlt_not_le a b); auto.
Qed.

(* ========================================================================= *)
(* 2. ZofB is the truncation of the exact value                               *)
(* ========================================================================= *)

Lemma pow_pos_2_eq : forall p, Z.pow_pos 2 p = Z.pos (Pos.pow 2 p).
Proof.
  intros p. unfold Z.pow_pos. rewrite Pos2Z.inj_pow_pos. reflexivity.
Qed.

Theorem zofb_qtrunc : forall prec emax (x : binary_float prec emax),
  ZofB prec emax x = option_map Qtrunc (bf_to_Q x).
Proof.
  intros prec emax [s|s|s pl Hpl|s m [|p|p] He]; simpl; try reflexivity;
    unfold Qtrunc; simpl; f_equal.
  - destruct s; simpl; rewrite Z.quot_1_r; reflexivity.
  - destruct s; simpl; rewrite Z.quot_1_r; reflexivity.
  - rewrite pow_pos_2_eq. destruct s; simpl.
    + change (Z.neg m) with (- Z.pos m).
      rewrite Z.quot_opp_l by lia. rewrite Z.quot_div_nonneg by lia. reflexivity.
    + rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. Exactness of the Float_to_int interval                                  *)
(* ========================================================================= *)

Lemma quot_bounds_pos : forall n d, 0 < d -> 0 <= n ->
  d * Z.quot n d <= n < d * Z.quot n d + d.
Proof.
  intros n d Hd Hn. rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod n d ltac:(lia)). pose proof (Z.mod_pos_bound n d Hd). lia.
Qed.

Lemma quot_bounds_neg : forall n d, 0 < d -> n < 0 ->
  d * Z.quot n d - d < n <= d * Z.quot n d.
Proof.
  intros n d Hd Hn.
  replace n with (- (- n)) by lia. rewrite Z.quot_opp_l by lia.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod (- n) d ltac:(lia)). pose proof (Z.mod_pos_bound (- n) d Hd). lia.
Qed.

(** C99 6.3.1.4p1: for a range [[lo, hi]] containing 0, the strict
    interval [(lo - 1, hi + 1)] on the exact value is exactly the
    representability of the truncation. *)
Theorem f2i_bounds_exact : forall (q : Q) (lo hi : Z), lo <= 0 <= hi ->
  ((inject_Z (lo - 1) < q)%Q /\ (q < inject_Z (hi + 1))%Q) <->
  (lo <= Qtrunc q <= hi).
Proof.
  intros [n d] lo hi Hr. unfold Qlt, Qtrunc, inject_Z; simpl.
  rewrite !Z.mul_1_r.
  set (D := Z.pos d). assert (HD : 0 < D) by (unfold D; lia).
  destruct (Z_lt_le_dec n 0) as [Hn | Hn].
  - pose proof (quot_bounds_neg n D HD Hn) as [B1 B2].
    assert (Z.quot n D <= 0).
    { destruct (Z_le_gt_dec (Z.quot n D) 0); auto. nia. }
    split.
    + intros [H1 H2]. split; [| lia].
      destruct (Z_le_gt_dec lo (Z.quot n D)); auto. nia.
    + intros [H1 H2]. split; nia.
  - pose proof (quot_bounds_pos n D HD Hn) as [B1 B2].
    assert (0 <= Z.quot n D) by (rewrite Z.quot_div_nonneg by lia; apply Z.div_pos; lia).
    split.
    + intros [H1 H2]. split; [lia |].
      destruct (Z_le_gt_dec (Z.quot n D) hi); auto. nia.
    + intros [H1 H2]. split; nia.
Qed.

(** The float form: for a finite float, the guard on its exact value
    holds iff [ZofB] (CompCert's conversion) succeeds inside the range. *)
Theorem f2i_float_exact : forall prec emax (x : binary_float prec emax) q lo hi,
  lo <= 0 <= hi -> bf_to_Q x = Some q ->
  ((inject_Z (lo - 1) < q)%Q /\ (q < inject_Z (hi + 1))%Q) <->
  (exists z, ZofB prec emax x = Some z /\ lo <= z <= hi).
Proof.
  intros prec emax x q lo hi Hr Hq. rewrite f2i_bounds_exact by exact Hr.
  rewrite zofb_qtrunc, Hq; simpl. split.
  - intros H; exists (Qtrunc q); auto.
  - intros [z [Hz Hb]]; inversion Hz; subst; auto.
Qed.

(** CompCert's ranged conversion is [ZofB] filtered by the range. *)
Theorem zofb_range_exact : forall prec emax (x : binary_float prec emax) q lo hi,
  lo <= 0 <= hi -> bf_to_Q x = Some q ->
  ((inject_Z (lo - 1) < q)%Q /\ (q < inject_Z (hi + 1))%Q) <->
  ZofB_range prec emax x lo hi = Some (Qtrunc q).
Proof.
  intros prec emax x q lo hi Hr Hq. rewrite f2i_bounds_exact by exact Hr.
  unfold ZofB_range. rewrite zofb_qtrunc, Hq; simpl.
  destruct (lo <=? Qtrunc q) eqn:E1; destruct (Qtrunc q <=? hi) eqn:E2; simpl;
    rewrite ?Z.leb_le, ?Z.leb_gt in *; split; intros H; try lia; try discriminate; auto.
Qed.

(* ========================================================================= *)
(* 4. Rounding witnesses (issue #194)                                         *)
(* ========================================================================= *)

Definition f32_of_Z (z : Z) : float32 := IEEE754_extra.BofZ 24 128 eq_refl eq_refl z.
Definition f64_of_Z (z : Z) : float := IEEE754_extra.BofZ 53 1024 eq_refl eq_refl z.

(** [a = 2147483520.0f] is the largest binary32 below [2^31]; the exact
    sum [a + 64] is below [2^31] but rounds (ties to even) to [2^31]. *)
Definition w32_a : float32 := f32_of_Z 2147483520.
Definition w32_b : float32 := f32_of_Z 64.

Theorem w32_exact_sum_below : forall qa qb,
  f32_to_Q w32_a = Some qa -> f32_to_Q w32_b = Some qb ->
  (qa + qb < inject_Z 2147483648)%Q.
Proof.
  intros qa qb Ha Hb. vm_compute in Ha, Hb. inversion Ha; inversion Hb; subst.
  unfold Qlt; simpl; lia.
Qed.

Theorem w32_rounded_sum_overflows :
  ZofB 24 128 (Float32.add w32_a w32_b) = Some 2147483648.
Proof. vm_compute. reflexivity. Qed.

(** Same for binary64 and [long long]: [2^63 - 1024 + 512] rounds to [2^63]. *)
Definition w64_d : float := f64_of_Z 9223372036854774784.
Definition w64_e : float := f64_of_Z 512.

Theorem w64_exact_sum_below : forall qd qe,
  f64_to_Q w64_d = Some qd -> f64_to_Q w64_e = Some qe ->
  (qd + qe < inject_Z 9223372036854775808)%Q.
Proof.
  intros qd qe Hd He. vm_compute in Hd, He. inversion Hd; inversion He; subst.
  unfold Qlt; simpl; lia.
Qed.

Theorem w64_rounded_sum_overflows :
  ZofB 53 1024 (Float.add w64_d w64_e) = Some 9223372036854775808.
Proof. vm_compute. reflexivity. Qed.

(* ========================================================================= *)
(* 5. Connection with Flocq's real semantics                                  *)
(* ========================================================================= *)

Lemma cond_sign_eq : forall (s : bool) (m : positive), (if s then Z.neg m else Z.pos m) = cond_Zopp s (Z.pos m).
Proof. intros [] m; reflexivity. Qed.

Lemma dy_to_Q_B2R : forall prec emax s m e (H : SpecFloat.bounded prec emax m e = true),
  B2R prec emax (B754_finite prec emax s m e H) = Q2R (dy_to_Q s m e).
Proof.
  intros prec emax s m e H. unfold B2R, F2R, Q2R, dy_to_Q.
  cbn [Fnum Fexp Qnum Qden]. rewrite cond_sign_eq.
  destruct e as [|p|p]; cbn [Qnum Qden].
  - simpl bpow. rewrite Rinv_1. reflexivity.
  - change (bpow radix2 (Z.pos p)) with (IZR (Z.pow_pos 2 p)).
    rewrite mult_IZR, Rinv_1, Rmult_1_r. reflexivity.
  - change (bpow radix2 (Z.neg p)) with (/ IZR (Z.pow_pos 2 p))%R.
    rewrite pow_pos_2_eq. reflexivity.
Qed.

Theorem bf_to_Q_B2R : forall prec emax (x : binary_float prec emax) q,
  bf_to_Q x = Some q -> B2R prec emax x = Q2R q.
Proof.
  intros prec emax [s|s|s pl Hpl|s m e He] q H; simpl in H; inversion H; subst.
  - unfold Q2R; simpl. lra.
  - apply dy_to_Q_B2R.
Qed.

Lemma Qlt_R : forall a b, (a < b)%Q <-> (Q2R a < Q2R b)%R.
Proof. intros a b; split; [apply Qlt_Rlt | apply Rlt_Qlt]. Qed.

Lemma Q2R_inj : forall n, Q2R (inject_Z n) = IZR n.
Proof. intros n; unfold Q2R, inject_Z; simpl. rewrite Rinv_1. ring. Qed.

(** The float-to-int guard in Flocq's real semantics. *)
Theorem f2i_real_exact : forall prec emax (x : binary_float prec emax) lo hi,
  lo <= 0 <= hi -> is_finite prec emax x = true ->
  ((IZR (lo - 1) < B2R prec emax x)%R /\ (B2R prec emax x < IZR (hi + 1))%R) <->
  (exists z, ZofB prec emax x = Some z /\ lo <= z <= hi).
Proof.
  intros prec emax x lo hi Hr Hf.
  destruct (proj1 (bf_to_Q_finite prec emax x) Hf) as [q Hq].
  rewrite (bf_to_Q_B2R _ _ _ _ Hq). rewrite <- (f2i_float_exact _ _ x q lo hi Hr Hq).
  rewrite !Qlt_R, !Q2R_inj. tauto.
Qed.
