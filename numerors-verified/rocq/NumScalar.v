From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool.
From Flocq Require Import Core.Core.

(** * Scalars of the Numerors domain.

    Upstream, the field of the Numerors abstractions is [Rational]
    ([src/lib/arithmetic/rational.ml]): Zarith [Q.t], with [Q.inf],
    [Q.minus_inf] and [Q.undef] as extra elements.  The verified core keeps
    finite rationals ([Stdlib.QArith.Q]) for the scalars, and represents the
    infinite interval bounds explicitly with [option Q] in [FieldInterval];
    the undefined element never arises.  This file provides the computable
    rational helpers (min / max / normalisation / [log2] / [pow2] / integer
    square root), each related to the real numbers through [Q2R].

    Every function avoids [Z.sqrt], [Z.sqrtrem], [Z.even] and [Qred], whose
    audited extraction directives (copied from fval-verified) are dead-code
    stubs. *)

Open Scope Q_scope.

Definition qle (a b : Q) : bool := Qle_bool a b.
Definition qlt (a b : Q) : bool := negb (qle b a).
Definition qeq (a b : Q) : bool := Qeq_bool a b.
Definition qmin (a b : Q) : Q := if qle a b then a else b.
Definition qmax (a b : Q) : Q := if qle a b then b else a.
Definition qabs (a : Q) : Q := if qle 0 a then a else - a.

(** Normalisation by the gcd (keeps the numbers small; [Qred] is not used). *)
Definition qnorm (q : Q) : Q :=
  let n := Qnum q in
  let d := Zpos (Qden q) in
  let g := Z.gcd n d in
  Qmake (Z.div n g) (Z.to_pos (Z.div d g)).

Definition qadd (a b : Q) : Q := qnorm (a + b).
Definition qsub (a b : Q) : Q := qnorm (a - b).
Definition qmul (a b : Q) : Q := qnorm (a * b).
Definition qdiv (a b : Q) : Q := qnorm (a / b).
Definition qneg (a : Q) : Q := - a.

(** [pow2 e] = 2^e for any integer [e] ([Rational.pow2]). *)
Definition pow2q (e : Z) : Q :=
  if Z.leb 0 e then Qmake (Z.pow 2 e) 1 else Qmake 1 (Z.to_pos (Z.pow 2 (- e))).

(** [floor (log2 q)] for [q > 0] ([Rational.log2], lower bound). *)
Definition qlog2_floor (q : Q) : Z :=
  let middle := (Z.log2 (Qnum q) - Z.log2 (Zpos (Qden q)))%Z in
  if qle (pow2q middle) q then middle else (middle - 1)%Z.

(** ------------------------------------------------------------------------- *)
(** Integer square root by bisection (fuel-bounded, always sound).            *)
(** ------------------------------------------------------------------------- *)

(** Invariant: [lo * lo <= n < hi * hi] and [0 <= lo < hi]. *)
Fixpoint isqrt_aux (fuel : nat) (n lo hi : Z) : Z * Z :=
  match fuel with
  | O => (lo, hi)
  | S k =>
      if Z.leb (hi - lo) 1 then (lo, hi)
      else
        let mid := Z.div (lo + hi) 2 in
        if Z.leb (mid * mid) n then isqrt_aux k n mid hi else isqrt_aux k n lo mid
  end.

Fixpoint nat_of_log (p : positive) : nat :=
  match p with
  | xH => 1%nat
  | xO q => S (nat_of_log q)
  | xI q => S (nat_of_log q)
  end.

(** [isqrt n] for [n >= 0]: a pair [(lo, hi)] with [lo^2 <= n < hi^2]. *)
Definition isqrt (n : Z) : Z * Z :=
  match n with
  | Zpos p => isqrt_aux (S (nat_of_log p)) n 0 (n + 1)
  | _ => (0%Z, 1%Z)
  end.

(** ------------------------------------------------------------------------- *)
(** Real-number interpretation.                                               *)
(** ------------------------------------------------------------------------- *)

Open Scope R_scope.

Lemma qle_spec : forall a b, qle a b = true <-> Q2R a <= Q2R b.
Proof.
  intros a b. unfold qle. rewrite Qle_bool_iff. split.
  - apply Qle_Rle.
  - apply Rle_Qle.
Qed.

Lemma qle_false : forall a b, qle a b = false -> Q2R b < Q2R a.
Proof.
  intros a b H. destruct (Rlt_or_le (Q2R b) (Q2R a)) as [L | L]; [exact L |].
  apply qle_spec in L. congruence.
Qed.

Lemma qlt_spec : forall a b, qlt a b = true <-> Q2R a < Q2R b.
Proof.
  intros a b. unfold qlt. destruct (qle b a) eqn:E; simpl.
  - apply qle_spec in E. split; intro X; [discriminate X | lra].
  - apply qle_false in E. split; intros _; [exact E | reflexivity].
Qed.

Lemma qlt_false : forall a b, qlt a b = false -> Q2R b <= Q2R a.
Proof.
  intros a b H. destruct (Rle_or_lt (Q2R b) (Q2R a)) as [L | L]; [exact L |].
  apply qlt_spec in L. congruence.
Qed.

Lemma qeq_spec : forall a b, qeq a b = true <-> Q2R a = Q2R b.
Proof.
  intros a b. unfold qeq. rewrite Qeq_bool_iff. split.
  - apply Qeq_eqR.
  - apply eqR_Qeq.
Qed.

Lemma qmin_R : forall a b, Q2R (qmin a b) = Rmin (Q2R a) (Q2R b).
Proof.
  intros a b. unfold qmin. destruct (qle a b) eqn:E.
  - apply qle_spec in E. rewrite Rmin_left; lra.
  - apply qle_false in E. rewrite Rmin_right; lra.
Qed.

Lemma qmax_R : forall a b, Q2R (qmax a b) = Rmax (Q2R a) (Q2R b).
Proof.
  intros a b. unfold qmax. destruct (qle a b) eqn:E.
  - apply qle_spec in E. rewrite Rmax_right; lra.
  - apply qle_false in E. rewrite Rmax_left; lra.
Qed.

Lemma qabs_R : forall a, Q2R (qabs a) = Rabs (Q2R a).
Proof.
  intros a. unfold qabs. destruct (qle 0 a) eqn:E.
  - apply qle_spec in E. rewrite RMicromega.Q2R_0 in E. rewrite Rabs_pos_eq; lra.
  - apply qle_false in E. rewrite RMicromega.Q2R_0 in E. rewrite Q2R_opp, Rabs_left; lra.
Qed.

Lemma qnorm_R : forall q, Q2R (qnorm q) = Q2R q.
Proof.
  intros [n d]. unfold qnorm, Q2R. simpl.
  set (g := Z.gcd n (Zpos d)).
  assert (Hg : (0 < g)%Z).
  { unfold g. pose proof (Z.gcd_nonneg n (Zpos d)).
    destruct (Z.eq_dec (Z.gcd n (Zpos d)) 0) as [E | E]; [| lia].
    apply Z.gcd_eq_0 in E. lia. }
  destruct (Z.gcd_divide_l n (Zpos d)) as [n' Hn].
  destruct (Z.gcd_divide_r n (Zpos d)) as [d' Hd].
  fold g in Hn, Hd.
  assert (Hd' : (0 < d')%Z) by nia.
  rewrite Hn at 1. rewrite Hd at 1.
  rewrite !Z.div_mul by lia.
  rewrite Z2Pos.id by exact Hd'.
  rewrite Hn, Hd, !mult_IZR.
  assert (IZR g <> 0) by (apply not_0_IZR; lia).
  assert (IZR d' <> 0) by (apply not_0_IZR; lia).
  field. split; assumption.
Qed.

Lemma qadd_R : forall a b, Q2R (qadd a b) = Q2R a + Q2R b.
Proof. intros. unfold qadd. rewrite qnorm_R. apply Q2R_plus. Qed.

Lemma qsub_R : forall a b, Q2R (qsub a b) = Q2R a - Q2R b.
Proof. intros. unfold qsub. rewrite qnorm_R. apply Q2R_minus. Qed.

Lemma qmul_R : forall a b, Q2R (qmul a b) = Q2R a * Q2R b.
Proof. intros. unfold qmul. rewrite qnorm_R. apply Q2R_mult. Qed.

Lemma qdiv_R : forall a b, Q2R b <> 0 -> Q2R (qdiv a b) = Q2R a / Q2R b.
Proof.
  intros a b H. unfold qdiv. rewrite qnorm_R. apply Q2R_div.
  intro E. apply H. rewrite E. apply RMicromega.Q2R_0.
Qed.

Lemma qneg_R : forall a, Q2R (qneg a) = - Q2R a.
Proof. intros. unfold qneg. apply Q2R_opp. Qed.

Lemma Q2R_make : forall n d, Q2R (Qmake n d) = IZR n / IZR (Zpos d).
Proof. reflexivity. Qed.

Lemma bpow_Zpow : forall k, (0 <= k)%Z -> bpow radix2 k = IZR (2 ^ k).
Proof.
  intros k H. destruct k as [| p | p]; [reflexivity | | lia].
  rewrite <- IZR_Zpower by lia. reflexivity.
Qed.

Lemma pow2q_R : forall e, Q2R (pow2q e) = bpow radix2 e.
Proof.
  intros e. unfold pow2q. destruct (Z.leb_spec 0 e) as [H | H].
  - rewrite Q2R_make, bpow_Zpow by exact H. simpl (IZR (Zpos 1)). apply Rdiv_1_r.
  - rewrite Q2R_make.
    assert (Hp : (0 < Z.pow 2 (- e))%Z) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z2Pos.id by exact Hp.
    replace e with (- (- e))%Z at 2 by lia. rewrite bpow_opp, bpow_Zpow by lia.
    unfold Rdiv. rewrite Rmult_1_l. reflexivity.
Qed.

Lemma div_lt_div : forall x y z w, 0 < y -> 0 < w -> x * w < z * y -> x / y < z / w.
Proof.
  intros x y z w Hy Hw H. apply (Rmult_lt_reg_r (y * w)); [nra |].
  replace (x / y * (y * w)) with (x * w) by (field; lra).
  replace (z / w * (y * w)) with (z * y) by (field; lra). exact H.
Qed.

(** [qlog2_floor q] is [floor (log2 q)] for [q > 0]. *)
Lemma log2_bounds_Z : forall n, (0 < n)%Z -> (2 ^ Z.log2 n <= n < 2 ^ (Z.log2 n + 1))%Z.
Proof.
  intros n H. pose proof (Z.log2_spec n H) as [A B].
  rewrite Z.pow_succ_r in B by apply Z.log2_nonneg.
  rewrite Z.add_1_r, Z.pow_succ_r by apply Z.log2_nonneg. lia.
Qed.

Lemma qlog2_floor_spec : forall q, 0 < Q2R q ->
  bpow radix2 (qlog2_floor q) <= Q2R q < bpow radix2 (qlog2_floor q + 1).
Proof.
  intros [n d] Hq. rewrite Q2R_make in Hq.
  assert (Hd : 0 < IZR (Zpos d)) by (apply IZR_lt; lia).
  assert (Hn : (0 < n)%Z).
  { apply lt_IZR. apply (Rmult_lt_reg_r (/ IZR (Zpos d))); [apply Rinv_0_lt_compat; lra |].
    rewrite Rmult_0_l. exact Hq. }
  pose proof (log2_bounds_Z n Hn) as [Hn1 Hn2].
  pose proof (log2_bounds_Z (Zpos d) ltac:(lia)) as [Hd1 Hd2].
  set (a := Z.log2 n) in *. set (b := Z.log2 (Zpos d)) in *.
  assert (Ha : (0 <= a)%Z) by apply Z.log2_nonneg.
  assert (Hb : (0 <= b)%Z) by apply Z.log2_nonneg.
  rewrite Z.add_1_r, Z.pow_succ_r in Hn2, Hd2 by lia.
  apply IZR_le in Hn1. apply IZR_lt in Hn2. apply IZR_le in Hd1. apply IZR_lt in Hd2.
  rewrite mult_IZR in Hn2, Hd2.
  set (A := IZR (2 ^ a)) in *. set (B := IZR (2 ^ b)) in *.
  set (N := IZR n) in *. set (D := IZR (Zpos d)) in *.
  assert (PA : 0 < A) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
  assert (PB : 0 < B) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
  assert (Eab : forall k, bpow radix2 (a - b + k) = A * bpow radix2 k / B).
  { intros k. replace (a - b + k)%Z with (a + k + - b)%Z by lia.
    rewrite !bpow_plus, bpow_opp, bpow_Zpow by lia. fold A.
    rewrite (bpow_Zpow b) by lia. fold B. field. lra. }
  assert (Hlo : bpow radix2 (a - b - 1) < N / D).
  { replace (a - b - 1)%Z with (a - b + -1)%Z by lia. rewrite Eab.
    replace (bpow radix2 (-1)) with (/ 2) by (simpl; lra).
    replace (A * / 2 / B) with (A / (2 * B)) by (field; lra).
    apply div_lt_div; [nra | lra | nra]. }
  assert (Hhi : N / D < bpow radix2 (a - b + 1)).
  { rewrite Eab. replace (bpow radix2 1) with 2 by (simpl; lra).
    apply div_lt_div; [lra | lra | nra]. }
  unfold qlog2_floor. simpl Qnum. simpl Qden. fold a b.
  destruct (qle (pow2q (a - b)) (Qmake n d)) eqn:E.
  - apply qle_spec in E. rewrite pow2q_R, Q2R_make in E. rewrite Q2R_make. fold N D in E |- *.
    split; [exact E | exact Hhi].
  - apply qle_false in E. rewrite pow2q_R, Q2R_make in E. rewrite Q2R_make. fold N D in E |- *.
    split.
    + left. exact Hlo.
    + replace (a - b - 1 + 1)%Z with (a - b)%Z by lia. exact E.
Qed.

(** Integer square root bounds. *)
Lemma isqrt_aux_inv : forall fuel n lo hi,
  (0 <= lo)%Z -> (lo * lo <= n)%Z -> (n < hi * hi)%Z -> (lo < hi)%Z ->
  let '(l, h) := isqrt_aux fuel n lo hi in
  (0 <= l)%Z /\ (l * l <= n)%Z /\ (n < h * h)%Z /\ (l < h)%Z.
Proof.
  induction fuel as [| k IH]; intros n lo hi H0 Hl Hh Hlh; simpl.
  - repeat split; assumption.
  - destruct (Z.leb_spec (hi - lo) 1).
    + repeat split; assumption.
    + assert (Hm1 : (lo < Z.div (lo + hi) 2)%Z).
      { assert (lo + 1 <= Z.div (lo + hi) 2)%Z by (apply Z.div_le_lower_bound; lia). lia. }
      assert (Hm2 : (Z.div (lo + hi) 2 < hi)%Z) by (apply Z.div_lt_upper_bound; lia).
      destruct (Z.leb_spec (Z.div (lo + hi) 2 * Z.div (lo + hi) 2) n).
      * apply IH; lia.
      * apply IH; lia.
Qed.

Lemma isqrt_spec : forall n, (0 <= n)%Z ->
  let '(l, h) := isqrt n in (0 <= l)%Z /\ (l * l <= n)%Z /\ (n < h * h)%Z /\ (l < h)%Z.
Proof.
  intros n H. unfold isqrt. destruct n as [| p | p].
  - repeat split; lia.
  - apply isqrt_aux_inv; nia.
  - lia.
Qed.
