(** * CertifiedEvaArithAux: Pure Z arithmetic, bitwise, shift, division,
      and CompCert identity-cast helper lemmas for `CertifiedEvaDomain`. *)

From Stdlib Require Import ZArith Lia Bool.
From compcert.lib Require Import Integers Coqlib.
From compcert.common Require Import Values.
From compcert.cfrontend Require Import Ctypes Cop.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding.

Open Scope Z_scope.

Lemma z_mul_bounds : forall x y l1 h1 l2 h2,
  l1 <= x <= h1 -> l2 <= y <= h2 ->
  Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2)) <= x * y <=
  Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2)).
Proof.
  intros x y l1 h1 l2 h2 [Hl1 Hh1] [Hl2 Hh2].
  assert (Hx1 : Z.min (x * l2) (x * h2) <= x * y <= Z.max (x * l2) (x * h2)).
  { destruct (Z_le_gt_dec 0 x); split; nia. }
  assert (Hl2b : Z.min (l1 * l2) (h1 * l2) <= x * l2 <= Z.max (l1 * l2) (h1 * l2)).
  { destruct (Z_le_gt_dec 0 l2); split; nia. }
  assert (Hh2b : Z.min (l1 * h2) (h1 * h2) <= x * h2 <= Z.max (l1 * h2) (h1 * h2)).
  { destruct (Z_le_gt_dec 0 h2); split; nia. }
  lia.
Qed.

Lemma z_land_le_r_aux : forall n x y,
  0 <= y < 2 ^ Z.of_nat n ->
  0 <= Z.land x y <= y.
Proof.
  induction n as [|n IH]; intros x y [Hy1 Hy2].
  - simpl in Hy2. assert (y = 0) by lia. subst. rewrite Z.land_0_r. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy2 by lia.
    assert (Hdiv : 0 <= Z.div2 y < 2 ^ Z.of_nat n)
      by (rewrite Z.div2_div; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (IH (Z.div2 x) (Z.div2 y) Hdiv) as [H1 H2].
    assert (Hland_div : Z.div2 (Z.land x y) = Z.land (Z.div2 x) (Z.div2 y)).
    { apply Z.bits_inj'. intros k Hk.
      rewrite !Z.div2_div. change 2 with (2 ^ 1).
      rewrite Z.div_pow2_bits, Z.land_spec, Z.land_spec, !Z.div_pow2_bits by lia. reflexivity. }
    assert (Hland_odd : Z.odd (Z.land x y) = andb (Z.odd x) (Z.odd y)).
    { rewrite <- !Z.bit0_odd. apply Z.land_spec. }
    pose proof (Z.div2_odd (Z.land x y)) as Hd1.
    pose proof (Z.div2_odd y) as Hd2.
    rewrite Hland_div, Hland_odd in Hd1.
    destruct (Z.odd x) eqn:Ex, (Z.odd y) eqn:Ey; rewrite ?Ex, ?Ey in Hd1, Hd2;
      cbv [Z.b2z andb] in Hd1, Hd2; lia.
Qed.

Lemma z_land_nonneg_le_r : forall x y,
  0 <= y -> 0 <= Z.land x y <= y.
Proof.
  intros x y Hy.
  destruct (Z.eq_dec y 0) as [->|Hnz].
  - rewrite Z.land_0_r. lia.
  - apply z_land_le_r_aux with (n := Z.to_nat (Z.succ (Z.log2 y))).
    split; [exact Hy |].
    rewrite Z2Nat.id by (pose proof (Z.log2_nonneg y); lia).
    apply Z.log2_spec. lia.
Qed.

Lemma z_lor_lxor_upper_aux : forall n x y,
  0 <= x < 2 ^ Z.of_nat n ->
  0 <= y < 2 ^ Z.of_nat n ->
  0 <= Z.lor x y < 2 ^ Z.of_nat n /\
  0 <= Z.lxor x y < 2 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intros x y [Hx1 Hx2] [Hy1 Hy2].
  - simpl in *. assert (x = 0) by lia. assert (y = 0) by lia. subst.
    rewrite Z.lor_0_l, Z.lxor_0_l. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hx2, Hy2 by lia.
    assert (Hdx : 0 <= Z.div2 x < 2 ^ Z.of_nat n)
      by (rewrite Z.div2_div; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Hdy : 0 <= Z.div2 y < 2 ^ Z.of_nat n)
      by (rewrite Z.div2_div; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    destruct (IH (Z.div2 x) (Z.div2 y) Hdx Hdy) as [[Ho1 Ho2] [Hxo1 Hxo2]].
    assert (Hlor_d : Z.div2 (Z.lor x y) = Z.lor (Z.div2 x) (Z.div2 y)).
    { apply Z.bits_inj'. intros k Hk.
      rewrite !Z.div2_div. change 2 with (2 ^ 1).
      rewrite Z.div_pow2_bits, Z.lor_spec, Z.lor_spec, !Z.div_pow2_bits by lia. reflexivity. }
    assert (Hlxor_d : Z.div2 (Z.lxor x y) = Z.lxor (Z.div2 x) (Z.div2 y)).
    { apply Z.bits_inj'. intros k Hk.
      rewrite !Z.div2_div. change 2 with (2 ^ 1).
      rewrite Z.div_pow2_bits, Z.lxor_spec, Z.lxor_spec, !Z.div_pow2_bits by lia. reflexivity. }
    pose proof (Z.div2_odd (Z.lor x y)) as Hdo.
    pose proof (Z.div2_odd (Z.lxor x y)) as Hdxo.
    rewrite Hlor_d in Hdo. rewrite Hlxor_d in Hdxo.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct (Z.odd (Z.lor x y)) eqn:Eo, (Z.odd (Z.lxor x y)) eqn:Exo;
      rewrite ?Eo, ?Exo in Hdo, Hdxo; cbv [Z.b2z] in Hdo, Hdxo; lia.
Qed.

Lemma z_lor_lxor_nonneg_upper : forall x y,
  0 <= x -> 0 <= y ->
  0 <= Z.lor x y <= Z.max x y * 2 + 1 /\
  0 <= Z.lxor x y <= Z.max x y * 2 + 1.
Proof.
  intros x y Hx Hy.
  set (m := Z.max x y).
  destruct (Z.eq_dec m 0) as [Hm0|Hmnz].
  - assert (x = 0 /\ y = 0) by lia. destruct H as [-> ->].
    rewrite Z.lor_0_l, Z.lxor_0_l. lia.
  - assert (Hmpos : 0 < m) by lia.
    pose proof (Z.log2_spec m Hmpos) as [Hlo Hhi].
    pose proof (z_lor_lxor_upper_aux (Z.to_nat (Z.succ (Z.log2 m))) x y) as Hres.
    rewrite Z2Nat.id in Hres by (pose proof (Z.log2_nonneg m); lia).
    destruct Hres as [[Ho1 Ho2] [Hx1 Hx2]]; try lia.
    rewrite Z.pow_succ_r in Ho2, Hx2 by (apply Z.log2_nonneg).
    split; lia.
Qed.

Lemma z_shiftl_mono : forall l1 x h1 l2 y h2,
  0 <= l1 <= x -> x <= h1 -> 0 <= l2 <= y -> y <= h2 ->
  Z.shiftl l1 l2 <= Z.shiftl x y <= Z.shiftl h1 h2.
Proof.
  intros l1 x h1 l2 y h2 [H0 H1] H2 [H3 H4] H5.
  rewrite !Z.shiftl_mul_pow2 by lia.
  assert (Hp1 : 2 ^ l2 <= 2 ^ y) by (apply Z.pow_le_mono_r; lia).
  assert (Hp2 : 2 ^ y <= 2 ^ h2) by (apply Z.pow_le_mono_r; lia).
  assert (Hp0 : 0 < 2 ^ l2) by (apply Z.pow_pos_nonneg; lia).
  nia.
Qed.

Lemma z_shiftr_mono : forall l1 x h1 l2 y h2,
  0 <= l1 <= x -> x <= h1 -> 0 <= l2 <= y -> y <= h2 ->
  Z.shiftr l1 h2 <= Z.shiftr x y <= Z.shiftr h1 l2.
Proof.
  intros l1 x h1 l2 y h2 [H0 H1] H2 [H3 H4] H5.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (Hp1 : 0 < 2 ^ l2) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2 : 0 < 2 ^ y) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp3 : 0 < 2 ^ h2) by (apply Z.pow_pos_nonneg; lia).
  assert (Hle1 : 2 ^ l2 <= 2 ^ y) by (apply Z.pow_le_mono_r; lia).
  assert (Hle2 : 2 ^ y <= 2 ^ h2) by (apply Z.pow_le_mono_r; lia).
  split.
  - apply Z.le_trans with (m := l1 / 2 ^ y).
    + apply Z.div_le_compat_l; lia.
    + apply Z.div_le_mono; lia.
  - apply Z.le_trans with (m := h1 / 2 ^ y).
    + apply Z.div_le_mono; lia.
    + apply Z.div_le_compat_l; lia.
Qed.

Lemma z_quot_bounds : forall x y l1 h1 l2 h2,
  l1 <= x <= h1 -> 0 < l2 -> l2 <= y <= h2 ->
  Z.min (Z.quot l1 l2) (Z.quot l1 h2) <= Z.quot x y <=
  Z.max (Z.quot h1 l2) (Z.quot h1 h2).
Proof.
  intros x y l1 h1 l2 h2 [Hx1 Hx2] Hl2 [Hy1 Hy2].
  split.
  - apply Z.le_trans with (m := Z.quot l1 y).
    + destruct (Z_le_gt_dec 0 l1).
      * apply Z.le_trans with (m := Z.quot l1 h2); [apply Z.le_min_r |].
        rewrite !Z.quot_div_nonneg by lia. apply Z.div_le_compat_l; lia.
      * apply Z.le_trans with (m := Z.quot l1 l2); [apply Z.le_min_l |].
        rewrite <- (Z.opp_involutive l1).
        rewrite (Z.quot_opp_l (- l1) l2 ltac:(lia)), (Z.quot_opp_l (- l1) y ltac:(lia)).
        rewrite <- Z.opp_le_mono. rewrite !Z.quot_div_nonneg by lia.
        apply Z.div_le_compat_l; [lia | split; lia].
    + apply Z.quot_le_mono; lia.
  - apply Z.le_trans with (m := Z.quot h1 y).
    + apply Z.quot_le_mono; lia.
    + destruct (Z_le_gt_dec 0 h1).
      * apply Z.le_trans with (m := Z.quot h1 l2); [| apply Z.le_max_l].
        rewrite !Z.quot_div_nonneg by lia. apply Z.div_le_compat_l; lia.
      * apply Z.le_trans with (m := Z.quot h1 h2); [| apply Z.le_max_r].
        rewrite <- (Z.opp_involutive h1).
        rewrite (Z.quot_opp_l (- h1) y ltac:(lia)), (Z.quot_opp_l (- h1) h2 ltac:(lia)).
        rewrite <- Z.opp_le_mono. rewrite !Z.quot_div_nonneg by lia.
        apply Z.div_le_compat_l; [lia | split; lia].
Qed.

Lemma z_rem_bounds : forall x y h2,
  0 < y <= h2 -> -(h2 - 1) <= Z.rem x y <= h2 - 1.
Proof.
  intros x y h2 [Hy1 Hy2].
  pose proof (Z.rem_bound_pos (Z.abs x) y (Z.abs_nonneg x) Hy1) as [H1 H2].
  destruct (Z_le_gt_dec 0 x).
  - rewrite Z.abs_eq in H1, H2 by lia. lia.
  - rewrite Z.abs_neq in H1, H2 by lia.
    rewrite <- (Z.opp_involutive x). rewrite Z.rem_opp_l by lia. lia.
Qed.

Lemma sem_cast_i32s_id : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Signed (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) m = Some (Vint n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma sem_cast_i32u_id : forall n m,
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned (to_attr false))
               (Ctypes.Tint Ctypes.I32 Ctypes.Unsigned Ctypes.noattr) m = Some (Vint n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma sem_cast_i64s_id : forall n m,
  Cop.sem_cast (Vlong n) (Ctypes.Tlong Ctypes.Signed (to_attr false))
               (Ctypes.Tlong Ctypes.Signed Ctypes.noattr) m = Some (Vlong n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.

Lemma sem_cast_i64u_id : forall n m,
  Cop.sem_cast (Vlong n) (Ctypes.Tlong Ctypes.Unsigned (to_attr false))
               (Ctypes.Tlong Ctypes.Unsigned Ctypes.noattr) m = Some (Vlong n).
Proof. intros n m. unfold Cop.sem_cast, Cop.classify_cast. simpl. reflexivity. Qed.
