(** Formal bridge anchoring [Ival_core] abstract transfer functions directly to
    upstream CompCert 3.18 [compcert.lib.Integers] C99 machine-integer semantics
    across 8-, 16-, 32-, and 64-bit signed and unsigned C99 types
    ([Integers.Byte], [Short := Integers.Make(Wordsize_16)], [Integers.Int],
    and [Integers.Int64]).

    Every C99 undefined-behavior guard (division by zero, [INT_MIN / -1],
    [INT_MIN % -1], signed arithmetic overflow, ISO C99 §6.5.7 shift bounds)
    is stated explicitly as a theorem precondition matching CompCert [Csem]. *)

From Stdlib Require Import ZArith Lia Bool.
From compcert.lib Require Import Coqlib Integers Zbits.
From IvalVerified Require Import
  IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise IvalExtended IvalReduce.
Open Scope Z_scope.

(** 16-bit C99 word size instantiated directly via upstream [Integers.Make]. *)

Module Wordsize_16 <: WORDSIZE.
  Definition wordsize := 16%nat.
  Remark wordsize_not_zero : wordsize <> 0%nat.
  Proof. unfold wordsize; congruence. Qed.
End Wordsize_16.

Module Short := Integers.Make(Wordsize_16).

(** Translation between upstream [compcert.lib.Integers.comparison] and
    [IvalSpec.relation]. *)

Definition cc_to_rel (c : Integers.comparison) : relation :=
  match c with
  | Ceq => Eq
  | Cne => Ne
  | Clt => Lt
  | Cle => Le
  | Cgt => Gt
  | Cge => Ge
  end.

(** ========================================================================= *)
(** Generic Z-level arithmetic & bitvector helpers (0 axioms).                *)
(** ========================================================================= *)

Lemma pow2_divide_le : forall n w,
  0 <= n -> n <= w -> Z.divide (Z.pow 2 n) (Z.pow 2 w).
Proof.
  intros n w Hn Hnw.
  exists (Z.pow 2 (w - n)).
  rewrite <- Z.pow_add_r by lia.
  f_equal. lia.
Qed.

Lemma pow2_le_mono : forall n w,
  0 <= n -> n <= w -> Z.pow 2 n <= Z.pow 2 w.
Proof.
  intros n w Hn Hnw.
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma z_testbit_above_nonneg : forall x k,
  0 <= k -> 0 <= x < Z.pow 2 k ->
  forall i, k <= i -> Z.testbit x i = false.
Proof.
  intros x k Hk [Hx0 Hxk] i Hi.
  destruct (Z.eq_dec x 0) as [-> | Hnz].
  - apply Z.bits_0.
  - apply Z.bits_above_log2; [exact Hx0 |].
    assert (Hlog : Z.log2 x < k) by (apply Z.log2_lt_pow2; lia).
    lia.
Qed.

Lemma z_nonneg_lt_pow2_of_bits : forall x k,
  0 <= k -> 0 <= x ->
  (forall i, k <= i -> Z.testbit x i = false) ->
  x < Z.pow 2 k.
Proof.
  intros x k Hk Hx0 Hbits.
  assert (Heq : Z.modulo x (Z.pow 2 k) = x).
  { apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i k) as [Hlt | Hge].
    - apply Z.mod_pow2_bits_low; assumption.
    - rewrite Z.mod_pow2_bits_high by lia. symmetry. apply Hbits. exact Hge. }
  pose proof (Z.mod_pos_bound x (Z.pow 2 k) (Z.pow_pos_nonneg 2 k ltac:(lia) Hk)).
  lia.
Qed.

Lemma z_signed_high_bits : forall w x,
  1 <= w ->
  - Z.pow 2 (w - 1) <= x <= Z.pow 2 (w - 1) - 1 ->
  exists b : bool, forall i, w - 1 <= i -> Z.testbit x i = b.
Proof.
  intros w x Hw Hrng.
  destruct (Z.le_gt_cases 0 x) as [Hx0 | Hxneg].
  - exists false. intros i Hi.
    apply z_testbit_above_nonneg with (k := w - 1); lia.
  - exists true. intros i Hi.
    assert (Hnot : Z.testbit (Z.lnot x) i = false).
    { apply z_testbit_above_nonneg with (k := w - 1); unfold Z.lnot, Z.pred; lia. }
    rewrite Z.lnot_spec in Hnot by lia.
    destruct (Z.testbit x i); simpl in *; congruence.
Qed.

Lemma z_signed_of_high_bits : forall w x b,
  1 <= w ->
  (forall i, w - 1 <= i -> Z.testbit x i = b) ->
  - Z.pow 2 (w - 1) <= x <= Z.pow 2 (w - 1) - 1.
Proof.
  intros w x b Hw Hbits.
  destruct b.
  - assert (Hxneg : x < 0).
    { destruct (Z.le_gt_cases 0 x) as [Hx0 |]; [| assumption].
      set (k := Z.max (w - 1) (Z.log2 x + 1)).
      assert (Hfk : Z.testbit x k = false).
      { destruct (Z.eq_dec x 0) as [-> | Hnz]; [apply Z.bits_0 |].
        apply Z.bits_above_log2; [exact Hx0 | lia]. }
      rewrite (Hbits k ltac:(lia)) in Hfk. discriminate. }
    assert (Hnot : 0 <= Z.lnot x < Z.pow 2 (w - 1)).
    { split; [unfold Z.lnot, Z.pred; lia |].
      apply z_nonneg_lt_pow2_of_bits; [lia | unfold Z.lnot, Z.pred; lia |].
      intros i Hi. rewrite Z.lnot_spec by lia. rewrite Hbits by exact Hi. reflexivity. }
    unfold Z.lnot, Z.pred in Hnot. lia.
  - assert (Hx0 : 0 <= x).
    { destruct (Z.le_gt_cases 0 x) as [| Hxneg]; [assumption |].
      set (y := Z.lnot x).
      assert (Hy0 : 0 <= y) by (subst y; unfold Z.lnot, Z.pred; lia).
      set (k := Z.max (w - 1) (Z.log2 y + 1)).
      assert (Hfy : Z.testbit y k = false).
      { destruct (Z.eq_dec y 0) as [Hyz | Hnz]; [rewrite Hyz; apply Z.bits_0 |].
        apply Z.bits_above_log2; [exact Hy0 | lia]. }
      subst y. rewrite Z.lnot_spec in Hfy by lia.
      rewrite (Hbits k ltac:(lia)) in Hfy. discriminate. }
    pose proof (z_nonneg_lt_pow2_of_bits x (w - 1) ltac:(lia) Hx0 Hbits).
    lia.
Qed.

Lemma z_signed_mod_eq_z_cast : forall w x,
  1 <= w ->
  (if zlt (Z.modulo x (Z.pow 2 w)) (Z.pow 2 (w - 1))
   then Z.modulo x (Z.pow 2 w)
   else Z.modulo x (Z.pow 2 w) - Z.pow 2 w) = z_cast w true x.
Proof.
  intros w x Hw.
  unfold z_cast.
  set (m := Z.pow 2 w).
  set (hm := Z.pow 2 (w - 1)).
  assert (Hhm : 0 < hm) by (subst hm; apply Z.pow_pos_nonneg; lia).
  assert (Hm2 : m = 2 * hm).
  { subst m hm. replace w with (Z.succ (w - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (Hmpos : 0 < m) by lia.
  pose proof (Z.mod_pos_bound x m Hmpos) as Hrm.
  set (r := Z.modulo x m) in *.
  assert (Hshift : Z.modulo (x + hm) m = Z.modulo (r + hm) m).
  { subst r. rewrite Z.add_mod_idemp_l by lia. reflexivity. }
  rewrite Hshift.
  destruct (zlt r hm) as [Hlt | Hge].
  - rewrite Z.mod_small by lia. lia.
  - assert (Hwrap : Z.modulo (r + hm) m = r - hm).
    { replace (r + hm) with ((r - hm) + 1 * m) by lia.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. lia. }
    rewrite Hwrap. lia.
Qed.

Lemma Zzero_ext_eq_z_cast : forall n x,
  1 <= n -> Zzero_ext n x = z_cast n false x.
Proof.
  intros n x Hn.
  rewrite Zzero_ext_mod by lia.
  rewrite two_p_equiv by lia.
  reflexivity.
Qed.

Lemma Zsign_ext_eq_z_cast : forall n x,
  1 <= n -> Zsign_ext n x = z_cast n true x.
Proof.
  intros n x Hn.
  rewrite <- z_signed_mod_eq_z_cast by exact Hn.
  pose proof (Zsign_ext_range n x ltac:(lia)) as Hrng.
  pose proof (Zsign_ext_zero_ext n ltac:(lia) x) as Hze.
  rewrite Zzero_ext_mod in Hze by lia.
  rewrite !two_p_equiv in Hrng, Hze by lia.
  set (m := Z.pow 2 n) in *.
  set (hm := Z.pow 2 (n - 1)) in *.
  assert (Hhm : 0 < hm) by (subst hm; apply Z.pow_pos_nonneg; lia).
  assert (Hm2 : m = 2 * hm).
  { subst m hm. replace n with (Z.succ (n - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  pose proof (Z.mod_pos_bound x m ltac:(lia)) as Hrm.
  destruct (Z.testbit x (n - 1)); destruct (zlt (x mod m) hm); lia.
Qed.

Lemma z_cast_sub_mod_eq : forall n w x y,
  1 <= n -> n <= w ->
  Z.modulo x (Z.pow 2 w) = Z.modulo y (Z.pow 2 w) ->
  z_cast n false x = z_cast n false y /\ z_cast n true x = z_cast n true y.
Proof.
  intros n w x y Hn Hnw Hmod.
  assert (Hpw : 0 < Z.pow 2 w) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpn : 0 < Z.pow 2 n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hdiv : Z.divide (Z.pow 2 n) (Z.pow 2 w)) by (apply pow2_divide_le; lia).
  assert (Heqm : Z.modulo x (Z.pow 2 n) = Z.modulo y (Z.pow 2 n)).
  { rewrite <- (mod_of_mod_divide x (Z.pow 2 w) (Z.pow 2 n) Hpw Hpn Hdiv).
    rewrite <- (mod_of_mod_divide y (Z.pow 2 w) (Z.pow 2 n) Hpw Hpn Hdiv).
    rewrite Hmod. reflexivity. }
  unfold z_cast. split; [exact Heqm |].
  f_equal.
  rewrite <- Z.add_mod_idemp_l by lia.
  rewrite Heqm.
  rewrite Z.add_mod_idemp_l by lia.
  reflexivity.
Qed.

Lemma unsigned_div_range : forall maxu a b,
  0 <= a <= maxu -> 0 <= b <= maxu -> b <> 0 ->
  0 <= Z.div a b <= maxu /\
  Z.div a b = Z.quot a b /\
  Z.div a b = ediv_eucl a b.
Proof.
  intros maxu a b Ha Hb Hbnz.
  assert (Hbpos : 0 < b) by lia.
  pose proof (Z.div_pos a b ltac:(lia) Hbpos) as Hge0.
  assert (Hle : Z.div a b <= a).
  { apply Z.div_le_upper_bound; [exact Hbpos | nia]. }
  repeat split; try lia.
  - symmetry. apply Z.quot_div_nonneg; lia.
  - rewrite ediv_eucl_pos by exact Hbpos. reflexivity.
Qed.

Lemma signed_quot_no_overflow : forall hm a b,
  hm > 0 ->
  - hm <= a <= hm - 1 ->
  - hm <= b <= hm - 1 ->
  b <> 0 ->
  ~ (a = - hm /\ b = -1) ->
  - hm <= Z.quot a b <= hm - 1.
Proof.
  intros hm a b Hhm Ha Hb Hbnz Hno_min1.
  destruct (Z.eq_dec b 1) as [Hb1 | Hbn1].
  - subst b. rewrite Z.quot_1_r. lia.
  - destruct (Z.eq_dec b (-1)) as [Hbm1 | Hbnm1].
    + subst b.
      change (-1) with (Z.opp 1).
      rewrite Z.quot_opp_r, Z.quot_1_r by lia.
      lia.
    + assert (Habs_b : 2 <= Z.abs b) by lia.
      assert (Habs_q : Z.abs (Z.quot a b) <= Z.quot (Z.abs a) (Z.abs b)).
      { rewrite <- Z.quot_abs by exact Hbnz. lia. }
      assert (Hq_le : Z.quot (Z.abs a) (Z.abs b) <= Z.quot hm 2).
      { pose proof (Z.quot_le_mono (Z.abs a) hm (Z.abs b) ltac:(lia) ltac:(lia)).
        pose proof (Z.quot_le_compat_l hm 2 (Z.abs b) ltac:(lia) ltac:(lia)).
        lia. }
      assert (Hhalf : Z.quot hm 2 <= hm - 1).
      { rewrite Z.quot_div_nonneg by lia.
        pose proof (Z.div_mod hm 2 ltac:(lia)).
        pose proof (Z.mod_pos_bound hm 2 ltac:(lia)).
        lia. }
      lia.
Qed.

Lemma z_land_unsigned_range : forall w a b,
  1 <= w -> 0 <= a < Z.pow 2 w -> 0 <= b < Z.pow 2 w ->
  0 <= Z.land a b < Z.pow 2 w.
Proof.
  intros w a b Hw Ha Hb.
  assert (Hnn : 0 <= Z.land a b) by (apply Z.land_nonneg; left; lia).
  split; [exact Hnn |].
  apply z_nonneg_lt_pow2_of_bits; [lia | exact Hnn |].
  intros i Hi. rewrite Z.land_spec.
  rewrite (z_testbit_above_nonneg a w ltac:(lia) Ha i Hi). reflexivity.
Qed.

Lemma z_lor_unsigned_range : forall w a b,
  1 <= w -> 0 <= a < Z.pow 2 w -> 0 <= b < Z.pow 2 w ->
  0 <= Z.lor a b < Z.pow 2 w.
Proof.
  intros w a b Hw Ha Hb.
  assert (Hnn : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  split; [exact Hnn |].
  apply z_nonneg_lt_pow2_of_bits; [lia | exact Hnn |].
  intros i Hi. rewrite Z.lor_spec.
  rewrite (z_testbit_above_nonneg a w ltac:(lia) Ha i Hi).
  rewrite (z_testbit_above_nonneg b w ltac:(lia) Hb i Hi). reflexivity.
Qed.

Lemma z_lxor_unsigned_range : forall w a b,
  1 <= w -> 0 <= a < Z.pow 2 w -> 0 <= b < Z.pow 2 w ->
  0 <= Z.lxor a b < Z.pow 2 w.
Proof.
  intros w a b Hw Ha Hb.
  assert (Hnn : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  split; [exact Hnn |].
  apply z_nonneg_lt_pow2_of_bits; [lia | exact Hnn |].
  intros i Hi. rewrite Z.lxor_spec.
  rewrite (z_testbit_above_nonneg a w ltac:(lia) Ha i Hi).
  rewrite (z_testbit_above_nonneg b w ltac:(lia) Hb i Hi). reflexivity.
Qed.

Lemma z_lnot_mod_of_lxor_maxu : forall w x,
  1 <= w -> 0 <= x < Z.pow 2 w ->
  Z.lxor x (Z.pow 2 w - 1) = Z.modulo (Z.lnot x) (Z.pow 2 w).
Proof.
  intros w x Hw Hx.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.lxor_spec.
  destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
  - rewrite Z.mod_pow2_bits_low by exact Hlt.
    rewrite Z.lnot_spec by exact Hi.
    assert (Hones : Z.testbit (Z.pow 2 w - 1) i = true).
    { replace (Z.pow 2 w - 1) with (Z.ones w) by (rewrite Z.ones_equiv; unfold Z.pred; lia).
      apply Z.ones_spec_low. lia. }
    rewrite Hones. destruct (Z.testbit x i); reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia.
    rewrite (z_testbit_above_nonneg x w ltac:(lia) Hx i Hge).
    rewrite (z_testbit_above_nonneg (Z.pow 2 w - 1) w ltac:(lia)
               ltac:(pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)); lia) i Hge).
    reflexivity.
Qed.

Lemma z_lnot_mod_compat : forall w a b,
  1 <= w -> Z.modulo a (Z.pow 2 w) = Z.modulo b (Z.pow 2 w) ->
  Z.modulo (Z.lnot a) (Z.pow 2 w) = Z.modulo (Z.lnot b) (Z.pow 2 w).
Proof.
  intros w a b Hw Hmod.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
  - rewrite !Z.mod_pow2_bits_low by exact Hlt.
    rewrite !Z.lnot_spec by exact Hi. f_equal.
    rewrite <- (Z.mod_pow2_bits_low a w i Hlt), Hmod, Z.mod_pow2_bits_low by exact Hlt.
    reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma z_land_mod_compat : forall w a1 a2 b1 b2,
  1 <= w ->
  Z.modulo a1 (Z.pow 2 w) = Z.modulo a2 (Z.pow 2 w) ->
  Z.modulo b1 (Z.pow 2 w) = Z.modulo b2 (Z.pow 2 w) ->
  Z.modulo (Z.land a1 b1) (Z.pow 2 w) = Z.modulo (Z.land a2 b2) (Z.pow 2 w).
Proof.
  intros w a1 a2 b1 b2 Hw Ha Hb.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
  - rewrite !Z.mod_pow2_bits_low by exact Hlt.
    rewrite !Z.land_spec.
    rewrite <- (Z.mod_pow2_bits_low a1 w i Hlt), Ha, Z.mod_pow2_bits_low by exact Hlt.
    rewrite <- (Z.mod_pow2_bits_low b1 w i Hlt), Hb, Z.mod_pow2_bits_low by exact Hlt.
    reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma z_lor_mod_compat : forall w a1 a2 b1 b2,
  1 <= w ->
  Z.modulo a1 (Z.pow 2 w) = Z.modulo a2 (Z.pow 2 w) ->
  Z.modulo b1 (Z.pow 2 w) = Z.modulo b2 (Z.pow 2 w) ->
  Z.modulo (Z.lor a1 b1) (Z.pow 2 w) = Z.modulo (Z.lor a2 b2) (Z.pow 2 w).
Proof.
  intros w a1 a2 b1 b2 Hw Ha Hb.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
  - rewrite !Z.mod_pow2_bits_low by exact Hlt.
    rewrite !Z.lor_spec.
    rewrite <- (Z.mod_pow2_bits_low a1 w i Hlt), Ha, Z.mod_pow2_bits_low by exact Hlt.
    rewrite <- (Z.mod_pow2_bits_low b1 w i Hlt), Hb, Z.mod_pow2_bits_low by exact Hlt.
    reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma z_lxor_mod_compat : forall w a1 a2 b1 b2,
  1 <= w ->
  Z.modulo a1 (Z.pow 2 w) = Z.modulo a2 (Z.pow 2 w) ->
  Z.modulo b1 (Z.pow 2 w) = Z.modulo b2 (Z.pow 2 w) ->
  Z.modulo (Z.lxor a1 b1) (Z.pow 2 w) = Z.modulo (Z.lxor a2 b2) (Z.pow 2 w).
Proof.
  intros w a1 a2 b1 b2 Hw Ha Hb.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i w) as [Hlt | Hge].
  - rewrite !Z.mod_pow2_bits_low by exact Hlt.
    rewrite !Z.lxor_spec.
    rewrite <- (Z.mod_pow2_bits_low a1 w i Hlt), Ha, Z.mod_pow2_bits_low by exact Hlt.
    rewrite <- (Z.mod_pow2_bits_low b1 w i Hlt), Hb, Z.mod_pow2_bits_low by exact Hlt.
    reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma z_land_signed_range : forall w a b,
  1 <= w ->
  - Z.pow 2 (w - 1) <= a <= Z.pow 2 (w - 1) - 1 ->
  - Z.pow 2 (w - 1) <= b <= Z.pow 2 (w - 1) - 1 ->
  - Z.pow 2 (w - 1) <= Z.land a b <= Z.pow 2 (w - 1) - 1.
Proof.
  intros w a b Hw Ha Hb.
  destruct (z_signed_high_bits w a Hw Ha) as [ba Hba].
  destruct (z_signed_high_bits w b Hw Hb) as [bb Hbb].
  apply z_signed_of_high_bits with (b := andb ba bb); [exact Hw |].
  intros i Hi. rewrite Z.land_spec, Hba, Hbb by exact Hi. reflexivity.
Qed.

Lemma z_lor_signed_range : forall w a b,
  1 <= w ->
  - Z.pow 2 (w - 1) <= a <= Z.pow 2 (w - 1) - 1 ->
  - Z.pow 2 (w - 1) <= b <= Z.pow 2 (w - 1) - 1 ->
  - Z.pow 2 (w - 1) <= Z.lor a b <= Z.pow 2 (w - 1) - 1.
Proof.
  intros w a b Hw Ha Hb.
  destruct (z_signed_high_bits w a Hw Ha) as [ba Hba].
  destruct (z_signed_high_bits w b Hw Hb) as [bb Hbb].
  apply z_signed_of_high_bits with (b := orb ba bb); [exact Hw |].
  intros i Hi. rewrite Z.lor_spec, Hba, Hbb by exact Hi. reflexivity.
Qed.

Lemma z_lxor_signed_range : forall w a b,
  1 <= w ->
  - Z.pow 2 (w - 1) <= a <= Z.pow 2 (w - 1) - 1 ->
  - Z.pow 2 (w - 1) <= b <= Z.pow 2 (w - 1) - 1 ->
  - Z.pow 2 (w - 1) <= Z.lxor a b <= Z.pow 2 (w - 1) - 1.
Proof.
  intros w a b Hw Ha Hb.
  destruct (z_signed_high_bits w a Hw Ha) as [ba Hba].
  destruct (z_signed_high_bits w b Hw Hb) as [bb Hbb].
  apply z_signed_of_high_bits with (b := xorb ba bb); [exact Hw |].
  intros i Hi. rewrite Z.lxor_spec, Hba, Hbb by exact Hi. reflexivity.
Qed.

Lemma z_shru_range : forall maxu a s,
  0 <= a <= maxu -> 0 <= s ->
  0 <= Z.shiftr a s <= maxu.
Proof.
  intros maxu a s Ha Hs.
  rewrite Z.shiftr_div_pow2 by exact Hs.
  assert (Hp : 0 < Z.pow 2 s) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_pos a (Z.pow 2 s) ltac:(lia) Hp).
  assert (Hle : Z.div a (Z.pow 2 s) <= a) by (apply Z.div_le_upper_bound; [exact Hp | nia]).
  lia.
Qed.

Lemma z_shr_range : forall hm a s,
  hm > 0 -> - hm <= a <= hm - 1 -> 0 <= s ->
  - hm <= Z.shiftr a s <= hm - 1.
Proof.
  intros hm a s Hhm Ha Hs.
  rewrite Z.shiftr_div_pow2 by exact Hs.
  assert (Hp : 0 < Z.pow 2 s) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod a (Z.pow 2 s) ltac:(lia)).
  pose proof (Z.mod_pos_bound a (Z.pow 2 s) Hp).
  nia.
Qed.

(** ========================================================================= *)
(** Part 1: CompCert 3.18 [Integers.Int] (32-bit) full soundness bridge       *)
(** ========================================================================= *)

Definition gamma_int_signed (t : itv) (x : Int.int) : Prop :=
  gamma t (Int.signed x).

Definition gamma_int_unsigned (t : itv) (x : Int.int) : Prop :=
  gamma t (Int.unsigned x).

Lemma int_modulus_eq : Int.modulus = Z.pow 2 32.
Proof. reflexivity. Qed.

Lemma int_half_modulus_eq : Int.half_modulus = Z.pow 2 31.
Proof. reflexivity. Qed.

Lemma int_signed_mod_unsigned : forall x : Int.int,
  Z.modulo (Int.signed x) (Z.pow 2 32) = Z.modulo (Int.unsigned x) (Z.pow 2 32).
Proof.
  intros x.
  pose proof (Int.unsigned_range x) as Hr.
  rewrite int_modulus_eq in Hr.
  unfold Int.signed.
  rewrite int_half_modulus_eq, int_modulus_eq.
  destruct (zlt (Int.unsigned x) (Z.pow 2 31)); [reflexivity |].
  replace (Int.unsigned x - Z.pow 2 32)
    with (Int.unsigned x + (-1) * Z.pow 2 32) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Theorem compcert_int_unsigned_repr_eq_z_cast : forall x,
  Int.unsigned (Int.repr x) = z_cast 32 false x.
Proof.
  intros x. rewrite Int.unsigned_repr_eq, int_modulus_eq. reflexivity.
Qed.

Theorem compcert_int_signed_repr_eq_z_cast : forall x,
  Int.signed (Int.repr x) = z_cast 32 true x.
Proof.
  intros x. rewrite Int.signed_repr_eq, int_modulus_eq, int_half_modulus_eq.
  apply (z_signed_mod_eq_z_cast 32 x ltac:(lia)).
Qed.

Theorem compcert_int_zero_ext_eq_z_cast : forall n (x : Int.int),
  1 <= n <= 32 ->
  Int.unsigned (Int.zero_ext n x) = z_cast n false (Int.unsigned x) /\
  Int.unsigned (Int.zero_ext n x) = z_cast n false (Int.signed x).
Proof.
  intros n x [Hn Hn32].
  unfold Int.zero_ext.
  rewrite Zzero_ext_eq_z_cast by exact Hn.
  pose proof (Z.mod_pos_bound (Int.unsigned x) (Z.pow 2 n)
                (Z.pow_pos_nonneg 2 n ltac:(lia) ltac:(lia))) as Hrb.
  pose proof (pow2_le_mono n 32 ltac:(lia) Hn32) as Hle.
  rewrite Int.unsigned_repr.
  - split; [reflexivity |].
    destruct (z_cast_sub_mod_eq n 32 (Int.unsigned x) (Int.signed x) Hn Hn32
                (eq_sym (int_signed_mod_unsigned x))) as [Hu _].
    exact Hu.
  - unfold Int.max_unsigned, z_cast. rewrite int_modulus_eq. lia.
Qed.

Theorem compcert_int_sign_ext_eq_z_cast : forall n (x : Int.int),
  1 <= n <= 32 ->
  Int.signed (Int.sign_ext n x) = z_cast n true (Int.unsigned x) /\
  Int.signed (Int.sign_ext n x) = z_cast n true (Int.signed x).
Proof.
  intros n x [Hn Hn32].
  unfold Int.sign_ext.
  rewrite Zsign_ext_eq_z_cast by exact Hn.
  pose proof (z_cast_shift n true (Int.unsigned x) Hn) as [_ Hcr].
  pose proof (pow2_le_mono (n - 1) 31 ltac:(lia) ltac:(lia)) as Hle.
  rewrite Int.signed_repr.
  - split; [reflexivity |].
    destruct (z_cast_sub_mod_eq n 32 (Int.unsigned x) (Int.signed x) Hn Hn32
                (eq_sym (int_signed_mod_unsigned x))) as [_ Hs].
    exact Hs.
  - unfold Int.min_signed, Int.max_signed. rewrite int_half_modulus_eq. lia.
Qed.

Theorem compcert_int_cast_unsigned_sound : forall t v,
  wf t -> gamma t v ->
  gamma_int_unsigned (cast 32 false t) (Int.repr v).
Proof.
  intros t v Hwf Hv.
  unfold gamma_int_unsigned. rewrite compcert_int_unsigned_repr_eq_z_cast.
  apply cast_sound; [lia | exact Hwf | exact Hv].
Qed.

Theorem compcert_int_cast_signed_sound : forall t v,
  wf t -> gamma t v ->
  gamma_int_signed (cast 32 true t) (Int.repr v).
Proof.
  intros t v Hwf Hv.
  unfold gamma_int_signed. rewrite compcert_int_signed_repr_eq_z_cast.
  apply cast_sound; [lia | exact Hwf | exact Hv].
Qed.

Theorem compcert_int_zero_ext_unsigned_sound : forall n t (x : Int.int),
  1 <= n <= 32 -> wf t -> gamma_int_unsigned t x ->
  gamma_int_unsigned (cast n false t) (Int.zero_ext n x).
Proof.
  intros n t x Hn Hwf Hx.
  unfold gamma_int_unsigned in *.
  destruct (compcert_int_zero_ext_eq_z_cast n x Hn) as [Hu _].
  rewrite Hu. apply cast_sound; [lia | exact Hwf | exact Hx].
Qed.

Theorem compcert_int_zero_ext_signed_sound : forall n t (x : Int.int),
  1 <= n <= 32 -> wf t -> gamma_int_signed t x ->
  gamma_int_unsigned (cast n false t) (Int.zero_ext n x).
Proof.
  intros n t x Hn Hwf Hx.
  unfold gamma_int_unsigned, gamma_int_signed in *.
  destruct (compcert_int_zero_ext_eq_z_cast n x Hn) as [_ Hs].
  rewrite Hs. apply cast_sound; [lia | exact Hwf | exact Hx].
Qed.

Theorem compcert_int_sign_ext_signed_sound : forall n t (x : Int.int),
  1 <= n <= 32 -> wf t -> gamma_int_signed t x ->
  gamma_int_signed (cast n true t) (Int.sign_ext n x).
Proof.
  intros n t x Hn Hwf Hx.
  unfold gamma_int_signed in *.
  destruct (compcert_int_sign_ext_eq_z_cast n x Hn) as [_ Hs].
  rewrite Hs. apply cast_sound; [lia | exact Hwf | exact Hx].
Qed.

Theorem compcert_int_sign_ext_unsigned_sound : forall n t (x : Int.int),
  1 <= n <= 32 -> wf t -> gamma_int_unsigned t x ->
  gamma_int_signed (cast n true t) (Int.sign_ext n x).
Proof.
  intros n t x Hn Hwf Hx.
  unfold gamma_int_signed, gamma_int_unsigned in *.
  destruct (compcert_int_sign_ext_eq_z_cast n x Hn) as [Hu _].
  rewrite Hu. apply cast_sound; [lia | exact Hwf | exact Hx].
Qed.

(** Unsigned 32-bit modular arithmetic (ISO C99 §6.2.5/9). *)

Theorem compcert_int_add_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  gamma_int_unsigned (cast 32 false (add t1 t2)) (Int.add x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold Int.add.
  apply compcert_int_cast_unsigned_sound; [apply add_wf | apply add_sound]; assumption.
Qed.

Theorem compcert_int_sub_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  gamma_int_unsigned (cast 32 false (sub t1 t2)) (Int.sub x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold Int.sub.
  apply compcert_int_cast_unsigned_sound; [apply sub_wf | apply sub_sound]; assumption.
Qed.

Theorem compcert_int_mul_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  gamma_int_unsigned (cast 32 false (mul t1 t2)) (Int.mul x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold Int.mul.
  apply compcert_int_cast_unsigned_sound; [apply mul_wf | apply mul_sound]; assumption.
Qed.

Theorem compcert_int_neg_unsigned_sound : forall t (x : Int.int),
  wf t -> gamma_int_unsigned t x ->
  gamma_int_unsigned (cast 32 false (neg t)) (Int.neg x).
Proof.
  intros t x H1 Hx. unfold Int.neg.
  apply compcert_int_cast_unsigned_sound; [apply neg_wf | apply neg_sound]; assumption.
Qed.

(** Unsigned 32-bit division & remainder (ISO C99 §6.5.5 guard: [unsigned y <> 0]). *)

Theorem compcert_int_divu_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  Int.unsigned y <> 0 ->
  exists r, div t1 t2 = Value r /\ gamma_int_unsigned r (Int.divu x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz.
  destruct (unsigned_div_range Int.max_unsigned (Int.unsigned x) (Int.unsigned y)
              (Int.unsigned_range_2 x) (Int.unsigned_range_2 y) Hynz)
    as [Hrng [Hquot _]].
  destruct (div_sound t1 t2 H1 H2 (Int.unsigned x) (Int.unsigned y) Hx Hy Hynz)
    as [r [Hdiv Hmem]].
  exists r; split; [exact Hdiv |].
  unfold gamma_int_unsigned, Int.divu.
  rewrite Int.unsigned_repr by exact Hrng. rewrite Hquot. exact Hmem.
Qed.

Theorem compcert_int_edivu_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  Int.unsigned y <> 0 ->
  exists r, ediv t1 t2 = Value r /\ gamma_int_unsigned r (Int.divu x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz.
  destruct (unsigned_div_range Int.max_unsigned (Int.unsigned x) (Int.unsigned y)
              (Int.unsigned_range_2 x) (Int.unsigned_range_2 y) Hynz)
    as [Hrng [_ Hediv]].
  destruct (ediv_sound t1 t2 H1 H2 (Int.unsigned x) (Int.unsigned y) Hx Hy Hynz)
    as [r [Hdiv Hmem]].
  exists r; split; [exact Hdiv |].
  unfold gamma_int_unsigned, Int.divu.
  rewrite Int.unsigned_repr by exact Hrng. rewrite Hediv. exact Hmem.
Qed.

Theorem compcert_int_modu_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  Int.unsigned y <> 0 ->
  exists r, c_rem t1 t2 = Value r /\ gamma_int_unsigned r (Int.modu x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz.
  pose proof (Int.unsigned_range_2 x) as Hxr.
  pose proof (Int.unsigned_range_2 y) as Hyr.
  assert (Hypos : 0 < Int.unsigned y) by lia.
  pose proof (Z.mod_pos_bound (Int.unsigned x) (Int.unsigned y) Hypos) as Hmodb.
  assert (Hrem_eq : Z.modulo (Int.unsigned x) (Int.unsigned y) =
                    Z.rem (Int.unsigned x) (Int.unsigned y)).
  { symmetry. apply Z.rem_mod_nonneg; lia. }
  destruct (c_rem_sound t1 t2 H1 H2 (Int.unsigned x) (Int.unsigned y) Hx Hy Hynz)
    as [r [Hrem Hmem]].
  exists r; split; [exact Hrem |].
  unfold gamma_int_unsigned, Int.modu.
  rewrite Int.unsigned_repr by lia. rewrite Hrem_eq. exact Hmem.
Qed.

(** Signed 32-bit arithmetic (wrapping CompCert [repr] and ISO C99 no-UB). *)

Lemma int_neg_signed : forall x : Int.int,
  Int.neg x = Int.repr (- Int.signed x).
Proof.
  intros x. unfold Int.neg. apply Int.eqm_samerepr.
  apply Int.eqm_neg. apply Int.eqm_sym. apply Int.eqm_signed_unsigned.
Qed.

Theorem compcert_int_add_signed_wrap_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  gamma_int_signed (cast 32 true (add t1 t2)) (Int.add x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. rewrite Int.add_signed.
  apply compcert_int_cast_signed_sound; [apply add_wf | apply add_sound]; assumption.
Qed.

Theorem compcert_int_add_signed_no_overflow_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  Int.min_signed <= Int.signed x + Int.signed y <= Int.max_signed ->
  gamma_int_signed (add t1 t2) (Int.add x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hno_ovf.
  unfold gamma_int_signed. rewrite Int.add_signed, Int.signed_repr by exact Hno_ovf.
  apply add_sound; assumption.
Qed.

Theorem compcert_int_sub_signed_wrap_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  gamma_int_signed (cast 32 true (sub t1 t2)) (Int.sub x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. rewrite Int.sub_signed.
  apply compcert_int_cast_signed_sound; [apply sub_wf | apply sub_sound]; assumption.
Qed.

Theorem compcert_int_sub_signed_no_overflow_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  Int.min_signed <= Int.signed x - Int.signed y <= Int.max_signed ->
  gamma_int_signed (sub t1 t2) (Int.sub x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hno_ovf.
  unfold gamma_int_signed. rewrite Int.sub_signed, Int.signed_repr by exact Hno_ovf.
  apply sub_sound; assumption.
Qed.

Theorem compcert_int_mul_signed_wrap_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  gamma_int_signed (cast 32 true (mul t1 t2)) (Int.mul x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. rewrite Int.mul_signed.
  apply compcert_int_cast_signed_sound; [apply mul_wf | apply mul_sound]; assumption.
Qed.

Theorem compcert_int_mul_signed_no_overflow_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  Int.min_signed <= Int.signed x * Int.signed y <= Int.max_signed ->
  gamma_int_signed (mul t1 t2) (Int.mul x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hno_ovf.
  unfold gamma_int_signed. rewrite Int.mul_signed, Int.signed_repr by exact Hno_ovf.
  apply mul_sound; assumption.
Qed.

Theorem compcert_int_neg_signed_wrap_sound : forall t (x : Int.int),
  wf t -> gamma_int_signed t x ->
  gamma_int_signed (cast 32 true (neg t)) (Int.neg x).
Proof.
  intros t x H1 Hx. rewrite int_neg_signed.
  apply compcert_int_cast_signed_sound; [apply neg_wf | apply neg_sound]; assumption.
Qed.

Theorem compcert_int_neg_signed_no_overflow_sound : forall t (x : Int.int),
  wf t -> gamma_int_signed t x ->
  Int.signed x <> Int.min_signed ->
  gamma_int_signed (neg t) (Int.neg x).
Proof.
  intros t x H1 Hx Hnotmin.
  pose proof (Int.signed_range x) as Hrng.
  unfold Int.min_signed, Int.max_signed in *.
  unfold gamma_int_signed.
  rewrite int_neg_signed, Int.signed_repr by (unfold Int.min_signed, Int.max_signed; lia).
  apply neg_sound; assumption.
Qed.

(** Signed 32-bit division & remainder (ISO C99 §6.5.5 guards). *)

Theorem compcert_int_divs_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  Int.signed y <> 0 ->
  ~ (Int.signed x = Int.min_signed /\ Int.signed y = -1) ->
  exists r, div t1 t2 = Value r /\ gamma_int_signed r (Int.divs x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz Hno_min1.
  pose proof (Int.signed_range x) as Hxr.
  pose proof (Int.signed_range y) as Hyr.
  pose proof (signed_quot_no_overflow Int.half_modulus (Int.signed x) (Int.signed y)
                Int.half_modulus_pos Hxr Hyr Hynz Hno_min1) as Hqrange.
  destruct (div_sound t1 t2 H1 H2 (Int.signed x) (Int.signed y) Hx Hy Hynz)
    as [r [Hdiv Hmem]].
  exists r; split; [exact Hdiv |].
  unfold gamma_int_signed, Int.divs.
  rewrite Int.signed_repr by exact Hqrange.
  exact Hmem.
Qed.

Theorem compcert_int_mods_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  Int.signed y <> 0 ->
  ~ (Int.signed x = Int.min_signed /\ Int.signed y = -1) ->
  exists r, c_rem t1 t2 = Value r /\ gamma_int_signed r (Int.mods x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz Hno_min1.
  pose proof (Int.signed_range x) as Hxr.
  pose proof (Int.signed_range y) as Hyr.
  pose proof (rem_bounds_abs (Int.signed x) (Int.signed y) Hynz) as [Hrx [Hry [Hrpos Hrneg]]].
  assert (Hrrange : Int.min_signed <= Z.rem (Int.signed x) (Int.signed y) <= Int.max_signed).
  { unfold Int.min_signed, Int.max_signed in *.
    destruct (Z.le_gt_cases 0 (Int.signed x)) as [Hx0 | Hxneg].
    - pose proof (Hrpos Hx0). lia.
    - pose proof (Hrneg ltac:(lia)). lia. }
  destruct (c_rem_sound t1 t2 H1 H2 (Int.signed x) (Int.signed y) Hx Hy Hynz)
    as [r [Hrem Hmem]].
  exists r; split; [exact Hrem |].
  unfold gamma_int_signed, Int.mods.
  rewrite Int.signed_repr by exact Hrrange.
  exact Hmem.
Qed.

(** CompCert 32-bit comparisons & backward multiplication. *)

Lemma int_eq_iff_signed : forall x y : Int.int,
  Int.eq x y = true <-> Int.signed x = Int.signed y.
Proof.
  intros x y. unfold Int.eq. destruct (zeq (Int.unsigned x) (Int.unsigned y)) as [Heq | Hneq].
  - split; [intros _; unfold Int.signed; rewrite Heq; reflexivity | intros _; reflexivity].
  - split; [discriminate | intros Hs; exfalso; apply Hneq].
    pose proof (Int.unsigned_range x) as Hrx.
    pose proof (Int.unsigned_range y) as Hry.
    unfold Int.signed in Hs.
    destruct (zlt (Int.unsigned x) Int.half_modulus);
    destruct (zlt (Int.unsigned y) Int.half_modulus); lia.
Qed.

Lemma int_cmp_iff_eval_rel : forall c (x y : Int.int),
  Int.cmp c x y = true <-> eval_rel (cc_to_rel c) (Int.signed x) (Int.signed y).
Proof.
  intros c x y.
  destruct c; unfold Int.cmp, Int.lt, cc_to_rel, eval_rel.
  - apply int_eq_iff_signed.
  - rewrite negb_true_iff. split.
    + intros Hf Heq. apply int_eq_iff_signed in Heq. congruence.
    + intros Hneq. destruct (Int.eq x y) eqn:E; [| reflexivity].
      apply int_eq_iff_signed in E. congruence.
  - destruct (zlt (Int.signed x) (Int.signed y)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int.signed y) (Int.signed x)); simpl; split; try lia; discriminate.
  - destruct (zlt (Int.signed y) (Int.signed x)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int.signed x) (Int.signed y)); simpl; split; try lia; discriminate.
Qed.

Lemma int_cmpu_iff_eval_rel : forall c (x y : Int.int),
  Int.cmpu c x y = true <-> eval_rel (cc_to_rel c) (Int.unsigned x) (Int.unsigned y).
Proof.
  intros c x y.
  destruct c; unfold Int.cmpu, Int.eq, Int.ltu, cc_to_rel, eval_rel.
  - destruct (zeq (Int.unsigned x) (Int.unsigned y)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zeq (Int.unsigned x) (Int.unsigned y)); simpl; split; try lia; discriminate.
  - destruct (zlt (Int.unsigned x) (Int.unsigned y)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int.unsigned y) (Int.unsigned x)); simpl; split; try lia; discriminate.
  - destruct (zlt (Int.unsigned y) (Int.unsigned x)); simpl; split; try lia; discriminate.
  - rewrite negb_true_iff.
    destruct (zlt (Int.unsigned x) (Int.unsigned y)); simpl; split; try lia; discriminate.
Qed.

Theorem compcert_int_forward_cmp_sound : forall c t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  (forward_comp (cc_to_rel c) t1 t2 = True -> Int.cmp c x y = true) /\
  (forward_comp (cc_to_rel c) t1 t2 = False -> Int.cmp c x y = false).
Proof.
  intros c t1 t2 x y H1 H2 Hx Hy.
  pose proof (forward_comp_sound (cc_to_rel c) t1 t2 H1 H2 (Int.signed x) (Int.signed y) Hx Hy)
    as [Ht Hf].
  split; intros H.
  - apply int_cmp_iff_eval_rel. apply Ht. exact H.
  - destruct (Int.cmp c x y) eqn:Hcmp; [| reflexivity].
    exfalso. apply (Hf H). apply int_cmp_iff_eval_rel. exact Hcmp.
Qed.

Theorem compcert_int_forward_cmpu_sound : forall c t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  (forward_comp (cc_to_rel c) t1 t2 = True -> Int.cmpu c x y = true) /\
  (forward_comp (cc_to_rel c) t1 t2 = False -> Int.cmpu c x y = false).
Proof.
  intros c t1 t2 x y H1 H2 Hx Hy.
  pose proof (forward_comp_sound (cc_to_rel c) t1 t2 H1 H2 (Int.unsigned x) (Int.unsigned y) Hx Hy)
    as [Ht Hf].
  split; intros H.
  - apply int_cmpu_iff_eval_rel. apply Ht. exact H.
  - destruct (Int.cmpu c x y) eqn:Hcmp; [| reflexivity].
    exfalso. apply (Hf H). apply int_cmpu_iff_eval_rel. exact Hcmp.
Qed.

Theorem compcert_int_backward_cmp_left_sound : forall c l r (x y : Int.int),
  wf l -> wf r -> gamma_int_signed l x -> gamma_int_signed r y ->
  Int.cmp c x y = true ->
  exists l', backward_comp_left (cc_to_rel c) l r = Value l' /\ gamma_int_signed l' x.
Proof.
  intros c l r x y H1 H2 Hx Hy Hcmp.
  apply int_cmp_iff_eval_rel in Hcmp.
  apply backward_comp_left_sound with (y := Int.signed y); assumption.
Qed.

Theorem compcert_int_backward_cmpu_left_sound : forall c l r (x y : Int.int),
  wf l -> wf r -> gamma_int_unsigned l x -> gamma_int_unsigned r y ->
  Int.cmpu c x y = true ->
  exists l', backward_comp_left (cc_to_rel c) l r = Value l' /\ gamma_int_unsigned l' x.
Proof.
  intros c l r x y H1 H2 Hx Hy Hcmp.
  apply int_cmpu_iff_eval_rel in Hcmp.
  apply backward_comp_left_sound with (y := Int.unsigned y); assumption.
Qed.

Theorem compcert_int_backward_mult_signed_sound : forall right result (l r : Int.int),
  wf right -> wf result ->
  gamma_int_signed right r ->
  Int.min_signed <= Int.signed l * Int.signed r <= Int.max_signed ->
  gamma_int_signed result (Int.mul l r) ->
  match backward_mult_int_left right result with
  | Bottom => Logic.False
  | Value None => Logic.True
  | Value (Some t) => gamma_int_signed t l
  end.
Proof.
  intros right result l r H1 H2 Hr Hno_ovf Hres.
  unfold gamma_int_signed in Hres.
  rewrite Int.mul_signed, Int.signed_repr in Hres by exact Hno_ovf.
  apply backward_mult_int_left_sound with (r := Int.signed r); assumption.
Qed.

Theorem compcert_int_backward_mult_unsigned_sound : forall right result (l r : Int.int),
  wf right -> wf result ->
  gamma_int_unsigned right r ->
  Int.unsigned l * Int.unsigned r <= Int.max_unsigned ->
  gamma_int_unsigned result (Int.mul l r) ->
  match backward_mult_int_left right result with
  | Bottom => Logic.False
  | Value None => Logic.True
  | Value (Some t) => gamma_int_unsigned t l
  end.
Proof.
  intros right result l r H1 H2 Hr Hnowrap Hres.
  pose proof (Int.unsigned_range l) as Hl.
  pose proof (Int.unsigned_range r) as Hr0.
  unfold gamma_int_unsigned, Int.mul in Hres.
  rewrite Int.unsigned_repr in Hres by nia.
  apply backward_mult_int_left_sound with (r := Int.unsigned r); assumption.
Qed.

(** CompCert 32-bit bitwise and shift bridge ([not], [and], [or], [xor], [shl], [shru], [shr]). *)

Lemma int_and_unsigned_val : forall x y : Int.int,
  Int.unsigned (Int.and x y) = Z.land (Int.unsigned x) (Int.unsigned y).
Proof.
  intros x y. unfold Int.and.
  pose proof (z_land_unsigned_range 32 (Int.unsigned x) (Int.unsigned y) ltac:(lia)
                (Int.unsigned_range x) (Int.unsigned_range y)) as Hr.
  apply Int.unsigned_repr. unfold Int.max_unsigned. rewrite int_modulus_eq. lia.
Qed.

Lemma int_or_unsigned_val : forall x y : Int.int,
  Int.unsigned (Int.or x y) = Z.lor (Int.unsigned x) (Int.unsigned y).
Proof.
  intros x y. unfold Int.or.
  pose proof (z_lor_unsigned_range 32 (Int.unsigned x) (Int.unsigned y) ltac:(lia)
                (Int.unsigned_range x) (Int.unsigned_range y)) as Hr.
  apply Int.unsigned_repr. unfold Int.max_unsigned. rewrite int_modulus_eq. lia.
Qed.

Lemma int_xor_unsigned_val : forall x y : Int.int,
  Int.unsigned (Int.xor x y) = Z.lxor (Int.unsigned x) (Int.unsigned y).
Proof.
  intros x y. unfold Int.xor.
  pose proof (z_lxor_unsigned_range 32 (Int.unsigned x) (Int.unsigned y) ltac:(lia)
                (Int.unsigned_range x) (Int.unsigned_range y)) as Hr.
  apply Int.unsigned_repr. unfold Int.max_unsigned. rewrite int_modulus_eq. lia.
Qed.

Lemma int_not_unsigned_val : forall x : Int.int,
  Int.unsigned (Int.not x) = z_cast 32 false (Z.lnot (Int.unsigned x)).
Proof.
  intros x. unfold Int.not. rewrite int_xor_unsigned_val.
  change (Int.unsigned Int.mone) with (Z.pow 2 32 - 1).
  apply z_lnot_mod_of_lxor_maxu; [lia | exact (Int.unsigned_range x)].
Qed.

Lemma int_not_signed_val : forall x : Int.int,
  Int.signed (Int.not x) = Z.lnot (Int.signed x).
Proof.
  intros x.
  assert (Hmod : Z.modulo (Z.lnot (Int.unsigned x)) (Z.pow 2 32) =
                 Z.modulo (Z.lnot (Int.signed x)) (Z.pow 2 32)).
  { apply z_lnot_mod_compat; [lia | symmetry; apply int_signed_mod_unsigned]. }
  assert (Hrepr : Int.signed (Int.not x) = Int.signed (Int.repr (Z.lnot (Int.signed x)))).
  { unfold Int.signed. rewrite int_not_unsigned_val. unfold z_cast.
    rewrite Hmod, Int.unsigned_repr_eq, int_modulus_eq. reflexivity. }
  rewrite Hrepr. apply Int.signed_repr.
  pose proof (Int.signed_range x).
  unfold Int.min_signed, Int.max_signed, Z.lnot, Z.pred in *. lia.
Qed.

Lemma int_and_signed_val : forall x y : Int.int,
  Int.signed (Int.and x y) = Z.land (Int.signed x) (Int.signed y).
Proof.
  intros x y.
  assert (Hmod : Z.modulo (Z.land (Int.unsigned x) (Int.unsigned y)) (Z.pow 2 32) =
                 Z.modulo (Z.land (Int.signed x) (Int.signed y)) (Z.pow 2 32)).
  { apply z_land_mod_compat; [lia | symmetry; apply int_signed_mod_unsigned | symmetry; apply int_signed_mod_unsigned]. }
  assert (Hrepr : Int.signed (Int.and x y) = Int.signed (Int.repr (Z.land (Int.signed x) (Int.signed y)))).
  { unfold Int.and. rewrite !Int.signed_repr_eq, int_modulus_eq, Hmod. reflexivity. }
  rewrite Hrepr. apply Int.signed_repr.
  pose proof (Int.signed_range x) as Hx. pose proof (Int.signed_range y) as Hy.
  unfold Int.min_signed, Int.max_signed in *. rewrite int_half_modulus_eq in *.
  apply (z_land_signed_range 32 _ _ ltac:(lia) Hx Hy).
Qed.

Lemma int_or_signed_val : forall x y : Int.int,
  Int.signed (Int.or x y) = Z.lor (Int.signed x) (Int.signed y).
Proof.
  intros x y.
  assert (Hmod : Z.modulo (Z.lor (Int.unsigned x) (Int.unsigned y)) (Z.pow 2 32) =
                 Z.modulo (Z.lor (Int.signed x) (Int.signed y)) (Z.pow 2 32)).
  { apply z_lor_mod_compat; [lia | symmetry; apply int_signed_mod_unsigned | symmetry; apply int_signed_mod_unsigned]. }
  assert (Hrepr : Int.signed (Int.or x y) = Int.signed (Int.repr (Z.lor (Int.signed x) (Int.signed y)))).
  { unfold Int.or. rewrite !Int.signed_repr_eq, int_modulus_eq, Hmod. reflexivity. }
  rewrite Hrepr. apply Int.signed_repr.
  pose proof (Int.signed_range x) as Hx. pose proof (Int.signed_range y) as Hy.
  unfold Int.min_signed, Int.max_signed in *. rewrite int_half_modulus_eq in *.
  apply (z_lor_signed_range 32 _ _ ltac:(lia) Hx Hy).
Qed.

Lemma int_xor_signed_val : forall x y : Int.int,
  Int.signed (Int.xor x y) = Z.lxor (Int.signed x) (Int.signed y).
Proof.
  intros x y.
  assert (Hmod : Z.modulo (Z.lxor (Int.unsigned x) (Int.unsigned y)) (Z.pow 2 32) =
                 Z.modulo (Z.lxor (Int.signed x) (Int.signed y)) (Z.pow 2 32)).
  { apply z_lxor_mod_compat; [lia | symmetry; apply int_signed_mod_unsigned | symmetry; apply int_signed_mod_unsigned]. }
  assert (Hrepr : Int.signed (Int.xor x y) = Int.signed (Int.repr (Z.lxor (Int.signed x) (Int.signed y)))).
  { unfold Int.xor. rewrite !Int.signed_repr_eq, int_modulus_eq, Hmod. reflexivity. }
  rewrite Hrepr. apply Int.signed_repr.
  pose proof (Int.signed_range x) as Hx. pose proof (Int.signed_range y) as Hy.
  unfold Int.min_signed, Int.max_signed in *. rewrite int_half_modulus_eq in *.
  apply (z_lxor_signed_range 32 _ _ ltac:(lia) Hx Hy).
Qed.

Theorem compcert_int_not_unsigned_sound : forall t (x : Int.int),
  wf t -> gamma_int_unsigned t x ->
  gamma_int_unsigned (bitwise_unsigned_not 32 t) (Int.not x).
Proof.
  intros t x Hwf Hx. unfold gamma_int_unsigned. rewrite int_not_unsigned_val.
  apply bitwise_unsigned_not_sound; [lia | exact Hwf | exact Hx].
Qed.

Theorem compcert_int_not_signed_sound : forall t (x : Int.int),
  wf t -> gamma_int_signed t x ->
  gamma_int_signed (bitwise_signed_not t) (Int.not x).
Proof.
  intros t x Hwf Hx. unfold gamma_int_signed. rewrite int_not_signed_val.
  apply bitwise_signed_not_sound; assumption.
Qed.

Theorem compcert_int_and_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  gamma_int_unsigned (bitwise_and t1 t2) (Int.and x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold gamma_int_unsigned. rewrite int_and_unsigned_val.
  apply bitwise_and_sound; assumption.
Qed.

Theorem compcert_int_and_signed_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  gamma_int_signed (bitwise_and t1 t2) (Int.and x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold gamma_int_signed. rewrite int_and_signed_val.
  apply bitwise_and_sound; assumption.
Qed.

Theorem compcert_int_or_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  gamma_int_unsigned (bitwise_or t1 t2) (Int.or x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold gamma_int_unsigned. rewrite int_or_unsigned_val.
  apply bitwise_or_sound; assumption.
Qed.

Theorem compcert_int_or_signed_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  gamma_int_signed (bitwise_or t1 t2) (Int.or x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold gamma_int_signed. rewrite int_or_signed_val.
  apply bitwise_or_sound; assumption.
Qed.

Theorem compcert_int_xor_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  gamma_int_unsigned (bitwise_xor t1 t2) (Int.xor x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold gamma_int_unsigned. rewrite int_xor_unsigned_val.
  apply bitwise_xor_sound; assumption.
Qed.

Theorem compcert_int_xor_signed_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_signed t2 y ->
  gamma_int_signed (bitwise_xor t1 t2) (Int.xor x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy. unfold gamma_int_signed. rewrite int_xor_signed_val.
  apply bitwise_xor_sound; assumption.
Qed.

Theorem compcert_int_shl_unsigned_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  0 <= Int.unsigned y < 32 ->
  exists r, shift_left t1 t2 = Value r /\
            gamma_int_unsigned (cast 32 false r) (Int.shl x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy [Hy0 _].
  destruct (shift_left_sound t1 t2 H1 H2 (Int.unsigned x) (Int.unsigned y) Hx Hy Hy0)
    as [r [Hsl Hr]].
  pose proof (shift_left_wf t1 t2 r H1 H2 Hsl) as Hrwf.
  exists r; split; [exact Hsl |].
  unfold Int.shl. apply compcert_int_cast_unsigned_sound; assumption.
Qed.

Theorem compcert_int_shl_signed_no_overflow_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_unsigned t2 y ->
  0 <= Int.signed x ->
  0 <= Int.unsigned y < 32 ->
  Int.signed x * Z.pow 2 (Int.unsigned y) <= Int.max_signed ->
  exists r, shift_left t1 t2 = Value r /\
            gamma_int_signed r (Int.shl x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hx0 [Hy0 _] Hno_ovf.
  assert (Heq_ux : Int.unsigned x = Int.signed x).
  { pose proof (Int.signed_range x) as Hsr.
    pose proof (Int.unsigned_range x) as Hur.
    unfold Int.signed in *.
    destruct (zlt (Int.unsigned x) Int.half_modulus); lia. }
  destruct (shift_left_sound t1 t2 H1 H2 (Int.signed x) (Int.unsigned y) Hx Hy Hy0)
    as [r [Hsl Hr]].
  exists r; split; [exact Hsl |].
  unfold gamma_int_signed, Int.shl.
  rewrite Heq_ux, Int.signed_repr.
  - exact Hr.
  - rewrite Z.shiftl_mul_pow2 by exact Hy0.
    pose proof (Z.pow_pos_nonneg 2 (Int.unsigned y) ltac:(lia) Hy0).
    unfold Int.min_signed, Int.max_signed in *. nia.
Qed.

Theorem compcert_int_shru_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_unsigned t1 x -> gamma_int_unsigned t2 y ->
  0 <= Int.unsigned y < 32 ->
  exists r, shift_right t1 t2 = Value r /\
            gamma_int_unsigned r (Int.shru x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy [Hy0 _].
  destruct (shift_right_sound t1 t2 H1 H2 (Int.unsigned x) (Int.unsigned y) Hx Hy Hy0)
    as [r [Hsr Hr]].
  exists r; split; [exact Hsr |].
  unfold gamma_int_unsigned, Int.shru.
  rewrite Int.unsigned_repr.
  - exact Hr.
  - apply z_shru_range; [exact (Int.unsigned_range_2 x) | exact Hy0].
Qed.

Theorem compcert_int_shr_sound : forall t1 t2 (x y : Int.int),
  wf t1 -> wf t2 -> gamma_int_signed t1 x -> gamma_int_unsigned t2 y ->
  0 <= Int.unsigned y < 32 ->
  exists r, shift_right t1 t2 = Value r /\
            gamma_int_signed r (Int.shr x y).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy [Hy0 _].
  destruct (shift_right_sound t1 t2 H1 H2 (Int.signed x) (Int.unsigned y) Hx Hy Hy0)
    as [r [Hsr Hr]].
  exists r; split; [exact Hsr |].
  unfold gamma_int_signed, Int.shr.
  rewrite Int.signed_repr.
  - exact Hr.
  - apply z_shr_range; [exact Int.half_modulus_pos | exact (Int.signed_range x) | exact Hy0].
Qed.

Theorem c99_int32_ext_8_16_sound : forall t (x : Int.int),
  wf t -> gamma t (Int.signed x) ->
  gamma (cast 8 true t) (Int.signed (Int.sign_ext 8 x)) /\
  gamma (cast 8 false t) (Int.unsigned (Int.zero_ext 8 x)) /\
  gamma (cast 16 true t) (Int.signed (Int.sign_ext 16 x)) /\
  gamma (cast 16 false t) (Int.unsigned (Int.zero_ext 16 x)).
Proof.
  intros t x Hwf Hx. split; [| split; [| split]].
  - apply compcert_int_sign_ext_signed_sound; [lia | exact Hwf | exact Hx].
  - apply compcert_int_zero_ext_signed_sound; [lia | exact Hwf | exact Hx].
  - apply compcert_int_sign_ext_signed_sound; [lia | exact Hwf | exact Hx].
  - apply compcert_int_zero_ext_signed_sound; [lia | exact Hwf | exact Hx].
Qed.

(** ========================================================================= *)
(** Part 2: CompCert 3.18 [Integers.Int64] (64-bit) soundness bridge          *)
(** ========================================================================= *)

Lemma int64_modulus_eq : Int64.modulus = Z.pow 2 64.
Proof. reflexivity. Qed.

Lemma int64_half_modulus_eq : Int64.half_modulus = Z.pow 2 63.
Proof. reflexivity. Qed.

Lemma int64_signed_mod_unsigned : forall x : Int64.int,
  Z.modulo (Int64.signed x) (Z.pow 2 64) = Z.modulo (Int64.unsigned x) (Z.pow 2 64).
Proof.
  intros x.
  pose proof (Int64.unsigned_range x) as Hr.
  rewrite int64_modulus_eq in Hr.
  unfold Int64.signed.
  rewrite int64_half_modulus_eq, int64_modulus_eq.
  destruct (zlt (Int64.unsigned x) (Z.pow 2 63)); [reflexivity |].
  replace (Int64.unsigned x - Z.pow 2 64)
    with (Int64.unsigned x + (-1) * Z.pow 2 64) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma int64_unsigned_repr_eq_z_cast : forall x,
  Int64.unsigned (Int64.repr x) = z_cast 64 false x.
Proof.
  intros x. rewrite Int64.unsigned_repr_eq, int64_modulus_eq. reflexivity.
Qed.

Lemma int64_signed_repr_eq_z_cast : forall x,
  Int64.signed (Int64.repr x) = z_cast 64 true x.
Proof.
  intros x. rewrite Int64.signed_repr_eq, int64_modulus_eq, int64_half_modulus_eq.
  apply (z_signed_mod_eq_z_cast 64 x ltac:(lia)).
Qed.

Theorem c99_int64_cast_sound : forall t v,
  wf t -> gamma t v ->
  gamma (cast 64 true t) (Int64.signed (Int64.repr v)) /\
  gamma (cast 64 false t) (Int64.unsigned (Int64.repr v)).
Proof.
  intros t v Hwf Hv. split.
  - rewrite int64_signed_repr_eq_z_cast. apply cast_sound; [lia | exact Hwf | exact Hv].
  - rewrite int64_unsigned_repr_eq_z_cast. apply cast_sound; [lia | exact Hwf | exact Hv].
Qed.

Theorem c99_int64_arith_unsigned_sound : forall t1 t2 (x y : Int64.int),
  wf t1 -> wf t2 ->
  gamma t1 (Int64.unsigned x) -> gamma t2 (Int64.unsigned y) ->
  gamma (cast 64 false (add t1 t2)) (Int64.unsigned (Int64.add x y)) /\
  gamma (cast 64 false (sub t1 t2)) (Int64.unsigned (Int64.sub x y)) /\
  gamma (cast 64 false (mul t1 t2)) (Int64.unsigned (Int64.mul x y)) /\
  gamma (cast 64 false (neg t1)) (Int64.unsigned (Int64.neg x)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy.
  unfold Int64.add, Int64.sub, Int64.mul, Int64.neg.
  rewrite !int64_unsigned_repr_eq_z_cast.
  split; [| split; [| split]].
  - apply cast_sound; [lia | apply add_wf; assumption | apply add_sound; assumption].
  - apply cast_sound; [lia | apply sub_wf; assumption | apply sub_sound; assumption].
  - apply cast_sound; [lia | apply mul_wf; assumption | apply mul_sound; assumption].
  - apply cast_sound; [lia | apply neg_wf; assumption | apply neg_sound; assumption].
Qed.

Theorem c99_int64_arith_signed_sound : forall t1 t2 (x y : Int64.int),
  wf t1 -> wf t2 ->
  gamma t1 (Int64.signed x) -> gamma t2 (Int64.signed y) ->
  gamma (cast 64 true (add t1 t2)) (Int64.signed (Int64.add x y)) /\
  gamma (cast 64 true (sub t1 t2)) (Int64.signed (Int64.sub x y)) /\
  gamma (cast 64 true (mul t1 t2)) (Int64.signed (Int64.mul x y)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy.
  rewrite Int64.add_signed, Int64.sub_signed, Int64.mul_signed, !int64_signed_repr_eq_z_cast.
  split; [| split].
  - apply cast_sound; [lia | apply add_wf; assumption | apply add_sound; assumption].
  - apply cast_sound; [lia | apply sub_wf; assumption | apply sub_sound; assumption].
  - apply cast_sound; [lia | apply mul_wf; assumption | apply mul_sound; assumption].
Qed.

Theorem c99_int64_divs_mods_sound : forall t1 t2 (x y : Int64.int),
  wf t1 -> wf t2 ->
  gamma t1 (Int64.signed x) -> gamma t2 (Int64.signed y) ->
  Int64.signed y <> 0 ->
  ~ (Int64.signed x = Int64.min_signed /\ Int64.signed y = -1) ->
  (exists r, div t1 t2 = Value r /\ gamma r (Int64.signed (Int64.divs x y))) /\
  (exists r, c_rem t1 t2 = Value r /\ gamma r (Int64.signed (Int64.mods x y))).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz Hno_min1.
  pose proof (Int64.signed_range x) as Hxr.
  pose proof (Int64.signed_range y) as Hyr.
  split.
  - pose proof (signed_quot_no_overflow Int64.half_modulus (Int64.signed x) (Int64.signed y)
                  Int64.half_modulus_pos Hxr Hyr Hynz Hno_min1) as Hqrange.
    destruct (div_sound t1 t2 H1 H2 (Int64.signed x) (Int64.signed y) Hx Hy Hynz)
      as [r [Hdiv Hmem]].
    exists r; split; [exact Hdiv |].
    unfold Int64.divs. rewrite Int64.signed_repr by exact Hqrange. exact Hmem.
  - pose proof (rem_bounds_abs (Int64.signed x) (Int64.signed y) Hynz) as [Hrx [Hry [Hrpos Hrneg]]].
    assert (Hrrange : Int64.min_signed <= Z.rem (Int64.signed x) (Int64.signed y) <= Int64.max_signed).
    { unfold Int64.min_signed, Int64.max_signed in *.
      destruct (Z.le_gt_cases 0 (Int64.signed x)) as [Hx0 | Hxneg].
      - pose proof (Hrpos Hx0). lia.
      - pose proof (Hrneg ltac:(lia)). lia. }
    destruct (c_rem_sound t1 t2 H1 H2 (Int64.signed x) (Int64.signed y) Hx Hy Hynz)
      as [r [Hrem Hmem]].
    exists r; split; [exact Hrem |].
    unfold Int64.mods. rewrite Int64.signed_repr by exact Hrrange. exact Hmem.
Qed.

Theorem c99_int64_divu_modu_sound : forall t1 t2 (x y : Int64.int),
  wf t1 -> wf t2 ->
  gamma t1 (Int64.unsigned x) -> gamma t2 (Int64.unsigned y) ->
  Int64.unsigned y <> 0 ->
  (exists r, div t1 t2 = Value r /\ gamma r (Int64.unsigned (Int64.divu x y))) /\
  (exists r, c_rem t1 t2 = Value r /\ gamma r (Int64.unsigned (Int64.modu x y))).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy Hynz. split.
  - destruct (unsigned_div_range Int64.max_unsigned (Int64.unsigned x) (Int64.unsigned y)
                (Int64.unsigned_range_2 x) (Int64.unsigned_range_2 y) Hynz) as [Hrng [Hquot _]].
    destruct (div_sound t1 t2 H1 H2 (Int64.unsigned x) (Int64.unsigned y) Hx Hy Hynz)
      as [r [Hdiv Hmem]].
    exists r; split; [exact Hdiv |].
    unfold Int64.divu. rewrite Int64.unsigned_repr by exact Hrng. rewrite Hquot. exact Hmem.
  - pose proof (Int64.unsigned_range_2 x) as Hxr.
    pose proof (Int64.unsigned_range_2 y) as Hyr.
    assert (Hypos : 0 < Int64.unsigned y) by lia.
    pose proof (Z.mod_pos_bound (Int64.unsigned x) (Int64.unsigned y) Hypos) as Hmodb.
    assert (Hrem_eq : Z.modulo (Int64.unsigned x) (Int64.unsigned y) =
                      Z.rem (Int64.unsigned x) (Int64.unsigned y)).
    { symmetry. apply Z.rem_mod_nonneg; lia. }
    destruct (c_rem_sound t1 t2 H1 H2 (Int64.unsigned x) (Int64.unsigned y) Hx Hy Hynz)
      as [r [Hrem Hmem]].
    exists r; split; [exact Hrem |].
    unfold Int64.modu. rewrite Int64.unsigned_repr by lia. rewrite Hrem_eq. exact Hmem.
Qed.

Theorem c99_int64_bitwise_shift_sound : forall t1 t2 (x y : Int64.int),
  wf t1 -> wf t2 ->
  gamma t1 (Int64.unsigned x) -> gamma t2 (Int64.unsigned y) ->
  0 <= Int64.unsigned y < 64 ->
  gamma (bitwise_unsigned_not 64 t1) (Int64.unsigned (Int64.not x)) /\
  gamma (bitwise_and t1 t2) (Int64.unsigned (Int64.and x y)) /\
  gamma (bitwise_or t1 t2) (Int64.unsigned (Int64.or x y)) /\
  gamma (bitwise_xor t1 t2) (Int64.unsigned (Int64.xor x y)) /\
  (exists r, shift_left t1 t2 = Value r /\
             gamma (cast 64 false r) (Int64.unsigned (Int64.shl x y))) /\
  (exists r, shift_right t1 t2 = Value r /\
             gamma r (Int64.unsigned (Int64.shru x y))).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy [Hy0 _].
  assert (Hxor : forall a b : Int64.int,
    Int64.unsigned (Int64.xor a b) = Z.lxor (Int64.unsigned a) (Int64.unsigned b)).
  { intros a b. unfold Int64.xor.
    pose proof (z_lxor_unsigned_range 64 (Int64.unsigned a) (Int64.unsigned b) ltac:(lia)
                  (Int64.unsigned_range a) (Int64.unsigned_range b)) as Hr.
    apply Int64.unsigned_repr. unfold Int64.max_unsigned. rewrite int64_modulus_eq. lia. }
  split; [| split; [| split; [| split; [| split]]]].
  - unfold Int64.not. rewrite Hxor.
    change (Int64.unsigned Int64.mone) with (Z.pow 2 64 - 1).
    rewrite (z_lnot_mod_of_lxor_maxu 64 (Int64.unsigned x) ltac:(lia) (Int64.unsigned_range x)).
    apply bitwise_unsigned_not_sound; [lia | exact H1 | exact Hx].
  - unfold Int64.and.
    pose proof (z_land_unsigned_range 64 (Int64.unsigned x) (Int64.unsigned y) ltac:(lia)
                  (Int64.unsigned_range x) (Int64.unsigned_range y)) as Hr.
    rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned; rewrite int64_modulus_eq; lia).
    apply bitwise_and_sound; assumption.
  - unfold Int64.or.
    pose proof (z_lor_unsigned_range 64 (Int64.unsigned x) (Int64.unsigned y) ltac:(lia)
                  (Int64.unsigned_range x) (Int64.unsigned_range y)) as Hr.
    rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned; rewrite int64_modulus_eq; lia).
    apply bitwise_or_sound; assumption.
  - rewrite Hxor. apply bitwise_xor_sound; assumption.
  - destruct (shift_left_sound t1 t2 H1 H2 (Int64.unsigned x) (Int64.unsigned y) Hx Hy Hy0)
      as [r [Hsl Hr]].
    exists r; split; [exact Hsl |].
    unfold Int64.shl. rewrite int64_unsigned_repr_eq_z_cast.
    apply cast_sound; [lia | apply (shift_left_wf t1 t2 r H1 H2 Hsl) | exact Hr].
  - destruct (shift_right_sound t1 t2 H1 H2 (Int64.unsigned x) (Int64.unsigned y) Hx Hy Hy0)
      as [r [Hsr Hr]].
    exists r; split; [exact Hsr |].
    unfold Int64.shru. rewrite Int64.unsigned_repr.
    + exact Hr.
    + apply z_shru_range; [exact (Int64.unsigned_range_2 x) | exact Hy0].
Qed.

Theorem c99_int64_shr_signed_sound : forall t1 t2 (x y : Int64.int),
  wf t1 -> wf t2 ->
  gamma t1 (Int64.signed x) -> gamma t2 (Int64.unsigned y) ->
  0 <= Int64.unsigned y < 64 ->
  exists r, shift_right t1 t2 = Value r /\
            gamma r (Int64.signed (Int64.shr x y)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy [Hy0 _].
  destruct (shift_right_sound t1 t2 H1 H2 (Int64.signed x) (Int64.unsigned y) Hx Hy Hy0)
    as [r [Hsr Hr]].
  exists r; split; [exact Hsr |].
  unfold Int64.shr. rewrite Int64.signed_repr.
  - exact Hr.
  - apply z_shr_range; [exact Int64.half_modulus_pos | exact (Int64.signed_range x) | exact Hy0].
Qed.

(** ========================================================================= *)
(** Part 3: CompCert 3.18 [Integers.Byte] (8-bit) & [Short] (16-bit) bridges  *)
(** ========================================================================= *)

Lemma byte_modulus_eq : Byte.modulus = Z.pow 2 8.
Proof. reflexivity. Qed.

Lemma byte_half_modulus_eq : Byte.half_modulus = Z.pow 2 (8 - 1).
Proof. reflexivity. Qed.

Theorem c99_int8_cast_sound : forall t v,
  wf t -> gamma t v ->
  gamma (cast 8 true t) (Byte.signed (Byte.repr v)) /\
  gamma (cast 8 false t) (Byte.unsigned (Byte.repr v)).
Proof.
  intros t v Hwf Hv. split.
  - rewrite Byte.signed_repr_eq, byte_modulus_eq, byte_half_modulus_eq.
    rewrite (z_signed_mod_eq_z_cast 8 v ltac:(lia)).
    apply cast_sound; [lia | exact Hwf | exact Hv].
  - rewrite Byte.unsigned_repr_eq, byte_modulus_eq.
    change (v mod Z.pow 2 8) with (z_cast 8 false v).
    apply cast_sound; [lia | exact Hwf | exact Hv].
Qed.

Theorem c99_int8_arith_sound : forall t1 t2 (x y : Byte.int),
  wf t1 -> wf t2 ->
  gamma t1 (Byte.unsigned x) -> gamma t2 (Byte.unsigned y) ->
  gamma (cast 8 false (add t1 t2)) (Byte.unsigned (Byte.add x y)) /\
  gamma (cast 8 false (sub t1 t2)) (Byte.unsigned (Byte.sub x y)) /\
  gamma (cast 8 false (mul t1 t2)) (Byte.unsigned (Byte.mul x y)) /\
  gamma (cast 8 false (neg t1)) (Byte.unsigned (Byte.neg x)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy.
  unfold Byte.add, Byte.sub, Byte.mul, Byte.neg.
  split; [| split; [| split]].
  - apply c99_int8_cast_sound; [apply add_wf; assumption | apply add_sound; assumption].
  - apply c99_int8_cast_sound; [apply sub_wf; assumption | apply sub_sound; assumption].
  - apply c99_int8_cast_sound; [apply mul_wf; assumption | apply mul_sound; assumption].
  - apply c99_int8_cast_sound; [apply neg_wf; assumption | apply neg_sound; assumption].
Qed.

Theorem c99_int8_bitwise_sound : forall t1 t2 (x y : Byte.int),
  wf t1 -> wf t2 ->
  gamma t1 (Byte.unsigned x) -> gamma t2 (Byte.unsigned y) ->
  gamma (bitwise_unsigned_not 8 t1) (Byte.unsigned (Byte.not x)) /\
  gamma (bitwise_and t1 t2) (Byte.unsigned (Byte.and x y)) /\
  gamma (bitwise_or t1 t2) (Byte.unsigned (Byte.or x y)) /\
  gamma (bitwise_xor t1 t2) (Byte.unsigned (Byte.xor x y)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy.
  assert (Hxor : forall a b : Byte.int,
    Byte.unsigned (Byte.xor a b) = Z.lxor (Byte.unsigned a) (Byte.unsigned b)).
  { intros a b. unfold Byte.xor.
    pose proof (z_lxor_unsigned_range 8 (Byte.unsigned a) (Byte.unsigned b) ltac:(lia)
                  (Byte.unsigned_range a) (Byte.unsigned_range b)) as Hr.
    apply Byte.unsigned_repr. unfold Byte.max_unsigned. rewrite byte_modulus_eq. lia. }
  split; [| split; [| split]].
  - unfold Byte.not. rewrite Hxor.
    change (Byte.unsigned Byte.mone) with (Z.pow 2 8 - 1).
    rewrite (z_lnot_mod_of_lxor_maxu 8 (Byte.unsigned x) ltac:(lia) (Byte.unsigned_range x)).
    apply bitwise_unsigned_not_sound; [lia | exact H1 | exact Hx].
  - unfold Byte.and.
    pose proof (z_land_unsigned_range 8 (Byte.unsigned x) (Byte.unsigned y) ltac:(lia)
                  (Byte.unsigned_range x) (Byte.unsigned_range y)) as Hr.
    rewrite Byte.unsigned_repr by (unfold Byte.max_unsigned; rewrite byte_modulus_eq; lia).
    apply bitwise_and_sound; assumption.
  - unfold Byte.or.
    pose proof (z_lor_unsigned_range 8 (Byte.unsigned x) (Byte.unsigned y) ltac:(lia)
                  (Byte.unsigned_range x) (Byte.unsigned_range y)) as Hr.
    rewrite Byte.unsigned_repr by (unfold Byte.max_unsigned; rewrite byte_modulus_eq; lia).
    apply bitwise_or_sound; assumption.
  - rewrite Hxor. apply bitwise_xor_sound; assumption.
Qed.

Lemma short_modulus_eq : Short.modulus = Z.pow 2 16.
Proof. reflexivity. Qed.

Lemma short_half_modulus_eq : Short.half_modulus = Z.pow 2 (16 - 1).
Proof. reflexivity. Qed.

Theorem c99_int16_cast_sound : forall t v,
  wf t -> gamma t v ->
  gamma (cast 16 true t) (Short.signed (Short.repr v)) /\
  gamma (cast 16 false t) (Short.unsigned (Short.repr v)).
Proof.
  intros t v Hwf Hv. split.
  - rewrite Short.signed_repr_eq, short_modulus_eq, short_half_modulus_eq.
    rewrite (z_signed_mod_eq_z_cast 16 v ltac:(lia)).
    apply cast_sound; [lia | exact Hwf | exact Hv].
  - rewrite Short.unsigned_repr_eq, short_modulus_eq.
    change (v mod Z.pow 2 16) with (z_cast 16 false v).
    apply cast_sound; [lia | exact Hwf | exact Hv].
Qed.

Theorem c99_int16_arith_sound : forall t1 t2 (x y : Short.int),
  wf t1 -> wf t2 ->
  gamma t1 (Short.unsigned x) -> gamma t2 (Short.unsigned y) ->
  gamma (cast 16 false (add t1 t2)) (Short.unsigned (Short.add x y)) /\
  gamma (cast 16 false (sub t1 t2)) (Short.unsigned (Short.sub x y)) /\
  gamma (cast 16 false (mul t1 t2)) (Short.unsigned (Short.mul x y)) /\
  gamma (cast 16 false (neg t1)) (Short.unsigned (Short.neg x)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy.
  unfold Short.add, Short.sub, Short.mul, Short.neg.
  split; [| split; [| split]].
  - apply c99_int16_cast_sound; [apply add_wf; assumption | apply add_sound; assumption].
  - apply c99_int16_cast_sound; [apply sub_wf; assumption | apply sub_sound; assumption].
  - apply c99_int16_cast_sound; [apply mul_wf; assumption | apply mul_sound; assumption].
  - apply c99_int16_cast_sound; [apply neg_wf; assumption | apply neg_sound; assumption].
Qed.

Theorem c99_int16_bitwise_sound : forall t1 t2 (x y : Short.int),
  wf t1 -> wf t2 ->
  gamma t1 (Short.unsigned x) -> gamma t2 (Short.unsigned y) ->
  gamma (bitwise_unsigned_not 16 t1) (Short.unsigned (Short.not x)) /\
  gamma (bitwise_and t1 t2) (Short.unsigned (Short.and x y)) /\
  gamma (bitwise_or t1 t2) (Short.unsigned (Short.or x y)) /\
  gamma (bitwise_xor t1 t2) (Short.unsigned (Short.xor x y)).
Proof.
  intros t1 t2 x y H1 H2 Hx Hy.
  assert (Hxor : forall a b : Short.int,
    Short.unsigned (Short.xor a b) = Z.lxor (Short.unsigned a) (Short.unsigned b)).
  { intros a b. unfold Short.xor.
    pose proof (z_lxor_unsigned_range 16 (Short.unsigned a) (Short.unsigned b) ltac:(lia)
                  (Short.unsigned_range a) (Short.unsigned_range b)) as Hr.
    apply Short.unsigned_repr. unfold Short.max_unsigned. rewrite short_modulus_eq. lia. }
  split; [| split; [| split]].
  - unfold Short.not. rewrite Hxor.
    change (Short.unsigned Short.mone) with (Z.pow 2 16 - 1).
    rewrite (z_lnot_mod_of_lxor_maxu 16 (Short.unsigned x) ltac:(lia) (Short.unsigned_range x)).
    apply bitwise_unsigned_not_sound; [lia | exact H1 | exact Hx].
  - unfold Short.and.
    pose proof (z_land_unsigned_range 16 (Short.unsigned x) (Short.unsigned y) ltac:(lia)
                  (Short.unsigned_range x) (Short.unsigned_range y)) as Hr.
    rewrite Short.unsigned_repr by (unfold Short.max_unsigned; rewrite short_modulus_eq; lia).
    apply bitwise_and_sound; assumption.
  - unfold Short.or.
    pose proof (z_lor_unsigned_range 16 (Short.unsigned x) (Short.unsigned y) ltac:(lia)
                  (Short.unsigned_range x) (Short.unsigned_range y)) as Hr.
    rewrite Short.unsigned_repr by (unfold Short.max_unsigned; rewrite short_modulus_eq; lia).
    apply bitwise_or_sound; assumption.
  - rewrite Hxor. apply bitwise_xor_sound; assumption.
Qed.

(** ========================================================================= *)
(** Wave 1 CompCert 3.18 bridges: [scale_div], [scale_rem], [reduce_sign],    *)
(** [reduce_bit] for 32-bit [Integers.Int] and 64-bit [Integers.Int64].       *)
(** ========================================================================= *)

Theorem compcert_int_scale_div_signed_sound : forall t (x y : Int.int),
  wf t ->
  gamma t (Int.signed x) ->
  Int.signed y <> 0 ->
  (Int.signed x <> Int.min_signed \/ Int.signed y <> -1) ->
  gamma (scale_div false (Int.signed y) t) (Int.signed (Int.divs x y)).
Proof.
  intros t x y Hwf Hx Hy Hnoovf.
  unfold Int.divs.
  assert (Hrng : Int.min_signed <= Z.quot (Int.signed x) (Int.signed y) <= Int.max_signed).
  { pose proof (Int.signed_range x) as Hxr.
    pose proof (Int.signed_range y) as Hyr.
    change Int.min_signed with (-2147483648) in *.
    change Int.max_signed with 2147483647 in *.
    destruct (Z.eq_dec (Int.signed y) (-1)) as [Hy1 | Hyn1].
    - rewrite Hy1. change (-1) with (Z.opp 1). rewrite Z.quot_opp_r, Z.quot_1_r by lia. lia.
    - destruct (Z.eq_dec (Int.signed y) 1) as [Hy1' | Hyn1'].
      + rewrite Hy1', Z.quot_1_r. lia.
      + assert (Habs : 2 <= Z.abs (Int.signed y)) by lia.
        pose proof (Z.quot_rem' (Int.signed x) (Int.signed y)) as Hqr.
        destruct (Z.lt_ge_cases (Int.signed x) 0) as [Hxn | Hxp].
        * pose proof (Z.rem_bound_pos (- Int.signed x) (Z.abs (Int.signed y)) ltac:(lia) ltac:(lia)) as Hrb.
          rewrite Z.rem_opp_l in Hrb by lia.
          assert (Hrem_abs : Z.abs (Z.rem (Int.signed x) (Int.signed y)) < Z.abs (Int.signed y)).
          { destruct (Z.lt_ge_cases (Int.signed y) 0);
              [rewrite Z.abs_neq in Hrb by lia; rewrite Z.rem_opp_r in Hrb by lia | rewrite Z.abs_eq in Hrb by lia]; lia. }
          nia.
        * pose proof (Z.rem_bound_pos (Int.signed x) (Z.abs (Int.signed y)) Hxp ltac:(lia)) as Hrb.
          assert (Hrem_abs : Z.abs (Z.rem (Int.signed x) (Int.signed y)) < Z.abs (Int.signed y)).
          { destruct (Z.lt_ge_cases (Int.signed y) 0);
              [rewrite Z.abs_neq in Hrb by lia; rewrite Z.rem_opp_r in Hrb by lia | rewrite Z.abs_eq in Hrb by lia]; lia. }
          nia. }
  rewrite Int.signed_repr by exact Hrng.
  exact (scale_div_sound false (Int.signed y) t Hwf Hy (Int.signed x) Hx).
Qed.

Theorem compcert_int_scale_div_unsigned_sound : forall t (x y : Int.int),
  wf t ->
  gamma t (Int.unsigned x) ->
  Int.unsigned y <> 0 ->
  gamma (scale_div false (Int.unsigned y) t) (Int.unsigned (Int.divu x y)) /\
  gamma (scale_div true (Int.unsigned y) t) (Int.unsigned (Int.divu x y)).
Proof.
  intros t x y Hwf Hx Hy.
  unfold Int.divu.
  pose proof (Int.unsigned_range x) as Hxr.
  pose proof (Int.unsigned_range y) as Hyr.
  assert (Hq : 0 <= Int.unsigned x / Int.unsigned y <= Int.max_unsigned).
  { pose proof (Z.div_pos (Int.unsigned x) (Int.unsigned y) ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_upper_bound (Int.unsigned x) (Int.unsigned y) Int.max_unsigned ltac:(lia) ltac:(unfold Int.max_unsigned; nia)).
    lia. }
  rewrite Int.unsigned_repr by exact Hq.
  split.
  - rewrite <- Z.quot_div_nonneg by lia.
    exact (scale_div_sound false (Int.unsigned y) t Hwf Hy (Int.unsigned x) Hx).
  - rewrite <- ediv_eucl_pos by lia.
    exact (scale_div_sound true (Int.unsigned y) t Hwf Hy (Int.unsigned x) Hx).
Qed.

Theorem compcert_int_scale_rem_signed_sound : forall t (x y : Int.int),
  wf t ->
  gamma t (Int.signed x) ->
  Int.signed y <> 0 ->
  (Int.signed x <> Int.min_signed \/ Int.signed y <> -1) ->
  gamma (scale_rem false (Int.signed y) t) (Int.signed (Int.mods x y)).
Proof.
  intros t x y Hwf Hx Hy Hnoovf.
  unfold Int.mods.
  pose proof (Int.signed_range x) as Hxr.
  pose proof (Int.signed_range y) as Hyr.
  assert (Hrng : Int.min_signed <= Z.rem (Int.signed x) (Int.signed y) <= Int.max_signed).
  { pose proof (rem_op_bounds_trunc (Int.signed x) (Z.abs (Int.signed y)) ltac:(lia)) as [Hb _].
    assert (Hreq : Z.rem (Int.signed x) (Z.abs (Int.signed y)) = Z.rem (Int.signed x) (Int.signed y)).
    { exact (rem_op_abs false (Int.signed x) (Int.signed y) Hy). }
    rewrite Hreq in Hb.
    change Int.min_signed with (-2147483648) in *.
    change Int.max_signed with 2147483647 in *.
    destruct (Z.eq_dec (Int.signed y) (-2147483648)) as [Hymin | Hynmin].
    - rewrite Hymin.
      destruct (Z.eq_dec (Int.signed x) (-2147483648)) as [Hxmin | Hxnmin].
      + rewrite Hxmin, Z.rem_same by lia. lia.
      + assert (Hrem : Z.rem (Int.signed x) (-2147483648) = Int.signed x).
        { apply Z.rem_small_iff; lia. }
        rewrite Hrem. lia.
    - lia. }
  rewrite Int.signed_repr by exact Hrng.
  exact (scale_rem_sound false (Int.signed y) t Hwf Hy (Int.signed x) Hx).
Qed.

Theorem compcert_int_scale_rem_unsigned_sound : forall t (x y : Int.int),
  wf t ->
  gamma t (Int.unsigned x) ->
  Int.unsigned y <> 0 ->
  gamma (scale_rem false (Int.unsigned y) t) (Int.unsigned (Int.modu x y)) /\
  gamma (scale_rem true (Int.unsigned y) t) (Int.unsigned (Int.modu x y)).
Proof.
  intros t x y Hwf Hx Hy.
  unfold Int.modu.
  pose proof (Int.unsigned_range x) as Hxr.
  pose proof (Int.unsigned_range y) as Hyr.
  pose proof (Z.mod_pos_bound (Int.unsigned x) (Int.unsigned y) ltac:(lia)) as Hmb.
  rewrite Int.unsigned_repr by (unfold Int.max_unsigned; lia).
  split.
  - rewrite <- Z.rem_mod_nonneg by lia.
    exact (scale_rem_sound false (Int.unsigned y) t Hwf Hy (Int.unsigned x) Hx).
  - assert (Heq : Z.modulo (Int.unsigned x) (Int.unsigned y) = erem_eucl (Int.unsigned x) (Int.unsigned y)).
    { unfold erem_eucl. destruct (Z.gtb_spec (Int.unsigned y) 0); [reflexivity | lia]. }
    rewrite Heq.
    exact (scale_rem_sound true (Int.unsigned y) t Hwf Hy (Int.unsigned x) Hx).
Qed.

Theorem compcert_int_reduce_sign_sound : forall t (x : Int.int),
  wf t ->
  gamma t (Int.signed x) ->
  match reduce_sign t (Int.lt x Int.zero) with
  | Bottom => Logic.False
  | Value r => gamma r (Int.signed x)
  end.
Proof.
  intros t x Hwf Hx.
  apply reduce_sign_sound; [exact Hwf | exact Hx |].
  unfold Int.lt. rewrite Int.signed_zero.
  destruct (zlt (Int.signed x) 0); lia.
Qed.

Theorem compcert_int_reduce_bit_unsigned_sound : forall i t (x : Int.int),
  wf t ->
  0 <= i < 32 ->
  gamma t (Int.unsigned x) ->
  match reduce_bit i t (Int.testbit x i) with
  | Bottom => Logic.False
  | Value r => gamma r (Int.unsigned x)
  end.
Proof.
  intros i t x Hwf Hi Hx.
  apply reduce_bit_sound; [exact Hwf | exact Hx |].
  unfold Int.testbit. reflexivity.
Qed.

Theorem compcert_int_reduce_bit_signed_sound : forall i t (x : Int.int),
  wf t ->
  0 <= i < 32 ->
  gamma t (Int.signed x) ->
  match reduce_bit i t (Int.testbit x i) with
  | Bottom => Logic.False
  | Value r => gamma r (Int.signed x)
  end.
Proof.
  intros i t x Hwf Hi Hx.
  apply reduce_bit_sound; [exact Hwf | exact Hx |].
  unfold Int.testbit.
  rewrite Int.bits_signed by (change Int.zwordsize with 32; lia).
  unfold Int.testbit.
  destruct (zlt i Int.zwordsize); [reflexivity | change Int.zwordsize with 32 in *; lia].
Qed.

Theorem compcert_int64_scale_div_rem_reduce_sound : forall t (x y : Int64.int) i,
  wf t ->
  0 <= i < 64 ->
  gamma t (Int64.unsigned x) ->
  Int64.unsigned y <> 0 ->
  gamma (scale_div false (Int64.unsigned y) t) (Int64.unsigned (Int64.divu x y)) /\
  gamma (scale_div true (Int64.unsigned y) t) (Int64.unsigned (Int64.divu x y)) /\
  gamma (scale_rem false (Int64.unsigned y) t) (Int64.unsigned (Int64.modu x y)) /\
  gamma (scale_rem true (Int64.unsigned y) t) (Int64.unsigned (Int64.modu x y)) /\
  (match reduce_bit i t (Int64.testbit x i) with
   | Bottom => Logic.False
   | Value r => gamma r (Int64.unsigned x)
   end).
Proof.
  intros t x y i Hwf Hi Hx Hy.
  pose proof (Int64.unsigned_range x) as Hxr.
  pose proof (Int64.unsigned_range y) as Hyr.
  assert (Hdiv : Int64.unsigned (Int64.divu x y) = Int64.unsigned x / Int64.unsigned y).
  { unfold Int64.divu. apply Int64.unsigned_repr.
    pose proof (Z.div_pos (Int64.unsigned x) (Int64.unsigned y) ltac:(lia) ltac:(lia)).
    pose proof (Z.div_le_upper_bound (Int64.unsigned x) (Int64.unsigned y) Int64.max_unsigned ltac:(lia) ltac:(unfold Int64.max_unsigned; nia)).
    lia. }
  assert (Hmod : Int64.unsigned (Int64.modu x y) = Z.modulo (Int64.unsigned x) (Int64.unsigned y)).
  { unfold Int64.modu. apply Int64.unsigned_repr.
    pose proof (Z.mod_pos_bound (Int64.unsigned x) (Int64.unsigned y) ltac:(lia)).
    unfold Int64.max_unsigned; lia. }
  split; [| split; [| split; [| split]]].
  - rewrite Hdiv, <- Z.quot_div_nonneg by lia.
    exact (scale_div_sound false (Int64.unsigned y) t Hwf Hy (Int64.unsigned x) Hx).
  - rewrite Hdiv, <- ediv_eucl_pos by lia.
    exact (scale_div_sound true (Int64.unsigned y) t Hwf Hy (Int64.unsigned x) Hx).
  - rewrite Hmod, <- Z.rem_mod_nonneg by lia.
    exact (scale_rem_sound false (Int64.unsigned y) t Hwf Hy (Int64.unsigned x) Hx).
  - rewrite Hmod.
    assert (Heq : Z.modulo (Int64.unsigned x) (Int64.unsigned y) = erem_eucl (Int64.unsigned x) (Int64.unsigned y)).
    { unfold erem_eucl. destruct (Z.gtb_spec (Int64.unsigned y) 0); [reflexivity | lia]. }
    rewrite Heq.
    exact (scale_rem_sound true (Int64.unsigned y) t Hwf Hy (Int64.unsigned x) Hx).
  - apply reduce_bit_sound; [exact Hwf | exact Hx | reflexivity].
Qed.

Theorem compcert_int64_reduce_sign_sound : forall t (x : Int64.int),
  wf t ->
  gamma t (Int64.signed x) ->
  match reduce_sign t (Int64.lt x Int64.zero) with
  | Bottom => Logic.False
  | Value r => gamma r (Int64.signed x)
  end.
Proof.
  intros t x Hwf Hx.
  apply reduce_sign_sound; [exact Hwf | exact Hx |].
  unfold Int64.lt. rewrite Int64.signed_zero.
  destruct (zlt (Int64.signed x) 0); lia.
Qed.
