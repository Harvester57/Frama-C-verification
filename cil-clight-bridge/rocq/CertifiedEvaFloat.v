(** * CertifiedEvaFloat: Bounded finite IEEE-754 binary64 (double) and
      binary32 (float) abstract arithmetic, bit-constant decoding, comparison
      refinement, and float <-> integer / float <-> float cast soundness proofs
      proved directly against upstream CompCert 3.18 `Floats` / `Cop` and
      Flocq 4.2.2 `Binary` / `Bits`. *)

From Stdlib Require Import ZArith Reals Lia Lra Bool List.
From Flocq.Core Require Import Raux Defs FLT Generic_fmt Zaux.
From Flocq.IEEE754 Require Import Binary Bits.
From compcert.lib Require Import Integers Floats IEEE754_extra Coqlib.
From compcert.common Require Import Values.
From compcert.cfrontend Require Import Ctypes Cop.
From CilClightBridge Require Import CilBridgeTypes.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Fixed dyadic scale (2^10 = 1024) and exact-format bounds               *)
(* ========================================================================= *)

Definition f_scale_exp : Z := 10.
Definition f_scale : Z := 1024.
Definition f64_fin_max : Z := 4503599627370496. (* 2^52 *)
Definition f32_fin_max : Z := 8388608.          (* 2^23 *)

Definition f_fin_in_range (max_b lo hi : Z) : bool :=
  Z.leb (-max_b) lo && Z.leb lo hi && Z.leb hi max_b.

Definition f_div_floor (num den : Z) : Z :=
  Z.div num den.

Definition f_div_ceil (num den : Z) : Z :=
  Z.div (num + den - 1) den.

(* ========================================================================= *)
(* 2. Pure Z abstract float transfer functions (100% extractable to Zarith)  *)
(* ========================================================================= *)

Definition f_fin_add (max_b l1 h1 l2 h2 : Z) : option (Z * Z) :=
  let lo := l1 + l2 in
  let hi := h1 + h2 in
  if Z.leb l1 h1 && Z.leb l2 h2 && f_fin_in_range max_b lo hi then Some (lo, hi)
  else None.

Definition f_fin_sub (max_b l1 h1 l2 h2 : Z) : option (Z * Z) :=
  let lo := l1 - h2 in
  let hi := h1 - l2 in
  if Z.leb l1 h1 && Z.leb l2 h2 && f_fin_in_range max_b lo hi then Some (lo, hi)
  else None.

Definition f_fin_mul (max_b l1 h1 l2 h2 : Z) : option (Z * Z) :=
  if Z.leb l1 h1 && Z.leb l2 h2 then
    let p1 := l1 * l2 in
    let p2 := l1 * h2 in
    let p3 := h1 * l2 in
    let p4 := h1 * h2 in
    let pmin := Z.min (Z.min p1 p2) (Z.min p3 p4) in
    let pmax := Z.max (Z.max p1 p2) (Z.max p3 p4) in
    let lo := f_div_floor pmin f_scale in
    let hi := f_div_ceil pmax f_scale in
    if f_fin_in_range max_b lo hi then Some (lo, hi) else None
  else None.

Definition f_fin_div (max_b l1 h1 l2 h2 : Z) : option (Z * Z) :=
  if negb (Z.leb l1 h1 && Z.leb l2 h2) then None
  else if Z.ltb 0 l2 then
    let lo := Z.min (f_div_floor (l1 * f_scale) l2) (f_div_floor (l1 * f_scale) h2) in
    let hi := Z.max (f_div_ceil (h1 * f_scale) l2) (f_div_ceil (h1 * f_scale) h2) in
    if f_fin_in_range max_b lo hi then Some (lo, hi) else None
  else if Z.ltb h2 0 then
    let nl2 := -h2 in
    let nh2 := -l2 in
    let nl1 := -h1 in
    let nh1 := -l1 in
    let lo := Z.min (f_div_floor (nl1 * f_scale) nl2) (f_div_floor (nl1 * f_scale) nh2) in
    let hi := Z.max (f_div_ceil (nh1 * f_scale) nl2) (f_div_ceil (nh1 * f_scale) nh2) in
    if f_fin_in_range max_b lo hi then Some (lo, hi) else None
  else None.

Definition f_fin_binop (max_b : Z) (op : bbinop) (l1 h1 l2 h2 : Z) : option (Z * Z) :=
  match op with
  | BAdd => f_fin_add max_b l1 h1 l2 h2
  | BSub => f_fin_sub max_b l1 h1 l2 h2
  | BMul => f_fin_mul max_b l1 h1 l2 h2
  | BDiv => f_fin_div max_b l1 h1 l2 h2
  | _ => None
  end.

Definition f_fin_neg (l h : Z) : option (Z * Z) :=
  if Z.leb l h then Some (-h, -l) else None.

Definition f_fin_to_int_bounds (lo hi dmin dmax : Z) : option (Z * Z) :=
  if Z.leb lo hi && Z.leb (dmin * f_scale) lo && Z.leb hi (dmax * f_scale) then
    let ilo := f_div_floor lo f_scale in
    let ihi := f_div_ceil hi f_scale in
    if Z.leb dmin ilo && Z.leb ilo ihi && Z.leb ihi dmax then Some (ilo, ihi)
    else None
  else None.

Definition int_to_f_fin_bounds (max_b lo hi : Z) : option (Z * Z) :=
  let flo := lo * f_scale in
  let fhi := hi * f_scale in
  if Z.leb lo hi && f_fin_in_range max_b flo fhi then Some (flo, fhi)
  else None.

Definition f_fin_refine_cmp (op : bbinop) (l1 h1 l2 h2 : Z) : option (Z * Z) :=
  if negb (Z.leb l1 h1 && Z.leb l2 h2) then Some (l1, h1)
  else
    match op with
    | BLt | BLe =>
        let h1' := Z.min h1 h2 in
        if Z.leb l1 h1' then Some (l1, h1') else None
    | BGt | BGe =>
        let l1' := Z.max l1 l2 in
        if Z.leb l1' h1 then Some (l1', h1) else None
    | BEq =>
        let l1' := Z.max l1 l2 in
        let h1' := Z.min h1 h2 in
        if Z.leb l1' h1' then Some (l1', h1') else None
    | _ => Some (l1, h1)
    end.

Definition f_bits_decode_scaled (mw ew emin max_b bits_u : Z) : option (Z * Z) :=
  let '(sx, mx, ex) := split_bits mw ew bits_u in
  let max_ex := Z.pow 2 ew - 1 in
  if Z.eqb ex 0 then
    match mx with
    | 0 => Some (0, 0)
    | Zpos _ =>
        if sx then Some (-1, 0) else Some (0, 1)
    | Zneg _ => None
    end
  else if Z.eqb ex max_ex then None
  else
    let sig := mx + Z.pow 2 mw in
    let se := ex + emin - 1 + f_scale_exp in
    if Z.leb 0 se then
      if Z.leb se 40 then
        let v := Z.shiftl sig se in
        if Z.leb v max_b then
          if sx then Some (-v, -v) else Some (v, v)
        else None
      else None
    else
      let sh := -se in
      if Z.leb sh 1200 then
        let q := Z.shiftr sig sh in
        let exact := Z.eqb (Z.shiftl q sh) sig in
        let hi_mag := if exact then q else q + 1 in
        if Z.leb hi_mag max_b then
          if sx then Some (-hi_mag, -q) else Some (q, hi_mag)
        else None
      else None.

Definition f64_bits_to_fin_bounds (bits : Z) : option (Z * Z) :=
  f_bits_decode_scaled 52 11 (-1074) f64_fin_max (Z.modulo bits 18446744073709551616).

Definition f32_bits_to_fin_bounds (bits : Z) : option (Z * Z) :=
  f_bits_decode_scaled 23 8 (-149) f64_fin_max (Z.modulo bits 4294967296).

(* ========================================================================= *)
(* 3. Real-number & Flocq generic_format / rounding helper lemmas            *)
(* ========================================================================= *)

Definition f64_in_bounds (lo hi : Z) (f : float) : Prop :=
  is_finite 53 1024 f = true /\
  (IZR lo / IZR f_scale <= B2R 53 1024 f <= IZR hi / IZR f_scale)%R.

Definition f32_in_bounds (lo hi : Z) (f : float32) : Prop :=
  is_finite 24 128 f = true /\
  (IZR lo / IZR f_scale <= B2R 24 128 f <= IZR hi / IZR f_scale)%R.

Lemma inv_f_scale_eq_bpow :
  (/ IZR f_scale = bpow radix2 (- f_scale_exp))%R.
Proof.
  unfold f_scale, f_scale_exp.
  change (IZR 1024) with (IZR (Zpower radix2 10)).
  rewrite IZR_Zpower by lia.
  rewrite bpow_opp. reflexivity.
Qed.

Lemma scaled_z_eq_F2R : forall k : Z,
  (IZR k / IZR f_scale = F2R (Float radix2 k (- f_scale_exp)))%R.
Proof.
  intro k. unfold F2R, Rdiv. simpl. rewrite inv_f_scale_eq_bpow. reflexivity.
Qed.

Lemma generic_format_scaled_f64 : forall k : Z,
  - f64_fin_max <= k <= f64_fin_max ->
  generic_format radix2 (FLT_exp (-1074) 53) (IZR k / IZR f_scale).
Proof.
  intros k Hk. rewrite scaled_z_eq_F2R.
  apply generic_format_FLT.
  apply FLT_spec with (f := Float radix2 k (- f_scale_exp));
    simpl; unfold f64_fin_max, f_scale_exp in *; try reflexivity;
    try (change (Zpower radix2 53) with 9007199254740992); lia.
Qed.

Lemma generic_format_scaled_f32 : forall k : Z,
  - f32_fin_max <= k <= f32_fin_max ->
  generic_format radix2 (FLT_exp (-149) 24) (IZR k / IZR f_scale).
Proof.
  intros k Hk. rewrite scaled_z_eq_F2R.
  apply generic_format_FLT.
  apply FLT_spec with (f := Float radix2 k (- f_scale_exp));
    simpl; unfold f32_fin_max, f_scale_exp in *; try reflexivity;
    try (change (Zpower radix2 24) with 16777216); lia.
Qed.

Lemma fexp_f64_eq : SpecFloat.fexp 53 1024 = FLT_exp (-1074) 53.
Proof. reflexivity. Qed.

Lemma fexp_f32_eq : SpecFloat.fexp 24 128 = FLT_exp (-149) 24.
Proof. reflexivity. Qed.

Lemma round_scaled_f64_bounds : forall m lo hi (r : R),
  - f64_fin_max <= lo -> lo <= hi -> hi <= f64_fin_max ->
  (IZR lo / IZR f_scale <= r <= IZR hi / IZR f_scale)%R ->
  (IZR lo / IZR f_scale <=
   round radix2 (SpecFloat.fexp 53 1024) (BinarySingleNaN.round_mode m) r <=
   IZR hi / IZR f_scale)%R /\
  Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 53 1024) (BinarySingleNaN.round_mode m) r))
           (bpow radix2 1024) = true.
Proof.
  intros m lo hi r Hlo Hlh Hhi [Hr1 Hr2].
  rewrite fexp_f64_eq.
  assert (Hval : Valid_exp (FLT_exp (-1074) 53)) by (apply FLT_exp_valid; exact eq_refl).
  assert (Hrnd : Valid_rnd (BinarySingleNaN.round_mode m))
    by (destruct m; simpl; typeclasses eauto).
  assert (Hglo : generic_format radix2 (FLT_exp (-1074) 53) (IZR lo / IZR f_scale))
    by (apply generic_format_scaled_f64; lia).
  assert (Hghi : generic_format radix2 (FLT_exp (-1074) 53) (IZR hi / IZR f_scale))
    by (apply generic_format_scaled_f64; lia).
  pose proof (round_le radix2 (FLT_exp (-1074) 53) (BinarySingleNaN.round_mode m) _ _ Hr1) as H1.
  pose proof (round_le radix2 (FLT_exp (-1074) 53) (BinarySingleNaN.round_mode m) _ _ Hr2) as H2.
  rewrite (round_generic _ _ _ _ Hglo) in H1.
  rewrite (round_generic _ _ _ _ Hghi) in H2.
  split; [split; assumption |].
  apply Rlt_bool_true.
  assert (Hmax_lt : (IZR f64_fin_max / IZR f_scale < bpow radix2 1024)%R).
  { unfold f64_fin_max, f_scale.
    replace (IZR 4503599627370496 / IZR 1024)%R with (bpow radix2 42)%R.
    - apply bpow_lt. lia.
    - change (IZR 4503599627370496) with (IZR (Zpower radix2 52)).
      change (IZR 1024) with (IZR (Zpower radix2 10)).
      rewrite !IZR_Zpower by lia.
      unfold Rdiv. rewrite <- bpow_opp, <- bpow_plus. reflexivity. }
  assert (Hlo_r : (- (IZR f64_fin_max / IZR f_scale) <= IZR lo / IZR f_scale)%R).
  { unfold Rdiv. rewrite Ropp_mult_distr_l, <- opp_IZR.
    apply Rmult_le_compat_r; [unfold f_scale; lra | apply IZR_le; lia]. }
  assert (Hhi_r : (IZR hi / IZR f_scale <= IZR f64_fin_max / IZR f_scale)%R).
  { apply Rmult_le_compat_r; [unfold f_scale; lra | apply IZR_le; lia]. }
  apply Rabs_def1; lra.
Qed.

Lemma round_scaled_f32_bounds : forall m lo hi (r : R),
  - f32_fin_max <= lo -> lo <= hi -> hi <= f32_fin_max ->
  (IZR lo / IZR f_scale <= r <= IZR hi / IZR f_scale)%R ->
  (IZR lo / IZR f_scale <=
   round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode m) r <=
   IZR hi / IZR f_scale)%R /\
  Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode m) r))
           (bpow radix2 128) = true.
Proof.
  intros m lo hi r Hlo Hlh Hhi [Hr1 Hr2].
  rewrite fexp_f32_eq.
  assert (Hval : Valid_exp (FLT_exp (-149) 24)) by (apply FLT_exp_valid; exact eq_refl).
  assert (Hrnd : Valid_rnd (BinarySingleNaN.round_mode m))
    by (destruct m; simpl; typeclasses eauto).
  assert (Hglo : generic_format radix2 (FLT_exp (-149) 24) (IZR lo / IZR f_scale))
    by (apply generic_format_scaled_f32; lia).
  assert (Hghi : generic_format radix2 (FLT_exp (-149) 24) (IZR hi / IZR f_scale))
    by (apply generic_format_scaled_f32; lia).
  pose proof (round_le radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode m) _ _ Hr1) as H1.
  pose proof (round_le radix2 (FLT_exp (-149) 24) (BinarySingleNaN.round_mode m) _ _ Hr2) as H2.
  rewrite (round_generic _ _ _ _ Hglo) in H1.
  rewrite (round_generic _ _ _ _ Hghi) in H2.
  split; [split; assumption |].
  apply Rlt_bool_true.
  assert (Hmax_lt : (IZR f32_fin_max / IZR f_scale < bpow radix2 128)%R).
  { unfold f32_fin_max, f_scale.
    replace (IZR 8388608 / IZR 1024)%R with (bpow radix2 13)%R.
    - apply bpow_lt. lia.
    - change (IZR 8388608) with (IZR (Zpower radix2 23)).
      change (IZR 1024) with (IZR (Zpower radix2 10)).
      rewrite !IZR_Zpower by lia.
      unfold Rdiv. rewrite <- bpow_opp, <- bpow_plus. reflexivity. }
  assert (Hlo_r : (- (IZR f32_fin_max / IZR f_scale) <= IZR lo / IZR f_scale)%R).
  { unfold Rdiv. rewrite Ropp_mult_distr_l, <- opp_IZR.
    apply Rmult_le_compat_r; [unfold f_scale; lra | apply IZR_le; lia]. }
  assert (Hhi_r : (IZR hi / IZR f_scale <= IZR f32_fin_max / IZR f_scale)%R).
  { apply Rmult_le_compat_r; [unfold f_scale; lra | apply IZR_le; lia]. }
  apply Rabs_def1; lra.
Qed.

(* ========================================================================= *)
(* 4. Real interval arithmetic bounds for +, -, *, /                         *)
(* ========================================================================= *)

Lemma f_div_floor_le : forall n d, 0 < d -> (IZR (f_div_floor n d) * IZR d <= IZR n)%R.
Proof.
  intros n d Hd. unfold f_div_floor.
  rewrite <- mult_IZR. apply IZR_le.
  pose proof (Z.div_mod n d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound n d Hd) as [Hm1 _]. lia.
Qed.

Lemma f_div_ceil_ge : forall n d, 0 < d -> (IZR n <= IZR (f_div_ceil n d) * IZR d)%R.
Proof.
  intros n d Hd. unfold f_div_ceil.
  rewrite <- mult_IZR. apply IZR_le.
  pose proof (Z.div_mod (n + d - 1) d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (n + d - 1) d Hd) as [_ Hm2]. lia.
Qed.

Lemma r_mul_interval_bounds : forall (x y : R) l1 h1 l2 h2,
  (IZR l1 / IZR f_scale <= x <= IZR h1 / IZR f_scale)%R ->
  (IZR l2 / IZR f_scale <= y <= IZR h2 / IZR f_scale)%R ->
  let pmin := Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2)) in
  let pmax := Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2)) in
  (IZR (f_div_floor pmin f_scale) / IZR f_scale <= x * y <=
   IZR (f_div_ceil pmax f_scale) / IZR f_scale)%R.
Proof.
  intros x y l1 h1 l2 h2 [Hx1 Hx2] [Hy1 Hy2] pmin pmax.
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  assert (Hinv : (0 < / IZR f_scale)%R) by (apply Rinv_0_lt_compat; exact Hs).
  set (x' := (x * IZR f_scale)%R).
  set (y' := (y * IZR f_scale)%R).
  assert (Hx' : (IZR l1 <= x' <= IZR h1)%R)
    by (unfold x'; split; apply (Rmult_le_reg_r (/ IZR f_scale)); [exact Hinv | field_simplify; lra | exact Hinv | field_simplify; lra]).
  assert (Hy' : (IZR l2 <= y' <= IZR h2)%R)
    by (unfold y'; split; apply (Rmult_le_reg_r (/ IZR f_scale)); [exact Hinv | field_simplify; lra | exact Hinv | field_simplify; lra]).
  assert (Hxy : (IZR pmin <= x' * y' <= IZR pmax)%R).
  { assert (H1 : (Rmin (IZR (l1 * l2)) (IZR (l1 * h2)) <= IZR l1 * y' <= Rmax (IZR (l1 * l2)) (IZR (l1 * h2)))%R).
    { rewrite !mult_IZR. destruct (Rle_lt_dec 0 (IZR l1)); split; unfold Rmin, Rmax; destruct Rle_dec; nra. }
    assert (H2 : (Rmin (IZR (h1 * l2)) (IZR (h1 * h2)) <= IZR h1 * y' <= Rmax (IZR (h1 * l2)) (IZR (h1 * h2)))%R).
    { rewrite !mult_IZR. destruct (Rle_lt_dec 0 (IZR h1)); split; unfold Rmin, Rmax; destruct Rle_dec; nra. }
    assert (H3 : (Rmin (IZR l1 * y') (IZR h1 * y') <= x' * y' <= Rmax (IZR l1 * y') (IZR h1 * y'))%R).
    { destruct (Rle_lt_dec 0 y'); split; unfold Rmin, Rmax; destruct Rle_dec; nra. }
    assert (Hp1 : (IZR pmin <= IZR (l1 * l2) /\ IZR pmin <= IZR (l1 * h2) /\
                   IZR pmin <= IZR (h1 * l2) /\ IZR pmin <= IZR (h1 * h2))%R)
      by (repeat split; apply IZR_le; unfold pmin; lia).
    assert (Hp2 : (IZR (l1 * l2) <= IZR pmax /\ IZR (l1 * h2) <= IZR pmax /\
                   IZR (h1 * l2) <= IZR pmax /\ IZR (h1 * h2) <= IZR pmax)%R)
      by (repeat split; apply IZR_le; unfold pmax; lia).
    unfold Rmin, Rmax in *; repeat destruct Rle_dec; lra. }
  pose proof (f_div_floor_le pmin f_scale ltac:(unfold f_scale; lia)) as Hfl.
  pose proof (f_div_ceil_ge pmax f_scale ltac:(unfold f_scale; lia)) as Hcl.
  assert (Heq : (x * y = (x' * y') / (IZR f_scale * IZR f_scale))%R) by (unfold x', y'; field; lra).
  rewrite Heq.
  split.
  - apply (Rmult_le_reg_r (IZR f_scale * IZR f_scale)); [nra |].
    replace (IZR (f_div_floor pmin f_scale) / IZR f_scale * (IZR f_scale * IZR f_scale))%R
      with (IZR (f_div_floor pmin f_scale) * IZR f_scale)%R by (field; lra).
    replace ((x' * y') / (IZR f_scale * IZR f_scale) * (IZR f_scale * IZR f_scale))%R
      with (x' * y')%R by (field; lra). lra.
  - apply (Rmult_le_reg_r (IZR f_scale * IZR f_scale)); [nra |].
    replace (IZR (f_div_ceil pmax f_scale) / IZR f_scale * (IZR f_scale * IZR f_scale))%R
      with (IZR (f_div_ceil pmax f_scale) * IZR f_scale)%R by (field; lra).
    replace ((x' * y') / (IZR f_scale * IZR f_scale) * (IZR f_scale * IZR f_scale))%R
      with (x' * y')%R by (field; lra). lra.
Qed.

Lemma r_div_pos_interval_bounds : forall (x y : R) l1 h1 l2 h2,
  0 < l2 -> l2 <= h2 ->
  (IZR l1 / IZR f_scale <= x <= IZR h1 / IZR f_scale)%R ->
  (IZR l2 / IZR f_scale <= y <= IZR h2 / IZR f_scale)%R ->
  y <> 0%R /\
  let lo := Z.min (f_div_floor (l1 * f_scale) l2) (f_div_floor (l1 * f_scale) h2) in
  let hi := Z.max (f_div_ceil (h1 * f_scale) l2) (f_div_ceil (h1 * f_scale) h2) in
  (IZR lo / IZR f_scale <= x / y <= IZR hi / IZR f_scale)%R.
Proof.
  intros x y l1 h1 l2 h2 Hl2pos Hl2h2 [Hx1 Hx2] [Hy1 Hy2].
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  assert (Hl2r : (0 < IZR l2)%R) by (apply IZR_lt; exact Hl2pos).
  assert (Hh2r : (0 < IZR h2)%R) by (apply IZR_lt; lia).
  assert (Hypos : (0 < y)%R).
  { apply Rlt_le_trans with (r2 := (IZR l2 / IZR f_scale)%R); [apply Rdiv_lt_0_compat; assumption | exact Hy1]. }
  split; [lra |].
  simpl.
  set (lo := Z.min (f_div_floor (l1 * f_scale) l2) (f_div_floor (l1 * f_scale) h2)).
  set (hi := Z.max (f_div_ceil (h1 * f_scale) l2) (f_div_ceil (h1 * f_scale) h2)).
  assert (Hy_scaled : (IZR l2 <= y * IZR f_scale <= IZR h2)%R).
  { split; [apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs | field_simplify; lra]
          | apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs | field_simplify; lra]]. }
  split.
  - apply (Rmult_le_reg_r y); [exact Hypos |].
    replace (x / y * y)%R with x by (field; lra).
    apply Rle_trans with (r2 := (IZR l1 / IZR f_scale)%R); [| exact Hx1].
    apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs |].
    replace (IZR l1 / IZR f_scale * IZR f_scale)%R with (IZR l1)%R by (field; lra).
    replace (IZR lo / IZR f_scale * y * IZR f_scale)%R with (IZR lo * y)%R by (field; lra).
    apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs |].
    replace (IZR lo * y * IZR f_scale)%R with (IZR lo * (y * IZR f_scale))%R by ring.
    pose proof (f_div_floor_le (l1 * f_scale) l2 ltac:(lia)) as Hfl1.
    pose proof (f_div_floor_le (l1 * f_scale) h2 ltac:(lia)) as Hfl2.
    rewrite mult_IZR in Hfl1, Hfl2.
    assert (Hlo1 : (IZR lo <= IZR (f_div_floor (l1 * f_scale) l2))%R) by (apply IZR_le; unfold lo; lia).
    assert (Hlo2 : (IZR lo <= IZR (f_div_floor (l1 * f_scale) h2))%R) by (apply IZR_le; unfold lo; lia).
    destruct (Rle_lt_dec 0 (IZR lo)); nra.
  - apply (Rmult_le_reg_r y); [exact Hypos |].
    replace (x / y * y)%R with x by (field; lra).
    apply Rle_trans with (r2 := (IZR h1 / IZR f_scale)%R); [exact Hx2 |].
    apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs |].
    replace (IZR h1 / IZR f_scale * IZR f_scale)%R with (IZR h1)%R by (field; lra).
    replace (IZR hi / IZR f_scale * y * IZR f_scale)%R with (IZR hi * y)%R by (field; lra).
    apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs |].
    replace (IZR hi * y * IZR f_scale)%R with (IZR hi * (y * IZR f_scale))%R by ring.
    pose proof (f_div_ceil_ge (h1 * f_scale) l2 ltac:(lia)) as Hcl1.
    pose proof (f_div_ceil_ge (h1 * f_scale) h2 ltac:(lia)) as Hcl2.
    rewrite mult_IZR in Hcl1, Hcl2.
    assert (Hhi1 : (IZR (f_div_ceil (h1 * f_scale) l2) <= IZR hi)%R) by (apply IZR_le; unfold hi; lia).
    assert (Hhi2 : (IZR (f_div_ceil (h1 * f_scale) h2) <= IZR hi)%R) by (apply IZR_le; unfold hi; lia).
    destruct (Rle_lt_dec 0 (IZR hi)); nra.
Qed.

Lemma r_div_neg_interval_bounds : forall (x y : R) l1 h1 l2 h2,
  h2 < 0 -> l2 <= h2 ->
  (IZR l1 / IZR f_scale <= x <= IZR h1 / IZR f_scale)%R ->
  (IZR l2 / IZR f_scale <= y <= IZR h2 / IZR f_scale)%R ->
  y <> 0%R /\
  let lo := Z.min (f_div_floor ((-h1) * f_scale) (-h2)) (f_div_floor ((-h1) * f_scale) (-l2)) in
  let hi := Z.max (f_div_ceil ((-l1) * f_scale) (-h2)) (f_div_ceil ((-l1) * f_scale) (-l2)) in
  (IZR lo / IZR f_scale <= x / y <= IZR hi / IZR f_scale)%R.
Proof.
  intros x y l1 h1 l2 h2 Hh2neg Hl2h2 [Hx1 Hx2] [Hy1 Hy2].
  assert (Hx' : (IZR (-h1) / IZR f_scale <= -x <= IZR (-l1) / IZR f_scale)%R).
  { rewrite !opp_IZR. unfold Rdiv in *. lra. }
  assert (Hy' : (IZR (-h2) / IZR f_scale <= -y <= IZR (-l2) / IZR f_scale)%R).
  { rewrite !opp_IZR. unfold Rdiv in *. lra. }
  pose proof (r_div_pos_interval_bounds (-x) (-y) (-h1) (-l1) (-h2) (-l2) ltac:(lia) ltac:(lia) Hx' Hy') as [Hny Hbd].
  split; [lra |].
  replace (x / y)%R with ((-x) / (-y))%R by (field; lra). exact Hbd.
Qed.

(* ========================================================================= *)
(* 5. Direct CompCert Float / Float32 arithmetic, neg, and cmp soundness     *)
(* ========================================================================= *)

Local Transparent
  Float.add Float.sub Float.mul Float.div Float.neg
  Float.to_int Float.to_intu Float.to_long Float.to_longu
  Float.of_int Float.of_intu Float.of_long Float.of_longu
  Float.of_single Float.to_single Float.of_bits Float.cmp Float.compare
  Float32.add Float32.sub Float32.mul Float32.div Float32.neg
  Float32.to_int Float32.to_intu Float32.to_long Float32.to_longu
  Float32.of_int Float32.of_intu Float32.of_long Float32.of_longu
  Float32.of_bits Float32.cmp Float32.compare.

Theorem f64_fin_binop_sound : forall op l1 h1 l2 h2 lo hi f1 f2,
  f_fin_binop f64_fin_max op l1 h1 l2 h2 = Some (lo, hi) ->
  f64_in_bounds l1 h1 f1 ->
  f64_in_bounds l2 h2 f2 ->
  match op with
  | BAdd => f64_in_bounds lo hi (Float.add f1 f2)
  | BSub => f64_in_bounds lo hi (Float.sub f1 f2)
  | BMul => f64_in_bounds lo hi (Float.mul f1 f2)
  | BDiv => f64_in_bounds lo hi (Float.div f1 f2)
  | _ => False
  end.
Proof.
  intros op l1 h1 l2 h2 lo hi f1 f2 Hres [Hf1 Hb1] [Hf2 Hb2].
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  destruct op; simpl in Hres; try discriminate.
  - (* BAdd *)
    unfold f_fin_add, f_fin_in_range in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2 &&
              (Z.leb (- f64_fin_max) (l1 + l2) && Z.leb (l1 + l2) (h1 + h2) && Z.leb (h1 + h2) f64_fin_max)) eqn:Ec; [|discriminate].
    injection Hres as <- <-.
    repeat rewrite andb_true_iff in Ec. destruct Ec as [[_ _] [[Hmin Hlh] Hmax]].
    apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
    assert (Hr : (IZR (l1 + l2) / IZR f_scale <= B2R 53 1024 f1 + B2R 53 1024 f2 <= IZR (h1 + h2) / IZR f_scale)%R)
      by (rewrite !plus_IZR; lra).
    destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
    unfold Float.add, f64_in_bounds.
    match goal with |- context [Bplus 53 1024 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
      pose proof (Bplus_correct 53 1024 p q fn BinarySingleNaN.mode_NE f1 f2 Hf1 Hf2) as Hcor end.
    rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
    split; [exact Hfin | rewrite Hb2r; exact Hrb].
  - (* BSub *)
    unfold f_fin_sub, f_fin_in_range in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2 &&
              (Z.leb (- f64_fin_max) (l1 - h2) && Z.leb (l1 - h2) (h1 - l2) && Z.leb (h1 - l2) f64_fin_max)) eqn:Ec; [|discriminate].
    injection Hres as <- <-.
    repeat rewrite andb_true_iff in Ec. destruct Ec as [[_ _] [[Hmin Hlh] Hmax]].
    apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
    assert (Hr : (IZR (l1 - h2) / IZR f_scale <= B2R 53 1024 f1 - B2R 53 1024 f2 <= IZR (h1 - l2) / IZR f_scale)%R)
      by (rewrite !minus_IZR; lra).
    destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
    unfold Float.sub, f64_in_bounds.
    match goal with |- context [Bminus 53 1024 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
      pose proof (Bminus_correct 53 1024 p q fn BinarySingleNaN.mode_NE f1 f2 Hf1 Hf2) as Hcor end.
    rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
    split; [exact Hfin | rewrite Hb2r; exact Hrb].
  - (* BMul *)
    unfold f_fin_mul, f_fin_in_range in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2) eqn:Eord; [|discriminate].
    set (pmin := Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2))) in *.
    set (pmax := Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2))) in *.
    destruct (Z.leb (- f64_fin_max) (f_div_floor pmin f_scale) &&
              Z.leb (f_div_floor pmin f_scale) (f_div_ceil pmax f_scale) &&
              Z.leb (f_div_ceil pmax f_scale) f64_fin_max) eqn:Ec; [|discriminate].
    injection Hres as <- <-.
    repeat rewrite andb_true_iff in Ec. destruct Ec as [[Hmin Hlh] Hmax].
    apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
    pose proof (r_mul_interval_bounds _ _ l1 h1 l2 h2 Hb1 Hb2) as Hr.
    fold pmin pmax in Hr.
    destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
    unfold Float.mul, f64_in_bounds.
    match goal with |- context [Bmult 53 1024 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
      pose proof (Bmult_correct 53 1024 p q fn BinarySingleNaN.mode_NE f1 f2) as Hcor end.
    rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
    rewrite Hf1, Hf2 in Hfin.
    split; [exact Hfin | rewrite Hb2r; exact Hrb].
  - (* BDiv *)
    unfold f_fin_div, f_fin_in_range in Hres. cbv zeta in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2) eqn:Eord; [|discriminate].
    cbv [negb] in Hres. apply andb_true_iff in Eord. destruct Eord as [H12 H22].
    apply Z.leb_le in H12; apply Z.leb_le in H22.
    destruct (Z.ltb 0 l2) eqn:Epos.
    + apply Z.ltb_lt in Epos.
      set (lo0 := Z.min (f_div_floor (l1 * f_scale) l2) (f_div_floor (l1 * f_scale) h2)) in *.
      set (hi0 := Z.max (f_div_ceil (h1 * f_scale) l2) (f_div_ceil (h1 * f_scale) h2)) in *.
      destruct (Z.leb (- f64_fin_max) lo0 && Z.leb lo0 hi0 && Z.leb hi0 f64_fin_max) eqn:Ec; [|discriminate].
      injection Hres as <- <-.
      repeat rewrite andb_true_iff in Ec. destruct Ec as [[Hmin Hlh] Hmax].
      apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
      destruct (r_div_pos_interval_bounds _ _ l1 h1 l2 h2 Epos H22 Hb1 Hb2) as [Hnz Hr].
      fold lo0 hi0 in Hr.
      destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
      unfold Float.div, f64_in_bounds.
      match goal with |- context [Bdiv 53 1024 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
        pose proof (Bdiv_correct 53 1024 p q fn BinarySingleNaN.mode_NE f1 f2 Hnz) as Hcor end.
      rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
      rewrite Hf1 in Hfin.
      split; [exact Hfin | rewrite Hb2r; exact Hrb].
    + destruct (Z.ltb h2 0) eqn:Eneg; [|discriminate].
      apply Z.ltb_lt in Eneg.
      set (lo0 := Z.min (f_div_floor ((-h1) * f_scale) (-h2)) (f_div_floor ((-h1) * f_scale) (-l2))) in *.
      set (hi0 := Z.max (f_div_ceil ((-l1) * f_scale) (-h2)) (f_div_ceil ((-l1) * f_scale) (-l2))) in *.
      destruct (Z.leb (- f64_fin_max) lo0 && Z.leb lo0 hi0 && Z.leb hi0 f64_fin_max) eqn:Ec; [|discriminate].
      injection Hres as <- <-.
      repeat rewrite andb_true_iff in Ec. destruct Ec as [[Hmin Hlh] Hmax].
      apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
      destruct (r_div_neg_interval_bounds _ _ l1 h1 l2 h2 Eneg H22 Hb1 Hb2) as [Hnz Hr].
      fold lo0 hi0 in Hr.
      destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
      unfold Float.div, f64_in_bounds.
      match goal with |- context [Bdiv 53 1024 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
        pose proof (Bdiv_correct 53 1024 p q fn BinarySingleNaN.mode_NE f1 f2 Hnz) as Hcor end.
      rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
      rewrite Hf1 in Hfin.
      split; [exact Hfin | rewrite Hb2r; exact Hrb].
Qed.

Theorem f32_fin_binop_sound : forall op l1 h1 l2 h2 lo hi f1 f2,
  f_fin_binop f32_fin_max op l1 h1 l2 h2 = Some (lo, hi) ->
  f32_in_bounds l1 h1 f1 ->
  f32_in_bounds l2 h2 f2 ->
  match op with
  | BAdd => f32_in_bounds lo hi (Float32.add f1 f2)
  | BSub => f32_in_bounds lo hi (Float32.sub f1 f2)
  | BMul => f32_in_bounds lo hi (Float32.mul f1 f2)
  | BDiv => f32_in_bounds lo hi (Float32.div f1 f2)
  | _ => False
  end.
Proof.
  intros op l1 h1 l2 h2 lo hi f1 f2 Hres [Hf1 Hb1] [Hf2 Hb2].
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  destruct op; simpl in Hres; try discriminate.
  - (* BAdd *)
    unfold f_fin_add, f_fin_in_range in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2 &&
              (Z.leb (- f32_fin_max) (l1 + l2) && Z.leb (l1 + l2) (h1 + h2) && Z.leb (h1 + h2) f32_fin_max)) eqn:Ec; [|discriminate].
    injection Hres as <- <-.
    repeat rewrite andb_true_iff in Ec. destruct Ec as [[_ _] [[Hmin Hlh] Hmax]].
    apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
    assert (Hr : (IZR (l1 + l2) / IZR f_scale <= B2R 24 128 f1 + B2R 24 128 f2 <= IZR (h1 + h2) / IZR f_scale)%R)
      by (rewrite !plus_IZR; lra).
    destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
    unfold Float32.add, f32_in_bounds.
    match goal with |- context [Bplus 24 128 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
      pose proof (Bplus_correct 24 128 p q fn BinarySingleNaN.mode_NE f1 f2 Hf1 Hf2) as Hcor end.
    rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
    split; [exact Hfin | rewrite Hb2r; exact Hrb].
  - (* BSub *)
    unfold f_fin_sub, f_fin_in_range in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2 &&
              (Z.leb (- f32_fin_max) (l1 - h2) && Z.leb (l1 - h2) (h1 - l2) && Z.leb (h1 - l2) f32_fin_max)) eqn:Ec; [|discriminate].
    injection Hres as <- <-.
    repeat rewrite andb_true_iff in Ec. destruct Ec as [[_ _] [[Hmin Hlh] Hmax]].
    apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
    assert (Hr : (IZR (l1 - h2) / IZR f_scale <= B2R 24 128 f1 - B2R 24 128 f2 <= IZR (h1 - l2) / IZR f_scale)%R)
      by (rewrite !minus_IZR; lra).
    destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
    unfold Float32.sub, f32_in_bounds.
    match goal with |- context [Bminus 24 128 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
      pose proof (Bminus_correct 24 128 p q fn BinarySingleNaN.mode_NE f1 f2 Hf1 Hf2) as Hcor end.
    rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
    split; [exact Hfin | rewrite Hb2r; exact Hrb].
  - (* BMul *)
    unfold f_fin_mul, f_fin_in_range in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2) eqn:Eord; [|discriminate].
    set (pmin := Z.min (Z.min (l1 * l2) (l1 * h2)) (Z.min (h1 * l2) (h1 * h2))) in *.
    set (pmax := Z.max (Z.max (l1 * l2) (l1 * h2)) (Z.max (h1 * l2) (h1 * h2))) in *.
    destruct (Z.leb (- f32_fin_max) (f_div_floor pmin f_scale) &&
              Z.leb (f_div_floor pmin f_scale) (f_div_ceil pmax f_scale) &&
              Z.leb (f_div_ceil pmax f_scale) f32_fin_max) eqn:Ec; [|discriminate].
    injection Hres as <- <-.
    repeat rewrite andb_true_iff in Ec. destruct Ec as [[Hmin Hlh] Hmax].
    apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
    pose proof (r_mul_interval_bounds _ _ l1 h1 l2 h2 Hb1 Hb2) as Hr.
    fold pmin pmax in Hr.
    destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
    unfold Float32.mul, f32_in_bounds.
    match goal with |- context [Bmult 24 128 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
      pose proof (Bmult_correct 24 128 p q fn BinarySingleNaN.mode_NE f1 f2) as Hcor end.
    rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
    rewrite Hf1, Hf2 in Hfin.
    split; [exact Hfin | rewrite Hb2r; exact Hrb].
  - (* BDiv *)
    unfold f_fin_div, f_fin_in_range in Hres. cbv zeta in Hres.
    destruct (Z.leb l1 h1 && Z.leb l2 h2) eqn:Eord; [|discriminate].
    cbv [negb] in Hres. apply andb_true_iff in Eord. destruct Eord as [H12 H22].
    apply Z.leb_le in H12; apply Z.leb_le in H22.
    destruct (Z.ltb 0 l2) eqn:Epos.
    + apply Z.ltb_lt in Epos.
      set (lo0 := Z.min (f_div_floor (l1 * f_scale) l2) (f_div_floor (l1 * f_scale) h2)) in *.
      set (hi0 := Z.max (f_div_ceil (h1 * f_scale) l2) (f_div_ceil (h1 * f_scale) h2)) in *.
      destruct (Z.leb (- f32_fin_max) lo0 && Z.leb lo0 hi0 && Z.leb hi0 f32_fin_max) eqn:Ec; [|discriminate].
      injection Hres as <- <-.
      repeat rewrite andb_true_iff in Ec. destruct Ec as [[Hmin Hlh] Hmax].
      apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
      destruct (r_div_pos_interval_bounds _ _ l1 h1 l2 h2 Epos H22 Hb1 Hb2) as [Hnz Hr].
      fold lo0 hi0 in Hr.
      destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
      unfold Float32.div, f32_in_bounds.
      match goal with |- context [Bdiv 24 128 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
        pose proof (Bdiv_correct 24 128 p q fn BinarySingleNaN.mode_NE f1 f2 Hnz) as Hcor end.
      rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
      rewrite Hf1 in Hfin.
      split; [exact Hfin | rewrite Hb2r; exact Hrb].
    + destruct (Z.ltb h2 0) eqn:Eneg; [|discriminate].
      apply Z.ltb_lt in Eneg.
      set (lo0 := Z.min (f_div_floor ((-h1) * f_scale) (-h2)) (f_div_floor ((-h1) * f_scale) (-l2))) in *.
      set (hi0 := Z.max (f_div_ceil ((-l1) * f_scale) (-h2)) (f_div_ceil ((-l1) * f_scale) (-l2))) in *.
      destruct (Z.leb (- f32_fin_max) lo0 && Z.leb lo0 hi0 && Z.leb hi0 f32_fin_max) eqn:Ec; [|discriminate].
      injection Hres as <- <-.
      repeat rewrite andb_true_iff in Ec. destruct Ec as [[Hmin Hlh] Hmax].
      apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
      destruct (r_div_neg_interval_bounds _ _ l1 h1 l2 h2 Eneg H22 Hb1 Hb2) as [Hnz Hr].
      fold lo0 hi0 in Hr.
      destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
      unfold Float32.div, f32_in_bounds.
      match goal with |- context [Bdiv 24 128 ?p ?q ?fn BinarySingleNaN.mode_NE f1 f2] =>
        pose proof (Bdiv_correct 24 128 p q fn BinarySingleNaN.mode_NE f1 f2 Hnz) as Hcor end.
      rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
      rewrite Hf1 in Hfin.
      split; [exact Hfin | rewrite Hb2r; exact Hrb].
Qed.

Lemma f64_fin_neg_sound : forall lo hi f,
  f64_in_bounds lo hi f ->
  f64_in_bounds (-hi) (-lo) (Float.neg f).
Proof.
  intros lo hi f [Hfin [H1 H2]].
  unfold f64_in_bounds, Float.neg.
  rewrite is_finite_Bopp, B2R_Bopp.
  split; [exact Hfin |].
  rewrite !opp_IZR. unfold Rdiv in *. lra.
Qed.

Lemma f32_fin_neg_sound : forall lo hi f,
  f32_in_bounds lo hi f ->
  f32_in_bounds (-hi) (-lo) (Float32.neg f).
Proof.
  intros lo hi f [Hfin [H1 H2]].
  unfold f32_in_bounds, Float32.neg.
  rewrite is_finite_Bopp, B2R_Bopp.
  split; [exact Hfin |].
  rewrite !opp_IZR. unfold Rdiv in *. lra.
Qed.

(* ========================================================================= *)
(* 6. Direct CompCert Float/Float32 <-> Int/Int64/Float cast soundness       *)
(* ========================================================================= *)

Lemma ztrunc_scaled_bounds : forall (r : R) lo hi,
  (IZR lo / IZR f_scale <= r <= IZR hi / IZR f_scale)%R ->
  f_div_floor lo f_scale <= Ztrunc r <= f_div_ceil hi f_scale.
Proof.
  intros r lo hi [H1 H2].
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  pose proof (f_div_floor_le lo f_scale ltac:(unfold f_scale; lia)) as Hfl.
  pose proof (f_div_ceil_ge hi f_scale ltac:(unfold f_scale; lia)) as Hcl.
  assert (Hr1 : (IZR (f_div_floor lo f_scale) <= r)%R).
  { apply Rle_trans with (r2 := (IZR lo / IZR f_scale)%R); [| exact H1].
    apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs |].
    replace (IZR lo / IZR f_scale * IZR f_scale)%R with (IZR lo)%R by (field; lra). exact Hfl. }
  assert (Hr2 : (r <= IZR (f_div_ceil hi f_scale))%R).
  { apply Rle_trans with (r2 := (IZR hi / IZR f_scale)%R); [exact H2 |].
    apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs |].
    replace (IZR hi / IZR f_scale * IZR f_scale)%R with (IZR hi)%R by (field; lra). exact Hcl. }
  unfold Ztrunc. destruct (Rlt_bool r 0) eqn:Er.
  - pose proof (Zceil_lb r) as Hc1.
    pose proof (Zceil_ub r) as Hc2.
    assert (Hlb : (IZR (f_div_floor lo f_scale) <= IZR (Zceil r))%R) by lra.
    apply le_IZR in Hlb.
    assert (Hub : Zceil r <= f_div_ceil hi f_scale).
    { apply Zceil_glb. exact Hr2. }
    lia.
  - pose proof (Zfloor_lb r) as Hf1.
    pose proof (Zfloor_ub r) as Hf2.
    assert (Hub : (IZR (Zfloor r) <= IZR (f_div_ceil hi f_scale))%R) by lra.
    apply le_IZR in Hub.
    assert (Hlb : f_div_floor lo f_scale <= Zfloor r).
    { apply Zfloor_lub. exact Hr1. }
    lia.
Qed.

Lemma zofb_range_fin_sound : forall prec emax (f : binary_float prec emax) lo hi dmin dmax ilo ihi,
  is_finite prec emax f = true ->
  (IZR lo / IZR f_scale <= B2R prec emax f <= IZR hi / IZR f_scale)%R ->
  f_fin_to_int_bounds lo hi dmin dmax = Some (ilo, ihi) ->
  exists z,
    ZofB_range prec emax f dmin dmax = Some z /\ ilo <= z <= ihi /\ dmin <= z <= dmax.
Proof.
  intros prec emax f lo hi dmin dmax ilo ihi Hfin Hb Htb.
  unfold f_fin_to_int_bounds in Htb.
  destruct (Z.leb lo hi && Z.leb (dmin * f_scale) lo && Z.leb hi (dmax * f_scale)) eqn:E1; [|discriminate].
  destruct (Z.leb dmin (f_div_floor lo f_scale) &&
            Z.leb (f_div_floor lo f_scale) (f_div_ceil hi f_scale) &&
            Z.leb (f_div_ceil hi f_scale) dmax) eqn:E2; [|discriminate].
  injection Htb as <- <-.
  repeat rewrite andb_true_iff in E2. destruct E2 as [[Hd1 Hord] Hd2].
  apply Z.leb_le in Hd1; apply Z.leb_le in Hord; apply Z.leb_le in Hd2.
  pose proof (ztrunc_scaled_bounds (B2R prec emax f) lo hi Hb) as Htr.
  rewrite ZofB_range_correct.
  rewrite Hfin.
  rewrite (proj2 (Z.leb_le dmin (Ztrunc (B2R prec emax f))) ltac:(lia)).
  rewrite (proj2 (Z.leb_le (Ztrunc (B2R prec emax f)) dmax) ltac:(lia)).
  simpl. exists (Ztrunc (B2R prec emax f)). repeat split; lia.
Qed.

Theorem f64_fin_to_int_sound : forall lo hi ilo ihi f,
  f64_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi Int.min_signed Int.max_signed = Some (ilo, ihi) ->
  exists n, Float.to_int f = Some n /\ ilo <= Int.signed n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 53 1024 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float.to_int. rewrite Hz. simpl.
  exists (Int.repr z). split; [reflexivity | rewrite Int.signed_repr by exact H2; exact H1].
Qed.

Theorem f64_fin_to_intu_sound : forall lo hi ilo ihi f,
  f64_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi 0 Int.max_unsigned = Some (ilo, ihi) ->
  exists n, Float.to_intu f = Some n /\ ilo <= Int.unsigned n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 53 1024 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float.to_intu. rewrite Hz. simpl.
  exists (Int.repr z). split; [reflexivity | rewrite Int.unsigned_repr by exact H2; exact H1].
Qed.

Theorem f64_fin_to_long_sound : forall lo hi ilo ihi f,
  f64_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi Int64.min_signed Int64.max_signed = Some (ilo, ihi) ->
  exists n, Float.to_long f = Some n /\ ilo <= Int64.signed n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 53 1024 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float.to_long. rewrite Hz. simpl.
  exists (Int64.repr z). split; [reflexivity | rewrite Int64.signed_repr by exact H2; exact H1].
Qed.

Theorem f64_fin_to_longu_sound : forall lo hi ilo ihi f,
  f64_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi 0 Int64.max_unsigned = Some (ilo, ihi) ->
  exists n, Float.to_longu f = Some n /\ ilo <= Int64.unsigned n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 53 1024 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float.to_longu. rewrite Hz. simpl.
  exists (Int64.repr z). split; [reflexivity | rewrite Int64.unsigned_repr by exact H2; exact H1].
Qed.

Theorem f32_fin_to_int_sound : forall lo hi ilo ihi f,
  f32_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi Int.min_signed Int.max_signed = Some (ilo, ihi) ->
  exists n, Float32.to_int f = Some n /\ ilo <= Int.signed n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 24 128 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float32.to_int. rewrite Hz. simpl.
  exists (Int.repr z). split; [reflexivity | rewrite Int.signed_repr by exact H2; exact H1].
Qed.

Theorem f32_fin_to_intu_sound : forall lo hi ilo ihi f,
  f32_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi 0 Int.max_unsigned = Some (ilo, ihi) ->
  exists n, Float32.to_intu f = Some n /\ ilo <= Int.unsigned n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 24 128 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float32.to_intu. rewrite Hz. simpl.
  exists (Int.repr z). split; [reflexivity | rewrite Int.unsigned_repr by exact H2; exact H1].
Qed.

Theorem f32_fin_to_long_sound : forall lo hi ilo ihi f,
  f32_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi Int64.min_signed Int64.max_signed = Some (ilo, ihi) ->
  exists n, Float32.to_long f = Some n /\ ilo <= Int64.signed n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 24 128 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float32.to_long. rewrite Hz. simpl.
  exists (Int64.repr z). split; [reflexivity | rewrite Int64.signed_repr by exact H2; exact H1].
Qed.

Theorem f32_fin_to_longu_sound : forall lo hi ilo ihi f,
  f32_in_bounds lo hi f ->
  f_fin_to_int_bounds lo hi 0 Int64.max_unsigned = Some (ilo, ihi) ->
  exists n, Float32.to_longu f = Some n /\ ilo <= Int64.unsigned n <= ihi.
Proof.
  intros lo hi ilo ihi f [Hfin Hb] Htb.
  destruct (zofb_range_fin_sound 24 128 f lo hi _ _ _ _ Hfin Hb Htb) as [z [Hz [H1 H2]]].
  unfold Float32.to_longu. rewrite Hz. simpl.
  exists (Int64.repr z). split; [reflexivity | rewrite Int64.unsigned_repr by exact H2; exact H1].
Qed.

Theorem bofz_f64_fin_sound : forall z lo hi flo fhi,
  lo <= z <= hi ->
  int_to_f_fin_bounds f64_fin_max lo hi = Some (flo, fhi) ->
  f64_in_bounds flo fhi (BofZ 53 1024 eq_refl eq_refl z).
Proof.
  intros z lo hi flo fhi Hz Htb.
  unfold int_to_f_fin_bounds, f_fin_in_range in Htb.
  destruct (Z.leb lo hi &&
            (Z.leb (- f64_fin_max) (lo * f_scale) &&
             Z.leb (lo * f_scale) (hi * f_scale) &&
             Z.leb (hi * f_scale) f64_fin_max)) eqn:Ec; [|discriminate].
  injection Htb as <- <-.
  repeat rewrite andb_true_iff in Ec. destruct Ec as [_ [[Hmin Hlh] Hmax]].
  apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  assert (Hr : (IZR (lo * f_scale) / IZR f_scale <= IZR z <= IZR (hi * f_scale) / IZR f_scale)%R).
  { rewrite !mult_IZR. replace (IZR lo * IZR f_scale / IZR f_scale)%R with (IZR lo)%R by (field; lra).
    replace (IZR hi * IZR f_scale / IZR f_scale)%R with (IZR hi)%R by (field; lra).
    split; apply IZR_le; lia. }
  destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
  pose proof (BofZ_correct 53 1024 eq_refl eq_refl z) as Hcor.
  rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
  split; [exact Hfin | rewrite Hb2r; exact Hrb].
Qed.

Theorem bofz_f32_fin_sound : forall z lo hi flo fhi,
  lo <= z <= hi ->
  int_to_f_fin_bounds f32_fin_max lo hi = Some (flo, fhi) ->
  f32_in_bounds flo fhi (BofZ 24 128 eq_refl eq_refl z).
Proof.
  intros z lo hi flo fhi Hz Htb.
  unfold int_to_f_fin_bounds, f_fin_in_range in Htb.
  destruct (Z.leb lo hi &&
            (Z.leb (- f32_fin_max) (lo * f_scale) &&
             Z.leb (lo * f_scale) (hi * f_scale) &&
             Z.leb (hi * f_scale) f32_fin_max)) eqn:Ec; [|discriminate].
  injection Htb as <- <-.
  repeat rewrite andb_true_iff in Ec. destruct Ec as [_ [[Hmin Hlh] Hmax]].
  apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  assert (Hr : (IZR (lo * f_scale) / IZR f_scale <= IZR z <= IZR (hi * f_scale) / IZR f_scale)%R).
  { rewrite !mult_IZR. replace (IZR lo * IZR f_scale / IZR f_scale)%R with (IZR lo)%R by (field; lra).
    replace (IZR hi * IZR f_scale / IZR f_scale)%R with (IZR hi)%R by (field; lra).
    split; apply IZR_le; lia. }
  destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE _ _ _ Hmin Hlh Hmax Hr) as [Hrb Hlt].
  pose proof (BofZ_correct 24 128 eq_refl eq_refl z) as Hcor.
  rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin _]].
  split; [exact Hfin | rewrite Hb2r; exact Hrb].
Qed.

Theorem f32_to_f64_fin_sound : forall lo hi f,
  f_fin_in_range f64_fin_max lo hi = true ->
  f32_in_bounds lo hi f ->
  f64_in_bounds lo hi (Float.of_single f).
Proof.
  intros lo hi f Hrng [Hfin Hb].
  unfold f_fin_in_range in Hrng.
  repeat rewrite andb_true_iff in Hrng. destruct Hrng as [[Hmin Hlh] Hmax].
  apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
  destruct (round_scaled_f64_bounds BinarySingleNaN.mode_NE lo hi (B2R 24 128 f) Hmin Hlh Hmax Hb) as [Hrb Hlt].
  unfold Float.of_single, f64_in_bounds.
  match goal with |- context [Bconv 24 128 53 1024 ?p ?q ?fn BinarySingleNaN.mode_NE f] =>
    pose proof (Bconv_correct 24 128 53 1024 p q fn BinarySingleNaN.mode_NE f Hfin) as Hcor end.
  rewrite fexp_f64_eq in Hlt, Hrb.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp (-1074) 53) in Hcor.
  rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin2 _]].
  split; [exact Hfin2 | rewrite Hb2r; exact Hrb].
Qed.

Theorem f64_to_f32_fin_sound : forall lo hi f,
  f_fin_in_range f32_fin_max lo hi = true ->
  f64_in_bounds lo hi f ->
  f32_in_bounds lo hi (Float.to_single f).
Proof.
  intros lo hi f Hrng [Hfin Hb].
  unfold f_fin_in_range in Hrng.
  repeat rewrite andb_true_iff in Hrng. destruct Hrng as [[Hmin Hlh] Hmax].
  apply Z.leb_le in Hmin; apply Z.leb_le in Hlh; apply Z.leb_le in Hmax.
  destruct (round_scaled_f32_bounds BinarySingleNaN.mode_NE lo hi (B2R 53 1024 f) Hmin Hlh Hmax Hb) as [Hrb Hlt].
  unfold Float.to_single, f32_in_bounds.
  match goal with |- context [Bconv 53 1024 24 128 ?p ?q ?fn BinarySingleNaN.mode_NE f] =>
    pose proof (Bconv_correct 53 1024 24 128 p q fn BinarySingleNaN.mode_NE f Hfin) as Hcor end.
  rewrite fexp_f32_eq in Hlt, Hrb.
  change (FLT_exp (3 - 128 - 24) 24) with (FLT_exp (-149) 24) in Hcor.
  rewrite Hlt in Hcor. destruct Hcor as [Hb2r [Hfin2 _]].
  split; [exact Hfin2 | rewrite Hb2r; exact Hrb].
Qed.

(* ========================================================================= *)
(* 7. IEEE-754 bit-constant decoding soundness (b64_of_bits / b32_of_bits)   *)
(* ========================================================================= *)

Lemma f_bits_decode_scaled_sound :
  forall mw ew Hmw Hew Hmax max_b bits_u lo hi,
  let prec := mw + 1 in
  let emax := 2 ^ (ew - 1) in
  let emin := SpecFloat.emin prec emax in
  emin + f_scale_exp + mw <= 0 ->
  f_bits_decode_scaled mw ew emin max_b bits_u = Some (lo, hi) ->
  let f := binary_float_of_bits mw ew Hmw Hew Hmax bits_u in
  is_finite prec emax f = true /\
  (IZR lo / IZR f_scale <= B2R prec emax f <= IZR hi / IZR f_scale)%R.
Proof.
  intros mw ew Hmw Hew Hmax max_b bits_u lo hi prec emax emin Hsub Hdec f.
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  assert (Hsb_range : let '(sx, mx, ex) := split_bits mw ew bits_u in
                      0 <= mx < 2 ^ mw /\ 0 <= ex < 2 ^ ew).
  { unfold split_bits.
    split.
    - apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
    - apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
  unfold f, binary_float_of_bits.
  rewrite is_finite_FF2B, B2R_FF2B.
  unfold binary_float_of_bits_aux, f_bits_decode_scaled in *.
  fold prec emax emin in Hdec |- *.
  destruct (split_bits mw ew bits_u) as [[sx mx] ex].
  destruct Hsb_range as [[Hmx0 Hmx1] [Hex0 Hex1]].
  destruct (Z.eqb ex 0) eqn:Eex0.
  - destruct mx as [|px|px]; try lia.
    + injection Hdec as <- <-. simpl. split; [reflexivity | unfold Rdiv; lra].
    + simpl. split; [reflexivity |].
      assert (Hmag : (0 <= F2R (Float radix2 (Zpos px) emin) <= / IZR f_scale)%R).
      { unfold F2R. simpl.
        split.
        - apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0].
        - rewrite inv_f_scale_eq_bpow.
          assert (Hpx : (IZR (Zpos px) <= bpow radix2 mw)%R).
          { rewrite <- (IZR_Zpower radix2 mw) by lia. apply IZR_le.
            change (Zpower radix2 mw) with (2 ^ mw). lia. }
          apply Rle_trans with (r2 := (bpow radix2 mw * bpow radix2 emin)%R).
          + apply Rmult_le_compat_r; [apply bpow_ge_0 | exact Hpx].
          + rewrite <- bpow_plus. apply bpow_le. lia. }
      destruct sx; injection Hdec as <- <-; unfold cond_Zopp, F2R in *; simpl in *.
      * change (Z.neg px) with (- Z.pos px). rewrite opp_IZR. unfold Rdiv. lra.
      * unfold Rdiv. lra.
  - destruct (Z.eqb ex (2 ^ ew - 1)) eqn:Eexmax; [discriminate |].
    set (sig := mx + 2 ^ mw) in *.
    assert (Hsig_pos : 0 < sig) by (unfold sig; pose proof (Z.pow_pos_nonneg 2 mw ltac:(lia) ltac:(lia)); lia).
    destruct sig as [|psig|psig] eqn:Esig; try lia.
    simpl. split; [reflexivity |].
    set (se := ex + emin - 1 + f_scale_exp) in *.
    assert (HF2R_pos :
      (F2R (Float radix2 (Zpos psig) (ex + emin - 1)) * IZR f_scale =
       IZR (Zpos psig) * bpow radix2 se)%R).
    { unfold F2R. simpl.
      replace (IZR f_scale) with (bpow radix2 f_scale_exp).
      - rewrite Rmult_assoc, <- bpow_plus. reflexivity.
      - unfold f_scale, f_scale_exp. change (IZR 1024) with (IZR (Zpower radix2 10)).
        rewrite IZR_Zpower by lia. reflexivity. }
    assert (Hmag_bounds : forall (a b : Z),
      (IZR a <= IZR (Zpos psig) * bpow radix2 se <= IZR b)%R ->
      if sx then
        (IZR (-b) / IZR f_scale <= F2R (Float radix2 (cond_Zopp sx (Zpos psig)) (ex + emin - 1)) <= IZR (-a) / IZR f_scale)%R
      else
        (IZR a / IZR f_scale <= F2R (Float radix2 (cond_Zopp sx (Zpos psig)) (ex + emin - 1)) <= IZR b / IZR f_scale)%R).
    { intros a b [Ha Hb].
      destruct sx; unfold cond_Zopp, F2R in *; simpl in *.
      - change (Z.neg psig) with (- Z.pos psig). rewrite !opp_IZR.
        split; apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs | | exact Hs |].
        + replace (- IZR b / IZR f_scale * IZR f_scale)%R with (- IZR b)%R by (field; lra).
          replace (- IZR (Zpos psig) * bpow radix2 (ex + emin - 1) * IZR f_scale)%R
            with (- (IZR (Zpos psig) * bpow radix2 (ex + emin - 1) * IZR f_scale))%R by ring.
          rewrite HF2R_pos. lra.
        + replace (- IZR a / IZR f_scale * IZR f_scale)%R with (- IZR a)%R by (field; lra).
          replace (- IZR (Zpos psig) * bpow radix2 (ex + emin - 1) * IZR f_scale)%R
            with (- (IZR (Zpos psig) * bpow radix2 (ex + emin - 1) * IZR f_scale))%R by ring.
          rewrite HF2R_pos. lra.
      - split; apply (Rmult_le_reg_r (IZR f_scale)); [exact Hs | | exact Hs |].
        + replace (IZR a / IZR f_scale * IZR f_scale)%R with (IZR a)%R by (field; lra).
          rewrite HF2R_pos. exact Ha.
        + replace (IZR b / IZR f_scale * IZR f_scale)%R with (IZR b)%R by (field; lra).
          rewrite HF2R_pos. exact Hb. }
    destruct (Z.leb 0 se) eqn:Ese0.
    + apply Z.leb_le in Ese0.
      destruct (Z.leb se 40) eqn:Ese40; [|discriminate].
      set (v := Z.shiftl (Zpos psig) se) in *.
      destruct (Z.leb v max_b) eqn:Ev; [|discriminate].
      assert (Hv_eq : (IZR v = IZR (Zpos psig) * bpow radix2 se)%R).
      { unfold v. rewrite Z.shiftl_mul_pow2 by exact Ese0.
        rewrite mult_IZR. change (2 ^ se) with (Zpower radix2 se).
        rewrite (IZR_Zpower radix2 se) by exact Ese0. reflexivity. }
      destruct sx; injection Hdec as <- <-;
        [pose proof (Hmag_bounds v v ltac:(lra)) as Hm; exact Hm
        | pose proof (Hmag_bounds v v ltac:(lra)) as Hm; exact Hm].
    + apply Z.leb_gt in Ese0.
      set (sh := -se) in *.
      destruct (Z.leb sh 1200) eqn:Esh; [|discriminate].
      set (q := Z.shiftr (Zpos psig) sh) in *.
      set (exact := Z.eqb (Z.shiftl q sh) (Zpos psig)) in *.
      set (hi_mag := if exact then q else q + 1) in *.
      destruct (Z.leb hi_mag max_b) eqn:Ehm; [|discriminate].
      assert (Hpow_pos : (0 < bpow radix2 sh)%R) by apply bpow_gt_0.
      assert (Hpow_z : 0 < 2 ^ sh) by (apply Z.pow_pos_nonneg; unfold sh; lia).
      assert (Hq_bounds : (IZR q <= IZR (Zpos psig) * bpow radix2 se <= IZR hi_mag)%R).
      { replace se with (-sh) by (unfold sh; lia).
        rewrite bpow_opp.
        assert (Hq_div : q = Zpos psig / 2 ^ sh) by (unfold q; rewrite Z.shiftr_div_pow2 by (unfold sh; lia); reflexivity).
        pose proof (Z.div_mod (Zpos psig) (2 ^ sh) ltac:(lia)) as Hdm.
        pose proof (Z.mod_pos_bound (Zpos psig) (2 ^ sh) Hpow_z) as [Hrm1 Hrm2].
        split.
        - apply (Rmult_le_reg_r (bpow radix2 sh)); [exact Hpow_pos |].
          rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
          rewrite <- (IZR_Zpower radix2 sh) by (unfold sh; lia). rewrite <- mult_IZR. apply IZR_le.
          change (Zpower radix2 sh) with (2 ^ sh). lia.
        - apply (Rmult_le_reg_r (bpow radix2 sh)); [exact Hpow_pos |].
          rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
          rewrite <- (IZR_Zpower radix2 sh) by (unfold sh; lia). rewrite <- mult_IZR. apply IZR_le.
          change (Zpower radix2 sh) with (2 ^ sh).
          unfold hi_mag, exact. destruct (Z.eqb (Z.shiftl q sh) (Zpos psig)) eqn:Eex.
          + apply Z.eqb_eq in Eex. rewrite Z.shiftl_mul_pow2 in Eex by (unfold sh; lia). lia.
          + lia. }
      destruct sx; injection Hdec as <- <-;
        [pose proof (Hmag_bounds q hi_mag Hq_bounds) as Hm; exact Hm
        | pose proof (Hmag_bounds q hi_mag Hq_bounds) as Hm; exact Hm].
Qed.

Theorem f64_bits_to_fin_bounds_sound : forall bits lo hi,
  f64_bits_to_fin_bounds bits = Some (lo, hi) ->
  f64_in_bounds lo hi (Float.of_bits (Int64.repr bits)).
Proof.
  intros bits lo hi Hdec.
  unfold Float.of_bits, b64_of_bits.
  rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with 18446744073709551616.
  apply (f_bits_decode_scaled_sound 52 11 eq_refl eq_refl eq_refl f64_fin_max
           (bits mod 18446744073709551616) lo hi).
  - cbv. discriminate.
  - exact Hdec.
Qed.

Theorem f32_bits_to_fin_bounds_sound : forall bits lo hi,
  f32_bits_to_fin_bounds bits = Some (lo, hi) ->
  f32_in_bounds lo hi (Float32.of_bits (Int.repr bits)).
Proof.
  intros bits lo hi Hdec.
  unfold Float32.of_bits, b32_of_bits.
  rewrite Int.unsigned_repr_eq.
  change Int.modulus with 4294967296.
  apply (f_bits_decode_scaled_sound 23 8 eq_refl eq_refl eq_refl f64_fin_max
           (bits mod 4294967296) lo hi).
  - cbv. discriminate.
  - exact Hdec.
Qed.

(* ========================================================================= *)
(* 8. Direct CompCert Float.cmp / Float32.cmp comparison refinement          *)
(* ========================================================================= *)

Lemma cmp_of_rcompare_sound : forall prec emax (f1 f2 : binary_float prec emax) op c l1 h1 l2 h2,
  is_finite prec emax f1 = true ->
  is_finite prec emax f2 = true ->
  (IZR l1 / IZR f_scale <= B2R prec emax f1 <= IZR h1 / IZR f_scale)%R ->
  (IZR l2 / IZR f_scale <= B2R prec emax f2 <= IZR h2 / IZR f_scale)%R ->
  (match op with
   | BEq => c = Ceq | BNe => c = Cne | BLt => c = Clt
   | BLe => c = Cle | BGt => c = Cgt | BGe => c = Cge
   | _ => False
   end) ->
  cmp_of_comparison c (Bcompare prec emax f1 f2) = true ->
  exists l' h',
    f_fin_refine_cmp op l1 h1 l2 h2 = Some (l', h') /\
    (IZR l' / IZR f_scale <= B2R prec emax f1 <= IZR h' / IZR f_scale)%R.
Proof.
  intros prec emax f1 f2 op c l1 h1 l2 h2 Hf1 Hf2 [H1a H1b] [H2a H2b] Hop Hcmp.
  rewrite Bcompare_correct in Hcmp by assumption.
  assert (Hs : (0 < IZR f_scale)%R) by (unfold f_scale; lra).
  assert (Hord1 : l1 <= h1).
  { apply le_IZR. apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs | unfold Rdiv in *; lra]. }
  assert (Hord2 : l2 <= h2).
  { apply le_IZR. apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs | unfold Rdiv in *; lra]. }
  unfold f_fin_refine_cmp.
  rewrite (proj2 (Z.leb_le l1 h1) Hord1), (proj2 (Z.leb_le l2 h2) Hord2). simpl.
  destruct op; try contradiction; subst c; unfold cmp_of_comparison in Hcmp.
  - (* BEq *)
    destruct (Rcompare (B2R prec emax f1) (B2R prec emax f2)) eqn:Erc; try discriminate.
    apply Rcompare_Eq_inv in Erc.
    assert (Hlh : Z.max l1 l2 <= Z.min h1 h2).
    { apply le_IZR. apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |].
      assert (Ha : (IZR (Z.max l1 l2) / IZR f_scale <= B2R prec emax f1)%R)
        by (destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; lra).
      assert (Hb : (B2R prec emax f1 <= IZR (Z.min h1 h2) / IZR f_scale)%R)
        by (destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; lra).
      unfold Rdiv in *. lra. }
    rewrite (proj2 (Z.leb_le _ _) Hlh). exists (Z.max l1 l2), (Z.min h1 h2).
    split; [reflexivity | split; [destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]] | destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]]; lra].
  - (* BNe *)
    exists l1, h1. split; [reflexivity | split; assumption].
  - (* BLt *)
    destruct (Rcompare (B2R prec emax f1) (B2R prec emax f2)) eqn:Erc; try discriminate.
    apply Rcompare_Lt_inv in Erc.
    assert (Hlh : l1 <= Z.min h1 h2).
    { apply le_IZR. apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |].
      destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; unfold Rdiv in *; lra. }
    rewrite (proj2 (Z.leb_le _ _) Hlh). exists l1, (Z.min h1 h2).
    split; [reflexivity | split; [exact H1a | destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; lra]].
  - (* BGt *)
    destruct (Rcompare (B2R prec emax f1) (B2R prec emax f2)) eqn:Erc; try discriminate.
    apply Rcompare_Gt_inv in Erc.
    assert (Hlh : Z.max l1 l2 <= h1).
    { apply le_IZR. apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |].
      destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; unfold Rdiv in *; lra. }
    rewrite (proj2 (Z.leb_le _ _) Hlh). exists (Z.max l1 l2), h1.
    split; [reflexivity | split; [destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; lra | exact H1b]].
  - (* BLe *)
    destruct (Rcompare (B2R prec emax f1) (B2R prec emax f2)) eqn:Erc; try discriminate.
    + apply Rcompare_Eq_inv in Erc.
      assert (Hlh : l1 <= Z.min h1 h2) by
        (apply le_IZR; apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |];
         destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; unfold Rdiv in *; lra).
      rewrite (proj2 (Z.leb_le _ _) Hlh). exists l1, (Z.min h1 h2).
      split; [reflexivity | split; [exact H1a | destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; lra]].
    + apply Rcompare_Lt_inv in Erc.
      assert (Hlh : l1 <= Z.min h1 h2) by
        (apply le_IZR; apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |];
         destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; unfold Rdiv in *; lra).
      rewrite (proj2 (Z.leb_le _ _) Hlh). exists l1, (Z.min h1 h2).
      split; [reflexivity | split; [exact H1a | destruct (Z.min_spec h1 h2) as [[_ ->]|[_ ->]]; lra]].
  - (* BGe *)
    destruct (Rcompare (B2R prec emax f1) (B2R prec emax f2)) eqn:Erc; try discriminate.
    + apply Rcompare_Eq_inv in Erc.
      assert (Hlh : Z.max l1 l2 <= h1) by
        (apply le_IZR; apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |];
         destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; unfold Rdiv in *; lra).
      rewrite (proj2 (Z.leb_le _ _) Hlh). exists (Z.max l1 l2), h1.
      split; [reflexivity | split; [destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; lra | exact H1b]].
    + apply Rcompare_Gt_inv in Erc.
      assert (Hlh : Z.max l1 l2 <= h1) by
        (apply le_IZR; apply (Rmult_le_reg_r (/ IZR f_scale)); [apply Rinv_0_lt_compat; exact Hs |];
         destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; unfold Rdiv in *; lra).
      rewrite (proj2 (Z.leb_le _ _) Hlh). exists (Z.max l1 l2), h1.
      split; [reflexivity | split; [destruct (Z.max_spec l1 l2) as [[_ ->]|[_ ->]]; lra | exact H1b]].
Qed.

Theorem f64_fin_cmp_refine_sound : forall f1 f2 op c l1 h1 l2 h2,
  f64_in_bounds l1 h1 f1 ->
  f64_in_bounds l2 h2 f2 ->
  (match op with
   | BEq => c = Ceq | BNe => c = Cne | BLt => c = Clt
   | BLe => c = Cle | BGt => c = Cgt | BGe => c = Cge
   | _ => False
   end) ->
  Float.cmp c f1 f2 = true ->
  exists l' h',
    f_fin_refine_cmp op l1 h1 l2 h2 = Some (l', h') /\
    f64_in_bounds l' h' f1.
Proof.
  intros f1 f2 op c l1 h1 l2 h2 [Hf1 Hb1] [Hf2 Hb2] Hop Hcmp.
  unfold Float.cmp, Float.compare in Hcmp.
  destruct (cmp_of_rcompare_sound 53 1024 f1 f2 op c l1 h1 l2 h2 Hf1 Hf2 Hb1 Hb2 Hop Hcmp) as [l' [h' [Hr Hb']]].
  exists l', h'. split; [exact Hr | split; assumption].
Qed.

Theorem f32_fin_cmp_refine_sound : forall f1 f2 op c l1 h1 l2 h2,
  f32_in_bounds l1 h1 f1 ->
  f32_in_bounds l2 h2 f2 ->
  (match op with
   | BEq => c = Ceq | BNe => c = Cne | BLt => c = Clt
   | BLe => c = Cle | BGt => c = Cgt | BGe => c = Cge
   | _ => False
   end) ->
  Float32.cmp c f1 f2 = true ->
  exists l' h',
    f_fin_refine_cmp op l1 h1 l2 h2 = Some (l', h') /\
    f32_in_bounds l' h' f1.
Proof.
  intros f1 f2 op c l1 h1 l2 h2 [Hf1 Hb1] [Hf2 Hb2] Hop Hcmp.
  unfold Float32.cmp, Float32.compare in Hcmp.
  destruct (cmp_of_rcompare_sound 24 128 f1 f2 op c l1 h1 l2 h2 Hf1 Hf2 Hb1 Hb2 Hop Hcmp) as [l' [h' [Hr Hb']]].
  exists l', h'. split; [exact Hr | split; assumption].
Qed.

Lemma cmp_of_rcompare_false_neg : forall prec emax (f1 f2 : binary_float prec emax) c,
  is_finite prec emax f1 = true ->
  is_finite prec emax f2 = true ->
  cmp_of_comparison c (Bcompare prec emax f1 f2) = false ->
  cmp_of_comparison (negate_comparison c) (Bcompare prec emax f1 f2) = true.
Proof.
  intros prec emax f1 f2 c Hf1 Hf2 Hcmp.
  rewrite Bcompare_correct in * by assumption.
  destruct c, (Rcompare (B2R prec emax f1) (B2R prec emax f2)); simpl in *; congruence.
Qed.

Theorem f64_fin_cmp_false_neg : forall f1 f2 c,
  is_finite 53 1024 f1 = true ->
  is_finite 53 1024 f2 = true ->
  Float.cmp c f1 f2 = false ->
  Float.cmp (negate_comparison c) f1 f2 = true.
Proof.
  intros f1 f2 c Hf1 Hf2 Hcmp.
  unfold Float.cmp, Float.compare in *.
  apply cmp_of_rcompare_false_neg; assumption.
Qed.

Theorem f32_fin_cmp_false_neg : forall f1 f2 c,
  is_finite 24 128 f1 = true ->
  is_finite 24 128 f2 = true ->
  Float32.cmp c f1 f2 = false ->
  Float32.cmp (negate_comparison c) f1 f2 = true.
Proof.
  intros f1 f2 c Hf1 Hf2 Hcmp.
  unfold Float32.cmp, Float32.compare in *.
  apply cmp_of_rcompare_false_neg; assumption.
Qed.

Theorem f64_fin_cmp_swap : forall f1 f2 c,
  is_finite 53 1024 f1 = true ->
  is_finite 53 1024 f2 = true ->
  Float.cmp c f1 f2 = Float.cmp (swap_comparison c) f2 f1.
Proof.
  intros f1 f2 c Hf1 Hf2.
  unfold Float.cmp, Float.compare.
  rewrite !Bcompare_correct by assumption.
  rewrite Rcompare_sym.
  destruct c, (Rcompare (B2R 53 1024 f2) (B2R 53 1024 f1)); reflexivity.
Qed.

Theorem f32_fin_cmp_swap : forall f1 f2 c,
  is_finite 24 128 f1 = true ->
  is_finite 24 128 f2 = true ->
  Float32.cmp c f1 f2 = Float32.cmp (swap_comparison c) f2 f1.
Proof.
  intros f1 f2 c Hf1 Hf2.
  unfold Float32.cmp, Float32.compare.
  rewrite !Bcompare_correct by assumption.
  rewrite Rcompare_sym.
  destruct c, (Rcompare (B2R 24 128 f2) (B2R 24 128 f1)); reflexivity.
Qed.
