From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN IEEE754.Bits.
From Flocq Require IEEE754.Binary.
From FvalVerified Require Import FvalFloat FvalSpec.

Open Scope Z_scope.

(** ========================================================================= *)
(** Exact IEEE-754 signed two's-complement bit-pattern decomposition          *)
(**   Matches Frama-C [Float_interval.bits_of_float32_list] and               *)
(**   [Float_interval.bits_of_float64_list] (float_interval.ml:1124-1157).    *)
(**   100% purely discrete (all theorems Closed under the global context).    *)
(** ========================================================================= *)

Definition fb_b32_canon_nan : {x : binary32 | Binary.is_nan 24 128 x = true} :=
  exist _ (Binary.B754_nan 24 128 false (Pos.shiftl 1 22) eq_refl) eq_refl.

Definition fb_b64_canon_nan : {x : binary64 | Binary.is_nan 53 1024 x = true} :=
  exist _ (Binary.B754_nan 53 1024 false (Pos.shiftl 1 51) eq_refl) eq_refl.

Definition fb_flt32_to_bits (f : flt 24 128) : Z :=
  bits_of_b32 (Binary.BSN2B 24 128 fb_b32_canon_nan f).

Definition fb_flt32_of_bits (b : Z) : flt 24 128 :=
  Binary.B2BSN 24 128 (b32_of_bits b).

Definition fb_flt64_to_bits (f : flt 53 1024) : Z :=
  bits_of_b64 (Binary.BSN2B 53 1024 fb_b64_canon_nan f).

Definition fb_flt64_of_bits (b : Z) : flt 53 1024 :=
  Binary.B2BSN 53 1024 (b64_of_bits b).

(** Concrete bit-pattern constants for binary32 and binary64. *)

Definition fb32_sign_bit : Z := 2147483648.
Definition fb32_max_int : Z := 2147483647.
Definition fb32_min_int : Z := -2147483648.
Definition fb32_pos_inf_bits : Z := 2139095040.
Definition fb32_neg_inf_bits : Z := 4286578688.
Definition fb32_neg_inf_sbits : Z := -8388608.
Definition fb32_mod_bits : Z := 4294967296.

Definition fb64_sign_bit : Z := 9223372036854775808.
Definition fb64_max_int : Z := 9223372036854775807.
Definition fb64_min_int : Z := -9223372036854775808.
Definition fb64_pos_inf_bits : Z := 9218868437227405312.
Definition fb64_neg_inf_bits : Z := 18442240474082181120.
Definition fb64_neg_inf_sbits : Z := -4503599627370496.
Definition fb64_mod_bits : Z := 18446744073709551616.

(** Signed two's-complement encoding matching OCaml [Z.of_int32 (Int32.bits_of_float f)]
    and [Z.of_int64 (Int64.bits_of_float f)]. *)

Definition fb_sbits32 (u : Z) : Z :=
  if Z.ltb u fb32_sign_bit then u else u - fb32_mod_bits.

Definition fb_sbits64 (u : Z) : Z :=
  if Z.ltb u fb64_sign_bit then u else u - fb64_mod_bits.

Definition fb_flt32_to_sbits (f : flt 24 128) : Z :=
  fb_sbits32 (fb_flt32_to_bits f).

Definition fb_flt64_to_sbits (f : flt 53 1024) : Z :=
  fb_sbits64 (fb_flt64_to_bits f).

(** Sign-splitting & list decomposition matching Frama-C exactly. *)

Definition fb_split_by_sign (prec emax : Z) (b e : flt prec emax)
  : option (flt prec emax * flt prec emax) * option (flt prec emax * flt prec emax) :=
  if flt_leb prec emax e (flt_neg_zero prec emax) then (Some (b, e), None)
  else if flt_leb prec emax (flt_pos_zero prec emax) b then (None, Some (b, e))
  else (Some (b, flt_neg_zero prec emax), Some (flt_pos_zero prec emax, e)).

Definition fb_prepend_opt {A : Type} (o : option A) (l : list A) : list A :=
  match o with
  | None => l
  | Some x => x :: l
  end.

Definition fb32_nan_ranges : list (Z * Z) :=
  (fb32_neg_inf_sbits + 1, -1) :: (fb32_pos_inf_bits + 1, fb32_max_int) :: nil.

Definition fb64_nan_ranges : list (Z * Z) :=
  (fb64_neg_inf_sbits + 1, -1) :: (fb64_pos_inf_bits + 1, fb64_max_int) :: nil.

Definition bits_of_float32_list (v : fval (prec_of Single) (emax_of Single)) : list (Z * Z) :=
  match v with
  | FNaN => fb32_nan_ranges
  | FItv b e has_nan =>
      let nan_rs := if has_nan then fb32_nan_ranges else nil in
      let '(neg_opt, pos_opt) := fb_split_by_sign (prec_of Single) (emax_of Single) b e in
      let neg_r :=
        match neg_opt with
        | None => None
        | Some (bn, en) => Some (fb_flt32_to_sbits en, fb_flt32_to_sbits bn)
        end in
      let pos_r :=
        match pos_opt with
        | None => None
        | Some (bp, ep) => Some (fb_flt32_to_sbits bp, fb_flt32_to_sbits ep)
        end in
      fb_prepend_opt pos_r (fb_prepend_opt neg_r nan_rs)
  end.

Definition bits_of_float64_list (v : fval (prec_of Double) (emax_of Double)) : list (Z * Z) :=
  match v with
  | FNaN => fb64_nan_ranges
  | FItv b e has_nan =>
      let nan_rs := if has_nan then fb64_nan_ranges else nil in
      let '(neg_opt, pos_opt) := fb_split_by_sign (prec_of Double) (emax_of Double) b e in
      let neg_r :=
        match neg_opt with
        | None => None
        | Some (bn, en) => Some (fb_flt64_to_sbits en, fb_flt64_to_sbits bn)
        end in
      let pos_r :=
        match pos_opt with
        | None => None
        | Some (bp, ep) => Some (fb_flt64_to_sbits bp, fb_flt64_to_sbits ep)
        end in
      fb_prepend_opt pos_r (fb_prepend_opt neg_r nan_rs)
  end.

(** Range-list membership and pairwise disjointness predicates. *)

Definition in_z_ranges (rs : list (Z * Z)) (z : Z) : Prop :=
  Exists (fun p => fst p <= z <= snd p) rs.

Fixpoint ranges_disjoint (rs : list (Z * Z)) : Prop :=
  match rs with
  | nil => Logic.True
  | (lo, hi) :: tl =>
      Forall (fun q => hi < fst q \/ snd q < lo) tl /\ ranges_disjoint tl
  end.

(** ========================================================================= *)
(** Core Flocq bit-to-rank bijection (generic over mw, ew; purely discrete!)  *)
(** ========================================================================= *)

Lemma fb_bits_BSN2B_B2BSN_non_nan : forall prec emax
  (nan : {x : Binary.binary_float prec emax | Binary.is_nan _ _ x = true})
  (x : Binary.binary_float prec emax),
  Binary.is_nan _ _ x = false ->
  Binary.BSN2B _ _ nan (Binary.B2BSN _ _ x) = x.
Proof.
  intros prec emax nan x Hnx.
  destruct x as [s | s | s pl Hpl | s m e Hb]; simpl in Hnx; try discriminate; reflexivity.
Qed.

Lemma fb_bits_of_non_nan_rank_gen : forall mw ew
  (Hmw : 0 < mw) (Hew : 0 < ew)
  (Hmax : mw + 1 < Z.pow 2 (ew - 1))
  (nan : {x : Binary.binary_float (mw + 1) (Z.pow 2 (ew - 1)) | Binary.is_nan _ _ x = true})
  (x : flt (mw + 1) (Z.pow 2 (ew - 1))),
  flt_is_nan (mw + 1) (Z.pow 2 (ew - 1)) x = false ->
  let prec := mw + 1 in
  let emax := Z.pow 2 (ew - 1) in
  let sign_bit := Z.pow 2 (mw + ew) in
  let pos_inf_b := (Z.pow 2 ew - 1) * Z.pow 2 mw in
  let b := bits_of_binary_float mw ew (Binary.BSN2B prec emax nan x) in
  (flt_sign prec emax x = false -> b = flt_rank prec emax x - 1 /\ 0 <= b <= pos_inf_b) /\
  (flt_sign prec emax x = true -> b = sign_bit - flt_rank prec emax x /\ sign_bit <= b <= sign_bit + pos_inf_b).
Proof.
  intros mw ew Hmw Hew Hmax nan x Hnx. cbv zeta.
  set (prec := mw + 1).
  set (emax := Z.pow 2 (ew - 1)).
  assert (Hprec : 1 < prec) by (unfold prec; lia).
  assert (Hpow_ew : Z.pow 2 ew = 2 * emax).
  { unfold emax. replace ew with (Z.succ (ew - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (Hpow_mw_pos : 0 < Z.pow 2 mw) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_ew_pos : 0 < Z.pow 2 ew) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_sum : Z.pow 2 (mw + ew) = Z.pow 2 ew * Z.pow 2 mw).
  { rewrite Z.pow_add_r by lia. lia. }
  assert (Hhalf : flt_half_mant prec = Z.pow 2 mw).
  { unfold flt_half_mant, prec. f_equal. lia. }
  assert (Hmax_mag_eq : flt_max_mag prec emax + 1 = (Z.pow 2 ew - 1) * Z.pow 2 mw).
  { unfold flt_max_mag. replace (prec - 1) with mw by (unfold prec; lia). nia. }
  destruct x as [s | s | | s m e Hb]; simpl in Hnx; try discriminate.
  - unfold bits_of_binary_float, join_bits, Binary.BSN2B, flt_sign, flt_rank; simpl.
    rewrite !Z.shiftl_mul_pow2 by lia.
    destruct s; split; intro Hs; try discriminate; split; nia.
  - unfold bits_of_binary_float, join_bits, Binary.BSN2B, flt_sign, flt_rank; simpl.
    rewrite !Z.shiftl_mul_pow2 by lia.
    destruct s; split; intro Hs; try discriminate; split; nia.
  - pose proof (bounded_elim prec emax m e Hprec Hmax Hb) as [[He_lo He_hi] [Hm_lt Hcan]].
    pose proof (mag_rank_bounds prec emax m e Hprec Hmax Hb) as [Hmr_lo Hmr_hi].
    cbn [Binary.BSN2B flt_sign flt_rank] in *.
    unfold bits_of_binary_float, join_bits, mag_rank in *; cbv zeta in *.
    rewrite Hhalf in *.
    unfold SpecFloat.emin, flt_emin in *.
    assert (Hsub_imp : Z.pos m - Z.pow 2 mw < 0 -> e = 3 - emax - prec).
    { intro Hlt. destruct Hcan as [He_eq | Hnorm_c]; [exact He_eq |].
      replace (prec - 1) with mw in Hnorm_c by (unfold prec; lia). lia. }
    destruct s; split; intro Hs; try discriminate;
      destruct (Z.leb_spec 0 (Z.pos m - Z.pow 2 mw)) as [Hnorm | Hsub];
      rewrite !Z.shiftl_mul_pow2 by lia;
      try (rewrite (Hsub_imp Hsub) in *);
      unfold prec, emax, flt_half_mant in *;
      replace (mw + 1 - 1) with mw in * by lia;
      (split; [try rewrite Hpow_sum; ring | rewrite ?Hpow_sum; nia]).
Qed.

Lemma fb_bits_is_nan_range_gen : forall mw ew
  (Hmw : 0 < mw) (Hew : 0 < ew)
  (Hmax : mw + 1 < Z.pow 2 (ew - 1))
  (b : Z),
  let sign_bit := Z.pow 2 (mw + ew) in
  let pos_inf_b := (Z.pow 2 ew - 1) * Z.pow 2 mw in
  let neg_inf_b := sign_bit + pos_inf_b in
  let mod_b := Z.pow 2 (mw + ew + 1) in
  0 <= b < mod_b ->
  (flt_is_nan (mw + 1) (Z.pow 2 (ew - 1))
     (Binary.B2BSN _ _ (binary_float_of_bits mw ew Hmw Hew Hmax b)) = true <->
   (pos_inf_b < b < sign_bit \/ neg_inf_b < b < mod_b)).
Proof.
  intros mw ew Hmw Hew Hmax b sign_bit pos_inf_b neg_inf_b mod_b Hbd.
  set (x := binary_float_of_bits mw ew Hmw Hew Hmax b).
  assert (Hbx : bits_of_binary_float mw ew x = b) by (apply bits_of_binary_float_of_bits; exact Hbd).
  change (flt_is_nan (mw + 1) (2 ^ (ew - 1)) (Binary.B2BSN _ _ x))
    with (BinarySingleNaN.is_nan (Binary.B2BSN _ _ x)).
  rewrite Binary.is_nan_B2BSN.
  assert (Hpow_mw : 0 < Z.pow 2 mw) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_ew : 0 < Z.pow 2 ew) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow_sum : sign_bit = Z.pow 2 ew * Z.pow 2 mw).
  { unfold sign_bit. rewrite Z.pow_add_r by lia. lia. }
  assert (Hpow_mod : mod_b = 2 * sign_bit).
  { unfold mod_b, sign_bit. replace (mw + ew + 1) with (Z.succ (mw + ew)) by lia.
    rewrite Z.pow_succ_r by lia. reflexivity. }
  split.
  - intro Hnan.
    destruct x as [s | s | s pl Hpl | s m e Hb]; simpl in Hnan; try discriminate.
    unfold bits_of_binary_float, join_bits in Hbx.
    rewrite !Z.shiftl_mul_pow2 in Hbx by lia.
    assert (Hpl_bd : 0 < Z.pos pl < Z.pow 2 mw).
    { unfold Binary.nan_pl in Hpl. rewrite Z.ltb_lt in Hpl.
      change (Z.pos (SpecFloat.digits2_pos pl)) with (SpecFloat.Zdigits2 (Z.pos pl)) in Hpl.
      rewrite Zdigits2_Zdigits in Hpl.
      split; [lia | apply zdigits2_le_iff; lia]. }
    destruct s; [right | left]; unfold pos_inf_b, neg_inf_b in *; nia.
  - intro Hrange.
    destruct (Binary.is_nan _ _ x) eqn:Hnan; [reflexivity |].
    exfalso.
    set (nan := exist (fun y => Binary.is_nan (mw + 1) (Z.pow 2 (ew - 1)) y = true)
                      (Binary.B754_nan (mw + 1) (Z.pow 2 (ew - 1)) false 1%positive
                         (proj2 (Z.ltb_lt 1 (mw + 1)) ltac:(lia))) eq_refl).
    pose proof (fb_bits_of_non_nan_rank_gen mw ew Hmw Hew Hmax nan (Binary.B2BSN _ _ x)) as Hrk.
    assert (Hnan_bsn : flt_is_nan (mw + 1) (2 ^ (ew - 1)) (Binary.B2BSN _ _ x) = false).
    { change (flt_is_nan (mw + 1) (2 ^ (ew - 1)) (Binary.B2BSN _ _ x))
        with (BinarySingleNaN.is_nan (Binary.B2BSN _ _ x)).
      rewrite Binary.is_nan_B2BSN. exact Hnan. }
    specialize (Hrk Hnan_bsn). cbv zeta in Hrk.
    rewrite fb_bits_BSN2B_B2BSN_non_nan in Hrk by exact Hnan.
    rewrite Hbx in Hrk.
    destruct Hrk as [Hp Hn].
    destruct (flt_sign (mw + 1) (Z.pow 2 (ew - 1)) (Binary.B2BSN _ _ x)) eqn:Hs.
    + specialize (Hn eq_refl). destruct Hn as [_ Hnb].
      unfold pos_inf_b, neg_inf_b, sign_bit in *. lia.
    + specialize (Hp eq_refl). destruct Hp as [_ Hpb].
      unfold pos_inf_b, neg_inf_b, sign_bit in *. lia.
Qed.

(** Specialized signed-bit rank formulas for binary32 and binary64. *)

Lemma fb_flt32_sbits_rank : forall x,
  flt_is_nan 24 128 x = false ->
  (flt_sign 24 128 x = false ->
     fb_flt32_to_sbits x = flt_rank 24 128 x - 1 /\
     0 <= fb_flt32_to_sbits x <= fb32_pos_inf_bits) /\
  (flt_sign 24 128 x = true ->
     fb_flt32_to_sbits x = fb32_min_int - flt_rank 24 128 x /\
     fb32_min_int <= fb_flt32_to_sbits x <= fb32_neg_inf_sbits).
Proof.
  intros x Hnx.
  pose proof (fb_bits_of_non_nan_rank_gen 23 8 ltac:(lia) ltac:(lia)
                ltac:(vm_compute; reflexivity) fb_b32_canon_nan x Hnx) as [Hp Hn].
  change (23 + 1) with 24 in Hp, Hn.
  change (2 ^ (8 - 1)) with 128 in Hp, Hn.
  change (2 ^ (23 + 8)) with 2147483648 in Hp, Hn.
  change ((2 ^ 8 - 1) * 2 ^ 23) with 2139095040 in Hp, Hn.
  unfold fb_flt32_to_sbits, fb_sbits32, fb_flt32_to_bits, bits_of_b32 in *.
  unfold fb32_sign_bit, fb32_min_int, fb32_pos_inf_bits, fb32_neg_inf_sbits, fb32_mod_bits in *.
  split; intro Hs.
  - specialize (Hp Hs). destruct Hp as [Heq Hbd].
    destruct (Z.ltb_spec (bits_of_binary_float 23 8 (Binary.BSN2B 24 128 fb_b32_canon_nan x)) 2147483648);
      split; lia.
  - specialize (Hn Hs). destruct Hn as [Heq Hbd].
    destruct (Z.ltb_spec (bits_of_binary_float 23 8 (Binary.BSN2B 24 128 fb_b32_canon_nan x)) 2147483648);
      split; lia.
Qed.

Lemma fb_flt64_sbits_rank : forall x,
  flt_is_nan 53 1024 x = false ->
  (flt_sign 53 1024 x = false ->
     fb_flt64_to_sbits x = flt_rank 53 1024 x - 1 /\
     0 <= fb_flt64_to_sbits x <= fb64_pos_inf_bits) /\
  (flt_sign 53 1024 x = true ->
     fb_flt64_to_sbits x = fb64_min_int - flt_rank 53 1024 x /\
     fb64_min_int <= fb_flt64_to_sbits x <= fb64_neg_inf_sbits).
Proof.
  intros x Hnx.
  pose proof (fb_bits_of_non_nan_rank_gen 52 11 ltac:(lia) ltac:(lia)
                ltac:(vm_compute; reflexivity) fb_b64_canon_nan x Hnx) as [Hp Hn].
  change (52 + 1) with 53 in Hp, Hn.
  change (2 ^ (11 - 1)) with 1024 in Hp, Hn.
  change (2 ^ (52 + 11)) with 9223372036854775808 in Hp, Hn.
  change ((2 ^ 11 - 1) * 2 ^ 52) with 9218868437227405312 in Hp, Hn.
  unfold fb_flt64_to_sbits, fb_sbits64, fb_flt64_to_bits, bits_of_b64 in *.
  unfold fb64_sign_bit, fb64_min_int, fb64_pos_inf_bits, fb64_neg_inf_sbits, fb64_mod_bits in *.
  split; intro Hs.
  - specialize (Hp Hs). destruct Hp as [Heq Hbd].
    destruct (Z.ltb_spec (bits_of_binary_float 52 11 (Binary.BSN2B 53 1024 fb_b64_canon_nan x)) 9223372036854775808);
      split; lia.
  - specialize (Hn Hs). destruct Hn as [Heq Hbd].
    destruct (Z.ltb_spec (bits_of_binary_float 52 11 (Binary.BSN2B 53 1024 fb_b64_canon_nan x)) 9223372036854775808);
      split; lia.
Qed.

Lemma fb_flt32_to_of_bits_non_nan : forall u,
  0 <= u < fb32_mod_bits ->
  flt_is_nan 24 128 (fb_flt32_of_bits u) = false ->
  fb_flt32_to_bits (fb_flt32_of_bits u) = u.
Proof.
  intros u Hbd Hnn.
  unfold fb_flt32_to_bits, fb_flt32_of_bits, bits_of_b32, b32_of_bits in *.
  rewrite fb_bits_BSN2B_B2BSN_non_nan.
  - apply bits_of_binary_float_of_bits. exact Hbd.
  - rewrite <- Binary.is_nan_B2BSN. exact Hnn.
Qed.

Lemma fb_flt64_to_of_bits_non_nan : forall u,
  0 <= u < fb64_mod_bits ->
  flt_is_nan 53 1024 (fb_flt64_of_bits u) = false ->
  fb_flt64_to_bits (fb_flt64_of_bits u) = u.
Proof.
  intros u Hbd Hnn.
  unfold fb_flt64_to_bits, fb_flt64_of_bits, bits_of_b64, b64_of_bits in *.
  rewrite fb_bits_BSN2B_B2BSN_non_nan.
  - apply bits_of_binary_float_of_bits. exact Hbd.
  - rewrite <- Binary.is_nan_B2BSN. exact Hnn.
Qed.

Lemma fb_flt32_of_bits_is_nan_sbits_iff : forall u,
  0 <= u < fb32_mod_bits ->
  (flt_is_nan 24 128 (fb_flt32_of_bits u) = true <->
   in_z_ranges fb32_nan_ranges (fb_sbits32 u)).
Proof.
  intros u Hbd.
  pose proof (fb_bits_is_nan_range_gen 23 8 eq_refl eq_refl eq_refl u Hbd) as Hnan.
  unfold fb_flt32_of_bits, b32_of_bits, in_z_ranges, fb32_nan_ranges, fb_sbits32 in *.
  unfold fb32_sign_bit, fb32_max_int, fb32_pos_inf_bits, fb32_neg_inf_sbits, fb32_mod_bits in *.
  rewrite Hnan.
  rewrite Exists_cons, Exists_cons, Exists_nil. simpl.
  destruct (Z.ltb_spec u 2147483648); lia.
Qed.

Lemma fb_flt64_of_bits_is_nan_sbits_iff : forall u,
  0 <= u < fb64_mod_bits ->
  (flt_is_nan 53 1024 (fb_flt64_of_bits u) = true <->
   in_z_ranges fb64_nan_ranges (fb_sbits64 u)).
Proof.
  intros u Hbd.
  pose proof (fb_bits_is_nan_range_gen 52 11 eq_refl eq_refl eq_refl u Hbd) as Hnan.
  unfold fb_flt64_of_bits, b64_of_bits, in_z_ranges, fb64_nan_ranges, fb_sbits64 in *.
  unfold fb64_sign_bit, fb64_max_int, fb64_pos_inf_bits, fb64_neg_inf_sbits, fb64_mod_bits in *.
  rewrite Hnan.
  rewrite Exists_cons, Exists_cons, Exists_nil. simpl.
  destruct (Z.ltb_spec u 9223372036854775808); lia.
Qed.

(** Helper characterizing [fb_split_by_sign] on well-formed bounds. *)

Lemma fb_split_by_sign_spec : forall prec emax (b e : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b e ->
  match fb_split_by_sign prec emax b e with
  | (Some (bn, en), None) =>
      bn = b /\ en = e /\
      flt_le bn en /\ flt_sign prec emax bn = true /\ flt_sign prec emax en = true
  | (None, Some (bp, ep)) =>
      bp = b /\ ep = e /\
      flt_le bp ep /\ flt_sign prec emax bp = false /\ flt_sign prec emax ep = false
  | (Some (bn, en), Some (bp, ep)) =>
      bn = b /\ en = flt_neg_zero prec emax /\
      bp = flt_pos_zero prec emax /\ ep = e /\
      flt_le bn en /\ flt_le bp ep /\
      flt_sign prec emax bn = true /\ flt_sign prec emax en = true /\
      flt_sign prec emax bp = false /\ flt_sign prec emax ep = false
  | (None, None) => Logic.False
  end.
Proof.
  intros prec emax b e Hprec Hmax Hbe.
  pose proof Hbe as [Hnb [Hne _]].
  unfold fb_split_by_sign.
  destruct (flt_leb prec emax e (flt_neg_zero prec emax)) eqn:He_nz.
  - apply flt_leb_le in He_nz; try assumption; [| reflexivity].
    assert (Hse : flt_sign prec emax e = true) by (apply flt_sign_le_neg_zero; assumption).
    assert (Hsb : flt_sign prec emax b = true).
    { apply flt_sign_le_neg_zero; try assumption.
      eapply flt_le_trans; eassumption. }
    split; [reflexivity | split; [reflexivity | split; [exact Hbe | split; assumption]]].
  - destruct (flt_leb prec emax (flt_pos_zero prec emax) b) eqn:Hpz_b.
    + apply flt_leb_le in Hpz_b; try assumption; [| reflexivity].
      assert (Hsb : flt_sign prec emax b = false) by (apply flt_sign_ge_pos_zero; assumption).
      assert (Hse : flt_sign prec emax e = false).
      { apply flt_sign_ge_pos_zero; try assumption.
        eapply flt_le_trans; eassumption. }
      split; [reflexivity | split; [reflexivity | split; [exact Hbe | split; assumption]]].
    + assert (Hsb : flt_sign prec emax b = true).
      { destruct (flt_sign prec emax b) eqn:Hs; [reflexivity |].
        exfalso.
        assert (Hge : flt_le (flt_pos_zero prec emax) b) by (apply flt_sign_ge_pos_zero; assumption).
        apply flt_leb_le in Hge; try assumption; [| reflexivity]. congruence. }
      assert (Hse : flt_sign prec emax e = false).
      { destruct (flt_sign prec emax e) eqn:Hs; [| reflexivity].
        exfalso.
        assert (Hle : flt_le e (flt_neg_zero prec emax)) by (apply flt_sign_le_neg_zero; assumption).
        apply flt_leb_le in Hle; try assumption; [| reflexivity]. congruence. }
      repeat split; try reflexivity; try assumption.
      * apply flt_sign_le_neg_zero; assumption.
      * apply flt_sign_ge_pos_zero; assumption.
Qed.

(** ========================================================================= *)
(** Theorems for [bits_of_float32_list] (wf, disjointness, exact soundness)   *)
(** ========================================================================= *)

Theorem bits_of_float32_list_wf : forall v,
  wf v ->
  Forall (fun p => fb32_min_int <= fst p /\ fst p <= snd p /\ snd p <= fb32_max_int)
         (bits_of_float32_list v).
Proof.
  intros [| b e hn] Hwf; unfold bits_of_float32_list.
  - repeat constructor; unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits; simpl; lia.
  - pose proof (fb_split_by_sign_spec 24 128 b e (prec_of_gt_1 Single) (prec_of_lt_emax Single) Hwf) as Hsp.
    assert (Hnan_wf : Forall (fun p => fb32_min_int <= fst p /\ fst p <= snd p /\ snd p <= fb32_max_int)
                             (if hn then fb32_nan_ranges else nil)).
    { destruct hn; repeat constructor;
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits; simpl; lia. }
    cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 24 128 b e) as [[[bn en]|] [[bp ep]|]].
    + destruct Hsp as (_ & _ & _ & _ & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
      pose proof Hnle as [Hnbn [Hnen _]]. pose proof Hple as [Hnbp [Hnep _]].
      apply flt_le_rank_iff in Hnle; [| lia | lia].
      apply flt_le_rank_iff in Hple; [| lia | lia].
      pose proof (proj2 (fb_flt32_sbits_rank bn Hnbn) Hsbn) as [Hbn_eq Hbn_bd].
      pose proof (proj2 (fb_flt32_sbits_rank en Hnen) Hsen) as [Hen_eq Hen_bd].
      pose proof (proj1 (fb_flt32_sbits_rank bp Hnbp) Hsbp) as [Hbp_eq Hbp_bd].
      pose proof (proj1 (fb_flt32_sbits_rank ep Hnep) Hsep) as [Hep_eq Hep_bd].
      simpl. constructor; [| constructor; [| exact Hnan_wf]];
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hnle & Hsbn & Hsen).
      pose proof Hnle as [Hnbn [Hnen _]].
      apply flt_le_rank_iff in Hnle; [| lia | lia].
      pose proof (proj2 (fb_flt32_sbits_rank bn Hnbn) Hsbn) as [Hbn_eq Hbn_bd].
      pose proof (proj2 (fb_flt32_sbits_rank en Hnen) Hsen) as [Hen_eq Hen_bd].
      simpl. constructor; [| exact Hnan_wf];
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hple & Hsbp & Hsep).
      pose proof Hple as [Hnbp [Hnep _]].
      apply flt_le_rank_iff in Hple; [| lia | lia].
      pose proof (proj1 (fb_flt32_sbits_rank bp Hnbp) Hsbp) as [Hbp_eq Hbp_bd].
      pose proof (proj1 (fb_flt32_sbits_rank ep Hnep) Hsep) as [Hep_eq Hep_bd].
      simpl. constructor; [| exact Hnan_wf];
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *; simpl; lia.
    + contradiction.
Qed.

Theorem bits_of_float32_list_disjoint : forall v,
  wf v -> ranges_disjoint (bits_of_float32_list v).
Proof.
  intros [| b e hn] Hwf; unfold bits_of_float32_list.
  - simpl. repeat split; repeat constructor;
      unfold fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits; simpl; lia.
  - pose proof (fb_split_by_sign_spec 24 128 b e (prec_of_gt_1 Single) (prec_of_lt_emax Single) Hwf) as Hsp.
    assert (Hnan_d : ranges_disjoint (if hn then fb32_nan_ranges else nil)).
    { destruct hn; simpl; repeat split; repeat constructor;
        unfold fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits; simpl; lia. }
    cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 24 128 b e) as [[[bn en]|] [[bp ep]|]].
    + destruct Hsp as (_ & _ & _ & _ & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
      pose proof Hnle as [Hnbn [Hnen _]]. pose proof Hple as [Hnbp [Hnep _]].
      pose proof (proj2 (fb_flt32_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
      pose proof (proj2 (fb_flt32_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
      pose proof (proj1 (fb_flt32_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
      pose proof (proj1 (fb_flt32_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
      simpl. split; [constructor | split; [| exact Hnan_d]];
        destruct hn; simpl; repeat constructor;
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hnle & Hsbn & Hsen).
      pose proof Hnle as [Hnbn [Hnen _]].
      pose proof (proj2 (fb_flt32_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
      pose proof (proj2 (fb_flt32_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
      simpl. split; [| exact Hnan_d].
      destruct hn; simpl; repeat constructor;
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hple & Hsbp & Hsep).
      pose proof Hple as [Hnbp [Hnep _]].
      pose proof (proj1 (fb_flt32_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
      pose proof (proj1 (fb_flt32_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
      simpl. split; [| exact Hnan_d].
      destruct hn; simpl; repeat constructor;
        unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *; simpl; lia.
    + contradiction.
Qed.

Theorem bits_of_float32_list_sound : forall v u,
  wf v ->
  0 <= u < fb32_mod_bits ->
  (gamma v (fb_flt32_of_bits u) <-> in_z_ranges (bits_of_float32_list v) (fb_sbits32 u)).
Proof.
  intros v u Hwf Hbd.
  set (x := fb_flt32_of_bits u).
  destruct (flt_is_nan 24 128 x) eqn:Hnx.
  - (* NaN bit pattern *)
    assert (Hin_nan : in_z_ranges fb32_nan_ranges (fb_sbits32 u))
      by (apply (proj1 (fb_flt32_of_bits_is_nan_sbits_iff u Hbd)); exact Hnx).
    assert (Hsbd : (fb32_neg_inf_sbits + 1 <= fb_sbits32 u <= -1) \/
                   (fb32_pos_inf_bits + 1 <= fb_sbits32 u <= fb32_max_int)).
    { unfold in_z_ranges, fb32_nan_ranges in Hin_nan.
      rewrite Exists_cons, Exists_cons, Exists_nil in Hin_nan. simpl in Hin_nan. tauto. }
    destruct v as [| b e hn]; unfold bits_of_float32_list, gamma.
    + rewrite Hnx. split; intros _; [exact Hin_nan | reflexivity].
    + rewrite Hnx.
      pose proof (fb_split_by_sign_spec 24 128 b e (prec_of_gt_1 Single) (prec_of_lt_emax Single) Hwf) as Hsp.
      cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 24 128 b e) as [[[bn en]|] [[bp ep]|]].
      * destruct Hsp as (_ & _ & _ & _ & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
        pose proof Hnle as [Hnbn [Hnen _]]. pose proof Hple as [Hnbp [Hnep _]].
        pose proof (proj2 (fb_flt32_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
        pose proof (proj2 (fb_flt32_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
        pose proof (proj1 (fb_flt32_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
        pose proof (proj1 (fb_flt32_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
        unfold in_z_ranges in *. destruct hn; simpl; rewrite !Exists_cons; simpl;
          unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *.
        -- split; [intros _; right; right; exact Hin_nan | intros _; reflexivity].
        -- rewrite Exists_nil. split; [discriminate | lia].
      * destruct Hsp as (_ & _ & Hnle & Hsbn & Hsen).
        pose proof Hnle as [Hnbn [Hnen _]].
        pose proof (proj2 (fb_flt32_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
        pose proof (proj2 (fb_flt32_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
        unfold in_z_ranges in *. destruct hn; simpl; rewrite !Exists_cons; simpl;
          unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *.
        -- split; [intros _; right; exact Hin_nan | intros _; reflexivity].
        -- rewrite Exists_nil. split; [discriminate | lia].
      * destruct Hsp as (_ & _ & Hple & Hsbp & Hsep).
        pose proof Hple as [Hnbp [Hnep _]].
        pose proof (proj1 (fb_flt32_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
        pose proof (proj1 (fb_flt32_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
        unfold in_z_ranges in *. destruct hn; simpl; rewrite !Exists_cons; simpl;
          unfold fb32_min_int, fb32_max_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *.
        -- split; [intros _; right; exact Hin_nan | intros _; reflexivity].
        -- rewrite Exists_nil. split; [discriminate | lia].
      * contradiction.
  - (* Non-NaN bit pattern *)
    assert (Hsb_eq : fb_sbits32 u = fb_flt32_to_sbits x).
    { unfold fb_flt32_to_sbits, x. rewrite fb_flt32_to_of_bits_non_nan; [reflexivity | exact Hbd | exact Hnx]. }
    assert (Hnot_nan_r : ~ in_z_ranges fb32_nan_ranges (fb_sbits32 u)).
    { intro Hin. apply (proj2 (fb_flt32_of_bits_is_nan_sbits_iff u Hbd)) in Hin. unfold x in Hnx. congruence. }
    pose proof (fb_flt32_sbits_rank x Hnx) as [Hx_p Hx_n].
    destruct v as [| b e hn]; unfold bits_of_float32_list, gamma.
    + rewrite Hnx. split; [discriminate | intro Hin; exfalso; exact (Hnot_nan_r Hin)].
    + rewrite Hnx.
      pose proof (fb_split_by_sign_spec 24 128 b e (prec_of_gt_1 Single) (prec_of_lt_emax Single) Hwf) as Hsp.
      rewrite !flt_le_rank_iff by lia.
      pose proof Hwf as [Hnb [Hne _]].
      assert (Hnan_elim : in_z_ranges (if hn then fb32_nan_ranges else nil) (fb_sbits32 u) -> Logic.False).
      { destruct hn; [exact Hnot_nan_r | unfold in_z_ranges; rewrite Exists_nil; tauto]. }
      cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 24 128 b e) as [[[bn en]|] [[bp ep]|]].
      * destruct Hsp as (-> & -> & -> & -> & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
        pose proof (proj2 (fb_flt32_sbits_rank b Hnb) Hsbn) as [Hb_eq Hb_bd].
        pose proof (proj2 (fb_flt32_sbits_rank (flt_neg_zero 24 128) eq_refl) eq_refl) as [Hnz_eq Hnz_bd].
        pose proof (proj1 (fb_flt32_sbits_rank (flt_pos_zero 24 128) eq_refl) eq_refl) as [Hpz_eq Hpz_bd].
        pose proof (proj1 (fb_flt32_sbits_rank e Hne) Hsep) as [He_eq He_bd].
        cbn [flt_neg_zero flt_pos_zero flt_zero flt_rank] in Hnz_eq, Hpz_eq.
        unfold in_z_ranges in *; simpl. rewrite !Exists_cons; simpl.
        rewrite Hsb_eq.
        destruct (flt_sign 24 128 x) eqn:Hsx.
        -- specialize (Hx_n eq_refl). destruct Hx_n as [Hx_eq Hx_bd].
           assert (Hrx_le0 : flt_rank 24 128 x <= 0).
           { apply flt_sign_le_neg_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_neg_zero flt_zero flt_rank] in Hsx. lia. }
           assert (Hre_ge1 : 1 <= flt_rank 24 128 e).
           { apply flt_sign_ge_pos_zero in Hsep; [| lia | lia | exact Hne].
             apply flt_le_rank_iff in Hsep; [| lia | lia].
             cbn [flt_pos_zero flt_zero flt_rank] in Hsep. lia. }
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. right. left.
              unfold fb32_min_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *. lia.
           ++ intros [Hp | [Hn | Hnn]].
              ** unfold fb32_min_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *. lia.
              ** repeat split; try assumption; lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
        -- specialize (Hx_p eq_refl). destruct Hx_p as [Hx_eq Hx_bd].
           assert (Hrx_ge1 : 1 <= flt_rank 24 128 x).
           { apply flt_sign_ge_pos_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_pos_zero flt_zero flt_rank] in Hsx. lia. }
           assert (Hrb_le0 : flt_rank 24 128 b <= 0).
           { apply flt_sign_le_neg_zero in Hsbn; [| lia | lia | exact Hnb].
             apply flt_le_rank_iff in Hsbn; [| lia | lia].
             cbn [flt_neg_zero flt_zero flt_rank] in Hsbn. lia. }
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. left.
              unfold fb32_min_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *. lia.
           ++ intros [Hp | [Hn | Hnn]].
              ** repeat split; try assumption; lia.
              ** unfold fb32_min_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *. lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
      * destruct Hsp as (-> & -> & Hnle & Hsbn & Hsen).
        pose proof (proj2 (fb_flt32_sbits_rank b Hnb) Hsbn) as [Hb_eq Hb_bd].
        pose proof (proj2 (fb_flt32_sbits_rank e Hne) Hsen) as [He_eq He_bd].
        assert (Hre_le0 : flt_rank 24 128 e <= 0).
        { apply flt_sign_le_neg_zero in Hsen; [| lia | lia | exact Hne].
          apply flt_le_rank_iff in Hsen; [| lia | lia].
          cbn [flt_neg_zero flt_zero flt_rank] in Hsen. lia. }
        unfold in_z_ranges in *; simpl. rewrite Exists_cons; simpl.
        rewrite Hsb_eq.
        destruct (flt_sign 24 128 x) eqn:Hsx.
        -- specialize (Hx_n eq_refl). destruct Hx_n as [Hx_eq Hx_bd].
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. left. lia.
           ++ intros [Hn | Hnn].
              ** repeat split; try assumption; lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
        -- specialize (Hx_p eq_refl). destruct Hx_p as [Hx_eq Hx_bd].
           assert (Hrx_ge1 : 1 <= flt_rank 24 128 x).
           { apply flt_sign_ge_pos_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_pos_zero flt_zero flt_rank] in Hsx. lia. }
           split.
           ++ intros [_ [_ [_ Hr2]]]. lia.
           ++ intros [Hn | Hnn].
              ** unfold fb32_min_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *. lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
      * destruct Hsp as (-> & -> & Hple & Hsbp & Hsep).
        pose proof (proj1 (fb_flt32_sbits_rank b Hnb) Hsbp) as [Hb_eq Hb_bd].
        pose proof (proj1 (fb_flt32_sbits_rank e Hne) Hsep) as [He_eq He_bd].
        assert (Hrb_ge1 : 1 <= flt_rank 24 128 b).
        { apply flt_sign_ge_pos_zero in Hsbp; [| lia | lia | exact Hnb].
          apply flt_le_rank_iff in Hsbp; [| lia | lia].
          cbn [flt_pos_zero flt_zero flt_rank] in Hsbp. lia. }
        unfold in_z_ranges in *; simpl. rewrite Exists_cons; simpl.
        rewrite Hsb_eq.
        destruct (flt_sign 24 128 x) eqn:Hsx.
        -- specialize (Hx_n eq_refl). destruct Hx_n as [Hx_eq Hx_bd].
           assert (Hrx_le0 : flt_rank 24 128 x <= 0).
           { apply flt_sign_le_neg_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_neg_zero flt_zero flt_rank] in Hsx. lia. }
           split.
           ++ intros [[_ [_ Hr1]] _]. lia.
           ++ intros [Hp | Hnn].
              ** unfold fb32_min_int, fb32_neg_inf_sbits, fb32_pos_inf_bits in *. lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
        -- specialize (Hx_p eq_refl). destruct Hx_p as [Hx_eq Hx_bd].
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. left. lia.
           ++ intros [Hp | Hnn].
              ** repeat split; try assumption; lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
      * contradiction.
Qed.

(** ========================================================================= *)
(** Theorems for [bits_of_float64_list] (wf, disjointness, exact soundness)   *)
(** ========================================================================= *)

Theorem bits_of_float64_list_wf : forall v,
  wf v ->
  Forall (fun p => fb64_min_int <= fst p /\ fst p <= snd p /\ snd p <= fb64_max_int)
         (bits_of_float64_list v).
Proof.
  intros [| b e hn] Hwf; unfold bits_of_float64_list.
  - repeat constructor; unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits; simpl; lia.
  - pose proof (fb_split_by_sign_spec 53 1024 b e (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf) as Hsp.
    assert (Hnan_wf : Forall (fun p => fb64_min_int <= fst p /\ fst p <= snd p /\ snd p <= fb64_max_int)
                             (if hn then fb64_nan_ranges else nil)).
    { destruct hn; repeat constructor;
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits; simpl; lia. }
    cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 53 1024 b e) as [[[bn en]|] [[bp ep]|]].
    + destruct Hsp as (_ & _ & _ & _ & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
      pose proof Hnle as [Hnbn [Hnen _]]. pose proof Hple as [Hnbp [Hnep _]].
      apply flt_le_rank_iff in Hnle; [| lia | lia].
      apply flt_le_rank_iff in Hple; [| lia | lia].
      pose proof (proj2 (fb_flt64_sbits_rank bn Hnbn) Hsbn) as [Hbn_eq Hbn_bd].
      pose proof (proj2 (fb_flt64_sbits_rank en Hnen) Hsen) as [Hen_eq Hen_bd].
      pose proof (proj1 (fb_flt64_sbits_rank bp Hnbp) Hsbp) as [Hbp_eq Hbp_bd].
      pose proof (proj1 (fb_flt64_sbits_rank ep Hnep) Hsep) as [Hep_eq Hep_bd].
      simpl. constructor; [| constructor; [| exact Hnan_wf]];
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hnle & Hsbn & Hsen).
      pose proof Hnle as [Hnbn [Hnen _]].
      apply flt_le_rank_iff in Hnle; [| lia | lia].
      pose proof (proj2 (fb_flt64_sbits_rank bn Hnbn) Hsbn) as [Hbn_eq Hbn_bd].
      pose proof (proj2 (fb_flt64_sbits_rank en Hnen) Hsen) as [Hen_eq Hen_bd].
      simpl. constructor; [| exact Hnan_wf];
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hple & Hsbp & Hsep).
      pose proof Hple as [Hnbp [Hnep _]].
      apply flt_le_rank_iff in Hple; [| lia | lia].
      pose proof (proj1 (fb_flt64_sbits_rank bp Hnbp) Hsbp) as [Hbp_eq Hbp_bd].
      pose proof (proj1 (fb_flt64_sbits_rank ep Hnep) Hsep) as [Hep_eq Hep_bd].
      simpl. constructor; [| exact Hnan_wf];
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *; simpl; lia.
    + contradiction.
Qed.

Theorem bits_of_float64_list_disjoint : forall v,
  wf v -> ranges_disjoint (bits_of_float64_list v).
Proof.
  intros [| b e hn] Hwf; unfold bits_of_float64_list.
  - simpl. repeat split; repeat constructor;
      unfold fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits; simpl; lia.
  - pose proof (fb_split_by_sign_spec 53 1024 b e (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf) as Hsp.
    assert (Hnan_d : ranges_disjoint (if hn then fb64_nan_ranges else nil)).
    { destruct hn; simpl; repeat split; repeat constructor;
        unfold fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits; simpl; lia. }
    cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 53 1024 b e) as [[[bn en]|] [[bp ep]|]].
    + destruct Hsp as (_ & _ & _ & _ & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
      pose proof Hnle as [Hnbn [Hnen _]]. pose proof Hple as [Hnbp [Hnep _]].
      pose proof (proj2 (fb_flt64_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
      pose proof (proj2 (fb_flt64_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
      pose proof (proj1 (fb_flt64_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
      pose proof (proj1 (fb_flt64_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
      simpl. split; [constructor | split; [| exact Hnan_d]];
        destruct hn; simpl; repeat constructor;
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hnle & Hsbn & Hsen).
      pose proof Hnle as [Hnbn [Hnen _]].
      pose proof (proj2 (fb_flt64_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
      pose proof (proj2 (fb_flt64_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
      simpl. split; [| exact Hnan_d].
      destruct hn; simpl; repeat constructor;
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *; simpl; lia.
    + destruct Hsp as (_ & _ & Hple & Hsbp & Hsep).
      pose proof Hple as [Hnbp [Hnep _]].
      pose proof (proj1 (fb_flt64_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
      pose proof (proj1 (fb_flt64_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
      simpl. split; [| exact Hnan_d].
      destruct hn; simpl; repeat constructor;
        unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *; simpl; lia.
    + contradiction.
Qed.

Theorem bits_of_float64_list_sound : forall v u,
  wf v ->
  0 <= u < fb64_mod_bits ->
  (gamma v (fb_flt64_of_bits u) <-> in_z_ranges (bits_of_float64_list v) (fb_sbits64 u)).
Proof.
  intros v u Hwf Hbd.
  set (x := fb_flt64_of_bits u).
  destruct (flt_is_nan 53 1024 x) eqn:Hnx.
  - assert (Hin_nan : in_z_ranges fb64_nan_ranges (fb_sbits64 u))
      by (apply (proj1 (fb_flt64_of_bits_is_nan_sbits_iff u Hbd)); exact Hnx).
    assert (Hsbd : (fb64_neg_inf_sbits + 1 <= fb_sbits64 u <= -1) \/
                   (fb64_pos_inf_bits + 1 <= fb_sbits64 u <= fb64_max_int)).
    { unfold in_z_ranges, fb64_nan_ranges in Hin_nan.
      rewrite Exists_cons, Exists_cons, Exists_nil in Hin_nan. simpl in Hin_nan. tauto. }
    destruct v as [| b e hn]; unfold bits_of_float64_list, gamma.
    + rewrite Hnx. split; intros _; [exact Hin_nan | reflexivity].
    + rewrite Hnx.
      pose proof (fb_split_by_sign_spec 53 1024 b e (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf) as Hsp.
      cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 53 1024 b e) as [[[bn en]|] [[bp ep]|]].
      * destruct Hsp as (_ & _ & _ & _ & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
        pose proof Hnle as [Hnbn [Hnen _]]. pose proof Hple as [Hnbp [Hnep _]].
        pose proof (proj2 (fb_flt64_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
        pose proof (proj2 (fb_flt64_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
        pose proof (proj1 (fb_flt64_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
        pose proof (proj1 (fb_flt64_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
        unfold in_z_ranges in *. destruct hn; simpl; rewrite !Exists_cons; simpl;
          unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *.
        -- split; [intros _; right; right; exact Hin_nan | intros _; reflexivity].
        -- rewrite Exists_nil. split; [discriminate | lia].
      * destruct Hsp as (_ & _ & Hnle & Hsbn & Hsen).
        pose proof Hnle as [Hnbn [Hnen _]].
        pose proof (proj2 (fb_flt64_sbits_rank bn Hnbn) Hsbn) as [_ Hbn_bd].
        pose proof (proj2 (fb_flt64_sbits_rank en Hnen) Hsen) as [_ Hen_bd].
        unfold in_z_ranges in *. destruct hn; simpl; rewrite !Exists_cons; simpl;
          unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *.
        -- split; [intros _; right; exact Hin_nan | intros _; reflexivity].
        -- rewrite Exists_nil. split; [discriminate | lia].
      * destruct Hsp as (_ & _ & Hple & Hsbp & Hsep).
        pose proof Hple as [Hnbp [Hnep _]].
        pose proof (proj1 (fb_flt64_sbits_rank bp Hnbp) Hsbp) as [_ Hbp_bd].
        pose proof (proj1 (fb_flt64_sbits_rank ep Hnep) Hsep) as [_ Hep_bd].
        unfold in_z_ranges in *. destruct hn; simpl; rewrite !Exists_cons; simpl;
          unfold fb64_min_int, fb64_max_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *.
        -- split; [intros _; right; exact Hin_nan | intros _; reflexivity].
        -- rewrite Exists_nil. split; [discriminate | lia].
      * contradiction.
  - assert (Hsb_eq : fb_sbits64 u = fb_flt64_to_sbits x).
    { unfold fb_flt64_to_sbits, x. rewrite fb_flt64_to_of_bits_non_nan; [reflexivity | exact Hbd | exact Hnx]. }
    assert (Hnot_nan_r : ~ in_z_ranges fb64_nan_ranges (fb_sbits64 u)).
    { intro Hin. apply (proj2 (fb_flt64_of_bits_is_nan_sbits_iff u Hbd)) in Hin. unfold x in Hnx. congruence. }
    pose proof (fb_flt64_sbits_rank x Hnx) as [Hx_p Hx_n].
    destruct v as [| b e hn]; unfold bits_of_float64_list, gamma.
    + rewrite Hnx. split; [discriminate | intro Hin; exfalso; exact (Hnot_nan_r Hin)].
    + rewrite Hnx.
      pose proof (fb_split_by_sign_spec 53 1024 b e (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf) as Hsp.
      rewrite !flt_le_rank_iff by lia.
      pose proof Hwf as [Hnb [Hne _]].
      assert (Hnan_elim : in_z_ranges (if hn then fb64_nan_ranges else nil) (fb_sbits64 u) -> Logic.False).
      { destruct hn; [exact Hnot_nan_r | unfold in_z_ranges; rewrite Exists_nil; tauto]. }
      cbn [prec_of emax_of] in *.
    destruct (fb_split_by_sign 53 1024 b e) as [[[bn en]|] [[bp ep]|]].
      * destruct Hsp as (-> & -> & -> & -> & Hnle & Hple & Hsbn & Hsen & Hsbp & Hsep).
        pose proof (proj2 (fb_flt64_sbits_rank b Hnb) Hsbn) as [Hb_eq Hb_bd].
        pose proof (proj2 (fb_flt64_sbits_rank (flt_neg_zero 53 1024) eq_refl) eq_refl) as [Hnz_eq Hnz_bd].
        pose proof (proj1 (fb_flt64_sbits_rank (flt_pos_zero 53 1024) eq_refl) eq_refl) as [Hpz_eq Hpz_bd].
        pose proof (proj1 (fb_flt64_sbits_rank e Hne) Hsep) as [He_eq He_bd].
        cbn [flt_neg_zero flt_pos_zero flt_zero flt_rank] in Hnz_eq, Hpz_eq.
        unfold in_z_ranges in *; simpl. rewrite !Exists_cons; simpl.
        rewrite Hsb_eq.
        destruct (flt_sign 53 1024 x) eqn:Hsx.
        -- specialize (Hx_n eq_refl). destruct Hx_n as [Hx_eq Hx_bd].
           assert (Hrx_le0 : flt_rank 53 1024 x <= 0).
           { apply flt_sign_le_neg_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_neg_zero flt_zero flt_rank] in Hsx. lia. }
           assert (Hre_ge1 : 1 <= flt_rank 53 1024 e).
           { apply flt_sign_ge_pos_zero in Hsep; [| lia | lia | exact Hne].
             apply flt_le_rank_iff in Hsep; [| lia | lia].
             cbn [flt_pos_zero flt_zero flt_rank] in Hsep. lia. }
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. right. left.
              unfold fb64_min_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *. lia.
           ++ intros [Hp | [Hn | Hnn]].
              ** unfold fb64_min_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *. lia.
              ** repeat split; try assumption; lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
        -- specialize (Hx_p eq_refl). destruct Hx_p as [Hx_eq Hx_bd].
           assert (Hrx_ge1 : 1 <= flt_rank 53 1024 x).
           { apply flt_sign_ge_pos_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_pos_zero flt_zero flt_rank] in Hsx. lia. }
           assert (Hrb_le0 : flt_rank 53 1024 b <= 0).
           { apply flt_sign_le_neg_zero in Hsbn; [| lia | lia | exact Hnb].
             apply flt_le_rank_iff in Hsbn; [| lia | lia].
             cbn [flt_neg_zero flt_zero flt_rank] in Hsbn. lia. }
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. left.
              unfold fb64_min_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *. lia.
           ++ intros [Hp | [Hn | Hnn]].
              ** repeat split; try assumption; lia.
              ** unfold fb64_min_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *. lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
      * destruct Hsp as (-> & -> & Hnle & Hsbn & Hsen).
        pose proof (proj2 (fb_flt64_sbits_rank b Hnb) Hsbn) as [Hb_eq Hb_bd].
        pose proof (proj2 (fb_flt64_sbits_rank e Hne) Hsen) as [He_eq He_bd].
        assert (Hre_le0 : flt_rank 53 1024 e <= 0).
        { apply flt_sign_le_neg_zero in Hsen; [| lia | lia | exact Hne].
          apply flt_le_rank_iff in Hsen; [| lia | lia].
          cbn [flt_neg_zero flt_zero flt_rank] in Hsen. lia. }
        unfold in_z_ranges in *; simpl. rewrite Exists_cons; simpl.
        rewrite Hsb_eq.
        destruct (flt_sign 53 1024 x) eqn:Hsx.
        -- specialize (Hx_n eq_refl). destruct Hx_n as [Hx_eq Hx_bd].
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. left. lia.
           ++ intros [Hn | Hnn].
              ** repeat split; try assumption; lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
        -- specialize (Hx_p eq_refl). destruct Hx_p as [Hx_eq Hx_bd].
           assert (Hrx_ge1 : 1 <= flt_rank 53 1024 x).
           { apply flt_sign_ge_pos_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_pos_zero flt_zero flt_rank] in Hsx. lia. }
           split.
           ++ intros [_ [_ [_ Hr2]]]. lia.
           ++ intros [Hn | Hnn].
              ** unfold fb64_min_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *. lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
      * destruct Hsp as (-> & -> & Hple & Hsbp & Hsep).
        pose proof (proj1 (fb_flt64_sbits_rank b Hnb) Hsbp) as [Hb_eq Hb_bd].
        pose proof (proj1 (fb_flt64_sbits_rank e Hne) Hsep) as [He_eq He_bd].
        assert (Hrb_ge1 : 1 <= flt_rank 53 1024 b).
        { apply flt_sign_ge_pos_zero in Hsbp; [| lia | lia | exact Hnb].
          apply flt_le_rank_iff in Hsbp; [| lia | lia].
          cbn [flt_pos_zero flt_zero flt_rank] in Hsbp. lia. }
        unfold in_z_ranges in *; simpl. rewrite Exists_cons; simpl.
        rewrite Hsb_eq.
        destruct (flt_sign 53 1024 x) eqn:Hsx.
        -- specialize (Hx_n eq_refl). destruct Hx_n as [Hx_eq Hx_bd].
           assert (Hrx_le0 : flt_rank 53 1024 x <= 0).
           { apply flt_sign_le_neg_zero in Hsx; [| lia | lia | exact Hnx].
             apply flt_le_rank_iff in Hsx; [| lia | lia].
             cbn [flt_neg_zero flt_zero flt_rank] in Hsx. lia. }
           split.
           ++ intros [[_ [_ Hr1]] _]. lia.
           ++ intros [Hp | Hnn].
              ** unfold fb64_min_int, fb64_neg_inf_sbits, fb64_pos_inf_bits in *. lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
        -- specialize (Hx_p eq_refl). destruct Hx_p as [Hx_eq Hx_bd].
           split.
           ++ intros [[_ [_ Hr1]] [_ [_ Hr2]]]. left. lia.
           ++ intros [Hp | Hnn].
              ** repeat split; try assumption; lia.
              ** exfalso. apply Hnan_elim. rewrite Hsb_eq. exact Hnn.
      * contradiction.
Qed.
