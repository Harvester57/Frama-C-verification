(* Verified WP / Qed Bitwise & Shift Simplifier (`WpBitwise.v`).
   Formalizes arbitrary-precision two's-complement `Z` bitwise operations,
   uninterpreted-on-negative shift and bit-test semantics, the 3-bit powerset
   sign domain, verified Frama-C WP `Cint` and `TacBitrange` bitwise rewrites,
   faithful `_upstream` bug models, and the 3-valued `Masks` bitmask domain. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Two's-Complement Z Bitwise Operations & Uninterpreted-on-Negative Sem  *)
(* ========================================================================= *)

Definition z_lnot (x : Z) : Z := Z.lnot x.
Definition z_land (x y : Z) : Z := Z.land x y.
Definition z_lor (x y : Z) : Z := Z.lor x y.
Definition z_lxor (x y : Z) : Z := Z.lxor x y.
Definition z_bittest (x k : Z) : bool := Z.testbit x k.

Definition to_uint (n : Z) (x : Z) : Z :=
  if n <=? 0 then 0 else x mod (Z.pow 2 n).

Definition is_uint_b (n : Z) (x : Z) : bool :=
  (0 <=? x) && (x <? Z.pow 2 n).

Definition is_uint (n : Z) (x : Z) : Prop :=
  0 <= x < Z.pow 2 n.

Definition lsl_sem (undef : Z -> Z -> Z) (x n : Z) : Z :=
  if 0 <=? n then Z.shiftl x n else undef x n.

Definition lsr_sem (undef : Z -> Z -> Z) (x n : Z) : Z :=
  if 0 <=? n then Z.shiftr x n else undef x n.

Definition bittest_sem (undef : Z -> Z -> bool) (x k : Z) : bool :=
  if 0 <=? k then Z.testbit x k else undef x k.

Lemma is_uint_b_spec : forall n x, is_uint_b n x = true <-> is_uint n x.
Proof.
  intros n x; unfold is_uint_b, is_uint; rewrite andb_true_iff, Z.leb_le, Z.ltb_lt; tauto.
Qed.

Lemma to_uint_eq_mod : forall n x, 0 <= n -> to_uint n x = x mod (Z.pow 2 n).
Proof.
  intros n x Hn; unfold to_uint; destruct (n <=? 0) eqn:Hn0; [| reflexivity].
  apply Z.leb_le in Hn0; assert (n = 0) by lia; subst; simpl; rewrite Z.mod_1_r; reflexivity.
Qed.

Lemma to_uint_testbit :
  forall n x k, 0 <= n -> 0 <= k ->
    Z.testbit (to_uint n x) k = if k <? n then Z.testbit x k else false.
Proof.
  intros n x k Hn Hk; rewrite to_uint_eq_mod by exact Hn.
  destruct (k <? n) eqn:Hkn; [apply Z.ltb_lt in Hkn; apply Z.mod_pow2_bits_low; lia |].
  apply Z.ltb_ge in Hkn; apply Z.mod_pow2_bits_high; lia.
Qed.

Lemma to_uint_is_uint : forall n x, 0 <= n -> is_uint n (to_uint n x).
Proof.
  intros n x Hn; unfold is_uint; rewrite to_uint_eq_mod by exact Hn.
  apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia.
Qed.

Lemma to_uint_id : forall n x, 0 <= n -> is_uint n x -> to_uint n x = x.
Proof.
  intros n x Hn [Hx0 Hx1]; rewrite to_uint_eq_mod by exact Hn; apply Z.mod_small; lia.
Qed.

Lemma is_uint_testbit_above :
  forall n x k, 0 <= n -> is_uint n x -> n <= k -> Z.testbit x k = false.
Proof.
  intros n x k Hn Hx Hk; rewrite <- (to_uint_id n x Hn Hx), to_uint_testbit by lia.
  destruct (k <? n) eqn:Hkn; [apply Z.ltb_lt in Hkn; lia | reflexivity].
Qed.

Lemma is_uint_from_testbit :
  forall n x, 0 <= n -> (forall k, n <= k -> Z.testbit x k = false) -> is_uint n x.
Proof.
  intros n x Hn Hbits.
  assert (Heq : x = to_uint n x).
  { apply Z.bits_inj'; intros k Hk; rewrite to_uint_testbit by lia.
    destruct (k <? n) eqn:Hkn; [reflexivity | apply Z.ltb_ge in Hkn; apply Hbits; lia]. }
  rewrite Heq; apply to_uint_is_uint; exact Hn.
Qed.

Lemma z_land_nonneg_le_l : forall a b, 0 <= a -> 0 <= z_land a b <= a.
Proof.
  intros a b Ha; unfold z_land.
  assert (H0 : 0 <= Z.land a b) by (apply Z.land_nonneg; left; exact Ha).
  assert (H1 : 0 <= Z.land a (Z.lnot b)) by (apply Z.land_nonneg; left; exact Ha).
  assert (Hdisj : Z.land (Z.land a b) (Z.land a (Z.lnot b)) = 0).
  { apply Z.bits_inj'; intros k Hk; rewrite !Z.land_spec, Z.lnot_spec, Z.bits_0 by lia.
    destruct (Z.testbit a k), (Z.testbit b k); reflexivity. }
  assert (Hsum : Z.lxor (Z.land a b) (Z.land a (Z.lnot b)) = a).
  { apply Z.bits_inj'; intros k Hk; rewrite Z.lxor_spec, !Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.testbit a k), (Z.testbit b k); reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ Hdisj) as Hadd; rewrite Hsum in Hadd; lia.
Qed.

Lemma z_lor_nonneg_ge_l : forall a b, 0 <= a -> 0 <= b -> a <= z_lor a b.
Proof.
  intros a b Ha Hb; unfold z_lor.
  assert (H1 : 0 <= Z.land (Z.lnot a) b) by (apply Z.land_nonneg; right; exact Hb).
  assert (Hdisj : Z.land a (Z.land (Z.lnot a) b) = 0).
  { apply Z.bits_inj'; intros k Hk; rewrite !Z.land_spec, Z.lnot_spec, Z.bits_0 by lia.
    destruct (Z.testbit a k), (Z.testbit b k); reflexivity. }
  assert (Hsum : Z.lxor a (Z.land (Z.lnot a) b) = Z.lor a b).
  { apply Z.bits_inj'; intros k Hk; rewrite Z.lxor_spec, Z.land_spec, Z.lor_spec, Z.lnot_spec by lia.
    destruct (Z.testbit a k), (Z.testbit b k); reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ Hdisj) as Hadd; rewrite Hsum in Hadd; lia.
Qed.

Lemma z_lnot_land_demorgan :
  forall a b, Z.lnot (Z.land a b) = Z.lor (Z.lnot a) (Z.lnot b).
Proof.
  intros a b; apply Z.bits_inj'; intros k Hk.
  rewrite Z.lnot_spec, Z.land_spec, Z.lor_spec, !Z.lnot_spec by lia.
  destruct (Z.testbit a k), (Z.testbit b k); reflexivity.
Qed.

Lemma z_land_neg_le_l : forall a b, a < 0 -> b < 0 -> z_land a b <= a.
Proof.
  intros a b Ha Hb; unfold z_land.
  assert (Hna : 0 <= Z.lnot a) by (unfold Z.lnot; lia).
  assert (Hnb : 0 <= Z.lnot b) by (unfold Z.lnot; lia).
  pose proof (z_lor_nonneg_ge_l (Z.lnot a) (Z.lnot b) Hna Hnb) as Hge.
  unfold z_lor in Hge; rewrite <- z_lnot_land_demorgan in Hge; unfold Z.lnot in Hge; lia.
Qed.

(* ========================================================================= *)
(* 2. 3-Bit Powerset Abstract Sign Domain                                    *)
(* ========================================================================= *)

Record sign_val : Type := mk_sign {
  sv_neg : bool;
  sv_zero : bool;
  sv_pos : bool
}.

Definition sign_gamma (s : sign_val) (x : Z) : Prop :=
  (x < 0 -> sv_neg s = true) /\
  (x = 0 -> sv_zero s = true) /\
  (0 < x -> sv_pos s = true).

Definition sign_gt_zero (s : sign_val) : bool :=
  negb (sv_neg s) && negb (sv_zero s) && sv_pos s.

Definition sign_ge_zero (s : sign_val) : bool := negb (sv_neg s).

Definition sign_lt_zero (s : sign_val) : bool :=
  sv_neg s && negb (sv_zero s) && negb (sv_pos s).

Definition sign_non_zero : sign_val := mk_sign true false true.
Definition sign_top : sign_val := mk_sign true true true.
Definition sign_pos_val : sign_val := mk_sign false false true.
Definition sign_neg_val : sign_val := mk_sign true false false.
Definition sign_nonneg_val : sign_val := mk_sign false true true.
Definition sign_zero_val : sign_val := mk_sign false true false.

Lemma sign_gamma_gt_zero :
  forall s x, sign_gt_zero s = true -> sign_gamma s x -> 0 < x.
Proof.
  intros [sn sz sp] x Hgt [Hneg [Hzero Hpos]]; unfold sign_gt_zero in Hgt; simpl in *.
  destruct sn, sz, sp; simpl in *; try discriminate.
  destruct (Z.lt_trichotomy x 0) as [Hlt | [Heq | Hgt0]];
    [specialize (Hneg Hlt); discriminate | specialize (Hzero Heq); discriminate | exact Hgt0].
Qed.

Lemma sign_gamma_ge_zero :
  forall s x, sign_ge_zero s = true -> sign_gamma s x -> 0 <= x.
Proof.
  intros [sn sz sp] x Hge [Hneg _]; unfold sign_ge_zero in Hge; simpl in *.
  destruct sn; simpl in *; try discriminate.
  destruct (Z_lt_ge_dec x 0) as [Hlt | Hge0]; [specialize (Hneg Hlt); discriminate | lia].
Qed.

Lemma sign_gamma_lt_zero :
  forall s x, sign_lt_zero s = true -> sign_gamma s x -> x < 0.
Proof.
  intros [sn sz sp] x Hlt [Hneg [Hzero Hpos]]; unfold sign_lt_zero in Hlt; simpl in *.
  destruct sn, sz, sp; simpl in *; try discriminate.
  destruct (Z.lt_trichotomy x 0) as [Hlt0 | [Heq | Hgt0]];
    [exact Hlt0 | specialize (Hzero Heq); discriminate | specialize (Hpos Hgt0); discriminate].
Qed.

Lemma sign_gamma_non_zero : forall x, x <> 0 -> sign_gamma sign_non_zero x.
Proof. intros x Hnz; unfold sign_gamma, sign_non_zero; simpl; repeat split; try reflexivity; intro; contradiction. Qed.

Lemma sign_gamma_top : forall x, sign_gamma sign_top x.
Proof. intros x; unfold sign_gamma, sign_top; simpl; repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* 3. Verified WP Cint Bitwise / Shift Rewrites & Upstream Bug Models        *)
(* ========================================================================= *)

(* 3.1 smp_cmp_with_lsl (Cint.ml:715-720) *)

Definition smp_cmp_with_lsl (sa : sign_val) (p q : Z) : option bool :=
  if (0 <=? p) && (0 <=? q) then
    if sign_gt_zero sa then Some (p <=? q)
    else if sign_lt_zero sa then Some (q <=? p)
    else None
  else None.

Definition smp_cmp_with_lsl_upstream (sa : sign_val) (p q : Z) : option bool :=
  if (0 <=? p) && (0 <=? q) then
    if negb (sv_zero sa) && sv_pos sa then Some (p <=? q)
    else if negb (sv_zero sa) && sv_neg sa then Some (q <=? p)
    else None
  else None.

Theorem smp_cmp_with_lsl_sound :
  forall undef sa a p q b,
    sign_gamma sa a ->
    smp_cmp_with_lsl sa p q = Some b ->
    (lsl_sem undef a p <=? lsl_sem undef a q) = b.
Proof.
  intros undef sa a p q b Hgamma Hsmp; unfold smp_cmp_with_lsl in Hsmp.
  destruct ((0 <=? p) && (0 <=? q)) eqn:Hpq; [| discriminate].
  apply andb_true_iff in Hpq as [Hp Hq]; unfold lsl_sem; rewrite Hp, Hq.
  apply Z.leb_le in Hp; apply Z.leb_le in Hq; rewrite !Z.shiftl_mul_pow2 by lia.
  destruct (sign_gt_zero sa) eqn:Hgt.
  - injection Hsmp as <-; pose proof (sign_gamma_gt_zero sa a Hgt Hgamma) as Ha.
    apply eq_true_iff_eq; rewrite !Z.leb_le; split; intro Hle.
    + apply Z.mul_le_mono_pos_l in Hle; [| exact Ha]; apply (Z.pow_le_mono_r_iff 2 p q); lia.
    + apply Z.mul_le_mono_pos_l; [exact Ha | apply Z.pow_le_mono_r; lia].
  - destruct (sign_lt_zero sa) eqn:Hlt; [| discriminate].
    injection Hsmp as <-; pose proof (sign_gamma_lt_zero sa a Hlt Hgamma) as Ha.
    apply eq_true_iff_eq; rewrite !Z.leb_le; split; intro Hle.
    + assert (Hneg : (- a) * 2 ^ q <= (- a) * 2 ^ p) by lia.
      apply Z.mul_le_mono_pos_l in Hneg; [| lia]; apply (Z.pow_le_mono_r_iff 2 q p); lia.
    + assert (Hpow : 2 ^ q <= 2 ^ p) by (apply Z.pow_le_mono_r; lia).
      assert (Hmul : (- a) * 2 ^ q <= (- a) * 2 ^ p) by (apply Z.mul_le_mono_pos_l; lia); lia.
Qed.

(* 3.2 smp_bitk_lsr / smp_bitk_lsl / smp_bitk_power2 / smp_bitk_lnot (Cint.ml:452-470) *)

Definition smp_bitk_lsr (k n : Z) : option Z :=
  if (0 <=? k) && (0 <=? n) then Some (k + n) else None.

Definition smp_bitk_lsr_upstream (k n : Z) : option Z :=
  if 0 <=? n then Some (k + n) else None.

Theorem smp_bitk_lsr_sound :
  forall undef_lsr undef_bt x k n k',
    smp_bitk_lsr k n = Some k' ->
    bittest_sem undef_bt (lsr_sem undef_lsr x n) k = bittest_sem undef_bt x k'.
Proof.
  intros undef_lsr undef_bt x k n k' Hsmp; unfold smp_bitk_lsr in Hsmp.
  destruct ((0 <=? k) && (0 <=? n)) eqn:Hkn; [| discriminate].
  injection Hsmp as <-; apply andb_true_iff in Hkn as [Hk Hn].
  unfold bittest_sem, lsr_sem; rewrite Hk, Hn.
  apply Z.leb_le in Hk; apply Z.leb_le in Hn.
  assert (Hkn' : (0 <=? k + n) = true) by (apply Z.leb_le; lia).
  rewrite Hkn'; apply Z.shiftr_spec; exact Hk.
Qed.

Definition smp_bitk_lsl (k n : Z) : option (option Z) :=
  if (0 <=? k) && (0 <=? n) then
    if k <? n then Some None else Some (Some (k - n))
  else None.

Definition smp_bitk_lsl_upstream (k n : Z) : option (option Z) :=
  if 0 <=? n then
    if k <? n then Some None else Some (Some (k - n))
  else None.

Theorem smp_bitk_lsl_sound :
  forall undef_lsl undef_bt x k n res,
    smp_bitk_lsl k n = Some res ->
    bittest_sem undef_bt (lsl_sem undef_lsl x n) k =
    match res with None => false | Some k' => bittest_sem undef_bt x k' end.
Proof.
  intros undef_lsl undef_bt x k n res Hsmp; unfold smp_bitk_lsl in Hsmp.
  destruct ((0 <=? k) && (0 <=? n)) eqn:Hkn; [| discriminate].
  apply andb_true_iff in Hkn as [Hk Hn]; unfold bittest_sem, lsl_sem; rewrite Hk, Hn.
  apply Z.leb_le in Hk; apply Z.leb_le in Hn; rewrite Z.shiftl_spec by exact Hk.
  destruct (k <? n) eqn:Hlt; injection Hsmp as <-.
  - apply Z.ltb_lt in Hlt; apply Z.testbit_neg_r; lia.
  - apply Z.ltb_ge in Hlt; assert (Hd : (0 <=? k - n) = true) by (apply Z.leb_le; lia).
    rewrite Hd; reflexivity.
Qed.

Definition smp_bitk_power2 (exp k : Z) : option bool :=
  if (0 <=? exp) && (0 <=? k) then Some (exp =? k) else None.

Definition smp_bitk_power2_upstream (exp k : Z) : option bool :=
  if 0 <=? exp then Some (exp =? k) else None.

Theorem smp_bitk_power2_sound :
  forall undef_bt exp k b,
    smp_bitk_power2 exp k = Some b ->
    bittest_sem undef_bt (Z.pow 2 exp) k = b.
Proof.
  intros undef_bt exp k b Hsmp; unfold smp_bitk_power2 in Hsmp.
  destruct ((0 <=? exp) && (0 <=? k)) eqn:Hek; [| discriminate].
  injection Hsmp as <-; apply andb_true_iff in Hek as [Hexp Hk].
  unfold bittest_sem; rewrite Hk; apply Z.leb_le in Hexp; apply Z.leb_le in Hk.
  destruct (exp =? k) eqn:Heq;
    [apply Z.eqb_eq in Heq; subst; apply Z.pow2_bits_true; exact Hk |
     apply Z.eqb_neq in Heq; apply Z.pow2_bits_false; exact Heq].
Qed.

Definition smp_bitk_lnot_guard (k : Z) : bool := 0 <=? k.

Theorem smp_bitk_lnot_sound :
  forall undef_bt x k,
    smp_bitk_lnot_guard k = true ->
    bittest_sem undef_bt (z_lnot x) k = negb (bittest_sem undef_bt x k).
Proof.
  intros undef_bt x k Hk; unfold smp_bitk_lnot_guard, bittest_sem, z_lnot in *.
  rewrite Hk; apply Z.leb_le in Hk; apply Z.lnot_spec; exact Hk.
Qed.

Theorem smp_bitk_land_sound :
  forall undef_bt x y k,
    smp_bitk_lnot_guard k = true ->
    bittest_sem undef_bt (z_land x y) k = bittest_sem undef_bt x k && bittest_sem undef_bt y k.
Proof.
  intros undef_bt x y k Hk; unfold smp_bitk_lnot_guard, bittest_sem, z_land in *.
  rewrite Hk; apply Z.land_spec.
Qed.

Theorem smp_bitk_lor_sound :
  forall undef_bt x y k,
    smp_bitk_lnot_guard k = true ->
    bittest_sem undef_bt (z_lor x y) k = bittest_sem undef_bt x k || bittest_sem undef_bt y k.
Proof.
  intros undef_bt x y k Hk; unfold smp_bitk_lnot_guard, bittest_sem, z_lor in *.
  rewrite Hk; apply Z.lor_spec.
Qed.

Theorem smp_bitk_lxor_sound :
  forall undef_bt x y k,
    smp_bitk_lnot_guard k = true ->
    bittest_sem undef_bt (z_lxor x y) k = xorb (bittest_sem undef_bt x k) (bittest_sem undef_bt y k).
Proof.
  intros undef_bt x y k Hk; unfold smp_bitk_lnot_guard, bittest_sem, z_lxor in *.
  rewrite Hk; apply Z.lxor_spec.
Qed.

(* 3.3 smp_eq_with_lsl_cst (Cint.ml:690-699) *)

Definition smp_eq_with_lsl_cst (se : sign_val) (a1 b1 : Z) : option bool :=
  if sign_ge_zero se then
    if ((0 <=? a1) && (b1 <? a1)) || ((a1 <=? 0) && (a1 <? b1)) then Some false else None
  else None.

Definition smp_eq_with_lsl_cst_upstream (se : sign_val) (a1 b1 : Z) : option bool :=
  if negb (sign_lt_zero se) then
    if ((0 <=? a1) && (b1 <? a1)) || ((a1 <=? 0) && (a1 <? b1)) then Some false else None
  else None.

Theorem smp_eq_with_lsl_cst_sound :
  forall undef se e a1 b1 b,
    sign_gamma se e ->
    smp_eq_with_lsl_cst se a1 b1 = Some b ->
    (lsl_sem undef a1 e =? b1) = b.
Proof.
  intros undef se e a1 b1 b Hgamma Hsmp; unfold smp_eq_with_lsl_cst in Hsmp.
  destruct (sign_ge_zero se) eqn:Hge; [| discriminate].
  destruct (((0 <=? a1) && (b1 <? a1)) || ((a1 <=? 0) && (a1 <? b1))) eqn:Hcond; [| discriminate].
  injection Hsmp as <-; pose proof (sign_gamma_ge_zero se e Hge Hgamma) as He.
  unfold lsl_sem; assert (He' : (0 <=? e) = true) by (apply Z.leb_le; exact He).
  rewrite He', Z.shiftl_mul_pow2 by exact He.
  assert (Hpow : 1 <= 2 ^ e) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  apply Z.eqb_neq; apply orb_true_iff in Hcond as [Hpos | Hneg];
    [apply andb_true_iff in Hpos as [Ha1 Hba]; apply Z.leb_le in Ha1; apply Z.ltb_lt in Hba; nia |
     apply andb_true_iff in Hneg as [Ha1 Hab]; apply Z.leb_le in Ha1; apply Z.ltb_lt in Hab; nia].
Qed.

(* 3.4 Overflow-safe constant shift folding (Cint.ml:538) *)

Definition shift_cap : Z := 1024.
Definition pow2_62 : Z := 4611686018427387904.

Lemma pow2_62_eq : pow2_62 = Z.pow 2 62.
Proof. reflexivity. Qed.

Inductive shift_eval_res : Type :=
| ShiftOk (v : Z)
| ShiftUnchanged
| ShiftOverflow.

Definition smp_shift_lsl_safe (c1 c2 : Z) : option Z :=
  if c2 <? 0 then None
  else if c1 =? 0 then Some 0
  else if c2 <=? shift_cap then Some (Z.shiftl c1 c2)
  else None.

Definition smp_shift_lsr_safe (c1 c2 : Z) : option Z :=
  if c2 <? 0 then None
  else if c1 =? 0 then Some 0
  else if c1 =? -1 then Some (-1)
  else if c2 <=? shift_cap then Some (Z.shiftr c1 c2)
  else if (0 <? c1) && (Z.log2 c1 <? c2) then Some 0
  else if (c1 <? -1) && (Z.log2 (Z.lnot c1) <? c2) then Some (-1)
  else None.

Definition smp_shift_lsl_upstream (c1 c2 : Z) : shift_eval_res :=
  if c2 <? 0 then ShiftUnchanged
  else if pow2_62 <=? c2 then ShiftOverflow
  else if c1 =? 0 then ShiftOk 0
  else if c2 <=? shift_cap then ShiftOk (Z.shiftl c1 c2)
  else ShiftOverflow.

Theorem smp_shift_lsl_safe_sound :
  forall undef c1 c2 r, smp_shift_lsl_safe c1 c2 = Some r -> lsl_sem undef c1 c2 = r.
Proof.
  intros undef c1 c2 r Hsmp; unfold smp_shift_lsl_safe in Hsmp.
  destruct (c2 <? 0) eqn:Hneg; [discriminate |]; apply Z.ltb_ge in Hneg.
  unfold lsl_sem; assert (Hc2 : (0 <=? c2) = true) by (apply Z.leb_le; lia); rewrite Hc2.
  destruct (c1 =? 0) eqn:Hz; [injection Hsmp as <-; apply Z.eqb_eq in Hz; subst; apply Z.shiftl_0_l |].
  destruct (c2 <=? shift_cap); [injection Hsmp as <-; reflexivity | discriminate].
Qed.

Theorem smp_shift_lsr_safe_sound :
  forall undef c1 c2 r, smp_shift_lsr_safe c1 c2 = Some r -> lsr_sem undef c1 c2 = r.
Proof.
  intros undef c1 c2 r Hsmp; unfold smp_shift_lsr_safe in Hsmp.
  destruct (c2 <? 0) eqn:Hneg; [discriminate |]; apply Z.ltb_ge in Hneg.
  unfold lsr_sem; assert (Hc2 : (0 <=? c2) = true) by (apply Z.leb_le; lia); rewrite Hc2.
  destruct (c1 =? 0) eqn:Hz; [injection Hsmp as <-; apply Z.eqb_eq in Hz; subst; apply Z.shiftr_0_l |].
  destruct (c1 =? -1) eqn:Hm1.
  { injection Hsmp as <-; apply Z.eqb_eq in Hm1; subst; apply Z.bits_inj'; intros k Hk.
    rewrite Z.shiftr_spec, !Z.bits_m1 by lia; reflexivity. }
  destruct (c2 <=? shift_cap); [injection Hsmp as <-; reflexivity |].
  destruct ((0 <? c1) && (Z.log2 c1 <? c2)) eqn:Hpos.
  { injection Hsmp as <-; apply andb_true_iff in Hpos as [Hc1 Hlog].
    apply Z.ltb_lt in Hc1; apply Z.ltb_lt in Hlog; apply Z.bits_inj'; intros k Hk.
    rewrite Z.shiftr_spec, Z.bits_0 by lia; apply Z.bits_above_log2; lia. }
  destruct ((c1 <? -1) && (Z.log2 (Z.lnot c1) <? c2)) eqn:Hneg1; [| discriminate].
  injection Hsmp as <-; apply andb_true_iff in Hneg1 as [Hc1 Hlog].
  apply Z.ltb_lt in Hc1; apply Z.ltb_lt in Hlog; apply Z.bits_inj'; intros k Hk.
  rewrite Z.shiftr_spec, Z.bits_m1 by lia.
  assert (Hnl : Z.testbit (Z.lnot c1) (k + c2) = false)
    by (apply Z.bits_above_log2; [unfold Z.lnot; lia | lia]).
  rewrite Z.lnot_spec in Hnl by lia.
  destruct (Z.testbit c1 (k + c2)); simpl in *; [reflexivity | discriminate].
Qed.

(* 3.5 Mask equality, land bound, and lsr equality / inequality rewrites *)

Definition smp_eq_with_land_mask (a2 b1 : Z) : option bool :=
  if negb (Z.land b1 (Z.lnot a2) =? 0) then Some false else None.

Theorem smp_eq_with_land_mask_sound :
  forall e a2 b1 b, smp_eq_with_land_mask a2 b1 = Some b -> (z_land e a2 =? b1) = b.
Proof.
  intros e a2 b1 b Hsmp; unfold smp_eq_with_land_mask in Hsmp.
  destruct (Z.land b1 (Z.lnot a2) =? 0) eqn:Hmask; simpl in Hsmp; [discriminate |].
  injection Hsmp as <-; apply Z.eqb_neq in Hmask; apply Z.eqb_neq.
  intro Heq; unfold z_land in Heq; subst b1; apply Hmask.
  rewrite <- Z.land_assoc, Z.land_lnot_diag, Z.land_0_r; reflexivity.
Qed.

Definition smp_leq_with_land (a1 b : Z) : bool := (0 <=? a1) && (a1 <=? b).

Theorem smp_leq_with_land_sound :
  forall a1 b e, smp_leq_with_land a1 b = true -> z_land a1 e <= b.
Proof.
  intros a1 b e Hsmp; unfold smp_leq_with_land in Hsmp.
  apply andb_true_iff in Hsmp as [Ha1 Hab]; apply Z.leb_le in Ha1; apply Z.leb_le in Hab.
  pose proof (z_land_nonneg_le_l a1 e Ha1) as [_ Hle]; lia.
Qed.

Definition smp_leq_with_lsr_lo (x a p : Z) : bool := Z.shiftl a p <=? x.
Definition smp_leq_with_lsr_hi (a y p : Z) : bool := a <? Z.shiftl (y + 1) p.
Definition smp_eq_with_lsr (e b1 a2 : Z) : bool :=
  (Z.shiftl b1 a2 <=? e) && (e <? Z.shiftl (b1 + 1) a2).

Theorem smp_leq_with_lsr_lo_sound :
  forall undef x a p, 0 <= p -> (a <=? lsr_sem undef x p) = smp_leq_with_lsr_lo x a p.
Proof.
  intros undef x a p Hp; unfold lsr_sem, smp_leq_with_lsr_lo.
  assert (Hp' : (0 <=? p) = true) by (apply Z.leb_le; exact Hp).
  rewrite Hp', Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by exact Hp.
  assert (Hpow : 0 < 2 ^ p) by (apply Z.pow_pos_nonneg; lia).
  apply eq_true_iff_eq; rewrite !Z.leb_le.
  pose proof (Z.div_mod x (2 ^ p) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x (2 ^ p) Hpow) as Hmb.
  split; intro H; [nia |].
  assert (Hdiv : (a * 2 ^ p) / 2 ^ p <= x / 2 ^ p) by (apply Z.div_le_mono; lia).
  rewrite Z.div_mul in Hdiv by lia; exact Hdiv.
Qed.

Theorem smp_leq_with_lsr_hi_sound :
  forall undef a y p, 0 <= p -> (lsr_sem undef a p <=? y) = smp_leq_with_lsr_hi a y p.
Proof.
  intros undef a y p Hp; unfold lsr_sem, smp_leq_with_lsr_hi.
  assert (Hp' : (0 <=? p) = true) by (apply Z.leb_le; exact Hp).
  rewrite Hp', Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by exact Hp.
  assert (Hpow : 0 < 2 ^ p) by (apply Z.pow_pos_nonneg; lia).
  apply eq_true_iff_eq; rewrite Z.leb_le, Z.ltb_lt.
  pose proof (Z.div_mod a (2 ^ p) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound a (2 ^ p) Hpow) as Hmb; split; intro H; nia.
Qed.

Theorem smp_eq_with_lsr_sound :
  forall undef e b1 a2, 0 <= a2 -> (lsr_sem undef e a2 =? b1) = smp_eq_with_lsr e b1 a2.
Proof.
  intros undef e b1 a2 Ha2.
  pose proof (smp_leq_with_lsr_lo_sound undef e b1 a2 Ha2) as Hlo.
  pose proof (smp_leq_with_lsr_hi_sound undef e b1 a2 Ha2) as Hhi.
  unfold smp_eq_with_lsr, smp_leq_with_lsr_lo, smp_leq_with_lsr_hi in *.
  rewrite <- Hlo, <- Hhi; apply eq_true_iff_eq; rewrite andb_true_iff, Z.eqb_eq, !Z.leb_le; lia.
Qed.

(* 3.6 to_uint / is_uint bitwise rewrites *)

Definition to_uint_land_rewrite (n x y : Z) : Z := z_land (to_uint n x) (to_uint n y).
Definition to_uint_lor_rewrite (n x y : Z) : Z := z_lor (to_uint n x) (to_uint n y).
Definition to_uint_lnot_rewrite (n x : Z) : Z :=
  if n <=? 0 then 0 else (Z.pow 2 n - 1) - to_uint n x.
Definition is_uint_lor_rewrite (n x y : Z) : bool := is_uint_b n x && is_uint_b n y.

Theorem to_uint_land_rewrite_sound :
  forall n x y, to_uint n (z_land x y) = to_uint_land_rewrite n x y.
Proof.
  intros n x y; unfold to_uint_land_rewrite; destruct (n <=? 0) eqn:Hn.
  - unfold to_uint, z_land; rewrite Hn; reflexivity.
  - apply Z.leb_gt in Hn; apply Z.bits_inj'; intros k Hk; unfold z_land.
    rewrite to_uint_testbit, !Z.land_spec, !to_uint_testbit by lia; destruct (k <? n); reflexivity.
Qed.

Theorem is_uint_land_sound :
  forall n x y, 0 <= n -> is_uint n x -> is_uint n (z_land x y).
Proof.
  intros n x y Hn [Hx0 Hx1]; pose proof (z_land_nonneg_le_l x y Hx0); unfold is_uint; lia.
Qed.

Theorem to_uint_land_absorb_l_sound :
  forall n x y, 0 <= n -> is_uint n x -> to_uint n (z_land x y) = z_land x y.
Proof.
  intros n x y Hn Hx; apply to_uint_id; [exact Hn | apply is_uint_land_sound; assumption].
Qed.

Theorem to_uint_lor_rewrite_sound :
  forall n x y, to_uint n (z_lor x y) = to_uint_lor_rewrite n x y.
Proof.
  intros n x y; unfold to_uint_lor_rewrite; destruct (n <=? 0) eqn:Hn.
  - unfold to_uint, z_lor; rewrite Hn; reflexivity.
  - apply Z.leb_gt in Hn; apply Z.bits_inj'; intros k Hk; unfold z_lor.
    rewrite to_uint_testbit, !Z.lor_spec, !to_uint_testbit by lia; destruct (k <? n); reflexivity.
Qed.

Theorem to_uint_lnot_rewrite_sound :
  forall n x, to_uint n (z_lnot x) = to_uint_lnot_rewrite n x.
Proof.
  intros n x; unfold to_uint_lnot_rewrite; destruct (n <=? 0) eqn:Hn.
  - unfold to_uint; rewrite Hn; reflexivity.
  - apply Z.leb_gt in Hn; rewrite !to_uint_eq_mod by lia.
    assert (Hpow : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_mod x (2 ^ n) ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound x (2 ^ n) Hpow) as Hmb.
    symmetry; apply Z.mod_unique_pos with (q := - (x / 2 ^ n) - 1);
      [lia | unfold z_lnot, Z.lnot; lia].
Qed.

Theorem is_uint_lor_rewrite_sound :
  forall n x y, is_uint_b n (z_lor x y) = is_uint_lor_rewrite n x y.
Proof.
  intros n x y; unfold is_uint_lor_rewrite; destruct (n <? 0) eqn:Hn.
  - apply Z.ltb_lt in Hn; unfold is_uint_b; rewrite Z.pow_neg_r by exact Hn.
    destruct (0 <=? z_lor x y) eqn:H0, (0 <=? x) eqn:Hx, (0 <=? y) eqn:Hy; simpl;
      repeat match goal with
      | [ H : (0 <=? ?v) = true |- context[?v <? 0] ] =>
        let Hlt := fresh in
        assert (Hlt : (v <? 0) = false) by (apply Z.leb_le in H; apply Z.ltb_ge; lia);
        rewrite Hlt
      end; simpl; reflexivity.
  - apply Z.ltb_ge in Hn; apply eq_true_iff_eq; rewrite andb_true_iff, !is_uint_b_spec; split.
    + intros Hlor; split; apply is_uint_from_testbit; try exact Hn; intros k Hk;
        pose proof (is_uint_testbit_above n (z_lor x y) k Hn Hlor Hk) as Hbit;
        unfold z_lor in Hbit; rewrite Z.lor_spec in Hbit; apply orb_false_iff in Hbit; tauto.
    + intros [Hx Hy]; apply is_uint_from_testbit; [exact Hn | intros k Hk].
      unfold z_lor; rewrite Z.lor_spec, (is_uint_testbit_above n x k Hn Hx Hk),
        (is_uint_testbit_above n y k Hn Hy Hk); reflexivity.
Qed.

(* 3.7 TacBitrange.land_leq (TacBitrange.ml:55,61,65) *)

Definition list_land (es : list Z) : Z := fold_right z_land (-1) es.

Definition tac_bitrange_land_leq (es : list Z) (n : Z) : bool :=
  match es with
  | nil => false
  | _ :: _ =>
    if n <? 0 then forallb (fun e => e <=? n) es
    else if n =? 0 then forallb (fun e => e <? 0) es || existsb (fun e => e =? 0) es
    else existsb (fun e => (0 <=? e) && (e <=? n)) es || forallb (fun e => e <? 0) es
  end.

Definition tac_bitrange_land_leq_upstream (es : list Z) (n : Z) : bool :=
  match es with
  | nil => false
  | _ :: _ =>
    if n <=? 0 then existsb (fun e => e <=? n) es
    else existsb (fun e => (0 <=? e) && (e <=? n)) es
  end.

Lemma list_land_all_le_neg :
  forall es n, es <> nil -> n < 0 -> forallb (fun e => e <=? n) es = true -> list_land es <= n.
Proof.
  induction es as [| e rest IH]; intros n Hne Hn Hall; [contradiction |].
  simpl in Hall; apply andb_true_iff in Hall as [He Hrest]; apply Z.leb_le in He.
  destruct rest as [| e' rest'].
  - simpl; unfold z_land; rewrite Z.land_m1_r; exact He.
  - assert (Hrne : e' :: rest' <> nil) by discriminate.
    specialize (IH n Hrne Hn Hrest).
    pose proof (z_land_neg_le_l e (list_land (e' :: rest')) ltac:(lia) ltac:(lia)) as Hle.
    unfold list_land in *; simpl in *; lia.
Qed.

Lemma list_land_all_lt_zero :
  forall es, es <> nil -> forallb (fun e => e <? 0) es = true -> list_land es < 0.
Proof.
  intros es Hne Hall.
  assert (Hle : forallb (fun e => e <=? -1) es = true).
  { apply forallb_forall; intros e Hin; rewrite forallb_forall in Hall.
    specialize (Hall e Hin); apply Z.ltb_lt in Hall; apply Z.leb_le; lia. }
  pose proof (list_land_all_le_neg es (-1) Hne ltac:(lia) Hle); lia.
Qed.

Lemma list_land_exists_nonneg_le :
  forall es n, existsb (fun e => (0 <=? e) && (e <=? n)) es = true -> list_land es <= n.
Proof.
  induction es as [| e rest IH]; intros n Hex; [simpl in Hex; discriminate |].
  simpl in Hex; apply orb_true_iff in Hex as [He | Hrest].
  - apply andb_true_iff in He as [He0 Hen]; apply Z.leb_le in He0; apply Z.leb_le in Hen.
    simpl; pose proof (z_land_nonneg_le_l e (list_land rest) He0) as [_ Hle]; lia.
  - simpl; specialize (IH n Hrest).
    assert (Hnonneg : 0 <= list_land rest).
    { clear IH; induction rest as [| r rs IHr]; [simpl in Hrest; discriminate |].
      simpl in Hrest; apply orb_true_iff in Hrest as [Hr | Hrs].
      - apply andb_true_iff in Hr as [Hr0 _]; apply Z.leb_le in Hr0.
        simpl; unfold z_land; apply Z.land_nonneg; left; exact Hr0.
      - simpl; unfold z_land; apply Z.land_nonneg; right; apply IHr; exact Hrs. }
    unfold z_land; rewrite Z.land_comm.
    pose proof (z_land_nonneg_le_l (list_land rest) e Hnonneg) as [_ Hle]; unfold z_land in Hle; lia.
Qed.

Lemma list_land_exists_zero :
  forall es, existsb (fun e => e =? 0) es = true -> list_land es = 0.
Proof.
  induction es as [| e rest IH]; intros Hex; [simpl in Hex; discriminate |].
  simpl in Hex; unfold list_land in *; simpl in *; apply orb_true_iff in Hex as [He | Hrest].
  - apply Z.eqb_eq in He; subst; unfold z_land; apply Z.land_0_l.
  - rewrite (IH Hrest); unfold z_land; apply Z.land_0_r.
Qed.

Theorem tac_bitrange_land_leq_sound :
  forall es n, tac_bitrange_land_leq es n = true -> list_land es <= n.
Proof.
  intros es n Htac; destruct es as [| e rest]; [simpl in Htac; discriminate |].
  assert (Hne : e :: rest <> nil) by discriminate; simpl in Htac.
  destruct (n <? 0) eqn:Hlt; [apply Z.ltb_lt in Hlt; apply list_land_all_le_neg; assumption |].
  destruct (n =? 0) eqn:Hz.
  - apply Z.eqb_eq in Hz; subst; apply orb_true_iff in Htac as [Hall | Hex];
      [pose proof (list_land_all_lt_zero (e :: rest) Hne Hall) |
       pose proof (list_land_exists_zero (e :: rest) Hex)]; lia.
  - apply Z.ltb_ge in Hlt; apply orb_true_iff in Htac as [Hex | Hall];
      [apply list_land_exists_nonneg_le; exact Hex |
       pose proof (list_land_all_lt_zero (e :: rest) Hne Hall); lia].
Qed.

(* ========================================================================= *)
(* 4. Masks 3-Valued Bitmask Domain                                          *)
(* ========================================================================= *)

Record bw_mask : Type := mk_mask {
  bm_set : Z;
  bm_unset : Z
}.

Definition mask_wf (m : bw_mask) : Prop :=
  Z.land (bm_set m) (bm_unset m) = 0.

Definition mask_gamma (m : bw_mask) (x : Z) : Prop :=
  Z.land x (bm_set m) = bm_set m /\ Z.land x (bm_unset m) = 0.

Lemma mask_wf_bits :
  forall m, mask_wf m <->
    (forall k, 0 <= k -> Z.testbit (bm_set m) k && Z.testbit (bm_unset m) k = false).
Proof.
  intros m; unfold mask_wf; split.
  - intros Hwf k Hk; pose proof (f_equal (fun v => Z.testbit v k) Hwf) as Hb.
    cbn beta in Hb; rewrite Z.land_spec, Z.bits_0 in Hb by exact Hk; exact Hb.
  - intros Hbits; apply Z.bits_inj'; intros k Hk.
    rewrite Z.land_spec, Z.bits_0 by exact Hk; apply Hbits; exact Hk.
Qed.

Lemma mask_gamma_bits :
  forall m x, mask_gamma m x <->
    (forall k, 0 <= k ->
      (Z.testbit (bm_set m) k = true -> Z.testbit x k = true) /\
      (Z.testbit (bm_unset m) k = true -> Z.testbit x k = false)).
Proof.
  intros m x; unfold mask_gamma; split.
  - intros [Hset Hunset] k Hk.
    pose proof (f_equal (fun v => Z.testbit v k) Hset) as Hs.
    pose proof (f_equal (fun v => Z.testbit v k) Hunset) as Hu.
    cbn beta in Hs, Hu; rewrite Z.land_spec in Hs, Hu; rewrite Z.bits_0 in Hu by exact Hk.
    split; intro Hb; rewrite Hb in *; destruct (Z.testbit x k); simpl in *; congruence.
  - intros Hbits; split; apply Z.bits_inj'; intros k Hk.
    + rewrite Z.land_spec; specialize (Hbits k Hk) as [Hs _].
      destruct (Z.testbit (bm_set m) k); [rewrite (Hs eq_refl); reflexivity | apply andb_false_r].
    + rewrite Z.land_spec, Z.bits_0 by exact Hk; specialize (Hbits k Hk) as [_ Hu].
      destruct (Z.testbit (bm_unset m) k); [rewrite (Hu eq_refl); reflexivity | apply andb_false_r].
Qed.

Definition mask_top : bw_mask := mk_mask 0 0.
Definition mask_const (c : Z) : bw_mask := mk_mask c (Z.lnot c).

Definition mask_lnot (m : bw_mask) : bw_mask := mk_mask (bm_unset m) (bm_set m).

Definition mask_land (m1 m2 : bw_mask) : bw_mask :=
  mk_mask (Z.land (bm_set m1) (bm_set m2)) (Z.lor (bm_unset m1) (bm_unset m2)).

Definition mask_lor (m1 m2 : bw_mask) : bw_mask :=
  mk_mask (Z.lor (bm_set m1) (bm_set m2)) (Z.land (bm_unset m1) (bm_unset m2)).

Definition mask_lxor (m1 m2 : bw_mask) : bw_mask :=
  mk_mask
    (Z.lor (Z.land (bm_set m1) (bm_unset m2)) (Z.land (bm_unset m1) (bm_set m2)))
    (Z.lor (Z.land (bm_set m1) (bm_set m2)) (Z.land (bm_unset m1) (bm_unset m2))).

Definition mask_to_uint (n : Z) (m : bw_mask) : bw_mask :=
  if n <=? 0 then mk_mask 0 (-1)
  else if n <=? shift_cap then
    mk_mask (Z.land (bm_set m) (Z.ones n)) (Z.lor (bm_unset m) (Z.lnot (Z.ones n)))
  else mask_top.

Definition mask_bittest (m : bw_mask) (k : Z) : option bool :=
  if k <? 0 then None
  else if Z.testbit (bm_set m) k then Some true
  else if Z.testbit (bm_unset m) k then Some false
  else None.

(* Well-formedness theorems *)

Theorem mask_top_wf : mask_wf mask_top.
Proof. unfold mask_wf, mask_top; simpl; reflexivity. Qed.

Theorem mask_const_wf : forall c, mask_wf (mask_const c).
Proof. intro c; unfold mask_wf, mask_const; simpl; apply Z.land_lnot_diag. Qed.

Theorem mask_lnot_wf : forall m, mask_wf m -> mask_wf (mask_lnot m).
Proof. intros m Hwf; unfold mask_wf, mask_lnot in *; simpl; rewrite Z.land_comm; exact Hwf. Qed.

Theorem mask_land_wf : forall m1 m2, mask_wf m1 -> mask_wf m2 -> mask_wf (mask_land m1 m2).
Proof.
  intros m1 m2 H1 H2; rewrite mask_wf_bits in *; intros k Hk.
  specialize (H1 k Hk); specialize (H2 k Hk); simpl; rewrite Z.land_spec, Z.lor_spec.
  destruct (Z.testbit (bm_set m1) k), (Z.testbit (bm_unset m1) k),
           (Z.testbit (bm_set m2) k), (Z.testbit (bm_unset m2) k);
    simpl in *; try discriminate; reflexivity.
Qed.

Theorem mask_lor_wf : forall m1 m2, mask_wf m1 -> mask_wf m2 -> mask_wf (mask_lor m1 m2).
Proof.
  intros m1 m2 H1 H2; rewrite mask_wf_bits in *; intros k Hk.
  specialize (H1 k Hk); specialize (H2 k Hk); simpl; rewrite Z.lor_spec, Z.land_spec.
  destruct (Z.testbit (bm_set m1) k), (Z.testbit (bm_unset m1) k),
           (Z.testbit (bm_set m2) k), (Z.testbit (bm_unset m2) k);
    simpl in *; try discriminate; reflexivity.
Qed.

Theorem mask_lxor_wf : forall m1 m2, mask_wf m1 -> mask_wf m2 -> mask_wf (mask_lxor m1 m2).
Proof.
  intros m1 m2 H1 H2; rewrite mask_wf_bits in *; intros k Hk.
  specialize (H1 k Hk); specialize (H2 k Hk); simpl; rewrite !Z.lor_spec, !Z.land_spec.
  destruct (Z.testbit (bm_set m1) k), (Z.testbit (bm_unset m1) k),
           (Z.testbit (bm_set m2) k), (Z.testbit (bm_unset m2) k);
    simpl in *; try discriminate; reflexivity.
Qed.

Theorem mask_to_uint_wf : forall n m, mask_wf m -> mask_wf (mask_to_uint n m).
Proof.
  intros n m Hwf; unfold mask_to_uint; destruct (n <=? 0) eqn:Hn0; [unfold mask_wf; reflexivity |].
  destruct (n <=? shift_cap); [| apply mask_top_wf].
  apply Z.leb_gt in Hn0; rewrite mask_wf_bits in *; intros k Hk; specialize (Hwf k Hk).
  simpl; rewrite Z.land_spec, Z.lor_spec, Z.lnot_spec by exact Hk.
  destruct (Z.testbit (Z.ones n) k), (Z.testbit (bm_set m) k), (Z.testbit (bm_unset m) k);
    simpl in *; try discriminate; reflexivity.
Qed.

(* Soundness theorems *)

Theorem mask_top_sound : forall x, mask_gamma mask_top x.
Proof. intro x; unfold mask_gamma, mask_top; simpl; rewrite !Z.land_0_r; split; reflexivity. Qed.

Theorem mask_const_sound : forall c, mask_gamma (mask_const c) c.
Proof. intro c; unfold mask_gamma, mask_const; simpl; split; [apply Z.land_diag | apply Z.land_lnot_diag]. Qed.

Theorem mask_lnot_sound : forall m x, mask_gamma m x -> mask_gamma (mask_lnot m) (z_lnot x).
Proof.
  intros m x Hx; rewrite mask_gamma_bits in *; intros k Hk; specialize (Hx k Hk) as [Hs Hu].
  simpl; unfold z_lnot; rewrite Z.lnot_spec by exact Hk.
  split; intro Hb; [rewrite (Hu Hb) | rewrite (Hs Hb)]; reflexivity.
Qed.

Theorem mask_land_sound :
  forall m1 m2 x y, mask_gamma m1 x -> mask_gamma m2 y -> mask_gamma (mask_land m1 m2) (z_land x y).
Proof.
  intros m1 m2 x y Hx Hy; rewrite mask_gamma_bits in *; intros k Hk.
  specialize (Hx k Hk) as [Hs1 Hu1]; specialize (Hy k Hk) as [Hs2 Hu2].
  simpl; unfold z_land; rewrite !Z.land_spec, Z.lor_spec; split; intro Hb.
  - apply andb_true_iff in Hb as [H1 H2]; rewrite (Hs1 H1), (Hs2 H2); reflexivity.
  - apply orb_true_iff in Hb as [H1 | H2];
      [rewrite (Hu1 H1) | rewrite (Hu2 H2), andb_false_r]; reflexivity.
Qed.

Theorem mask_lor_sound :
  forall m1 m2 x y, mask_gamma m1 x -> mask_gamma m2 y -> mask_gamma (mask_lor m1 m2) (z_lor x y).
Proof.
  intros m1 m2 x y Hx Hy; rewrite mask_gamma_bits in *; intros k Hk.
  specialize (Hx k Hk) as [Hs1 Hu1]; specialize (Hy k Hk) as [Hs2 Hu2].
  simpl; unfold z_lor; rewrite !Z.lor_spec, Z.land_spec; split; intro Hb.
  - apply orb_true_iff in Hb as [H1 | H2];
      [rewrite (Hs1 H1) | rewrite (Hs2 H2), orb_true_r]; reflexivity.
  - apply andb_true_iff in Hb as [H1 H2]; rewrite (Hu1 H1), (Hu2 H2); reflexivity.
Qed.

Theorem mask_lxor_sound :
  forall m1 m2 x y, mask_gamma m1 x -> mask_gamma m2 y -> mask_gamma (mask_lxor m1 m2) (z_lxor x y).
Proof.
  intros m1 m2 x y Hx Hy; rewrite mask_gamma_bits in *; intros k Hk.
  specialize (Hx k Hk) as [Hs1 Hu1]; specialize (Hy k Hk) as [Hs2 Hu2].
  simpl; unfold z_lxor; rewrite Z.lxor_spec, !Z.lor_spec, !Z.land_spec; split; intro Hb;
    apply orb_true_iff in Hb as [H1 | H2].
  - apply andb_true_iff in H1 as [Ha Hb']; rewrite (Hs1 Ha), (Hu2 Hb'); reflexivity.
  - apply andb_true_iff in H2 as [Ha Hb']; rewrite (Hu1 Ha), (Hs2 Hb'); reflexivity.
  - apply andb_true_iff in H1 as [Ha Hb']; rewrite (Hs1 Ha), (Hs2 Hb'); reflexivity.
  - apply andb_true_iff in H2 as [Ha Hb']; rewrite (Hu1 Ha), (Hu2 Hb'); reflexivity.
Qed.

Theorem mask_to_uint_sound :
  forall n m x, mask_gamma m x -> mask_gamma (mask_to_uint n m) (to_uint n x).
Proof.
  intros n m x Hx; unfold mask_to_uint; destruct (n <=? 0) eqn:Hn0.
  - unfold to_uint; rewrite Hn0; unfold mask_gamma; simpl; split; reflexivity.
  - destruct (n <=? shift_cap); [| apply mask_top_sound].
    apply Z.leb_gt in Hn0; rewrite mask_gamma_bits in *; intros k Hk.
    specialize (Hx k Hk) as [Hs Hu]; simpl; rewrite to_uint_testbit by lia.
    rewrite Z.land_spec, Z.lor_spec, Z.lnot_spec by exact Hk.
    destruct (k <? n) eqn:Hkn.
    + apply Z.ltb_lt in Hkn; rewrite Z.ones_spec_low by lia; simpl.
      rewrite andb_true_r, orb_false_r; split; [exact Hs | exact Hu].
    + apply Z.ltb_ge in Hkn; rewrite Z.ones_spec_high by lia; simpl.
      rewrite andb_false_r, orb_true_r; split; [discriminate | intros _; reflexivity].
Qed.

Theorem mask_bittest_sound :
  forall undef_bt m x k b,
    mask_gamma m x -> mask_bittest m k = Some b -> bittest_sem undef_bt x k = b.
Proof.
  intros undef_bt m x k b Hx Hbt; unfold mask_bittest in Hbt.
  destruct (k <? 0) eqn:Hneg; [discriminate |]; apply Z.ltb_ge in Hneg.
  unfold bittest_sem; assert (Hk : (0 <=? k) = true) by (apply Z.leb_le; exact Hneg); rewrite Hk.
  rewrite mask_gamma_bits in Hx; specialize (Hx k Hneg) as [Hs Hu].
  destruct (Z.testbit (bm_set m) k); [injection Hbt as <-; apply Hs; reflexivity |].
  destruct (Z.testbit (bm_unset m) k); [injection Hbt as <-; apply Hu; reflexivity | discriminate].
Qed.
