From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers.
From IvalVerified Require Import IvalSpec IvalLattice IvalExtended IvalReduce IvalCompCertBridge.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified IntValExt.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** IntValBitwise.v: Verified bit-by-bit Int_val bitwise binary operators     *)
(**   ([iv_bitwise_and_precise], [iv_bitwise_or_precise],                     *)
(**    [iv_bitwise_xor_precise]) matching Frama-C [Int_val.BitwiseOperator]   *)
(**   (int_val.ml:656-1000, Trap #8).                                         *)
(**                                                                           *)
(** 100% discrete (zero Reals axioms, zero custom axioms, zero assert false). *)
(** Includes CompCert 3.18 bridges for [Int.and], [Int.or], [Int.xor].        *)
(** ========================================================================= *)

(** ========================================================================= *)
(** Section 1: Bit lattice and bitwise operator algebra                       *)
(** ========================================================================= *)

Inductive bit_value : Type :=
| BOff
| BOn
| BBoth.

Definition bit_gamma (bv : bit_value) (b : bool) : Prop :=
  match bv with
  | BOff => b = false
  | BOn => b = true
  | BBoth => Logic.True
  end.

Definition bit_eqb (b1 b2 : bit_value) : bool :=
  match b1, b2 with
  | BOff, BOff | BOn, BOn | BBoth, BBoth => true
  | _, _ => false
  end.

Definition bit_union (b1 b2 : bit_value) : bit_value :=
  if bit_eqb b1 b2 then b1 else BBoth.

Definition bit_not (b : bit_value) : bit_value :=
  match b with
  | BOn => BOff
  | BOff => BOn
  | BBoth => BBoth
  end.

Lemma bit_union_sound_l : forall b1 b2 x,
  bit_gamma b1 x -> bit_gamma (bit_union b1 b2) x.
Proof. intros [] [] x H; simpl in *; auto. Qed.

Lemma bit_union_sound_r : forall b1 b2 x,
  bit_gamma b2 x -> bit_gamma (bit_union b1 b2) x.
Proof. intros [] [] x H; simpl in *; auto. Qed.

Inductive bw_op : Type :=
| BWAnd
| BWOr
| BWXor.

Definition bw_concrete (op : bw_op) (x y : Z) : Z :=
  match op with
  | BWAnd => Z.land x y
  | BWOr => Z.lor x y
  | BWXor => Z.lxor x y
  end.

Definition bw_bool (op : bw_op) (b1 b2 : bool) : bool :=
  match op with
  | BWAnd => andb b1 b2
  | BWOr => orb b1 b2
  | BWXor => xorb b1 b2
  end.

Lemma bw_testbit_spec : forall op x y k,
  0 <= k ->
  Z.testbit (bw_concrete op x y) k = bw_bool op (Z.testbit x k) (Z.testbit y k).
Proof.
  intros [] x y k Hk; simpl.
  - apply Z.land_spec.
  - apply Z.lor_spec.
  - apply Z.lxor_spec.
Qed.

Definition bw_forward (op : bw_op) (v1 v2 : bit_value) : bit_value :=
  match op with
  | BWAnd =>
      match v1, v2 with
      | BOff, _ | _, BOff => BOff
      | BOn, v => v
      | BBoth, _ => BBoth
      end
  | BWOr =>
      match v1, v2 with
      | BOn, _ | _, BOn => BOn
      | BOff, v => v
      | BBoth, _ => BBoth
      end
  | BWXor =>
      match v1 with
      | BBoth => BBoth
      | BOff => v2
      | BOn => bit_not v2
      end
  end.

Definition bw_backward (op : bw_op) (other : bit_value) (target : bool) : bit_value :=
  match op, target with
  | BWAnd, false =>
      match other with
      | BOn => BOff
      | BOff | BBoth => BBoth
      end
  | BWAnd, true => BOn
  | BWOr, false => BOff
  | BWOr, true =>
      match other with
      | BOff => BOn
      | BOn | BBoth => BBoth
      end
  | BWXor, false => other
  | BWXor, true => bit_not other
  end.

Lemma bw_forward_sound : forall op v1 v2 b1 b2,
  bit_gamma v1 b1 -> bit_gamma v2 b2 ->
  bit_gamma (bw_forward op v1 v2) (bw_bool op b1 b2).
Proof.
  intros [] [] [] [] [] H1 H2; simpl in *; subst; try reflexivity; try exact I; discriminate.
Qed.

Lemma bw_backward_sound_l : forall op v2 b1 b2 target,
  bit_gamma v2 b2 ->
  bw_bool op b1 b2 = target ->
  bit_gamma (bw_backward op v2 target) b1.
Proof.
  intros [] [] [] [] [] H2 Hres; simpl in *; subst; try reflexivity; try exact I; discriminate.
Qed.

Lemma bw_backward_sound_r : forall op v1 b1 b2 target,
  bit_gamma v1 b1 ->
  bw_bool op b1 b2 = target ->
  bit_gamma (bw_backward op v1 target) b2.
Proof.
  intros [] [] [] [] [] H1 Hres; simpl in *; subst; try reflexivity; try exact I; discriminate.
Qed.

(** ========================================================================= *)
(** Section 2: Two's-complement bit-width & shift lemmas                      *)
(** ========================================================================= *)

Definition z_sign_bits (x : Z) : Z :=
  if Z.eqb x 0 then 0
  else if Z.ltb 0 x then Z.log2 x + 1
  else if Z.eqb x (-1) then 0
  else Z.log2 (- x - 1) + 1.

Lemma z_sign_bits_nonneg : forall x, 0 <= z_sign_bits x.
Proof.
  intro x. unfold z_sign_bits.
  destruct (Z.eqb_spec x 0); [lia |].
  destruct (Z.ltb_spec 0 x); [pose proof (Z.log2_nonneg x); lia |].
  destruct (Z.eqb_spec x (-1)); [lia |].
  pose proof (Z.log2_nonneg (- x - 1)). lia.
Qed.

Lemma z_testbit_above_sign_bits : forall x k,
  z_sign_bits x <= k ->
  Z.testbit x k = Z.ltb x 0.
Proof.
  intros x k Hk.
  pose proof (z_sign_bits_nonneg x) as Hs0.
  unfold z_sign_bits in Hk.
  destruct (Z.eqb_spec x 0) as [-> | Hnz].
  - rewrite Z.bits_0. reflexivity.
  - destruct (Z.ltb_spec 0 x) as [Hpos | Hnpos].
    + rewrite (proj2 (Z.ltb_ge x 0) ltac:(lia)).
      apply Z.bits_above_log2; lia.
    + destruct (Z.eqb_spec x (-1)) as [-> | Hnm1].
      * replace (-1) with (Z.lnot 0) by reflexivity.
        rewrite Z.lnot_spec by lia. rewrite Z.bits_0. reflexivity.
      * rewrite (proj2 (Z.ltb_lt x 0) ltac:(lia)).
        pose proof (Z.log2_nonneg (- x - 1)).
        replace x with (Z.lnot (- x - 1)) by (unfold Z.lnot; lia).
        rewrite Z.lnot_spec by lia.
        rewrite Z.bits_above_log2 by lia. reflexivity.
Qed.

Lemma bw_sign_bit : forall op x y,
  Z.ltb (bw_concrete op x y) 0 = bw_bool op (Z.ltb x 0) (Z.ltb y 0).
Proof.
  intros op x y.
  set (k := Z.max (z_sign_bits (bw_concrete op x y))
                  (Z.max (z_sign_bits x) (z_sign_bits y))).
  pose proof (z_sign_bits_nonneg x) as Hx0.
  assert (Hk0 : 0 <= k) by (unfold k; lia).
  rewrite <- (z_testbit_above_sign_bits (bw_concrete op x y) k ltac:(unfold k; lia)).
  rewrite <- (z_testbit_above_sign_bits x k ltac:(unfold k; lia)).
  rewrite <- (z_testbit_above_sign_bits y k ltac:(unfold k; lia)).
  apply bw_testbit_spec. exact Hk0.
Qed.

Lemma z_shiftr_step : forall x k,
  0 <= k ->
  Z.shiftr x k = 2 * Z.shiftr x (k + 1) + (if Z.testbit x k then 1 else 0).
Proof.
  intros x k Hk.
  rewrite !Z.shiftr_div_pow2 by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
  rewrite <- Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod (x / 2 ^ k) 2 ltac:(lia)) as Hdm.
  assert (Hbit : Z.testbit x k = Z.odd (x / 2 ^ k)).
  { rewrite <- Z.shiftr_div_pow2 by exact Hk.
    rewrite <- Z.bit0_odd, Z.shiftr_spec by lia.
    rewrite Z.add_0_l. reflexivity. }
  rewrite Hbit.
  destruct (Z.odd (x / 2 ^ k)) eqn:Hodd.
  - apply Z.odd_spec in Hodd. destruct Hodd as [q Hq].
    assert (Hdiv2 : (x / 2 ^ k) / 2 = q)
      by (rewrite Hq; replace (2 * q + 1) with (q * 2 + 1) by lia; rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
    lia.
  - assert (Hev : Z.even (x / 2 ^ k) = true) by (rewrite <- Z.negb_odd, Hodd; reflexivity).
    apply Z.even_spec in Hev. destruct Hev as [q Hq].
    assert (Hdiv2 : (x / 2 ^ k) / 2 = q)
      by (rewrite Hq; replace (2 * q) with (q * 2) by lia; rewrite Z.div_mul by lia; reflexivity).
    lia.
Qed.

Lemma z_shiftr_above_sign_bits : forall x n,
  0 <= n -> z_sign_bits x <= n ->
  Z.shiftr x n = if Z.ltb x 0 then -1 else 0.
Proof.
  intros x n Hn Hsb.
  apply Z.bits_inj'. intros j Hj.
  rewrite Z.shiftr_spec by exact Hj.
  rewrite z_testbit_above_sign_bits by lia.
  destruct (Z.ltb x 0).
  - replace (-1) with (Z.lnot 0) by reflexivity.
    rewrite Z.lnot_spec by exact Hj. rewrite Z.bits_0. reflexivity.
  - rewrite Z.bits_0. reflexivity.
Qed.

Lemma z_shiftr_lor_pow2 : forall acc k,
  0 <= k ->
  Z.testbit acc k = false ->
  Z.shiftr (Z.lor acc (Z.shiftl 1 k)) k = Z.shiftr acc k + 1.
Proof.
  intros acc k Hk Hbit.
  rewrite (z_shiftr_step (Z.lor acc (Z.shiftl 1 k)) k Hk).
  rewrite (z_shiftr_step acc k Hk).
  rewrite Hbit.
  assert (Htb : Z.testbit (Z.lor acc (Z.shiftl 1 k)) k = true).
  { rewrite Z.lor_spec, Z.shiftl_1_l, Z.pow2_bits_true by exact Hk.
    apply orb_true_r. }
  rewrite Htb.
  assert (Hhi : Z.shiftr (Z.lor acc (Z.shiftl 1 k)) (k + 1) = Z.shiftr acc (k + 1)).
  { apply Z.bits_inj'. intros j Hj.
    rewrite !Z.shiftr_spec by exact Hj.
    rewrite Z.lor_spec, Z.shiftl_1_l, Z.pow2_bits_eqb by exact Hk.
    destruct (Z.eqb_spec k (j + (k + 1))); [lia | apply orb_false_r]. }
  rewrite Hhi. lia.
Qed.

Lemma z_testbit_lor_pow2_lt : forall acc k j,
  0 <= j < k ->
  Z.testbit (Z.lor acc (Z.shiftl 1 k)) j = Z.testbit acc j.
Proof.
  intros acc k j [Hj Hjk].
  rewrite Z.lor_spec, Z.shiftl_1_l, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec k j); [lia | apply orb_false_r].
Qed.

Lemma z_testbit_neg_pow2_lt : forall sz j,
  0 <= j < sz ->
  Z.testbit (- Z.shiftl 1 sz) j = false.
Proof.
  intros sz j [Hj Hjsz].
  rewrite Z.shiftl_1_l.
  replace (- Z.pow 2 sz) with (Z.lnot (Z.pow 2 sz - 1)) by (unfold Z.lnot; lia).
  rewrite Z.lnot_spec by exact Hj.
  rewrite IvalReduce.testbit_pow2_minus_1 by lia.
  rewrite (proj2 (Z.ltb_lt j sz) Hjsz). reflexivity.
Qed.

Lemma z_shiftr_neg_pow2 : forall sz,
  0 <= sz ->
  Z.shiftr (- Z.shiftl 1 sz) sz = -1.
Proof.
  intros sz Hsz.
  rewrite Z.shiftr_div_pow2 by exact Hsz.
  rewrite Z.shiftl_1_l.
  pose proof (Z.pow_pos_nonneg 2 sz ltac:(lia) Hsz) as Hp.
  replace (- 2 ^ sz) with ((-1) * 2 ^ sz) by lia.
  apply Z.div_mul. lia.
Qed.

(** ========================================================================= *)
(** Section 3: Sign/bit extraction & reduction on [ival]                      *)
(** ========================================================================= *)

Definition iv_min_max (v : ival) : option Z * option Z :=
  match v with
  | ISet s => (is_min s, is_max s)
  | ITop t => (t.(IvalSpec.min), t.(IvalSpec.max))
  | IFloat32 _ | IFloat64 _ => (None, None)
  end.

Lemma iv_min_max_sound : forall sc v x,
  wf_ival sc v -> gamma_ival_int v x ->
  IvalSpec.bound_le (fst (iv_min_max v)) x /\
  IvalSpec.bound_ge (snd (iv_min_max v)) x.
Proof.
  intros sc [s | f | f | t] x Hwf Hx; simpl in *; try contradiction.
  - destruct Hwf as [Hsort _].
    split.
    + destruct (is_min s) as [a|] eqn:Emn; [| exact I].
      apply (proj2 (is_min_spec s a Hsort Emn)). exact Hx.
    + destruct (is_max s) as [b|] eqn:Emx; [| exact I].
      apply (proj2 (is_max_spec s b Hsort Emx)). exact Hx.
  - destruct Hx as [Hlo [Hhi _]]. split; assumption.
Qed.

Definition iv_extract_sign (v : ival) : bit_value :=
  match iv_min_max v with
  | (_, Some u) =>
      if Z.ltb u 0 then BOn
      else
        match fst (iv_min_max v) with
        | Some l => if Z.leb 0 l then BOff else BBoth
        | None => BBoth
        end
  | (Some l, None) => if Z.leb 0 l then BOff else BBoth
  | (None, None) => BBoth
  end.

Lemma iv_extract_sign_sound : forall sc v x,
  wf_ival sc v -> gamma_ival_int v x ->
  bit_gamma (iv_extract_sign v) (Z.ltb x 0).
Proof.
  intros sc v x Hwf Hx.
  pose proof (iv_min_max_sound sc v x Hwf Hx) as [Hlo Hhi].
  unfold iv_extract_sign.
  destruct (iv_min_max v) as [[l|] [u|]]; simpl in *;
    unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
  - destruct (Z.ltb_spec u 0); [simpl; apply Z.ltb_lt; lia |].
    destruct (Z.leb_spec 0 l); [simpl; apply Z.ltb_ge; lia | exact I].
  - destruct (Z.leb_spec 0 l); [simpl; apply Z.ltb_ge; lia | exact I].
  - destruct (Z.ltb_spec u 0); [simpl; apply Z.ltb_lt; lia | exact I].
  - exact I.
Qed.

Fixpoint is_extract_bit_aux (i : Z) (s : int_set) (acc : bit_value) : bit_value :=
  match s with
  | [] => acc
  | x :: xs =>
      let b := if IvalReduce.z_testbit x i then BOn else BOff in
      is_extract_bit_aux i xs (bit_union acc b)
  end.

Lemma is_extract_bit_aux_acc : forall i s acc b,
  bit_gamma acc b -> bit_gamma (is_extract_bit_aux i s acc) b.
Proof.
  intros i s. induction s as [| x xs IH]; intros acc b H; simpl; [exact H |].
  apply IH. apply bit_union_sound_l; exact H.
Qed.

Lemma is_extract_bit_aux_In : forall i s acc x,
  In x s -> bit_gamma (is_extract_bit_aux i s acc) (Z.testbit x i).
Proof.
  intros i s. induction s as [| y ys IH]; intros acc x Hin; simpl in *; [contradiction |].
  destruct Hin as [<- | Hin'].
  - apply is_extract_bit_aux_acc. apply bit_union_sound_r.
    rewrite IvalReduce.z_testbit_eq. destruct (Z.testbit y i); reflexivity.
  - apply IH; exact Hin'.
Qed.

Definition iv_extract_bit (i : Z) (v : ival) : bit_value :=
  if Z.ltb i 0 then BOff
  else
    match v with
    | ISet [] => BBoth
    | ISet (x :: xs) =>
        is_extract_bit_aux i xs (if IvalReduce.z_testbit x i then BOn else BOff)
    | ITop t =>
        match t.(IvalSpec.min), t.(IvalSpec.max) with
        | Some l, Some u =>
            if Z.ltb (u - l) (Z.shiftl 1 i) then
              bit_union (if IvalReduce.z_testbit l i then BOn else BOff)
                        (if IvalReduce.z_testbit u i then BOn else BOff)
            else BBoth
        | _, _ => BBoth
        end
    | IFloat32 _ | IFloat64 _ => BBoth
    end.

Lemma testbit_range_narrow : forall i l x u,
  0 <= i -> l <= x <= u -> u - l < Z.pow 2 i ->
  Z.testbit l i = Z.testbit u i ->
  Z.testbit x i = Z.testbit l i.
Proof.
  intros i l x u Hi Hlxu Hspan Heq.
  set (p := Z.pow 2 i).
  set (p2 := Z.pow 2 (i + 1)).
  assert (Hp : 0 < p) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2_eq : p2 = 2 * p).
  { unfold p2, p. rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia. }
  pose proof (Z.div_mod l p2 ltac:(lia)) as Hdl.
  pose proof (Z.mod_pos_bound l p2 ltac:(lia)) as Hml.
  pose proof (Z.div_mod x p2 ltac:(lia)) as Hdx.
  pose proof (Z.mod_pos_bound x p2 ltac:(lia)) as Hmx.
  pose proof (Z.div_mod u p2 ltac:(lia)) as Hdu.
  pose proof (Z.mod_pos_bound u p2 ltac:(lia)) as Hmu.
  pose proof (IvalReduce.testbit_at_i_iff_low l i Hi) as [Hlt Hlf].
  pose proof (IvalReduce.testbit_at_i_iff_low x i Hi) as [Hxt Hxf].
  pose proof (IvalReduce.testbit_at_i_iff_low u i Hi) as [Hut Huf].
  fold p p2 in Hlt, Hlf, Hxt, Hxf, Hut, Huf.
  assert (Hql_le_qx : l / p2 <= x / p2) by (apply Z.div_le_mono; lia).
  assert (Hqx_le_qu : x / p2 <= u / p2) by (apply Z.div_le_mono; lia).
  destruct (Z.testbit l i) eqn:Hlb.
  - assert (Hl1 : p <= l mod p2) by (apply Hlt; reflexivity).
    assert (Hu1 : p <= u mod p2) by (apply Hut; congruence).
    assert (Hqu_eq : u / p2 = l / p2) by nia.
    assert (Hqx_eq : x / p2 = l / p2) by lia.
    apply Hxt. nia.
  - assert (Hl0 : l mod p2 < p) by (apply Hlf; reflexivity).
    assert (Hu0 : u mod p2 < p) by (apply Huf; congruence).
    assert (Hqu_eq : u / p2 = l / p2) by nia.
    assert (Hqx_eq : x / p2 = l / p2) by lia.
    apply Hxf. nia.
Qed.

Lemma iv_extract_bit_sound : forall sc i v x,
  wf_ival sc v -> gamma_ival_int v x ->
  bit_gamma (iv_extract_bit i v) (Z.testbit x i).
Proof.
  intros sc i v x Hwf Hx. unfold iv_extract_bit.
  destruct (Z.ltb_spec i 0) as [Hineg | Hinn].
  - simpl. apply Z.testbit_neg_r; exact Hineg.
  - destruct v as [[| a xs] | f | f | [mn mx r m]]; try contradiction.
    + destruct Hx as [<- | Hin].
      * apply is_extract_bit_aux_acc. rewrite IvalReduce.z_testbit_eq.
        destruct (Z.testbit a i); reflexivity.
      * apply is_extract_bit_aux_In; exact Hin.
    + destruct mn as [l|], mx as [u|]; simpl; try exact I.
      destruct (Z.ltb_spec (u - l) (Z.shiftl 1 i)) as [Hspan |]; [| exact I].
      rewrite Z.shiftl_1_l in Hspan.
      destruct Hx as [Hlo [Hhi _]]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
      rewrite !IvalReduce.z_testbit_eq.
      destruct (Z.testbit l i) eqn:Hl, (Z.testbit u i) eqn:Hu; simpl; try exact I.
      * rewrite <- Hl. apply testbit_range_narrow with (l := l) (u := u); [exact Hinn | lia | exact Hspan | congruence].
      * rewrite <- Hl. apply testbit_range_narrow with (l := l) (u := u); [exact Hinn | lia | exact Hspan | congruence].
Qed.

Local Arguments IvalReduce.reduce_sign : simpl never.
Local Arguments IvalReduce.reduce_bit : simpl never.
Local Arguments iv_of_itv_or_bottom : simpl never.
Local Arguments iv_of_itv : simpl never.
Local Arguments is_filter : simpl never.

Definition iv_reduce_sign (sc : Z) (v : ival) (bv : bit_value) : ival :=
  match bv with
  | BBoth => v
  | BOn =>
      match v with
      | ISet s => ISet (is_filter (fun x => Z.ltb x 0) s)
      | ITop t => iv_of_itv_or_bottom sc (IvalReduce.reduce_sign t true)
      | IFloat32 _ | IFloat64 _ => v
      end
  | BOff =>
      match v with
      | ISet s => ISet (is_filter (fun x => Z.leb 0 x) s)
      | ITop t => iv_of_itv_or_bottom sc (IvalReduce.reduce_sign t false)
      | IFloat32 _ | IFloat64 _ => v
      end
  end.

Lemma iv_reduce_sign_wf : forall sc v bv,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_reduce_sign sc v bv).
Proof.
  intros sc v [] Hsc Hwf; simpl; try exact Hwf;
    destruct v as [s | f | f | t]; try exact Hwf;
    try (apply is_filter_wf; exact Hwf);
    (apply iv_of_itv_or_bottom_wf; [exact Hsc | intros r Hr; eapply IvalReduce.reduce_sign_wf; eassumption]).
Qed.

Lemma iv_reduce_sign_sound : forall sc v bv x,
  wf_ival sc v -> gamma_ival_int v x ->
  bit_gamma bv (Z.ltb x 0) ->
  gamma_ival_int (iv_reduce_sign sc v bv) x.
Proof.
  intros sc v [] x Hwf Hx Hb; cbn [iv_reduce_sign]; simpl in Hb; try exact Hx.
  - destruct v as [s | f | f | t]; try contradiction.
    + apply is_filter_sound; split; [exact Hx | apply Z.leb_le; apply Z.ltb_ge in Hb; lia].
    + assert (Hge : 0 <= x) by (apply Z.ltb_ge in Hb; exact Hb).
      pose proof (IvalReduce.reduce_sign_sound t false x Hwf Hx Hge) as Hr.
      destruct (IvalReduce.reduce_sign t false) as [| r] eqn:E; [contradiction |].
      unfold iv_of_itv_or_bottom. rewrite iv_of_itv_sound by (exact (IvalReduce.reduce_sign_wf t false r Hwf E)). exact Hr.
  - destruct v as [s | f | f | t]; try contradiction.
    + apply is_filter_sound; split; [exact Hx | exact Hb].
    + assert (Hlt : x < 0) by (apply Z.ltb_lt in Hb; exact Hb).
      pose proof (IvalReduce.reduce_sign_sound t true x Hwf Hx Hlt) as Hr.
      destruct (IvalReduce.reduce_sign t true) as [| r] eqn:E; [contradiction |].
      unfold iv_of_itv_or_bottom. rewrite iv_of_itv_sound by (exact (IvalReduce.reduce_sign_wf t true r Hwf E)). exact Hr.
Qed.

Definition iv_reduce_bit (sc : Z) (i : Z) (v : ival) (bv : bit_value) : ival :=
  match bv with
  | BBoth => v
  | BOn =>
      match v with
      | ISet s => ISet (is_filter (fun x => IvalReduce.z_testbit x i) s)
      | ITop t => iv_of_itv_or_bottom sc (IvalReduce.reduce_bit i t true)
      | IFloat32 _ | IFloat64 _ => v
      end
  | BOff =>
      match v with
      | ISet s => ISet (is_filter (fun x => negb (IvalReduce.z_testbit x i)) s)
      | ITop t => iv_of_itv_or_bottom sc (IvalReduce.reduce_bit i t false)
      | IFloat32 _ | IFloat64 _ => v
      end
  end.

Lemma iv_reduce_bit_wf : forall sc i v bv,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_reduce_bit sc i v bv).
Proof.
  intros sc i v [] Hsc Hwf; simpl; try exact Hwf;
    destruct v as [s | f | f | t]; try exact Hwf;
    try (apply is_filter_wf; exact Hwf);
    (apply iv_of_itv_or_bottom_wf; [exact Hsc | intros r Hr; eapply IvalReduce.reduce_bit_wf; eassumption]).
Qed.

Lemma iv_reduce_bit_sound : forall sc i v bv x,
  wf_ival sc v -> gamma_ival_int v x ->
  bit_gamma bv (Z.testbit x i) ->
  gamma_ival_int (iv_reduce_bit sc i v bv) x.
Proof.
  intros sc i v [] x Hwf Hx Hb; cbn [iv_reduce_bit]; simpl in Hb; try exact Hx.
  - destruct v as [s | f | f | t]; try contradiction.
    + apply is_filter_sound; split; [exact Hx | rewrite IvalReduce.z_testbit_eq, Hb; reflexivity].
    + pose proof (IvalReduce.reduce_bit_sound i t false x Hwf Hx Hb) as Hr.
      destruct (IvalReduce.reduce_bit i t false) as [| r] eqn:E; [contradiction |].
      unfold iv_of_itv_or_bottom. rewrite iv_of_itv_sound by (exact (IvalReduce.reduce_bit_wf i t false r Hwf E)). exact Hr.
  - destruct v as [s | f | f | t]; try contradiction.
    + apply is_filter_sound; split; [exact Hx | rewrite IvalReduce.z_testbit_eq, Hb; reflexivity].
    + pose proof (IvalReduce.reduce_bit_sound i t true x Hwf Hx Hb) as Hr.
      destruct (IvalReduce.reduce_bit i t true) as [| r] eqn:E; [contradiction |].
      unfold iv_of_itv_or_bottom. rewrite iv_of_itv_sound by (exact (IvalReduce.reduce_bit_wf i t true r Hwf E)). exact Hr.
Qed.

(** ========================================================================= *)
(** Section 4: Congruence propagation ([compute_modulo])                      *)
(** ========================================================================= *)

Fixpoint trailing_zeros_fuel (fuel : nat) (m : Z) : nat :=
  match fuel with
  | O => O
  | S k =>
      if Z.eqb (Z.land m 1) 0 then S (trailing_zeros_fuel k (Z.shiftr m 1))
      else O
  end.

Definition z_trailing_zeros (m : Z) : nat :=
  if Z.leb m 0 then O
  else trailing_zeros_fuel (Z.to_nat (Z.log2 m + 1)) m.

Lemma trailing_zeros_fuel_div : forall fuel m,
  0 < m ->
  Z.divide (Z.pow 2 (Z.of_nat (trailing_zeros_fuel fuel m))) m.
Proof.
  induction fuel as [| k IH]; intros m Hm; simpl.
  - apply Z.divide_1_l.
  - destruct (Z.eqb_spec (Z.land m 1) 0) as [Hev | Hodd].
    + assert (Hbit0 : Z.testbit m 0 = false).
      { destruct (Z.testbit m 0) eqn:E; [| reflexivity].
        assert (H0 : Z.testbit (Z.land m 1) 0 = Z.testbit 0 0) by (rewrite Hev; reflexivity).
        rewrite Z.land_spec, E, Z.bits_0 in H0. discriminate. }
      assert (Hsh : m = 2 * Z.shiftr m 1).
      { pose proof (z_shiftr_step m 0 ltac:(lia)) as Hs.
        rewrite Z.shiftr_0_r, Hbit0 in Hs. replace (0 + 1) with 1 in Hs by lia. lia. }
      assert (Hpos' : 0 < Z.shiftr m 1) by lia.
      specialize (IH (Z.shiftr m 1) Hpos').
      destruct IH as [q Hq].
      exists q.
      replace (Z.of_nat (S (trailing_zeros_fuel k (Z.shiftr m 1))))
        with (1 + Z.of_nat (trailing_zeros_fuel k (Z.shiftr m 1))) by lia.
      rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. nia.
    + apply Z.divide_1_l.
Qed.

Lemma z_trailing_zeros_div : forall m,
  0 < m -> Z.divide (Z.pow 2 (Z.of_nat (z_trailing_zeros m))) m.
Proof.
  intros m Hm. unfold z_trailing_zeros.
  destruct (Z.leb_spec m 0); [lia | apply trailing_zeros_fuel_div; exact Hm].
Qed.

Record low_bit_mask : Type := mk_lbm {
  lbm_len : nat;
  lbm_bits : Z;
  lbm_lead : bit_value
}.

Definition lbm_bit (lm : low_bit_mask) (i : Z) : bit_value :=
  if Z.ltb i (Z.of_nat lm.(lbm_len)) then
    if IvalReduce.z_testbit lm.(lbm_bits) i then BOn else BOff
  else lm.(lbm_lead).

Definition lbm_sound (v : ival) (lm : low_bit_mask) : Prop :=
  forall x i, gamma_ival_int v x -> 0 <= i ->
    bit_gamma (lbm_bit lm i) (Z.testbit x i).

Definition iv_low_bit_mask (v : ival) : low_bit_mask :=
  match iv_project_singleton_int v with
  | Some x =>
      mk_lbm (Z.to_nat (z_sign_bits x)) x (if Z.ltb x 0 then BOn else BOff)
  | None =>
      match iv_to_itv_opt v with
      | Some t =>
          mk_lbm (z_trailing_zeros t.(IvalSpec.modu)) t.(IvalSpec.rem) BBoth
      | None => mk_lbm O 0 BBoth
      end
  end.

Lemma iv_low_bit_mask_sound : forall sc v,
  wf_ival sc v -> lbm_sound v (iv_low_bit_mask v).
Proof.
  intros sc v Hwf x i Hx Hi.
  unfold iv_low_bit_mask, lbm_bit.
  destruct (iv_project_singleton_int v) as [s|] eqn:Hproj.
  - apply (proj1 (iv_project_singleton_int_sound sc v s Hwf Hproj x)) in Hx.
    subst x. simpl.
    pose proof (z_sign_bits_nonneg s) as Hsb.
    rewrite Z2Nat.id by exact Hsb.
    destruct (Z.ltb_spec i (z_sign_bits s)) as [Hlt | Hge].
    + rewrite IvalReduce.z_testbit_eq. destruct (Z.testbit s i); reflexivity.
    + rewrite z_testbit_above_sign_bits by exact Hge.
      destruct (Z.ltb s 0); reflexivity.
  - destruct (iv_to_itv_opt v) as [t|] eqn:Eitv; [| simpl; destruct (Z.ltb_spec i 0); [lia | exact I]].
    pose proof (iv_to_itv_opt_wf sc v t Hwf Eitv) as Htwf.
    destruct (iv_to_itv_opt_sound sc v x Hwf Hx) as [t' [Et' Hxt']].
    rewrite Eitv in Et'; inversion Et'; subst t'. clear Et'.
    simpl.
    destruct (Z.ltb_spec i (Z.of_nat (z_trailing_zeros t.(IvalSpec.modu)))) as [Hlt | Hge]; [| exact I].
    rewrite IvalReduce.z_testbit_eq.
    destruct Htwf as [Hm [Hr _]].
    destruct Hxt' as [_ [_ Hxm]].
    set (tz := Z.of_nat (z_trailing_zeros t.(IvalSpec.modu))) in *.
    assert (Hdiv : Z.divide (Z.pow 2 tz) t.(IvalSpec.modu)) by (apply z_trailing_zeros_div; exact Hm).
    assert (Hp_pos : 0 < Z.pow 2 tz) by (apply Z.pow_pos_nonneg; lia).
    assert (Hmod_eq : Z.modulo x (Z.pow 2 tz) = Z.modulo t.(IvalSpec.rem) (Z.pow 2 tz)).
    { rewrite <- (IvalSpec.mod_of_mod_divide x t.(IvalSpec.modu) (Z.pow 2 tz) Hm Hp_pos Hdiv).
      rewrite Hxm. reflexivity. }
    assert (Hbit_eq : Z.testbit x i = Z.testbit t.(IvalSpec.rem) i).
    { rewrite <- (Z.mod_pow2_bits_low x tz i) by lia.
      rewrite <- (Z.mod_pow2_bits_low t.(IvalSpec.rem) tz i) by lia.
      rewrite Hmod_eq. reflexivity. }
    rewrite Hbit_eq. destruct (Z.testbit t.(IvalSpec.rem) i); reflexivity.
Qed.

Fixpoint compute_modulo_aux (op : bw_op) (lm1 lm2 : low_bit_mask)
  (rem : Z) (i : Z) (fuel : nat) : Z * nat :=
  match fuel with
  | O => (rem, Z.to_nat i)
  | S k =>
      match bw_forward op (lbm_bit lm1 i) (lbm_bit lm2 i) with
      | BBoth => (rem, Z.to_nat i)
      | BOff => compute_modulo_aux op lm1 lm2 rem (i + 1) k
      | BOn => compute_modulo_aux op lm1 lm2 (Z.lor rem (Z.shiftl 1 i)) (i + 1) k
      end
  end.

Definition compute_modulo (op : bw_op) (v1 v2 : ival) : Z * nat :=
  let lm1 := iv_low_bit_mask v1 in
  let lm2 := iv_low_bit_mask v2 in
  let sz := Nat.max lm1.(lbm_len) lm2.(lbm_len) in
  compute_modulo_aux op lm1 lm2 0 0 sz.

Lemma compute_modulo_aux_spec : forall op v1 v2 lm1 lm2 fuel rem i r_out k_out,
  lbm_sound v1 lm1 -> lbm_sound v2 lm2 ->
  0 <= i ->
  0 <= rem < Z.pow 2 i ->
  (forall x1 x2 j, gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
     0 <= j < i -> Z.testbit (bw_concrete op x1 x2) j = Z.testbit rem j) ->
  compute_modulo_aux op lm1 lm2 rem i fuel = (r_out, k_out) ->
  0 <= r_out < Z.pow 2 (Z.of_nat k_out) /\
  forall x1 x2, gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
    Z.modulo (bw_concrete op x1 x2) (Z.pow 2 (Z.of_nat k_out)) = r_out.
Proof.
  intros op v1 v2 lm1 lm2 fuel.
  induction fuel as [| fuel' IH]; intros rem i r_out k_out Hlm1 Hlm2 Hi Hrem Hbits Heq; simpl in Heq.
  - inversion Heq; subst r_out k_out. rewrite Z2Nat.id by exact Hi.
    split; [exact Hrem |].
    intros x1 x2 Hx1 Hx2.
    apply Z.bits_inj'. intros j Hj.
    destruct (Z.lt_ge_cases j i) as [Hlt | Hge].
    + rewrite Z.mod_pow2_bits_low by lia. apply Hbits; assumption || lia.
    + rewrite Z.mod_pow2_bits_high by lia.
      symmetry. destruct (Z.eq_dec rem 0) as [-> | Hrnz]; [apply Z.bits_0 |].
      apply Z.bits_above_log2; [lia |].
      assert (Hlog : Z.log2 rem < i) by (apply Z.log2_lt_pow2; lia). lia.
  - destruct (bw_forward op (lbm_bit lm1 i) (lbm_bit lm2 i)) eqn:Ef.
    + (* BOff *)
      assert (Hpow_succ : Z.pow 2 (i + 1) = 2 * Z.pow 2 i)
        by (rewrite Z.pow_add_r by lia; rewrite Z.pow_1_r; lia).
      eapply IH with (rem := rem) (i := i + 1); try assumption; try lia.
      intros x1 x2 j Hx1 Hx2 Hj.
      destruct (Z.lt_ge_cases j i) as [Hlt | Hge].
      * apply Hbits; assumption || lia.
      * assert (Hji : j = i) by lia. subst j.
        rewrite bw_testbit_spec by exact Hi.
        pose proof (bw_forward_sound op (lbm_bit lm1 i) (lbm_bit lm2 i)
                      (Z.testbit x1 i) (Z.testbit x2 i)
                      (Hlm1 x1 i Hx1 Hi) (Hlm2 x2 i Hx2 Hi)) as Hfg.
        rewrite Ef in Hfg. simpl in Hfg. rewrite Hfg.
        symmetry. destruct (Z.eq_dec rem 0) as [-> | Hrnz]; [apply Z.bits_0 |].
        apply Z.bits_above_log2; [lia |].
        assert (Hlog : Z.log2 rem < i) by (apply Z.log2_lt_pow2; lia). lia.
    + (* BOn *)
      assert (Hpow_succ : Z.pow 2 (i + 1) = 2 * Z.pow 2 i)
        by (rewrite Z.pow_add_r by lia; rewrite Z.pow_1_r; lia).
      assert (Hrem_bi : Z.testbit rem i = false).
      { destruct (Z.eq_dec rem 0) as [-> | Hrnz]; [apply Z.bits_0 |].
        apply Z.bits_above_log2; [lia |].
        assert (Hlog : Z.log2 rem < i) by (apply Z.log2_lt_pow2; lia). lia. }
      assert (Hlor_eq : Z.lor rem (Z.shiftl 1 i) = rem + Z.pow 2 i).
      { apply Z.bits_inj'. intros j Hj.
        rewrite Z.lor_spec, Z.shiftl_1_l, Z.pow2_bits_eqb by exact Hi.
        replace (rem + 2 ^ i) with (1 * 2 ^ i + rem) by lia.
        rewrite IvalReduce.testbit_decomp_pow2 by lia.
        destruct (Z.ltb_spec j i) as [Hji | Hij].
        - destruct (Z.eqb_spec i j); [lia | apply orb_false_r].
        - assert (Hrj : Z.testbit rem j = false).
          { destruct (Z.eq_dec rem 0) as [-> | Hrnz]; [apply Z.bits_0 |].
            apply Z.bits_above_log2; [lia |].
            assert (Hlog : Z.log2 rem < i) by (apply Z.log2_lt_pow2; lia). lia. }
          rewrite Hrj; simpl.
          destruct (Z.eqb_spec i j) as [<- | Hne].
          + replace (i - i) with 0 by lia. reflexivity.
          + replace 1 with (Z.pow 2 0) by reflexivity.
            rewrite Z.pow2_bits_eqb by lia.
            destruct (Z.eqb_spec 0 (j - i)); [lia | reflexivity]. }
      eapply IH with (rem := Z.lor rem (Z.shiftl 1 i)) (i := i + 1); try assumption; try lia.
      intros x1 x2 j Hx1 Hx2 Hj.
      destruct (Z.lt_ge_cases j i) as [Hlt | Hge].
      * rewrite z_testbit_lor_pow2_lt by lia. apply Hbits; assumption || lia.
      * assert (Hji : j = i) by lia. subst j.
        rewrite bw_testbit_spec, Z.lor_spec, Z.shiftl_1_l, Z.pow2_bits_true by exact Hi.
        rewrite orb_true_r.
        pose proof (bw_forward_sound op (lbm_bit lm1 i) (lbm_bit lm2 i)
                      (Z.testbit x1 i) (Z.testbit x2 i)
                      (Hlm1 x1 i Hx1 Hi) (Hlm2 x2 i Hx2 Hi)) as Hfg.
        rewrite Ef in Hfg. exact Hfg.
    + (* BBoth *)
      inversion Heq; subst r_out k_out. rewrite Z2Nat.id by exact Hi.
      split; [exact Hrem |].
      intros x1 x2 Hx1 Hx2.
      apply Z.bits_inj'. intros j Hj.
      destruct (Z.lt_ge_cases j i) as [Hlt | Hge].
      * rewrite Z.mod_pow2_bits_low by lia. apply Hbits; assumption || lia.
      * rewrite Z.mod_pow2_bits_high by lia.
        symmetry. destruct (Z.eq_dec rem 0) as [-> | Hrnz]; [apply Z.bits_0 |].
        apply Z.bits_above_log2; [lia |].
        assert (Hlog : Z.log2 rem < i) by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Theorem compute_modulo_sound : forall sc op v1 v2 r k,
  wf_ival sc v1 -> wf_ival sc v2 ->
  compute_modulo op v1 v2 = (r, k) ->
  0 <= r < Z.pow 2 (Z.of_nat k) /\
  forall x1 x2, gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
    Z.modulo (bw_concrete op x1 x2) (Z.pow 2 (Z.of_nat k)) = r.
Proof.
  intros sc op v1 v2 r k H1 H2 Heq.
  eapply compute_modulo_aux_spec with (rem := 0) (i := 0);
    [exact (iv_low_bit_mask_sound sc v1 H1)
    | exact (iv_low_bit_mask_sound sc v2 H2)
    | lia | simpl; lia | intros; lia | exact Heq].
Qed.

(** ========================================================================= *)
(** Section 5: Significant bits & [result_size]                               *)
(** ========================================================================= *)

Definition iv_significant_bits (v : ival) : option Z :=
  match iv_min_max v with
  | (Some l, Some u) => Some (Z.max (z_sign_bits l) (z_sign_bits u))
  | _ => None
  end.

Lemma z_sign_bits_in_range : forall l x u,
  l <= x <= u -> z_sign_bits x <= Z.max (z_sign_bits l) (z_sign_bits u).
Proof.
  intros l x u Hlxu.
  pose proof (z_sign_bits_nonneg l).
  pose proof (z_sign_bits_nonneg u).
  unfold z_sign_bits in *.
  destruct (Z.eqb_spec x 0); [lia |].
  destruct (Z.ltb_spec 0 x) as [Hxpos | Hxneg].
  - destruct (Z.eqb_spec u 0); [lia |].
    destruct (Z.ltb_spec 0 u); [| lia].
    pose proof (Z.log2_le_mono x u ltac:(lia)). lia.
  - destruct (Z.eqb_spec x (-1)); [lia |].
    destruct (Z.eqb_spec l 0); [lia |].
    destruct (Z.ltb_spec 0 l); [lia |].
    destruct (Z.eqb_spec l (-1)); [lia |].
    pose proof (Z.log2_le_mono (- x - 1) (- l - 1) ltac:(lia)). lia.
Qed.

Lemma iv_significant_bits_sound : forall sc v sz x k,
  wf_ival sc v ->
  iv_significant_bits v = Some sz ->
  gamma_ival_int v x ->
  sz <= k ->
  Z.testbit x k = Z.ltb x 0.
Proof.
  intros sc v sz x k Hwf Hsz Hx Hk.
  pose proof (iv_min_max_sound sc v x Hwf Hx) as [Hlo Hhi].
  unfold iv_significant_bits in Hsz.
  destruct (iv_min_max v) as [[l|] [u|]]; try discriminate.
  inversion Hsz; subst sz.
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
  apply z_testbit_above_sign_bits.
  pose proof (z_sign_bits_in_range l x u ltac:(lia)). lia.
Qed.

Lemma iv_significant_bits_nonneg : forall v sz,
  iv_significant_bits v = Some sz -> 0 <= sz.
Proof.
  intros v sz Hsz. unfold iv_significant_bits in Hsz.
  destruct (iv_min_max v) as [[l|] [u|]]; try discriminate.
  inversion Hsz; subst sz.
  pose proof (z_sign_bits_nonneg l). pose proof (z_sign_bits_nonneg u). lia.
Qed.

Definition bw_result_size (op : bw_op) (v1 v2 : ival) : option Z :=
  let n1 := iv_significant_bits v1 in
  let n2 := iv_significant_bits v2 in
  let n1_ge :=
    match n1, n2 with
    | None, _ => true
    | _, None => false
    | Some a, Some b => Z.leb b a
    end in
  if n1_ge then
    if bit_eqb (bw_forward op BBoth (iv_extract_sign v2)) BBoth then n1 else n2
  else
    if bit_eqb (bw_forward op (iv_extract_sign v1) BBoth) BBoth then n2 else n1.

Lemma bw_result_size_nonneg : forall op v1 v2 sz,
  bw_result_size op v1 v2 = Some sz -> 0 <= sz.
Proof.
  intros op v1 v2 sz Hsz. unfold bw_result_size in Hsz.
  destruct (iv_significant_bits v1) as [a|] eqn:E1,
           (iv_significant_bits v2) as [b|] eqn:E2;
    try destruct (Z.leb b a);
    try destruct (bit_eqb _ BBoth); try discriminate;
    inversion Hsz; subst;
    eapply iv_significant_bits_nonneg; eassumption.
Qed.

Lemma bw_result_size_sound : forall sc op v1 v2 sz x1 x2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  bw_result_size op v1 v2 = Some sz ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  z_sign_bits (bw_concrete op x1 x2) <= sz.
Proof.
  intros sc op v1 v2 sz x1 x2 H1 H2 Hsz Hx1 Hx2.
  assert (Htb : forall k, sz <= k -> Z.testbit (bw_concrete op x1 x2) k = Z.ltb (bw_concrete op x1 x2) 0).
  { intros k Hk.
    pose proof (bw_result_size_nonneg op v1 v2 sz Hsz) as Hsz0.
    rewrite bw_testbit_spec, bw_sign_bit by lia.
    unfold bw_result_size in Hsz.
    destruct (iv_significant_bits v1) as [a|] eqn:E1,
             (iv_significant_bits v2) as [b|] eqn:E2.
    - destruct (Z.leb_spec b a) as [Hba | Hab].
      + destruct (bit_eqb (bw_forward op BBoth (iv_extract_sign v2)) BBoth) eqn:Ec.
        * inversion Hsz; subst sz.
          rewrite (iv_significant_bits_sound sc v1 a x1 k H1 E1 Hx1 ltac:(lia)).
          rewrite (iv_significant_bits_sound sc v2 b x2 k H2 E2 Hx2 ltac:(lia)).
          reflexivity.
        * inversion Hsz; subst sz.
          rewrite (iv_significant_bits_sound sc v2 b x2 k H2 E2 Hx2 ltac:(lia)).
          pose proof (iv_extract_sign_sound sc v2 x2 H2 Hx2) as Hs2.
          destruct op, (iv_extract_sign v2); simpl in *; try discriminate;
            rewrite Hs2; destruct (Z.testbit x1 k), (Z.ltb x1 0); reflexivity.
      + destruct (bit_eqb (bw_forward op (iv_extract_sign v1) BBoth) BBoth) eqn:Ec.
        * inversion Hsz; subst sz.
          rewrite (iv_significant_bits_sound sc v1 a x1 k H1 E1 Hx1 ltac:(lia)).
          rewrite (iv_significant_bits_sound sc v2 b x2 k H2 E2 Hx2 ltac:(lia)).
          reflexivity.
        * inversion Hsz; subst sz.
          rewrite (iv_significant_bits_sound sc v1 a x1 k H1 E1 Hx1 ltac:(lia)).
          pose proof (iv_extract_sign_sound sc v1 x1 H1 Hx1) as Hs1.
          destruct op, (iv_extract_sign v1); simpl in *; try discriminate;
            rewrite Hs1; destruct (Z.testbit x2 k), (Z.ltb x2 0); reflexivity.
    - destruct (bit_eqb (bw_forward op (iv_extract_sign v1) BBoth) BBoth) eqn:Ec; [discriminate |].
      inversion Hsz; subst sz.
      rewrite (iv_significant_bits_sound sc v1 a x1 k H1 E1 Hx1 ltac:(lia)).
      pose proof (iv_extract_sign_sound sc v1 x1 H1 Hx1) as Hs1.
      destruct op, (iv_extract_sign v1); simpl in *; try discriminate;
        rewrite Hs1; destruct (Z.testbit x2 k), (Z.ltb x2 0); reflexivity.
    - destruct (bit_eqb (bw_forward op BBoth (iv_extract_sign v2)) BBoth) eqn:Ec; [discriminate |].
      inversion Hsz; subst sz.
      rewrite (iv_significant_bits_sound sc v2 b x2 k H2 E2 Hx2 ltac:(lia)).
      pose proof (iv_extract_sign_sound sc v2 x2 H2 Hx2) as Hs2.
      destruct op, (iv_extract_sign v2); simpl in *; try discriminate;
        rewrite Hs2; destruct (Z.testbit x1 k), (Z.ltb x1 0); reflexivity.
    - destruct (bit_eqb (bw_forward op BBoth (iv_extract_sign v2)) BBoth); discriminate. }
  set (r := bw_concrete op x1 x2) in *.
  pose proof (bw_result_size_nonneg op v1 v2 sz Hsz) as Hsz0.
  unfold z_sign_bits.
  destruct (Z.eqb_spec r 0); [lia |].
  destruct (Z.ltb_spec 0 r) as [Hrpos | Hrnpos].
  - destruct (Z.le_gt_cases (Z.log2 r + 1) sz); [exact H |].
    exfalso.
    specialize (Htb (Z.log2 r) ltac:(lia)).
    rewrite (proj2 (Z.ltb_ge r 0) ltac:(lia)) in Htb.
    rewrite Z.bit_log2 in Htb by exact Hrpos. discriminate.
  - destruct (Z.eqb_spec r (-1)); [lia |].
    destruct (Z.le_gt_cases (Z.log2 (- r - 1) + 1) sz); [exact H |].
    exfalso.
    specialize (Htb (Z.log2 (- r - 1)) ltac:(lia)).
    rewrite (proj2 (Z.ltb_lt r 0) ltac:(lia)) in Htb.
    set (m := - r - 1) in *.
    assert (Hr_eq : r = Z.lnot m) by (unfold Z.lnot, m; lia).
    rewrite Hr_eq in Htb.
    rewrite Z.lnot_spec in Htb by (apply Z.log2_nonneg).
    rewrite Z.bit_log2 in Htb by (unfold m; lia). discriminate.
Qed.

(** ========================================================================= *)
(** Section 6: MSB-to-LSB greedy lower/upper bound ([compute_bound])          *)
(** ========================================================================= *)

Fixpoint compute_bound_loop (sc : Z) (op : bw_op) (lower : bool)
  (k : nat) (acc : Z) (v1 v2 : ival) : Z :=
  match k with
  | O => acc
  | S k' =>
      let i := Z.of_nat k' in
      let b1 := iv_extract_bit i v1 in
      let b2 := iv_extract_bit i v2 in
      match bw_forward op b1 b2 with
      | BOn => compute_bound_loop sc op lower k' (Z.lor acc (Z.shiftl 1 i)) v1 v2
      | BOff => compute_bound_loop sc op lower k' acc v1 v2
      | BBoth =>
          let pref := negb lower in
          let v1' := iv_reduce_bit sc i v1 (bw_backward op b2 pref) in
          let v2' := iv_reduce_bit sc i v2 (bw_backward op b1 pref) in
          if iv_is_bottom v1' || iv_is_bottom v2' then
            let alt := lower in
            let v1a := iv_reduce_bit sc i v1 (bw_backward op b2 alt) in
            let v2a := iv_reduce_bit sc i v2 (bw_backward op b1 alt) in
            let acc' := if alt then Z.lor acc (Z.shiftl 1 i) else acc in
            if iv_is_bottom v1a || iv_is_bottom v2a then
              compute_bound_loop sc op lower k' acc' v1 v2
            else
              compute_bound_loop sc op lower k' acc' v1a v2a
          else
            let acc' := if pref then Z.lor acc (Z.shiftl 1 i) else acc in
            compute_bound_loop sc op lower k' acc' v1' v2'
      end
  end.

Definition compute_bound (sc : Z) (op : bw_op) (sz : nat)
  (v1 v2 : ival) (lower : bool) : Z :=
  let s1 := iv_extract_sign v1 in
  let s2 := iv_extract_sign v2 in
  let '(sb, v1_0, v2_0) :=
    match bw_forward op s1 s2 with
    | BOn => (true, v1, v2)
    | BOff => (false, v1, v2)
    | BBoth =>
        let pref := lower in
        let v1' := iv_reduce_sign sc v1 (bw_backward op s2 pref) in
        let v2' := iv_reduce_sign sc v2 (bw_backward op s1 pref) in
        if iv_is_bottom v1' || iv_is_bottom v2' then
          let alt := negb lower in
          let v1a := iv_reduce_sign sc v1 (bw_backward op s2 alt) in
          let v2a := iv_reduce_sign sc v2 (bw_backward op s1 alt) in
          if iv_is_bottom v1a || iv_is_bottom v2a then (alt, v1, v2)
          else (alt, v1a, v2a)
        else (pref, v1', v2')
    end in
  let acc0 := if sb then - Z.shiftl 1 (Z.of_nat sz) else 0 in
  compute_bound_loop sc op lower sz acc0 v1_0 v2_0.

Lemma compute_bound_loop_sound : forall sc op (lower : bool) k acc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  (forall j, 0 <= j < Z.of_nat k -> Z.testbit acc j = false) ->
  let res := bw_concrete op x1 x2 in
  ((if lower then Z.shiftr acc (Z.of_nat k) < Z.shiftr res (Z.of_nat k)
    else Z.shiftr res (Z.of_nat k) < Z.shiftr acc (Z.of_nat k))
   \/
   (Z.shiftr acc (Z.of_nat k) = Z.shiftr res (Z.of_nat k) /\
    gamma_ival_int v1 x1 /\ gamma_ival_int v2 x2)) ->
  let b := compute_bound_loop sc op lower k acc v1 v2 in
  if lower then b <= res else res <= b.
Proof.
  intros sc op lower k.
  induction k as [| k' IH]; intros acc v1 v2 x1 x2 Hsc H1 H2 Hlow res Hinv; simpl.
  - rewrite !Z.shiftr_0_r in Hinv.
    destruct lower; destruct Hinv as [Hlt | [Heq _]]; lia.
  - set (i := Z.of_nat k').
    assert (Hi0 : 0 <= i) by (unfold i; lia).
    assert (HSk : Z.of_nat (S k') = i + 1) by (unfold i; lia).
    rewrite HSk in Hinv, Hlow.
    assert (Hacc_bi : Z.testbit acc i = false) by (apply Hlow; lia).
    assert (Hacc_sh0 : Z.shiftr acc i = 2 * Z.shiftr acc (i + 1)).
    { rewrite (z_shiftr_step acc i Hi0), Hacc_bi. lia. }
    assert (Hacc_sh1 : Z.shiftr (Z.lor acc (Z.shiftl 1 i)) i = 2 * Z.shiftr acc (i + 1) + 1).
    { rewrite z_shiftr_lor_pow2 by assumption. lia. }
    assert (Hres_sh : Z.shiftr res i = 2 * Z.shiftr res (i + 1) + (if Z.testbit res i then 1 else 0))
      by (apply z_shiftr_step; exact Hi0).
    assert (Hlow0 : forall j, 0 <= j < i -> Z.testbit acc j = false)
      by (intros j Hj; apply Hlow; lia).
    assert (Hlow1 : forall j, 0 <= j < i -> Z.testbit (Z.lor acc (Z.shiftl 1 i)) j = false).
    { intros j Hj. rewrite z_testbit_lor_pow2_lt by lia. apply Hlow; lia. }
    set (b1 := iv_extract_bit i v1).
    set (b2 := iv_extract_bit i v2).
    destruct (bw_forward op b1 b2) eqn:Ef.
    + (* BOff *)
      apply IH; try assumption. fold i res.
      destruct Hinv as [Hlt | [Heq [Hx1 Hx2]]].
      * left. destruct lower, (Z.testbit res i); lia.
      * right. split; [| split; assumption].
        assert (Hrt : Z.testbit res i = false).
        { unfold res. rewrite bw_testbit_spec by exact Hi0.
          pose proof (bw_forward_sound op b1 b2 (Z.testbit x1 i) (Z.testbit x2 i)
                        (iv_extract_bit_sound sc i v1 x1 H1 Hx1)
                        (iv_extract_bit_sound sc i v2 x2 H2 Hx2)) as Hfg.
          rewrite Ef in Hfg. exact Hfg. }
        rewrite Hrt in Hres_sh. lia.
    + (* BOn *)
      apply IH; try assumption. fold i res.
      destruct Hinv as [Hlt | [Heq [Hx1 Hx2]]].
      * left. destruct lower, (Z.testbit res i); lia.
      * right. split; [| split; assumption].
        assert (Hrt : Z.testbit res i = true).
        { unfold res. rewrite bw_testbit_spec by exact Hi0.
          pose proof (bw_forward_sound op b1 b2 (Z.testbit x1 i) (Z.testbit x2 i)
                        (iv_extract_bit_sound sc i v1 x1 H1 Hx1)
                        (iv_extract_bit_sound sc i v2 x2 H2 Hx2)) as Hfg.
          rewrite Ef in Hfg. exact Hfg. }
        rewrite Hrt in Hres_sh. lia.
    + (* BBoth *)
      set (pref := negb lower).
      set (v1' := iv_reduce_bit sc i v1 (bw_backward op b2 pref)).
      set (v2' := iv_reduce_bit sc i v2 (bw_backward op b1 pref)).
      assert (Hw1' : wf_ival sc v1') by (apply iv_reduce_bit_wf; assumption).
      assert (Hw2' : wf_ival sc v2') by (apply iv_reduce_bit_wf; assumption).
      destruct (iv_is_bottom v1' || iv_is_bottom v2') eqn:Ebot.
      * (* Preferred bit infeasible! *)
        set (v1a := iv_reduce_bit sc i v1 (bw_backward op b2 lower)).
        set (v2a := iv_reduce_bit sc i v2 (bw_backward op b1 lower)).
        assert (Hw1a : wf_ival sc v1a) by (apply iv_reduce_bit_wf; assumption).
        assert (Hw2a : wf_ival sc v2a) by (apply iv_reduce_bit_wf; assumption).
        assert (Hnot_pref : gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
                            Z.testbit res i = lower).
        { intros Hx1 Hx2.
          destruct (Bool.bool_dec (Z.testbit res i) pref) as [Hpr | Hnpr].
          - exfalso.
            assert (Hb1 : bit_gamma b1 (Z.testbit x1 i)) by (apply (iv_extract_bit_sound sc); assumption).
            assert (Hb2 : bit_gamma b2 (Z.testbit x2 i)) by (apply (iv_extract_bit_sound sc); assumption).
            assert (Hbr : bw_bool op (Z.testbit x1 i) (Z.testbit x2 i) = pref)
              by (rewrite <- bw_testbit_spec by exact Hi0; exact Hpr).
            assert (Hx1' : gamma_ival_int v1' x1)
              by (apply iv_reduce_bit_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption]).
            assert (Hx2' : gamma_ival_int v2' x2)
              by (apply iv_reduce_bit_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption]).
            apply orb_true_iff in Ebot. destruct Ebot as [Eb1 | Eb2].
            + exact (proj1 (iv_is_bottom_spec sc v1' Hw1') Eb1 (CSInt x1) Hx1').
            + exact (proj1 (iv_is_bottom_spec sc v2' Hw2') Eb2 (CSInt x2) Hx2').
          - destruct lower, (Z.testbit res i); unfold pref in Hnpr; simpl in *; congruence. }
        destruct (iv_is_bottom v1a || iv_is_bottom v2a) eqn:Ebota.
        -- apply IH; try assumption; [destruct lower; assumption |].
           fold i res.
           destruct Hinv as [Hlt | [Heq [Hx1 Hx2]]].
           ++ left. destruct lower, (Z.testbit res i); lia.
           ++ right. specialize (Hnot_pref Hx1 Hx2).
              rewrite Hnot_pref in Hres_sh.
              destruct lower; repeat split; try assumption; lia.
        -- apply IH; try assumption; [destruct lower; assumption |].
           fold i res.
           destruct Hinv as [Hlt | [Heq [Hx1 Hx2]]].
           ++ left. destruct lower, (Z.testbit res i); lia.
           ++ right. specialize (Hnot_pref Hx1 Hx2).
              assert (Hbr : bw_bool op (Z.testbit x1 i) (Z.testbit x2 i) = lower)
                by (rewrite <- bw_testbit_spec by exact Hi0; exact Hnot_pref).
              assert (Hb1 : bit_gamma b1 (Z.testbit x1 i)) by (apply (iv_extract_bit_sound sc); assumption).
              assert (Hb2 : bit_gamma b2 (Z.testbit x2 i)) by (apply (iv_extract_bit_sound sc); assumption).
              rewrite Hnot_pref in Hres_sh.
              destruct lower; repeat split; try lia;
                apply iv_reduce_bit_sound; try assumption;
                [eapply bw_backward_sound_l; eassumption
                | eapply bw_backward_sound_r; eassumption
                | eapply bw_backward_sound_l; eassumption
                | eapply bw_backward_sound_r; eassumption].
      * (* Preferred bit feasible *)
        apply IH; try assumption; [destruct pref; assumption |].
        fold i res.
        destruct Hinv as [Hlt | [Heq [Hx1 Hx2]]].
        -- left. destruct lower, (Z.testbit res i); unfold pref; simpl; lia.
        -- destruct (Bool.bool_dec (Z.testbit res i) pref) as [Hpr | Hnpr].
           ++ right.
              assert (Hbr : bw_bool op (Z.testbit x1 i) (Z.testbit x2 i) = pref)
                by (rewrite <- bw_testbit_spec by exact Hi0; exact Hpr).
              assert (Hb1 : bit_gamma b1 (Z.testbit x1 i)) by (apply (iv_extract_bit_sound sc); assumption).
              assert (Hb2 : bit_gamma b2 (Z.testbit x2 i)) by (apply (iv_extract_bit_sound sc); assumption).
              rewrite Hpr in Hres_sh.
              repeat split.
              ** destruct pref; lia.
              ** apply iv_reduce_bit_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption].
              ** apply iv_reduce_bit_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption].
           ++ left. unfold pref in *. destruct lower; destruct (Z.testbit res i) eqn:Htb;
                rewrite ?Htb in Hres_sh; cbn [negb] in *; try congruence; lia.
Qed.

Theorem compute_bound_sound : forall sc op sz v1 v2 (lower : bool) x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  z_sign_bits (bw_concrete op x1 x2) <= Z.of_nat sz ->
  let b := compute_bound sc op sz v1 v2 lower in
  if lower then b <= bw_concrete op x1 x2 else bw_concrete op x1 x2 <= b.
Proof.
  intros sc op sz v1 v2 lower x1 x2 Hsc H1 H2 Hx1 Hx2 Hsb.
  unfold compute_bound.
  set (res := bw_concrete op x1 x2) in *.
  set (s1 := iv_extract_sign v1).
  set (s2 := iv_extract_sign v2).
  assert (Hs1 : bit_gamma s1 (Z.ltb x1 0)) by (apply (iv_extract_sign_sound sc); assumption).
  assert (Hs2 : bit_gamma s2 (Z.ltb x2 0)) by (apply (iv_extract_sign_sound sc); assumption).
  assert (Hres_sh : Z.shiftr res (Z.of_nat sz) = if Z.ltb res 0 then -1 else 0)
    by (apply z_shiftr_above_sign_bits; lia).
  assert (Hacc_props : forall (sb : bool),
    Z.shiftr (if sb then - Z.shiftl 1 (Z.of_nat sz) else 0) (Z.of_nat sz) = (if sb then -1 else 0) /\
    forall j, 0 <= j < Z.of_nat sz ->
      Z.testbit (if sb then - Z.shiftl 1 (Z.of_nat sz) else 0) j = false).
  { intros []; split.
    - apply z_shiftr_neg_pow2; lia.
    - intros j Hj; apply z_testbit_neg_pow2_lt; exact Hj.
    - rewrite Z.shiftr_0_l; reflexivity.
    - intros j _; apply Z.bits_0. }
  destruct (bw_forward op s1 s2) eqn:Ef.
  - (* BOff: res >= 0 *)
    pose proof (bw_forward_sound op s1 s2 (Z.ltb x1 0) (Z.ltb x2 0) Hs1 Hs2) as Hfg.
    rewrite Ef, <- bw_sign_bit in Hfg. simpl in Hfg. fold res in Hfg.
    apply compute_bound_loop_sound; try assumption; [apply (proj2 (Hacc_props false)) |].
    right. fold res. rewrite (proj1 (Hacc_props false)), Hres_sh, Hfg. repeat split; assumption.
  - (* BOn: res < 0 *)
    pose proof (bw_forward_sound op s1 s2 (Z.ltb x1 0) (Z.ltb x2 0) Hs1 Hs2) as Hfg.
    rewrite Ef, <- bw_sign_bit in Hfg. simpl in Hfg. fold res in Hfg.
    apply compute_bound_loop_sound; try assumption; [apply (proj2 (Hacc_props true)) |].
    right. fold res. rewrite (proj1 (Hacc_props true)), Hres_sh, Hfg. repeat split; assumption.
  - (* BBoth *)
    set (v1' := iv_reduce_sign sc v1 (bw_backward op s2 lower)).
    set (v2' := iv_reduce_sign sc v2 (bw_backward op s1 lower)).
    assert (Hw1' : wf_ival sc v1') by (apply iv_reduce_sign_wf; assumption).
    assert (Hw2' : wf_ival sc v2') by (apply iv_reduce_sign_wf; assumption).
    destruct (iv_is_bottom v1' || iv_is_bottom v2') eqn:Ebot.
    + (* Preferred sign infeasible -> res must have sign [negb lower] *)
      assert (Hsign_alt : Z.ltb res 0 = negb lower).
      { destruct (Bool.bool_dec (Z.ltb res 0) lower) as [Hpr | Hnpr].
        - exfalso.
          assert (Hbr : bw_bool op (Z.ltb x1 0) (Z.ltb x2 0) = lower)
            by (rewrite <- bw_sign_bit; exact Hpr).
          assert (Hx1' : gamma_ival_int v1' x1)
            by (apply iv_reduce_sign_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption]).
          assert (Hx2' : gamma_ival_int v2' x2)
            by (apply iv_reduce_sign_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption]).
          apply orb_true_iff in Ebot. destruct Ebot as [Eb1 | Eb2].
          + exact (proj1 (iv_is_bottom_spec sc v1' Hw1') Eb1 (CSInt x1) Hx1').
          + exact (proj1 (iv_is_bottom_spec sc v2' Hw2') Eb2 (CSInt x2) Hx2').
        - destruct lower, (Z.ltb res 0); simpl in *; congruence. }
      set (v1a := iv_reduce_sign sc v1 (bw_backward op s2 (negb lower))).
      set (v2a := iv_reduce_sign sc v2 (bw_backward op s1 (negb lower))).
      assert (Hw1a : wf_ival sc v1a) by (apply iv_reduce_sign_wf; assumption).
      assert (Hw2a : wf_ival sc v2a) by (apply iv_reduce_sign_wf; assumption).
      destruct (iv_is_bottom v1a || iv_is_bottom v2a).
      * apply compute_bound_loop_sound; try assumption; [apply (proj2 (Hacc_props (negb lower))) |].
        right. fold res. rewrite (proj1 (Hacc_props (negb lower))), Hres_sh, Hsign_alt.
        repeat split; assumption.
      * apply compute_bound_loop_sound; try assumption; [apply (proj2 (Hacc_props (negb lower))) |].
        right. fold res. rewrite (proj1 (Hacc_props (negb lower))), Hres_sh, Hsign_alt.
        assert (Hbr : bw_bool op (Z.ltb x1 0) (Z.ltb x2 0) = negb lower)
          by (rewrite <- bw_sign_bit; exact Hsign_alt).
        split; [reflexivity | split];
          apply iv_reduce_sign_sound; try assumption;
          [eapply bw_backward_sound_l; eassumption | eapply bw_backward_sound_r; eassumption].
    + (* Preferred sign feasible *)
      apply compute_bound_loop_sound; try assumption; [apply (proj2 (Hacc_props lower)) |].
      fold res. rewrite (proj1 (Hacc_props lower)), Hres_sh.
      destruct (Bool.bool_dec (Z.ltb res 0) lower) as [Hpr | Hnpr].
      * right. rewrite Hpr.
        assert (Hbr : bw_bool op (Z.ltb x1 0) (Z.ltb x2 0) = lower)
          by (rewrite <- bw_sign_bit; exact Hpr).
        split; [reflexivity | split];
          apply iv_reduce_sign_sound; try assumption;
          [eapply bw_backward_sound_l; eassumption | eapply bw_backward_sound_r; eassumption].
      * left. destruct lower, (Z.ltb res 0); simpl in *; try congruence; lia.
Qed.

(** ========================================================================= *)
(** Section 7: Small-set MSB-to-LSB enumeration ([compute_small_set])         *)
(** ========================================================================= *)

Definition bw_state : Type := Z * ival * ival.

Definition set_bit_state (sc : Z) (op : bw_op) (i : Z)
  (acc : list bw_state) (st : bw_state) : list bw_state :=
  let '(r, v1, v2) := st in
  let b1 := iv_extract_bit i v1 in
  let b2 := iv_extract_bit i v2 in
  match bw_forward op b1 b2 with
  | BOn => (Z.lor r (Z.shiftl 1 i), v1, v2) :: acc
  | BOff => (r, v1, v2) :: acc
  | BBoth =>
      let v1_off := iv_reduce_bit sc i v1 (bw_backward op b2 false) in
      let v2_off := iv_reduce_bit sc i v2 (bw_backward op b1 false) in
      let v1_on := iv_reduce_bit sc i v1 (bw_backward op b2 true) in
      let v2_on := iv_reduce_bit sc i v2 (bw_backward op b1 true) in
      let acc1 :=
        if iv_is_bottom v1_off || iv_is_bottom v2_off then acc
        else (r, v1_off, v2_off) :: acc in
      if iv_is_bottom v1_on || iv_is_bottom v2_on then acc1
      else (Z.lor r (Z.shiftl 1 i), v1_on, v2_on) :: acc1
  end.

Definition set_sign_state (sc : Z) (op : bw_op) (sz : nat)
  (r0 : Z) (v1 v2 : ival) : list bw_state :=
  let s1 := iv_extract_sign v1 in
  let s2 := iv_extract_sign v2 in
  let neg_mask := - Z.shiftl 1 (Z.of_nat sz) in
  match bw_forward op s1 s2 with
  | BOn => [(Z.lor neg_mask r0, v1, v2)]
  | BOff => [(r0, v1, v2)]
  | BBoth =>
      let v1_off := iv_reduce_sign sc v1 (bw_backward op s2 false) in
      let v2_off := iv_reduce_sign sc v2 (bw_backward op s1 false) in
      let v1_on := iv_reduce_sign sc v1 (bw_backward op s2 true) in
      let v2_on := iv_reduce_sign sc v2 (bw_backward op s1 true) in
      let acc1 :=
        if iv_is_bottom v1_off || iv_is_bottom v2_off then []
        else [(r0, v1_off, v2_off)] in
      if iv_is_bottom v1_on || iv_is_bottom v2_on then acc1
      else (Z.lor neg_mask r0, v1_on, v2_on) :: acc1
  end.

Fixpoint compute_small_set_loop (sc : Z) (op : bw_op) (low_k : nat)
  (steps : nat) (states : list bw_state) : option (list bw_state) :=
  match steps with
  | O => Some states
  | S steps' =>
      let i := Z.of_nat (low_k + steps') in
      let states' := fold_left (set_bit_state sc op i) states [] in
      if Z.ltb sc (Z.of_nat (length states')) then None
      else compute_small_set_loop sc op low_k steps' states'
  end.

Definition bw_state_admissible (op : bw_op) (st : bw_state) : bool :=
  let '(r, v1, v2) := st in
  match v1, v2 with
  | ISet s1, ISet s2 =>
      existsb (fun x1 => existsb (fun x2 => Z.eqb (bw_concrete op x1 x2) r) s2) s1
  | _, _ => true
  end.

Definition compute_small_set (sc : Z) (op : bw_op) (sz low_k : nat)
  (r0 : Z) (v1 v2 : ival) : option ival :=
  if Z.ltb sc 1 then None
  else if Nat.ltb sz low_k then None
  else
    let init := set_sign_state sc op sz r0 v1 v2 in
    if Z.ltb sc (Z.of_nat (length init)) then None
    else
      match compute_small_set_loop sc op low_k (sz - low_k) init with
      | None => None
      | Some final_states =>
          let kept := filter (bw_state_admissible op) final_states in
          let vals := is_of_list (map (fun st => fst (fst st)) kept) in
          if Z.leb (Z.of_nat (length vals)) sc then Some (ISet vals)
          else None
      end.

Definition state_wf (sc : Z) (st : bw_state) : Prop :=
  let '(_, v1, v2) := st in wf_ival sc v1 /\ wf_ival sc v2.

Definition state_covers (low_k k : nat) (res x1 x2 : Z) (st : bw_state) : Prop :=
  let '(r, v1, v2) := st in
  Z.shiftr r (Z.of_nat k) = Z.shiftr res (Z.of_nat k) /\
  (forall j, Z.of_nat low_k <= j < Z.of_nat k -> Z.testbit r j = false) /\
  (forall j, 0 <= j < Z.of_nat low_k -> Z.testbit r j = Z.testbit res j) /\
  gamma_ival_int v1 x1 /\ gamma_ival_int v2 x2.

Lemma set_bit_state_wf : forall sc op i acc st,
  0 <= sc ->
  Forall (state_wf sc) acc ->
  state_wf sc st ->
  Forall (state_wf sc) (set_bit_state sc op i acc st).
Proof.
  intros sc op i acc [[r v1] v2] Hsc Hacc [H1 H2].
  unfold set_bit_state.
  destruct (bw_forward op (iv_extract_bit i v1) (iv_extract_bit i v2));
    try (constructor; [split; assumption | exact Hacc]).
  destruct (iv_is_bottom _ || iv_is_bottom _);
  destruct (iv_is_bottom _ || iv_is_bottom _);
    repeat constructor; try exact Hacc; apply iv_reduce_bit_wf; assumption.
Qed.

Lemma fold_left_set_bit_wf : forall sc op i states acc,
  0 <= sc ->
  Forall (state_wf sc) states ->
  Forall (state_wf sc) acc ->
  Forall (state_wf sc) (fold_left (set_bit_state sc op i) states acc).
Proof.
  intros sc op i states.
  induction states as [| st rest IH]; intros acc Hsc Hst Hacc; simpl; [exact Hacc |].
  inversion Hst; subst.
  apply IH; [exact Hsc | assumption | apply set_bit_state_wf; assumption].
Qed.

Lemma set_bit_state_monotone : forall sc op i acc st x,
  In x acc -> In x (set_bit_state sc op i acc st).
Proof.
  intros sc op i acc [[r v1] v2] x Hin.
  unfold set_bit_state.
  destruct (bw_forward op (iv_extract_bit i v1) (iv_extract_bit i v2));
    try (right; exact Hin).
  destruct (iv_is_bottom _ || iv_is_bottom _);
  destruct (iv_is_bottom _ || iv_is_bottom _);
    simpl; auto.
Qed.

Lemma fold_left_set_bit_monotone : forall sc op i states acc x,
  In x acc -> In x (fold_left (set_bit_state sc op i) states acc).
Proof.
  intros sc op i states.
  induction states as [| st rest IH]; intros acc x Hin; simpl; [exact Hin |].
  apply IH. apply set_bit_state_monotone; exact Hin.
Qed.

Lemma set_bit_state_step : forall sc op low_k k acc st x1 x2,
  0 <= sc ->
  (low_k <= k)%nat ->
  state_wf sc st ->
  state_covers low_k (S k) (bw_concrete op x1 x2) x1 x2 st ->
  exists st', In st' (set_bit_state sc op (Z.of_nat k) acc st) /\
              state_covers low_k k (bw_concrete op x1 x2) x1 x2 st'.
Proof.
  intros sc op low_k k acc [[r v1] v2] x1 x2 Hsc Hlk [H1 H2]
         [Hsh [Hmid [Hlo [Hx1 Hx2]]]].
  set (i := Z.of_nat k) in *.
  set (res := bw_concrete op x1 x2) in *.
  assert (Hi0 : 0 <= i) by (unfold i; lia).
  assert (HSk : Z.of_nat (S k) = i + 1) by (unfold i; lia).
  rewrite HSk in Hsh, Hmid.
  assert (Hr_bi : Z.testbit r i = false) by (apply Hmid; lia).
  assert (Hr_sh0 : Z.shiftr r i = 2 * Z.shiftr r (i + 1))
    by (rewrite (z_shiftr_step r i Hi0), Hr_bi; lia).
  assert (Hr_sh1 : Z.shiftr (Z.lor r (Z.shiftl 1 i)) i = 2 * Z.shiftr r (i + 1) + 1)
    by (rewrite z_shiftr_lor_pow2 by assumption; lia).
  assert (Hres_sh : Z.shiftr res i = 2 * Z.shiftr res (i + 1) + (if Z.testbit res i then 1 else 0))
    by (apply z_shiftr_step; exact Hi0).
  assert (Hb1 : bit_gamma (iv_extract_bit i v1) (Z.testbit x1 i))
    by (apply (iv_extract_bit_sound sc); assumption).
  assert (Hb2 : bit_gamma (iv_extract_bit i v2) (Z.testbit x2 i))
    by (apply (iv_extract_bit_sound sc); assumption).
  unfold set_bit_state. fold i.
  destruct (bw_forward op (iv_extract_bit i v1) (iv_extract_bit i v2)) eqn:Ef.
  - pose proof (bw_forward_sound op _ _ _ _ Hb1 Hb2) as Hfg.
    rewrite Ef, <- bw_testbit_spec in Hfg by exact Hi0. simpl in Hfg. fold res in Hfg.
    exists (r, v1, v2). split; [left; reflexivity |].
    unfold state_covers; fold i res. rewrite Hfg in Hres_sh.
    repeat split; try assumption; try lia. intros j Hj; apply Hmid; lia.
  - pose proof (bw_forward_sound op _ _ _ _ Hb1 Hb2) as Hfg.
    rewrite Ef, <- bw_testbit_spec in Hfg by exact Hi0. simpl in Hfg. fold res in Hfg.
    exists (Z.lor r (Z.shiftl 1 i), v1, v2). split; [left; reflexivity |].
    unfold state_covers; fold i res. rewrite Hfg in Hres_sh.
    repeat split; try assumption; try lia.
    + intros j Hj. rewrite z_testbit_lor_pow2_lt by lia. apply Hmid; lia.
    + intros j Hj. rewrite z_testbit_lor_pow2_lt by lia. apply Hlo; lia.
  - set (b1 := iv_extract_bit i v1) in *.
    set (b2 := iv_extract_bit i v2) in *.
    set (v1_off := iv_reduce_bit sc i v1 (bw_backward op b2 false)).
    set (v2_off := iv_reduce_bit sc i v2 (bw_backward op b1 false)).
    set (v1_on := iv_reduce_bit sc i v1 (bw_backward op b2 true)).
    set (v2_on := iv_reduce_bit sc i v2 (bw_backward op b1 true)).
    destruct (Z.testbit res i) eqn:Hbit.
    + assert (Hbr : bw_bool op (Z.testbit x1 i) (Z.testbit x2 i) = true)
        by (rewrite <- bw_testbit_spec by exact Hi0; exact Hbit).
      assert (Hx1' : gamma_ival_int v1_on x1)
        by (apply iv_reduce_bit_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption]).
      assert (Hx2' : gamma_ival_int v2_on x2)
        by (apply iv_reduce_bit_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption]).
      assert (Hnb : iv_is_bottom v1_on || iv_is_bottom v2_on = false).
      { destruct (iv_is_bottom v1_on) eqn:E1;
          [exfalso; exact (proj1 (iv_is_bottom_spec sc v1_on (iv_reduce_bit_wf sc i v1 _ Hsc H1)) E1 (CSInt x1) Hx1') |].
        destruct (iv_is_bottom v2_on) eqn:E2;
          [exfalso; exact (proj1 (iv_is_bottom_spec sc v2_on (iv_reduce_bit_wf sc i v2 _ Hsc H2)) E2 (CSInt x2) Hx2') |].
        reflexivity. }
      rewrite Hnb.
      exists (Z.lor r (Z.shiftl 1 i), v1_on, v2_on). split; [left; reflexivity |].
      unfold state_covers; fold i res. rewrite ?Hbit in Hres_sh.
      repeat split; try assumption; try lia.
      * intros j Hj. rewrite z_testbit_lor_pow2_lt by lia. apply Hmid; lia.
      * intros j Hj. rewrite z_testbit_lor_pow2_lt by lia. apply Hlo; lia.
    + assert (Hbr : bw_bool op (Z.testbit x1 i) (Z.testbit x2 i) = false)
        by (rewrite <- bw_testbit_spec by exact Hi0; exact Hbit).
      assert (Hx1' : gamma_ival_int v1_off x1)
        by (apply iv_reduce_bit_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption]).
      assert (Hx2' : gamma_ival_int v2_off x2)
        by (apply iv_reduce_bit_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption]).
      assert (Hnb : iv_is_bottom v1_off || iv_is_bottom v2_off = false).
      { destruct (iv_is_bottom v1_off) eqn:E1;
          [exfalso; exact (proj1 (iv_is_bottom_spec sc v1_off (iv_reduce_bit_wf sc i v1 _ Hsc H1)) E1 (CSInt x1) Hx1') |].
        destruct (iv_is_bottom v2_off) eqn:E2;
          [exfalso; exact (proj1 (iv_is_bottom_spec sc v2_off (iv_reduce_bit_wf sc i v2 _ Hsc H2)) E2 (CSInt x2) Hx2') |].
        reflexivity. }
      rewrite Hnb.
      exists (r, v1_off, v2_off). split.
      * destruct (iv_is_bottom v1_on || iv_is_bottom v2_on); [left; reflexivity | right; left; reflexivity].
      * unfold state_covers; fold i res. rewrite ?Hbit in Hres_sh.
        repeat split; try assumption; try lia.
        intros j Hj; apply Hmid; lia.
Qed.

Lemma fold_left_set_bit_cover : forall sc op low_k k states acc x1 x2,
  0 <= sc ->
  (low_k <= k)%nat ->
  Forall (state_wf sc) states ->
  (exists st, In st states /\ state_covers low_k (S k) (bw_concrete op x1 x2) x1 x2 st) ->
  exists st', In st' (fold_left (set_bit_state sc op (Z.of_nat k)) states acc) /\
              state_covers low_k k (bw_concrete op x1 x2) x1 x2 st'.
Proof.
  intros sc op low_k k states.
  induction states as [| st rest IH]; intros acc x1 x2 Hsc Hlk Hwf [s [Hs Hcov]]; simpl in *.
  - contradiction.
  - inversion Hwf; subst.
    destruct Hs as [<- | Hin].
    + destruct (set_bit_state_step sc op low_k k acc st x1 x2 Hsc Hlk ltac:(assumption) Hcov)
        as [st' [Hin' Hcov']].
      exists st'. split; [apply fold_left_set_bit_monotone; exact Hin' | exact Hcov'].
    + apply IH; [exact Hsc | exact Hlk | assumption | exists s; split; assumption].
Qed.

Lemma compute_small_set_loop_sound : forall sc op low_k steps states final x1 x2,
  0 <= sc ->
  Forall (state_wf sc) states ->
  (exists st, In st states /\ state_covers low_k (low_k + steps) (bw_concrete op x1 x2) x1 x2 st) ->
  compute_small_set_loop sc op low_k steps states = Some final ->
  exists st', In st' final /\ state_covers low_k low_k (bw_concrete op x1 x2) x1 x2 st'.
Proof.
  intros sc op low_k steps.
  induction steps as [| steps' IH]; intros states final x1 x2 Hsc Hwf Hcov Hres; simpl in *.
  - inversion Hres; subst final.
    replace (low_k + 0)%nat with low_k in Hcov by lia. exact Hcov.
  - destruct (Z.ltb sc (Z.of_nat (length (fold_left (set_bit_state sc op (Z.of_nat (low_k + steps'))) states []))));
      [discriminate |].
    eapply IH; [exact Hsc | apply fold_left_set_bit_wf; [exact Hsc | exact Hwf | constructor] | | exact Hres].
    apply fold_left_set_bit_cover; [exact Hsc | lia | exact Hwf |].
    replace (S (low_k + steps')) with (low_k + S steps')%nat by lia. exact Hcov.
Qed.

Lemma state_covers_done_eq : forall low_k res x1 x2 r v1 v2,
  state_covers low_k low_k res x1 x2 (r, v1, v2) ->
  r = res.
Proof.
  intros low_k res x1 x2 r v1 v2 [Hsh [_ [Hlo _]]].
  apply Z.bits_inj'. intros j Hj.
  destruct (Z.lt_ge_cases j (Z.of_nat low_k)) as [Hlt | Hge].
  - apply Hlo; lia.
  - replace j with ((j - Z.of_nat low_k) + Z.of_nat low_k) by lia.
    rewrite <- !Z.shiftr_spec by lia. rewrite Hsh. reflexivity.
Qed.

Theorem compute_small_set_wf : forall sc op sz low_k r0 v1 v2 res,
  compute_small_set sc op sz low_k r0 v1 v2 = Some res ->
  wf_ival sc res.
Proof.
  intros sc op sz low_k r0 v1 v2 res Heq.
  unfold compute_small_set in Heq; cbv zeta in Heq.
  destruct (Z.ltb sc 1); [discriminate |].
  destruct (Nat.ltb sz low_k); [discriminate |].
  set (init := set_sign_state sc op sz r0 v1 v2) in *.
  destruct (Z.ltb sc (Z.of_nat (length init))); [discriminate |].
  destruct (compute_small_set_loop sc op low_k (sz - low_k) init) as [fs|]; [| discriminate].
  set (s := is_of_list (map (fun st : Z * ival * ival => fst (fst st)) (filter (bw_state_admissible op) fs))) in *.
  destruct (Z.leb_spec (Z.of_nat (length s)) sc); [| discriminate].
  inversion Heq; subst res.
  split; [apply is_of_list_sorted | exact H].
Qed.

Theorem compute_small_set_sound : forall sc op sz low_k r0 v1 v2 res x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  z_sign_bits (bw_concrete op x1 x2) <= Z.of_nat sz ->
  0 <= r0 < Z.pow 2 (Z.of_nat low_k) ->
  Z.modulo (bw_concrete op x1 x2) (Z.pow 2 (Z.of_nat low_k)) = r0 ->
  compute_small_set sc op sz low_k r0 v1 v2 = Some res ->
  gamma_ival_int res (bw_concrete op x1 x2).
Proof.
  intros sc op sz low_k r0 v1 v2 res x1 x2 Hsc H1 H2 Hx1 Hx2 Hsb Hr0 Hmod Heq.
  unfold compute_small_set in Heq; cbv zeta in Heq.
  destruct (Z.ltb sc 1); [discriminate |].
  destruct (Nat.ltb_spec sz low_k) as [| Hle_lk]; [discriminate |].
  set (init := set_sign_state sc op sz r0 v1 v2) in *.
  destruct (Z.ltb sc (Z.of_nat (length init))); [discriminate |].
  destruct (compute_small_set_loop sc op low_k (sz - low_k) init) as [fs|] eqn:Eloop; [| discriminate].
  set (s := is_of_list (map (fun st : Z * ival * ival => fst (fst st)) (filter (bw_state_admissible op) fs))) in *.
  destruct (Z.leb (Z.of_nat (length s)) sc); [| discriminate].
  inversion Heq; subst res; clear Heq.
  set (c := bw_concrete op x1 x2) in *.
  assert (Hr0_hi : forall j, Z.of_nat low_k <= j -> Z.testbit r0 j = false).
  { intros j Hj. destruct (Z.eq_dec r0 0) as [-> | Hrnz]; [apply Z.bits_0 |].
    apply Z.bits_above_log2; [lia |].
    assert (Hlog : Z.log2 r0 < Z.of_nat low_k) by (apply Z.log2_lt_pow2; lia). lia. }
  assert (Hr0_lo : forall j, 0 <= j < Z.of_nat low_k -> Z.testbit r0 j = Z.testbit c j).
  { intros j Hj. rewrite <- Hmod, Z.mod_pow2_bits_low by lia. reflexivity. }
  assert (Hc_sh : Z.shiftr c (Z.of_nat sz) = if Z.ltb c 0 then -1 else 0)
    by (apply z_shiftr_above_sign_bits; lia).
  assert (Hsh_pos : Z.shiftr r0 (Z.of_nat sz) = 0).
  { apply Z.bits_inj'. intros j Hj. rewrite Z.shiftr_spec, Z.bits_0 by exact Hj.
    apply Hr0_hi; lia. }
  assert (Hsh_neg : Z.shiftr (Z.lor (- Z.shiftl 1 (Z.of_nat sz)) r0) (Z.of_nat sz) = -1).
  { apply Z.bits_inj'. intros j Hj.
    rewrite Z.shiftr_spec, Z.lor_spec by exact Hj.
    rewrite <- Z.shiftr_spec, z_shiftr_neg_pow2 by lia.
    replace (-1) with (Z.lnot 0) by reflexivity.
    rewrite Z.lnot_spec, Z.bits_0 by exact Hj. reflexivity. }
  assert (Hinit_wf : Forall (state_wf sc) init).
  { unfold init, set_sign_state.
    destruct (bw_forward op (iv_extract_sign v1) (iv_extract_sign v2));
      try (repeat constructor; assumption).
    destruct (iv_is_bottom _ || iv_is_bottom _);
    destruct (iv_is_bottom _ || iv_is_bottom _);
      repeat constructor; apply iv_reduce_sign_wf; assumption. }
  assert (Hinit_cov : exists st, In st init /\ state_covers low_k sz c x1 x2 st).
  { unfold init, set_sign_state.
    assert (Hs1 : bit_gamma (iv_extract_sign v1) (Z.ltb x1 0)) by (apply (iv_extract_sign_sound sc); assumption).
    assert (Hs2 : bit_gamma (iv_extract_sign v2) (Z.ltb x2 0)) by (apply (iv_extract_sign_sound sc); assumption).
    destruct (bw_forward op (iv_extract_sign v1) (iv_extract_sign v2)) eqn:Ef.
    - pose proof (bw_forward_sound op _ _ _ _ Hs1 Hs2) as Hfg.
      rewrite Ef, <- bw_sign_bit in Hfg. simpl in Hfg. fold c in Hfg.
      exists (r0, v1, v2). split; [left; reflexivity |].
      unfold state_covers; rewrite Hsh_pos, Hc_sh, Hfg.
      repeat split; try assumption. intros j Hj; apply Hr0_hi; lia.
    - pose proof (bw_forward_sound op _ _ _ _ Hs1 Hs2) as Hfg.
      rewrite Ef, <- bw_sign_bit in Hfg. simpl in Hfg. fold c in Hfg.
      exists (Z.lor (- Z.shiftl 1 (Z.of_nat sz)) r0, v1, v2). split; [left; reflexivity |].
      unfold state_covers; rewrite Hsh_neg, Hc_sh, Hfg.
      repeat split; try assumption.
      + intros j Hj. rewrite Z.lor_spec, z_testbit_neg_pow2_lt, Hr0_hi by lia. reflexivity.
      + intros j Hj. rewrite Z.lor_spec, z_testbit_neg_pow2_lt by lia. simpl. apply Hr0_lo; lia.
    - set (s1 := iv_extract_sign v1) in *.
      set (s2 := iv_extract_sign v2) in *.
      set (v1_off := iv_reduce_sign sc v1 (bw_backward op s2 false)).
      set (v2_off := iv_reduce_sign sc v2 (bw_backward op s1 false)).
      set (v1_on := iv_reduce_sign sc v1 (bw_backward op s2 true)).
      set (v2_on := iv_reduce_sign sc v2 (bw_backward op s1 true)).
      destruct (Z.ltb c 0) eqn:Hcs.
      + assert (Hbr : bw_bool op (Z.ltb x1 0) (Z.ltb x2 0) = true)
          by (rewrite <- bw_sign_bit; exact Hcs).
        assert (Hx1' : gamma_ival_int v1_on x1)
          by (apply iv_reduce_sign_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption]).
        assert (Hx2' : gamma_ival_int v2_on x2)
          by (apply iv_reduce_sign_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption]).
        assert (Hnb : iv_is_bottom v1_on || iv_is_bottom v2_on = false).
        { destruct (iv_is_bottom v1_on) eqn:E1;
            [exfalso; exact (proj1 (iv_is_bottom_spec sc v1_on (iv_reduce_sign_wf sc v1 _ Hsc H1)) E1 (CSInt x1) Hx1') |].
          destruct (iv_is_bottom v2_on) eqn:E2;
            [exfalso; exact (proj1 (iv_is_bottom_spec sc v2_on (iv_reduce_sign_wf sc v2 _ Hsc H2)) E2 (CSInt x2) Hx2') |].
          reflexivity. }
        rewrite Hnb.
        exists (Z.lor (- Z.shiftl 1 (Z.of_nat sz)) r0, v1_on, v2_on).
        split; [left; reflexivity |].
        unfold state_covers; rewrite Hsh_neg, Hc_sh; rewrite ?Hcs.
        repeat split; try assumption.
        * intros j Hj. rewrite Z.lor_spec, z_testbit_neg_pow2_lt, Hr0_hi by lia. reflexivity.
        * intros j Hj. rewrite Z.lor_spec, z_testbit_neg_pow2_lt by lia. simpl. apply Hr0_lo; lia.
      + assert (Hbr : bw_bool op (Z.ltb x1 0) (Z.ltb x2 0) = false)
          by (rewrite <- bw_sign_bit; exact Hcs).
        assert (Hx1' : gamma_ival_int v1_off x1)
          by (apply iv_reduce_sign_sound; [exact H1 | exact Hx1 | eapply bw_backward_sound_l; eassumption]).
        assert (Hx2' : gamma_ival_int v2_off x2)
          by (apply iv_reduce_sign_sound; [exact H2 | exact Hx2 | eapply bw_backward_sound_r; eassumption]).
        assert (Hnb : iv_is_bottom v1_off || iv_is_bottom v2_off = false).
        { destruct (iv_is_bottom v1_off) eqn:E1;
            [exfalso; exact (proj1 (iv_is_bottom_spec sc v1_off (iv_reduce_sign_wf sc v1 _ Hsc H1)) E1 (CSInt x1) Hx1') |].
          destruct (iv_is_bottom v2_off) eqn:E2;
            [exfalso; exact (proj1 (iv_is_bottom_spec sc v2_off (iv_reduce_sign_wf sc v2 _ Hsc H2)) E2 (CSInt x2) Hx2') |].
          reflexivity. }
        rewrite Hnb.
        exists (r0, v1_off, v2_off).
        split; [destruct (iv_is_bottom v1_on || iv_is_bottom v2_on); [left | right; left]; reflexivity |].
        unfold state_covers; rewrite Hsh_pos, Hc_sh; rewrite ?Hcs.
        repeat split; try assumption. intros j Hj; apply Hr0_hi; lia. }
  assert (Hcov_sub : exists st, In st init /\ state_covers low_k (low_k + (sz - low_k)) c x1 x2 st)
    by (replace (low_k + (sz - low_k))%nat with sz by lia; exact Hinit_cov).
  destruct (compute_small_set_loop_sound sc op low_k (sz - low_k) init fs x1 x2
              Hsc Hinit_wf Hcov_sub Eloop)
    as [[[rf vf1] vf2] [Hfs Hfcov]].
  pose proof (state_covers_done_eq low_k c x1 x2 rf vf1 vf2 Hfcov) as Hr_eq.
  subst rf.
  unfold gamma_ival_int, gamma_ival.
  apply is_of_list_sound.
  apply in_map_iff. exists (c, vf1, vf2). split; [reflexivity |].
  apply filter_In. split; [exact Hfs |].
  unfold bw_state_admissible.
  destruct Hfcov as [_ [_ [_ [Hfx1 Hfx2]]]].
  destruct vf1 as [s1 | | |], vf2 as [s2 | | |]; try reflexivity.
  apply existsb_exists. exists x1. split; [exact Hfx1 |].
  apply existsb_exists. exists x2. split; [exact Hfx2 | apply Z.eqb_refl].
Qed.

(** ========================================================================= *)
(** Section 8: Top-level precise bitwise operators + CompCert 3.18 bridges    *)
(** ========================================================================= *)

Definition iv_bitwise_precise (sc : Z) (op : bw_op) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | IFloat32 _, _ | IFloat64 _, _ | _, IFloat32 _ | _, IFloat64 _ => iv_top
  | ISet s1, ISet s2 =>
      is_promote_or_set sc (is_map2 (bw_concrete op) s1 s2)
  | _, _ =>
      let '(r, low_k) := compute_modulo op v1 v2 in
      let modu := Z.shiftl 1 (Z.of_nat low_k) in
      match bw_result_size op v1 v2 with
      | None => iv_inject_interval sc None None r modu
      | Some sz =>
          if Z.ltb 4096 sz then iv_inject_interval sc None None r modu
          else
            let sz_n := Z.to_nat sz in
            match compute_small_set sc op sz_n low_k r v1 v2 with
            | Some res => res
            | None =>
                let mn := compute_bound sc op sz_n v1 v2 true in
                let mx := compute_bound sc op sz_n v1 v2 false in
                iv_inject_interval sc (Some mn) (Some mx) r modu
            end
      end
  end.

Definition iv_bitwise_and_precise (sc : Z) (v1 v2 : ival) : ival :=
  iv_bitwise_precise sc BWAnd v1 v2.

Definition iv_bitwise_or_precise (sc : Z) (v1 v2 : ival) : ival :=
  iv_bitwise_precise sc BWOr v1 v2.

Definition iv_bitwise_xor_precise (sc : Z) (v1 v2 : ival) : ival :=
  iv_bitwise_precise sc BWXor v1 v2.

Theorem iv_bitwise_precise_wf : forall sc op v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_bitwise_precise sc op v1 v2).
Proof.
  intros sc op v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [iv_bitwise_precise];
    try (apply iv_bottom_wf; exact Hsc);
    try apply (iv_top_wf sc);
    try (apply is_promote_or_set_wf; apply is_map2_sorted);
    destruct (compute_modulo op _ _) as [r low_k];
    destruct (bw_result_size op _ _) as [sz|];
    try (apply iv_inject_interval_wf; exact Hsc);
    destruct (Z.ltb 4096 sz);
    try (apply iv_inject_interval_wf; exact Hsc);
    destruct (compute_small_set sc op (Z.to_nat sz) low_k r _ _) as [res|] eqn:Es;
    [eapply compute_small_set_wf; eassumption
    | apply iv_inject_interval_wf; exact Hsc
    | eapply compute_small_set_wf; eassumption
    | apply iv_inject_interval_wf; exact Hsc
    | eapply compute_small_set_wf; eassumption
    | apply iv_inject_interval_wf; exact Hsc].
Qed.

Theorem iv_bitwise_precise_sound : forall sc op v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (iv_bitwise_precise sc op v1 v2) (bw_concrete op x1 x2).
Proof.
  intros sc op v1 v2 x1 x2 Hsc H1 H2 Hx1 Hx2.
  destruct v1 as [[| x1' xs1] | f1 | f1 | t1],
           v2 as [[| x2' xs2] | f2 | f2 | t2];
    cbn [iv_bitwise_precise];
    unfold gamma_ival_int, gamma_ival in Hx1, Hx2; simpl in Hx1, Hx2;
    try contradiction.
  1: { apply is_promote_or_set_sound; [apply is_map2_sorted |].
       apply is_map2_sound. exists x1, x2; repeat split; assumption. }
  (* ISet / ITop, ITop / ISet, ITop / ITop share identical proof *)
  all: destruct (compute_modulo op _ _) as [r low_k] eqn:Emod;
      pose proof (compute_modulo_sound sc op _ _ r low_k H1 H2 Emod) as [Hr_bd Hmod_eq];
      assert (Hm_pos : 0 < Z.shiftl 1 (Z.of_nat low_k))
        by (rewrite Z.shiftl_1_l; apply Z.pow_pos_nonneg; lia);
      assert (Hmod_ok : Z.modulo (bw_concrete op x1 x2) (Z.shiftl 1 (Z.of_nat low_k)) =
                        Z.modulo r (Z.shiftl 1 (Z.of_nat low_k)))
        by (rewrite Z.shiftl_1_l, Hmod_eq by assumption; symmetry; apply Z.mod_small; exact Hr_bd);
      destruct (bw_result_size op _ _) as [sz|] eqn:Esz;
      [| apply iv_inject_interval_sound; [exact Hm_pos | exact I | exact I | exact Hmod_ok]];
      destruct (Z.ltb 4096 sz);
      [apply iv_inject_interval_sound; [exact Hm_pos | exact I | exact I | exact Hmod_ok] |];
      pose proof (bw_result_size_nonneg op _ _ sz Esz) as Hsz0;
      pose proof (bw_result_size_sound sc op _ _ sz x1 x2 H1 H2 Esz Hx1 Hx2) as Hsb;
      rewrite <- (Z2Nat.id sz Hsz0) in Hsb;
      destruct (compute_small_set sc op (Z.to_nat sz) low_k r _ _) as [res|] eqn:Ess;
      [exact (compute_small_set_sound sc op (Z.to_nat sz) low_k r _ _ res x1 x2 Hsc H1 H2 Hx1 Hx2 Hsb Hr_bd (Hmod_eq x1 x2 Hx1 Hx2) Ess) |];
      apply iv_inject_interval_sound; try assumption;
      [exact (compute_bound_sound sc op (Z.to_nat sz) _ _ true x1 x2 Hsc H1 H2 Hx1 Hx2 Hsb)
      | exact (compute_bound_sound sc op (Z.to_nat sz) _ _ false x1 x2 Hsc H1 H2 Hx1 Hx2 Hsb)].
Qed.

Theorem iv_bitwise_and_precise_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_bitwise_and_precise sc v1 v2).
Proof. intros; apply iv_bitwise_precise_wf; assumption. Qed.

Theorem iv_bitwise_and_precise_sound : forall sc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (iv_bitwise_and_precise sc v1 v2) (Z.land x1 x2).
Proof. intros; apply (iv_bitwise_precise_sound sc BWAnd); assumption. Qed.

Theorem iv_bitwise_or_precise_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_bitwise_or_precise sc v1 v2).
Proof. intros; apply iv_bitwise_precise_wf; assumption. Qed.

Theorem iv_bitwise_or_precise_sound : forall sc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (iv_bitwise_or_precise sc v1 v2) (Z.lor x1 x2).
Proof. intros; apply (iv_bitwise_precise_sound sc BWOr); assumption. Qed.

Theorem iv_bitwise_xor_precise_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_bitwise_xor_precise sc v1 v2).
Proof. intros; apply iv_bitwise_precise_wf; assumption. Qed.

Theorem iv_bitwise_xor_precise_sound : forall sc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (iv_bitwise_xor_precise sc v1 v2) (Z.lxor x1 x2).
Proof. intros; apply (iv_bitwise_precise_sound sc BWXor); assumption. Qed.

(** CompCert 3.18 bridges for [Int.and], [Int.or], [Int.xor] (unsigned & signed) *)

Lemma bw_eqm_of_mod_eq : forall a b,
  a mod (Z.pow 2 32) = b mod (Z.pow 2 32) -> Int.eqm a b.
Proof.
  intros a b H.
  unfold Int.eqm, Zbits.eqmod.
  change Int.modulus with (Z.pow 2 32).
  pose proof (Z.div_mod a (Z.pow 2 32) ltac:(lia)) as Ha.
  pose proof (Z.div_mod b (Z.pow 2 32) ltac:(lia)) as Hb.
  exists (a / Z.pow 2 32 - b / Z.pow 2 32). lia.
Qed.

Theorem compcert_iv_bitwise_and_unsigned_sound : forall sc v1 v2 (x y : Int.int),
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 (Int.unsigned x) ->
  gamma_ival_int v2 (Int.unsigned y) ->
  gamma_ival_int (iv_bitwise_and_precise sc v1 v2) (Int.unsigned (Int.and x y)).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy.
  unfold Int.and. rewrite Int.unsigned_repr.
  - apply iv_bitwise_and_precise_sound; assumption.
  - pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
    pose proof (IvalCompCertBridge.z_land_unsigned_range 32 (Int.unsigned x) (Int.unsigned y)).
    unfold Int.max_unsigned; change Int.modulus with (Z.pow 2 32) in *; lia.
Qed.

Theorem compcert_iv_bitwise_and_signed_sound : forall sc v1 v2 (x y : Int.int),
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 (Int.signed x) ->
  gamma_ival_int v2 (Int.signed y) ->
  gamma_ival_int (iv_bitwise_and_precise sc v1 v2) (Int.signed (Int.and x y)).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy.
  replace (Int.and x y) with (Int.repr (Z.land (Int.signed x) (Int.signed y))).
  - rewrite Int.signed_repr.
    + apply iv_bitwise_and_precise_sound; assumption.
    + pose proof (Int.signed_range x). pose proof (Int.signed_range y).
      pose proof (IvalCompCertBridge.z_land_signed_range 32 (Int.signed x) (Int.signed y)).
      change Int.min_signed with (- Z.pow 2 (32 - 1)) in *.
      change Int.max_signed with (Z.pow 2 (32 - 1) - 1) in *. lia.
  - unfold Int.and. apply Int.eqm_samerepr. apply bw_eqm_of_mod_eq.
    apply IvalCompCertBridge.z_land_mod_compat;
      [| apply IvalCompCertBridge.int_signed_mod_unsigned | apply IvalCompCertBridge.int_signed_mod_unsigned]; lia.
Qed.

Theorem compcert_iv_bitwise_or_unsigned_sound : forall sc v1 v2 (x y : Int.int),
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 (Int.unsigned x) ->
  gamma_ival_int v2 (Int.unsigned y) ->
  gamma_ival_int (iv_bitwise_or_precise sc v1 v2) (Int.unsigned (Int.or x y)).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy.
  unfold Int.or. rewrite Int.unsigned_repr.
  - apply iv_bitwise_or_precise_sound; assumption.
  - pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
    pose proof (IvalCompCertBridge.z_lor_unsigned_range 32 (Int.unsigned x) (Int.unsigned y)).
    unfold Int.max_unsigned; change Int.modulus with (Z.pow 2 32) in *; lia.
Qed.

Theorem compcert_iv_bitwise_or_signed_sound : forall sc v1 v2 (x y : Int.int),
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 (Int.signed x) ->
  gamma_ival_int v2 (Int.signed y) ->
  gamma_ival_int (iv_bitwise_or_precise sc v1 v2) (Int.signed (Int.or x y)).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy.
  replace (Int.or x y) with (Int.repr (Z.lor (Int.signed x) (Int.signed y))).
  - rewrite Int.signed_repr.
    + apply iv_bitwise_or_precise_sound; assumption.
    + pose proof (Int.signed_range x). pose proof (Int.signed_range y).
      pose proof (IvalCompCertBridge.z_lor_signed_range 32 (Int.signed x) (Int.signed y)).
      change Int.min_signed with (- Z.pow 2 (32 - 1)) in *.
      change Int.max_signed with (Z.pow 2 (32 - 1) - 1) in *. lia.
  - unfold Int.or. apply Int.eqm_samerepr. apply bw_eqm_of_mod_eq.
    apply IvalCompCertBridge.z_lor_mod_compat;
      [| apply IvalCompCertBridge.int_signed_mod_unsigned | apply IvalCompCertBridge.int_signed_mod_unsigned]; lia.
Qed.

Theorem compcert_iv_bitwise_xor_unsigned_sound : forall sc v1 v2 (x y : Int.int),
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 (Int.unsigned x) ->
  gamma_ival_int v2 (Int.unsigned y) ->
  gamma_ival_int (iv_bitwise_xor_precise sc v1 v2) (Int.unsigned (Int.xor x y)).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy.
  unfold Int.xor. rewrite Int.unsigned_repr.
  - apply iv_bitwise_xor_precise_sound; assumption.
  - pose proof (Int.unsigned_range x). pose proof (Int.unsigned_range y).
    pose proof (IvalCompCertBridge.z_lxor_unsigned_range 32 (Int.unsigned x) (Int.unsigned y)).
    unfold Int.max_unsigned; change Int.modulus with (Z.pow 2 32) in *; lia.
Qed.

Theorem compcert_iv_bitwise_xor_signed_sound : forall sc v1 v2 (x y : Int.int),
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 (Int.signed x) ->
  gamma_ival_int v2 (Int.signed y) ->
  gamma_ival_int (iv_bitwise_xor_precise sc v1 v2) (Int.signed (Int.xor x y)).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy.
  replace (Int.xor x y) with (Int.repr (Z.lxor (Int.signed x) (Int.signed y))).
  - rewrite Int.signed_repr.
    + apply iv_bitwise_xor_precise_sound; assumption.
    + pose proof (Int.signed_range x). pose proof (Int.signed_range y).
      pose proof (IvalCompCertBridge.z_lxor_signed_range 32 (Int.signed x) (Int.signed y)).
      change Int.min_signed with (- Z.pow 2 (32 - 1)) in *.
      change Int.max_signed with (Z.pow 2 (32 - 1) - 1) in *. lia.
  - unfold Int.xor. apply Int.eqm_samerepr. apply bw_eqm_of_mod_eq.
    apply IvalCompCertBridge.z_lxor_mod_compat;
      [| apply IvalCompCertBridge.int_signed_mod_unsigned | apply IvalCompCertBridge.int_signed_mod_unsigned]; lia.
Qed.
