From Stdlib Require Import ZArith Lia Bool.
From IvalVerified Require Import IvalSpec IvalExtended.
Open Scope Z_scope.

(** Wave 1 sign and bit reduction operations:
    - [reduce_sign]: exact sign-bit reduction ([b = true] keeps [x < 0];
      [b = false] keeps [0 <= x]), fixing upstream Frama-C [Int_interval.reduce_sign]
      whose inverted [all_positives]/[all_negatives] fast-path guards return
      unreduced or expanded intervals instead of reducing or returning [Bottom].
    - [reduce_bit]: sound bit-level bound tightening for [Z.testbit x i = b]
      over infinite two's-complement integers, aligned to congruence [(rem, modu)]. *)

(** ========================================================================= *)
(** 1. Exact sign reduction: [reduce_sign].                                   *)
(** ========================================================================= *)

Definition reduce_sign (t : itv) (b : bool) : or_bottom itv :=
  let r := t.(rem) in
  let m := t.(modu) in
  if b then
    (* Sign bit = 1: retain only x < 0 (i.e., x <= -1). *)
    let mx' :=
      match t.(max) with
      | Some u => if Z.ltb u 0 then Some u else Some (round_down_to_r (-1) r m)
      | None => Some (round_down_to_r (-1) r m)
      end in
    make_or_bottom t.(min) mx' r m
  else
    (* Sign bit = 0: retain only x >= 0. *)
    let mn' :=
      match t.(min) with
      | Some l => if Z.leb 0 l then Some l else Some (round_up_to_r 0 r m)
      | None => Some (round_up_to_r 0 r m)
      end in
    make_or_bottom mn' t.(max) r m.

Theorem reduce_sign_wf : forall t b res,
  wf t ->
  reduce_sign t b = Value res ->
  wf res.
Proof.
  intros [mn mx r m] b res [Hm [Hr [Hmn [Hmx Hord]]]] Hres.
  unfold reduce_sign in Hres; simpl in *.
  destruct b.
  - eapply make_or_bottom_wf; [exact Hm | exact Hr | exact Hmn | | exact Hres].
    destruct mx as [u|].
    + destruct (Z.ltb_spec u 0); [exact Hmx | apply round_down_to_r_mod; assumption].
    + apply round_down_to_r_mod; assumption.
  - eapply make_or_bottom_wf; [exact Hm | exact Hr | | exact Hmx | exact Hres].
    destruct mn as [l|].
    + destruct (Z.leb_spec 0 l); [exact Hmn | apply round_up_to_r_mod; assumption].
    + apply round_up_to_r_mod; assumption.
Qed.

Theorem reduce_sign_exact : forall t (b : bool) x,
  wf t ->
  ((gamma t x /\ (if b then x < 0 else 0 <= x)) <->
   match reduce_sign t b with
   | Bottom => Logic.False
   | Value r => gamma r x
   end).
Proof.
  intros [mn mx r m] b x [Hm [Hr [Hmn [Hmx Hord]]]].
  unfold reduce_sign; simpl in *.
  destruct b.
  - (* b = true: x < 0 *)
    set (mx' :=
      match mx with
      | Some u => if Z.ltb u 0 then Some u else Some (round_down_to_r (-1) r m)
      | None => Some (round_down_to_r (-1) r m)
      end).
    assert (Hmx' : match mx' with None => Logic.True | Some b0 => Z.modulo b0 m = r end).
    { unfold mx'. destruct mx as [u|].
      - destruct (Z.ltb_spec u 0); [exact Hmx | apply round_down_to_r_mod; assumption].
      - apply round_down_to_r_mod; assumption. }
    rewrite <- (make_or_bottom_sound mn mx' r m x Hm Hr Hmn Hmx').
    unfold gamma, bound_le, bound_ge, mx'; simpl.
    pose proof (round_down_to_r_bounds (-1) r m Hm) as Hrd.
    destruct mx as [u|].
    + destruct (Z.ltb_spec u 0) as [Hu | Hu]; simpl.
      * split; [intros [[Hlo [Hhi Hxm]] _]; repeat split; assumption
              | intros [Hlo [Hhi Hxm]]; split; [repeat split; assumption | lia]].
      * split.
        -- intros [[Hlo [Hhi Hxm]] Hxneg]. repeat split; try assumption.
           apply round_down_to_r_greatest; [exact Hm | exact Hr | lia | exact Hxm].
        -- intros [Hlo [Hhi Hxm]]. split; [repeat split; try assumption; lia | lia].
    + simpl. split.
      * intros [[Hlo [_ Hxm]] Hxneg]. repeat split; try assumption.
        apply round_down_to_r_greatest; [exact Hm | exact Hr | lia | exact Hxm].
      * intros [Hlo [Hhi Hxm]]. split; [repeat split; assumption | lia].
  - (* b = false: 0 <= x *)
    set (mn' :=
      match mn with
      | Some l => if Z.leb 0 l then Some l else Some (round_up_to_r 0 r m)
      | None => Some (round_up_to_r 0 r m)
      end).
    assert (Hmn' : match mn' with None => Logic.True | Some a0 => Z.modulo a0 m = r end).
    { unfold mn'. destruct mn as [l|].
      - destruct (Z.leb_spec 0 l); [exact Hmn | apply round_up_to_r_mod; assumption].
      - apply round_up_to_r_mod; assumption. }
    rewrite <- (make_or_bottom_sound mn' mx r m x Hm Hr Hmn' Hmx).
    unfold gamma, bound_le, bound_ge, mn'; simpl.
    pose proof (round_up_to_r_bounds 0 r m Hm) as Hru.
    destruct mn as [l|].
    + destruct (Z.leb_spec 0 l) as [Hl | Hl]; simpl.
      * split; [intros [[Hlo [Hhi Hxm]] _]; repeat split; assumption
              | intros [Hlo [Hhi Hxm]]; split; [repeat split; assumption | lia]].
      * split.
        -- intros [[Hlo [Hhi Hxm]] Hxpos]. repeat split; try assumption.
           apply round_up_to_r_least; [exact Hm | exact Hr | lia | exact Hxm].
        -- intros [Hlo [Hhi Hxm]]. split; [repeat split; try assumption; lia | lia].
    + simpl. split.
      * intros [[_ [Hhi Hxm]] Hxpos]. repeat split; try assumption.
        apply round_up_to_r_least; [exact Hm | exact Hr | lia | exact Hxm].
      * intros [Hlo [Hhi Hxm]]. split; [repeat split; assumption | lia].
Qed.

Theorem reduce_sign_sound : forall t (b : bool) x,
  wf t ->
  gamma t x ->
  (if b then x < 0 else 0 <= x) ->
  match reduce_sign t b with
  | Bottom => Logic.False
  | Value r => gamma r x
  end.
Proof.
  intros t b x Hwf Hx Hs.
  apply (proj1 (reduce_sign_exact t b x Hwf)). split; assumption.
Qed.

Theorem reduce_sign_subset : forall t (b : bool) r,
  wf t ->
  reduce_sign t b = Value r ->
  forall x, gamma r x -> gamma t x /\ (if b then x < 0 else 0 <= x).
Proof.
  intros t b r Hwf Hr x Hx.
  apply (proj2 (reduce_sign_exact t b x Hwf)).
  rewrite Hr. exact Hx.
Qed.

(** ========================================================================= *)
(** 2. Computable bit test [z_testbit] and bit-level reduction [reduce_bit].  *)
(** ========================================================================= *)

Definition z_testbit (x i : Z) : bool :=
  if Z.ltb i 0 then false
  else Z.eqb (Z.land (Z.shiftr x i) 1) 1.

Lemma z_testbit_eq : forall x i, z_testbit x i = Z.testbit x i.
Proof.
  intros x i. unfold z_testbit.
  destruct (Z.ltb_spec i 0) as [Hneg | Hnn].
  - symmetry. apply Z.testbit_neg_r. exact Hneg.
  - destruct (Z.testbit x i) eqn:Hbit.
    + apply Z.eqb_eq. apply Z.bits_inj'. intros k Hk.
      rewrite Z.land_spec, Z.shiftr_spec by exact Hk.
      destruct (Z.eq_dec k 0) as [-> | Hknz].
      * rewrite Z.add_0_l, Hbit. reflexivity.
      * replace 1 with (Z.pow 2 0) by reflexivity.
        rewrite Z.pow2_bits_eqb by lia.
        destruct (Z.eqb_spec 0 k); [lia | rewrite andb_false_r; reflexivity].
    + apply Z.eqb_neq. intros Heq.
      assert (H0 : Z.testbit (Z.land (Z.shiftr x i) 1) 0 = Z.testbit 1 0)
        by (rewrite Heq; reflexivity).
      rewrite Z.land_spec, Z.shiftr_spec, Z.add_0_l, Hbit in H0 by lia.
      discriminate.
Qed.

Definition reduce_bit (i : Z) (t : itv) (b : bool) : or_bottom itv :=
  if Z.ltb i 0 then
    if b then Bottom else Value t
  else
    let r := t.(rem) in
    let m := t.(modu) in
    let power := Z.shiftl 1 i in
    let mask := Z.pred (Z.shiftl 1 (i + 1)) in
    let mn' :=
      match t.(min) with
      | Some l =>
        if negb (Bool.eqb (z_testbit l i) b) then
          let lo :=
            if b
            then Z.lor (Z.land l (Z.lnot mask)) power
            else Z.succ (Z.lor l mask)
          in
          Some (round_up_to_r lo r m)
        else Some l
      | None => None
      end in
    let mx' :=
      match t.(max) with
      | Some u =>
        if negb (Bool.eqb (z_testbit u i) b) then
          let hi :=
            if b
            then Z.pred (Z.land u (Z.lnot mask))
            else Z.land (Z.lor u mask) (Z.lnot power)
          in
          Some (round_down_to_r hi r m)
        else Some u
      | None => None
      end in
    make_or_bottom mn' mx' r m.

(** Bit-decomposition helpers over all integers (positive, zero, negative). *)

Lemma testbit_decomp_pow2 : forall q low n k,
  0 <= n ->
  0 <= low < Z.pow 2 n ->
  0 <= k ->
  Z.testbit (q * Z.pow 2 n + low) k =
    if Z.ltb k n then Z.testbit low k else Z.testbit q (k - n).
Proof.
  intros q low n k Hn Hlow Hk.
  pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Hn) as Hp.
  destruct (Z.ltb_spec k n) as [Hlt | Hge].
  - rewrite <- Z.mod_pow2_bits_low with (n := n) by lia.
    replace (q * 2 ^ n + low) with (low + q * 2 ^ n) by lia.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by exact Hlow.
    reflexivity.
  - replace k with ((k - n) + n) at 1 by lia.
    rewrite <- Z.div_pow2_bits by lia.
    rewrite Z.div_add_l by lia.
    rewrite Z.div_small by exact Hlow.
    rewrite Z.add_0_r. reflexivity.
Qed.

Lemma testbit_pow2_minus_1 : forall n k,
  0 <= n -> 0 <= k ->
  Z.testbit (Z.pow 2 n - 1) k = Z.ltb k n.
Proof.
  intros n k Hn Hk.
  replace (Z.pow 2 n - 1) with (Z.ones n) by (unfold Z.ones; rewrite Z.shiftl_1_l; lia).
  destruct (Z.ltb_spec k n) as [Hlt | Hge].
  - apply Z.ones_spec_low. lia.
  - apply Z.ones_spec_high. lia.
Qed.

Lemma testbit_at_i_iff_low : forall x i,
  0 <= i ->
  let p := Z.pow 2 i in
  let p2 := Z.pow 2 (i + 1) in
  let low := Z.modulo x p2 in
  (Z.testbit x i = true <-> p <= low) /\
  (Z.testbit x i = false <-> low < p).
Proof.
  intros x i Hi p p2 low.
  assert (Hp : 0 < p) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2_eq : p2 = 2 * p).
  { unfold p2, p. rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia. }
  pose proof (Z.mod_pos_bound x p2 ltac:(lia)) as Hlow.
  assert (Hbit : Z.testbit x i = Z.testbit low i).
  { unfold low, p2. symmetry. apply Z.mod_pow2_bits_low. lia. }
  assert (Hdiv : Z.testbit low i = Z.odd (Z.div low p)).
  { unfold p. rewrite <- Z.shiftr_div_pow2 by exact Hi.
    rewrite <- Z.bit0_odd, Z.shiftr_spec by lia.
    rewrite Z.add_0_l. reflexivity. }
  assert (Hcases : Z.div low p = 0 \/ Z.div low p = 1).
  { pose proof (Z.div_mod low p ltac:(lia)).
    pose proof (Z.mod_pos_bound low p Hp).
    nia. }
  pose proof (Z.div_mod low p ltac:(lia)) as Hdl.
  pose proof (Z.mod_pos_bound low p Hp) as Hml.
  destruct Hcases as [Hq0 | Hq1].
  - rewrite Hbit, Hdiv, Hq0. simpl. split; [split; [discriminate | lia] | split; [intros _; lia | intros _; reflexivity]].
  - rewrite Hbit, Hdiv, Hq1. simpl. split; [split; [intros _; lia | intros _; reflexivity] | split; [discriminate | lia]].
Qed.

Lemma reduce_bit_arith_identities : forall x i,
  0 <= i ->
  let p := Z.shiftl 1 i in
  let mask := Z.pred (Z.shiftl 1 (i + 1)) in
  let p2 := Z.pow 2 (i + 1) in
  let q := Z.div x p2 in
  p = Z.pow 2 i /\
  mask = p2 - 1 /\
  Z.land x (Z.lnot mask) = q * p2 /\
  Z.lor (Z.land x (Z.lnot mask)) p = q * p2 + Z.pow 2 i /\
  Z.lor x mask = q * p2 + (p2 - 1) /\
  Z.land (Z.lor x mask) (Z.lnot p) = q * p2 + (Z.pow 2 i - 1).
Proof.
  intros x i Hi p mask p2 q.
  assert (Hp : p = Z.pow 2 i) by (unfold p; apply Z.shiftl_1_l).
  assert (Hp2_pos : 0 < p2) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpi_pos : 0 < Z.pow 2 i) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2_eq : p2 = 2 * Z.pow 2 i).
  { unfold p2. rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia. }
  assert (Hmask : mask = p2 - 1).
  { unfold mask, p2. rewrite Z.shiftl_1_l. lia. }
  set (low := Z.modulo x p2).
  pose proof (Z.div_mod x p2 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x p2 Hp2_pos) as Hlow.
  assert (Hx_eq : x = q * p2 + low) by (unfold q, low; lia).
  assert (H1 : Z.land x (Z.lnot mask) = q * p2).
  { apply Z.bits_inj'. intros k Hk.
    rewrite Z.land_spec, Z.lnot_spec by exact Hk.
    rewrite Hmask.
    replace (q * p2) with (q * p2 + 0) by lia.
    rewrite Hx_eq at 1.
    unfold p2 in *.
    rewrite testbit_pow2_minus_1 by lia.
    rewrite !testbit_decomp_pow2 by lia.
    destruct (Z.ltb_spec k (i + 1)) as [Hlt | Hge]; simpl.
    - rewrite andb_false_r, Z.bits_0. reflexivity.
    - rewrite andb_true_r. reflexivity. }
  assert (H2 : Z.lor (Z.land x (Z.lnot mask)) p = q * p2 + Z.pow 2 i).
  { rewrite H1, Hp. apply Z.bits_inj'. intros k Hk.
    rewrite Z.lor_spec.
    replace (q * p2) with (q * p2 + 0) at 1 by lia.
    unfold p2 in *.
    rewrite !testbit_decomp_pow2 by lia.
    rewrite Z.pow2_bits_eqb by exact Hi.
    try rewrite Z.bits_0.
    destruct (Z.ltb_spec k (i + 1)) as [Hlt | Hge]; simpl.
    - reflexivity.
    - destruct (Z.eqb_spec i k); [lia | rewrite orb_false_r; reflexivity]. }
  assert (H3 : Z.lor x mask = q * p2 + (p2 - 1)).
  { apply Z.bits_inj'. intros k Hk.
    rewrite Z.lor_spec, Hmask.
    rewrite Hx_eq at 1.
    unfold p2 in *.
    rewrite testbit_pow2_minus_1 by lia.
    rewrite !testbit_decomp_pow2 by lia.
    destruct (Z.ltb_spec k (i + 1)) as [Hlt | Hge]; simpl.
    - rewrite orb_true_r, testbit_pow2_minus_1 by lia.
      destruct (Z.ltb_spec k (i + 1)); [reflexivity | lia].
    - rewrite orb_false_r. reflexivity. }
  assert (H4 : Z.land (Z.lor x mask) (Z.lnot p) = q * p2 + (Z.pow 2 i - 1)).
  { rewrite H3, Hp. apply Z.bits_inj'. intros k Hk.
    rewrite Z.land_spec, Z.lnot_spec by exact Hk.
    unfold p2 in *.
    rewrite !testbit_decomp_pow2 by lia.
    rewrite Z.pow2_bits_eqb by exact Hi.
    destruct (Z.ltb_spec k (i + 1)) as [Hlt | Hge]; simpl.
    - rewrite !testbit_pow2_minus_1 by lia.
      destruct (Z.ltb_spec k (i + 1)) as [_|]; [| lia].
      destruct (Z.eqb_spec i k) as [Heq | Hneq], (Z.ltb_spec k i) as [Hki | Hki];
        simpl; try lia; reflexivity.
    - destruct (Z.eqb_spec i k); [lia | rewrite andb_true_r; reflexivity]. }
  repeat split; assumption.
Qed.

Theorem reduce_bit_wf : forall i t b res,
  wf t ->
  reduce_bit i t b = Value res ->
  wf res.
Proof.
  intros i [mn mx r m] b res [Hm [Hr [Hmn [Hmx Hord]]]] Hres.
  unfold reduce_bit in Hres; simpl in *.
  destruct (Z.ltb_spec i 0) as [Hineg | Hinn].
  - destruct b; [discriminate |].
    inversion Hres; subst res. unfold wf; simpl. repeat split; try lia; assumption.
  - eapply make_or_bottom_wf; [exact Hm | exact Hr | | | exact Hres].
    + destruct mn as [l|]; [| exact I].
      destruct (negb (Bool.eqb (z_testbit l i) b)); [apply round_up_to_r_mod; assumption | exact Hmn].
    + destruct mx as [u|]; [| exact I].
      destruct (negb (Bool.eqb (z_testbit u i) b)); [apply round_down_to_r_mod; assumption | exact Hmx].
Qed.

Theorem reduce_bit_sound : forall i t b x,
  wf t ->
  gamma t x ->
  Z.testbit x i = b ->
  match reduce_bit i t b with
  | Bottom => Logic.False
  | Value res => gamma res x
  end.
Proof.
  intros i [mn mx r m] b x [Hm [Hr [Hmn [Hmx Hord]]]] [Hlo [Hhi Hxm]] Hxbit.
  unfold reduce_bit; simpl in *.
  destruct (Z.ltb_spec i 0) as [Hineg | Hinn].
  - rewrite Z.testbit_neg_r in Hxbit by exact Hineg.
    subst b. unfold gamma, bound_le, bound_ge; simpl. repeat split; assumption.
  - set (power := Z.shiftl 1 i).
    set (mask := Z.pred (Z.shiftl 1 (i + 1))).
    set (p := Z.pow 2 i).
    set (p2 := Z.pow 2 (i + 1)).
    assert (Hp_pos : 0 < p) by (apply Z.pow_pos_nonneg; lia).
    assert (Hp2_pos : 0 < p2) by (apply Z.pow_pos_nonneg; lia).
    assert (Hp2_eq : p2 = 2 * p).
    { unfold p2, p. rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia. }
    set (mn' :=
      match mn with
      | Some l =>
        if negb (Bool.eqb (z_testbit l i) b) then
          Some (round_up_to_r (if b then Z.lor (Z.land l (Z.lnot mask)) power else Z.succ (Z.lor l mask)) r m)
        else Some l
      | None => None
      end).
    set (mx' :=
      match mx with
      | Some u =>
        if negb (Bool.eqb (z_testbit u i) b) then
          Some (round_down_to_r (if b then Z.pred (Z.land u (Z.lnot mask)) else Z.land (Z.lor u mask) (Z.lnot power)) r m)
        else Some u
      | None => None
      end).
    assert (Hmn'_mod : match mn' with None => Logic.True | Some a => Z.modulo a m = r end).
    { unfold mn'. destruct mn as [l|]; [| exact I].
      destruct (negb (Bool.eqb (z_testbit l i) b)); [apply round_up_to_r_mod; assumption | exact Hmn]. }
    assert (Hmx'_mod : match mx' with None => Logic.True | Some b0 => Z.modulo b0 m = r end).
    { unfold mx'. destruct mx as [u|]; [| exact I].
      destruct (negb (Bool.eqb (z_testbit u i) b)); [apply round_down_to_r_mod; assumption | exact Hmx]. }
    apply (proj1 (make_or_bottom_sound mn' mx' r m x Hm Hr Hmn'_mod Hmx'_mod)).
    repeat split; [| | exact Hxm].
    + (* Lower bound: bound_le mn' x *)
      unfold mn', bound_le in *; simpl in *.
      destruct mn as [l|]; [| exact I].
      rewrite z_testbit_eq.
      destruct (Bool.eqb (Z.testbit l i) b) eqn:Heq; simpl; [exact Hlo |].
      pose proof (reduce_bit_arith_identities l i Hinn)
        as [Hp_eq [Hmask_eq [Hland [Hlor_p [Hlor_m Hland_np]]]]].
      fold power mask p2 in Hp_eq, Hmask_eq, Hland, Hlor_p, Hlor_m, Hland_np.
      pose proof (Z.div_mod l p2 ltac:(lia)) as Hdl.
      pose proof (Z.mod_pos_bound l p2 Hp2_pos) as Hml.
      pose proof (Z.div_mod x p2 ltac:(lia)) as Hdx.
      pose proof (Z.mod_pos_bound x p2 Hp2_pos) as Hmx_mod.
      pose proof (testbit_at_i_iff_low l i Hinn) as [Hlt Hlf].
      pose proof (testbit_at_i_iff_low x i Hinn) as [Hxt Hxf].
      fold p p2 in Hlt, Hlf, Hxt, Hxf.
      assert (Hqx_ge : Z.div l p2 <= Z.div x p2) by (apply Z.div_le_mono; lia).
      apply round_up_to_r_least; [exact Hm | exact Hr | | exact Hxm].
      destruct b.
      * (* b = true, testbit l i = false, testbit x i = true *)
        destruct (Z.testbit l i) eqn:Hlbit; [discriminate |].
        rewrite Hlor_p.
        assert (Hl_low : Z.modulo l p2 < p) by (apply Hlf; reflexivity).
        assert (Hx_low : p <= Z.modulo x p2) by (apply Hxt; exact Hxbit).
        nia.
      * (* b = false, testbit l i = true, testbit x i = false *)
        destruct (Z.testbit l i) eqn:Hlbit; [| discriminate].
        rewrite Hlor_m.
        assert (Hl_low : p <= Z.modulo l p2) by (apply Hlt; reflexivity).
        assert (Hx_low : Z.modulo x p2 < p) by (apply Hxf; exact Hxbit).
        (* Since l <= x and low(x) < p <= low(l), we must have div l p2 < div x p2! *)
        assert (Hqx_gt : Z.div l p2 + 1 <= Z.div x p2) by nia.
        nia.
    + (* Upper bound: bound_ge mx' x *)
      unfold mx', bound_ge in *; simpl in *.
      destruct mx as [u|]; [| exact I].
      rewrite z_testbit_eq.
      destruct (Bool.eqb (Z.testbit u i) b) eqn:Heq; simpl; [exact Hhi |].
      pose proof (reduce_bit_arith_identities u i Hinn)
        as [Hp_eq [Hmask_eq [Hland [Hlor_p [Hlor_m Hland_np]]]]].
      fold power mask p2 in Hp_eq, Hmask_eq, Hland, Hlor_p, Hlor_m, Hland_np.
      pose proof (Z.div_mod u p2 ltac:(lia)) as Hdu.
      pose proof (Z.mod_pos_bound u p2 Hp2_pos) as Hmu.
      pose proof (Z.div_mod x p2 ltac:(lia)) as Hdx.
      pose proof (Z.mod_pos_bound x p2 Hp2_pos) as Hmx_mod.
      pose proof (testbit_at_i_iff_low u i Hinn) as [Hut Huf].
      pose proof (testbit_at_i_iff_low x i Hinn) as [Hxt Hxf].
      fold p p2 in Hut, Huf, Hxt, Hxf.
      assert (Hqx_le : Z.div x p2 <= Z.div u p2) by (apply Z.div_le_mono; lia).
      apply round_down_to_r_greatest; [exact Hm | exact Hr | | exact Hxm].
      destruct b.
      * (* b = true, testbit u i = false, testbit x i = true *)
        destruct (Z.testbit u i) eqn:Hubit; [discriminate |].
        rewrite Hland.
        assert (Hu_low : Z.modulo u p2 < p) by (apply Huf; reflexivity).
        assert (Hx_low : p <= Z.modulo x p2) by (apply Hxt; exact Hxbit).
        (* Since x <= u and low(u) < p <= low(x), we must have div x p2 < div u p2! *)
        assert (Hqx_lt : Z.div x p2 <= Z.div u p2 - 1) by nia.
        nia.
      * (* b = false, testbit u i = true, testbit x i = false *)
        destruct (Z.testbit u i) eqn:Hubit; [| discriminate].
        rewrite Hland_np.
        assert (Hu_low : p <= Z.modulo u p2) by (apply Hut; reflexivity).
        assert (Hx_low : Z.modulo x p2 < p) by (apply Hxf; exact Hxbit).
        nia.
Qed.

Theorem reduce_bit_subset : forall i t b res,
  wf t ->
  reduce_bit i t b = Value res ->
  forall x, gamma res x -> gamma t x.
Proof.
  intros i [mn mx r m] b res [Hm [Hr [Hmn [Hmx Hord]]]] Hres x Hx.
  unfold reduce_bit in Hres; simpl in *.
  destruct (Z.ltb_spec i 0) as [Hineg | Hinn].
  - destruct b; [discriminate |].
    inversion Hres; subst res. exact Hx.
  - set (power := Z.shiftl 1 i).
    set (mask := Z.pred (Z.shiftl 1 (i + 1))).
    set (p := Z.pow 2 i).
    set (p2 := Z.pow 2 (i + 1)).
    assert (Hp_pos : 0 < p) by (apply Z.pow_pos_nonneg; lia).
    assert (Hp2_pos : 0 < p2) by (apply Z.pow_pos_nonneg; lia).
    assert (Hp2_eq : p2 = 2 * p).
    { unfold p2, p. rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. lia. }
    set (mn' :=
      match mn with
      | Some l =>
        if negb (Bool.eqb (z_testbit l i) b) then
          Some (round_up_to_r (if b then Z.lor (Z.land l (Z.lnot mask)) power else Z.succ (Z.lor l mask)) r m)
        else Some l
      | None => None
      end).
    set (mx' :=
      match mx with
      | Some u =>
        if negb (Bool.eqb (z_testbit u i) b) then
          Some (round_down_to_r (if b then Z.pred (Z.land u (Z.lnot mask)) else Z.land (Z.lor u mask) (Z.lnot power)) r m)
        else Some u
      | None => None
      end).
    assert (Hmn'_mod : match mn' with None => Logic.True | Some a => Z.modulo a m = r end).
    { unfold mn'. destruct mn as [l|]; [| exact I].
      destruct (negb (Bool.eqb (z_testbit l i) b)); [apply round_up_to_r_mod; assumption | exact Hmn]. }
    assert (Hmx'_mod : match mx' with None => Logic.True | Some b0 => Z.modulo b0 m = r end).
    { unfold mx'. destruct mx as [u|]; [| exact I].
      destruct (negb (Bool.eqb (z_testbit u i) b)); [apply round_down_to_r_mod; assumption | exact Hmx]. }
    pose proof (proj2 (make_or_bottom_sound mn' mx' r m x Hm Hr Hmn'_mod Hmx'_mod)) as Hback.
    change (make_or_bottom mn' mx' r m = Value res) in Hres.
    rewrite Hres in Hback.
    destruct (Hback Hx) as [Hlo' [Hhi' Hxm]].
    unfold gamma, bound_le, bound_ge, mn', mx' in *; simpl in *.
    repeat split; [| | exact Hxm].
    + destruct mn as [l|]; [| exact I].
      rewrite z_testbit_eq in Hlo'.
      destruct (Bool.eqb (Z.testbit l i) b) eqn:Heq; simpl in Hlo'; [exact Hlo' |].
      pose proof (reduce_bit_arith_identities l i Hinn)
        as [_ [_ [_ [Hlor_p [Hlor_m _]]]]].
      fold power mask p p2 in Hlor_p, Hlor_m.
      pose proof (Z.div_mod l p2 ltac:(lia)) as Hdl.
      pose proof (Z.mod_pos_bound l p2 Hp2_pos) as Hml.
      pose proof (testbit_at_i_iff_low l i Hinn) as [Hlt Hlf].
      fold p p2 in Hlt, Hlf.
      destruct b.
      * destruct (Z.testbit l i) eqn:Hlbit; [discriminate |].
        rewrite Hlor_p in Hlo'.
        pose proof (round_up_to_r_bounds (Z.div l p2 * p2 + p) r m Hm).
        assert (Hl_low : Z.modulo l p2 < p) by (apply Hlf; reflexivity).
        nia.
      * destruct (Z.testbit l i) eqn:Hlbit; [| discriminate].
        rewrite Hlor_m in Hlo'.
        pose proof (round_up_to_r_bounds (Z.succ (Z.div l p2 * p2 + (p2 - 1))) r m Hm).
        nia.
    + destruct mx as [u|]; [| exact I].
      rewrite z_testbit_eq in Hhi'.
      destruct (Bool.eqb (Z.testbit u i) b) eqn:Heq; simpl in Hhi'; [exact Hhi' |].
      pose proof (reduce_bit_arith_identities u i Hinn)
        as [_ [_ [Hland [_ [_ Hland_np]]]]].
      fold power mask p p2 in Hland, Hland_np.
      pose proof (Z.div_mod u p2 ltac:(lia)) as Hdu.
      pose proof (Z.mod_pos_bound u p2 Hp2_pos) as Hmu.
      pose proof (testbit_at_i_iff_low u i Hinn) as [Hut Huf].
      fold p p2 in Hut, Huf.
      destruct b.
      * destruct (Z.testbit u i) eqn:Hubit; [discriminate |].
        rewrite Hland in Hhi'.
        pose proof (round_down_to_r_bounds (Z.pred (Z.div u p2 * p2)) r m Hm).
        nia.
      * destruct (Z.testbit u i) eqn:Hubit; [| discriminate].
        rewrite Hland_np in Hhi'.
        pose proof (round_down_to_r_bounds (Z.div u p2 * p2 + (p - 1)) r m Hm).
        assert (Hu_low : p <= Z.modulo u p2) by (apply Hut; reflexivity).
        nia.
Qed.
