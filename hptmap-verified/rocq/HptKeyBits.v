From Stdlib Require Import ZArith Bool Lia.
Open Scope Z_scope.

(** * Key Encoding and Big-Endian Bitwise Prefix Algebra

    We encode arbitrary signed keys [k : Z] bijectively into non-negative
    integers [u : Z] ([0 <= u]) via zig-zag encoding:
      - [k >= 0  |->  2 * k]
      - [k <  0  |->  -2 * k - 1]

    Non-negative encoded keys have finite binary representations (all bits
    above [Z.log2 u] are [false]), so the highest differing bit
    [branch_bit u1 u2 := Z.log2 (Z.lxor u1 u2)] is total and well-defined
    for any distinct [u1, u2 >= 0]. *)

Definition encode_key (k : Z) : Z :=
  if 0 <=? k then Z.double k else - (Z.double k) - 1.

Definition decode_key (u : Z) : Z :=
  if Z.even u then Z.div2 u else - (Z.div2 u) - 1.

Lemma encode_key_nonneg : forall k, 0 <= encode_key k.
Proof.
  intro k. unfold encode_key.
  destruct (0 <=? k) eqn:Hk.
  - apply Z.leb_le in Hk. rewrite Z.double_spec. lia.
  - apply Z.leb_gt in Hk. rewrite Z.double_spec. lia.
Qed.

Lemma decode_encode_key : forall k, decode_key (encode_key k) = k.
Proof.
  intro k. unfold decode_key, encode_key.
  destruct (0 <=? k) eqn:Hk.
  - apply Z.leb_le in Hk.
    rewrite !Z.double_spec.
    replace (Z.even (2 * k)) with true
      by (symmetry; apply Z.even_spec; exists k; lia).
    rewrite Z.div2_div.
    rewrite Z.mul_comm, Z.div_mul by lia. reflexivity.
  - apply Z.leb_gt in Hk.
    rewrite !Z.double_spec.
    replace (Z.even (- (2 * k) - 1)) with false.
    + rewrite Z.div2_div.
      replace (- (2 * k) - 1) with ((- k - 1) * 2 + 1) by lia.
      rewrite Z.div_add_l by lia.
      replace (1 / 2) with 0 by reflexivity. lia.
    + symmetry. apply Bool.negb_true_iff. rewrite Z.negb_even.
      apply Z.odd_spec. exists (- k - 1). lia.
Qed.

Lemma encode_decode_key : forall u, 0 <= u -> encode_key (decode_key u) = u.
Proof.
  intros u Hu. unfold decode_key, encode_key.
  destruct (Z.even u) eqn:Hev.
  - assert (Hdiv : 0 <= Z.div2 u).
    { rewrite Z.div2_div. apply Z.div_pos; lia. }
    destruct (0 <=? Z.div2 u) eqn:Hd; [| apply Z.leb_gt in Hd; lia].
    rewrite Z.double_spec, Z.div2_div.
    apply Z.even_spec in Hev. destruct Hev as [q Hq].
    subst u. rewrite (Z.mul_comm 2 q), Z.div_mul by lia. lia.
  - assert (Hdiv : 0 <= Z.div2 u).
    { rewrite Z.div2_div. apply Z.div_pos; lia. }
    destruct (0 <=? - Z.div2 u - 1) eqn:Hd; [apply Z.leb_le in Hd; lia |].
    rewrite Z.double_spec, Z.div2_div.
    assert (Hodd : Z.odd u = true).
    { rewrite <- Z.negb_even, Hev. reflexivity. }
    apply Z.odd_spec in Hodd. destruct Hodd as [q Hq].
    subst u.
    replace (2 * q + 1) with (q * 2 + 1) by lia.
    rewrite Z.div_add_l by lia.
    replace (1 / 2) with 0 by reflexivity. lia.
Qed.

Lemma encode_key_inj : forall k1 k2, encode_key k1 = encode_key k2 -> k1 = k2.
Proof.
  intros k1 k2 Heq.
  rewrite <- (decode_encode_key k1), <- (decode_encode_key k2), Heq.
  reflexivity.
Qed.

Lemma encode_key_eqb_iff : forall k1 k2,
  Z.eqb (encode_key k1) (encode_key k2) = Z.eqb k1 k2.
Proof.
  intros k1 k2.
  destruct (Z.eqb k1 k2) eqn:Hk.
  - apply Z.eqb_eq in Hk. subst. apply Z.eqb_refl.
  - apply Z.eqb_neq in Hk. apply Z.eqb_neq.
    intro Heq. apply Hk, encode_key_inj, Heq.
Qed.

Lemma encode_key_nonneg_mono : forall k1 k2,
  0 <= k1 -> 0 <= k2 ->
  (encode_key k1 < encode_key k2 <-> k1 < k2).
Proof.
  intros k1 k2 H1 H2. unfold encode_key.
  destruct (0 <=? k1) eqn:E1; [| apply Z.leb_gt in E1; lia].
  destruct (0 <=? k2) eqn:E2; [| apply Z.leb_gt in E2; lia].
  rewrite !Z.double_spec. lia.
Qed.

(** * Big-Endian Prefix Operations

    For any non-negative [u : Z] and bit index [b >= 0]:
    - [mask_prefix u b] zeros bits [0 .. b] and preserves all bits [> b].
    - [match_prefix u p b] holds iff [mask_prefix u b = p].
    - [branch_bit p1 p2] is [Z.log2 (Z.lxor p1 p2)], the highest bit index
      at which non-negative [p1 <> p2] differ. *)

Definition mask_prefix (u b : Z) : Z :=
  Z.shiftl (Z.shiftr u (b + 1)) (b + 1).

Definition match_prefix (u p b : Z) : bool :=
  Z.eqb (mask_prefix u b) p.

Definition branch_bit (p1 p2 : Z) : Z :=
  Z.log2 (Z.lxor p1 p2).

Lemma mask_prefix_nonneg : forall u b,
  0 <= u -> 0 <= b -> 0 <= mask_prefix u b.
Proof.
  intros u b Hu Hb. unfold mask_prefix.
  rewrite Z.shiftl_mul_pow2 by lia.
  apply Z.mul_nonneg_nonneg.
  - rewrite Z.shiftr_div_pow2 by lia.
    apply Z.div_pos; [exact Hu | apply Z.pow_pos_nonneg; lia].
  - apply Z.pow_nonneg; lia.
Qed.

Lemma mask_prefix_testbit : forall u b i,
  0 <= b -> 0 <= i ->
  Z.testbit (mask_prefix u b) i =
  if i <=? b then false else Z.testbit u i.
Proof.
  intros u b i Hb Hi. unfold mask_prefix.
  destruct (i <=? b) eqn:Hib.
  - apply Z.leb_le in Hib.
    apply Z.shiftl_spec_low. lia.
  - apply Z.leb_gt in Hib.
    rewrite Z.shiftl_spec by lia.
    rewrite Z.shiftr_spec by lia.
    f_equal. lia.
Qed.

Lemma mask_prefix_idempotent : forall u b,
  0 <= b ->
  mask_prefix (mask_prefix u b) b = mask_prefix u b.
Proof.
  intros u b Hb. apply Z.bits_inj'. intros i Hi.
  rewrite !mask_prefix_testbit by lia.
  destruct (i <=? b); reflexivity.
Qed.

Lemma mask_prefix_higher : forall u b1 b2,
  0 <= b2 -> b2 <= b1 ->
  mask_prefix (mask_prefix u b2) b1 = mask_prefix u b1.
Proof.
  intros u b1 b2 Hb2 Hle. apply Z.bits_inj'. intros i Hi.
  rewrite !mask_prefix_testbit by lia.
  destruct (i <=? b1) eqn:Hi1; [reflexivity |].
  apply Z.leb_gt in Hi1.
  destruct (i <=? b2) eqn:Hi2.
  - apply Z.leb_le in Hi2. lia.
  - reflexivity.
Qed.

Lemma match_prefix_iff : forall u p b,
  match_prefix u p b = true <-> mask_prefix u b = p.
Proof.
  intros u p b. unfold match_prefix. apply Z.eqb_eq.
Qed.

Lemma match_prefix_bits : forall u p b,
  0 <= b ->
  mask_prefix p b = p ->
  (match_prefix u p b = true <->
   forall i, b < i -> Z.testbit u i = Z.testbit p i).
Proof.
  intros u p b Hb Hmp. rewrite match_prefix_iff.
  split.
  - intros Heq i Hi.
    pose proof (f_equal (fun x => Z.testbit x i) Heq) as Hbit.
    cbn beta in Hbit.
    rewrite mask_prefix_testbit in Hbit by lia.
    destruct (i <=? b) eqn:Hib.
    + apply Z.leb_le in Hib. lia.
    + exact Hbit.
  - intro Hbits. apply Z.bits_inj'. intros i Hi.
    rewrite <- Hmp.
    rewrite !mask_prefix_testbit by lia.
    destruct (i <=? b) eqn:Hib.
    + reflexivity.
    + apply Z.leb_gt in Hib. apply Hbits. lia.
Qed.

Lemma match_prefix_trans_higher : forall u p2 p1 b2 b1,
  0 <= b2 -> b2 < b1 ->
  match_prefix u p2 b2 = true ->
  match_prefix p2 p1 b1 = true ->
  match_prefix u p1 b1 = true.
Proof.
  intros u p2 p1 b2 b1 Hb2 Hlt Hu2 H21.
  rewrite match_prefix_iff in *.
  subst p2 p1.
  symmetry. apply mask_prefix_higher; lia.
Qed.

Lemma match_prefix_testbit_above : forall u p b i,
  0 <= b -> b < i ->
  match_prefix u p b = true ->
  Z.testbit u i = Z.testbit p i.
Proof.
  intros u p b i Hb Hi Hmp.
  rewrite match_prefix_iff in Hmp. subst p.
  rewrite mask_prefix_testbit by lia.
  destruct (i <=? b) eqn:Hib; [apply Z.leb_le in Hib; lia | reflexivity].
Qed.

Lemma match_prefix_not_both : forall u p2 p1 b2 b1,
  0 <= b2 -> b2 < b1 ->
  match_prefix u p2 b2 = true ->
  match_prefix p2 p1 b1 = false ->
  match_prefix u p1 b1 = false.
Proof.
  intros u p2 p1 b2 b1 Hb2 Hlt Hu2 H21.
  destruct (match_prefix u p1 b1) eqn:Hu1; [| reflexivity].
  rewrite match_prefix_iff in Hu2, Hu1.
  subst p2.
  unfold match_prefix in H21.
  rewrite mask_prefix_higher in H21 by lia.
  rewrite Hu1, Z.eqb_refl in H21. discriminate.
Qed.

(** * Highest Differing Bit ([branch_bit]) Properties *)

Lemma lxor_pos_of_neq : forall p1 p2,
  0 <= p1 -> 0 <= p2 -> p1 <> p2 ->
  0 < Z.lxor p1 p2.
Proof.
  intros p1 p2 H1 H2 Hneq.
  assert (Hnn : 0 <= Z.lxor p1 p2).
  { apply Z.lxor_nonneg. split; lia. }
  assert (Hz : Z.lxor p1 p2 <> 0).
  { intro Hz. apply Hneq. apply Z.lxor_eq_0_iff. exact Hz. }
  lia.
Qed.

Lemma branch_bit_nonneg : forall p1 p2,
  0 <= branch_bit p1 p2.
Proof.
  intros p1 p2. unfold branch_bit. apply Z.log2_nonneg.
Qed.

Lemma branch_bit_sym : forall p1 p2,
  branch_bit p1 p2 = branch_bit p2 p1.
Proof.
  intros p1 p2. unfold branch_bit. rewrite Z.lxor_comm. reflexivity.
Qed.

Lemma branch_bit_diff : forall p1 p2,
  0 <= p1 -> 0 <= p2 -> p1 <> p2 ->
  Z.testbit p1 (branch_bit p1 p2) <> Z.testbit p2 (branch_bit p1 p2).
Proof.
  intros p1 p2 H1 H2 Hneq.
  pose proof (lxor_pos_of_neq p1 p2 H1 H2 Hneq) as Hpos.
  unfold branch_bit.
  pose proof (Z.bit_log2 (Z.lxor p1 p2) Hpos) as Hbit.
  rewrite Z.lxor_spec in Hbit.
  destruct (Z.testbit p1 (Z.log2 (Z.lxor p1 p2))),
           (Z.testbit p2 (Z.log2 (Z.lxor p1 p2))); simpl in *; congruence.
Qed.

Lemma branch_bit_above_eq : forall p1 p2 i,
  0 <= p1 -> 0 <= p2 -> p1 <> p2 ->
  branch_bit p1 p2 < i ->
  Z.testbit p1 i = Z.testbit p2 i.
Proof.
  intros p1 p2 i H1 H2 Hneq Hi.
  pose proof (lxor_pos_of_neq p1 p2 H1 H2 Hneq) as Hpos.
  unfold branch_bit in Hi.
  pose proof (Z.bits_above_log2 (Z.lxor p1 p2) i ltac:(lia) Hi) as Hzero.
  rewrite Z.lxor_spec in Hzero.
  destruct (Z.testbit p1 i), (Z.testbit p2 i); simpl in *; congruence.
Qed.

Lemma branch_bit_ge_diff : forall p1 p2 i,
  0 <= p1 -> 0 <= p2 -> 0 <= i ->
  Z.testbit p1 i <> Z.testbit p2 i ->
  i <= branch_bit p1 p2.
Proof.
  intros p1 p2 i H1 H2 Hi Hdiff.
  assert (Hneq : p1 <> p2) by congruence.
  destruct (Z_le_gt_dec i (branch_bit p1 p2)) as [Hle | Hgt]; [exact Hle |].
  exfalso. apply Hdiff.
  apply branch_bit_above_eq; lia.
Qed.

Lemma branch_bit_gt_of_prefix_mismatch : forall p1 p2 b,
  0 <= p1 -> 0 <= p2 -> 0 <= b ->
  mask_prefix p1 b <> mask_prefix p2 b ->
  b < branch_bit p1 p2.
Proof.
  intros p1 p2 b H1 H2 Hb Hneq.
  destruct (Z_lt_ge_dec b (branch_bit p1 p2)) as [Hlt | Hge]; [exact Hlt |].
  exfalso. apply Hneq.
  assert (Hpneq : p1 <> p2) by congruence.
  apply Z.bits_inj'. intros i Hi.
  rewrite !mask_prefix_testbit by lia.
  destruct (i <=? b) eqn:Hib; [reflexivity |].
  apply Z.leb_gt in Hib.
  apply branch_bit_above_eq; lia.
Qed.

Lemma mask_prefix_branch_bit_eq : forall p1 p2,
  0 <= p1 -> 0 <= p2 -> p1 <> p2 ->
  mask_prefix p1 (branch_bit p1 p2) = mask_prefix p2 (branch_bit p1 p2).
Proof.
  intros p1 p2 H1 H2 Hneq.
  pose proof (branch_bit_nonneg p1 p2) as Hb.
  apply Z.bits_inj'. intros i Hi.
  rewrite !mask_prefix_testbit by lia.
  destruct (i <=? branch_bit p1 p2) eqn:Hib; [reflexivity |].
  apply Z.leb_gt in Hib.
  apply branch_bit_above_eq; lia.
Qed.

(** * Key Ordering Relative to Big-Endian Branch Bit *)

Lemma testbit_lt_of_prefix_eq : forall u1 u2 b,
  0 <= u1 -> 0 <= u2 -> 0 <= b ->
  mask_prefix u1 b = mask_prefix u2 b ->
  Z.testbit u1 b = false ->
  Z.testbit u2 b = true ->
  u1 < u2.
Proof.
  intros u1 u2 b H1 H2 Hb Hmp Hb1 Hb2.
  assert (Hneq : u1 <> u2) by congruence.
  assert (Hbb : branch_bit u1 u2 = b).
  { assert (Hge : b <= branch_bit u1 u2).
    { apply branch_bit_ge_diff; try lia. congruence. }
    assert (Hle : branch_bit u1 u2 <= b).
    { destruct (Z_le_gt_dec (branch_bit u1 u2) b) as [H | Hgt]; [exact H |].
      exfalso.
      pose proof (branch_bit_diff u1 u2 H1 H2 Hneq) as Hdiff.
      pose proof (f_equal (fun x => Z.testbit x (branch_bit u1 u2)) Hmp) as Hbits.
      cbn beta in Hbits.
      rewrite !mask_prefix_testbit in Hbits by (pose proof (branch_bit_nonneg u1 u2); lia).
      destruct (branch_bit u1 u2 <=? b) eqn:E; [apply Z.leb_le in E; lia |].
      congruence. }
    lia. }
  assert (Hlt_or_gt : u1 < u2 \/ u2 < u1) by lia.
  destruct Hlt_or_gt as [Hlt | Hgt]; [exact Hlt |].
  exfalso.
  (* Split u1 and u2 at bit b: u = mask_prefix u b + (u mod 2^(b+1)). *)
  assert (Hp2 : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  assert (Hmod1 : u1 = mask_prefix u1 b + u1 mod 2 ^ (b + 1)).
  { unfold mask_prefix.
    rewrite Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    pose proof (Z.div_mod u1 (2 ^ (b + 1)) ltac:(apply Z.pow_nonzero; lia)) as Hdm.
    lia. }
  assert (Hmod2 : u2 = mask_prefix u2 b + u2 mod 2 ^ (b + 1)).
  { unfold mask_prefix.
    rewrite Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftr_div_pow2 by lia.
    pose proof (Z.div_mod u2 (2 ^ (b + 1)) ltac:(apply Z.pow_nonzero; lia)) as Hdm.
    lia. }
  assert (Hr1 : u1 mod 2 ^ (b + 1) < 2 ^ b).
  { assert (Hlow : u1 mod 2 ^ (b + 1) = u1 mod 2 ^ b).
    { apply Z.bits_inj'. intros i Hi.
      destruct (Z_lt_ge_dec i b) as [Hlt | Hge].
      - rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
      - destruct (Z.eq_dec i b) as [Heq | Hne].
        + subst i.
          rewrite (Z.mod_pow2_bits_low u1 (b + 1) b) by lia.
          rewrite (Z.mod_pow2_bits_high u1 b b) by lia.
          exact Hb1.
        + rewrite !Z.mod_pow2_bits_high by lia. reflexivity. }
    rewrite Hlow. apply Z.mod_pos_bound. exact Hp2. }
  assert (Hr2 : 2 ^ b <= u2 mod 2 ^ (b + 1)).
  { assert (Hbit2 : Z.testbit (u2 mod 2 ^ (b + 1)) b = true).
    { rewrite Z.mod_pow2_bits_low by lia. exact Hb2. }
    pose proof (Z.mod_pos_bound u2 (2 ^ (b + 1)) ltac:(apply Z.pow_pos_nonneg; lia)) as [Hnn _].
    destruct (Z_le_gt_dec (2 ^ b) (u2 mod 2 ^ (b + 1))) as [Hle | Hlt]; [exact Hle |].
    exfalso.
    rewrite Z.bits_above_log2 in Hbit2; [discriminate | exact Hnn |].
    destruct (Z.eq_dec (u2 mod 2 ^ (b + 1)) 0) as [Hz | Hnz].
    - rewrite Hz in Hbit2. rewrite Z.bits_0 in Hbit2. discriminate.
    - apply Z.log2_lt_pow2; lia. }
  lia.
Qed.
