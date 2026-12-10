(** * WpGapCompCertBridge: Direct upstream CompCert 3.18 bridges for WpGap_core

    Direct imports of [coq-compcert.3.18] ([Integers], [Coqlib], [AST],
    [Values], [Memdata], [Memory]) with zero manual CompCert mirrors:
    - Section 1 (Area 1): [WgWhy3MemBytes] byte codecs ([encode_uint_bytes],
      [decode_le_raw], [to_uint], [to_sint]) vs CompCert [Memdata.bytes_of_int],
      [Memdata.int_of_bytes], [Integers.Int], and [Integers.Int64].
    - Section 2 (Area 2): [WgSigmaLowering] chunk framing & [WgCompilerLogic]
      pointer comparability vs CompCert [Mem.load_store_other] and
      [Mem.weak_valid_pointer].
    - Section 3 (Area 3): [WgTacticalsB] [TacBitrange] and [TacBitwised]
      (32-bit and full 64-bit, including bit 63) vs CompCert [Integers.Int]
      and [Integers.Int64].
    - Section 4 (Area 4): [WgMemFrontier] [Caveat] interval separation,
      dynamic [malloc]/[free] liveness (freshness, freeability, double-free
      rejection, frame preservation), and [Region] gcd layout divisibility
      against CompCert [Mem.alloc], [Mem.free], and [Mem.store]/[Mem.load].

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib.
From compcert.common Require Import AST Values Memdata Memory.
From WpGapVerified Require Import
  WgWhy3MemBytes WgSigmaLowering WgCompilerLogic
  WgSequent WgTacticalsB WgMemFrontier.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Area 1 - MemBytes byte codecs & integer widths vs CompCert     *)
(* ========================================================================= *)

Theorem bridge_to_uint32_compcert : forall x,
  Int.unsigned (Int.repr x) = to_uint 32 x.
Proof. intros x. rewrite Int.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_to_uint64_compcert : forall x,
  Int64.unsigned (Int64.repr x) = to_uint 64 x.
Proof. intros x. rewrite Int64.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_to_sint32_compcert : forall x,
  Int.signed (Int.repr x) = to_sint 32 x.
Proof.
  intros x. unfold Int.signed, to_sint. cbv zeta. rewrite Int.unsigned_repr_eq.
  change Int.modulus with 4294967296.
  change Int.half_modulus with 2147483648.
  change (2 ^ (32 - 1)) with 2147483648.
  change (2 * 2147483648) with 4294967296.
  pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as Hm.
  destruct (zlt (x mod 4294967296) 2147483648) as [Hlt | Hge].
  - rewrite <- Z.add_mod_idemp_l by lia.
    rewrite (Z.mod_small (x mod 4294967296 + 2147483648) 4294967296) by lia. lia.
  - rewrite <- Z.add_mod_idemp_l by lia.
    replace (x mod 4294967296 + 2147483648) with ((x mod 4294967296 - 2147483648) + 1 * 4294967296) by lia.
    rewrite Z.mod_add by lia.
    rewrite (Z.mod_small (x mod 4294967296 - 2147483648) 4294967296) by lia. lia.
Qed.

Theorem bridge_to_sint64_compcert : forall x,
  Int64.signed (Int64.repr x) = to_sint 64 x.
Proof.
  intros x. unfold Int64.signed, to_sint. cbv zeta. rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with 18446744073709551616.
  change Int64.half_modulus with 9223372036854775808.
  change (2 ^ (64 - 1)) with 9223372036854775808.
  change (2 * 9223372036854775808) with 18446744073709551616.
  pose proof (Z.mod_pos_bound x 18446744073709551616 ltac:(lia)) as Hm.
  destruct (zlt (x mod 18446744073709551616) 9223372036854775808) as [Hlt | Hge].
  - rewrite <- Z.add_mod_idemp_l by lia.
    rewrite (Z.mod_small (x mod 18446744073709551616 + 9223372036854775808) 18446744073709551616) by lia. lia.
  - rewrite <- Z.add_mod_idemp_l by lia.
    replace (x mod 18446744073709551616 + 9223372036854775808) with ((x mod 18446744073709551616 - 9223372036854775808) + 1 * 18446744073709551616) by lia.
    rewrite Z.mod_add by lia.
    rewrite (Z.mod_small (x mod 18446744073709551616 - 9223372036854775808) 18446744073709551616) by lia. lia.
Qed.

Theorem bridge_decode_le_raw_compcert : forall bs : list byte,
  decode_le_raw (map Byte.unsigned bs) = Memdata.int_of_bytes bs.
Proof.
  induction bs as [|b tl IH]; cbn [map decode_le_raw Memdata.int_of_bytes]; [reflexivity|].
  rewrite IH. lia.
Qed.

Theorem bridge_encode_uint_bytes_compcert : forall n v,
  0 <= v ->
  map Byte.repr (encode_uint_bytes n v) = Memdata.bytes_of_int n v.
Proof.
  induction n as [|k IH]; intros v Hv; simpl; [reflexivity|].
  rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.
  f_equal.
  - apply Byte.eqm_samerepr. unfold Byte.eqm, Zbits.eqmod.
    change Byte.modulus with 256.
    exists (- (v / 256)). pose proof (Z.div_mod v 256 ltac:(lia)). lia.
  - apply IH. apply Z.div_pos; lia.
Qed.

Theorem bridge_decode_encode_int32_compcert : forall i : int,
  decode_uint_bytes 4%nat (map Byte.unsigned (Memdata.bytes_of_int 4%nat (Int.unsigned i))) =
  Int.unsigned i.
Proof.
  intros i. unfold decode_uint_bytes.
  rewrite length_map, Memdata.length_bytes_of_int, Nat.eqb_refl.
  rewrite bridge_decode_le_raw_compcert.
  rewrite Memdata.int_of_bytes_of_int.
  apply Z.mod_small. pose proof (Int.unsigned_range i).
  change Int.modulus with (two_p (4 * 8)) in H. exact H.
Qed.

Theorem bridge_decode_encode_int64_compcert : forall i : int64,
  decode_uint_bytes 8%nat (map Byte.unsigned (Memdata.bytes_of_int 8%nat (Int64.unsigned i))) =
  Int64.unsigned i.
Proof.
  intros i. unfold decode_uint_bytes.
  rewrite length_map, Memdata.length_bytes_of_int, Nat.eqb_refl.
  rewrite bridge_decode_le_raw_compcert.
  rewrite Memdata.int_of_bytes_of_int.
  apply Z.mod_small. pose proof (Int64.unsigned_range i).
  change Int64.modulus with (two_p (8 * 8)) in H. exact H.
Qed.

(* ========================================================================= *)
(* Section 2: Area 2 - Sigma chunk separation & pointer comparability        *)
(* ========================================================================= *)

Theorem bridge_sigma_chunk_load_store_other : forall m m' c1 c2 b1 b2 o1 o2 v,
  Mem.store c1 m b1 o1 v = Some m' ->
  (b1 <> b2 \/ o1 + size_chunk c1 <= o2 \/ o2 + size_chunk c2 <= o1) ->
  Mem.load c2 m' b2 o2 = Mem.load c2 m b2 o2.
Proof.
  intros m m' c1 c2 b1 b2 o1 o2 v Hst Hsep.
  destruct Hsep as [Hne | [H1 | H2]].
  - eapply Mem.load_store_other; [exact Hst | left; congruence].
  - eapply Mem.load_store_other; [exact Hst | right; right; exact H1].
  - eapply Mem.load_store_other; [exact Hst | right; left; exact H2].
Qed.

Theorem bridge_ptr_comparable_compcert_valid : forall m alloc b1 o1 b2 o2,
  (forall b, 0 < alloc (Z.pos b) ->
     forall o, 0 <= o < alloc (Z.pos b) -> Mem.valid_pointer m b o = true) ->
  wg_ptr_comparable_fixed alloc (Z.pos b1) o1 (Z.pos b2) o2 = true ->
  b1 = b2 /\
  Mem.weak_valid_pointer m b1 o1 = true /\
  Mem.weak_valid_pointer m b2 o2 = true.
Proof.
  intros m alloc b1 o1 b2 o2 Hval Hcmp.
  apply wg_ptr_comparable_fixed_spec in Hcmp.
  destruct Hcmp as ([H0 | [Ho1 Ha1]] & [H0' | [Ho2 Ha2]] & [H0'' | [H0''' | Heq]]); try lia.
  assert (Hb : b1 = b2) by lia. subst b2.
  split; [reflexivity|].
  assert (Hwk : forall o, 0 <= o <= alloc (Z.pos b1) -> Mem.weak_valid_pointer m b1 o = true).
  { intros o Ho. unfold Mem.weak_valid_pointer.
    destruct (Z_lt_ge_dec o (alloc (Z.pos b1))) as [Hlt | Hge].
    - rewrite (Hval b1 Ha1 o ltac:(lia)). reflexivity.
    - rewrite (Hval b1 Ha1 (o - 1) ltac:(lia)), orb_true_r. reflexivity. }
  split; apply Hwk; assumption.
Qed.

(* ========================================================================= *)
(* Section 3: Area 3 - TacBitrange & TacBitwised vs CompCert Int / Int64     *)
(* ========================================================================= *)

Theorem bridge_bitrange_int32_land : forall x y : int,
  0 <= Int.unsigned (Int.and x y) <= Int.unsigned x /\
  Int.unsigned (Int.and x y) <= Int.unsigned y.
Proof.
  intros x y.
  pose proof (Int.unsigned_range x) as Hx.
  pose proof (Int.unsigned_range y) as Hy.
  unfold Int.and.
  pose proof (z_land_le_l (Int.unsigned x) (Int.unsigned y) (proj1 Hx)) as [Hnn Hlx].
  pose proof (z_land_le_r (Int.unsigned x) (Int.unsigned y) (proj1 Hy)) as [_ Hly].
  rewrite Int.unsigned_repr by (change Int.max_unsigned with (Int.modulus - 1); lia).
  lia.
Qed.

Theorem bridge_bitrange_int32_lor : forall x y : int,
  Int.unsigned x <= Int.unsigned (Int.or x y) < Int.modulus /\
  Int.unsigned y <= Int.unsigned (Int.or x y).
Proof.
  intros x y.
  pose proof (Int.unsigned_range x) as Hx.
  pose proof (Int.unsigned_range y) as Hy.
  unfold Int.or.
  change Int.modulus with (2 ^ 32) in *.
  pose proof (z_lor_lt_pow2 32 (Int.unsigned x) (Int.unsigned y) ltac:(lia) Hx Hy) as Hlt.
  pose proof (z_lor_ge_l (Int.unsigned x) (Int.unsigned y) (proj1 Hx) (proj1 Hy)) as Hlx.
  pose proof (z_lor_ge_r (Int.unsigned x) (Int.unsigned y) (proj1 Hx) (proj1 Hy)) as Hly.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with (2 ^ 32 - 1); lia).
  lia.
Qed.

Theorem bridge_bitwised_int32 : forall x y : int,
  x = y <->
  forall k : nat, (k < 32)%nat ->
    Int.and x (Int.repr (Z.shiftl 1 (Z.of_nat k))) =
    Int.and y (Int.repr (Z.shiftl 1 (Z.of_nat k))).
Proof.
  intros x y. split; [intros -> k _; reflexivity|].
  intro Hk.
  apply Int.same_bits_eq. intros i Hi.
  assert (Hi' : 0 <= i < 32) by (change Int.zwordsize with 32 in Hi; exact Hi).
  set (k := Z.to_nat i).
  assert (Hkn : (k < 32)%nat) by lia.
  assert (Hki : Z.of_nat k = i) by lia.
  specialize (Hk k Hkn). rewrite Hki in Hk.
  assert (Hbit : Int.testbit (Int.and x (Int.repr (Z.shiftl 1 i))) i =
                 Int.testbit (Int.and y (Int.repr (Z.shiftl 1 i))) i)
    by (rewrite Hk; reflexivity).
  rewrite !Int.bits_and, !Int.testbit_repr in Hbit by exact Hi.
  rewrite Z.shiftl_1_l, Z.pow2_bits_true, !andb_true_r in Hbit by lia.
  exact Hbit.
Qed.

Theorem bridge_bitwised_int64 : forall x y : int64,
  x = y <->
  forall k : nat, (k < 64)%nat ->
    Int64.and x (Int64.repr (Z.shiftl 1 (Z.of_nat k))) =
    Int64.and y (Int64.repr (Z.shiftl 1 (Z.of_nat k))).
Proof.
  intros x y. split; [intros -> k _; reflexivity|].
  intro Hk.
  apply Int64.same_bits_eq. intros i Hi.
  assert (Hi' : 0 <= i < 64) by (change Int64.zwordsize with 64 in Hi; exact Hi).
  set (k := Z.to_nat i).
  assert (Hkn : (k < 64)%nat) by lia.
  assert (Hki : Z.of_nat k = i) by lia.
  specialize (Hk k Hkn). rewrite Hki in Hk.
  assert (Hbit : Int64.testbit (Int64.and x (Int64.repr (Z.shiftl 1 i))) i =
                 Int64.testbit (Int64.and y (Int64.repr (Z.shiftl 1 i))) i)
    by (rewrite Hk; reflexivity).
  rewrite !Int64.bits_and, !Int64.testbit_repr in Hbit by exact Hi.
  rewrite Z.shiftl_1_l, Z.pow2_bits_true, !andb_true_r in Hbit by lia.
  exact Hbit.
Qed.

(* ========================================================================= *)
(* Section 4: Area 4 - Caveat, malloc/free liveness, Region gcd vs CompCert  *)
(* ========================================================================= *)

Theorem bridge_caveat_sep_compcert_store :
  forall core nullables i j m m' c1 c2 b1 b2 o1 o2 v,
    caveat_main_sep_fixed core nullables = true ->
    (i < j)%nat ->
    nth_error core i = Some (Z.pos b1, o1, size_chunk c1) ->
    nth_error core j = Some (Z.pos b2, o2, size_chunk c2) ->
    Mem.store c1 m b1 o1 v = Some m' ->
    Mem.load c2 m' b2 o2 = Mem.load c2 m b2 o2.
Proof.
  intros core nullables i j m m' c1 c2 b1 b2 o1 o2 v Hsep Hij Hi Hj Hst.
  pose proof (caveat_main_sep_fixed_sound core nullables _ _ i j Hsep Hij Hi Hj) as Hiv.
  unfold interval_sep_b in Hiv.
  apply orb_true_iff in Hiv. destruct Hiv as [H12 | H3].
  - apply orb_true_iff in H12. destruct H12 as [H1 | H2].
    + apply negb_true_iff in H1. apply Z.eqb_neq in H1.
      eapply Mem.load_store_other; [exact Hst | left; intro Heq; subst; apply H1; reflexivity].
    + apply Z.leb_le in H2.
      eapply Mem.load_store_other; [exact Hst | right; right; exact H2].
  - apply Z.leb_le in H3.
    eapply Mem.load_store_other; [exact Hst | right; left; exact H3].
Qed.

Theorem bridge_malloc_compcert_alloc : forall m sz m' b,
  0 < sz ->
  Mem.alloc m 0 sz = (m', b) ->
  ~ Mem.valid_block m b /\
  Mem.valid_block m' b /\
  Mem.range_perm m' b 0 sz Cur Freeable /\
  (forall b0, Mem.valid_block m b0 -> b <> b0).
Proof.
  intros m sz m' b Hsz Hal.
  repeat split.
  - eapply Mem.fresh_block_alloc; exact Hal.
  - eapply Mem.valid_new_block; exact Hal.
  - intros o Ho. eapply Mem.perm_alloc_2; [exact Hal | exact Ho].
  - intros b0 Hv.
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ Hal) as Hfr.
    intro Heq. subst b0. exact (Hfr Hv).
Qed.

Theorem bridge_free_compcert_free : forall m b sz m',
  0 < sz ->
  Mem.free m b 0 sz = Some m' ->
  (forall o k p, 0 <= o < sz -> ~ Mem.perm m' b o k p) /\
  Mem.free m' b 0 sz = None /\
  (forall c b0 o, b0 <> b -> Mem.load c m' b0 o = Mem.load c m b0 o).
Proof.
  intros m b sz m' Hsz Hfr.
  repeat split.
  - intros o k p Ho. eapply Mem.perm_free_2; [exact Hfr | exact Ho].
  - destruct (Mem.free m' b 0 sz) as [m''|] eqn:E2; [|reflexivity].
    pose proof (Mem.free_range_perm _ _ _ _ _ E2 0 (conj (Z.le_refl 0) Hsz)) as Hp.
    exfalso. exact (Mem.perm_free_2 _ _ _ _ _ Hfr 0 Cur Freeable (conj (Z.le_refl 0) Hsz) Hp).
  - intros c b0 o Hne. eapply Mem.load_free; [exact Hfr | left; exact Hne].
Qed.

Theorem bridge_region_gcd_align_divides : forall mid l1 l2 c,
  (align_chunk c | rlayout_size (rmerge_layout mid l1 l2)) ->
  (align_chunk c | rlayout_size l1) /\ (align_chunk c | rlayout_size l2).
Proof.
  intros mid l1 l2 c Hal.
  pose proof (rmerge_layout_gcd_divides mid l1 l2) as [H1 H2].
  split; eapply Z.divide_trans; eassumption.
Qed.
