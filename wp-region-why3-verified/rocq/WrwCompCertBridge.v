(** * WrwCompCertBridge: Why3 theories, Region, and Alias against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Coqlib], [AST],
    [Values], [Memdata], [Memory]); no mirror.
    - Section 1: [Cdiv.div] / [Cdiv.mod] vs [Int.divs] / [Int.mods]
      (both modular and exact signed values without overflow) and
      [Int64.divs] / [Int64.mods].
    - Section 2: [to_uint32] / [to_sint32] / [to_uint64] / [to_sint64]
      vs [Int] / [Int64]; [lsl] / [lsr] vs [Int.shl] / [Int.shru] /
      [Int64.shl] / [Int64.shru]; bitwise [land] / [lor] / [lxor] /
      [lnot] vs [Int.and] / [Int.or] / [Int.xor] / [Int.not].
    - Section 3: [membytes_le] / [membytes_be] byte codecs vs CompCert's
      [Memdata.decode_int] / [Memdata.encode_int] / [bytes_of_int] /
      [int_of_bytes].
    - Section 4: [MemAddr.separated] for ANY [memory_chunk] against
      [Mem.load_store_other], and [MemAddr.valid_rw] against CompCert
      [Mem.range_perm].
    - Section 5: End-to-end CompCert memory bridges for [WrwPointsTo],
      [WrwRegion] (with global initializers), and [WrwAlias]
      ([api_may_alias]): separated pointee regions / non-aliased
      pointers denote distinct CompCert blocks, so storing through one
      preserves loads through the other ([Mem.load_store_other]). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib.
From compcert.common Require Import AST Values Memdata Memory.
From WpRegionWhy3Verified Require Import WrwWhy3Int WrwWhy3Mem WrwPointsTo WrwRegion WrwAlias WrwApi.

Import ListNotations.
Open Scope Z_scope.

Local Transparent Archi.big_endian.

Definition in_int (z : Z) : Prop := Int.min_signed <= z <= Int.max_signed.
Definition in_int64 (z : Z) : Prop := Int64.min_signed <= z <= Int64.max_signed.

(* ========================================================================= *)
(* Section 1: cdiv (32-bit Int and 64-bit Int64)                             *)
(* ========================================================================= *)

Theorem bridge_cdiv : forall a b, in_int a -> in_int b -> b <> 0 ->
  Int.divs (Int.repr a) (Int.repr b) = Int.repr (cdiv a b) /\
  Int.mods (Int.repr a) (Int.repr b) = Int.repr (cmod a b).
Proof.
  intros a b Ha Hb Hb0. unfold Int.divs, Int.mods, cdiv, cmod.
  rewrite !Int.signed_repr by assumption. split; reflexivity.
Qed.

Theorem bridge_cdiv_signed : forall a b, in_int a -> in_int b -> b <> 0 ->
  ~ (a = Int.min_signed /\ b = -1) ->
  Int.signed (Int.divs (Int.repr a) (Int.repr b)) = cdiv a b /\
  Int.signed (Int.mods (Int.repr a) (Int.repr b)) = cmod a b.
Proof.
  intros a b Ha Hb Hb0 Hno.
  destruct (bridge_cdiv a b Ha Hb Hb0) as [Hd Hm].
  rewrite Hd, Hm. unfold in_int, cdiv, cmod in *.
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  split; apply Int.signed_repr; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647.
  - destruct (Z.eq_dec b 1) as [->|Hb1]; [rewrite Z.quot_1_r; lia|].
    destruct (Z.eq_dec b (-1)) as [->|Hbm1].
    + replace (-1) with (Z.opp 1) by reflexivity.
      rewrite Z.quot_opp_r, Z.quot_1_r by lia. lia.
    + assert (Hle : Z.abs (Z.quot a b) <= Z.abs a / 2).
      { rewrite <- Z.quot_abs by lia.
        rewrite Z.quot_div_nonneg by lia.
        apply Z.div_le_compat_l; lia. }
      assert (Hhalf : Z.abs a / 2 <= 2147483648 / 2) by (apply Z.div_le_mono; lia).
      change (2147483648 / 2) with 1073741824 in Hhalf. lia.
  - destruct (cdiv_remainder a b) as (Hpp & Hnp & Hpn & Hnn). unfold cmod in *.
    destruct (Z.le_gt_cases 0 a), (Z.le_gt_cases 0 b).
    + specialize (Hpp ltac:(lia) ltac:(lia)). lia.
    + specialize (Hpn ltac:(lia) ltac:(lia)). lia.
    + specialize (Hnp ltac:(lia) ltac:(lia)). lia.
    + specialize (Hnn ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem bridge_cdiv64 : forall a b, in_int64 a -> in_int64 b -> b <> 0 ->
  Int64.divs (Int64.repr a) (Int64.repr b) = Int64.repr (cdiv a b) /\
  Int64.mods (Int64.repr a) (Int64.repr b) = Int64.repr (cmod a b).
Proof.
  intros a b Ha Hb Hb0. unfold Int64.divs, Int64.mods, cdiv, cmod.
  rewrite !Int64.signed_repr by assumption. split; reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: cint conversions, shifts, and bitwise ops (32-bit & 64-bit)    *)
(* ========================================================================= *)

Lemma modulus_32 : Int.modulus = max_uint 32.
Proof. reflexivity. Qed.

Lemma modulus_64 : Int64.modulus = max_uint 64.
Proof. reflexivity. Qed.

Theorem bridge_to_uint32 : forall x, Int.unsigned (Int.repr x) = to_uintw 32 x.
Proof. intros x. rewrite Int.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_to_sint32 : forall x, Int.signed (Int.repr x) = to_sintw 32 x.
Proof.
  intros x. pose proof (cint_to_sint_range 32 x ltac:(lia)) as Hr.
  assert (Hm : Int.repr x = Int.repr (to_sintw 32 x)).
  { apply Int.eqm_samerepr. unfold Int.eqm, Zbits.eqmod.
    change Int.modulus with (2 ^ 32).
    pose proof (to_sintw_congr 32 x ltac:(lia)) as Hc.
    exists ((x - to_sintw 32 x) / 2 ^ 32).
    assert (H0 : (x - to_sintw 32 x) mod 2 ^ 32 = 0)
      by (rewrite Zminus_mod, Hc, Z.sub_diag; reflexivity).
    pose proof (Z.div_mod (x - to_sintw 32 x) (2 ^ 32) ltac:(lia)). lia. }
  rewrite Hm. apply Int.signed_repr. unfold is_sintw, max_sint in Hr.
  change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647.
  change (2 ^ (32 - 1)) with 2147483648 in Hr. lia.
Qed.

Theorem bridge_to_uint64 : forall x, Int64.unsigned (Int64.repr x) = to_uintw 64 x.
Proof. intros x. rewrite Int64.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_to_sint64 : forall x, Int64.signed (Int64.repr x) = to_sintw 64 x.
Proof.
  intros x. pose proof (cint_to_sint_range 64 x ltac:(lia)) as Hr.
  assert (Hm : Int64.repr x = Int64.repr (to_sintw 64 x)).
  { apply Int64.eqm_samerepr. unfold Int64.eqm, Zbits.eqmod.
    change Int64.modulus with (2 ^ 64).
    pose proof (to_sintw_congr 64 x ltac:(lia)) as Hc.
    exists ((x - to_sintw 64 x) / 2 ^ 64).
    assert (H0 : (x - to_sintw 64 x) mod 2 ^ 64 = 0)
      by (rewrite Zminus_mod, Hc, Z.sub_diag; reflexivity).
    pose proof (Z.div_mod (x - to_sintw 64 x) (2 ^ 64) ltac:(lia)). lia. }
  rewrite Hm. apply Int64.signed_repr. unfold is_sintw, max_sint in Hr.
  change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807.
  change (2 ^ (64 - 1)) with 9223372036854775808 in Hr. lia.
Qed.

Theorem bridge_shl : forall x n, 0 <= x <= Int.max_unsigned -> 0 <= n < 32 ->
  Int.unsigned (Int.shl (Int.repr x) (Int.repr n)) = to_uintw 32 (lsl x n).
Proof.
  intros x n Hx Hn. unfold Int.shl. change Int.max_unsigned with 4294967295 in *.
  rewrite (Int.unsigned_repr x), (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Int.unsigned_repr_eq. reflexivity.
Qed.

Theorem bridge_shru : forall x n, 0 <= x <= Int.max_unsigned -> 0 <= n < 32 ->
  Int.unsigned (Int.shru (Int.repr x) (Int.repr n)) = lsr x n.
Proof.
  intros x n Hx Hn. unfold Int.shru, lsr. change Int.max_unsigned with 4294967295 in *.
  rewrite (Int.unsigned_repr x), (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
  apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. split.
  - apply Z.shiftr_nonneg. lia.
  - rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with x; [|lia].
    apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|].
    pose proof (Z.pow_le_mono_r 2 0 n ltac:(lia) ltac:(lia)) as H1. change (2 ^ 0) with 1 in H1.
    nia.
Qed.

Theorem bridge_shl64 : forall x n, 0 <= x <= Int64.max_unsigned -> 0 <= n < 64 ->
  Int64.unsigned (Int64.shl (Int64.repr x) (Int64.repr n)) = to_uintw 64 (lsl x n).
Proof.
  intros x n Hx Hn. unfold Int64.shl.
  change Int64.max_unsigned with 18446744073709551615 in *.
  rewrite (Int64.unsigned_repr x), (Int64.unsigned_repr n)
    by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite Int64.unsigned_repr_eq. reflexivity.
Qed.

Theorem bridge_shru64 : forall x n, 0 <= x <= Int64.max_unsigned -> 0 <= n < 64 ->
  Int64.unsigned (Int64.shru (Int64.repr x) (Int64.repr n)) = lsr x n.
Proof.
  intros x n Hx Hn. unfold Int64.shru, lsr.
  change Int64.max_unsigned with 18446744073709551615 in *.
  rewrite (Int64.unsigned_repr x), (Int64.unsigned_repr n)
    by (change Int64.max_unsigned with 18446744073709551615; lia).
  apply Int64.unsigned_repr. change Int64.max_unsigned with 18446744073709551615. split.
  - apply Z.shiftr_nonneg. lia.
  - rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with x; [|lia].
    apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|].
    pose proof (Z.pow_le_mono_r 2 0 n ltac:(lia) ltac:(lia)) as H1. change (2 ^ 0) with 1 in H1.
    nia.
Qed.

Theorem bridge_bitwise_32 : forall x y,
  0 <= x <= Int.max_unsigned -> 0 <= y <= Int.max_unsigned ->
  Int.unsigned (Int.and (Int.repr x) (Int.repr y)) = land x y /\
  Int.unsigned (Int.or (Int.repr x) (Int.repr y)) = lor x y /\
  Int.unsigned (Int.xor (Int.repr x) (Int.repr y)) = lxor x y /\
  Int.unsigned (Int.not (Int.repr x)) = to_uintw 32 (lnot x).
Proof.
  intros x y Hx Hy.
  assert (Hux : is_uintw 32 x) by (unfold is_uintw, max_uint; change Int.max_unsigned with 4294967295 in Hx; change (2 ^ 32) with 4294967296; lia).
  assert (Huy : is_uintw 32 y) by (unfold is_uintw, max_uint; change Int.max_unsigned with 4294967295 in Hy; change (2 ^ 32) with 4294967296; lia).
  destruct (cbits_uint_closures 32 x y ltac:(lia)) as (Hxor & Hor & Hand & _).
  pose proof (Hand Hux Huy) as Hr_and. pose proof (Hor Hux Huy) as Hr_or. pose proof (Hxor Hux Huy) as Hr_xor.
  unfold is_uintw, max_uint, land, lor, lxor in Hr_and, Hr_or, Hr_xor. change (2 ^ 32) with 4294967296 in *.
  repeat split.
  - unfold Int.and, land. rewrite (Int.unsigned_repr x), (Int.unsigned_repr y) by assumption. apply Int.unsigned_repr.
    change Int.max_unsigned with 4294967295. lia.
  - unfold Int.or, lor. rewrite (Int.unsigned_repr x), (Int.unsigned_repr y) by assumption. apply Int.unsigned_repr.
    change Int.max_unsigned with 4294967295. lia.
  - unfold Int.xor, lxor. rewrite (Int.unsigned_repr x), (Int.unsigned_repr y) by assumption. apply Int.unsigned_repr.
    change Int.max_unsigned with 4294967295. lia.
  - unfold Int.not, Int.xor, to_uintw, max_uint. rewrite lnot_eq.
    rewrite (Int.unsigned_repr x) by exact Hx.
    change (Int.unsigned Int.mone) with 4294967295.
    rewrite Int.unsigned_repr_eq. change Int.modulus with (2 ^ 32).
    rewrite <- !Z.land_ones by lia.
    apply Z.bits_inj'; intros i Hi.
    rewrite !Z.land_spec, !Z.lxor_spec, Z.lnot_spec by lia.
    destruct (Z.lt_ge_cases i 32).
    + rewrite Z.ones_spec_low by lia.
      replace 4294967295 with (Z.ones 32) by reflexivity.
      rewrite Z.ones_spec_low by lia.
      destruct (Z.testbit x i); reflexivity.
    + rewrite Z.ones_spec_high by lia. rewrite !andb_false_r. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 3: membytes codec vs Memdata                                      *)
(* ========================================================================= *)

Lemma int_of_bytes_decode : forall l, bytes_ok l ->
  int_of_bytes (map Byte.repr l) = decode_le l.
Proof.
  induction l as [|b tl IH]; intros H; cbn [map int_of_bytes decode_le]; [reflexivity|]. inversion H; subst.
  rewrite IH by exact H3. rewrite Byte.unsigned_repr by (unfold Byte.max_unsigned; cbn; lia). lia.
Qed.

Theorem bridge_decode_le : forall l, bytes_ok l ->
  decode_int (map Byte.repr l) = decode_le l.
Proof.
  intros l H. unfold decode_int, rev_if_be. change Archi.big_endian with false. cbn iota.
  apply int_of_bytes_decode, H.
Qed.

Theorem bridge_decode_be : forall l, bytes_ok l ->
  decode_le (rev l) = int_of_bytes (rev (map Byte.repr l)).
Proof.
  intros l H. rewrite <- map_rev. symmetry. apply int_of_bytes_decode.
  unfold bytes_ok in *. apply Forall_rev, H.
Qed.

Lemma bytes_of_int_encode : forall n v, 0 <= v ->
  map Byte.unsigned (bytes_of_int n v) = encode_le n v.
Proof.
  induction n as [|n IH]; intros v Hv; cbn; [reflexivity|].
  rewrite IH by (apply Z.div_pos; lia). rewrite Byte.unsigned_repr_eq.
  rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia. reflexivity.
Qed.

Theorem bridge_encode_le : forall n v, 0 <= v ->
  map Byte.unsigned (encode_int n v) = encode_le n v.
Proof.
  intros n v Hv. unfold encode_int, rev_if_be. change Archi.big_endian with false. cbn iota.
  apply bytes_of_int_encode, Hv.
Qed.

Theorem bridge_encode_be : forall n v, 0 <= v ->
  map Byte.unsigned (rev (bytes_of_int n v)) = rev (encode_le n v).
Proof.
  intros n v Hv. rewrite map_rev, bytes_of_int_encode by exact Hv. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 4: separated and valid_rw vs CompCert Memory                      *)
(* ========================================================================= *)

Definition blk (p : addr) : positive := Z.to_pos (base p).

(** Generalized separation bridge: holds for ANY pair of CompCert
    [memory_chunk]s (not only [Mint32]). *)
Theorem bridge_separated_store : forall chunk1 chunk2 m m' p q v,
  0 < base p -> 0 < base q ->
  separated p (size_chunk chunk1) q (size_chunk chunk2) ->
  Mem.store chunk1 m (blk p) (offset p) v = Some m' ->
  Mem.load chunk2 m' (blk q) (offset q) = Mem.load chunk2 m (blk q) (offset q).
Proof.
  intros chunk1 chunk2 m m' p q v Hp Hq Hs Hst. eapply Mem.load_store_other; [exact Hst|].
  pose proof (size_chunk_pos chunk1). pose proof (size_chunk_pos chunk2).
  unfold separated, blk in *.
  destruct (Z.eq_dec (base p) (base q)) as [E|E].
  - right. lia.
  - left. intro F. apply E. apply (f_equal Zpos) in F. rewrite !Z2Pos.id in F by lia. congruence.
Qed.

(** [valid_rw] implies CompCert [Mem.range_perm] whenever CompCert's
    permission table grants [Writable] across [[0, malloc b)] for every
    positive base [b]. *)
Theorem bridge_valid_rw_perm : forall (mal : malloc) m p n,
  (forall b ofs, 0 < b -> 0 <= ofs < mal b -> Mem.perm m (Z.to_pos b) ofs Cur Writable) ->
  valid_rw mal p n ->
  Mem.range_perm m (blk p) (offset p) (offset p + n) Cur Writable.
Proof.
  intros mal m p n Hperm Hval ofs Hofs.
  destruct (Z.le_gt_cases n 0) as [Hn|Hn]; [lia|].
  specialize (Hval ltac:(lia)) as (Hb & Ho & Hhi).
  unfold blk. apply Hperm; lia.
Qed.

(* ========================================================================= *)
(* Section 5: Points-to, Region, and Alias bridges to CompCert Memory        *)
(* ========================================================================= *)

(** Injectively map every [WrwPointsTo.cell] to a distinct CompCert block. *)
Definition cell_blk (c : cell) : Values.block := Pos.of_succ_nat c.

Lemma cell_blk_inj : forall c1 c2, cell_blk c1 = cell_blk c2 -> c1 = c2.
Proof. intros c1 c2 H. unfold cell_blk in H. apply SuccNat2Pos.inj, H. Qed.

(** Memory refinement: a CompCert memory [m] refines a concrete pointer
    state [st] when every pointer value [Vptr b ofs] stored in [m] at
    cell [c] reflects a concrete points-to target [st c = VPtr d] with
    [b = cell_blk d]. *)
Definition mem_refines (st : WrwPointsTo.state) (m : Mem.mem) : Prop :=
  forall c b ofs,
    Mem.load Mptr m (cell_blk c) 0 = Some (Vptr b ofs) ->
    exists d, b = cell_blk d /\ st c = VPtr d.

(** Points-to separation implies CompCert store/load non-interference:
    if a validated solution assigns distinct pointee regions to [p] and
    [q], then for any CompCert pointers [ba] and [bb] loaded from
    [cell_blk p] and [cell_blk q] in a memory refining [exec st0 prog],
    storing at [ba] leaves any load at [bb] unchanged. *)
Theorem bridge_pointsto_separation_store :
  forall ncells prog s st0 p q ba bb ofsa ofsb m m' chunk1 chunk2 ofs1 ofs2 v,
  solve ncells prog = Some s ->
  inv s st0 ->
  mem_refines (exec st0 prog) m ->
  Mem.load Mptr m (cell_blk p) 0 = Some (Vptr ba ofsa) ->
  Mem.load Mptr m (cell_blk q) 0 = Some (Vptr bb ofsb) ->
  pt s (rg s p) <> pt s (rg s q) ->
  Mem.store chunk1 m ba ofs1 v = Some m' ->
  Mem.load chunk2 m' bb ofs2 = Mem.load chunk2 m bb ofs2.
Proof.
  intros ncells prog s st0 p q ba bb ofsa ofsb m m' chunk1 chunk2 ofs1 ofs2 v
         Hsol Hi Href Hla Hlb Hsep Hst.
  destruct (Href p ba ofsa Hla) as [a [-> Ha]].
  destruct (Href q bb ofsb Hlb) as [b [-> Hb]].
  pose proof (solve_sound ncells prog s Hsol) as Hsat.
  pose proof (separation_sound s prog st0 p q a b Hsat Hi Ha Hb Hsep) as Hne.
  eapply Mem.load_store_other; [exact Hst|].
  left. intro E. apply Hne. apply cell_blk_inj. symmetry. exact E.
Qed.

(** Region bridge (with global initializers): a sound region solution
    over [inits] and [body] guarantees that storing through the CompCert
    pointer loaded from [p] preserves loads from any cell [x] in a
    different region. *)
Theorem bridge_region_separation_store :
  forall s inits body p x ba ofsa m m' chunk1 chunk2 ofs1 ofs2 v,
  region_sat_fixed s inits body ->
  mem_refines (exec (init_state inits) body) m ->
  Mem.load Mptr m (cell_blk p) 0 = Some (Vptr ba ofsa) ->
  pt s (rg s p) <> rg s x ->
  Mem.store chunk1 m ba ofs1 v = Some m' ->
  Mem.load chunk2 m' (cell_blk x) ofs2 = Mem.load chunk2 m (cell_blk x) ofs2.
Proof.
  intros s inits body p x ba ofsa m m' chunk1 chunk2 ofs1 ofs2 v Hsat Href Hla Hsep Hst.
  destruct (Href p ba ofsa Hla) as [a [-> Ha]].
  pose proof (region_fixed_sound_cell s inits body p x a Hsat Ha Hsep) as Hne.
  eapply Mem.load_store_other; [exact Hst|].
  left. intro E. apply Hne. apply cell_blk_inj. symmetry. exact E.
Qed.

(** Alias API bridge: whenever the extracted [api_may_alias] answers
    [Some false], any CompCert pointers [ba] and [bb] loaded from
    [cell_blk c1] and [cell_blk c2] in a memory refining [exec st_zero prog]
    denote distinct blocks, so storing at [ba] preserves loads at [bb]. *)
Theorem bridge_alias_sound_compcert :
  forall ncells prog c1 c2 ba bb ofsa ofsb m m' chunk1 chunk2 ofs1 ofs2 v,
  api_may_alias ncells prog c1 c2 = Some false ->
  mem_refines (exec st_zero prog) m ->
  Mem.load Mptr m (cell_blk c1) 0 = Some (Vptr ba ofsa) ->
  Mem.load Mptr m (cell_blk c2) 0 = Some (Vptr bb ofsb) ->
  Mem.store chunk1 m ba ofs1 v = Some m' ->
  Mem.load chunk2 m' bb ofs2 = Mem.load chunk2 m bb ofs2.
Proof.
  intros ncells prog c1 c2 ba bb ofsa ofsb m m' chunk1 chunk2 ofs1 ofs2 v Hma Href Hla Hlb Hst.
  destruct (Href c1 ba ofsa Hla) as [a [-> Ha]].
  destruct (Href c2 bb ofsb Hlb) as [b [-> Hb]].
  assert (Hne : a <> b).
  { intro E. subst b. exact (api_may_alias_sound ncells prog c1 c2 a Hma (conj Ha Hb)). }
  eapply Mem.load_store_other; [exact Hst|].
  left. intro E. apply Hne. apply cell_blk_inj. symmetry. exact E.
Qed.
