(** Formal bridge anchoring [Offsetmap_core] abstract transfer functions
    directly to upstream CompCert 3.18 [compcert.common.Memdata],
    [compcert.common.Memory], [compcert.common.Values], and
    [compcert.lib.Integers] C99 byte-memory semantics across all standard C99
    integer/boolean memory chunks ([Mbool], [Mint8unsigned], [Mint8signed],
    [Mint16unsigned], [Mint16signed], [Mint32], [Mint64]) and both
    little-endian and big-endian layouts.

    Zero manual CompCert mirrors: every memory value, chunk encoding/decoding,
    block allocation, load, store, loadbytes, and storebytes operation is
    imported directly from upstream [coq-compcert.3.18]. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers Zbits.
From compcert.common Require Import AST Values Memdata Memory.
From compcert.x86_64 Require Archi.
From OffsetmapVerified Require Import
  BitVal TrOffset VOrUninit VOrUninitFlags IntIntervalsExt
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice
  OffsetmapParam OffsetmapParamOps OffsetmapParamInst.
Import ListNotations.
Open Scope Z_scope.
Local Transparent Mem.alloc Mem.load Mem.loadbytes.

(** ========================================================================= *)
(** Section 1: Upstream CompCert 3.18 bit/byte abstraction & helpers          *)
(** ========================================================================= *)

(** Target endianness of upstream CompCert [Archi] ([true] = little-endian). *)
Definition cc_le : bool := negb Archi.big_endian.

Definition size_chunk_bits (chunk : memory_chunk) : Z :=
  8 * size_chunk chunk.

Lemma size_chunk_bits_pos : forall chunk, 0 < size_chunk_bits chunk.
Proof.
  intros chunk. unfold size_chunk_bits.
  pose proof (size_chunk_pos chunk). lia.
Qed.

Lemma size_chunk_bits_nat : forall chunk,
  size_chunk_bits chunk = 8 * Z.of_nat (size_chunk_nat chunk).
Proof.
  intros chunk. unfold size_chunk_bits.
  rewrite <- size_chunk_conv. reflexivity.
Qed.

(** Map an upstream CompCert [Memdata.memval] and bit position [bit in 0..7]
    to a concrete [BitVal.cbit]. *)
Definition cbit_of_memval (mv : memval) (bit : Z) : cbit :=
  match mv with
  | Undef => CB_uninit
  | Byte b => CB_bit (Z.testbit (Byte.unsigned b) bit)
  | Fragment _ _ _ => CB_esc
  end.

(** Bit-to-byte abstraction homomorphism over a CompCert [ZMap.t memval]
    block contents map, parameterized by endianness [le]. *)
Definition mem_of_contents (le : bool) (c : ZMap.t memval) : BitVal.mem :=
  fun p =>
    let byte_ofs := p / 8 in
    let bit_in_byte := if le then p mod 8 else 7 - (p mod 8) in
    cbit_of_memval (ZMap.get byte_ofs c) bit_in_byte.

(** Concretization of an [offsetmap] against a CompCert block contents map. *)
Definition gamma_om_contents (le : bool) (m : offsetmap) (c : ZMap.t memval) : Prop :=
  gamma_offsetmap le m (mem_of_contents le c).

(** Concretization of an [offsetmap] against block [b] of a real upstream
    CompCert [Mem.mem] memory state at target endianness [cc_le]. *)
Definition gamma_om_mem (m : offsetmap) (M : Mem.mem) (b : Values.block) : Prop :=
  gamma_om_contents cc_le m (PMap.get b (Mem.mem_contents M)).

(** Endianness-parameterized wrappers over upstream [Memdata.bytes_of_int] and
    [Memdata.int_of_bytes]; definitionally equal to [Memdata.encode_int] and
    [Memdata.decode_int] when [le = cc_le]. *)
Definition encode_int_le (le : bool) (sz : nat) (x : Z) : list byte :=
  if le then bytes_of_int sz x else List.rev (bytes_of_int sz x).

Definition decode_int_le (le : bool) (bl : list byte) : Z :=
  int_of_bytes (if le then bl else List.rev bl).

Lemma encode_int_le_cc : forall sz x,
  encode_int_le cc_le sz x = encode_int sz x.
Proof.
  intros sz x. unfold encode_int_le, encode_int, rev_if_be, cc_le.
  destruct Archi.big_endian; reflexivity.
Qed.

Lemma decode_int_le_cc : forall bl,
  decode_int_le cc_le bl = decode_int bl.
Proof.
  intros bl. unfold decode_int_le, decode_int, rev_if_be, cc_le.
  destruct Archi.big_endian; reflexivity.
Qed.

Lemma encode_int_le_length : forall le sz x,
  length (encode_int_le le sz x) = sz.
Proof.
  intros [] sz x; unfold encode_int_le.
  - apply length_bytes_of_int.
  - rewrite List.length_rev. apply length_bytes_of_int.
Qed.

Lemma byte_unsigned_repr_testbit : forall x k,
  0 <= k < 8 ->
  Z.testbit (Byte.unsigned (Byte.repr x)) k = Z.testbit x k.
Proof.
  intros x k [Hk0 Hk8].
  rewrite Byte.unsigned_repr_eq.
  change Byte.modulus with (Z.pow 2 8).
  apply Z.mod_pow2_bits_low. exact Hk8.
Qed.

Lemma byte_unsigned_testbit_high : forall b k,
  8 <= k ->
  Z.testbit (Byte.unsigned b) k = false.
Proof.
  intros b k Hk.
  pose proof (Byte.unsigned_range b) as Hrng.
  change Byte.modulus with (Z.pow 2 8) in Hrng.
  destruct (Z.eq_dec (Byte.unsigned b) 0) as [Hz | Hnz].
  - rewrite Hz. apply Z.bits_0.
  - apply Z.bits_above_log2; [lia |].
    assert (Hlog : Z.log2 (Byte.unsigned b) < 8) by (apply Z.log2_lt_pow2; lia).
    lia.
Qed.

Lemma div_pow2_mul_256 : forall x k,
  0 <= k ->
  (x / 256) / Z.pow 2 (8 * k) = x / Z.pow 2 (8 * (k + 1)).
Proof.
  intros x k Hk.
  rewrite Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
  f_equal.
  replace (8 * (k + 1)) with (8 + 8 * k) by lia.
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

Lemma nth_bytes_of_int : forall n x j,
  (j < n)%nat ->
  nth j (bytes_of_int n x) Byte.zero = Byte.repr (x / Z.pow 2 (8 * Z.of_nat j)).
Proof.
  induction n as [| n IH]; intros x j Hj.
  - lia.
  - destruct j as [| j'].
    + simpl bytes_of_int; simpl nth. rewrite Z.div_1_r. reflexivity.
    + simpl bytes_of_int; simpl nth. rewrite IH by lia. f_equal.
      rewrite div_pow2_mul_256 by lia.
      f_equal. f_equal. f_equal. lia.
Qed.

Lemma nth_encode_int_le : forall le n x j,
  (j < n)%nat ->
  nth j (encode_int_le le n x) Byte.zero =
    Byte.repr (x / Z.pow 2 (8 * (if le then Z.of_nat j else Z.of_nat n - 1 - Z.of_nat j))).
Proof.
  intros [] n x j Hj; unfold encode_int_le.
  - apply nth_bytes_of_int. exact Hj.
  - rewrite List.rev_nth by (rewrite length_bytes_of_int; exact Hj).
    rewrite length_bytes_of_int.
    rewrite nth_bytes_of_int by lia.
    f_equal. f_equal. f_equal. f_equal. lia.
Qed.

Lemma testbit_div_pow2 : forall x k bit,
  0 <= k -> 0 <= bit ->
  Z.testbit (x / Z.pow 2 k) bit = Z.testbit x (k + bit).
Proof.
  intros x k bit Hk Hb.
  rewrite <- Z.shiftr_div_pow2 by exact Hk.
  rewrite Z.shiftr_spec by exact Hb.
  f_equal. lia.
Qed.

Lemma nth_inj_bytes : forall bl j,
  (j < length bl)%nat ->
  nth j (inj_bytes bl) Undef = Byte (nth j bl Byte.zero).
Proof.
  induction bl as [| b bl' IH]; intros j Hj.
  - simpl in Hj. lia.
  - destruct j as [| j']; simpl in *.
    + reflexivity.
    + apply IH. lia.
Qed.

Lemma proj_bytes_length : forall vl bl,
  proj_bytes vl = Some bl ->
  length bl = length vl.
Proof.
  induction vl as [| mv vl' IH]; intros bl Hp; simpl in *.
  - inversion Hp. reflexivity.
  - destruct mv; try discriminate.
    destruct (proj_bytes vl') as [bl' |] eqn:Hp'; try discriminate.
    inversion Hp; subst. simpl. f_equal. apply IH. reflexivity.
Qed.

Lemma proj_bytes_nth : forall vl bl j,
  proj_bytes vl = Some bl ->
  (j < length vl)%nat ->
  nth j vl Undef = Byte (nth j bl Byte.zero).
Proof.
  induction vl as [| mv vl' IH]; intros bl j Hp Hj; simpl in *.
  - lia.
  - destruct mv; try discriminate.
    destruct (proj_bytes vl') as [bl' |] eqn:Hp'; try discriminate.
    inversion Hp; subst.
    destruct j as [| j']; simpl.
    + reflexivity.
    + apply IH; [reflexivity | lia].
Qed.

Lemma proj_bytes_None_of_in_undef : forall vl,
  In Undef vl -> proj_bytes vl = None.
Proof.
  induction vl as [| mv vl' IH]; intros Hin; simpl in *.
  - contradiction.
  - destruct Hin as [-> | Hin'].
    + reflexivity.
    + destruct mv; try reflexivity.
      rewrite IH by exact Hin'. reflexivity.
Qed.

Lemma proj_bytes_None_of_in_fragment : forall vl v q idx,
  In (Fragment v q idx) vl -> proj_bytes vl = None.
Proof.
  induction vl as [| mv vl' IH]; intros v q idx Hin; simpl in *.
  - contradiction.
  - destruct Hin as [-> | Hin'].
    + reflexivity.
    + destruct mv; try reflexivity.
      rewrite (IH v q idx Hin'). reflexivity.
Qed.

Lemma testbit_int_of_bytes_step : forall b y i,
  0 <= i ->
  Z.testbit (Byte.unsigned b + y * 256) i =
  if Z.ltb i 8 then Z.testbit (Byte.unsigned b) i else Z.testbit y (i - 8).
Proof.
  intros b y i Hi.
  pose proof (Byte.unsigned_range b) as Hrng.
  change Byte.modulus with 256 in Hrng.
  destruct (Z.ltb_spec i 8) as [Hlt | Hge].
  - rewrite <- (Z.mod_pow2_bits_low (Byte.unsigned b + y * 256) 8 i Hlt).
    change (Z.pow 2 8) with 256.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by exact Hrng.
    reflexivity.
  - replace i with (8 + (i - 8)) at 1 by lia.
    rewrite <- testbit_div_pow2 by lia.
    change (Z.pow 2 8) with 256.
    rewrite Z.div_add by lia.
    rewrite Z.div_small by exact Hrng.
    rewrite Z.add_0_l.
    reflexivity.
Qed.

Lemma testbit_int_of_bytes : forall bl j bit,
  (j < length bl)%nat ->
  0 <= bit < 8 ->
  Z.testbit (int_of_bytes bl) (8 * Z.of_nat j + bit) =
    Z.testbit (Byte.unsigned (nth j bl Byte.zero)) bit.
Proof.
  induction bl as [| b bl' IH]; intros j bit Hj Hbit.
  - simpl length in Hj. lia.
  - simpl int_of_bytes. rewrite testbit_int_of_bytes_step by lia.
    destruct j as [| j'].
    + simpl nth. replace (8 * Z.of_nat 0 + bit) with bit by lia.
      destruct (Z.ltb_spec bit 8); [reflexivity | lia].
    + simpl nth; simpl length in Hj.
      destruct (Z.ltb_spec (8 * Z.of_nat (S j') + bit) 8); [lia |].
      replace (8 * Z.of_nat (S j') + bit - 8) with (8 * Z.of_nat j' + bit) by lia.
      apply IH; [lia | exact Hbit].
Qed.

Lemma testbit_decode_int_le : forall le bl j bit,
  (j < length bl)%nat ->
  0 <= bit < 8 ->
  Z.testbit (decode_int_le le bl)
    (bit_pos le (8 * Z.of_nat (length bl)) (8 * Z.of_nat j + bit)) =
  Z.testbit (Byte.unsigned (nth j bl Byte.zero)) (if le then bit else 7 - bit).
Proof.
  intros [] bl j bit Hj Hbit; unfold decode_int_le, bit_pos.
  - apply testbit_int_of_bytes; assumption.
  - set (n := length bl).
    set (k := (n - 1 - j)%nat).
    assert (Hk : (k < length (List.rev bl))%nat) by (rewrite List.length_rev; lia).
    replace (8 * Z.of_nat n - 1 - (8 * Z.of_nat j + bit))
      with (8 * Z.of_nat k + (7 - bit)) by lia.
    rewrite testbit_int_of_bytes by (try exact Hk; lia).
    rewrite List.rev_nth by (unfold k, n in *; lia).
    replace (length bl - S k)%nat with j by (unfold k, n in *; lia).
    reflexivity.
Qed.

Lemma getN_nth : forall n ofs c j,
  (j < n)%nat ->
  nth j (Mem.getN n ofs c) Undef = ZMap.get (ofs + Z.of_nat j) c.
Proof.
  induction n as [| n IH]; intros ofs c j Hj.
  - lia.
  - destruct j as [| j'].
    + simpl Mem.getN; simpl nth. rewrite Z.add_0_r. reflexivity.
    + simpl Mem.getN; simpl nth. rewrite IH by lia. f_equal. lia.
Qed.

Lemma getN_in_at : forall n ofs c j,
  0 <= j < Z.of_nat n ->
  In (ZMap.get (ofs + j) c) (Mem.getN n ofs c).
Proof.
  intros n ofs c j Hj.
  replace j with (Z.of_nat (Z.to_nat j)) by lia.
  rewrite <- (getN_nth n ofs c (Z.to_nat j)) by lia.
  apply nth_In. rewrite Mem.getN_length. lia.
Qed.

Lemma setN_inside : forall vl ofs c q,
  ofs <= q < ofs + Z.of_nat (length vl) ->
  ZMap.get q (Mem.setN vl ofs c) = nth (Z.to_nat (q - ofs)) vl Undef.
Proof.
  induction vl as [| mv vl' IH]; intros ofs c q Hq.
  - simpl length in Hq. lia.
  - simpl Mem.setN; simpl length in Hq.
    destruct (Z.eq_dec q ofs) as [-> | Hneq].
    + rewrite Z.sub_diag. simpl Z.to_nat; simpl nth.
      rewrite Mem.setN_outside by lia.
      apply ZMap.gss.
    + rewrite IH by lia.
      replace (Z.to_nat (q - ofs)) with (S (Z.to_nat (q - (ofs + 1)))) by lia.
      reflexivity.
Qed.

(** Key bit/byte homomorphism for [Mem.setN (inj_bytes (encode_int_le ...))]. *)
Lemma mem_of_contents_setN_encode_int : forall le n x ofs c p,
  mem_of_contents le (Mem.setN (inj_bytes (encode_int_le le n x)) ofs c) p =
  mem_write_slice (mem_of_contents le c) (8 * ofs) (8 * Z.of_nat n)
    (cword_of_Z le (8 * Z.of_nat n) x) p.
Proof.
  intros le n x ofs c p.
  unfold mem_of_contents, mem_write_slice; cbv zeta.
  pose proof (Z.div_mod p 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)) as Hmb.
  set (q := p / 8) in *.
  set (r := p mod 8) in *.
  assert (Hlen : length (inj_bytes (encode_int_le le n x)) = n).
  { rewrite length_inj_bytes. apply encode_int_le_length. }
  destruct (Z.leb_spec (8 * ofs) p) as [Hlo | Hlo];
  destruct (Z.ltb_spec p (8 * ofs + 8 * Z.of_nat n)) as [Hhi | Hhi]; simpl andb.
  - assert (Hq : ofs <= q < ofs + Z.of_nat n) by lia.
    rewrite setN_inside by (rewrite Hlen; exact Hq).
    set (j := Z.to_nat (q - ofs)).
    assert (Hj : (j < n)%nat) by lia.
    rewrite nth_inj_bytes by (rewrite encode_int_le_length; exact Hj).
    rewrite nth_encode_int_le by exact Hj.
    destruct le; cbv iota; unfold cbit_of_memval, cword_of_Z, bit_pos; cbv iota.
    + rewrite byte_unsigned_repr_testbit by lia.
      rewrite testbit_div_pow2 by (unfold j; lia).
      f_equal. f_equal. unfold j; lia.
    + rewrite byte_unsigned_repr_testbit by lia.
      rewrite testbit_div_pow2 by (unfold j; lia).
      f_equal. f_equal. unfold j; lia.
  - rewrite Mem.setN_outside by (rewrite Hlen; lia). reflexivity.
  - rewrite Mem.setN_outside by (rewrite Hlen; lia). reflexivity.
  - rewrite Mem.setN_outside by (rewrite Hlen; lia). reflexivity.
Qed.

(** Key bit/byte homomorphism for [Mem.getN] when [proj_bytes = Some bl]. *)
Lemma mem_of_contents_getN_decode_int : forall le n ofs c bl,
  proj_bytes (Mem.getN n ofs c) = Some bl ->
  cword_eq_on (8 * Z.of_nat n)
    (mem_read_slice (mem_of_contents le c) (8 * ofs))
    (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl)).
Proof.
  intros le n ofs c bl Hproj k Hk.
  pose proof (proj_bytes_length _ _ Hproj) as Hlen.
  rewrite Mem.getN_length in Hlen.
  unfold mem_read_slice, mem_of_contents, cword_of_Z; cbv zeta.
  pose proof (Z.div_mod k 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound k 8 ltac:(lia)) as Hmb.
  set (jZ := k / 8) in *.
  set (bit := k mod 8) in *.
  assert (Hdiv : (8 * ofs + k) / 8 = ofs + jZ).
  { replace (8 * ofs + k) with (ofs * 8 + k) by lia.
    rewrite Z.div_add_l by lia. lia. }
  assert (Hmod : (8 * ofs + k) mod 8 = bit).
  { replace (8 * ofs + k) with (k + ofs * 8) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  rewrite Hdiv, Hmod.
  set (j := Z.to_nat jZ).
  assert (Hj : (j < n)%nat) by lia.
  assert (Hcell : ZMap.get (ofs + jZ) c = Byte (nth j bl Byte.zero)).
  { replace jZ with (Z.of_nat j) by lia.
    rewrite <- (getN_nth n ofs c j Hj).
    apply (proj_bytes_nth _ _ j Hproj). rewrite Mem.getN_length. exact Hj. }
  rewrite Hcell. simpl.
  rewrite <- Hlen.
  replace k with (8 * Z.of_nat j + bit) by lia.
  rewrite testbit_decode_int_le by (try lia; exact Hmb).
  reflexivity.
Qed.

(** Key bit/byte homomorphism for [Mem.setN (Mem.getN ...)] ([memcpy]). *)
Lemma mem_of_contents_memcpy : forall le c_src c_dst src_ofs dst_ofs n p,
  0 <= n ->
  mem_of_contents le (Mem.setN (Mem.getN (Z.to_nat n) src_ofs c_src) dst_ofs c_dst) p =
  mem_write_slice (mem_of_contents le c_dst) (8 * dst_ofs) (8 * n)
    (mem_read_slice (mem_of_contents le c_src) (8 * src_ofs)) p.
Proof.
  intros le c_src c_dst src_ofs dst_ofs n p Hn.
  unfold mem_of_contents, mem_write_slice, mem_read_slice; cbv zeta.
  pose proof (Z.div_mod p 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)) as Hmb.
  set (q := p / 8) in *.
  set (r := p mod 8) in *.
  assert (Hlen : Z.of_nat (length (Mem.getN (Z.to_nat n) src_ofs c_src)) = n).
  { rewrite Mem.getN_length. lia. }
  destruct (Z.leb_spec (8 * dst_ofs) p) as [Hlo | Hlo];
  destruct (Z.ltb_spec p (8 * dst_ofs + 8 * n)) as [Hhi | Hhi]; simpl andb.
  - assert (Hq : dst_ofs <= q < dst_ofs + n) by lia.
    rewrite setN_inside by (rewrite Hlen; exact Hq).
    rewrite getN_nth by lia.
    assert (Hdiv : (8 * src_ofs + (p - 8 * dst_ofs)) / 8 = src_ofs + Z.of_nat (Z.to_nat (q - dst_ofs))).
    { replace (8 * src_ofs + (p - 8 * dst_ofs)) with ((src_ofs + q - dst_ofs) * 8 + r) by lia.
      rewrite Z.div_add_l by lia. rewrite Z.div_small by exact Hmb. lia. }
    assert (Hmod : (8 * src_ofs + (p - 8 * dst_ofs)) mod 8 = r).
    { replace (8 * src_ofs + (p - 8 * dst_ofs)) with (r + (src_ofs + q - dst_ofs) * 8) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. exact Hmb. }
    rewrite Hdiv, Hmod. reflexivity.
  - rewrite Mem.setN_outside by (rewrite Hlen; lia). reflexivity.
  - rewrite Mem.setN_outside by (rewrite Hlen; lia). reflexivity.
  - rewrite Mem.setN_outside by (rewrite Hlen; lia). reflexivity.
Qed.

(** Connecting [gamma_vou_val] and [gamma_v] to upstream [Int]/[Int64] equality. *)
Lemma gamma_vou_val_to_gamma_v : forall le w v n,
  0 < w ->
  gamma_vou_val v (CV_int n) ->
  gamma_v le w v (cword_of_Z le w n).
Proof.
  intros le w [[init esc] [| | lo hi r m |]] n Hw Hval; simpl in *.
  - contradiction.
  - subst n. intros k Hk. unfold cword_of_Z. rewrite Z.bits_0. reflexivity.
  - exists n. split; [exact Hval |].
    intros k Hk. unfold cword_of_Z. reflexivity.
  - intros k Hk. unfold cword_of_Z. exact I.
Qed.

Lemma gamma_v_cword_of_Z_exists_same_bits : forall le w v x,
  0 < w ->
  gamma_v le w v (cword_of_Z le w x) ->
  exists n,
    gamma_vou_val v (CV_int n) /\
    forall i, 0 <= i < w -> Z.testbit n i = Z.testbit x i.
Proof.
  intros le w [[init esc] [| | lo hi r m |]] x Hw Hgv; simpl in *.
  - exfalso. specialize (Hgv 0 ltac:(lia)). unfold cword_of_Z in Hgv. exact Hgv.
  - exists 0. split; [reflexivity |].
    intros i Hi. rewrite Z.bits_0.
    specialize (Hgv (bit_pos le w i) (bit_pos_range le w i Hi)).
    unfold cword_of_Z in Hgv. rewrite bit_pos_involutive in Hgv.
    symmetry. exact Hgv.
  - destruct Hgv as [n [Hn Hbits]].
    exists n. split; [exact Hn |].
    intros i Hi.
    specialize (Hbits (bit_pos le w i) (bit_pos_range le w i Hi)).
    unfold cword_of_Z in Hbits. rewrite bit_pos_involutive in Hbits.
    symmetry. exact Hbits.
  - exists x. split; [exact I | intros i _; reflexivity].
Qed.

Lemma int_zero_ext_eq_of_bits : forall w n x,
  0 < w <= 32 ->
  (forall i, 0 <= i < w -> Z.testbit n i = Z.testbit x i) ->
  Int.zero_ext w (Int.repr n) = Int.zero_ext w (Int.repr x).
Proof.
  intros w n x Hw Hbits.
  apply Int.same_bits_eq. intros i Hi.
  rewrite !Int.bits_zero_ext by lia.
  destruct (zlt i w) as [Hlt | Hge]; [| reflexivity].
  rewrite !Int.testbit_repr by exact Hi.
  apply Hbits. lia.
Qed.

Lemma int_sign_ext_eq_of_bits : forall w n x,
  0 < w <= 32 ->
  (forall i, 0 <= i < w -> Z.testbit n i = Z.testbit x i) ->
  Int.sign_ext w (Int.repr n) = Int.sign_ext w (Int.repr x).
Proof.
  intros w n x Hw Hbits.
  apply Int.same_bits_eq. intros i Hi.
  rewrite !Int.bits_sign_ext by lia.
  destruct (zlt i w) as [Hlt | Hge].
  - rewrite !Int.testbit_repr by exact Hi. apply Hbits. lia.
  - rewrite !Int.testbit_repr by (change Int.zwordsize with 32; lia).
    apply Hbits. lia.
Qed.

Lemma int_repr_eq_of_bits : forall n x,
  (forall i, 0 <= i < 32 -> Z.testbit n i = Z.testbit x i) ->
  Int.repr n = Int.repr x.
Proof.
  intros n x Hbits.
  apply Int.same_bits_eq. intros i Hi.
  rewrite !Int.testbit_repr by exact Hi.
  apply Hbits. change Int.zwordsize with 32 in Hi. exact Hi.
Qed.

Lemma int64_repr_eq_of_bits : forall n x,
  (forall i, 0 <= i < 64 -> Z.testbit n i = Z.testbit x i) ->
  Int64.repr n = Int64.repr x.
Proof.
  intros n x Hbits.
  apply Int64.same_bits_eq. intros i Hi.
  rewrite !Int64.testbit_repr by exact Hi.
  apply Hbits. change Int64.zwordsize with 64 in Hi. exact Hi.
Qed.

Lemma gamma_v_has_uninit_flag : forall le w v cw,
  gamma_v le w v cw ->
  cword_has_uninit w cw ->
  v_init (vou_flags v) = false.
Proof.
  intros le w [[init esc] [| | lo hi r m |]] cw Hgv [k [Hk Hcu]]; simpl in *;
    try (specialize (Hgv k Hk); rewrite Hcu in Hgv; exact Hgv).
  destruct Hgv as [n [_ Hbits]].
  specialize (Hbits k Hk). rewrite Hcu in Hbits. exact Hbits.
Qed.

Lemma gamma_v_conflated_has_uninit_flag : forall le w v cw,
  gamma_v_conflated le w v cw ->
  cword_has_uninit w cw ->
  v_init (vou_flags v) = false.
Proof.
  intros le w v cw [H1 | [H2 | H3]] Hu.
  - destruct H1 as [_ [Hinit _]]. exact Hinit.
  - destruct H2 as [_ [_ Himp]]. exact (Himp Hu).
  - eapply gamma_v_has_uninit_flag; [exact H3 | exact Hu].
Qed.

Lemma gamma_v_has_esc_flag : forall le w v cw,
  gamma_v le w v cw ->
  cword_has_esc w cw ->
  v_esc (vou_flags v) = true.
Proof.
  intros le w [[init esc] [| | lo hi r m |]] cw Hgv [k [Hk Hce]]; simpl in *;
    try (specialize (Hgv k Hk); rewrite Hce in Hgv; exact Hgv).
  destruct Hgv as [n [_ Hbits]].
  specialize (Hbits k Hk). rewrite Hce in Hbits. exact Hbits.
Qed.

Lemma gamma_v_conflated_has_esc_flag : forall le w v cw,
  gamma_v_conflated le w v cw ->
  cword_has_esc w cw ->
  v_esc (vou_flags v) = true.
Proof.
  intros le w v cw [H1 | [H2 | H3]] He.
  - destruct H1 as [_ [_ Himp]]. exact (Himp He).
  - destruct H2 as [_ [Hesc _]]. exact Hesc.
  - eapply gamma_v_has_esc_flag; [exact H3 | exact He].
Qed.

Lemma gamma_offsetmap_ext : forall le m M1 M2,
  (forall p, M1 p = M2 p) ->
  gamma_offsetmap le m M1 ->
  gamma_offsetmap le m M2.
Proof.
  intros le m M1 M2 Hext Hg.
  unfold gamma_offsetmap in *.
  rewrite Forall_forall in *.
  intros s Hin.
  eapply gamma_slice_ext; [| apply Hg; exact Hin].
  intros p _. apply Hext.
Qed.

(** ========================================================================= *)
(** Section 2: Upstream CompCert 3.18 [Mem.alloc] soundness (0 axioms)        *)
(** ========================================================================= *)

Theorem compcert_empty_contents_sound : forall le nbytes,
  0 <= nbytes ->
  gamma_om_contents le (om_create_isotropic (8 * nbytes) vou_uninitialized) (ZMap.init Undef).
Proof.
  intros le nbytes Hn.
  unfold gamma_om_contents.
  destruct (Z.eq_dec nbytes 0) as [-> | Hnz].
  - unfold om_create_isotropic. simpl. apply om_empty_sound.
  - apply om_create_isotropic_sound; [apply vou_uninitialized_wf | lia |].
    intros p _. unfold mem_of_contents. rewrite ZMap.gi. reflexivity.
Qed.

Theorem compcert_alloc_block_sound : forall M M' b nbytes,
  0 <= nbytes ->
  Mem.alloc M 0 nbytes = (M', b) ->
  gamma_om_mem (om_create_isotropic (8 * nbytes) vou_uninitialized) M' b.
Proof.
  intros M M' b nbytes Hn Halloc.
  unfold gamma_om_mem.
  unfold Mem.alloc in Halloc. inversion Halloc; subst M' b; clear Halloc.
  simpl. rewrite PMap.gss.
  apply compcert_empty_contents_sound. exact Hn.
Qed.

(** ========================================================================= *)
(** Section 3: Upstream CompCert 3.18 [Mem.store] & [Mem.setN] -> [om_update] *)
(**            (0 axioms, strong & weak, all 7 chunks, LE & BE)               *)
(** ========================================================================= *)

Theorem compcert_storebytes_endian_sound : forall le exact n validity offsets v plevel m c ofs x,
  (0 < n)%nat ->
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_contents le m c ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) (8 * Z.of_nat n) ->
  0 <= ofs -> 8 * ofs + 8 * Z.of_nat n <= om_size m ->
  gamma_vou_val v (CV_int x) ->
  exists m',
    om_update le exact validity offsets (8 * Z.of_nat n) v plevel m = Value m' /\
    gamma_om_contents le m' (Mem.setN (inj_bytes (encode_int_le le n x)) ofs c) /\
    ((exact = false \/ is_weak_validity validity = true) -> gamma_om_contents le m' c).
Proof.
  intros le exact n validity offsets v plevel m c ofs x
    Hn Hwm Hwiv Hwval Hwv Hgc Hgo Hva Hofs Hbound Hvx.
  destruct (om_update_sound le exact validity offsets (8 * Z.of_nat n) v plevel m
              (mem_of_contents le c) (8 * ofs) (cword_of_Z le (8 * Z.of_nat n) x)
              Hwm Hwiv Hwval Hwv Hgc Hgo Hva ltac:(lia) Hbound
              (gamma_vou_val_to_gamma_v le (8 * Z.of_nat n) v x ltac:(lia) Hvx))
    as [m' [Hupd Hgm']].
  exists m'. repeat split; [exact Hupd | |].
  - unfold gamma_om_contents.
    eapply gamma_offsetmap_ext; [| exact Hgm'].
    intros p. symmetry. apply mem_of_contents_setN_encode_int.
  - intros Hweak.
    eapply om_update_weak_unchanged; [exact Hwm | exact Hwv | exact Hweak | exact Hupd | exact Hgc].
Qed.

Theorem compcert_mem_store_int_sound : forall exact chunk validity offsets v plevel m M M' b ofs i,
  (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
   chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) (size_chunk_bits chunk) ->
  0 <= ofs -> 8 * ofs + size_chunk_bits chunk <= om_size m ->
  gamma_vou_val v (CV_int (Int.unsigned i)) ->
  Mem.store chunk M b ofs (Vint i) = Some M' ->
  exists m',
    om_update cc_le exact validity offsets (size_chunk_bits chunk) v plevel m = Value m' /\
    gamma_om_mem m' M' b /\
    ((exact = false \/ is_weak_validity validity = true) -> gamma_om_mem m' M b).
Proof.
  intros exact chunk validity offsets v plevel m M M' b ofs i
    Hchunk Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst.
  pose proof (Mem.store_mem_contents _ _ _ _ _ _ Hst) as Hcont.
  assert (Henc : encode_val chunk (Vint i) =
                 inj_bytes (encode_int_le cc_le (size_chunk_nat chunk) (Int.unsigned i))).
  { destruct Hchunk as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      rewrite encode_int_le_cc; reflexivity. }
  assert (Hpos : (0 < size_chunk_nat chunk)%nat).
  { destruct (size_chunk_nat_pos chunk) as [k Hk]. lia. }
  rewrite size_chunk_bits_nat in *.
  destruct (compcert_storebytes_endian_sound cc_le exact (size_chunk_nat chunk) validity offsets
              v plevel m (PMap.get b (Mem.mem_contents M)) ofs (Int.unsigned i)
              Hpos Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi)
    as [m' [Hupd [Hg' Hweak]]].
  exists m'. repeat split; [exact Hupd | | exact Hweak].
  unfold gamma_om_mem. rewrite Hcont, PMap.gss, Henc. exact Hg'.
Qed.

Theorem compcert_mem_store_int64_sound : forall exact validity offsets v plevel m M M' b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 64 ->
  0 <= ofs -> 8 * ofs + 64 <= om_size m ->
  gamma_vou_val v (CV_int (Int64.unsigned i)) ->
  Mem.store Mint64 M b ofs (Vlong i) = Some M' ->
  exists m',
    om_update cc_le exact validity offsets 64 v plevel m = Value m' /\
    gamma_om_mem m' M' b /\
    ((exact = false \/ is_weak_validity validity = true) -> gamma_om_mem m' M b).
Proof.
  intros exact validity offsets v plevel m M M' b ofs i
    Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst.
  pose proof (Mem.store_mem_contents _ _ _ _ _ _ Hst) as Hcont.
  assert (Henc : encode_val Mint64 (Vlong i) =
                 inj_bytes (encode_int_le cc_le 8%nat (Int64.unsigned i))).
  { rewrite encode_int_le_cc. reflexivity. }
  destruct (compcert_storebytes_endian_sound cc_le exact 8%nat validity offsets
              v plevel m (PMap.get b (Mem.mem_contents M)) ofs (Int64.unsigned i)
              ltac:(lia) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi)
    as [m' [Hupd [Hg' Hweak]]].
  exists m'. repeat split; [exact Hupd | | exact Hweak].
  unfold gamma_om_mem. rewrite Hcont, PMap.gss, Henc. exact Hg'.
Qed.

Theorem compcert_mem_store_other_block_sound : forall chunk m M M' b b' ofs v,
  b' <> b ->
  gamma_om_mem m M b' ->
  Mem.store chunk M b ofs v = Some M' ->
  gamma_om_mem m M' b'.
Proof.
  intros chunk m M M' b b' ofs v Hneq Hgm Hst.
  unfold gamma_om_mem in *.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ Hst).
  rewrite PMap.gso by exact Hneq.
  exact Hgm.
Qed.

Theorem c99_store_bool_sound : forall exact validity offsets v plevel m M M' b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 8 ->
  0 <= ofs -> 8 * ofs + 8 <= om_size m ->
  gamma_vou_val v (CV_int (Int.unsigned i)) ->
  Mem.store Mbool M b ofs (Vint i) = Some M' ->
  exists m',
    om_update cc_le exact validity offsets 8 v plevel m = Value m' /\
    gamma_om_mem m' M' b.
Proof.
  intros exact validity offsets v plevel m M M' b ofs i
    Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst.
  destruct (compcert_mem_store_int_sound exact Mbool validity offsets v plevel m M M' b ofs i
              ltac:(auto 10) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
    as [m' [Hu [Hg _]]].
  exists m'; split; assumption.
Qed.

Theorem c99_store_int8_sound : forall exact validity offsets v plevel m M M' b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 8 ->
  0 <= ofs -> 8 * ofs + 8 <= om_size m ->
  gamma_vou_val v (CV_int (Int.unsigned i)) ->
  (Mem.store Mint8unsigned M b ofs (Vint i) = Some M' \/
   Mem.store Mint8signed M b ofs (Vint i) = Some M') ->
  exists m',
    om_update cc_le exact validity offsets 8 v plevel m = Value m' /\
    gamma_om_mem m' M' b.
Proof.
  intros exact validity offsets v plevel m M M' b ofs i
    Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi [Hst | Hst].
  - destruct (compcert_mem_store_int_sound exact Mint8unsigned validity offsets v plevel m M M' b ofs i
                ltac:(auto 10) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
      as [m' [Hu [Hg _]]].
    exists m'; split; assumption.
  - destruct (compcert_mem_store_int_sound exact Mint8signed validity offsets v plevel m M M' b ofs i
                ltac:(auto 10) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
      as [m' [Hu [Hg _]]].
    exists m'; split; assumption.
Qed.

Theorem c99_store_int16_sound : forall exact validity offsets v plevel m M M' b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 16 ->
  0 <= ofs -> 8 * ofs + 16 <= om_size m ->
  gamma_vou_val v (CV_int (Int.unsigned i)) ->
  (Mem.store Mint16unsigned M b ofs (Vint i) = Some M' \/
   Mem.store Mint16signed M b ofs (Vint i) = Some M') ->
  exists m',
    om_update cc_le exact validity offsets 16 v plevel m = Value m' /\
    gamma_om_mem m' M' b.
Proof.
  intros exact validity offsets v plevel m M M' b ofs i
    Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi [Hst | Hst].
  - destruct (compcert_mem_store_int_sound exact Mint16unsigned validity offsets v plevel m M M' b ofs i
                ltac:(auto 10) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
      as [m' [Hu [Hg _]]].
    exists m'; split; assumption.
  - destruct (compcert_mem_store_int_sound exact Mint16signed validity offsets v plevel m M M' b ofs i
                ltac:(auto 10) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
      as [m' [Hu [Hg _]]].
    exists m'; split; assumption.
Qed.

Theorem c99_store_int32_sound : forall exact validity offsets v plevel m M M' b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 32 ->
  0 <= ofs -> 8 * ofs + 32 <= om_size m ->
  gamma_vou_val v (CV_int (Int.unsigned i)) ->
  Mem.store Mint32 M b ofs (Vint i) = Some M' ->
  exists m',
    om_update cc_le exact validity offsets 32 v plevel m = Value m' /\
    gamma_om_mem m' M' b.
Proof.
  intros exact validity offsets v plevel m M M' b ofs i
    Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst.
  destruct (compcert_mem_store_int_sound exact Mint32 validity offsets v plevel m M M' b ofs i
              ltac:(auto 10) Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
    as [m' [Hu [Hg _]]].
  exists m'; split; assumption.
Qed.

Theorem c99_store_int64_sound : forall exact validity offsets v plevel m M M' b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 64 ->
  0 <= ofs -> 8 * ofs + 64 <= om_size m ->
  gamma_vou_val v (CV_int (Int64.unsigned i)) ->
  Mem.store Mint64 M b ofs (Vlong i) = Some M' ->
  exists m',
    om_update cc_le exact validity offsets 64 v plevel m = Value m' /\
    gamma_om_mem m' M' b.
Proof.
  intros exact validity offsets v plevel m M M' b ofs i
    Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst.
  destruct (compcert_mem_store_int64_sound exact validity offsets v plevel m M M' b ofs i
              Hwm Hwiv Hwval Hwv Hgm Hgo Hva Hofs Hbound Hvi Hst)
    as [m' [Hu [Hg _]]].
  exists m'; split; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: Upstream CompCert 3.18 [Mem.loadbytes] & [Mem.load] ->         *)
(**            [om_find] soundness (aligned, unaligned, periodic, LE & BE)    *)
(** ========================================================================= *)

(** Endianness-general byte-load soundness (0 axioms, both LE and BE). *)
Theorem compcert_loadbytes_endian_sound : forall le cb n validity offsets m c ofs bl,
  (0 < n)%nat ->
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_contents le m c ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) (8 * Z.of_nat n) ->
  0 <= ofs -> 8 * ofs + 8 * Z.of_nat n <= om_size m ->
  proj_bytes (Mem.getN n ofs c) = Some bl ->
  let res := om_find le cb validity offsets (8 * Z.of_nat n) m in
  gamma_v le (8 * Z.of_nat n) res
    (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl)) /\
  exists x,
    gamma_vou_val res (CV_int x) /\
    forall i, 0 <= i < 8 * Z.of_nat n -> Z.testbit x i = Z.testbit (decode_int_le le bl) i.
Proof.
  intros le cb n validity offsets m c ofs bl
    Hn Hwm Hwiv Hwval Hgc Hgo Hva Hofs Hbound Hproj.
  pose proof (mem_of_contents_getN_decode_int le n ofs c bl Hproj) as Hslice.
  pose proof (om_find_sound le cb validity offsets (8 * Z.of_nat n) m
                (mem_of_contents le c) (8 * ofs)
                Hwm Hwiv Hwval Hgc Hgo Hva ltac:(lia) Hbound) as Hfind.
  assert (Hgv : gamma_v le (8 * Z.of_nat n)
                  (om_find le cb validity offsets (8 * Z.of_nat n) m)
                  (cword_of_Z le (8 * Z.of_nat n) (decode_int_le le bl))).
  { destruct cb.
    - apply gamma_v_conflated_all_bits.
      + intros k Hk. unfold cword_of_Z. eexists; reflexivity.
      + eapply gamma_v_conflated_eq_on; [exact Hslice | exact Hfind].
    - eapply gamma_v_eq_on; [exact Hslice | exact Hfind]. }
  split; [exact Hgv |].
  apply (gamma_v_cword_of_Z_exists_same_bits le); [lia | exact Hgv].
Qed.

(** Axiom-free upstream [Mem.loadbytes] + [Memdata.decode_int] soundness. *)
Theorem compcert_mem_loadbytes_decode_int_sound :
  forall cb chunk validity offsets m M b ofs vl bl,
    wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
    gamma_om_mem m M b ->
    gamma_ival_in offsets (8 * ofs) ->
    valid_access validity (8 * ofs) (size_chunk_bits chunk) ->
    0 <= ofs -> 8 * ofs + size_chunk_bits chunk <= om_size m ->
    Mem.loadbytes M b ofs (size_chunk chunk) = Some vl ->
    proj_bytes vl = Some bl ->
    let res := om_find cc_le cb validity offsets (size_chunk_bits chunk) m in
    exists x,
      gamma_vou_val res (CV_int x) /\
      forall i, 0 <= i < size_chunk_bits chunk -> Z.testbit x i = Z.testbit (decode_int bl) i.
Proof.
  intros cb chunk validity offsets m M b ofs vl bl
    Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hlb Hproj.
  unfold Mem.loadbytes in Hlb.
  destruct (Mem.range_perm_dec M b ofs (ofs + size_chunk chunk) Cur Readable);
    [| discriminate].
  inversion Hlb; subst vl; clear Hlb.
  assert (Hpos : (0 < size_chunk_nat chunk)%nat).
  { destruct (size_chunk_nat_pos chunk) as [k Hk]. lia. }
  change (Z.to_nat (size_chunk chunk)) with (size_chunk_nat chunk) in Hproj.
  rewrite size_chunk_bits_nat in *.
  destruct (compcert_loadbytes_endian_sound cc_le cb (size_chunk_nat chunk) validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              Hpos Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [x [Hx Hbits]]].
  exists x; split; [exact Hx |].
  intros i Hi. rewrite Hbits by exact Hi.
  rewrite decode_int_le_cc. reflexivity.
Qed.

(** Helper extracting [proj_bytes] from upstream [Mem.load] on integer chunks. *)
Lemma mem_load_int_proj_bytes : forall chunk M b ofs v,
  (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
   chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
  Mem.load chunk M b ofs = Some (Vint v) ->
  exists bl,
    proj_bytes (Mem.getN (size_chunk_nat chunk) ofs (PMap.get b (Mem.mem_contents M))) = Some bl /\
    decode_val chunk (Mem.getN (size_chunk_nat chunk) ofs (PMap.get b (Mem.mem_contents M))) = Vint v.
Proof.
  intros chunk M b ofs v Hchunk Hld.
  unfold Mem.load in Hld.
  destruct (Mem.valid_access_dec M chunk b ofs Readable); [| discriminate].
  injection Hld as Hdec.
  destruct (proj_bytes (Mem.getN (size_chunk_nat chunk) ofs (PMap.get b (Mem.mem_contents M)))) as [bl |] eqn:Hproj.
  - exists bl; split; [reflexivity | exact Hdec].
  - unfold decode_val in Hdec. rewrite Hproj in Hdec.
    destruct Hchunk as [-> | [-> | [-> | [-> | [-> | ->]]]]]; discriminate.
Qed.

Definition no_fragments (vl : list memval) : Prop :=
  Forall (fun mv => match mv with Fragment _ _ _ => False | _ => True end) vl.

Lemma decode_val_mint64_vlong : forall vl v,
  no_fragments vl ->
  decode_val Mint64 vl = Vlong v ->
  exists bl, proj_bytes vl = Some bl /\ Int64.repr (decode_int bl) = v.
Proof.
  intros vl v Hnf Hdec.
  unfold decode_val in Hdec.
  destruct (proj_bytes vl) as [bl |] eqn:Hproj.
  - exists bl; split; [reflexivity | injection Hdec; auto].
  - exfalso.
    change Archi.ptr64 with true in Hdec.
    unfold Val.load_result, proj_value in Hdec.
    destruct vl as [| mv tl]; [discriminate |].
    inversion Hnf as [| ? ? Hmv _]; subst.
    destruct mv; [discriminate | discriminate | exact Hmv].
Qed.

Lemma mem_load_int64_proj_bytes : forall M b ofs v,
  no_fragments (Mem.getN 8%nat ofs (PMap.get b (Mem.mem_contents M))) ->
  Mem.load Mint64 M b ofs = Some (Vlong v) ->
  exists bl,
    proj_bytes (Mem.getN 8%nat ofs (PMap.get b (Mem.mem_contents M))) = Some bl /\
    Int64.repr (decode_int bl) = v.
Proof.
  intros M b ofs v Hnf Hld.
  unfold Mem.load in Hld.
  destruct (Mem.valid_access_dec M Mint64 b ofs Readable); [| discriminate].
  injection Hld as Hdec.
  apply decode_val_mint64_vlong; [exact Hnf | exact Hdec].
Qed.

(** Real upstream [Mem.load] per-chunk C99 corollaries (all 7 integer/bool chunks). *)

Theorem c99_load_bool_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 8 ->
  0 <= ofs -> 8 * ofs + 8 <= om_size m ->
  Mem.load Mbool M b ofs = Some (Vint i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 8 m) (CV_int n) /\
    Int.zero_ext 8 (Int.repr n) = i /\
    (i = Int.zero \/ i = Int.one).
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hld.
  destruct (mem_load_int_proj_bytes Mbool M b ofs i ltac:(auto 10) Hld) as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec.
  unfold Val.norm_bool, Val.is_bool in Hdec.
  set (z8 := Int.zero_ext 8 (Int.repr (decode_int bl))) in *.
  destruct (Val.eq (Vint z8) Vtrue) as [Hz1 | Hn1].
  - simpl in Hdec. injection Hdec as Hi; subst i.
    unfold Vtrue in Hz1. assert (Hz1' : z8 = Int.one) by congruence.
    destruct (compcert_loadbytes_endian_sound cc_le cb 1%nat validity offsets
                m (PMap.get b (Mem.mem_contents M)) ofs bl
                ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
      as [_ [n [Hn Hbits]]].
    exists n. repeat split; [exact Hn | | right; exact Hz1'].
    unfold z8. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
  - destruct (Val.eq (Vint z8) Vfalse) as [Hz0 | Hn0]; [| simpl in Hdec; discriminate].
    simpl in Hdec. injection Hdec as Hi; subst i.
    unfold Vfalse in Hz0. assert (Hz0' : z8 = Int.zero) by congruence.
    destruct (compcert_loadbytes_endian_sound cc_le cb 1%nat validity offsets
                m (PMap.get b (Mem.mem_contents M)) ofs bl
                ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
      as [_ [n [Hn Hbits]]].
    exists n. repeat split; [exact Hn | | left; exact Hz0'].
    unfold z8. apply int_zero_ext_eq_of_bits; [lia |].
    intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem c99_load_int8unsigned_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 8 ->
  0 <= ofs -> 8 * ofs + 8 <= om_size m ->
  Mem.load Mint8unsigned M b ofs = Some (Vint i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 8 m) (CV_int n) /\
    Int.zero_ext 8 (Int.repr n) = i.
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hld.
  destruct (mem_load_int_proj_bytes Mint8unsigned M b ofs i ltac:(auto 10) Hld) as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (compcert_loadbytes_endian_sound cc_le cb 1%nat validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [n [Hn Hbits]]].
  exists n. split; [exact Hn |].
  apply int_zero_ext_eq_of_bits; [lia |].
  intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem c99_load_int8signed_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 8 ->
  0 <= ofs -> 8 * ofs + 8 <= om_size m ->
  Mem.load Mint8signed M b ofs = Some (Vint i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 8 m) (CV_int n) /\
    Int.sign_ext 8 (Int.repr n) = i.
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hld.
  destruct (mem_load_int_proj_bytes Mint8signed M b ofs i ltac:(auto 10) Hld) as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (compcert_loadbytes_endian_sound cc_le cb 1%nat validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [n [Hn Hbits]]].
  exists n. split; [exact Hn |].
  apply int_sign_ext_eq_of_bits; [lia |].
  intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem c99_load_int16unsigned_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 16 ->
  0 <= ofs -> 8 * ofs + 16 <= om_size m ->
  Mem.load Mint16unsigned M b ofs = Some (Vint i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 16 m) (CV_int n) /\
    Int.zero_ext 16 (Int.repr n) = i.
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hld.
  destruct (mem_load_int_proj_bytes Mint16unsigned M b ofs i ltac:(auto 10) Hld) as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (compcert_loadbytes_endian_sound cc_le cb 2%nat validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [n [Hn Hbits]]].
  exists n. split; [exact Hn |].
  apply int_zero_ext_eq_of_bits; [lia |].
  intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem c99_load_int16signed_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 16 ->
  0 <= ofs -> 8 * ofs + 16 <= om_size m ->
  Mem.load Mint16signed M b ofs = Some (Vint i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 16 m) (CV_int n) /\
    Int.sign_ext 16 (Int.repr n) = i.
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hld.
  destruct (mem_load_int_proj_bytes Mint16signed M b ofs i ltac:(auto 10) Hld) as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (compcert_loadbytes_endian_sound cc_le cb 2%nat validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [n [Hn Hbits]]].
  exists n. split; [exact Hn |].
  apply int_sign_ext_eq_of_bits; [lia |].
  intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem c99_load_int32_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 32 ->
  0 <= ofs -> 8 * ofs + 32 <= om_size m ->
  Mem.load Mint32 M b ofs = Some (Vint i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 32 m) (CV_int n) /\
    Int.repr n = i.
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hld.
  destruct (mem_load_int_proj_bytes Mint32 M b ofs i ltac:(auto 10) Hld) as [bl [Hproj Hdec]].
  unfold decode_val in Hdec. rewrite Hproj in Hdec. inversion Hdec; subst i.
  destruct (compcert_loadbytes_endian_sound cc_le cb 4%nat validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [n [Hn Hbits]]].
  exists n. split; [exact Hn |].
  apply int_repr_eq_of_bits.
  intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

Theorem c99_load_int64_sound : forall cb validity offsets m M b ofs i,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_mem m M b ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) 64 ->
  0 <= ofs -> 8 * ofs + 64 <= om_size m ->
  no_fragments (Mem.getN 8%nat ofs (PMap.get b (Mem.mem_contents M))) ->
  Mem.load Mint64 M b ofs = Some (Vlong i) ->
  exists n,
    gamma_vou_val (om_find cc_le cb validity offsets 64 m) (CV_int n) /\
    Int64.repr n = i.
Proof.
  intros cb validity offsets m M b ofs i Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hnf Hld.
  destruct (mem_load_int64_proj_bytes M b ofs i Hnf Hld) as [bl [Hproj Hdec]].
  subst i.
  destruct (compcert_loadbytes_endian_sound cc_le cb 8%nat validity offsets
              m (PMap.get b (Mem.mem_contents M)) ofs bl
              ltac:(lia) Hwm Hwiv Hwval Hgm Hgo Hva Hofs Hbound Hproj)
    as [_ [n [Hn Hbits]]].
  exists n. split; [exact Hn |].
  apply int64_repr_eq_of_bits.
  intros k Hk. rewrite Hbits by lia. rewrite decode_int_le_cc. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 5: Upstream CompCert 3.18 [Mem.loadbytes] + [Mem.storebytes]      *)
(**            ([memcpy]) -> [om_copy_slice] + [om_paste_slice] (0 axioms)    *)
(** ========================================================================= *)

Theorem compcert_memcpy_endian_sound :
  forall le validity exact src dst offsets c_src c_dst src_ofs dst_ofs n,
    wf_offsetmap src -> wf_offsetmap dst -> wf_ival_in offsets -> wf_validity validity ->
    0 < n ->
    0 <= src_ofs -> 8 * (src_ofs + n) <= om_size src ->
    0 <= dst_ofs -> 8 * (dst_ofs + n) <= om_size dst ->
    gamma_om_contents le src c_src ->
    gamma_om_contents le dst c_dst ->
    gamma_ival_in offsets (8 * dst_ofs) ->
    valid_access validity (8 * dst_ofs) (8 * n) ->
    exists sub dst',
      om_copy_slice (8 * src_ofs) (8 * (src_ofs + n) - 1) src = Value sub /\
      om_paste_slice validity exact sub (8 * n) offsets dst = Value dst' /\
      gamma_om_contents le dst' (Mem.setN (Mem.getN (Z.to_nat n) src_ofs c_src) dst_ofs c_dst).
Proof.
  intros le validity exact src dst offsets c_src c_dst src_ofs dst_ofs n
    Hws Hwd Hwiv Hwval Hn Hso Hsb Hdo Hdb Hgs Hgd Hgo Hva.
  destruct (om_copy_slice_sound le (8 * src_ofs) (8 * (src_ofs + n) - 1) src
              (mem_of_contents le c_src) Hws ltac:(lia) ltac:(lia) ltac:(lia) Hgs)
    as [sub [Hcopy Hgsub]].
  destruct (om_copy_slice_wf (8 * src_ofs) (8 * (src_ofs + n) - 1) src sub Hws Hcopy)
    as [Hwsub Hszsub].
  replace (8 * (src_ofs + n) - 1 <? 8 * src_ofs) with false in Hszsub
    by (symmetry; apply Z.ltb_ge; lia).
  assert (Hsz_eq : om_size sub = 8 * n) by lia.
  destruct (om_paste_slice_sound le validity exact sub (8 * n) offsets dst
              (fun p => mem_of_contents le c_src (p + 8 * src_ofs))
              (mem_of_contents le c_dst) (8 * dst_ofs)
              Hwsub Hwd Hwiv Hwval Hsz_eq Hgsub Hgd Hgo Hva ltac:(lia) ltac:(lia))
    as [dst' [Hpaste Hgdst']].
  exists sub, dst'. repeat split; [exact Hcopy | exact Hpaste |].
  unfold gamma_om_contents.
  eapply gamma_offsetmap_ext; [| exact Hgdst'].
  intros p.
  rewrite mem_of_contents_memcpy by lia.
  unfold mem_write_slice, mem_read_slice.
  destruct ((8 * dst_ofs <=? p) && (p <? 8 * dst_ofs + 8 * n)); [f_equal; lia | reflexivity].
Qed.

Theorem compcert_mem_memcpy_sound :
  forall validity exact src dst offsets M_src M_dst M_dst' b_src b_dst src_ofs dst_ofs n bytes,
    wf_offsetmap src -> wf_offsetmap dst -> wf_ival_in offsets -> wf_validity validity ->
    0 < n ->
    0 <= src_ofs -> 8 * (src_ofs + n) <= om_size src ->
    0 <= dst_ofs -> 8 * (dst_ofs + n) <= om_size dst ->
    gamma_om_mem src M_src b_src ->
    gamma_om_mem dst M_dst b_dst ->
    gamma_ival_in offsets (8 * dst_ofs) ->
    valid_access validity (8 * dst_ofs) (8 * n) ->
    Mem.loadbytes M_src b_src src_ofs n = Some bytes ->
    Mem.storebytes M_dst b_dst dst_ofs bytes = Some M_dst' ->
    exists sub dst',
      om_copy_slice (8 * src_ofs) (8 * (src_ofs + n) - 1) src = Value sub /\
      om_paste_slice validity exact sub (8 * n) offsets dst = Value dst' /\
      gamma_om_mem dst' M_dst' b_dst.
Proof.
  intros validity exact src dst offsets M_src M_dst M_dst' b_src b_dst src_ofs dst_ofs n bytes
    Hws Hwd Hwiv Hwval Hn Hso Hsb Hdo Hdb Hgs Hgd Hgo Hva Hlb Hsb'.
  unfold Mem.loadbytes in Hlb.
  destruct (Mem.range_perm_dec M_src b_src src_ofs (src_ofs + n) Cur Readable); [| discriminate].
  inversion Hlb; subst bytes; clear Hlb.
  pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Hsb') as Hcont.
  destruct (compcert_memcpy_endian_sound cc_le validity exact src dst offsets
              (PMap.get b_src (Mem.mem_contents M_src))
              (PMap.get b_dst (Mem.mem_contents M_dst))
              src_ofs dst_ofs n
              Hws Hwd Hwiv Hwval Hn Hso Hsb Hdo Hdb Hgs Hgd Hgo Hva)
    as [sub [dst' [Hcopy [Hpaste Hgdst']]]].
  exists sub, dst'. repeat split; [exact Hcopy | exact Hpaste |].
  unfold gamma_om_mem. rewrite Hcont, PMap.gss. exact Hgdst'.
Qed.

(** ========================================================================= *)
(** Section 6: Uninitialized ([Undef]) and Escaping ([Fragment]) detection    *)
(**            preserved across [om_find], [memcpy], and [om_join] (0 axioms) *)
(** ========================================================================= *)

Lemma mem_of_contents_undef_cword : forall le n c ofs j,
  0 <= j < Z.of_nat n ->
  ZMap.get (ofs + j) c = Undef ->
  cword_has_uninit (8 * Z.of_nat n) (mem_read_slice (mem_of_contents le c) (8 * ofs)).
Proof.
  intros le n c ofs j Hj Hundef.
  exists (8 * j). split; [lia |].
  unfold mem_read_slice, mem_of_contents; cbv zeta.
  replace (8 * ofs + 8 * j) with ((ofs + j) * 8) by lia.
  rewrite Z.div_mul by lia. rewrite Hundef. reflexivity.
Qed.

Lemma mem_of_contents_fragment_cword : forall le n c ofs j v q idx,
  0 <= j < Z.of_nat n ->
  ZMap.get (ofs + j) c = Fragment v q idx ->
  cword_has_esc (8 * Z.of_nat n) (mem_read_slice (mem_of_contents le c) (8 * ofs)).
Proof.
  intros le n c ofs j v q idx Hj Hfrag.
  exists (8 * j). split; [lia |].
  unfold mem_read_slice, mem_of_contents; cbv zeta.
  replace (8 * ofs + 8 * j) with ((ofs + j) * 8) by lia.
  rewrite Z.div_mul by lia. rewrite Hfrag. reflexivity.
Qed.

Theorem compcert_undef_loadbytes_sound : forall le cb chunk validity offsets m c ofs j,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_contents le m c ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) (size_chunk_bits chunk) ->
  0 <= ofs -> 8 * ofs + size_chunk_bits chunk <= om_size m ->
  0 <= j < size_chunk chunk ->
  ZMap.get (ofs + j) c = Undef ->
  proj_bytes (Mem.getN (size_chunk_nat chunk) ofs c) = None /\
  v_init (vou_flags (om_find le cb validity offsets (size_chunk_bits chunk) m)) = false.
Proof.
  intros le cb chunk validity offsets m c ofs j
    Hwm Hwiv Hwval Hgc Hgo Hva Hofs Hbound Hj Hundef.
  split.
  - apply proj_bytes_None_of_in_undef.
    rewrite <- Hundef. apply getN_in_at. rewrite <- size_chunk_conv. exact Hj.
  - pose proof (om_find_sound le cb validity offsets (size_chunk_bits chunk) m
                  (mem_of_contents le c) (8 * ofs)
                  Hwm Hwiv Hwval Hgc Hgo Hva ltac:(lia) Hbound) as Hfind.
    rewrite size_chunk_bits_nat in Hfind |- *.
    assert (Hhasu : cword_has_uninit (8 * Z.of_nat (size_chunk_nat chunk))
                      (mem_read_slice (mem_of_contents le c) (8 * ofs))).
    { eapply mem_of_contents_undef_cword; [rewrite <- size_chunk_conv; exact Hj | exact Hundef]. }
    destruct cb.
    + eapply gamma_v_conflated_has_uninit_flag; [exact Hfind | exact Hhasu].
    + eapply gamma_v_has_uninit_flag; [exact Hfind | exact Hhasu].
Qed.

Theorem compcert_fragment_loadbytes_sound : forall le cb chunk validity offsets m c ofs j v q idx,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_om_contents le m c ->
  gamma_ival_in offsets (8 * ofs) ->
  valid_access validity (8 * ofs) (size_chunk_bits chunk) ->
  0 <= ofs -> 8 * ofs + size_chunk_bits chunk <= om_size m ->
  0 <= j < size_chunk chunk ->
  ZMap.get (ofs + j) c = Fragment v q idx ->
  proj_bytes (Mem.getN (size_chunk_nat chunk) ofs c) = None /\
  v_esc (vou_flags (om_find le cb validity offsets (size_chunk_bits chunk) m)) = true.
Proof.
  intros le cb chunk validity offsets m c ofs j v q idx
    Hwm Hwiv Hwval Hgc Hgo Hva Hofs Hbound Hj Hfrag.
  split.
  - eapply proj_bytes_None_of_in_fragment.
    rewrite <- Hfrag. apply getN_in_at. rewrite <- size_chunk_conv. exact Hj.
  - pose proof (om_find_sound le cb validity offsets (size_chunk_bits chunk) m
                  (mem_of_contents le c) (8 * ofs)
                  Hwm Hwiv Hwval Hgc Hgo Hva ltac:(lia) Hbound) as Hfind.
    rewrite size_chunk_bits_nat in Hfind |- *.
    assert (Hhase : cword_has_esc (8 * Z.of_nat (size_chunk_nat chunk))
                      (mem_read_slice (mem_of_contents le c) (8 * ofs))).
    { eapply mem_of_contents_fragment_cword; [rewrite <- size_chunk_conv; exact Hj | exact Hfrag]. }
    destruct cb.
    + eapply gamma_v_conflated_has_esc_flag; [exact Hfind | exact Hhase].
    + eapply gamma_v_has_esc_flag; [exact Hfind | exact Hhase].
Qed.

Theorem compcert_undef_preserved_memcpy_sound :
  forall cb chunk validity exact src dst paste_offsets load_offsets
         M_src M_dst M_dst' b_src b_dst src_ofs dst_ofs n bytes load_ofs j,
    wf_offsetmap src -> wf_offsetmap dst ->
    wf_ival_in paste_offsets -> wf_ival_in load_offsets -> wf_validity validity ->
    0 < n ->
    0 <= src_ofs -> 8 * (src_ofs + n) <= om_size src ->
    0 <= dst_ofs -> 8 * (dst_ofs + n) <= om_size dst ->
    gamma_om_mem src M_src b_src ->
    gamma_om_mem dst M_dst b_dst ->
    gamma_ival_in paste_offsets (8 * dst_ofs) ->
    valid_access validity (8 * dst_ofs) (8 * n) ->
    gamma_ival_in load_offsets (8 * load_ofs) ->
    valid_access validity (8 * load_ofs) (size_chunk_bits chunk) ->
    0 <= load_ofs -> 8 * load_ofs + size_chunk_bits chunk <= om_size dst ->
    0 <= j < size_chunk chunk ->
    dst_ofs <= load_ofs + j < dst_ofs + n ->
    ZMap.get (src_ofs + (load_ofs + j - dst_ofs)) (PMap.get b_src (Mem.mem_contents M_src)) = Undef ->
    Mem.loadbytes M_src b_src src_ofs n = Some bytes ->
    Mem.storebytes M_dst b_dst dst_ofs bytes = Some M_dst' ->
    exists sub dst',
      om_copy_slice (8 * src_ofs) (8 * (src_ofs + n) - 1) src = Value sub /\
      om_paste_slice validity exact sub (8 * n) paste_offsets dst = Value dst' /\
      proj_bytes (Mem.getN (size_chunk_nat chunk) load_ofs (PMap.get b_dst (Mem.mem_contents M_dst'))) = None /\
      v_init (vou_flags (om_find cc_le cb validity load_offsets (size_chunk_bits chunk) dst')) = false.
Proof.
  intros cb chunk validity exact src dst paste_offsets load_offsets
    M_src M_dst M_dst' b_src b_dst src_ofs dst_ofs n bytes load_ofs j
    Hws Hwd Hwpo Hwlo Hwval Hn Hso Hsb Hdo Hdb Hgs Hgd Hgp Hvap Hgl Hval Hl Hlb Hj Hin Hundef Hloadb Hstoreb.
  destruct (compcert_mem_memcpy_sound validity exact src dst paste_offsets
              M_src M_dst M_dst' b_src b_dst src_ofs dst_ofs n bytes
              Hws Hwd Hwpo Hwval Hn Hso Hsb Hdo Hdb Hgs Hgd Hgp Hvap Hloadb Hstoreb)
    as [sub [dst' [Hcopy [Hpaste Hgdst']]]].
  destruct (om_copy_slice_wf (8 * src_ofs) (8 * (src_ofs + n) - 1) src sub Hws Hcopy)
    as [Hwsub _].
  destruct (om_paste_slice_wf validity exact sub (8 * n) paste_offsets dst dst' Hwsub Hwd Hpaste)
    as [Hwdst' Hszdst'].
  unfold Mem.loadbytes in Hloadb.
  destruct (Mem.range_perm_dec M_src b_src src_ofs (src_ofs + n) Cur Readable); [| discriminate].
  inversion Hloadb; subst bytes; clear Hloadb.
  pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Hstoreb) as Hcont.
  assert (Hdst_u : ZMap.get (load_ofs + j) (PMap.get b_dst (Mem.mem_contents M_dst')) = Undef).
  { rewrite Hcont, PMap.gss.
    rewrite setN_inside by (rewrite Mem.getN_length; lia).
    rewrite getN_nth by lia.
    replace (src_ofs + Z.of_nat (Z.to_nat (load_ofs + j - dst_ofs)))
      with (src_ofs + (load_ofs + j - dst_ofs)) by lia.
    exact Hundef. }
  destruct (compcert_undef_loadbytes_sound cc_le cb chunk validity load_offsets dst'
              (PMap.get b_dst (Mem.mem_contents M_dst')) load_ofs j
              Hwdst' Hwlo Hwval Hgdst' Hgl Hval Hl ltac:(lia) Hj Hdst_u)
    as [Hproj Hinit].
  exists sub, dst'. repeat split; assumption.
Qed.

Theorem compcert_undef_preserved_join_sound :
  forall cb chunk validity offsets m1 m2 M1 b1 ofs j,
    wf_offsetmap m1 -> wf_offsetmap m2 -> om_size m1 = om_size m2 ->
    wf_ival_in offsets -> wf_validity validity ->
    gamma_om_mem m1 M1 b1 ->
    gamma_ival_in offsets (8 * ofs) ->
    valid_access validity (8 * ofs) (size_chunk_bits chunk) ->
    0 <= ofs -> 8 * ofs + size_chunk_bits chunk <= om_size m1 ->
    0 <= j < size_chunk chunk ->
    ZMap.get (ofs + j) (PMap.get b1 (Mem.mem_contents M1)) = Undef ->
    v_init (vou_flags (om_find cc_le cb validity offsets (size_chunk_bits chunk) (om_join m1 m2))) = false /\
    v_init (vou_flags (om_find cc_le cb validity offsets (size_chunk_bits chunk) (om_join m2 m1))) = false.
Proof.
  intros cb chunk validity offsets m1 m2 M1 b1 ofs j
    Hw1 Hw2 Hsz Hwiv Hwval Hgm1 Hgo Hva Hofs Hbound Hj Hundef.
  pose proof (om_join_wf m1 m2 Hw1 Hw2 Hsz) as Hwj12.
  pose proof (om_join_size m1 m2 Hw1 Hw2 Hsz) as Hsz12.
  pose proof (om_join_sound_l cc_le m1 m2 (mem_of_contents cc_le (PMap.get b1 (Mem.mem_contents M1)))
                Hw1 Hw2 Hsz Hgm1) as Hgj12.
  pose proof (om_join_wf m2 m1 Hw2 Hw1 (eq_sym Hsz)) as Hwj21.
  pose proof (om_join_size m2 m1 Hw2 Hw1 (eq_sym Hsz)) as Hsz21.
  pose proof (om_join_sound_r cc_le m2 m1 (mem_of_contents cc_le (PMap.get b1 (Mem.mem_contents M1)))
                Hw2 Hw1 (eq_sym Hsz) Hgm1) as Hgj21.
  destruct (compcert_undef_loadbytes_sound cc_le cb chunk validity offsets (om_join m1 m2)
              (PMap.get b1 (Mem.mem_contents M1)) ofs j
              Hwj12 Hwiv Hwval Hgj12 Hgo Hva Hofs ltac:(lia) Hj Hundef)
    as [_ Hinit12].
  destruct (compcert_undef_loadbytes_sound cc_le cb chunk validity offsets (om_join m2 m1)
              (PMap.get b1 (Mem.mem_contents M1)) ofs j
              Hwj21 Hwiv Hwval Hgj21 Hgo Hva Hofs ltac:(lia) Hj Hundef)
    as [_ Hinit21].
  split; assumption.
Qed.

(** ========================================================================= *)
(** Section 8: CompCert 3.18 Bridges for Wave 1 Flag-Only & Parametric Core   *)
(** ========================================================================= *)

(** 8.1: CompCert [Undef] and [Fragment] preservation through [VOrUninitFlags]. *)
Theorem compcert_vou_flags_undef_fragment_sound :
  forall (M : Mem.mem) (b : Values.block) (ofs : Z) (f1 f2 : v_flags) (exact : bool),
    (ZMap.get ofs (PMap.get b (Mem.mem_contents M)) = Undef ->
     gamma_flags_bit f1 (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)) (8 * ofs)) ->
     gamma_flags_bit (vou_flags_join f1 f2) (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)) (8 * ofs)) /\
     gamma_flags_bit (vou_flags_widen f1 f2) (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)) (8 * ofs)) /\
     vou_flags_is_initialized (vou_flags_widen f1 f2) = false) /\
    (forall v q n,
     ZMap.get ofs (PMap.get b (Mem.mem_contents M)) = Fragment v q n ->
     let '(f', _) := vou_flags_unspecify_escaping_locals exact true f1 in
     gamma_flags_bit f' (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)) (8 * ofs)) /\
     vou_flags_is_noesc f' = false).
Proof.
  intros M b ofs f1 f2 exact.
  assert (Hdiv : (8 * ofs) / 8 = ofs) by (replace (8 * ofs) with (ofs * 8) by lia; apply Z.div_mul; lia).
  split.
  - intros Hundef Hg1.
    unfold mem_of_contents in *. rewrite Hdiv, Hundef in *. simpl in *.
    rewrite Hg1. repeat split; reflexivity.
  - intros v q n Hfrag.
    unfold mem_of_contents. rewrite Hdiv, Hfrag. simpl.
    unfold vou_flags_unspecify_escaping_locals, vou_flags_is_noesc; simpl.
    split; reflexivity.
Qed.

(** 8.2: Parametric [om_find_slice_fold] soundness directly over upstream CompCert [Mem.mem]. *)
Theorem compcert_param_find_slice_fold_sound :
  forall cb (M : Mem.mem) (b : Values.block) (ofs sz : Z)
         (spans : list (Z * Z * Z * Z * v_or_uninit)),
    0 < sz ->
    spans_wf_and_gamma vou_v_sem_canon cc_le spans (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) ->
    spans_partition_from (8 * ofs) (8 * ofs) (8 * ofs + sz - 1) spans ->
    let res := om_find_slice_fold vou_v_ops cc_le cb (8 * ofs) sz spans in
    wf_vou res /\
    (if cb then gamma_v_conflated cc_le sz res (mem_read_slice (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) (8 * ofs))
     else gamma_v cc_le sz res (mem_read_slice (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) (8 * ofs))).
Proof.
  intros cb M b ofs sz spans Hsz Hwg Hcov.
  destruct (om_find_slice_fold_sound v_or_uninit vou_v_ops vou_v_sem_canon vou_v_sem_canon_laws
              cb cc_le (8 * ofs) sz spans (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)))
              Hsz Hwg Hcov) as [[Hwf _] Hout].
  split; [exact Hwf | exact Hout].
Qed.

(** 8.3: Parametric [om_merge_node_decision] ([MergeJoin]) soundness over upstream CompCert [Mem.mem]. *)
Theorem compcert_param_merge_join_sound :
  forall (M : Mem.mem) (b : Values.block)
         abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out,
    wf_param_span vou_v_sem_canon abs_min abs_max rem1 modu1 v1 ->
    wf_param_span vou_v_sem_canon abs_min abs_max rem2 modu2 v2 ->
    om_merge_node_decision vou_v_ops cc_le MergeJoin (fun _ a b => vou_join a b)
      abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
    wf_param_span vou_v_sem_canon abs_min abs_max r_out m_out v_out /\
    ((gamma_param_span vou_v_sem_canon cc_le abs_min abs_max rem1 modu1 v1
        (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) \/
      gamma_param_span vou_v_sem_canon cc_le abs_min abs_max rem2 modu2 v2
        (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)))) ->
     gamma_param_span vou_v_sem_canon cc_le abs_min abs_max r_out m_out v_out
       (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)))).
Proof.
  intros M b abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out Hw1 Hw2 Heq.
  eapply (om_merge_node_join_sound v_or_uninit vou_v_ops vou_v_sem_canon vou_v_sem_canon_laws
            (fun _ _ _ _ H => H) cc_le); eassumption.
Qed.

(** 8.4: Parametric [om_widen_node_step] soundness over upstream CompCert [Mem.mem]. *)
Theorem compcert_param_widen_node_step_sound :
  forall (M : Mem.mem) (b : Values.block)
         abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out,
    wf_param_span vou_v_sem_canon abs_min abs_max rem1 modu1 v1 ->
    wf_param_span vou_v_sem_canon abs_min abs_max rem2 modu2 v2 ->
    om_widen_node_step vou_v_ops cc_le (fun _ a b => vou_widen a b)
      abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 = (r_out, m_out, v_out) ->
    wf_param_span vou_v_sem_canon abs_min abs_max r_out m_out v_out /\
    ((gamma_param_span vou_v_sem_canon cc_le abs_min abs_max rem1 modu1 v1
        (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) \/
      gamma_param_span vou_v_sem_canon cc_le abs_min abs_max rem2 modu2 v2
        (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)))) ->
     gamma_param_span vou_v_sem_canon cc_le abs_min abs_max r_out m_out v_out
       (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M)))).
Proof.
  intros M b abs_min abs_max rem1 modu1 v1 rem2 modu2 v2 r_out m_out v_out Hw1 Hw2 Heq.
  eapply (om_widen_node_step_sound v_or_uninit vou_v_ops vou_v_sem_canon vou_v_sem_canon_laws
            (fun _ _ _ _ H => H) cc_le (fun _ a b => vou_widen a b)); try eassumption.
  - intros _ [fa sa] [fb sb] [Hwa Hca] [Hwb Hcb].
    split; [apply vou_widen_wf; assumption |].
    unfold vou_widen.
    destruct (vou_is_bottom (mk_vou fa sa)); [exact Hcb |].
    destruct (vou_is_bottom (mk_vou fb sb)); [exact Hca |].
    simpl.
    destruct sa as [| | lo1 hi1 r1 m1 |]; destruct sb as [| | lo2 hi2 r2 m2 |]; simpl;
      try exact I; try exact Hca; try exact Hcb; unfold v_int_widen; apply mk_v_int_canon_part.
  - intros sz va vb cw [Hwa _] [Hwb _] Hsz _ [Hga | Hgb].
    + apply vou_widen_sound_l; assumption.
    + apply vou_widen_sound_r; assumption.
  - intros va vb [Hwa _] [Hwb _]. apply vou_join_incl_l; assumption.
Qed.

(** 8.5: Parametric [om_weak_update_node_step] soundness over upstream CompCert [Mem.storebytes]. *)
Theorem compcert_param_weak_update_storebytes_sound :
  forall (M M' : Mem.mem) (b : Values.block) (bytes : list memval)
         (once : bool) offset abs_max rem byte_ofs v
         node_off node_max r_node m_node v_node no wm new_r new_m new_v,
    let n := Z.of_nat (length bytes) in
    let size := 8 * n in
    0 < n -> offset <= abs_max ->
    offset <= node_off + node_max -> node_off <= abs_max ->
    wf_param_span vou_v_sem_canon node_off (node_off + node_max) r_node m_node v_node ->
    wf_vou_canon v ->
    gamma_param_span vou_v_sem_canon cc_le node_off (node_off + node_max) r_node m_node v_node
      (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) ->
    Mem.storebytes M b byte_ofs bytes = Some M' ->
    gamma_v cc_le size v
      (mem_read_slice (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M'))) (8 * byte_ofs)) ->
    (8 * byte_ofs) mod size = (offset + rem) mod size ->
    (if once then 8 * byte_ofs <= offset /\ abs_max <= 8 * byte_ofs + size - 1
     else offset <= 8 * byte_ofs /\ 8 * byte_ofs + size - 1 <= abs_max) ->
    om_weak_update_node_step vou_v_ops once offset abs_max rem size v node_off node_max r_node m_node v_node =
      (no, wm, new_r, new_m, new_v) ->
    gamma_param_span vou_v_sem_canon cc_le no wm new_r new_m new_v
      (mem_of_contents cc_le (PMap.get b (Mem.mem_contents M'))).
Proof.
  intros M M' b bytes once offset abs_max rem byte_ofs v
    node_off node_max r_node m_node v_node no wm new_r new_m new_v
    n size Hn Hoab Hov1 Hov2 Hwn Hwv Hgn Hstore Hgbytes Hwmod Hwrite Heq.
  pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Hstore) as Hcont.
  set (M_old := mem_of_contents cc_le (PMap.get b (Mem.mem_contents M))) in *.
  set (M_new := mem_of_contents cc_le (PMap.get b (Mem.mem_contents M'))) in *.
  assert (Hext : forall p, no <= p <= wm ->
    mem_write_slice M_old (8 * byte_ofs) size (mem_read_slice M_new (8 * byte_ofs)) p = M_new p).
  { intros p Hp. unfold mem_write_slice, mem_read_slice.
    destruct ((8 * byte_ofs <=? p) && (p <? 8 * byte_ofs + size)) eqn:Hin.
    - f_equal. lia.
    - apply andb_false_iff in Hin.
      unfold M_old, M_new, mem_of_contents.
      rewrite Hcont, PMap.gss.
      f_equal. symmetry. apply Mem.setN_outside.
      destruct Hin as [Hlt | Hge]; [apply Z.leb_gt in Hlt; left | apply Z.ltb_ge in Hge; right].
      + assert (p / 8 < byte_ofs) by (pose proof (Z.div_mod p 8 (ltac:(lia))); pose proof (Z.mod_pos_bound p 8 (ltac:(lia))); lia). lia.
      + assert (byte_ofs + n <= p / 8) by (pose proof (Z.div_mod p 8 (ltac:(lia))); pose proof (Z.mod_pos_bound p 8 (ltac:(lia))); unfold size in Hge; lia).
        unfold n in *; lia. }
  eapply gamma_param_span_ext; [exact Hext |].
  eapply (om_weak_update_node_step_covers_write v_or_uninit vou_v_ops vou_v_sem_canon vou_v_sem_canon_laws
            cc_le once offset abs_max rem size v node_off node_max r_node m_node v_node
            no wm new_r new_m new_v M_old (8 * byte_ofs) (mem_read_slice M_new (8 * byte_ofs)));
    try assumption; unfold size; lia.
Qed.
