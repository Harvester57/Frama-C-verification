(** * BuiltinsCompCertBridge: upstream CompCert 3.18 C99 semantics bridge for [BuiltinsMem_core].

    Anchors the concrete semantics and verified abstract transfer functions of
    [BuiltinsMem_core] directly to upstream [coq-compcert.3.18]
    ([compcert.lib.Integers], [compcert.common.Values],
     [compcert.common.Memdata], [compcert.common.Memory]), reusing
    [OffsetmapVerified.OffsetmapCompCertBridge] and
    [ModelVerified.ModelCompCertBridge] with zero manual CompCert mirrors.

    Stage A (concrete-to-[BuiltinsMemTypes] simulation lemmas):
    - Section 1: [Mem.loadbytes] + [Mem.storebytes] <-> [cs_memcpy_bits]
      (inter-block [memcpy] and intra-block overlapping [memmove], [n = 0] and
      [n > 0], both [le = true] and [le = false]).
    - Section 2: [Mem.storebytes] with repeated [Byte (Byte.repr c)] <->
      [cs_memset_bytes] (proving [c mod 256] semantics for both little-endian
      and big-endian, plus a witness exposing why big-endian MSB extraction is
      unsound).
    - Section 3: [Mem.loadbytes] byte/wide-char scans <-> [mem_char_at] and
      [concrete_scan_spec] for [strlen], [strnlen], [memchr], [strchr], and
      multi-byte [wchar_t] scans (including NUL termination and signed/unsigned
      [char] truncation equivalence).
    - Section 4: [Mem.alloc], zero-fill [calloc], [Mem.free], and [realloc]
      prefix copy <-> [cheap_state] and [gamma_alloc_state], including
      dangling-pointer soundness after [Mem.free].

    Stage B (end-to-end CompCert 3.18 soundness theorems for [BuiltinsMem_core]):
    - Section 5: [Mem.alloc], zero-fill [Mem.storebytes], [Mem.free], and
      [realloc] -> [BuiltinsMalloc.builtin_malloc], [builtin_vla_alloc],
      [builtin_alloca], [builtin_calloc], [builtin_free], [builtin_vla_free],
      and [builtin_realloc] (including dangling-pointer soundness!).
    - Section 6: [Mem.loadbytes] + [Mem.storebytes] ->
      [BuiltinsMemory.builtin_memcpy], [builtin_memmove], and [builtin_memset]
      (both [le = true] and [le = false], [n = 0] and [n > 0], exact and
      imprecise sizes).
    - Section 7: [Mem.loadbytes] byte and wide-char scans ->
      [BuiltinsString.builtin_strlen], [builtin_strnlen], [builtin_memchr],
      [builtin_rawmemchr], [builtin_strchr], [builtin_wcslen],
      [builtin_wcschr], and [builtin_wmemchr].

    Every theorem in this file avoids [Memdata.decode_val] float branches and
    is closed under the global context (zero custom axioms, zero [Stdlib.Reals]
    axioms), except [compcert_dangling_pointer_load_store_none] which uses
    CompCert [Mem.load]/[Mem.store] (pulling in only the 4 standard
    [Stdlib.Reals] axioms). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers Zbits.
From compcert.common Require Import AST Values Memdata Memory.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes ModelCompCertBridge.
From ModelVerified Require MemoryZone LocationsSpec LmapModel.
From BuiltinsMemVerified Require Import BuiltinsMemTypes.
From BuiltinsMemVerified Require BuiltinsMemory BuiltinsString BuiltinsMalloc.

Import ListNotations.
Open Scope Z_scope.
Local Transparent Mem.alloc Mem.loadbytes Mem.load Mem.store Mem.storebytes Mem.free.

(** ========================================================================= *)
(** Section 1: [Mem.loadbytes] + [Mem.storebytes] <-> [cs_memcpy_bits]        *)
(** ========================================================================= *)

Lemma match_cstate_le_storebytes_nil : forall le M M' cs b ofs,
  match_cstate_le le M cs -> 0 < b ->
  Mem.storebytes M (Z.to_pos b) ofs [] = Some M' ->
  match_cstate_le le M' cs.
Proof.
  intros le M M' cs b ofs [Hv Hc] Hb Hst. split.
  - intros b' Hb' Hl. eapply Mem.storebytes_valid_block_1; [exact Hst |].
    apply Hv; assumption.
  - intros b' Hb' p. rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hst).
    simpl Mem.setN.
    destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. rewrite PMap.gss. apply Hc. exact Hb.
    + rewrite PMap.gso by (apply to_pos_neq; assumption). apply Hc. exact Hb'.
Qed.

Lemma cs_memcpy_bits_zero : forall cs bs os bd od,
  cs_memcpy_bits cs bs os bd od 0 = cs.
Proof. intros. reflexivity. Qed.

Lemma cs_memcpy_bits_live : forall cs bs os bd od n_bits b,
  cs_live (cs_memcpy_bits cs bs os bd od n_bits) b = cs_live cs b.
Proof.
  intros cs bs os bd od n_bits b. unfold cs_memcpy_bits.
  destruct (Z.leb n_bits 0); reflexivity.
Qed.

Lemma cs_memcpy_bits_agree_except : forall cs bs os bd od n_bits,
  LmapModel.cs_agree_except cs (cs_memcpy_bits cs bs os bd od n_bits) bd.
Proof.
  intros cs bs os bd od n_bits. unfold cs_memcpy_bits.
  destruct (Z.leb n_bits 0).
  - intros b' _. split; [reflexivity | intros; reflexivity].
  - apply LmapModel.cs_set_mem_agree.
Qed.

(** General [memcpy]/[memmove] concrete simulation theorem: works for both
    inter-block [bs <> bd] and overlapping intra-block [bs = bd], for [n = 0]
    and [n > 0], and for both little-endian ([le = true]) and big-endian
    ([le = false]). *)
Theorem compcert_memcpy_bits_sim :
  forall le env M M' cs bs bd os od n bytes,
    0 <= n ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < bs -> 0 < bd -> cs_live cs bs = true -> cs_live cs bd = true ->
    Mem.loadbytes M (Z.to_pos bs) os n = Some bytes ->
    Mem.storebytes M (Z.to_pos bd) od bytes = Some M' ->
    let cs' := cs_memcpy_bits cs bs (8 * os) bd (8 * od) (8 * n) in
    (forall b, cs_live cs' b = cs_live cs b) /\
    LmapModel.cs_agree_except cs cs' bd /\
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    (0 < n ->
       valid_access (env_validity env bs) (8 * os) (8 * n) /\
       valid_access (env_validity env bd) (8 * od) (8 * n) /\
       bi_read_only (env bd) = false).
Proof.
  intros le env M M' cs bs bd os od n bytes Hn Hm Hme Hbs Hbd Hls Hld Hlb Hsb cs'.
  split; [intro b; apply cs_memcpy_bits_live |].
  split; [apply cs_memcpy_bits_agree_except |].
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hps Hvl].
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Hsb) as Hpd.
  rewrite Hlen, Z2Nat.id in Hpd by lia.
  assert (Hme' : match_env env M' cs').
  { eapply match_env_storebytes; [exact Hme | exact Hsb | intro b; apply cs_memcpy_bits_live]. }
  assert (Hva : 0 < n ->
    valid_access (env_validity env bs) (8 * os) (8 * n) /\
    valid_access (env_validity env bd) (8 * od) (8 * n) /\
    bi_read_only (env bd) = false).
  { intros Hpos. split; [| split].
    - exact (range_perm_valid_access env M cs bs os n Hme Hbs Hls Hpos Hps).
    - exact (range_perm_valid_access env M cs bd od n Hme Hbd Hld Hpos (range_perm_w_r _ _ _ _ Hpd)).
    - destruct (Hme bd Hbd Hld od) as (_ & Hro & _ & _).
      apply Hro. apply Hpd. lia. }
  destruct (Z.eq_dec n 0) as [En | Hnz].
  - subst n. simpl in Hvl. subst bytes.
    unfold cs'. rewrite Z.mul_0_r, cs_memcpy_bits_zero.
    split; [eapply match_cstate_le_storebytes_nil; eassumption |].
    split; [exact Hme' | exact Hva].
  - assert (Hpos : 0 < n) by lia.
    split; [| split; [exact Hme' | exact Hva]].
    unfold cs', cs_memcpy_bits.
    destruct (Z.leb_spec (8 * n) 0); [lia |].
    apply (match_storebytes le M M' cs bd od bytes _ Hm Hbd Hsb).
    intros p. subst bytes. rewrite mem_of_contents_memcpy by lia.
    unfold mem_write_slice, cs_read, mem_read_slice.
    destruct ((8 * od <=? p) && (p <? 8 * od + 8 * n)).
    + apply (proj2 Hm). exact Hbs.
    + apply (proj2 Hm). exact Hbd.
Qed.

(** Intra-block overlapping [memmove] specialization: proves that copied bytes
    in [M'] equal pre-state bytes of [M] and bytes outside [[od, od + n)] are
    untouched, while re-establishing [match_cstate_le] and [match_env] for
    [cs_memcpy_bits]. *)
Theorem compcert_memmove_bits_sim :
  forall le env M M' cs b os od n bytes,
    0 <= n ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) os n = Some bytes ->
    Mem.storebytes M (Z.to_pos b) od bytes = Some M' ->
    let cs' := cs_memcpy_bits cs b (8 * os) b (8 * od) (8 * n) in
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    (forall j, 0 <= j < n ->
       ZMap.get (od + j) (PMap.get (Z.to_pos b) (Mem.mem_contents M')) =
       ZMap.get (os + j) (PMap.get (Z.to_pos b) (Mem.mem_contents M))) /\
    (forall q, (q < od \/ od + n <= q) ->
       ZMap.get q (PMap.get (Z.to_pos b) (Mem.mem_contents M')) =
       ZMap.get q (PMap.get (Z.to_pos b) (Mem.mem_contents M))).
Proof.
  intros le env M M' cs b os od n bytes Hn Hm Hme Hb Hl Hlb Hsb cs'.
  destruct (compcert_memcpy_bits_sim le env M M' cs b b os od n bytes
              Hn Hm Hme Hb Hb Hl Hl Hlb Hsb) as (_ & _ & Hm' & Hme' & _).
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [_ Hvl].
  split; [exact Hm' |]. split; [exact Hme' |].
  rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hsb), PMap.gss.
  rewrite Hvl. split.
  - intros j Hj.
    rewrite setN_inside by (rewrite Mem.getN_length; lia).
    rewrite getN_nth by lia.
    f_equal. lia.
  - intros q Hq.
    rewrite Mem.setN_outside by (rewrite Mem.getN_length; lia).
    reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: [Mem.storebytes] repeated byte <-> [cs_memset_bytes]           *)
(** ========================================================================= *)

(** CompCert byte sequence written by C99 [memset(dst, c, n)]: [n] copies of
    [Byte (Byte.repr c)], i.e., [(unsigned char) c = c mod 256]. *)
Definition repeat_byte (c : Z) (n : nat) : list memval :=
  List.repeat (Byte (Byte.repr c)) n.

Lemma length_repeat_byte : forall c n,
  length (repeat_byte c n) = n.
Proof. intros c n. unfold repeat_byte. apply repeat_length. Qed.

Lemma nth_repeat_byte : forall c n j,
  (j < n)%nat ->
  nth j (repeat_byte c n) Undef = Byte (Byte.repr c).
Proof.
  intros c n j Hj. unfold repeat_byte.
  induction n as [| n' IH] in j, Hj |- *; [lia |].
  destruct j as [| j']; simpl; [reflexivity | apply IH; lia].
Qed.

(** Bit/byte homomorphism for [Mem.setN (repeat_byte c n)] on BOTH
    little-endian ([le = true]) and big-endian ([le = false]). *)
Lemma mem_of_contents_setN_repeat_byte : forall le c n ofs cm p,
  mem_of_contents le (Mem.setN (repeat_byte c n) ofs cm) p =
  mem_memset_bytes le (mem_of_contents le cm) (8 * ofs) c (Z.of_nat n) p.
Proof.
  intros le c n ofs cm p.
  unfold mem_of_contents, mem_memset_bytes; cbv zeta.
  pose proof (Z.div_mod p 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)) as Hmb.
  set (q := p / 8) in *.
  set (r := p mod 8) in *.
  destruct (Z.leb_spec (8 * ofs) p) as [Hlo | Hlo];
  destruct (Z.ltb_spec p (8 * ofs + 8 * Z.of_nat n)) as [Hhi | Hhi]; simpl andb.
  - assert (Hq : ofs <= q < ofs + Z.of_nat n) by lia.
    rewrite setN_inside by (rewrite length_repeat_byte; exact Hq).
    rewrite nth_repeat_byte by lia.
    assert (Hmod : (p - 8 * ofs) mod 8 = r).
    { replace (p - 8 * ofs) with (r + (q - ofs) * 8) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. exact Hmb. }
    rewrite Hmod.
    unfold cbit_of_memval, cword_of_Z, bit_pos.
    rewrite Byte.unsigned_repr_eq. change Byte.modulus with 256.
    destruct le; reflexivity.
  - rewrite Mem.setN_outside by (rewrite length_repeat_byte; lia). reflexivity.
  - rewrite Mem.setN_outside by (rewrite length_repeat_byte; lia). reflexivity.
  - rewrite Mem.setN_outside by (rewrite length_repeat_byte; lia). reflexivity.
Qed.

Lemma cs_memset_bytes_live : forall le cs bd od c n b,
  cs_live (cs_memset_bytes le cs bd od c n) b = cs_live cs b.
Proof.
  intros le cs bd od c n b. unfold cs_memset_bytes.
  destruct (Z.leb n 0); reflexivity.
Qed.

Lemma cs_memset_bytes_agree_except : forall le cs bd od c n,
  LmapModel.cs_agree_except cs (cs_memset_bytes le cs bd od c n) bd.
Proof.
  intros le cs bd od c n. unfold cs_memset_bytes.
  destruct (Z.leb n 0).
  - intros b' _. split; [reflexivity | intros; reflexivity].
  - apply LmapModel.cs_set_mem_agree.
Qed.

(** Concrete simulation of C99 [memset] via CompCert [Mem.storebytes]: holds
    uniformly for both little-endian ([le = true]) and big-endian ([le = false]),
    and for [n = 0] as well as [n > 0]. *)
Theorem compcert_memset_bytes_sim :
  forall le env M M' cs bd od c n,
    0 <= n ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < bd -> cs_live cs bd = true ->
    Mem.storebytes M (Z.to_pos bd) od (repeat_byte c (Z.to_nat n)) = Some M' ->
    let cs' := cs_memset_bytes le cs bd (8 * od) c n in
    (forall b, cs_live cs' b = cs_live cs b) /\
    LmapModel.cs_agree_except cs cs' bd /\
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    (0 < n ->
       valid_access (env_validity env bd) (8 * od) (8 * n) /\
       bi_read_only (env bd) = false) /\
    (forall j, 0 <= j < n ->
       ZMap.get (od + j) (PMap.get (Z.to_pos bd) (Mem.mem_contents M')) = Byte (Byte.repr c) /\
       Byte.unsigned (Byte.repr c) = c mod 256).
Proof.
  intros le env M M' cs bd od c n Hn Hm Hme Hbd Hld Hsb cs'.
  split; [intro b; apply cs_memset_bytes_live |].
  split; [apply cs_memset_bytes_agree_except |].
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Hsb) as Hpd.
  rewrite length_repeat_byte, Z2Nat.id in Hpd by lia.
  assert (Hme' : match_env env M' cs').
  { eapply match_env_storebytes; [exact Hme | exact Hsb | intro b; apply cs_memset_bytes_live]. }
  assert (Hva : 0 < n ->
    valid_access (env_validity env bd) (8 * od) (8 * n) /\
    bi_read_only (env bd) = false).
  { intros Hpos. split.
    - exact (range_perm_valid_access env M cs bd od n Hme Hbd Hld Hpos (range_perm_w_r _ _ _ _ Hpd)).
    - destruct (Hme bd Hbd Hld od) as (_ & Hro & _ & _).
      apply Hro. apply Hpd. lia. }
  assert (Hbytes : forall j, 0 <= j < n ->
    ZMap.get (od + j) (PMap.get (Z.to_pos bd) (Mem.mem_contents M')) = Byte (Byte.repr c) /\
    Byte.unsigned (Byte.repr c) = c mod 256).
  { intros j Hj. split.
    - rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hsb), PMap.gss.
      rewrite setN_inside by (rewrite length_repeat_byte; lia).
      rewrite nth_repeat_byte by lia. reflexivity.
    - rewrite Byte.unsigned_repr_eq. reflexivity. }
  destruct (Z.eq_dec n 0) as [En | Hnz].
  - subst n. simpl in Hsb. unfold cs', cs_memset_bytes. simpl.
    split; [eapply match_cstate_le_storebytes_nil; eassumption |].
    split; [exact Hme' | split; [exact Hva | exact Hbytes]].
  - split; [| split; [exact Hme' | split; [exact Hva | exact Hbytes]]].
    unfold cs', cs_memset_bytes. destruct (Z.leb_spec n 0); [lia |].
    apply (match_storebytes le M M' cs bd od _ _ Hm Hbd Hsb).
    intros p. rewrite mem_of_contents_setN_repeat_byte, Z2Nat.id by lia.
    unfold mem_memset_bytes.
    destruct ((8 * od <=? p) && (p <? 8 * od + 8 * n)); [reflexivity |].
    apply (proj2 Hm). exact Hbd.
Qed.

(** C99 [memset(dst, (int)c, n)] converts the [int] argument [c] to
    [unsigned char] ([c mod 256]), matching [Byte.repr] and [c_wrap_int 8 false]
    for all 32-bit CompCert integers (including negative values and values > 255). *)
Theorem compcert_memset_int_arg_equiv : forall c,
  Byte.repr (Int.unsigned (Int.repr c)) = Byte.repr c /\
  Byte.unsigned (Byte.repr (Int.unsigned (Int.repr c))) = c mod 256 /\
  c_wrap_int 8 false (Int.unsigned (Int.repr c)) = c mod 256.
Proof.
  intros c.
  assert (Hmod : (Int.unsigned (Int.repr c)) mod 256 = c mod 256).
  { rewrite Int.unsigned_repr_eq.
    pose proof (Z.div_mod c Int.modulus ltac:(vm_compute; discriminate)) as Hdm.
    assert (Hm : Int.modulus = 16777216 * 256) by reflexivity.
    replace (c mod Int.modulus) with (c + (- (16777216 * (c / Int.modulus))) * 256) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  repeat split.
  - rewrite <- (Byte.repr_unsigned (Byte.repr (Int.unsigned (Int.repr c)))).
    rewrite <- (Byte.repr_unsigned (Byte.repr c)).
    rewrite !Byte.unsigned_repr_eq. change Byte.modulus with 256. rewrite Hmod. reflexivity.
  - rewrite Byte.unsigned_repr_eq. change Byte.modulus with 256. exact Hmod.
  - unfold c_wrap_int. simpl. exact Hmod.
Qed.

(** Big-endian unsoundness witness: on big-endian ([le = false]), extracting
    bits [0..7] (byte 0, the MSB) from the 32-bit [int] representation of
    [0x42] produces [Byte.repr 0] instead of [Byte.repr 0x42], violating C99
    [(unsigned char) 0x42 = 0x42]. *)
Theorem compcert_memset_big_endian_msb_unsound_witness :
  let c := 66 in
  nth 0%nat (encode_int_le false 4%nat (Int.unsigned (Int.repr c))) Byte.zero = Byte.repr 0 /\
  Byte.repr (Int.unsigned (Int.repr c)) = Byte.repr c /\
  Byte.repr 0 <> Byte.repr c /\
  mem_of_contents false (Mem.setN (repeat_byte c 4%nat) 0 (ZMap.init Undef)) 1 <>
  mem_of_contents false (Mem.setN (repeat_byte 0 4%nat) 0 (ZMap.init Undef)) 1.
Proof.
  cbv zeta. split; [| split; [| split]].
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intro H. apply (f_equal Byte.unsigned) in H. vm_compute in H. discriminate.
  - intro H.
    rewrite !mem_of_contents_setN_repeat_byte in H.
    vm_compute in H. discriminate.
Qed.

(** ========================================================================= *)
(** Section 3: [Mem.loadbytes] scans <-> [mem_char_at] & [concrete_scan_spec] *)
(** ========================================================================= *)

Lemma c_wrap_int_mod_pow2 : forall w signed x,
  0 < w ->
  (c_wrap_int w signed x) mod (2 ^ w) = x mod (2 ^ w).
Proof.
  intros w signed x Hw. unfold c_wrap_int.
  destruct (Z.leb_spec w 0); [lia |].
  assert (Hpow : 0 < 2 ^ w) by (apply Z.pow_pos_nonneg; lia).
  destruct signed.
  - rewrite Zminus_mod, Z.mod_mod by lia.
    rewrite <- Zminus_mod. f_equal. lia.
  - apply Z.mod_mod. lia.
Qed.

Lemma c_wrap_int_testbit : forall w signed x k,
  0 < w -> 0 <= k < w ->
  Z.testbit (c_wrap_int w signed x) k = Z.testbit x k.
Proof.
  intros w signed x k Hw [Hk0 Hkw].
  rewrite <- (Z.mod_pow2_bits_low (c_wrap_int w signed x) w k Hkw).
  rewrite <- (Z.mod_pow2_bits_low x w k Hkw).
  rewrite c_wrap_int_mod_pow2 by exact Hw. reflexivity.
Qed.

Lemma cword_of_Z_c_wrap_int : forall le w signed x,
  0 < w ->
  cword_eq_on w (cword_of_Z le w (c_wrap_int w signed x)) (cword_of_Z le w x).
Proof.
  intros le w signed x Hw k Hk.
  unfold cword_of_Z. f_equal.
  apply c_wrap_int_testbit; [exact Hw | apply bit_pos_range; exact Hk].
Qed.

Lemma byte_unsigned_eq_c_wrap_int : forall bt,
  Byte.unsigned bt = c_wrap_int 8 false (Byte.unsigned bt).
Proof.
  intros bt. symmetry. apply c_wrap_int_id; [lia |].
  pose proof (Byte.unsigned_range bt) as H.
  change Byte.modulus with (2 ^ 8) in H. exact H.
Qed.

Lemma byte_repr_unsigned_c_wrap : forall x,
  Byte.unsigned (Byte.repr x) = c_wrap_int 8 false x.
Proof.
  intros x. rewrite Byte.unsigned_repr_eq. unfold c_wrap_int. reflexivity.
Qed.

Lemma byte_signed_eq_c_wrap_int : forall bt,
  Byte.signed bt = c_wrap_int 8 true (Byte.unsigned bt).
Proof.
  intros bt. unfold Byte.signed, c_wrap_int.
  change (8 <=? 0) with false. cbv iota.
  change (2 ^ (8 - 1)) with 128. change (2 ^ 8) with 256.
  pose proof (Byte.unsigned_range bt) as Hrng.
  change Byte.half_modulus with 128. change Byte.modulus with 256 in *.
  destruct (zlt (Byte.unsigned bt) 128).
  - rewrite Z.mod_small by lia. lia.
  - replace (Byte.unsigned bt + 128) with ((Byte.unsigned bt - 128) + 1 * 256) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma byte_repr_signed_c_wrap : forall x,
  Byte.signed (Byte.repr x) = c_wrap_int 8 true x.
Proof.
  intros x. rewrite byte_signed_eq_c_wrap_int, Byte.unsigned_repr_eq.
  unfold c_wrap_int.
  change (8 <=? 0) with false. cbv iota.
  change (2 ^ (8 - 1)) with 128. change (2 ^ 8) with 256.
  change Byte.modulus with 256.
  rewrite Z.add_mod, Z.mod_mod, <- Z.add_mod by lia. reflexivity.
Qed.

(** Equivalence between CompCert [Byte.repr] equality and [c_wrap_int 8 signed]
    equality, for both signed and unsigned [char]. *)
Theorem byte_repr_eq_iff_c_wrap_int : forall signed x y,
  Byte.repr x = Byte.repr y <-> c_wrap_int 8 signed x = c_wrap_int 8 signed y.
Proof.
  intros signed x y.
  assert (Hu : Byte.repr x = Byte.repr y <-> c_wrap_int 8 false x = c_wrap_int 8 false y).
  { rewrite <- !byte_repr_unsigned_c_wrap. split.
    - intro E. rewrite E. reflexivity.
    - intro E. rewrite <- (Byte.repr_unsigned (Byte.repr x)), <- (Byte.repr_unsigned (Byte.repr y)).
      rewrite E. reflexivity. }
  destruct signed.
  - rewrite Hu. symmetry. apply c_wrap_int_mod_equiv. lia.
  - exact Hu.
Qed.

Theorem compcert_char_signed_unsigned_equiv : forall bt target,
  (Byte.unsigned bt = Byte.unsigned (Byte.repr target) <->
   Byte.signed bt = Byte.signed (Byte.repr target)) /\
  (bt = Byte.repr target <->
   (if true then Byte.signed bt else Byte.unsigned bt) = c_wrap_int 8 true target) /\
  (bt = Byte.repr target <->
   (if false then Byte.signed bt else Byte.unsigned bt) = c_wrap_int 8 false target).
Proof.
  intros bt target.
  rewrite <- (Byte.repr_unsigned bt).
  rewrite !byte_repr_unsigned_c_wrap, !byte_repr_signed_c_wrap.
  repeat split; intro H.
  - apply (proj2 (c_wrap_int_mod_equiv 8 _ _ ltac:(lia))). exact H.
  - apply (proj1 (c_wrap_int_mod_equiv 8 _ _ ltac:(lia))). exact H.
  - apply (proj1 (byte_repr_eq_iff_c_wrap_int true _ _)). exact H.
  - apply (proj2 (byte_repr_eq_iff_c_wrap_int true _ _)). exact H.
  - apply (proj1 (byte_repr_eq_iff_c_wrap_int false _ _)). exact H.
  - apply (proj2 (byte_repr_eq_iff_c_wrap_int false _ _)). exact H.
Qed.

Theorem compcert_int_to_char_trunc_equiv : forall signed c,
  c_wrap_int 8 signed (Int.unsigned (Int.repr c)) = c_wrap_int 8 signed c.
Proof.
  intros signed c.
  destruct (compcert_memset_int_arg_equiv c) as [Hr _].
  apply (proj1 (byte_repr_eq_iff_c_wrap_int signed _ _)). exact Hr.
Qed.

(** Reading a single CompCert [Byte by] at byte offset [ofs] satisfies
    [mem_char_at] for both signed and unsigned 8-bit characters and both
    endiannesses. *)
Lemma compcert_byte_mem_char_at : forall le M cs b ofs signed bt,
  match_cstate_le le M cs -> 0 < b ->
  ZMap.get ofs (PMap.get (Z.to_pos b) (Mem.mem_contents M)) = Byte bt ->
  mem_char_at le (cs_mem cs b) (8 * ofs) 8 signed
    (if signed then Byte.signed bt else Byte.unsigned bt).
Proof.
  intros le M cs b ofs signed bt [_ Hc] Hb Hcell.
  assert (Hval : (if signed then Byte.signed bt else Byte.unsigned bt) =
                 c_wrap_int 8 signed (Byte.unsigned bt)).
  { destruct signed; [apply byte_signed_eq_c_wrap_int | apply byte_unsigned_eq_c_wrap_int]. }
  unfold mem_char_at. split; [lia |]. split.
  - rewrite Hval. apply c_wrap_int_id; [lia |].
    destruct signed;
      [exact (c_wrap_int_bounds 8 true _ ltac:(lia))
      | exact (c_wrap_int_bounds 8 false _ ltac:(lia))].
  - intros k Hk.
    unfold mem_read_slice. rewrite Hc by exact Hb.
    unfold mem_of_contents.
    replace (8 * ofs + k) with (k + ofs * 8) by lia.
    rewrite Z.div_add, Z.div_small, Z.add_0_l by lia.
    rewrite Z.mod_add, Z.mod_small by lia.
    rewrite Hcell. simpl cbit_of_memval.
    rewrite Hval. unfold cword_of_Z. f_equal.
    rewrite c_wrap_int_testbit by (try lia; apply bit_pos_range; exact Hk).
    unfold bit_pos. destruct le; reflexivity.
Qed.

(** Reading an [n_bytes]-byte character ([char] when [n_bytes = 1], [wchar_t]
    when [n_bytes = 2] or [4]) via [Mem.loadbytes] satisfies [mem_char_at]
    and [valid_access] for both endiannesses and signednesses. *)
Theorem compcert_loadbytes_char_at : forall le env M cs b ofs n_bytes signed vl bl,
  (0 < n_bytes)%nat ->
  match_cstate_le le M cs -> match_env env M cs ->
  0 < b -> cs_live cs b = true ->
  Mem.loadbytes M (Z.to_pos b) ofs (Z.of_nat n_bytes) = Some vl ->
  proj_bytes vl = Some bl ->
  valid_access (env_validity env b) (8 * ofs) (8 * Z.of_nat n_bytes) /\
  mem_char_at le (cs_mem cs b) (8 * ofs) (8 * Z.of_nat n_bytes) signed
    (c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl)).
Proof.
  intros le env M cs b ofs n_bytes signed vl bl Hn Hm Hme Hb Hl Hlb Hproj.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hperm Hvl].
  rewrite Nat2Z.id in Hvl. subst vl.
  split.
  - exact (range_perm_valid_access env M cs b ofs (Z.of_nat n_bytes) Hme Hb Hl ltac:(lia) Hperm).
  - unfold mem_char_at. repeat split; [lia | |].
    + apply c_wrap_int_id; [lia |].
      destruct signed;
        [exact (c_wrap_int_bounds (8 * Z.of_nat n_bytes) true _ ltac:(lia))
        | exact (c_wrap_int_bounds (8 * Z.of_nat n_bytes) false _ ltac:(lia))].
    + intros k Hk.
      unfold mem_read_slice. rewrite (proj2 Hm b Hb).
      change (mem_of_contents le (PMap.get (Z.to_pos b) (Mem.mem_contents M)) (8 * ofs + k))
        with (mem_read_slice (mem_of_contents le (PMap.get (Z.to_pos b) (Mem.mem_contents M)))
                (8 * ofs) k).
      rewrite (mem_of_contents_getN_decode_int le n_bytes ofs _ bl Hproj k Hk).
      symmetry. apply cword_of_Z_c_wrap_int; [lia | exact Hk].
Qed.

(** Helper: slicing a byte at offset [ofs + j] from a [Mem.loadbytes] call. *)
Lemma loadbytes_byte_at : forall M blk ofs len vl bl j,
  0 <= j < len ->
  Mem.loadbytes M blk ofs len = Some vl ->
  proj_bytes vl = Some bl ->
  Mem.perm M blk (ofs + j) Cur Readable /\
  ZMap.get (ofs + j) (PMap.get blk (Mem.mem_contents M)) =
    Byte (nth (Z.to_nat j) bl Byte.zero).
Proof.
  intros M blk ofs len vl bl j Hj Hlb Hproj.
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [Hperm Hvl].
  subst vl. split.
  - apply Hperm. lia.
  - replace j with (Z.of_nat (Z.to_nat j)) at 1 by lia.
    rewrite <- (getN_nth (Z.to_nat len) ofs _ (Z.to_nat j)) by lia.
    apply (proj_bytes_nth _ _ (Z.to_nat j) Hproj).
    rewrite Mem.getN_length. lia.
Qed.

(** Byte scan found at index [k] via CompCert [Mem.loadbytes] ->
    [concrete_scan_spec ... (CSO_Found k)]. *)
Theorem compcert_loadbytes_byte_scan_found :
  forall le env M cs b ofs k vl bl signed stop_at_0 target limit_chars,
    0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    (match limit_chars with Some lim => k < lim | None => True end) ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.repr target ->
    (forall j, 0 <= j < k ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr target /\
       (stop_at_0 = true -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero)) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed stop_at_0 target limit_chars (CSO_Found k).
Proof.
  intros le env M cs b ofs k vl bl signed stop_at_0 target limit_chars
    Hk Hm Hme Hb Hl Hlim Hlb Hproj Hhit Hprev.
  unfold concrete_scan_spec.
  split; [lia |]. split; [exact Hk |]. split; [exact Hlim |]. split; [| split].
  - destruct (loadbytes_byte_at M (Z.to_pos b) ofs (k + 1) vl bl k ltac:(lia) Hlb Hproj)
      as [Hperm _].
    destruct (Hme b Hb Hl (ofs + k)) as [Hva _].
    replace (8 * ofs + k * 8) with (8 * (ofs + k)) by lia.
    apply Hva. exact Hperm.
  - destruct (loadbytes_byte_at M (Z.to_pos b) ofs (k + 1) vl bl k ltac:(lia) Hlb Hproj)
      as [_ Hcell].
    rewrite Hhit in Hcell.
    replace (8 * ofs + k * 8) with (8 * (ofs + k)) by lia.
    pose proof (compcert_byte_mem_char_at le M cs b (ofs + k) signed (Byte.repr target) Hm Hb Hcell) as Hch.
    destruct signed; [rewrite byte_repr_signed_c_wrap in Hch | rewrite byte_repr_unsigned_c_wrap in Hch];
      exact Hch.
  - intros j Hj.
    destruct (loadbytes_byte_at M (Z.to_pos b) ofs (k + 1) vl bl j ltac:(lia) Hlb Hproj)
      as [Hperm Hcell].
    destruct (Hprev j Hj) as [Hne_t Hne_0].
    set (bt := nth (Z.to_nat j) bl Byte.zero) in *.
    split.
    + destruct (Hme b Hb Hl (ofs + j)) as [Hva _].
      replace (8 * ofs + j * 8) with (8 * (ofs + j)) by lia.
      apply Hva. exact Hperm.
    + exists (if signed then Byte.signed bt else Byte.unsigned bt). split; [| split].
      * replace (8 * ofs + j * 8) with (8 * (ofs + j)) by lia.
        exact (compcert_byte_mem_char_at le M cs b (ofs + j) signed bt Hm Hb Hcell).
      * intro Heq. apply Hne_t.
        destruct (compcert_char_signed_unsigned_equiv bt target) as (_ & Hs & Hu).
        destruct signed; [apply (proj2 Hs) | apply (proj2 Hu)]; exact Heq.
      * intros Hs0 Heq. apply (Hne_0 Hs0).
        destruct (compcert_char_signed_unsigned_equiv bt 0) as (_ & Hs & Hu).
        change Byte.zero with (Byte.repr 0).
        destruct signed; [apply (proj2 Hs) | apply (proj2 Hu)];
          rewrite Heq; unfold c_wrap_int; simpl; reflexivity.
Qed.

(** Byte scan hitting NUL at index [k] without finding [target] ->
    [concrete_scan_spec ... (CSO_NotFound k)]. *)
Theorem compcert_loadbytes_byte_scan_notfound_nul :
  forall le env M cs b ofs k vl bl signed target limit_chars,
    0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    (match limit_chars with Some lim => k < lim | None => True end) ->
    Byte.repr target <> Byte.zero ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr target /\
       nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed true target limit_chars (CSO_NotFound k).
Proof.
  intros le env M cs b ofs k vl bl signed target limit_chars
    Hk Hm Hme Hb Hl Hlim Htnz Hlb Hproj Hnul Hprev.
  unfold concrete_scan_spec. split; [lia |]. split; [exact Hk |]. split.
  - intros j Hj.
    destruct (loadbytes_byte_at M (Z.to_pos b) ofs (k + 1) vl bl j ltac:(lia) Hlb Hproj)
      as [Hperm Hcell].
    destruct (Hprev j Hj) as [Hne_t Hne_0].
    set (bt := nth (Z.to_nat j) bl Byte.zero) in *.
    split.
    + destruct (Hme b Hb Hl (ofs + j)) as [Hva _].
      replace (8 * ofs + j * 8) with (8 * (ofs + j)) by lia.
      apply Hva. exact Hperm.
    + exists (if signed then Byte.signed bt else Byte.unsigned bt). split; [| split].
      * replace (8 * ofs + j * 8) with (8 * (ofs + j)) by lia.
        exact (compcert_byte_mem_char_at le M cs b (ofs + j) signed bt Hm Hb Hcell).
      * intro Heq. apply Hne_t.
        destruct (compcert_char_signed_unsigned_equiv bt target) as (_ & Hs & Hu).
        destruct signed; [apply (proj2 Hs) | apply (proj2 Hu)]; exact Heq.
      * intros _ Heq. apply Hne_0.
        destruct (compcert_char_signed_unsigned_equiv bt 0) as (_ & Hs & Hu).
        change Byte.zero with (Byte.repr 0).
        destruct signed; [apply (proj2 Hs) | apply (proj2 Hu)];
          rewrite Heq; unfold c_wrap_int; simpl; reflexivity.
  - right. split; [reflexivity |]. split; [exact Hlim |]. split; [| split].
    + destruct (loadbytes_byte_at M (Z.to_pos b) ofs (k + 1) vl bl k ltac:(lia) Hlb Hproj)
        as [Hperm _].
      destruct (Hme b Hb Hl (ofs + k)) as [Hva _].
      replace (8 * ofs + k * 8) with (8 * (ofs + k)) by lia.
      apply Hva. exact Hperm.
    + destruct (loadbytes_byte_at M (Z.to_pos b) ofs (k + 1) vl bl k ltac:(lia) Hlb Hproj)
        as [_ Hcell].
      rewrite Hnul in Hcell.
      replace (8 * ofs + k * 8) with (8 * (ofs + k)) by lia.
      pose proof (compcert_byte_mem_char_at le M cs b (ofs + k) signed Byte.zero Hm Hb Hcell) as Hch.
      destruct signed; exact Hch.
    + intro Heq. apply Htnz.
      change Byte.zero with (Byte.repr 0).
      apply (proj2 (byte_repr_eq_iff_c_wrap_int signed target 0)).
      rewrite Heq. destruct signed; reflexivity.
Qed.

(** Byte scan reaching limit [lim] without match (including [lim = 0] for
    [strnlen(s, 0)] / [memchr(p, c, 0)]) ->
    [concrete_scan_spec ... (CSO_NotFound lim)]. *)
Theorem compcert_loadbytes_byte_scan_notfound_limit :
  forall le env M cs b ofs lim vl bl signed stop_at_0 target,
    0 <= lim ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs lim = Some vl ->
    proj_bytes vl = Some bl ->
    (forall j, 0 <= j < lim ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr target /\
       (stop_at_0 = true -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero)) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed stop_at_0 target (Some lim) (CSO_NotFound lim).
Proof.
  intros le env M cs b ofs lim vl bl signed stop_at_0 target
    Hlim Hm Hme Hb Hl Hlb Hproj Hprev.
  unfold concrete_scan_spec. split; [lia |]. split; [exact Hlim |]. split.
  - intros j Hj.
    destruct (loadbytes_byte_at M (Z.to_pos b) ofs lim vl bl j Hj Hlb Hproj)
      as [Hperm Hcell].
    destruct (Hprev j Hj) as [Hne_t Hne_0].
    set (bt := nth (Z.to_nat j) bl Byte.zero) in *.
    split.
    + destruct (Hme b Hb Hl (ofs + j)) as [Hva _].
      replace (8 * ofs + j * 8) with (8 * (ofs + j)) by lia.
      apply Hva. exact Hperm.
    + exists (if signed then Byte.signed bt else Byte.unsigned bt). split; [| split].
      * replace (8 * ofs + j * 8) with (8 * (ofs + j)) by lia.
        exact (compcert_byte_mem_char_at le M cs b (ofs + j) signed bt Hm Hb Hcell).
      * intro Heq. apply Hne_t.
        destruct (compcert_char_signed_unsigned_equiv bt target) as (_ & Hs & Hu).
        destruct signed; [apply (proj2 Hs) | apply (proj2 Hu)]; exact Heq.
      * intros Hs0 Heq. apply (Hne_0 Hs0).
        destruct (compcert_char_signed_unsigned_equiv bt 0) as (_ & Hs & Hu).
        change Byte.zero with (Byte.repr 0).
        destruct signed; [apply (proj2 Hs) | apply (proj2 Hu)];
          rewrite Heq; unfold c_wrap_int; simpl; reflexivity.
  - left. reflexivity.
Qed.

(** Specialized CompCert scan corollaries for [strlen], [strnlen], [memchr], [strchr]. *)

Corollary compcert_strlen_scan_spec :
  forall le env M cs b ofs k vl bl signed,
    0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed true 0 None (CSO_Found k).
Proof.
  intros le env M cs b ofs k vl bl signed Hk Hm Hme Hb Hl Hlb Hproj Hnul Hnz.
  apply (compcert_loadbytes_byte_scan_found le env M cs b ofs k vl bl signed true 0 None
           Hk Hm Hme Hb Hl I Hlb Hproj Hnul).
  intros j Hj. split; [exact (Hnz j Hj) | intros _; exact (Hnz j Hj)].
Qed.

Corollary compcert_strnlen_scan_spec_found :
  forall le env M cs b ofs k lim vl bl signed,
    0 <= k < lim ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed true 0 (Some lim) (CSO_Found k).
Proof.
  intros le env M cs b ofs k lim vl bl signed [Hk Hlt] Hm Hme Hb Hl Hlb Hproj Hnul Hnz.
  apply (compcert_loadbytes_byte_scan_found le env M cs b ofs k vl bl signed true 0 (Some lim)
           Hk Hm Hme Hb Hl Hlt Hlb Hproj Hnul).
  intros j Hj. split; [exact (Hnz j Hj) | intros _; exact (Hnz j Hj)].
Qed.

Corollary compcert_strnlen_scan_spec_limit :
  forall le env M cs b ofs lim vl bl signed,
    0 <= lim ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs lim = Some vl ->
    proj_bytes vl = Some bl ->
    (forall j, 0 <= j < lim -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed true 0 (Some lim) (CSO_NotFound lim).
Proof.
  intros le env M cs b ofs lim vl bl signed Hlim Hm Hme Hb Hl Hlb Hproj Hnz.
  apply (compcert_loadbytes_byte_scan_notfound_limit le env M cs b ofs lim vl bl signed true 0
           Hlim Hm Hme Hb Hl Hlb Hproj).
  intros j Hj. split; [exact (Hnz j Hj) | intros _; exact (Hnz j Hj)].
Qed.

Corollary compcert_memchr_scan_spec_found :
  forall le env M cs b ofs k lim vl bl signed c,
    0 <= k < lim ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.repr c ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.repr c) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed false c (Some lim) (CSO_Found k).
Proof.
  intros le env M cs b ofs k lim vl bl signed c [Hk Hlt] Hm Hme Hb Hl Hlb Hproj Hhit Hprev.
  apply (compcert_loadbytes_byte_scan_found le env M cs b ofs k vl bl signed false c (Some lim)
           Hk Hm Hme Hb Hl Hlt Hlb Hproj Hhit).
  intros j Hj. split; [exact (Hprev j Hj) | discriminate].
Qed.

Corollary compcert_memchr_scan_spec_notfound :
  forall le env M cs b ofs lim vl bl signed c,
    0 <= lim ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs lim = Some vl ->
    proj_bytes vl = Some bl ->
    (forall j, 0 <= j < lim -> nth (Z.to_nat j) bl Byte.zero <> Byte.repr c) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed false c (Some lim) (CSO_NotFound lim).
Proof.
  intros le env M cs b ofs lim vl bl signed c Hlim Hm Hme Hb Hl Hlb Hproj Hprev.
  apply (compcert_loadbytes_byte_scan_notfound_limit le env M cs b ofs lim vl bl signed false c
           Hlim Hm Hme Hb Hl Hlb Hproj).
  intros j Hj. split; [exact (Hprev j Hj) | discriminate].
Qed.

Corollary compcert_strchr_scan_spec_found :
  forall le env M cs b ofs k vl bl signed c,
    0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.repr c ->
    (forall j, 0 <= j < k ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr c /\
       nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed true c None (CSO_Found k).
Proof.
  intros le env M cs b ofs k vl bl signed c Hk Hm Hme Hb Hl Hlb Hproj Hhit Hprev.
  apply (compcert_loadbytes_byte_scan_found le env M cs b ofs k vl bl signed true c None
           Hk Hm Hme Hb Hl I Hlb Hproj Hhit).
  intros j Hj. destruct (Hprev j Hj) as [H1 H2]. split; [exact H1 | intros _; exact H2].
Qed.

Corollary compcert_strchr_scan_spec_notfound :
  forall le env M cs b ofs k vl bl signed c,
    0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    Byte.repr c <> Byte.zero ->
    Mem.loadbytes M (Z.to_pos b) ofs (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr c /\
       nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) 8 signed true c None (CSO_NotFound k).
Proof.
  intros le env M cs b ofs k vl bl signed c Hk Hm Hme Hb Hl Hnz Hlb Hproj Hnul Hprev.
  exact (compcert_loadbytes_byte_scan_notfound_nul le env M cs b ofs k vl bl signed c None
           Hk Hm Hme Hb Hl I Hnz Hlb Hproj Hnul Hprev).
Qed.

(** General multi-byte character scan ([wchar_t] of [n_bytes] bytes, e.g. 2 or 4)
    from CompCert [Mem.loadbytes] -> [concrete_scan_spec]. *)
Theorem compcert_loadbytes_wchar_scan_found :
  forall le env M cs b ofs n_bytes k signed stop_at_0 target limit_chars,
    (0 < n_bytes)%nat -> 0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    (match limit_chars with Some lim => k < lim | None => True end) ->
    (exists vl bl,
       Mem.loadbytes M (Z.to_pos b) (ofs + k * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
       proj_bytes vl = Some bl /\
       c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl) =
         c_wrap_int (8 * Z.of_nat n_bytes) signed target) ->
    (forall j, 0 <= j < k ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ofs + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl) <>
           c_wrap_int (8 * Z.of_nat n_bytes) signed target /\
         (stop_at_0 = true ->
            c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl) <> 0)) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) (8 * Z.of_nat n_bytes) signed stop_at_0 target limit_chars (CSO_Found k).
Proof.
  intros le env M cs b ofs n_bytes k signed stop_at_0 target limit_chars
    Hn Hk Hm Hme Hb Hl Hlim Hhit Hprev.
  unfold concrete_scan_spec.
  split; [lia |]. split; [exact Hk |]. split; [exact Hlim |]. split; [| split].
  - destruct Hhit as (vl & bl & Hlb & Hproj & _).
    destruct (compcert_loadbytes_char_at le env M cs b (ofs + k * Z.of_nat n_bytes)
                n_bytes signed vl bl Hn Hm Hme Hb Hl Hlb Hproj) as [Hva _].
    replace (8 * ofs + k * (8 * Z.of_nat n_bytes))
      with (8 * (ofs + k * Z.of_nat n_bytes)) by lia.
    exact Hva.
  - destruct Hhit as (vl & bl & Hlb & Hproj & Heq).
    destruct (compcert_loadbytes_char_at le env M cs b (ofs + k * Z.of_nat n_bytes)
                n_bytes signed vl bl Hn Hm Hme Hb Hl Hlb Hproj) as [_ Hch].
    rewrite Heq in Hch.
    replace (8 * ofs + k * (8 * Z.of_nat n_bytes))
      with (8 * (ofs + k * Z.of_nat n_bytes)) by lia.
    exact Hch.
  - intros j Hj.
    destruct (Hprev j Hj) as (vl & bl & Hlb & Hproj & Hne_t & Hne_0).
    destruct (compcert_loadbytes_char_at le env M cs b (ofs + j * Z.of_nat n_bytes)
                n_bytes signed vl bl Hn Hm Hme Hb Hl Hlb Hproj) as [Hva Hch].
    replace (8 * ofs + j * (8 * Z.of_nat n_bytes))
      with (8 * (ofs + j * Z.of_nat n_bytes)) by lia.
    split; [exact Hva |].
    exists (c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl)).
    split; [exact Hch | split; assumption].
Qed.

Theorem compcert_loadbytes_wchar_scan_notfound :
  forall le env M cs b ofs n_bytes k signed stop_at_0 target limit_chars,
    (0 < n_bytes)%nat -> 0 <= k ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    (forall j, 0 <= j < k ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ofs + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl) <>
           c_wrap_int (8 * Z.of_nat n_bytes) signed target /\
         (stop_at_0 = true ->
            c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl) <> 0)) ->
    ((limit_chars = Some k) \/
     (stop_at_0 = true /\
      (match limit_chars with Some lim => k < lim | None => True end) /\
      c_wrap_int (8 * Z.of_nat n_bytes) signed target <> 0 /\
      exists vl bl,
        Mem.loadbytes M (Z.to_pos b) (ofs + k * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
        proj_bytes vl = Some bl /\
        c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl) = 0)) ->
    concrete_scan_spec le (cs_mem cs b) (env_validity env b)
      (8 * ofs) (8 * Z.of_nat n_bytes) signed stop_at_0 target limit_chars (CSO_NotFound k).
Proof.
  intros le env M cs b ofs n_bytes k signed stop_at_0 target limit_chars
    Hn Hk Hm Hme Hb Hl Hprev Hstop.
  unfold concrete_scan_spec. split; [lia |]. split; [exact Hk |]. split.
  - intros j Hj.
    destruct (Hprev j Hj) as (vl & bl & Hlb & Hproj & Hne_t & Hne_0).
    destruct (compcert_loadbytes_char_at le env M cs b (ofs + j * Z.of_nat n_bytes)
                n_bytes signed vl bl Hn Hm Hme Hb Hl Hlb Hproj) as [Hva Hch].
    replace (8 * ofs + j * (8 * Z.of_nat n_bytes))
      with (8 * (ofs + j * Z.of_nat n_bytes)) by lia.
    split; [exact Hva |].
    exists (c_wrap_int (8 * Z.of_nat n_bytes) signed (decode_int_le le bl)).
    split; [exact Hch | split; assumption].
  - destruct Hstop as [Hlim | (Hs0 & Hlim & Htnz & vl & bl & Hlb & Hproj & Hzero)].
    + left. exact Hlim.
    + right.
      destruct (compcert_loadbytes_char_at le env M cs b (ofs + k * Z.of_nat n_bytes)
                  n_bytes signed vl bl Hn Hm Hme Hb Hl Hlb Hproj) as [Hva Hch].
      rewrite Hzero in Hch.
      replace (8 * ofs + k * (8 * Z.of_nat n_bytes))
        with (8 * (ofs + k * Z.of_nat n_bytes)) by lia.
      split; [exact Hs0 | split; [exact Hlim | split; [exact Hva | split; [exact Hch | exact Htnz]]]].
Qed.

(** ========================================================================= *)
(** Section 4: Dynamic heap ([Mem.alloc]/[calloc]/[Mem.free]/[realloc]) <->   *)
(**            [cheap_state], [gamma_alloc_state], and dangling pointers      *)
(** ========================================================================= *)

(** Concrete correspondence between a CompCert [Mem.mem] and a
    [BuiltinsMemTypes.cheap_state]:
    - [match_cstate_le le M (chs_cstate chs)] holds;
    - every dynamically allocated live block [(reg, sz)] has exact CompCert
      [Freeable] permissions on [[0, sz)] and no permissions outside [[0, sz)];
    - every dead block ([cs_live = false]) has zero CompCert permissions at
      every offset (the concrete dangling-pointer invariant). *)
Definition match_cheap_state (le : bool) (M : Mem.mem) (chs : cheap_state) : Prop :=
  match_cstate_le le M (chs_cstate chs) /\
  (forall b reg sz, chs_dyn chs b = Some (reg, sz) ->
     0 < b /\ 0 <= sz /\
     cs_live (chs_cstate chs) b = true /\
     Mem.range_perm M (Z.to_pos b) 0 sz Cur Freeable /\
     (forall q p, Mem.perm M (Z.to_pos b) q Cur p -> 0 <= q < sz)) /\
  (forall b, 0 < b -> cs_live (chs_cstate chs) b = false ->
     forall q p, ~ Mem.perm M (Z.to_pos b) q Cur p).

Definition chs_set_dyn (chs : cheap_state) (b : base_id)
  (entry : option (alloc_region * Z)) : cheap_state :=
  mk_cheap_state (chs_cstate chs)
    (fun b' => if Z.eqb b' b then entry else chs_dyn chs b').

Definition chs_alloc_uninit (le : bool) (chs : cheap_state)
  (b : base_id) (reg : alloc_region) (sz : Z) : cheap_state :=
  mk_cheap_state (cs_alloc le (chs_cstate chs) b)
    (fun b' => if Z.eqb b' b then Some (reg, sz) else chs_dyn chs b').

Definition chs_alloc_zero (le : bool) (chs : cheap_state)
  (b : base_id) (reg : alloc_region) (sz : Z) : cheap_state :=
  mk_cheap_state
    (cs_memset_bytes le (cs_alloc le (chs_cstate chs) b) b 0 0 sz)
    (fun b' => if Z.eqb b' b then Some (reg, sz) else chs_dyn chs b').

Definition chs_free_block (chs : cheap_state) (b : base_id) : cheap_state :=
  mk_cheap_state (cs_set_live (chs_cstate chs) b false)
    (fun b' => if Z.eqb b' b then None else chs_dyn chs b').

Definition chs_realloc_move (le : bool) (chs : cheap_state)
  (b_old b_new : base_id) (reg : alloc_region) (old_sz new_sz : Z) : cheap_state :=
  let chs1 := chs_alloc_uninit le chs b_new reg new_sz in
  let cs2 := cs_memcpy_bits (chs_cstate chs1) b_old 0 b_new 0 (8 * Z.min old_sz new_sz) in
  chs_free_block (mk_cheap_state cs2 (chs_dyn chs1)) b_old.

Definition vou_zero_byte : v_or_uninit := mk_vou (mk_v_flags true false) VZero.

Lemma vou_zero_byte_wf : wf_vou vou_zero_byte.
Proof. exact I. Qed.

Lemma compcert_zero_contents_sound : forall le nbytes,
  0 <= nbytes ->
  gamma_om_contents le (om_create_isotropic (8 * nbytes) vou_zero_byte)
    (Mem.setN (repeat_byte 0 (Z.to_nat nbytes)) 0 (ZMap.init Undef)).
Proof.
  intros le nbytes Hn.
  unfold gamma_om_contents.
  destruct (Z.eq_dec nbytes 0) as [-> | Hnz].
  - unfold om_create_isotropic. simpl. apply om_empty_sound.
  - apply om_create_isotropic_sound; [apply vou_zero_byte_wf | lia |].
    intros p Hp. rewrite mem_of_contents_setN_repeat_byte, Z2Nat.id by lia.
    unfold mem_memset_bytes.
    replace (8 * 0 <=? p) with true by (symmetry; apply Z.leb_le; lia).
    replace (p <? 8 * 0 + 8 * nbytes) with true by (symmetry; apply Z.ltb_lt; lia).
    simpl. unfold cword_of_Z. rewrite Z.mod_0_l, Z.bits_0 by lia. reflexivity.
Qed.

(** [Mem.alloc] -> [chs_alloc_uninit] simulation theorem. *)
Theorem compcert_heap_alloc_sim :
  forall le M M' blk b chs reg sz,
    b = Z.pos blk -> 0 <= sz ->
    match_cheap_state le M chs ->
    Mem.alloc M 0 sz = (M', blk) ->
    let chs' := chs_alloc_uninit le chs b reg sz in
    cs_live (chs_cstate chs) b = false /\
    chs_dyn chs b = None /\
    cs_live (chs_cstate chs') b = true /\
    chs_dyn chs' b = Some (reg, sz) /\
    LmapModel.cs_agree_except (chs_cstate chs) (chs_cstate chs') b /\
    match_cheap_state le M' chs' /\
    gamma_offsetmap le (om_create_isotropic (8 * sz) vou_uninitialized)
      (cs_mem (chs_cstate chs') b).
Proof.
  intros le M M' blk b chs reg sz Hbe Hsz ([Hv Hc] & Hdyn & Hdead_perm) Hal chs'.
  assert (Hb : 0 < b) by (rewrite Hbe; lia).
  assert (Hblk : Z.to_pos b = blk) by (rewrite Hbe; reflexivity).
  assert (Hdead : cs_live (chs_cstate chs) b = false).
  { destruct (cs_live (chs_cstate chs) b) eqn:E; [| reflexivity]. exfalso.
    apply (Mem.fresh_block_alloc _ _ _ _ _ Hal). rewrite <- Hblk. apply Hv; assumption. }
  assert (Hnone : chs_dyn chs b = None).
  { destruct (chs_dyn chs b) as [[r0 s0] |] eqn:E; [| reflexivity].
    destruct (Hdyn b r0 s0 E) as (_ & _ & Hlv & _). rewrite Hdead in Hlv. discriminate. }
  assert (Hagree : LmapModel.cs_agree_except (chs_cstate chs) (chs_cstate chs') b)
    by apply cs_agree_set_live_mem.
  assert (Hlive' : cs_live (chs_cstate chs') b = true)
    by (unfold chs', chs_alloc_uninit, cs_alloc, cs_set_live; simpl; rewrite Z.eqb_refl; reflexivity).
  assert (Hmem' : cs_mem (chs_cstate chs') b = mem_of_contents le (ZMap.init Undef))
    by (unfold chs', chs_alloc_uninit, cs_alloc, cs_set_live, cs_set_mem; simpl; rewrite Z.eqb_refl; reflexivity).
  split; [exact Hdead |].
  split; [exact Hnone |].
  split; [exact Hlive' |].
  split; [unfold chs', chs_alloc_uninit; simpl; rewrite Z.eqb_refl; reflexivity |].
  split; [exact Hagree |].
  split; [| rewrite Hmem'; apply compcert_empty_contents_sound; exact Hsz].
  split; [split | split].
  - intros b' Hb' Hl. destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. rewrite Hblk. eapply Mem.valid_new_block. exact Hal.
    + destruct (Hagree b' E) as [El _]. rewrite El in Hl.
      eapply Mem.valid_block_alloc; [exact Hal |]. apply Hv; assumption.
  - intros b' Hb' p. rewrite (alloc_contents _ _ _ _ _ Hal).
    destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. rewrite Hmem', Hblk, PMap.gss. reflexivity.
    + destruct (Hagree b' E) as [_ Em]. rewrite Em.
      rewrite PMap.gso by (rewrite <- Hblk; apply to_pos_neq; assumption).
      apply Hc. exact Hb'.
  - intros b' reg' sz' Hd. unfold chs', chs_alloc_uninit in Hd; simpl in Hd.
    destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. inversion Hd; subst reg' sz'.
      split; [exact Hb | split; [exact Hsz | split; [exact Hlive' | split]]].
      * rewrite Hblk. intros q Hq. apply (Mem.perm_alloc_2 _ _ _ _ _ Hal). exact Hq.
      * rewrite Hblk. intros q p Hp. apply Mem.perm_alloc_inv with (1 := Hal) in Hp.
        destruct (eq_block blk blk); [exact Hp | contradiction].
    + destruct (Hdyn b' reg' sz' Hd) as (Hb' & Hsz' & Hlv' & Hrp' & Hub').
      destruct (Hagree b' E) as [El _].
      assert (Hneblk : Z.to_pos b' <> blk) by (rewrite <- Hblk; apply to_pos_neq; assumption).
      split; [exact Hb' | split; [exact Hsz' | split; [rewrite El; exact Hlv' | split]]].
      * intros q Hq. eapply Mem.perm_alloc_1; [exact Hal | apply Hrp'; exact Hq].
      * intros q p Hp. apply Mem.perm_alloc_inv with (1 := Hal) in Hp.
        destruct (eq_block (Z.to_pos b') blk); [contradiction | apply (Hub' q p Hp)].
  - intros b' Hb' Hlv' q p Hp. destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. rewrite Hlive' in Hlv'. discriminate.
    + destruct (Hagree b' E) as [El _]. rewrite El in Hlv'.
      assert (Hneblk : Z.to_pos b' <> blk) by (rewrite <- Hblk; apply to_pos_neq; assumption).
      apply Mem.perm_alloc_inv with (1 := Hal) in Hp.
      destruct (eq_block (Z.to_pos b') blk); [contradiction |].
      exact (Hdead_perm b' Hb' Hlv' q p Hp).
Qed.

(** [Mem.alloc] + [Mem.storebytes] zero-fill ([calloc]) -> [chs_alloc_zero]
    simulation theorem (works for both [le = true] and [le = false], and proves
    the zeroing [Mem.storebytes] always succeeds). *)
Theorem compcert_heap_calloc_sim :
  forall le M M1 M' blk b chs reg sz,
    b = Z.pos blk -> 0 <= sz ->
    match_cheap_state le M chs ->
    Mem.alloc M 0 sz = (M1, blk) ->
    Mem.storebytes M1 blk 0 (repeat_byte 0 (Z.to_nat sz)) = Some M' ->
    let chs' := chs_alloc_zero le chs b reg sz in
    cs_live (chs_cstate chs) b = false /\
    chs_dyn chs b = None /\
    cs_live (chs_cstate chs') b = true /\
    chs_dyn chs' b = Some (reg, sz) /\
    LmapModel.cs_agree_except (chs_cstate chs) (chs_cstate chs') b /\
    match_cheap_state le M' chs' /\
    (forall j, 0 <= j < sz ->
       ZMap.get j (PMap.get blk (Mem.mem_contents M')) = Byte Byte.zero) /\
    gamma_offsetmap le (om_create_isotropic (8 * sz) vou_zero_byte)
      (cs_mem (chs_cstate chs') b).
Proof.
  intros le M M1 M' blk b chs reg sz Hbe Hsz Hmc Hal Hsb chs'.
  assert (Hb : 0 < b) by (rewrite Hbe; lia).
  assert (Hblk : Z.to_pos b = blk) by (rewrite Hbe; reflexivity).
  destruct (compcert_heap_alloc_sim le M M1 blk b chs reg sz Hbe Hsz Hmc Hal)
    as (Hdead & Hnone & Hlive1 & Hdyn1 & Hagree1 & ([Hv1 Hc1] & Hdyn_inv1 & Hdead_perm1) & _).
  set (chs1 := chs_alloc_uninit le chs b reg sz) in *.
  assert (Hlive_eq : forall b', cs_live (chs_cstate chs') b' = cs_live (chs_cstate chs1) b')
    by (intro b'; apply cs_memset_bytes_live).
  assert (Hagree : LmapModel.cs_agree_except (chs_cstate chs) (chs_cstate chs') b).
  { intros b' Hne.
    destruct (Hagree1 b' Hne) as [El1 Em1].
    pose proof (cs_memset_bytes_agree_except le (chs_cstate chs1) b 0 0 sz b' Hne) as [El2 Em2].
    change (chs_cstate chs') with (cs_memset_bytes le (chs_cstate chs1) b 0 0 sz).
    split; [rewrite El2; exact El1 | intro p; rewrite Em2; apply Em1]. }
  assert (Hm' : match_cstate_le le M' (chs_cstate chs')).
  { destruct (Z.eq_dec sz 0) as [Esz | Hnz].
    - subst sz. simpl in Hsb. unfold chs', chs_alloc_zero, cs_memset_bytes; simpl.
      eapply match_cstate_le_storebytes_nil; [split; [exact Hv1 | exact Hc1] | exact Hb |].
      rewrite Hblk. exact Hsb.
    - unfold chs', chs_alloc_zero, cs_memset_bytes. destruct (Z.leb_spec sz 0); [lia |].
      apply (match_storebytes le M1 M' (chs_cstate chs1) b 0 (repeat_byte 0 (Z.to_nat sz)) _ (conj Hv1 Hc1) Hb).
      + rewrite Hblk. exact Hsb.
      + intros p. rewrite mem_of_contents_setN_repeat_byte, Z2Nat.id by lia.
        change (8 * 0) with 0. unfold mem_memset_bytes.
        destruct ((0 <=? p) && (p <? 0 + 8 * sz)); [reflexivity |].
        apply Hc1. exact Hb. }
  assert (Hbytes : forall j, 0 <= j < sz ->
    ZMap.get j (PMap.get blk (Mem.mem_contents M')) = Byte Byte.zero).
  { intros j Hj.
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hsb), PMap.gss.
    rewrite setN_inside by (rewrite length_repeat_byte; lia).
    rewrite nth_repeat_byte by lia. reflexivity. }
  split; [exact Hdead |].
  split; [exact Hnone |].
  split; [rewrite Hlive_eq; exact Hlive1 |].
  split; [unfold chs', chs_alloc_zero; simpl; rewrite Z.eqb_refl; reflexivity |].
  split; [exact Hagree |].
  split; [split; [exact Hm' | split] | split; [exact Hbytes |]].
  - intros b' reg' sz' Hd.
    destruct (Hdyn_inv1 b' reg' sz' Hd) as (Hb' & Hsz' & Hlv' & Hrp' & Hub').
    split; [exact Hb' | split; [exact Hsz' | split; [rewrite Hlive_eq; exact Hlv' | split]]].
    + intros q Hq. eapply Mem.perm_storebytes_1; [exact Hsb | apply Hrp'; exact Hq].
    + intros q p Hp. apply (Hub' q p). eapply Mem.perm_storebytes_2; eassumption.
  - intros b' Hb' Hlv' q p Hp.
    rewrite Hlive_eq in Hlv'.
    apply (Hdead_perm1 b' Hb' Hlv' q p).
    eapply Mem.perm_storebytes_2; eassumption.
  - assert (Hext : forall p,
      cs_mem (chs_cstate chs') b p =
      mem_of_contents le (Mem.setN (repeat_byte 0 (Z.to_nat sz)) 0 (ZMap.init Undef)) p).
    { intros p. rewrite (proj2 Hm' b Hb p).
      rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hsb), Hblk, PMap.gss.
      rewrite (alloc_contents _ _ _ _ _ Hal), PMap.gss. reflexivity. }
    eapply gamma_offsetmap_ext; [intro p; symmetry; apply Hext |].
    apply compcert_zero_contents_sound. exact Hsz.
Qed.

(** CompCert [Mem.alloc] always permits zeroing the newly allocated block. *)
Lemma compcert_alloc_storebytes_zero_exists : forall M M1 blk sz,
  0 <= sz -> Mem.alloc M 0 sz = (M1, blk) ->
  exists M', Mem.storebytes M1 blk 0 (repeat_byte 0 (Z.to_nat sz)) = Some M'.
Proof.
  intros M M1 blk sz Hsz Hal.
  assert (Hrp : Mem.range_perm M1 blk 0 (0 + Z.of_nat (length (repeat_byte 0 (Z.to_nat sz)))) Cur Writable).
  { rewrite length_repeat_byte, Z2Nat.id by lia.
    intros q Hq.
    eapply Mem.perm_implies; [apply (Mem.perm_alloc_2 _ _ _ _ _ Hal); lia | constructor]. }
  destruct (Mem.range_perm_storebytes M1 blk 0 (repeat_byte 0 (Z.to_nat sz)) Hrp) as [M' HM'].
  exists M'. exact HM'.
Qed.

(** [Mem.free] -> [chs_free_block] simulation theorem + dangling-pointer
    soundness: freeing a live dynamic block always succeeds in CompCert,
    preserves [match_cheap_state] and [match_env], marks the block dead, and
    strips EVERY permission from the freed block. *)
Theorem compcert_heap_free_sim :
  forall le env M M' chs b reg sz,
    match_cheap_state le M chs ->
    match_env env M (chs_cstate chs) ->
    chs_dyn chs b = Some (reg, sz) ->
    Mem.free M (Z.to_pos b) 0 sz = Some M' ->
    let chs' := chs_free_block chs b in
    0 < b /\ 0 <= sz /\
    cs_live (chs_cstate chs') b = false /\
    chs_dyn chs' b = None /\
    LmapModel.cs_agree_except (chs_cstate chs) (chs_cstate chs') b /\
    match_cheap_state le M' chs' /\
    match_env env M' (chs_cstate chs') /\
    (forall q p, ~ Mem.perm M' (Z.to_pos b) q Cur p).
Proof.
  intros le env M M' chs b reg sz ([Hv Hc] & Hdyn & Hdead_perm) Hme Hdb Hfr chs'.
  destruct (Hdyn b reg sz Hdb) as (Hb & Hsz & Hlv & Hrp & Hub).
  assert (Hagree : LmapModel.cs_agree_except (chs_cstate chs) (chs_cstate chs') b)
    by apply cs_agree_set_live.
  assert (Hdead' : cs_live (chs_cstate chs') b = false)
    by (unfold chs', chs_free_block, cs_set_live; simpl; rewrite Z.eqb_refl; reflexivity).
  assert (Hnoperm : forall q p, ~ Mem.perm M' (Z.to_pos b) q Cur p).
  { intros q p Hp.
    assert (Hp0 : Mem.perm M (Z.to_pos b) q Cur p) by (eapply Mem.perm_free_3; eassumption).
    pose proof (Hub q p Hp0) as Hq.
    exact (Mem.perm_free_2 _ _ _ _ _ Hfr q Cur p Hq Hp). }
  split; [exact Hb |].
  split; [exact Hsz |].
  split; [exact Hdead' |].
  split; [unfold chs', chs_free_block; simpl; rewrite Z.eqb_refl; reflexivity |].
  split; [exact Hagree |].
  split; [split; [split | split] | split; [| exact Hnoperm]].
  - intros b' Hb' Hl. unfold chs', chs_free_block in Hl; simpl in Hl.
    destruct (Z.eqb_spec b' b); [discriminate |].
    eapply Mem.valid_block_free_1; [exact Hfr |]. apply Hv; assumption.
  - intros b' Hb' p. unfold chs', chs_free_block; simpl.
    rewrite (free_contents _ _ _ _ _ Hfr). apply Hc. exact Hb'.
  - intros b' reg' sz' Hd. unfold chs', chs_free_block in Hd; simpl in Hd.
    destruct (Z.eqb_spec b' b) as [E | E]; [discriminate |].
    destruct (Hdyn b' reg' sz' Hd) as (Hb' & Hsz' & Hlv' & Hrp' & Hub').
    assert (Hneblk : Z.to_pos b' <> Z.to_pos b) by (apply to_pos_neq; assumption).
    destruct (Hagree b' E) as [El _].
    split; [exact Hb' | split; [exact Hsz' | split; [rewrite El; exact Hlv' | split]]].
    + intros q Hq. eapply Mem.perm_free_1; [exact Hfr | left; exact Hneblk | apply Hrp'; exact Hq].
    + intros q p Hp. apply (Hub' q p). eapply Mem.perm_free_3; eassumption.
  - intros b' Hb' Hlv' q p Hp.
    destruct (Z.eqb_spec b' b) as [E | E].
    + subst b'. exact (Hnoperm q p Hp).
    + destruct (Hagree b' E) as [El _]. rewrite El in Hlv'.
      apply (Hdead_perm b' Hb' Hlv' q p). eapply Mem.perm_free_3; eassumption.
  - intros b' Hb' Hl q. unfold chs', chs_free_block in Hl; simpl in Hl.
    destruct (Z.eqb_spec b' b) as [E | E]; [discriminate |].
    assert (Hneblk : Z.to_pos b' <> Z.to_pos b) by (apply to_pos_neq; assumption).
    destruct (Hme b' Hb' Hl q) as (A & B & C & D).
    split; [| split; [| split]].
    + intros Hp. apply A. eapply Mem.perm_free_3; eassumption.
    + intros Hp. apply B. eapply Mem.perm_free_3; eassumption.
    + intros Hs. eapply Mem.perm_free_1; [exact Hfr | left; exact Hneblk | apply C; exact Hs].
    + intros Hs. eapply Mem.perm_free_1; [exact Hfr | left; exact Hneblk | apply D; exact Hs].
Qed.

(** Every live dynamic block can be freed in CompCert. *)
Lemma compcert_heap_free_exists : forall le M chs b reg sz,
  match_cheap_state le M chs ->
  chs_dyn chs b = Some (reg, sz) ->
  exists M', Mem.free M (Z.to_pos b) 0 sz = Some M'.
Proof.
  intros le M chs b reg sz (_ & Hdyn & _) Hdb.
  destruct (Hdyn b reg sz Hdb) as (_ & _ & _ & Hrp & _).
  destruct (Mem.range_perm_free M (Z.to_pos b) 0 sz Hrp) as [M' HM'].
  exists M'. exact HM'.
Qed.

(** Dangling-pointer soundness (closed, 0 axioms): once a block [b] is dead in a
    [match_cheap_state] memory [M], it holds zero permissions and EVERY CompCert
    [valid_access], non-empty [loadbytes]/[storebytes], and non-empty
    double-[free] fails. *)
Theorem compcert_dangling_pointer_sound :
  forall le M chs b,
    match_cheap_state le M chs ->
    0 < b -> cs_live (chs_cstate chs) b = false ->
    (forall q p, ~ Mem.perm M (Z.to_pos b) q Cur p) /\
    (forall chunk ofs p, ~ Mem.valid_access M chunk (Z.to_pos b) ofs p) /\
    (forall ofs n, 0 < n -> Mem.loadbytes M (Z.to_pos b) ofs n = None) /\
    (forall ofs bytes, bytes <> [] -> Mem.storebytes M (Z.to_pos b) ofs bytes = None) /\
    (forall lo hi, lo < hi -> Mem.free M (Z.to_pos b) lo hi = None).
Proof.
  intros le M chs b (_ & _ & Hdead) Hb Hlv.
  specialize (Hdead b Hb Hlv).
  split; [exact Hdead |]. split; [| split; [| split]].
  - intros chunk ofs p [Hrp _].
    pose proof (size_chunk_pos chunk).
    exact (Hdead ofs p (Hrp ofs ltac:(lia))).
  - intros ofs n Hn. destruct (Mem.loadbytes M (Z.to_pos b) ofs n) eqn:E; [| reflexivity].
    exfalso. destruct (loadbytes_contents _ _ _ _ _ E) as [Hrp _].
    exact (Hdead ofs Readable (Hrp ofs ltac:(lia))).
  - intros ofs bytes Hne. destruct (Mem.storebytes M (Z.to_pos b) ofs bytes) eqn:E; [| reflexivity].
    exfalso. pose proof (Mem.storebytes_range_perm _ _ _ _ _ E) as Hrp.
    assert (Hpos : 0 < Z.of_nat (length bytes)) by (destruct bytes; [contradiction | simpl; lia]).
    exact (Hdead ofs Writable (Hrp ofs ltac:(lia))).
  - intros lo hi Hlt. destruct (Mem.free M (Z.to_pos b) lo hi) eqn:E; [| reflexivity].
    exfalso. pose proof (Mem.free_range_perm _ _ _ _ _ E) as Hrp.
    exact (Hdead lo Freeable (Hrp lo ltac:(lia))).
Qed.

(** Corollary for [Mem.load] / [Mem.store] on a freed block. (Because [Mem.load]
    and [Mem.store] mention [decode_val]/[encode_val] float branches, this
    corollary alone pulls in the 4 standard [Stdlib.Reals] axioms from CompCert.) *)
Corollary compcert_dangling_pointer_load_store_none :
  forall le M chs b,
    match_cheap_state le M chs ->
    0 < b -> cs_live (chs_cstate chs) b = false ->
    (forall chunk ofs, Mem.load chunk M (Z.to_pos b) ofs = None) /\
    (forall chunk ofs v, Mem.store chunk M (Z.to_pos b) ofs v = None).
Proof.
  intros le M chs b Hmc Hb Hlv.
  destruct (compcert_dangling_pointer_sound le M chs b Hmc Hb Hlv) as (_ & Hva & _).
  split.
  - intros chunk ofs. destruct (Mem.load chunk M (Z.to_pos b) ofs) eqn:E; [| reflexivity].
    exfalso. exact (Hva chunk ofs Readable (Mem.load_valid_access _ _ _ _ _ E)).
  - intros chunk ofs v. destruct (Mem.store chunk M (Z.to_pos b) ofs v) eqn:E; [| reflexivity].
    exfalso. exact (Hva chunk ofs Writable (Mem.store_valid_access_3 _ _ _ _ _ _ E)).
Qed.

(** [realloc] concrete simulation ([Mem.alloc] + prefix [Mem.loadbytes] +
    [Mem.storebytes] + [Mem.free] of old block) -> [chs_realloc_move].
    Handles shrinking ([new_sz < old_sz]), growing ([old_sz < new_sz]),
    same-size, and zero-size ([new_sz = 0] or [old_sz = 0]) uniformly for both
    [le = true] and [le = false]. *)
Theorem compcert_heap_realloc_sim :
  forall le M M1 M2 M' chs b_old blk_new b_new reg old_sz new_sz prefix,
    b_new = Z.pos blk_new -> 0 <= new_sz ->
    match_cheap_state le M chs ->
    chs_dyn chs b_old = Some (reg, old_sz) ->
    Mem.alloc M 0 new_sz = (M1, blk_new) ->
    Mem.loadbytes M1 (Z.to_pos b_old) 0 (Z.min old_sz new_sz) = Some prefix ->
    Mem.storebytes M1 blk_new 0 prefix = Some M2 ->
    Mem.free M2 (Z.to_pos b_old) 0 old_sz = Some M' ->
    let chs' := chs_realloc_move le chs b_old b_new reg old_sz new_sz in
    b_new <> b_old /\
    cs_live (chs_cstate chs') b_old = false /\
    chs_dyn chs' b_old = None /\
    cs_live (chs_cstate chs') b_new = true /\
    chs_dyn chs' b_new = Some (reg, new_sz) /\
    match_cheap_state le M' chs' /\
    (forall j, 0 <= j < Z.min old_sz new_sz ->
       ZMap.get j (PMap.get blk_new (Mem.mem_contents M')) =
       ZMap.get j (PMap.get (Z.to_pos b_old) (Mem.mem_contents M))) /\
    (forall j, old_sz <= j < new_sz ->
       ZMap.get j (PMap.get blk_new (Mem.mem_contents M')) = Undef) /\
    (forall q p, ~ Mem.perm M' (Z.to_pos b_old) q Cur p).
Proof.
  intros le M M1 M2 M' chs b_old blk_new b_new reg old_sz new_sz prefix
    Hbe Hnew Hmc Hdbo Hal Hlb Hsb Hfr chs'.
  assert (Hbn_pos : 0 < b_new) by (rewrite Hbe; lia).
  assert (Hblk_new : Z.to_pos b_new = blk_new) by (rewrite Hbe; reflexivity).
  destruct Hmc as (Hm0 & Hdyn0 & Hdead0).
  destruct (Hdyn0 b_old reg old_sz Hdbo) as (Hbo_pos & Hold_sz & Hlv_old & Hrp_old & Hub_old).
  destruct (compcert_heap_alloc_sim le M M1 blk_new b_new chs reg new_sz Hbe Hnew
              (conj Hm0 (conj Hdyn0 Hdead0)) Hal)
    as (Hdead_new & Hnone_new & Hlv_new1 & Hdyn_new1 & Hagree1 & (Hm1 & Hdyn1 & Hdead1) & _).
  assert (Hne : b_new <> b_old).
  { intro E. rewrite E in Hdead_new. rewrite Hlv_old in Hdead_new. discriminate. }
  assert (Hne_blk : blk_new <> Z.to_pos b_old)
    by (rewrite <- Hblk_new; apply to_pos_neq; assumption).
  set (chs1 := chs_alloc_uninit le chs b_new reg new_sz) in *.
  set (copy_sz := Z.min old_sz new_sz) in *.
  assert (Hcopy_nonneg : 0 <= copy_sz) by (unfold copy_sz; lia).
  set (cs2 := cs_memcpy_bits (chs_cstate chs1) b_old 0 b_new 0 (8 * copy_sz)) in *.
  set (chs2 := mk_cheap_state cs2 (chs_dyn chs1)) in *.
  assert (Hlv_old1 : cs_live (chs_cstate chs1) b_old = true).
  { destruct (Hagree1 b_old (not_eq_sym Hne)) as [El _]. rewrite El. exact Hlv_old. }
  assert (Hlive2_eq : forall b, cs_live cs2 b = cs_live (chs_cstate chs1) b)
    by (intro b; apply cs_memcpy_bits_live).
  assert (Hm2 : match_cstate_le le M2 cs2).
  { destruct (loadbytes_contents _ _ _ _ _ Hlb) as [_ Hvl].
    destruct (Z.eq_dec copy_sz 0) as [Ec0 | Hcnz].
    - unfold cs2. rewrite Ec0 in Hvl |- *. simpl in Hvl. subst prefix.
      rewrite Z.mul_0_r, cs_memcpy_bits_zero.
      eapply match_cstate_le_storebytes_nil; [exact Hm1 | exact Hbn_pos |].
      rewrite Hblk_new. exact Hsb.
    - unfold cs2, cs_memcpy_bits. destruct (Z.leb_spec (8 * copy_sz) 0); [lia |].
      apply (match_storebytes le M1 M2 (chs_cstate chs1) b_new 0 prefix _ Hm1 Hbn_pos).
      + rewrite Hblk_new. exact Hsb.
      + intros p. subst prefix.
        rewrite mem_of_contents_memcpy by lia.
        unfold mem_write_slice, cs_read, mem_read_slice.
        change (8 * 0) with 0.
        destruct ((0 <=? p) && (p <? 0 + 8 * copy_sz)).
        * apply (proj2 Hm1). exact Hbo_pos.
        * apply (proj2 Hm1). exact Hbn_pos. }
  assert (Hmc2 : match_cheap_state le M2 chs2).
  { split; [exact Hm2 | split].
    - intros b' reg' sz' Hd.
      destruct (Hdyn1 b' reg' sz' Hd) as (Hb' & Hsz' & Hlv' & Hrp' & Hub').
      split; [exact Hb' | split; [exact Hsz' | split; [simpl; rewrite Hlive2_eq; exact Hlv' | split]]].
      + intros q Hq. eapply Mem.perm_storebytes_1; [exact Hsb | apply Hrp'; exact Hq].
      + intros q p Hp. apply (Hub' q p). eapply Mem.perm_storebytes_2; eassumption.
    - intros b' Hb' Hlv' q p Hp.
      simpl in Hlv'. rewrite Hlive2_eq in Hlv'.
      apply (Hdead1 b' Hb' Hlv' q p). eapply Mem.perm_storebytes_2; eassumption. }
  assert (Hdbo2 : chs_dyn chs2 b_old = Some (reg, old_sz)).
  { unfold chs2, chs1, chs_alloc_uninit; simpl.
    destruct (Z.eqb_spec b_old b_new); [symmetry in e; contradiction | exact Hdbo]. }
  destruct Hmc2 as ([Hv2 Hc2] & Hdyn2 & Hdead2).
  destruct (Hdyn2 b_old reg old_sz Hdbo2) as (_ & _ & Hlv_old2 & Hrp_old2 & Hub_old2).
  assert (Hnoperm : forall q p, ~ Mem.perm M' (Z.to_pos b_old) q Cur p).
  { intros q p Hp.
    assert (Hp2 : Mem.perm M2 (Z.to_pos b_old) q Cur p) by (eapply Mem.perm_free_3; eassumption).
    exact (Mem.perm_free_2 _ _ _ _ _ Hfr q Cur p (Hub_old2 q p Hp2) Hp). }
  assert (Hagree_fr : LmapModel.cs_agree_except cs2 (chs_cstate chs') b_old)
    by apply cs_agree_set_live.
  assert (Hmc' : match_cheap_state le M' chs').
  { split; [split | split].
    - intros b' Hb' Hl. unfold chs', chs_realloc_move, chs_free_block in Hl; simpl in Hl.
      destruct (Z.eqb_spec b' b_old); [discriminate |].
      eapply Mem.valid_block_free_1; [exact Hfr |]. apply Hv2; assumption.
    - intros b' Hb' p. unfold chs', chs_realloc_move, chs_free_block; simpl.
      rewrite (free_contents _ _ _ _ _ Hfr). apply Hc2. exact Hb'.
    - intros b' reg' sz' Hd. unfold chs', chs_realloc_move, chs_free_block in Hd; simpl in Hd.
      destruct (Z.eqb_spec b' b_old) as [E | E]; [discriminate |].
      destruct (Hdyn2 b' reg' sz' Hd) as (Hb' & Hsz' & Hlv' & Hrp' & Hub').
      assert (Hne' : Z.to_pos b' <> Z.to_pos b_old) by (apply to_pos_neq; assumption).
      destruct (Hagree_fr b' E) as [El _].
      split; [exact Hb' | split; [exact Hsz' | split; [rewrite El; exact Hlv' | split]]].
      + intros q Hq. eapply Mem.perm_free_1; [exact Hfr | left; exact Hne' | apply Hrp'; exact Hq].
      + intros q p Hp. apply (Hub' q p). eapply Mem.perm_free_3; eassumption.
    - intros b' Hb' Hlv' q p Hp.
      destruct (Z.eqb_spec b' b_old) as [E | E].
      + subst b'. exact (Hnoperm q p Hp).
      + destruct (Hagree_fr b' E) as [El _]. rewrite El in Hlv'.
        apply (Hdead2 b' Hb' Hlv' q p). eapply Mem.perm_free_3; eassumption. }
  destruct (loadbytes_contents _ _ _ _ _ Hlb) as [_ Hvl].
  split; [exact Hne |].
  split; [unfold chs', chs_realloc_move, chs_free_block; simpl; rewrite Z.eqb_refl; reflexivity |].
  split; [unfold chs', chs_realloc_move, chs_free_block; simpl; rewrite Z.eqb_refl; reflexivity |].
  split; [unfold chs', chs_realloc_move, chs_free_block; simpl;
          destruct (Z.eqb_spec b_new b_old); [contradiction | rewrite Hlive2_eq; exact Hlv_new1] |].
  split; [unfold chs', chs_realloc_move, chs_free_block; simpl;
          destruct (Z.eqb_spec b_new b_old); [contradiction | exact Hdyn_new1] |].
  split; [exact Hmc' |].
  split; [| split; [| exact Hnoperm]].
  - intros j Hj.
    rewrite (free_contents _ _ _ _ _ Hfr).
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hsb), PMap.gss.
    rewrite Hvl, setN_inside by (rewrite Mem.getN_length; lia).
    rewrite getN_nth by lia.
    rewrite (alloc_contents _ _ _ _ _ Hal).
    rewrite PMap.gso by (intro E; apply Hne_blk; symmetry; exact E).
    f_equal. lia.
  - intros j Hj.
    rewrite (free_contents _ _ _ _ _ Hfr).
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Hsb), PMap.gss.
    rewrite Hvl, Mem.setN_outside by (rewrite Mem.getN_length; lia).
    rewrite (alloc_contents _ _ _ _ _ Hal), PMap.gss, ZMap.gi. reflexivity.
Qed.

(** [gamma_alloc_state] preservation helper for a single-block concrete state
    step that leaves [chs_dyn] unchanged (e.g., [memcpy], [memmove], [memset]):
    whenever [gamma_model] is preserved and [cs_live] is unchanged,
    [gamma_alloc_state] is preserved automatically. *)
Lemma gamma_alloc_state_same_live_dyn : forall le st st' chs cs',
  as_heap st' = as_heap st ->
  gamma_alloc_state le st chs ->
  (forall b, cs_live cs' b = cs_live (chs_cstate chs) b) ->
  gamma_model (heap_model_env (as_heap st')) le (as_model st') cs' ->
  gamma_alloc_state le st' (mk_cheap_state cs' (chs_dyn chs)).
Proof.
  intros le st st' chs cs' Hh (_ & Hdyn & Hnone) Hlv Hgm'.
  split; [exact Hgm' | split].
  - intros b reg sz Hd. destruct (Hdyn b reg sz Hd) as (Hb & Hsz & Hlb & Hmeta).
    rewrite Hh, Hlv. split; [exact Hb | split; [exact Hsz | split; [exact Hlb | exact Hmeta]]].
  - intros b Hn Hfind. rewrite Hh in Hfind. rewrite Hlv.
    exact (Hnone b Hn Hfind).
Qed.

(** ========================================================================= *)
(** Section 5: End-to-end CompCert 3.18 theorems for [BuiltinsMalloc]         *)
(** ========================================================================= *)

Lemma match_cheap_state_ext : forall le M chs1 chs2,
  (forall b, cs_live (chs_cstate chs2) b = cs_live (chs_cstate chs1) b) ->
  (forall b p, 0 < b -> cs_mem (chs_cstate chs2) b p = cs_mem (chs_cstate chs1) b p) ->
  (forall b, chs_dyn chs2 b = chs_dyn chs1 b) ->
  match_cheap_state le M chs1 ->
  match_cheap_state le M chs2.
Proof.
  intros le M chs1 chs2 Hlv Hmem Hdyn ([Hv Hc] & Hd & Hdead).
  split; [split | split].
  - intros b Hb Hl. rewrite Hlv in Hl. apply Hv; assumption.
  - intros b Hb p. rewrite Hmem by exact Hb. apply Hc. exact Hb.
  - intros b reg sz H. rewrite Hdyn in H.
    destruct (Hd b reg sz H) as (H1 & H2 & H3 & H4 & H5).
    rewrite Hlv. split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | exact H5]]]].
  - intros b Hb Hl q p. rewrite Hlv in Hl. apply Hdead; assumption.
Qed.

Lemma match_cheap_state_chs_alloc_uninit : forall le M chs b reg sz,
  match_cheap_state le M (chs_alloc_uninit le chs b reg sz) ->
  match_cheap_state le M (BuiltinsMalloc.chs_alloc chs b reg sz (fun _ => CB_uninit)).
Proof.
  intros le M chs b reg sz Hmc.
  eapply match_cheap_state_ext; [| | | exact Hmc].
  - intros b'. unfold BuiltinsMalloc.chs_alloc, chs_alloc_uninit, cs_alloc, cs_set_live, cs_set_mem; simpl.
    reflexivity.
  - intros b' p _. unfold BuiltinsMalloc.chs_alloc, chs_alloc_uninit, cs_alloc, cs_set_live, cs_set_mem; simpl.
    destruct (Z.eqb b' b); [| reflexivity].
    unfold mem_of_contents. rewrite ZMap.gi. reflexivity.
  - intros b'. reflexivity.
Qed.

Lemma wrap_fallible_alloc_nonzero_base : forall rn b0 st st' o ret b,
  In o (BuiltinsMalloc.wrap_fallible_alloc rn (LocationsSpec.ab_inject b0 ii_zero) st st') ->
  ao_ret o = Some ret ->
  gamma_addr ret b 0 ->
  0 < b ->
  b = b0.
Proof.
  intros rn b0 st st' o ret b Hin Hret Hgb Hb.
  unfold BuiltinsMalloc.wrap_fallible_alloc in Hin.
  destruct (match rn with Some f => f | None => he_alloc_returns_null (as_heap st) end);
    cbn [In] in Hin.
  - destruct Hin as [E | [E | []]]; subst o; cbn [ao_ret] in Hret; inversion Hret; subst ret.
    + exact (proj1 (proj1 (LocationsSpec.ab_inject_iff b0 ii_zero b 0) Hgb)).
    + exact (ltac:(destruct (proj1 (ab_inject_ival_iff ii_zero b 0) Hgb) as [Ez _];
                   unfold base_null, CvalTypes.base_null in Ez; lia)).
  - destruct Hin as [E | []]; subst o; cbn [ao_ret] in Hret; inversion Hret; subst ret.
    exact (proj1 (proj1 (LocationsSpec.ab_inject_iff b0 ii_zero b 0) Hgb)).
Qed.

Lemma choose_base_allocation_fresh_eq : forall mode reg stack_id sizev st b mv st1,
  (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
  BuiltinsMalloc.choose_base_allocation mode reg stack_id sizev st = (b, mv, st1) ->
  b = he_next_base (as_heap st).
Proof.
  intros mode reg stack_id sizev st b mv st1 [-> | ->] Hc;
    unfold BuiltinsMalloc.choose_base_allocation, BuiltinsMalloc.alloc_fresh in Hc;
    destruct (BuiltinsMalloc.extract_size (he_max_byte_size (as_heap st)) sizev) as [smin smax];
    inversion Hc; reflexivity.
Qed.

Lemma malloc_aux_fresh_base_eq : forall mode reg rn stack_id sizev st o ret b,
  (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
  In o (abr_outcomes (BuiltinsMalloc.builtin_malloc_aux mode reg rn stack_id sizev st)) ->
  ao_ret o = Some ret ->
  gamma_addr ret b 0 ->
  0 < b ->
  b = he_next_base (as_heap st).
Proof.
  intros mode reg rn stack_id sizev st o ret b Hmode Hin Hret Hgb Hb.
  unfold BuiltinsMalloc.builtin_malloc_aux in Hin.
  destruct (as_model st); [cbn [abr_outcomes In] in Hin; contradiction | |];
    destruct (BuiltinsMalloc.choose_base_allocation mode reg stack_id sizev st) as [[b0 mv] st1] eqn:Ec;
    cbn [abr_outcomes] in Hin;
    pose proof (choose_base_allocation_fresh_eq mode reg stack_id sizev st b0 mv st1 Hmode Ec) as Eb0;
    subst b0;
    eapply wrap_fallible_alloc_nonzero_base; eassumption.
Qed.

Lemma calloc_fresh_base_eq : forall mode stack_id nmemb sizev st o ret b,
  (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
  In o (abr_outcomes (BuiltinsMalloc.builtin_calloc mode stack_id nmemb sizev st)) ->
  ao_ret o = Some ret ->
  gamma_addr ret b 0 ->
  0 < b ->
  b = he_next_base (as_heap st).
Proof.
  intros mode stack_id nmemb sizev st o ret b Hmode Hin Hret Hgb Hb.
  unfold BuiltinsMalloc.builtin_calloc in Hin.
  destruct (as_model st); [cbn [abr_outcomes In] in Hin; contradiction | |];
    destruct (BuiltinsMalloc.alloc_size_ok (he_max_byte_size (as_heap st))
                (BuiltinsMalloc.ab_mul_nonneg nmemb sizev)); cbn [abr_outcomes] in Hin.
  - destruct (BuiltinsMalloc.choose_base_allocation mode AR_Malloc stack_id _ st) as [[b0 mv] st1] eqn:Ec.
    cbn [abr_outcomes] in Hin.
    pose proof (choose_base_allocation_fresh_eq _ _ _ _ _ _ _ _ Hmode Ec) as Eb0; subst b0.
    eapply wrap_fallible_alloc_nonzero_base; eassumption.
  - cbn [In] in Hin. destruct Hin as [E | []]; subst o; cbn [ao_ret] in Hret; inversion Hret; subst ret.
    unfold ab_singleton_zero in Hgb. apply ab_inject_ival_iff in Hgb. destruct Hgb as [Ez _].
    unfold base_null, CvalTypes.base_null in Ez. lia.
  - destruct (BuiltinsMalloc.choose_base_allocation mode AR_Malloc stack_id _ st) as [[b0 mv] st1] eqn:Ec.
    cbn [abr_outcomes] in Hin.
    pose proof (choose_base_allocation_fresh_eq _ _ _ _ _ _ _ _ Hmode Ec) as Eb0; subst b0.
    eapply wrap_fallible_alloc_nonzero_base; eassumption.
  - destruct (BuiltinsMalloc.choose_base_allocation mode AR_Malloc stack_id _ st) as [[b0 mv] st1] eqn:Ec.
    cbn [abr_outcomes] in Hin.
    pose proof (choose_base_allocation_fresh_eq _ _ _ _ _ _ _ _ Hmode Ec) as Eb0; subst b0.
    eapply wrap_fallible_alloc_nonzero_base; eassumption.
  - cbn [In] in Hin. destruct Hin as [E | []]; subst o; cbn [ao_ret] in Hret; inversion Hret; subst ret.
    unfold ab_singleton_zero in Hgb. apply ab_inject_ival_iff in Hgb. destruct Hgb as [Ez _].
    unfold base_null, CvalTypes.base_null in Ez. lia.
  - destruct (BuiltinsMalloc.choose_base_allocation mode AR_Malloc stack_id _ st) as [[b0 mv] st1] eqn:Ec.
    cbn [abr_outcomes] in Hin.
    pose proof (choose_base_allocation_fresh_eq _ _ _ _ _ _ _ _ Hmode Ec) as Eb0; subst b0.
    eapply wrap_fallible_alloc_nonzero_base; eassumption.
Qed.

Lemma realloc_fresh_base_eq : forall le mode stack_id ptr sizev st o ret b,
  (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
  In o (abr_outcomes (BuiltinsMalloc.builtin_realloc le mode stack_id ptr sizev st)) ->
  ao_ret o = Some ret ->
  gamma_addr ret b 0 ->
  0 < b ->
  b = he_next_base (as_heap st).
Proof.
  intros le mode stack_id ptr sizev st o ret b Hmode Hin Hret Hgb Hb.
  unfold BuiltinsMalloc.builtin_realloc in Hin.
  destruct (as_model st); [cbn [abr_outcomes In] in Hin; contradiction | |];
    destruct (Z.leb (BuiltinsMalloc.rf_card (BuiltinsMalloc.resolve_bases_to_free (as_heap st) ptr)) 0);
    [cbn [abr_outcomes In] in Hin; contradiction | | cbn [abr_outcomes In] in Hin; contradiction |];
    unfold BuiltinsMalloc.realloc_alloc_copy in Hin;
    destruct (BuiltinsMalloc.extract_size (he_max_byte_size (as_heap st)) sizev) as [smin smax];
    destruct (BuiltinsMalloc.choose_base_allocation mode AR_Malloc stack_id sizev st) as [[b0 mv] st1] eqn:Ec;
    cbn [abr_outcomes] in Hin;
    pose proof (choose_base_allocation_fresh_eq _ _ _ _ _ _ _ _ Hmode Ec) as Eb0; subst b0;
    eapply wrap_fallible_alloc_nonzero_base; eassumption.
Qed.

(** End-to-end CompCert 3.18 [Mem.alloc] -> [BuiltinsMalloc.builtin_malloc]
    (also covers [builtin_vla_alloc] and [builtin_alloca] via
    [compcert_builtin_malloc_aux_sound]). *)
Theorem compcert_builtin_malloc_aux_sound :
  forall le mode reg rn stack_id sizev st chs M M' blk sz,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk = he_next_base (as_heap st) ->
    wf_alloc_state st ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    0 <= sz <= he_max_byte_size (as_heap st) ->
    gamma_addr sizev base_null sz ->
    Mem.alloc M 0 sz = (M', blk) ->
    let chs' := BuiltinsMalloc.chs_alloc chs (Z.pos blk) reg sz (fun _ => CB_uninit) in
    match_cheap_state le M' chs' /\
    (exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_malloc_aux mode reg rn stack_id sizev st)) /\
       (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk) 0) /\
       gamma_alloc_state le (ao_state o) chs') /\
    ((match rn with Some f => f | None => he_alloc_returns_null (as_heap st) end) = true ->
     exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_malloc_aux mode reg rn stack_id sizev st)) /\
       (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
       gamma_alloc_state le (ao_state o) chs).
Proof.
  intros le mode reg rn stack_id sizev st chs M M' blk sz
    Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal chs'.
  destruct (compcert_heap_alloc_sim le M M' blk (Z.pos blk) chs reg sz eq_refl (proj1 Hsz) Hmc Hal)
    as (_ & _ & _ & _ & _ & Hmc_uninit & _).
  pose proof (match_cheap_state_chs_alloc_uninit le M' chs (Z.pos blk) reg sz Hmc_uninit) as Hmc'.
  destruct (BuiltinsMalloc.builtin_malloc_aux_sound le mode reg rn stack_id sizev st chs sz
              Hwf Hg Hsz Hgsz) as [(o & b & Hin & [ret [Hret Hgb]] & Hga) Hfail].
  assert (Hbpos : 0 < b).
  { destruct Hga as (_ & Hdyn & _).
    assert (Hfind : chs_dyn (BuiltinsMalloc.chs_alloc chs b reg sz (fun _ => CB_uninit)) b = Some (reg, sz))
      by (unfold BuiltinsMalloc.chs_alloc; simpl; rewrite Z.eqb_refl; reflexivity).
    exact (proj1 (Hdyn b reg sz Hfind)). }
  assert (Eb : b = Z.pos blk).
  { rewrite Hblk. eapply malloc_aux_fresh_base_eq; eassumption. }
  subst b.
  split; [exact Hmc' |].
  split; [exists o; split; [exact Hin | split; [exists ret; split; assumption | exact Hga]] | exact Hfail].
Qed.

Corollary compcert_builtin_malloc_sound :
  forall le mode stack_id sizev st chs M M' blk sz,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk = he_next_base (as_heap st) ->
    wf_alloc_state st ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    0 <= sz <= he_max_byte_size (as_heap st) ->
    gamma_addr sizev base_null sz ->
    Mem.alloc M 0 sz = (M', blk) ->
    let chs' := BuiltinsMalloc.chs_alloc chs (Z.pos blk) AR_Malloc sz (fun _ => CB_uninit) in
    match_cheap_state le M' chs' /\
    (exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_malloc mode stack_id sizev st)) /\
       (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk) 0) /\
       gamma_alloc_state le (ao_state o) chs') /\
    (he_alloc_returns_null (as_heap st) = true ->
     exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_malloc mode stack_id sizev st)) /\
       (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
       gamma_alloc_state le (ao_state o) chs).
Proof.
  intros le mode stack_id sizev st chs M M' blk sz Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal.
  exact (compcert_builtin_malloc_aux_sound le mode AR_Malloc None stack_id sizev st chs M M' blk sz
           Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal).
Qed.

Corollary compcert_builtin_vla_alloc_sound :
  forall le mode stack_id sizev st chs M M' blk sz,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk = he_next_base (as_heap st) ->
    wf_alloc_state st ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    0 <= sz <= he_max_byte_size (as_heap st) ->
    gamma_addr sizev base_null sz ->
    Mem.alloc M 0 sz = (M', blk) ->
    let chs' := BuiltinsMalloc.chs_alloc chs (Z.pos blk) AR_VLA sz (fun _ => CB_uninit) in
    match_cheap_state le M' chs' /\
    exists o,
      In o (abr_outcomes (BuiltinsMalloc.builtin_vla_alloc mode stack_id sizev st)) /\
      (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk) 0) /\
      gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le mode stack_id sizev st chs M M' blk sz Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal.
  destruct (compcert_builtin_malloc_aux_sound le mode AR_VLA (Some false) stack_id sizev st chs M M' blk sz
              Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal) as (H1 & H2 & _).
  split; assumption.
Qed.

Corollary compcert_builtin_alloca_sound :
  forall le mode stack_id sizev st chs M M' blk sz,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk = he_next_base (as_heap st) ->
    wf_alloc_state st ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    0 <= sz <= he_max_byte_size (as_heap st) ->
    gamma_addr sizev base_null sz ->
    Mem.alloc M 0 sz = (M', blk) ->
    let chs' := BuiltinsMalloc.chs_alloc chs (Z.pos blk) AR_Alloca sz (fun _ => CB_uninit) in
    match_cheap_state le M' chs' /\
    exists o,
      In o (abr_outcomes (BuiltinsMalloc.builtin_alloca mode stack_id sizev st)) /\
      (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk) 0) /\
      gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le mode stack_id sizev st chs M M' blk sz Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal.
  destruct (compcert_builtin_malloc_aux_sound le mode AR_Alloca (Some false) stack_id sizev st chs M M' blk sz
              Hmode Hblk Hwf Hg Hmc Hsz Hgsz Hal) as (H1 & H2 & _).
  split; assumption.
Qed.

(** End-to-end CompCert 3.18 [Mem.alloc] + zero-fill [Mem.storebytes] ->
    [BuiltinsMalloc.builtin_calloc]:
    - establishes [match_cheap_state] for the zero-filled CompCert block;
    - establishes [gamma_alloc_state] for the abstract [calloc] outcome;
    - proves every allocated byte [0 <= j < n * s] is [Byte Byte.zero] and
      every allocated bit [0 <= p < 8 * (n * s)] agrees identically between
      the CompCert contents and the concrete [calloc] model. *)
Theorem compcert_builtin_calloc_sound :
  forall le mode stack_id nmemb sizev st chs M M1 M' blk n s,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk = he_next_base (as_heap st) ->
    wf_alloc_state st ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    0 <= n -> 0 <= s -> n * s <= he_max_byte_size (as_heap st) ->
    gamma_addr nmemb base_null n ->
    gamma_addr sizev base_null s ->
    Mem.alloc M 0 (n * s) = (M1, blk) ->
    Mem.storebytes M1 blk 0 (repeat_byte 0 (Z.to_nat (n * s))) = Some M' ->
    let chs_cc := chs_alloc_zero le chs (Z.pos blk) AR_Malloc (n * s) in
    let chs_abs := BuiltinsMalloc.chs_alloc chs (Z.pos blk) AR_Malloc (n * s) (fun _ => CB_bit false) in
    match_cheap_state le M' chs_cc /\
    (forall j, 0 <= j < n * s ->
       ZMap.get j (PMap.get blk (Mem.mem_contents M')) = Byte Byte.zero) /\
    (forall p, 0 <= p < 8 * (n * s) ->
       cs_mem (chs_cstate chs_abs) (Z.pos blk) p =
       mem_of_contents le (PMap.get blk (Mem.mem_contents M')) p) /\
    (forall b' p, b' <> Z.pos blk -> 0 < b' ->
       cs_mem (chs_cstate chs_abs) b' p =
       mem_of_contents le (PMap.get (Z.to_pos b') (Mem.mem_contents M')) p) /\
    exists o,
      In o (abr_outcomes (BuiltinsMalloc.builtin_calloc mode stack_id nmemb sizev st)) /\
      (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk) 0) /\
      gamma_alloc_state le (ao_state o) chs_abs.
Proof.
  intros le mode stack_id nmemb sizev st chs M M1 M' blk n s
    Hmode Hblk Hwf Hg Hmc Hn Hs Hbd Hgn Hgs Hal Hsb chs_cc chs_abs.
  assert (Hns : 0 <= n * s) by nia.
  destruct (compcert_heap_calloc_sim le M M1 M' blk (Z.pos blk) chs AR_Malloc (n * s)
              eq_refl Hns Hmc Hal Hsb)
    as (_ & _ & _ & _ & Hagree & Hmc_cc & Hbytes & _).
  destruct (BuiltinsMalloc.builtin_calloc_sound_ok le mode stack_id nmemb sizev st chs n s
              Hwf Hg Hn Hs Hbd Hgn Hgs) as (o & b & Hin & [ret [Hret Hgb]] & Hga).
  assert (Hbpos : 0 < b).
  { destruct Hga as (_ & Hdyn & _).
    assert (Hfind : chs_dyn (BuiltinsMalloc.chs_alloc chs b AR_Malloc (n * s) (fun _ => CB_bit false)) b
                    = Some (AR_Malloc, n * s))
      by (unfold BuiltinsMalloc.chs_alloc; simpl; rewrite Z.eqb_refl; reflexivity).
    exact (proj1 (Hdyn b AR_Malloc (n * s) Hfind)). }
  assert (Eb : b = Z.pos blk).
  { rewrite Hblk. eapply calloc_fresh_base_eq; eassumption. }
  subst b.
  split; [exact Hmc_cc |].
  split; [exact Hbytes |].
  split.
  - intros p Hp.
    unfold chs_abs, BuiltinsMalloc.chs_alloc; cbn [chs_cstate cs_mem]; rewrite Z.eqb_refl.
    unfold mem_of_contents.
    assert (Hq : 0 <= p / 8 < n * s).
    { pose proof (Z.div_mod p 8 ltac:(lia)).
      pose proof (Z.mod_pos_bound p 8 ltac:(lia)). lia. }
    rewrite (Hbytes (p / 8) Hq). simpl.
    unfold Byte.zero. rewrite Byte.unsigned_repr by (change Byte.max_unsigned with 255; lia).
    rewrite Z.bits_0. reflexivity.
  - split.
    + intros b' p Hne Hb'.
      unfold chs_abs, BuiltinsMalloc.chs_alloc; simpl.
      replace (Z.eqb b' (Z.pos blk)) with false by (symmetry; apply Z.eqb_neq; exact Hne).
      destruct Hmc_cc as [[_ Hc_cc] _].
      rewrite <- (Hc_cc b' Hb' p).
      destruct (Hagree b' Hne) as [_ Em]. symmetry. apply Em.
    + exists o. split; [exact Hin | split; [exists ret; split; assumption | exact Hga]].
Qed.

(** End-to-end CompCert 3.18 overflow soundness for [BuiltinsMalloc.builtin_calloc]
    (directly certifies BMEM-08 / #56: [n * s > SIZE_MAX] raises an alarm and
    returns [NULL] with CompCert memory unchanged). *)
Theorem compcert_builtin_calloc_overflow_sound :
  forall le mode stack_id nmemb sizev st chs M n s,
    wf_alloc_state st ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    0 <= n -> 0 <= s -> he_max_byte_size (as_heap st) < n * s ->
    gamma_addr nmemb base_null n ->
    gamma_addr sizev base_null s ->
    abr_alarm (BuiltinsMalloc.builtin_calloc mode stack_id nmemb sizev st) = true /\
    exists o,
      In o (abr_outcomes (BuiltinsMalloc.builtin_calloc mode stack_id nmemb sizev st)) /\
      (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
      match_cheap_state le M chs /\
      gamma_alloc_state le (ao_state o) chs.
Proof.
  intros le mode stack_id nmemb sizev st chs M n s Hwf Hg Hmc Hn Hs Hovf Hgn Hgs.
  destruct (BuiltinsMalloc.builtin_calloc_sound_overflow le mode stack_id nmemb sizev st chs n s
              Hwf Hg Hn Hs Hovf Hgn Hgs) as [Hal (o & Hin & Hret & Hga)].
  split; [exact Hal |].
  exists o. split; [exact Hin | split; [exact Hret | split; [exact Hmc | exact Hga]]].
Qed.

Lemma chs_free_block_is_chs_free_one : forall chs b,
  BuiltinsMalloc.chs_free_one chs b (chs_free_block chs b).
Proof.
  intros chs b. unfold BuiltinsMalloc.chs_free_one, chs_free_block, cs_set_live; simpl.
  rewrite Z.eqb_refl. split; [reflexivity | split; [reflexivity |]].
  intros b' Hne.
  replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Hne).
  split; [reflexivity | split; [reflexivity |]].
  intros _. apply BuiltinsMalloc.mem_escape_refl.
Qed.

(** End-to-end CompCert 3.18 [Mem.free] -> [BuiltinsMalloc.builtin_free]
    (works for ALL [arg] shapes -- single base, multi-base, weak base,
    [{NULL, b}], and [ABTop] garbled mix -- and includes full dangling-pointer
    soundness on the freed block!). *)
Theorem compcert_builtin_free_dyn_sound :
  forall le arg st chs M M' b reg sz,
    wf_alloc_state st -> wf_addr arg ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    match_env (heap_model_env (as_heap st)) M (chs_cstate chs) ->
    gamma_addr arg b 0 ->
    chs_dyn chs b = Some (reg, sz) ->
    Mem.free M (Z.to_pos b) 0 sz = Some M' ->
    let chs' := chs_free_block chs b in
    match_cheap_state le M' chs' /\
    match_env (heap_model_env (as_heap st)) M' (chs_cstate chs') /\
    (exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_free arg st)) /\
       ao_ret o = None /\
       gamma_alloc_state le (ao_state o) chs') /\
    (forall q p, ~ Mem.perm M' (Z.to_pos b) q Cur p) /\
    (forall chunk ofs p, ~ Mem.valid_access M' chunk (Z.to_pos b) ofs p) /\
    (forall ofs n, 0 < n -> Mem.loadbytes M' (Z.to_pos b) ofs n = None) /\
    (forall ofs bytes, bytes <> [] -> Mem.storebytes M' (Z.to_pos b) ofs bytes = None) /\
    (forall lo hi, lo < hi -> Mem.free M' (Z.to_pos b) lo hi = None).
Proof.
  intros le arg st chs M M' b reg sz Hwf Hwa Hg Hmc Hme Hgb Hdb Hfr chs'.
  destruct (compcert_heap_free_sim le (heap_model_env (as_heap st)) M M' chs b reg sz
              Hmc Hme Hdb Hfr)
    as (Hb & _ & Hdead' & _ & _ & Hmc' & Hme' & _).
  pose proof (BuiltinsMalloc.builtin_free_sound_dyn le arg st chs chs' b reg sz
                Hwf Hwa Hg Hgb Hdb (chs_free_block_is_chs_free_one chs b)) as Hfree.
  destruct (compcert_dangling_pointer_sound le M' chs' b Hmc' Hb Hdead')
    as (D1 & D2 & D3 & D4 & D5).
  split; [exact Hmc' |].
  split; [exact Hme' |].
  split; [exact Hfree |].
  split; [exact D1 | split; [exact D2 | split; [exact D3 | split; [exact D4 | exact D5]]]].
Qed.

(** End-to-end CompCert 3.18 [free(NULL)] -> [BuiltinsMalloc.builtin_free]:
    no-op preserving CompCert memory and [gamma_alloc_state]. *)
Theorem compcert_builtin_free_null_sound :
  forall le arg st chs M,
    wf_alloc_state st -> wf_addr arg ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    gamma_addr arg base_null 0 ->
    exists o,
      In o (abr_outcomes (BuiltinsMalloc.builtin_free arg st)) /\
      ao_ret o = None /\
      match_cheap_state le M chs /\
      gamma_alloc_state le (ao_state o) chs.
Proof.
  intros le arg st chs M Hwf Hwa Hg Hmc Hgn.
  destruct (BuiltinsMalloc.builtin_free_sound_null le arg st chs Hwf Hwa Hg Hgn)
    as (o & Hin & Hret & Hga).
  exists o. split; [exact Hin | split; [exact Hret | split; [exact Hmc | exact Hga]]].
Qed.

(** End-to-end CompCert 3.18 [Mem.free] -> [BuiltinsMalloc.builtin_vla_free]
    (weak-base safe, fixing BMEM-06 / #54, with dangling-pointer soundness). *)
Theorem compcert_builtin_vla_free_sound :
  forall le arg st chs M M' b reg sz,
    wf_alloc_state st -> wf_addr arg ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    match_env (heap_model_env (as_heap st)) M (chs_cstate chs) ->
    gamma_addr arg b 0 ->
    chs_dyn chs b = Some (reg, sz) ->
    Mem.free M (Z.to_pos b) 0 sz = Some M' ->
    let chs' := chs_free_block chs b in
    match_cheap_state le M' chs' /\
    match_env (heap_model_env (as_heap st)) M' (chs_cstate chs') /\
    (exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_vla_free arg st)) /\
       ao_ret o = None /\
       gamma_alloc_state le (ao_state o) chs') /\
    (forall q p, ~ Mem.perm M' (Z.to_pos b) q Cur p).
Proof.
  intros le arg st chs M M' b reg sz Hwf Hwa Hg Hmc Hme Hgb Hdb Hfr chs'.
  destruct (compcert_heap_free_sim le (heap_model_env (as_heap st)) M M' chs b reg sz
              Hmc Hme Hdb Hfr)
    as (_ & _ & _ & _ & _ & Hmc' & Hme' & Hnoperm).
  pose proof (BuiltinsMalloc.builtin_vla_free_sound le arg st chs chs' b reg sz
                Hwf Hwa Hg Hgb Hdb (or_introl (chs_free_block_is_chs_free_one chs b))) as Hfree.
  split; [exact Hmc' | split; [exact Hme' | split; [exact Hfree | exact Hnoperm]]].
Qed.

(** Concrete [realloc] state using [BuiltinsMalloc.mem_realloc_copy] directly
    so [BuiltinsMalloc.chs_realloc] holds without functional extensionality. *)
Definition chs_realloc_concrete (chs : cheap_state) (b_old b_new : base_id)
  (old_sz new_sz : Z) : cheap_state :=
  let cs := chs_cstate chs in
  mk_cheap_state
    (mk_cstate
       (fun b' => if Z.eqb b' b_old then false
                  else if Z.eqb b' b_new then true
                  else cs_live cs b')
       (fun b' => if Z.eqb b' b_new
                  then BuiltinsMalloc.mem_realloc_copy (cs_mem cs b_old) old_sz new_sz
                  else cs_mem cs b'))
    (fun b' => if Z.eqb b' b_old then None
               else if Z.eqb b' b_new then Some (AR_Malloc, new_sz)
               else chs_dyn chs b').

Lemma chs_realloc_concrete_is_chs_realloc : forall chs b_old b_new old_sz new_sz,
  b_new <> b_old ->
  BuiltinsMalloc.chs_realloc chs b_old b_new old_sz new_sz
    (chs_realloc_concrete chs b_old b_new old_sz new_sz).
Proof.
  intros chs b_old b_new old_sz new_sz Hne.
  unfold BuiltinsMalloc.chs_realloc, chs_realloc_concrete; simpl.
  replace (Z.eqb b_new b_old) with false by (symmetry; apply Z.eqb_neq; exact Hne).
  rewrite !Z.eqb_refl.
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [intros _; split; reflexivity |].
  intros b' H1 H2.
  replace (Z.eqb b' b_old) with false by (symmetry; apply Z.eqb_neq; exact H1).
  replace (Z.eqb b' b_new) with false by (symmetry; apply Z.eqb_neq; exact H2).
  split; [reflexivity | split; [reflexivity |]].
  intros _. apply BuiltinsMalloc.mem_escape_refl.
Qed.

Lemma match_cheap_state_realloc_concrete : forall le M chs b_old b_new old_sz new_sz,
  b_new <> b_old -> 0 <= old_sz -> 0 <= new_sz ->
  match_cheap_state le M (chs_realloc_move le chs b_old b_new AR_Malloc old_sz new_sz) ->
  match_cheap_state le M (chs_realloc_concrete chs b_old b_new old_sz new_sz).
Proof.
  intros le M chs b_old b_new old_sz new_sz Hne Hold Hnew Hmc.
  eapply match_cheap_state_ext; [| | | exact Hmc].
  - intros b'. unfold chs_realloc_concrete, chs_realloc_move, chs_free_block, cs_set_live,
                      chs_alloc_uninit, cs_alloc, cs_set_mem; simpl.
    destruct (Z.eqb_spec b' b_old); [reflexivity |].
    rewrite cs_memcpy_bits_live. simpl. reflexivity.
  - intros b' p _. unfold chs_realloc_concrete, chs_realloc_move, chs_free_block, cs_set_live,
                          chs_alloc_uninit, cs_alloc, cs_set_mem, cs_memcpy_bits,
                          BuiltinsMalloc.mem_realloc_copy;
      cbn [chs_cstate cs_mem].
    destruct (Z.leb_spec (8 * Z.min old_sz new_sz) 0) as [Hz | Hpos].
    + assert (Emin : Z.min old_sz new_sz = 0) by lia. rewrite Emin.
      unfold cs_set_live; cbn [chs_cstate cs_mem].
      destruct (Z.eqb_spec b' b_new) as [Eb | Eb]; [| reflexivity].
      destruct (Z.leb_spec 0 p), (Z.ltb_spec p (8 * 0)); try lia; simpl;
        unfold mem_of_contents; rewrite ZMap.gi; reflexivity.
    + unfold cs_write, cs_read, cs_set_mem, cs_set_live, mem_write_slice, mem_read_slice;
        cbn [chs_cstate cs_mem].
      destruct (Z.eqb_spec b' b_new) as [Eb | Eb]; [| reflexivity].
      replace (Z.eqb b_old b_new) with false by (symmetry; apply Z.eqb_neq; congruence).
      rewrite Z.eqb_refl.
      destruct ((0 <=? p) && (p <? 8 * Z.min old_sz new_sz)) eqn:Hr.
      * rewrite andb_true_iff in Hr. destruct Hr as [H1 H2].
        replace (0 + 8 * Z.min old_sz new_sz) with (8 * Z.min old_sz new_sz) by lia.
        rewrite H1, H2. simpl. f_equal. lia.
      * replace (0 + 8 * Z.min old_sz new_sz) with (8 * Z.min old_sz new_sz) by lia.
        rewrite Hr. unfold mem_of_contents. rewrite ZMap.gi. reflexivity.
  - intros b'. unfold chs_realloc_concrete, chs_realloc_move, chs_free_block, chs_alloc_uninit; simpl.
    reflexivity.
Qed.

(** End-to-end CompCert 3.18 [realloc] ([Mem.alloc] + prefix [Mem.loadbytes] +
    [Mem.storebytes] + [Mem.free]) -> [BuiltinsMalloc.builtin_realloc]:
    proves [match_cheap_state], [gamma_alloc_state], prefix preservation,
    grown-suffix [Undef], and full dangling-pointer soundness on the freed old
    block [b_old]. *)
Theorem compcert_builtin_realloc_dyn_sound :
  forall le mode stack_id ptr sizev st chs M M1 M2 M' b_old blk_new old_sz new_sz prefix,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk_new = he_next_base (as_heap st) ->
    wf_alloc_state st -> wf_addr ptr ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    gamma_addr ptr b_old 0 ->
    chs_dyn chs b_old = Some (AR_Malloc, old_sz) ->
    0 <= new_sz <= he_max_byte_size (as_heap st) ->
    gamma_addr sizev base_null new_sz ->
    Mem.alloc M 0 new_sz = (M1, blk_new) ->
    Mem.loadbytes M1 (Z.to_pos b_old) 0 (Z.min old_sz new_sz) = Some prefix ->
    Mem.storebytes M1 blk_new 0 prefix = Some M2 ->
    Mem.free M2 (Z.to_pos b_old) 0 old_sz = Some M' ->
    let chs' := chs_realloc_concrete chs b_old (Z.pos blk_new) old_sz new_sz in
    Z.pos blk_new <> b_old /\
    match_cheap_state le M' chs' /\
    (exists o,
       In o (abr_outcomes (BuiltinsMalloc.builtin_realloc le mode stack_id ptr sizev st)) /\
       (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk_new) 0) /\
       gamma_alloc_state le (ao_state o) chs') /\
    (forall j, 0 <= j < Z.min old_sz new_sz ->
       ZMap.get j (PMap.get blk_new (Mem.mem_contents M')) =
       ZMap.get j (PMap.get (Z.to_pos b_old) (Mem.mem_contents M))) /\
    (forall j, old_sz <= j < new_sz ->
       ZMap.get j (PMap.get blk_new (Mem.mem_contents M')) = Undef) /\
    (forall q p, ~ Mem.perm M' (Z.to_pos b_old) q Cur p) /\
    (forall chunk ofs p, ~ Mem.valid_access M' chunk (Z.to_pos b_old) ofs p).
Proof.
  intros le mode stack_id ptr sizev st chs M M1 M2 M' b_old blk_new old_sz new_sz prefix
    Hmode Hblk Hwf Hwa Hg Hmc Hgb Hdbo Hnew Hgsz Hal Hlb Hsb Hfr chs'.
  assert (Hbo_pos : 0 < b_old /\ 0 <= old_sz).
  { destruct Hmc as (_ & Hdyn & _). destruct (Hdyn b_old AR_Malloc old_sz Hdbo) as (H1 & H2 & _). auto. }
  destruct (compcert_heap_realloc_sim le M M1 M2 M' chs b_old blk_new (Z.pos blk_new)
              AR_Malloc old_sz new_sz prefix eq_refl (proj1 Hnew) Hmc Hdbo Hal Hlb Hsb Hfr)
    as (Hne & _ & _ & _ & _ & Hmc_mv & Hpref & Hgrow & _).
  pose proof (match_cheap_state_realloc_concrete le M' chs b_old (Z.pos blk_new) old_sz new_sz
                Hne (proj2 Hbo_pos) (proj1 Hnew) Hmc_mv) as Hmc'.
  destruct (BuiltinsMalloc.builtin_realloc_sound_dyn le mode stack_id ptr sizev st chs b_old old_sz new_sz
              Hwf Hwa Hg Hgb Hdbo Hnew Hgsz) as (o & b_new & Hin & [ret [Hret Hgb_new]] & Hga_fn).
  assert (Hb_new_pos : 0 < b_new).
  { destruct (Z.eqb_spec b_new b_old) as [Eeq | Hneq].
    - subst b_new. exact (proj1 Hbo_pos).
    - destruct (Hga_fn (chs_realloc_concrete chs b_old b_new old_sz new_sz)
                  (chs_realloc_concrete_is_chs_realloc chs b_old b_new old_sz new_sz Hneq))
        as [_ [Hd _]].
      assert (Hfind : chs_dyn (chs_realloc_concrete chs b_old b_new old_sz new_sz) b_new
                      = Some (AR_Malloc, new_sz)).
      { unfold chs_realloc_concrete; simpl.
        replace (Z.eqb b_new b_old) with false by (symmetry; apply Z.eqb_neq; exact Hneq).
        rewrite Z.eqb_refl. reflexivity. }
      exact (proj1 (Hd b_new AR_Malloc new_sz Hfind)). }
  assert (Eb : b_new = Z.pos blk_new).
  { rewrite Hblk. eapply realloc_fresh_base_eq; eassumption. }
  subst b_new.
  pose proof (Hga_fn chs' (chs_realloc_concrete_is_chs_realloc chs b_old (Z.pos blk_new) old_sz new_sz Hne)) as Hga'.
  assert (Hdead_old : cs_live (chs_cstate chs') b_old = false)
    by (unfold chs', chs_realloc_concrete; simpl; rewrite Z.eqb_refl; reflexivity).
  destruct (compcert_dangling_pointer_sound le M' chs' b_old Hmc' (proj1 Hbo_pos) Hdead_old)
    as (D1 & D2 & _).
  split; [exact Hne |].
  split; [exact Hmc' |].
  split; [exists o; split; [exact Hin | split; [exists ret; split; assumption | exact Hga']] |].
  split; [exact Hpref | split; [exact Hgrow | split; [exact D1 | exact D2]]].
Qed.

(** End-to-end CompCert 3.18 [realloc(NULL, new_sz)] ->
    [BuiltinsMalloc.builtin_realloc]. *)
Theorem compcert_builtin_realloc_null_sound :
  forall le mode stack_id ptr sizev st chs M M' blk_new new_sz,
    (mode = AM_Fresh \/ mode = AM_FreshWeak) ->
    Z.pos blk_new = he_next_base (as_heap st) ->
    wf_alloc_state st -> wf_addr ptr ->
    gamma_alloc_state le st chs ->
    match_cheap_state le M chs ->
    gamma_addr ptr base_null 0 ->
    0 <= new_sz <= he_max_byte_size (as_heap st) ->
    gamma_addr sizev base_null new_sz ->
    Mem.alloc M 0 new_sz = (M', blk_new) ->
    let chs' := BuiltinsMalloc.chs_alloc chs (Z.pos blk_new) AR_Malloc new_sz (fun _ => CB_uninit) in
    match_cheap_state le M' chs' /\
    exists o,
      In o (abr_outcomes (BuiltinsMalloc.builtin_realloc le mode stack_id ptr sizev st)) /\
      (exists ret, ao_ret o = Some ret /\ gamma_addr ret (Z.pos blk_new) 0) /\
      gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le mode stack_id ptr sizev st chs M M' blk_new new_sz
    Hmode Hblk Hwf Hwa Hg Hmc Hgn Hnew Hgsz Hal chs'.
  destruct (compcert_heap_alloc_sim le M M' blk_new (Z.pos blk_new) chs AR_Malloc new_sz
              eq_refl (proj1 Hnew) Hmc Hal)
    as (_ & _ & _ & _ & _ & Hmc_uninit & _).
  pose proof (match_cheap_state_chs_alloc_uninit le M' chs (Z.pos blk_new) AR_Malloc new_sz Hmc_uninit) as Hmc'.
  destruct (BuiltinsMalloc.builtin_realloc_sound_null le mode stack_id ptr sizev st chs new_sz
              Hwf Hwa Hg Hgn Hnew Hgsz) as (o & b_new & Hin & [ret [Hret Hgb]] & Hga).
  assert (Hbpos : 0 < b_new).
  { destruct Hga as (_ & Hdyn & _).
    assert (Hfind : chs_dyn (BuiltinsMalloc.chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit)) b_new
                    = Some (AR_Malloc, new_sz))
      by (unfold BuiltinsMalloc.chs_alloc; simpl; rewrite Z.eqb_refl; reflexivity).
    exact (proj1 (Hdyn b_new AR_Malloc new_sz Hfind)). }
  assert (Eb : b_new = Z.pos blk_new).
  { rewrite Hblk. eapply realloc_fresh_base_eq; eassumption. }
  subst b_new.
  split; [exact Hmc' |].
  exists o. split; [exact Hin | split; [exists ret; split; assumption | exact Hga]].
Qed.

(** ========================================================================= *)
(** Section 6: End-to-end CompCert 3.18 theorems for [BuiltinsMemory]         *)
(** ========================================================================= *)

(** End-to-end CompCert 3.18 [Mem.loadbytes] + [Mem.storebytes] ->
    [BuiltinsMemory.builtin_memcpy]: works for both inter-block [memcpy] and
    intra-block [memmove], for [n_bytes = 0] and [n_bytes > 0], exact and
    imprecise [size_cval], and both little-endian ([le = true]) and big-endian
    ([le = false]). *)
Theorem compcert_builtin_memcpy_sound :
  forall env le max_bit_size st dst_cval src_cval size_cval cs M M' bs obs bd obd n_bytes bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr src_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < bs -> 0 < bd -> cs_live cs bs = true -> cs_live cs bd = true ->
    gamma_addr dst_cval bd obd ->
    gamma_addr src_cval bs obs ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    Mem.loadbytes M (Z.to_pos bs) obs n_bytes = Some bytes ->
    Mem.storebytes M (Z.to_pos bd) obd bytes = Some M' ->
    let cs' := cs_memcpy_bits cs bs (8 * obs) bd (8 * obd) (8 * n_bytes) in
    let r := BuiltinsMemory.builtin_memcpy env le max_bit_size st dst_cval src_cval size_cval in
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    gamma_model env le (mbr_state r) cs' /\
    exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a bd obd.
Proof.
  intros env le max_bit_size st dst_cval src_cval size_cval cs M M' bs obs bd obd n_bytes bytes
    He Hst Hdst Hsrc Hsz Hg Hm Hme Hbs Hbd Hls Hld Hgd Hgs Hgn Hn0 Hnmax Hmax8 Hlb Hsb cs' r.
  destruct (compcert_memcpy_bits_sim le env M M' cs bs bd obs obd n_bytes bytes
              Hn0 Hm Hme Hbs Hbd Hls Hld Hlb Hsb)
    as (_ & _ & Hm' & Hme' & Hva).
  destruct (BuiltinsMemory.builtin_memcpy_sound env le max_bit_size st dst_cval src_cval size_cval
              cs bs obs bd obd n_bytes He Hst Hdst Hsrc Hsz Hg Hgd Hgs Hgn Hn0 Hnmax Hmax8)
    as [Hgm' Hret].
  - intros Hpos. destruct (Hva Hpos) as (Hvs & Hvd & Hro).
    exact (conj Hls (conj Hvs (conj Hld (conj Hvd Hro)))).
  - split; [exact Hm' | split; [exact Hme' | split; [exact Hgm' | exact Hret]]].
Qed.

(** End-to-end CompCert 3.18 overlapping intra-block [memmove] ->
    [BuiltinsMemory.builtin_memmove]: proves [match_cstate_le], [match_env],
    [gamma_model], return-pointer soundness, exact copied bytes from pre-state
    [M], and outside-range byte preservation. *)
Theorem compcert_builtin_memmove_sound :
  forall env le max_bit_size st dst_cval src_cval size_cval cs M M' b obs obd n_bytes bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr src_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_addr dst_cval b obd ->
    gamma_addr src_cval b obs ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    Mem.loadbytes M (Z.to_pos b) obs n_bytes = Some bytes ->
    Mem.storebytes M (Z.to_pos b) obd bytes = Some M' ->
    let cs' := cs_memcpy_bits cs b (8 * obs) b (8 * obd) (8 * n_bytes) in
    let r := BuiltinsMemory.builtin_memmove env le max_bit_size st dst_cval src_cval size_cval in
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    gamma_model env le (mbr_state r) cs' /\
    (exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a b obd) /\
    (forall j, 0 <= j < n_bytes ->
       ZMap.get (obd + j) (PMap.get (Z.to_pos b) (Mem.mem_contents M')) =
       ZMap.get (obs + j) (PMap.get (Z.to_pos b) (Mem.mem_contents M))) /\
    (forall q, (q < obd \/ obd + n_bytes <= q) ->
       ZMap.get q (PMap.get (Z.to_pos b) (Mem.mem_contents M')) =
       ZMap.get q (PMap.get (Z.to_pos b) (Mem.mem_contents M))).
Proof.
  intros env le max_bit_size st dst_cval src_cval size_cval cs M M' b obs obd n_bytes bytes
    He Hst Hdst Hsrc Hsz Hg Hm Hme Hb Hl Hgd Hgs Hgn Hn0 Hnmax Hmax8 Hlb Hsb cs' r.
  destruct (compcert_memmove_bits_sim le env M M' cs b obs obd n_bytes bytes
              Hn0 Hm Hme Hb Hl Hlb Hsb) as (_ & _ & Hcp & Hout).
  destruct (compcert_builtin_memcpy_sound env le max_bit_size st dst_cval src_cval size_cval
              cs M M' b obs b obd n_bytes bytes
              He Hst Hdst Hsrc Hsz Hg Hm Hme Hb Hb Hl Hl Hgd Hgs Hgn Hn0 Hnmax Hmax8 Hlb Hsb)
    as (Hm' & Hme' & Hgm' & Hret).
  split; [exact Hm' | split; [exact Hme' | split; [exact Hgm' | split; [exact Hret | split; [exact Hcp | exact Hout]]]]].
Qed.

(** End-to-end CompCert 3.18 [Mem.storebytes] (repeated [Byte (Byte.repr c)])
    -> [BuiltinsMemory.builtin_memset]: works for BOTH little-endian
    ([le = true]) and big-endian ([le = false]), [n_bytes = 0] and
    [n_bytes > 0], negative and [> 255] fill values, and imprecise sizes
    whose upper bound exceeds buffer bounds (fixing BMEM-01 / #49). *)
Theorem compcert_builtin_memset_sound :
  forall env le max_bit_size st dst_cval c_cval size_cval cs M M' bd obd c n_bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr c_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < bd -> cs_live cs bd = true ->
    gamma_addr dst_cval bd obd ->
    gamma_addr c_cval base_null c ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    Mem.storebytes M (Z.to_pos bd) obd (repeat_byte c (Z.to_nat n_bytes)) = Some M' ->
    let cs' := cs_memset_bytes le cs bd (8 * obd) c n_bytes in
    let r := BuiltinsMemory.builtin_memset env le max_bit_size st dst_cval c_cval size_cval in
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    gamma_model env le (mbr_state r) cs' /\
    (exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a bd obd) /\
    (forall j, 0 <= j < n_bytes ->
       ZMap.get (obd + j) (PMap.get (Z.to_pos bd) (Mem.mem_contents M')) = Byte (Byte.repr c) /\
       Byte.unsigned (Byte.repr c) = c mod 256).
Proof.
  intros env le max_bit_size st dst_cval c_cval size_cval cs M M' bd obd c n_bytes
    He Hst Hdst Hc Hsz Hg Hm Hme Hbd Hld Hgd Hgc Hgn Hn0 Hnmax Hmax8 Hsb cs' r.
  destruct (compcert_memset_bytes_sim le env M M' cs bd obd c n_bytes
              Hn0 Hm Hme Hbd Hld Hsb) as (_ & _ & Hm' & Hme' & Hva & Hbytes).
  destruct (BuiltinsMemory.builtin_memset_sound env le max_bit_size st dst_cval c_cval size_cval
              cs bd obd c n_bytes He Hst Hdst Hc Hsz Hg Hgd Hgc Hgn Hn0 Hnmax Hmax8)
    as [Hgm' Hret].
  - intros Hpos. destruct (Hva Hpos) as [Hvd Hro].
    exact (conj Hld (conj Hvd Hro)).
  - split; [exact Hm' | split; [exact Hme' | split; [exact Hgm' | split; [exact Hret | exact Hbytes]]]].
Qed.

(** Corollary for C99 32-bit [int] fill argument [Int.repr c] on both
    little-endian ([le = true]) and big-endian ([le = false]). *)
Corollary compcert_builtin_memset_int_sound :
  forall env le max_bit_size st dst_cval c_cval size_cval cs M M' bd obd c n_bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr c_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < bd -> cs_live cs bd = true ->
    gamma_addr dst_cval bd obd ->
    gamma_addr c_cval base_null (Int.unsigned (Int.repr c)) ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    Mem.storebytes M (Z.to_pos bd) obd (repeat_byte (Int.unsigned (Int.repr c)) (Z.to_nat n_bytes)) = Some M' ->
    let cs' := cs_memset_bytes le cs bd (8 * obd) (Int.unsigned (Int.repr c)) n_bytes in
    let r := BuiltinsMemory.builtin_memset env le max_bit_size st dst_cval c_cval size_cval in
    match_cstate_le le M' cs' /\
    match_env env M' cs' /\
    gamma_model env le (mbr_state r) cs' /\
    (exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a bd obd) /\
    (forall j, 0 <= j < n_bytes ->
       ZMap.get (obd + j) (PMap.get (Z.to_pos bd) (Mem.mem_contents M')) = Byte (Byte.repr c) /\
       Byte.unsigned (Byte.repr c) = c mod 256).
Proof.
  intros env le max_bit_size st dst_cval c_cval size_cval cs M M' bd obd c n_bytes
    He Hst Hdst Hc Hsz Hg Hm Hme Hbd Hld Hgd Hgc Hgn Hn0 Hnmax Hmax8 Hsb cs' r.
  destruct (compcert_builtin_memset_sound env le max_bit_size st dst_cval c_cval size_cval
              cs M M' bd obd (Int.unsigned (Int.repr c)) n_bytes
              He Hst Hdst Hc Hsz Hg Hm Hme Hbd Hld Hgd Hgc Hgn Hn0 Hnmax Hmax8 Hsb)
    as (Hm' & Hme' & Hgm' & Hret & Hbytes).
  destruct (compcert_memset_int_arg_equiv c) as [Hbr [Hbu _]].
  split; [exact Hm' | split; [exact Hme' | split; [exact Hgm' | split; [exact Hret |]]]].
  intros j Hj. destruct (Hbytes j Hj) as [Hcell _].
  rewrite Hbr in Hcell. split; [exact Hcell | rewrite <- Hbr; exact Hbu].
Qed.

(** ========================================================================= *)
(** Section 7: End-to-end CompCert 3.18 theorems for [BuiltinsString]         *)
(** ========================================================================= *)

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_strlen]. *)
Theorem compcert_builtin_strlen_sound :
  forall env le char_signed st cs M str b ob k vl bl,
    0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    Mem.loadbytes M (Z.to_pos b) ob (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_strlen env le char_signed st str)) base_null k.
Proof.
  intros env le char_signed st cs M str b ob k vl bl
    Hk He Hst Hstr Hg Hm Hme Hb Hl Hob Hgs Hlb Hproj Hnul Hnz.
  eapply BuiltinsString.builtin_strlen_sound; try eassumption.
  apply (compcert_loadbytes_byte_scan_found le env M cs b ob k vl bl char_signed false 0 None
           Hk Hm Hme Hb Hl I Hlb Hproj Hnul).
  intros j Hj. split; [exact (Hnz j Hj) | discriminate].
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_strnlen]
    (NUL found before limit [lim]). *)
Theorem compcert_builtin_strnlen_found_sound :
  forall env le char_signed st cs M str lim_v b ob k lim vl bl,
    0 <= k < lim ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr lim_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr lim_v base_null lim ->
    Mem.loadbytes M (Z.to_pos b) ob (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_strnlen env le char_signed st str lim_v)) base_null k.
Proof.
  intros env le char_signed st cs M str lim_v b ob k lim vl bl
    [Hk Hlt] He Hst Hstr Hlim Hg Hm Hme Hb Hl Hob Hgs Hglim Hlb Hproj Hnul Hnz.
  eapply (BuiltinsString.builtin_strnlen_sound env le char_signed st cs str lim_v b ob lim (CSO_Found k));
    try eassumption; [lia |].
  apply (compcert_loadbytes_byte_scan_found le env M cs b ob k vl bl char_signed false 0 (Some lim)
           Hk Hm Hme Hb Hl Hlt Hlb Hproj Hnul).
  intros j Hj. split; [exact (Hnz j Hj) | discriminate].
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_strnlen]
    (limit [lim] reached without NUL, including [lim = 0]). *)
Theorem compcert_builtin_strnlen_limit_sound :
  forall env le char_signed st cs M str lim_v b ob lim vl bl,
    0 <= lim ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr lim_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr lim_v base_null lim ->
    Mem.loadbytes M (Z.to_pos b) ob lim = Some vl ->
    proj_bytes vl = Some bl ->
    (forall j, 0 <= j < lim -> nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_strnlen env le char_signed st str lim_v)) base_null lim.
Proof.
  intros env le char_signed st cs M str lim_v b ob lim vl bl
    Hlim0 He Hst Hstr Hlim Hg Hm Hme Hb Hl Hob Hgs Hglim Hlb Hproj Hnz.
  eapply (BuiltinsString.builtin_strnlen_sound env le char_signed st cs str lim_v b ob lim (CSO_NotFound lim));
    try eassumption; [| reflexivity].
  apply (compcert_loadbytes_byte_scan_notfound_limit le env M cs b ob lim vl bl char_signed false 0
           Hlim0 Hm Hme Hb Hl Hlb Hproj).
  intros j Hj. split; [exact (Hnz j Hj) | discriminate].
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_memchr]
    (target byte [Byte.repr c] found at index [k < lim]). *)
Theorem compcert_builtin_memchr_found_sound :
  forall env le char_signed st cs M str chr_v lim_v b ob c k lim vl bl,
    0 <= k < lim ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    gamma_addr lim_v base_null lim ->
    Mem.loadbytes M (Z.to_pos b) ob (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.repr c ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.repr c) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_memchr env le char_signed st str chr_v lim_v)) b (ob + k).
Proof.
  intros env le char_signed st cs M str chr_v lim_v b ob c k lim vl bl
    Hkl He Hst Hstr Hchr Hlim Hg Hm Hme Hb Hl Hob Hgs Hgc Hglim Hlb Hproj Hhit Hprev.
  eapply (BuiltinsString.builtin_memchr_sound env le char_signed st cs str chr_v lim_v b ob c lim (CSO_Found k));
    try eassumption; [lia |].
  exact (compcert_memchr_scan_spec_found le env M cs b ob k lim vl bl char_signed c
           Hkl Hm Hme Hb Hl Hlb Hproj Hhit Hprev).
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_memchr]
    (target byte not found in [lim] bytes, returning [NULL], including [lim = 0]). *)
Theorem compcert_builtin_memchr_notfound_sound :
  forall env le char_signed st cs M str chr_v lim_v b ob c lim vl bl,
    0 <= lim ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    gamma_addr lim_v base_null lim ->
    Mem.loadbytes M (Z.to_pos b) ob lim = Some vl ->
    proj_bytes vl = Some bl ->
    (forall j, 0 <= j < lim -> nth (Z.to_nat j) bl Byte.zero <> Byte.repr c) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_memchr env le char_signed st str chr_v lim_v)) base_null 0.
Proof.
  intros env le char_signed st cs M str chr_v lim_v b ob c lim vl bl
    Hlim0 He Hst Hstr Hchr Hlim Hg Hm Hme Hb Hl Hob Hgs Hgc Hglim Hlb Hproj Hprev.
  eapply (BuiltinsString.builtin_memchr_sound env le char_signed st cs str chr_v lim_v b ob c lim (CSO_NotFound lim));
    try eassumption.
  exact (compcert_memchr_scan_spec_notfound le env M cs b ob lim vl bl char_signed c
           Hlim0 Hm Hme Hb Hl Hlb Hproj Hprev).
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_rawmemchr]. *)
Theorem compcert_builtin_rawmemchr_sound :
  forall env le char_signed st cs M str chr_v b ob c k vl bl,
    0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    Mem.loadbytes M (Z.to_pos b) ob (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.repr c ->
    (forall j, 0 <= j < k -> nth (Z.to_nat j) bl Byte.zero <> Byte.repr c) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_rawmemchr env le char_signed st str chr_v)) b (ob + k).
Proof.
  intros env le char_signed st cs M str chr_v b ob c k vl bl
    Hk He Hst Hstr Hchr Hg Hm Hme Hb Hl Hob Hgs Hgc Hlb Hproj Hhit Hprev.
  eapply BuiltinsString.builtin_rawmemchr_sound; try eassumption.
  apply (compcert_loadbytes_byte_scan_found le env M cs b ob k vl bl char_signed false c None
           Hk Hm Hme Hb Hl I Hlb Hproj Hhit).
  intros j Hj. split; [exact (Hprev j Hj) | discriminate].
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_strchr]
    (found at index [k], including [c = 0] matching the terminating NUL!). *)
Theorem compcert_builtin_strchr_found_sound :
  forall env le char_signed st cs M str chr_v b ob c k vl bl,
    0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    Mem.loadbytes M (Z.to_pos b) ob (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.repr c ->
    (forall j, 0 <= j < k ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr c /\
       nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_strchr env le char_signed st str chr_v)) b (ob + k).
Proof.
  intros env le char_signed st cs M str chr_v b ob c k vl bl
    Hk He Hst Hstr Hchr Hg Hm Hme Hb Hl Hob Hgs Hgc Hlb Hproj Hhit Hprev.
  eapply (BuiltinsString.builtin_strchr_sound env le char_signed st cs str chr_v b ob c (CSO_Found k));
    try eassumption.
  exact (compcert_strchr_scan_spec_found le env M cs b ob k vl bl char_signed c
           Hk Hm Hme Hb Hl Hlb Hproj Hhit Hprev).
Qed.

(** End-to-end CompCert 3.18 [Mem.loadbytes] -> [BuiltinsString.builtin_strchr]
    (NUL reached before [Byte.repr c], returning [NULL]). *)
Theorem compcert_builtin_strchr_notfound_sound :
  forall env le char_signed st cs M str chr_v b ob c k vl bl,
    0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    Byte.repr c <> Byte.zero ->
    Mem.loadbytes M (Z.to_pos b) ob (k + 1) = Some vl ->
    proj_bytes vl = Some bl ->
    nth (Z.to_nat k) bl Byte.zero = Byte.zero ->
    (forall j, 0 <= j < k ->
       nth (Z.to_nat j) bl Byte.zero <> Byte.repr c /\
       nth (Z.to_nat j) bl Byte.zero <> Byte.zero) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_strchr env le char_signed st str chr_v)) base_null 0.
Proof.
  intros env le char_signed st cs M str chr_v b ob c k vl bl
    Hk He Hst Hstr Hchr Hg Hm Hme Hb Hl Hob Hgs Hgc Hnz Hlb Hproj Hnul Hprev.
  eapply (BuiltinsString.builtin_strchr_sound env le char_signed st cs str chr_v b ob c (CSO_NotFound k));
    try eassumption.
  exact (compcert_strchr_scan_spec_notfound le env M cs b ob k vl bl char_signed c
           Hk Hm Hme Hb Hl Hnz Hlb Hproj Hnul Hprev).
Qed.

(** End-to-end CompCert 3.18 wide-character [Mem.loadbytes] ->
    [BuiltinsString.builtin_wcslen], [builtin_wcschr], [builtin_wmemchr]. *)
Theorem compcert_builtin_wcslen_sound :
  forall env le n_bytes wchar_signed st cs M str b ob k,
    (0 < n_bytes)%nat -> 0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    (exists vl bl,
       Mem.loadbytes M (Z.to_pos b) (ob + k * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
       proj_bytes vl = Some bl /\
       c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) = 0) ->
    (forall j, 0 <= j < k ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ob + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <> 0) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_wcslen env le (8 * Z.of_nat n_bytes) wchar_signed st str))
      base_null k.
Proof.
  intros env le n_bytes wchar_signed st cs M str b ob k
    Hn Hk He Hst Hstr Hg Hm Hme Hb Hl Hob Hgs Hhit Hprev.
  eapply BuiltinsString.builtin_wcslen_sound; try eassumption; [lia |].
  assert (Hz0 : c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed 0 = 0).
  { apply c_wrap_int_id; [lia |].
    destruct wchar_signed;
      [pose proof (Z.pow_pos_nonneg 2 (8 * Z.of_nat n_bytes - 1) ltac:(lia) ltac:(lia)); lia
      | pose proof (Z.pow_pos_nonneg 2 (8 * Z.of_nat n_bytes) ltac:(lia) ltac:(lia)); lia]. }
  apply (compcert_loadbytes_wchar_scan_found le env M cs b ob n_bytes k wchar_signed false 0 None
           Hn Hk Hm Hme Hb Hl I).
  - destruct Hhit as (vl & bl & H1 & H2 & H3). exists vl, bl. rewrite Hz0. auto.
  - intros j Hj. destruct (Hprev j Hj) as (vl & bl & H1 & H2 & H3).
    exists vl, bl. rewrite Hz0. repeat split; [exact H1 | exact H2 | exact H3 | discriminate].
Qed.

Theorem compcert_builtin_wcschr_found_sound :
  forall env le n_bytes wchar_signed st cs M str chr_v b ob c k,
    (0 < n_bytes)%nat -> 0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    (exists vl bl,
       Mem.loadbytes M (Z.to_pos b) (ob + k * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
       proj_bytes vl = Some bl /\
       c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) =
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c) ->
    (forall j, 0 <= j < k ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ob + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <>
           c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <> 0) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_wcschr env le (8 * Z.of_nat n_bytes) wchar_signed st str chr_v))
      b (ob + k * Z.of_nat n_bytes).
Proof.
  intros env le n_bytes wchar_signed st cs M str chr_v b ob c k
    Hn Hk He Hst Hstr Hchr Hg Hm Hme Hb Hl Hob Hgs Hgc Hhit Hprev.
  replace (ob + k * Z.of_nat n_bytes) with ((8 * ob + k * (8 * Z.of_nat n_bytes)) / 8)
    by (replace (8 * ob + k * (8 * Z.of_nat n_bytes)) with ((ob + k * Z.of_nat n_bytes) * 8) by lia;
        rewrite Z.div_mul by lia; reflexivity).
  eapply (BuiltinsString.builtin_wcschr_sound env le (8 * Z.of_nat n_bytes) wchar_signed
            st cs str chr_v b ob c (CSO_Found k)); try eassumption; [lia |].
  apply (compcert_loadbytes_wchar_scan_found le env M cs b ob n_bytes k wchar_signed true c None
           Hn Hk Hm Hme Hb Hl I Hhit).
  intros j Hj. destruct (Hprev j Hj) as (vl & bl & H1 & H2 & H3 & H4).
  exists vl, bl. split; [exact H1 | split; [exact H2 | split; [exact H3 | intros _; exact H4]]].
Qed.

Theorem compcert_builtin_wcschr_notfound_sound :
  forall env le n_bytes wchar_signed st cs M str chr_v b ob c k,
    (0 < n_bytes)%nat -> 0 <= k ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c <> 0 ->
    (exists vl bl,
       Mem.loadbytes M (Z.to_pos b) (ob + k * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
       proj_bytes vl = Some bl /\
       c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) = 0) ->
    (forall j, 0 <= j < k ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ob + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <>
           c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <> 0) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_wcschr env le (8 * Z.of_nat n_bytes) wchar_signed st str chr_v))
      base_null 0.
Proof.
  intros env le n_bytes wchar_signed st cs M str chr_v b ob c k
    Hn Hk He Hst Hstr Hchr Hg Hm Hme Hb Hl Hob Hgs Hgc Hnz Hnul Hprev.
  eapply (BuiltinsString.builtin_wcschr_sound env le (8 * Z.of_nat n_bytes) wchar_signed
            st cs str chr_v b ob c (CSO_NotFound k)); try eassumption; [lia |].
  apply (compcert_loadbytes_wchar_scan_notfound le env M cs b ob n_bytes k wchar_signed true c None
           Hn Hk Hm Hme Hb Hl).
  - intros j Hj. destruct (Hprev j Hj) as (vl & bl & H1 & H2 & H3 & H4).
    exists vl, bl. split; [exact H1 | split; [exact H2 | split; [exact H3 | intros _; exact H4]]].
  - right. split; [reflexivity | split; [exact I | split; [exact Hnz | exact Hnul]]].
Qed.

Theorem compcert_builtin_wmemchr_found_sound :
  forall env le n_bytes wchar_signed st cs M str chr_v lim_v b ob c k lim,
    (0 < n_bytes)%nat -> 0 <= k < lim ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    gamma_addr lim_v base_null lim ->
    (exists vl bl,
       Mem.loadbytes M (Z.to_pos b) (ob + k * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
       proj_bytes vl = Some bl /\
       c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) =
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c) ->
    (forall j, 0 <= j < k ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ob + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <>
           c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_wmemchr env le (8 * Z.of_nat n_bytes) wchar_signed st str chr_v lim_v))
      b (ob + k * Z.of_nat n_bytes).
Proof.
  intros env le n_bytes wchar_signed st cs M str chr_v lim_v b ob c k lim
    Hn [Hk Hlt] He Hst Hstr Hchr Hlim Hg Hm Hme Hb Hl Hob Hgs Hgc Hglim Hhit Hprev.
  replace (ob + k * Z.of_nat n_bytes) with ((8 * ob + k * (8 * Z.of_nat n_bytes)) / 8)
    by (replace (8 * ob + k * (8 * Z.of_nat n_bytes)) with ((ob + k * Z.of_nat n_bytes) * 8) by lia;
        rewrite Z.div_mul by lia; reflexivity).
  eapply (BuiltinsString.builtin_wmemchr_sound env le (8 * Z.of_nat n_bytes) wchar_signed
            st cs str chr_v lim_v b ob c lim (CSO_Found k)); try eassumption; [lia | lia |].
  apply (compcert_loadbytes_wchar_scan_found le env M cs b ob n_bytes k wchar_signed false c (Some lim)
           Hn Hk Hm Hme Hb Hl Hlt Hhit).
  intros j Hj. destruct (Hprev j Hj) as (vl & bl & H1 & H2 & H3).
  exists vl, bl. split; [exact H1 | split; [exact H2 | split; [exact H3 | discriminate]]].
Qed.

Theorem compcert_builtin_wmemchr_notfound_sound :
  forall env le n_bytes wchar_signed st cs M str chr_v lim_v b ob c lim,
    (0 < n_bytes)%nat -> 0 <= lim ->
    wf_env env -> wf_model env st -> wf_addr str -> wf_addr chr_v -> wf_addr lim_v ->
    gamma_model env le st cs ->
    match_cstate_le le M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true -> 0 <= ob ->
    gamma_addr str b ob ->
    gamma_addr chr_v base_null c ->
    gamma_addr lim_v base_null lim ->
    (forall j, 0 <= j < lim ->
       exists vl bl,
         Mem.loadbytes M (Z.to_pos b) (ob + j * Z.of_nat n_bytes) (Z.of_nat n_bytes) = Some vl /\
         proj_bytes vl = Some bl /\
         c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed (decode_int_le le bl) <>
           c_wrap_int (8 * Z.of_nat n_bytes) wchar_signed c) ->
    gamma_addr (sbr_val (BuiltinsString.builtin_wmemchr env le (8 * Z.of_nat n_bytes) wchar_signed st str chr_v lim_v))
      base_null 0.
Proof.
  intros env le n_bytes wchar_signed st cs M str chr_v lim_v b ob c lim
    Hn Hlim0 He Hst Hstr Hchr Hlim Hg Hm Hme Hb Hl Hob Hgs Hgc Hglim Hprev.
  eapply (BuiltinsString.builtin_wmemchr_sound env le (8 * Z.of_nat n_bytes) wchar_signed
            st cs str chr_v lim_v b ob c lim (CSO_NotFound lim)); try eassumption; [lia |].
  apply (compcert_loadbytes_wchar_scan_notfound le env M cs b ob n_bytes lim wchar_signed false c (Some lim)
           Hn Hlim0 Hm Hme Hb Hl).
  - intros j Hj. destruct (Hprev j Hj) as (vl & bl & H1 & H2 & H3).
    exists vl, bl. split; [exact H1 | split; [exact H2 | split; [exact H3 | discriminate]]].
  - left. reflexivity.
Qed.
