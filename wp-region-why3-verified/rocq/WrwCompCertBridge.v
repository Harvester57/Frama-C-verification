(** * WrwCompCertBridge: the Why3-theory models against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Memdata],
    [Memory], [Values], [AST]); no mirror.
    - Section 1: [Cdiv.div] / [Cdiv.mod] are [Int.divs] / [Int.mods] on
      [int] operands where C defines them.
    - Section 2: [to_uint32] / [to_sint32] of [cint.mlw] are
      [Int.unsigned (Int.repr _)] / [Int.signed (Int.repr _)]; [lsl] /
      [lsr] of [cbits.mlw] are [Int.shl] / [Int.shru] on in-range
      operands.
    - Section 3: the little-endian [decode_uintN] / [encode_uintN] of
      [membytes_le.mlw] are CompCert's [Memdata.decode_int] /
      [Memdata.encode_int] ([Archi.big_endian = false] on x86_64); the
      big-endian theory is their byte reversal.
    - Section 4: [MemAddr.separated] on two 4-byte cells is the side
      condition of [Mem.load_store_other]: a store to one leaves the other
      unchanged. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib.
From compcert.common Require Import AST Values Memdata Memory.
From WpRegionWhy3Verified Require Import WrwWhy3Int WrwWhy3Mem.

Import ListNotations.
Open Scope Z_scope.

Local Transparent Archi.big_endian.

Definition in_int (z : Z) : Prop := Int.min_signed <= z <= Int.max_signed.

(* ========================================================================= *)
(* Section 1: cdiv                                                           *)
(* ========================================================================= *)

Theorem bridge_cdiv : forall a b, in_int a -> in_int b -> b <> 0 ->
  Int.divs (Int.repr a) (Int.repr b) = Int.repr (cdiv a b) /\
  Int.mods (Int.repr a) (Int.repr b) = Int.repr (cmod a b).
Proof.
  intros a b Ha Hb Hb0. unfold Int.divs, Int.mods, cdiv, cmod.
  rewrite !Int.signed_repr by assumption. split; reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: cint conversions and shifts                                    *)
(* ========================================================================= *)

Lemma modulus_32 : Int.modulus = max_uint 32.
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

Theorem bridge_shl : forall x n, 0 <= x <= Int.max_unsigned -> 0 <= n < 32 ->
  Int.unsigned (Int.shl (Int.repr x) (Int.repr n)) = to_uintw 32 (lsl x n).
Proof.
  intros x n Hx Hn. unfold Int.shl. change Int.max_unsigned with 4294967295 in *. rewrite (Int.unsigned_repr x), (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Int.unsigned_repr_eq. reflexivity.
Qed.

Theorem bridge_shru : forall x n, 0 <= x <= Int.max_unsigned -> 0 <= n < 32 ->
  Int.unsigned (Int.shru (Int.repr x) (Int.repr n)) = lsr x n.
Proof.
  intros x n Hx Hn. unfold Int.shru, lsr. change Int.max_unsigned with 4294967295 in *. rewrite (Int.unsigned_repr x), (Int.unsigned_repr n) by (change Int.max_unsigned with 4294967295; lia).
  apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. split.
  - apply Z.shiftr_nonneg. lia.
  - rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with x; [|lia].
    apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|].
    pose proof (Z.pow_le_mono_r 2 0 n ltac:(lia) ltac:(lia)) as H1. change (2 ^ 0) with 1 in H1.
    nia.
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

(* ========================================================================= *)
(* Section 4: separated vs Mem.store / Mem.load                              *)
(* ========================================================================= *)

Definition blk (p : addr) : positive := Z.to_pos (base p).

Theorem bridge_separated_store : forall m m' p q v,
  0 < base p -> 0 < base q ->
  separated p 4 q 4 ->
  Mem.store Mint32 m (blk p) (offset p) v = Some m' ->
  Mem.load Mint32 m' (blk q) (offset q) = Mem.load Mint32 m (blk q) (offset q).
Proof.
  intros m m' p q v Hp Hq Hs Hst. eapply Mem.load_store_other; [exact Hst|].
  unfold separated, blk in *. cbn.
  destruct (Z.eq_dec (base p) (base q)) as [E|E].
  - right. lia.
  - left. intro F. apply E. apply (f_equal Zpos) in F. rewrite !Z2Pos.id in F by lia. congruence.
Qed.
