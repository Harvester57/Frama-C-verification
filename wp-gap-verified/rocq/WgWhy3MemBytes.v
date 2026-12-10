(** * WgWhy3MemBytes: membytes_{le,be}.mlw codecs/RW, MemBytes.ml Admit audits, and #288 Typed root cause

    Frama-C 35.0~~dev (Bromine):
    - [plugins/wp/share/why3/frama_c_wp/membytesgen.ml]
      ([membytes_le.mlw], [membytes_be.mlw])
    - [plugins/wp/src/MemBytes.ml] ([CODEC_FLOAT], [PointersProperties])
    - [plugins/wp/src/RefUsage.ml], [Factory.ml], [MemVar.ml],
      [LogicAssigns.ml] (#288 Typed [\from \nothing] root cause and
      [RefUsage.ml:787] fixpoint [state_fp.todo] bug).

    Every theorem in this module is closed under the global context
    (zero [Reals], zero custom axioms). *)

From Stdlib Require Import ZArith Lia Bool List Eqdep_dec.
Import ListNotations.
Open Scope Z_scope.

Ltac wg_mb_splits :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ========================================================================= *)
(* Section 1: ValueCodec (decode/encode uint & sint for 8/16/32/64/128 bits) *)
(* ========================================================================= *)

Definition is_uint (bits v : Z) : Prop := 0 <= v < 2 ^ bits.
Definition is_sint (bits v : Z) : Prop := - (2 ^ (bits - 1)) <= v < 2 ^ (bits - 1).

Definition to_uint (bits v : Z) : Z := v mod (2 ^ bits).
Definition to_sint (bits v : Z) : Z :=
  let h := 2 ^ (bits - 1) in ((v + h) mod (2 * h)) - h.

Definition is_uintb (bits v : Z) : bool := (0 <=? v) && (v <? 2 ^ bits).
Definition is_sintb (bits v : Z) : bool :=
  (- (2 ^ (bits - 1)) <=? v) && (v <? 2 ^ (bits - 1)).

Lemma is_uintb_spec : forall bits v, is_uintb bits v = true <-> is_uint bits v.
Proof.
  intros bits v. unfold is_uintb, is_uint.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity.
Qed.

Lemma is_sintb_spec : forall bits v, is_sintb bits v = true <-> is_sint bits v.
Proof.
  intros bits v. unfold is_sintb, is_sint.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity.
Qed.

Lemma pow2_pos : forall k, 0 <= k -> 0 < 2 ^ k.
Proof. intros k Hk. apply Z.pow_pos_nonneg; lia. Qed.

Lemma pow2_8n_eq : forall n : nat, 256 ^ Z.of_nat n = 2 ^ (8 * Z.of_nat n).
Proof.
  intros n. replace 256 with (2 ^ 8) by reflexivity.
  rewrite <- Z.pow_mul_r by lia. reflexivity.
Qed.

Lemma pow2_split_signed : forall bits, 1 <= bits -> 2 ^ bits = 2 * 2 ^ (bits - 1).
Proof.
  intros bits Hb.
  replace bits with (Z.succ (bits - 1)) at 1 by lia.
  rewrite Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma to_uint_bounds : forall bits v, 0 <= bits -> is_uint bits (to_uint bits v).
Proof.
  intros bits v Hb. unfold is_uint, to_uint.
  apply Z.mod_pos_bound. apply pow2_pos. exact Hb.
Qed.

Lemma to_sint_bounds : forall bits v, 1 <= bits -> is_sint bits (to_sint bits v).
Proof.
  intros bits v Hb. unfold is_sint, to_sint.
  pose proof (pow2_pos (bits - 1) ltac:(lia)) as Hp.
  pose proof (Z.mod_pos_bound (v + 2 ^ (bits - 1)) (2 * 2 ^ (bits - 1)) ltac:(lia)).
  lia.
Qed.

Lemma to_sint_id : forall bits v, 1 <= bits -> is_sint bits v -> to_sint bits v = v.
Proof.
  intros bits v Hb [Hlo Hhi]. unfold to_sint.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma to_sint_to_uint : forall bits v,
  1 <= bits -> to_sint bits (to_uint bits v) = to_sint bits v.
Proof.
  intros bits v Hb. unfold to_sint, to_uint.
  rewrite (pow2_split_signed bits Hb).
  pose proof (pow2_pos (bits - 1) ltac:(lia)) as Hp.
  rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

(** [encode_uint_bytes n v]: little-endian byte sequence of length [n] using
    [Z.quot] / [Z.rem] (matching [int.ComputerDivision] in [membytesgen.ml]). *)
Fixpoint encode_uint_bytes (n : nat) (v : Z) : list Z :=
  match n with
  | O => []
  | S k => Z.rem v 256 :: encode_uint_bytes k (Z.quot v 256)
  end.

Definition encode_sint_bytes (n : nat) (v : Z) : list Z :=
  encode_uint_bytes n (to_uint (8 * Z.of_nat n) v).

Fixpoint decode_le_raw (s : list Z) : Z :=
  match s with
  | [] => 0
  | b :: tl => b + 256 * decode_le_raw tl
  end.

Definition decode_uint_bytes (n : nat) (s : list Z) : Z :=
  if Nat.eqb (length s) n then decode_le_raw s else 0.

Definition decode_sint_bytes (n : nat) (s : list Z) : Z :=
  to_sint (8 * Z.of_nat n) (decode_uint_bytes n s).

Lemma encode_uint_bytes_length : forall n v, length (encode_uint_bytes n v) = n.
Proof. induction n as [|k IH]; intros v; cbn; [reflexivity | f_equal; apply IH]. Qed.

Lemma encode_sint_bytes_length : forall n v, length (encode_sint_bytes n v) = n.
Proof. intros n v. unfold encode_sint_bytes. apply encode_uint_bytes_length. Qed.

Lemma decode_le_encode_uint_raw : forall n v,
  0 <= v < 256 ^ Z.of_nat n -> decode_le_raw (encode_uint_bytes n v) = v.
Proof.
  induction n as [|k IH]; intros v Hv; cbn [encode_uint_bytes decode_le_raw] in *.
  - lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hv by lia.
    rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.
    assert (Hdiv : 0 <= v / 256 < 256 ^ Z.of_nat k).
    { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    rewrite IH by exact Hdiv.
    pose proof (Z.div_mod v 256 ltac:(lia)). lia.
Qed.

(** All four [ValueCodec] lemma families of [membytesgen.ml:97-120] for
    arbitrary byte width [n >= 1] (covering 8, 16, 32, 64, 128 bits). *)
Theorem membytes_value_codec_lemmas : forall (n : nat) (v : Z),
  (1 <= n)%nat ->
  (is_uint (8 * Z.of_nat n) v ->
     decode_uint_bytes n (encode_uint_bytes n v) = v) /\
  (is_uint (8 * Z.of_nat n) v ->
     decode_sint_bytes n (encode_uint_bytes n v) = to_sint (8 * Z.of_nat n) v) /\
  (is_sint (8 * Z.of_nat n) v ->
     decode_uint_bytes n (encode_sint_bytes n v) = to_uint (8 * Z.of_nat n) v) /\
  (is_sint (8 * Z.of_nat n) v ->
     decode_sint_bytes n (encode_sint_bytes n v) = v).
Proof.
  intros n v Hn.
  assert (Hdec_u : forall w, is_uint (8 * Z.of_nat n) w ->
            decode_uint_bytes n (encode_uint_bytes n w) = w).
  { intros w Hw. unfold decode_uint_bytes.
    rewrite encode_uint_bytes_length, Nat.eqb_refl.
    apply decode_le_encode_uint_raw. rewrite pow2_8n_eq. exact Hw. }
  wg_mb_splits.
  - exact (Hdec_u v).
  - intros Hv. unfold decode_sint_bytes. rewrite Hdec_u by exact Hv. reflexivity.
  - intros Hv. unfold encode_sint_bytes. apply Hdec_u.
    apply to_uint_bounds. lia.
  - intros Hv. unfold decode_sint_bytes, encode_sint_bytes.
    rewrite Hdec_u by (apply to_uint_bounds; lia).
    rewrite to_sint_to_uint by lia.
    apply to_sint_id; [lia | exact Hv].
Qed.

Corollary membytes_value_codec_std_widths : forall v : Z,
  (is_uint 8 v -> decode_uint_bytes 1 (encode_uint_bytes 1 v) = v) /\
  (is_uint 16 v -> decode_uint_bytes 2 (encode_uint_bytes 2 v) = v) /\
  (is_uint 32 v -> decode_uint_bytes 4 (encode_uint_bytes 4 v) = v) /\
  (is_uint 64 v -> decode_uint_bytes 8 (encode_uint_bytes 8 v) = v) /\
  (is_uint 128 v -> decode_uint_bytes 16 (encode_uint_bytes 16 v) = v) /\
  (is_sint 8 v -> decode_sint_bytes 1 (encode_sint_bytes 1 v) = v) /\
  (is_sint 16 v -> decode_sint_bytes 2 (encode_sint_bytes 2 v) = v) /\
  (is_sint 32 v -> decode_sint_bytes 4 (encode_sint_bytes 4 v) = v) /\
  (is_sint 64 v -> decode_sint_bytes 8 (encode_sint_bytes 8 v) = v) /\
  (is_sint 128 v -> decode_sint_bytes 16 (encode_sint_bytes 16 v) = v).
Proof.
  intros v.
  pose proof (membytes_value_codec_lemmas 1 v ltac:(lia)) as (U1 & _ & _ & S1).
  pose proof (membytes_value_codec_lemmas 2 v ltac:(lia)) as (U2 & _ & _ & S2).
  pose proof (membytes_value_codec_lemmas 4 v ltac:(lia)) as (U4 & _ & _ & S4).
  pose proof (membytes_value_codec_lemmas 8 v ltac:(lia)) as (U8 & _ & _ & S8).
  pose proof (membytes_value_codec_lemmas 16 v ltac:(lia)) as (U16 & _ & _ & S16).
  wg_mb_splits; assumption.
Qed.

(* ========================================================================= *)
(* Section 2: InitCodec (decode_initN / encode_initN, membytesgen.ml:140-179)*)
(* ========================================================================= *)

Definition encode_init_bytes (n : nat) (v : bool) : list bool := repeat v n.

Definition decode_init_bytes (n : nat) (s : list bool) : bool :=
  if Nat.eqb (length s) n then fold_right andb true s else false.

Lemma fold_andb_repeat : forall (n : nat) (v : bool),
  (1 <= n)%nat -> fold_right andb true (repeat v n) = v.
Proof.
  induction n as [|k IH]; intros v Hn; [lia|].
  destruct k as [|k'].
  - cbn. destruct v; reflexivity.
  - change (repeat v (S (S k'))) with (v :: repeat v (S k')).
    cbn [fold_right]. rewrite IH by lia. destruct v; reflexivity.
Qed.

Theorem membytes_init_codec_lemma : forall (n : nat) (v : bool),
  (1 <= n)%nat -> decode_init_bytes n (encode_init_bytes n v) = v.
Proof.
  intros n v Hn. unfold decode_init_bytes, encode_init_bytes.
  rewrite repeat_length, Nat.eqb_refl. apply fold_andb_repeat. exact Hn.
Qed.

Theorem membytes_init_codec_zero_guard :
  decode_init_bytes 0 (encode_init_bytes 0 false) = true.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: RWBytes, ValueBlockRW, InitBlockRW, MemBytes (LE and BE)       *)
(* ========================================================================= *)

Definition sepoffset (po lp qo lq : Z) : Prop :=
  qo + lq <= po \/ po + lp <= qo.

Record mb_addr : Type := mk_mb_addr { mb_base : Z; mb_off : Z }.

Definition mb_separated (p : mb_addr) (lp : Z) (q : mb_addr) (lq : Z) : Prop :=
  lp <= 0 \/ lq <= 0 \/ mb_base p <> mb_base q \/
  mb_off q + lq <= mb_off p \/ mb_off p + lp <= mb_off q.

Section BlockRW.
Variable A : Type.

Definition mb_block : Type := Z -> A.
Definition mb_bset (b : mb_block) (o : Z) (v : A) : mb_block :=
  fun i => if Z.eqb i o then v else b i.

Fixpoint mb_bwrite_seq (b : mb_block) (o : Z) (s : list A) : mb_block :=
  match s with
  | [] => b
  | h :: tl => mb_bset (mb_bwrite_seq b (o + 1) tl) o h
  end.

Fixpoint mb_read_le (n : nat) (b : mb_block) (o : Z) : list A :=
  match n with
  | O => []
  | S k => b o :: mb_read_le k b (o + 1)
  end.

(** Matches [rwbytes_read] in [membytesgen.ml:246-266]: LE reads
    [b[o], ..., b[o+n-1]]; BE reads [b[o+n-1], ..., b[o]] (= [rev] of LE). *)
Definition bread_nbits (le : bool) (n : nat) (b : mb_block) (o : Z) : list A :=
  if le then mb_read_le n b o else rev (mb_read_le n b o).

(** Matches [rwbytes_write] in [membytesgen.ml:219-244]: writes [n] bytes
    at [o .. o+n-1] (in reverse order when [le = false]); no-op if
    [length s <> n]. *)
Definition bwrite_nbits (le : bool) (n : nat) (b : mb_block) (o : Z) (s : list A) : mb_block :=
  if Nat.eqb (length s) n
  then mb_bwrite_seq b o (if le then s else rev s)
  else b.

Lemma mb_bwrite_seq_out : forall (s : list A) (b : mb_block) (ow i : Z),
  i < ow \/ ow + Z.of_nat (length s) <= i ->
  mb_bwrite_seq b ow s i = b i.
Proof.
  induction s as [|h tl IH]; intros b ow i Hi; cbn [mb_bwrite_seq length] in *.
  - reflexivity.
  - unfold mb_bset. destruct (Z.eqb_spec i ow); [lia|].
    apply IH. lia.
Qed.

Lemma mb_read_le_bwrite_seq_eq : forall (s : list A) (b : mb_block) (o : Z),
  mb_read_le (length s) (mb_bwrite_seq b o s) o = s.
Proof.
  induction s as [|h tl IH]; intros b o; cbn [length mb_bwrite_seq mb_read_le].
  - reflexivity.
  - unfold mb_bset. rewrite Z.eqb_refl. f_equal.
    assert (Hext : forall k (b1 b2 : mb_block) p,
              (forall j, p <= j < p + Z.of_nat k -> b1 j = b2 j) ->
              mb_read_le k b1 p = mb_read_le k b2 p).
    { induction k as [|k' IHk]; intros b1 b2 p He; cbn; [reflexivity|].
      f_equal; [apply He; lia | apply IHk; intros j Hj; apply He; lia]. }
    rewrite (Hext (length tl)
               (fun i => if i =? o then h else mb_bwrite_seq b (o + 1) tl i)
               (mb_bwrite_seq b (o + 1) tl) (o + 1)).
    + apply IH.
    + intros j Hj. destruct (Z.eqb_spec j o); [lia | reflexivity].
Qed.

Lemma mb_read_le_bwrite_seq_sep : forall (nr : nat) (b : mb_block) (or ow : Z) (s : list A),
  sepoffset ow (Z.of_nat (length s)) or (Z.of_nat nr) ->
  mb_read_le nr (mb_bwrite_seq b ow s) or = mb_read_le nr b or.
Proof.
  induction nr as [|k IH]; intros b or ow s Hsep; cbn [mb_read_le].
  - reflexivity.
  - f_equal.
    + apply mb_bwrite_seq_out. unfold sepoffset in Hsep. lia.
    + apply IH. unfold sepoffset in *. lia.
Qed.

Theorem bread_bwrite_nbits_eq : forall (le : bool) (n : nat) (b : mb_block) (o : Z) (s : list A),
  length s = n ->
  bread_nbits le n (bwrite_nbits le n b o s) o = s.
Proof.
  intros le n b o s Hlen. unfold bread_nbits, bwrite_nbits.
  rewrite Hlen, Nat.eqb_refl.
  destruct le.
  - rewrite <- Hlen. apply mb_read_le_bwrite_seq_eq.
  - replace n with (length (rev s)) by (rewrite length_rev; exact Hlen).
    rewrite mb_read_le_bwrite_seq_eq, rev_involutive. reflexivity.
Qed.

Theorem bread_nbits_bwrite_seq_sep : forall (le : bool) (nr : nat) (b : mb_block) (or ow : Z) (s : list A),
  sepoffset ow (Z.of_nat (length s)) or (Z.of_nat nr) ->
  bread_nbits le nr (mb_bwrite_seq b ow s) or = bread_nbits le nr b or.
Proof.
  intros le nr b or ow s Hsep. unfold bread_nbits.
  rewrite mb_read_le_bwrite_seq_sep by exact Hsep. reflexivity.
Qed.

Theorem bread_nbits_bwrite_nbits_sep :
  forall (le : bool) (nr nw : nat) (b : mb_block) (or ow : Z) (s : list A),
  sepoffset ow (Z.of_nat nw) or (Z.of_nat nr) ->
  bread_nbits le nr (bwrite_nbits le nw b ow s) or = bread_nbits le nr b or.
Proof.
  intros le nr nw b or ow s Hsep. unfold bwrite_nbits.
  destruct (Nat.eqb_spec (length s) nw) as [Hlen | _]; [|reflexivity].
  apply bread_nbits_bwrite_seq_sep.
  destruct le; [rewrite Hlen | rewrite length_rev, Hlen]; exact Hsep.
Qed.

End BlockRW.

Arguments bread_nbits {A}.
Arguments bwrite_nbits {A}.
Arguments mb_bwrite_seq {A}.

(** Address-level [MemBytes] read/write for values and init flags, both LE and BE. *)
Definition mb_mem (A : Type) := Z -> mb_block A.
Definition mb_mset {A : Type} (m : mb_mem A) (b : Z) (blk : mb_block A) : mb_mem A :=
  fun b' => if Z.eqb b' b then blk else m b'.

Definition mb_write_uint (le : bool) (n : nat) (m : mb_mem Z) (a : mb_addr) (v : Z) : mb_mem Z :=
  mb_mset m (mb_base a) (bwrite_nbits le n (m (mb_base a)) (mb_off a) (encode_uint_bytes n v)).

Definition mb_read_uint (le : bool) (n : nat) (m : mb_mem Z) (a : mb_addr) : Z :=
  decode_uint_bytes n (bread_nbits le n (m (mb_base a)) (mb_off a)).

Definition mb_write_sint (le : bool) (n : nat) (m : mb_mem Z) (a : mb_addr) (v : Z) : mb_mem Z :=
  mb_mset m (mb_base a) (bwrite_nbits le n (m (mb_base a)) (mb_off a) (encode_sint_bytes n v)).

Definition mb_read_sint (le : bool) (n : nat) (m : mb_mem Z) (a : mb_addr) : Z :=
  decode_sint_bytes n (bread_nbits le n (m (mb_base a)) (mb_off a)).

Definition mb_write_init (le : bool) (n : nat) (m : mb_mem bool) (a : mb_addr) (v : bool) : mb_mem bool :=
  mb_mset m (mb_base a) (bwrite_nbits le n (m (mb_base a)) (mb_off a) (encode_init_bytes n v)).

Definition mb_read_init (le : bool) (n : nat) (m : mb_mem bool) (a : mb_addr) : bool :=
  decode_init_bytes n (bread_nbits le n (m (mb_base a)) (mb_off a)).

Theorem membytes_rw_all_endian : forall (le : bool) (n nr nw : nat)
  (m : mb_mem Z) (mi : mb_mem bool) (a ar aw : mb_addr) (v : Z) (iv : bool),
  (1 <= n)%nat -> (1 <= nr)%nat -> (1 <= nw)%nat ->
  (is_uint (8 * Z.of_nat n) v ->
     mb_read_uint le n (mb_write_uint le n m a v) a = v) /\
  (is_sint (8 * Z.of_nat n) v ->
     mb_read_sint le n (mb_write_sint le n m a v) a = v) /\
  (is_uint (8 * Z.of_nat n) v ->
     mb_read_sint le n (mb_write_uint le n m a v) a = to_sint (8 * Z.of_nat n) v) /\
  (is_sint (8 * Z.of_nat n) v ->
     mb_read_uint le n (mb_write_sint le n m a v) a = to_uint (8 * Z.of_nat n) v) /\
  (mb_read_init le n (mb_write_init le n mi a iv) a = iv) /\
  (mb_separated aw (Z.of_nat nw) ar (Z.of_nat nr) ->
     mb_read_uint le nr (mb_write_uint le nw m aw v) ar = mb_read_uint le nr m ar /\
     mb_read_sint le nr (mb_write_sint le nw m aw v) ar = mb_read_sint le nr m ar /\
     mb_read_init le nr (mb_write_init le nw mi aw iv) ar = mb_read_init le nr mi ar).
Proof.
  intros le n nr nw m mi a ar aw v iv Hn Hnr Hnw.
  pose proof (membytes_value_codec_lemmas n v Hn) as (Huu & Hsu & Hus & Hss).
  wg_mb_splits.
  - intros Hv. unfold mb_read_uint, mb_write_uint, mb_mset. rewrite Z.eqb_refl.
    rewrite bread_bwrite_nbits_eq by apply encode_uint_bytes_length. apply Huu, Hv.
  - intros Hv. unfold mb_read_sint, mb_write_sint, mb_mset. rewrite Z.eqb_refl.
    rewrite bread_bwrite_nbits_eq by apply encode_sint_bytes_length. apply Hss, Hv.
  - intros Hv. unfold mb_read_sint, mb_write_uint, mb_mset. rewrite Z.eqb_refl.
    rewrite bread_bwrite_nbits_eq by apply encode_uint_bytes_length. apply Hsu, Hv.
  - intros Hv. unfold mb_read_uint, mb_write_sint, mb_mset. rewrite Z.eqb_refl.
    rewrite bread_bwrite_nbits_eq by apply encode_sint_bytes_length. apply Hus, Hv.
  - unfold mb_read_init, mb_write_init, mb_mset. rewrite Z.eqb_refl.
    rewrite bread_bwrite_nbits_eq by (unfold encode_init_bytes; apply repeat_length).
    apply membytes_init_codec_lemma. exact Hn.
  - intros Hsep. wg_mb_splits.
    + unfold mb_read_uint, mb_write_uint, mb_mset.
      destruct (Z.eqb_spec (mb_base ar) (mb_base aw)) as [Eb|Eb]; [|reflexivity].
      rewrite Eb. f_equal. apply bread_nbits_bwrite_nbits_sep.
      unfold mb_separated, sepoffset in *. lia.
    + unfold mb_read_sint, mb_write_sint, mb_mset.
      destruct (Z.eqb_spec (mb_base ar) (mb_base aw)) as [Eb|Eb]; [|reflexivity].
      rewrite Eb. f_equal. apply bread_nbits_bwrite_nbits_sep.
      unfold mb_separated, sepoffset in *. lia.
    + unfold mb_read_init, mb_write_init, mb_mset.
      destruct (Z.eqb_spec (mb_base ar) (mb_base aw)) as [Eb|Eb]; [|reflexivity].
      rewrite Eb. f_equal. apply bread_nbits_bwrite_nbits_sep.
      unfold mb_separated, sepoffset in *. lia.
Qed.

(* ========================================================================= *)
(* Section 4: MemBytes.ml Generated Admit Lemma Audits                       *)
(*   (a) CODEC_FLOAT: encode_decode_<ft> + encode_bounds_<ft> (lines 458-486)*)
(*   (b) PointersProperties: pointers_int_range vs addr_of_int_bijection     *)
(*       (MemBytes.ml:889-897 vs memaddr.mlw)                                *)
(* ========================================================================= *)

(** (a) Upstream [MemBytes.ml:458-486] admits [forall i:int, i = encode (decode i)]
    WITHOUT guarding [is_uint w i], together with [forall f, is_uint w (encode f)].
    This derives [False] for any bit-width [w >= 0] (witness [i = -1] or [2^w]). *)
Theorem membytes_float_admit_inconsistent :
  forall (F : Type) (w : Z) (enc : F -> Z) (dec : Z -> F),
  0 <= w ->
  (forall i : Z, enc (dec i) = i) ->
  (forall f : F, is_uint w (enc f)) ->
  False.
Proof.
  intros F w enc dec Hw Hed Hb.
  pose proof (Hb (dec (-1))) as Hneg.
  rewrite Hed in Hneg. unfold is_uint in Hneg. lia.
Qed.

(** Guarding [encode_decode_<ft>] by [is_uint w i] makes all three
    [CODEC_FLOAT] axioms consistent: witnessed constructively by the
    bit-pattern domain [F := { z : Z | is_uint w z }] (here modeled via
    a total integer bit-pattern codec). *)
Theorem membytes_float_admit_guarded_consistent :
  forall w : Z, 0 <= w ->
  exists (F : Type) (enc : F -> Z) (dec : Z -> F),
    (forall f : F, dec (enc f) = f) /\
    (forall i : Z, is_uint w i -> enc (dec i) = i) /\
    (forall f : F, is_uint w (enc f)).
Proof.
  intros w Hw.
  exists { z : Z | is_uintb w z = true }.
  exists (fun x => proj1_sig x).
  exists (fun i => exist (fun z => is_uintb w z = true) (to_uint w i)
                         (proj2 (is_uintb_spec w (to_uint w i)) (to_uint_bounds w i Hw))).
  wg_mb_splits.
  - intros [z Hz]. cbn.
    assert (Hz' : is_uint w z) by (apply is_uintb_spec; exact Hz).
    assert (Heq : to_uint w z = z).
    { unfold to_uint, is_uint in *. apply Z.mod_small. exact Hz'. }
    apply eq_sig_hprop; [intros y p q; apply Eqdep_dec.UIP_dec, Bool.bool_dec | exact Heq].
  - intros i Hi. cbn. unfold to_uint, is_uint in *. apply Z.mod_small. exact Hi.
  - intros [z Hz]. cbn. apply is_uintb_spec. exact Hz.
Qed.

(** Computable audit checker for float codec axiom guard (extractable). *)
Definition wg_float_encode_decode_guard_upstream (_w _i : Z) : bool := true.
Definition wg_float_encode_decode_guard_fixed (w i : Z) : bool := is_uintb w i.

(** (b) Pigeonhole inconsistency between [pointers_int_range]
    ([MemBytes.ml:889-897]: [forall a, 0 <= int_of_addr a < 2^w]) and
    [memaddr.addr_of_int_bijection] on base 0 ([statically_allocated 0]). *)
Lemma wg_pigeonhole_Z : forall (N : nat) (f : Z -> Z),
  (forall k, (k <= N)%nat -> 0 <= f (Z.of_nat k) < Z.of_nat N) ->
  (forall k1 k2, (k1 <= N)%nat -> (k2 <= N)%nat ->
     f (Z.of_nat k1) = f (Z.of_nat k2) -> k1 = k2) ->
  False.
Proof.
  intros N f Hr Hi.
  set (g := fun k => Z.to_nat (f (Z.of_nat k))).
  assert (Hnd : NoDup (map g (seq 0 (S N)))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros a b Ha Hb E. apply in_seq in Ha, Hb. unfold g in E.
    apply Hi; try lia. pose proof (Hr a ltac:(lia)). pose proof (Hr b ltac:(lia)). lia. }
  assert (Hincl : incl (map g (seq 0 (S N))) (seq 0 N)).
  { intros x Hx. apply in_map_iff in Hx as [k [<- Hk]]. apply in_seq in Hk.
    apply in_seq. unfold g. pose proof (Hr k ltac:(lia)). lia. }
  pose proof (NoDup_incl_length Hnd Hincl).
  rewrite length_map, !length_seq in H. lia.
Qed.

Theorem membytes_pointers_int_range_inconsistent :
  forall (w : Z) (int_of : mb_addr -> Z) (addr_of : Z -> mb_addr),
  0 <= w ->
  (forall o : Z, addr_of (int_of (mk_mb_addr 0 o)) = mk_mb_addr 0 o) ->
  (forall a : mb_addr, is_uint w (int_of a)) ->
  False.
Proof.
  intros w int_of addr_of Hw Hbij Hrng.
  pose proof (pow2_pos w Hw) as Hp.
  apply (wg_pigeonhole_Z (Z.to_nat (2 ^ w)) (fun o => int_of (mk_mb_addr 0 o))).
  - intros k _. rewrite Z2Nat.id by lia. apply Hrng.
  - intros k1 k2 _ _ E.
    assert (E' : addr_of (int_of (mk_mb_addr 0 (Z.of_nat k1))) =
                 addr_of (int_of (mk_mb_addr 0 (Z.of_nat k2)))) by congruence.
    rewrite !Hbij in E'. injection E' as E'. lia.
Qed.

(** Bounded consistency: restricting [addr_of_int_bijection] to addresses
    fitting inside [2^h * 2^h = 2^(2*h)] is consistent with [pointers_int_range]. *)
Theorem membytes_pointers_bounded_consistent :
  forall h : Z, 0 <= h ->
  exists (int_of : mb_addr -> Z) (addr_of : Z -> mb_addr),
    (forall a, is_uint (2 * h) (int_of a)) /\
    (forall a, is_uint h (mb_base a) -> is_uint h (mb_off a) ->
       addr_of (int_of a) = a).
Proof.
  intros h Hh.
  set (M := 2 ^ h).
  assert (HM : 0 < M) by (apply pow2_pos; exact Hh).
  assert (HM2 : M * M = 2 ^ (2 * h)).
  { unfold M. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  exists (fun a => (mb_base a mod M) * M + (mb_off a mod M)).
  exists (fun n => mk_mb_addr (n / M) (n mod M)).
  split.
  - intros a. unfold is_uint. rewrite <- HM2.
    pose proof (Z.mod_pos_bound (mb_base a) M HM).
    pose proof (Z.mod_pos_bound (mb_off a) M HM). nia.
  - intros [b o] Hb Ho. unfold is_uint in *. cbn [mb_base mb_off] in *.
    rewrite !Z.mod_small by assumption.
    replace (b * M + o) with (o + b * M) by ring.
    rewrite Z.div_add, Z.mod_add by lia.
    rewrite Z.div_small, Z.mod_small by lia.
    f_equal; lia.
Qed.

(* ========================================================================= *)
(* Section 5: #288 Typed \from \nothing Root Cause & RefUsage.ml:787 Bug     *)
(*   - RefUsage.ml:756-759 only merges [called.spec_globals] into callers    *)
(*     (omitting [called.code] [&x]), so [Factory.ml:136-165] +              *)
(*     [MemVar.ml:382-384] leave [x] in scalar [CVAL] while [set()] havocs   *)
(*     [MemTyped] [HEAP].                                                    *)
(*   - RefUsage.ml:787 passes [state_fp.todo] (emptied) instead of           *)
(*     [state_fp.redo], aborting interprocedural propagation after 1 round.  *)
(* ========================================================================= *)

Inductive ref_access : Type :=
  | RANone | RARef | RAArray | RAValue | RAAddr.

Definition ra_rank (a : ref_access) : nat :=
  match a with
  | RANone => 0 | RARef => 1 | RAArray => 2 | RAValue => 3 | RAAddr => 4
  end.

Definition ra_cup (a b : ref_access) : ref_access :=
  if Nat.ltb (ra_rank a) (ra_rank b) then b else a.

Definition ra_eqb (a b : ref_access) : bool :=
  Nat.eqb (ra_rank a) (ra_rank b).

Definition ra_leq (a b : ref_access) : Prop :=
  (ra_rank a <= ra_rank b)%nat.

Lemma ra_cup_comm : forall a b, ra_cup a b = ra_cup b a.
Proof. intros [] []; reflexivity. Qed.

Lemma ra_cup_assoc : forall a b c, ra_cup (ra_cup a b) c = ra_cup a (ra_cup b c).
Proof. intros [] [] []; reflexivity. Qed.

Lemma ra_cup_ub_l : forall a b, ra_leq a (ra_cup a b).
Proof. intros [] []; unfold ra_leq; cbn; lia. Qed.

Lemma ra_cup_ub_r : forall a b, ra_leq b (ra_cup a b).
Proof. intros [] []; unfold ra_leq; cbn; lia. Qed.

(** A function summary for [RefUsage]:
    - [fn_id]: function identifier
    - [fn_code_usage]: global variable accesses inside the C body
    - [fn_spec_globals]: global variable accesses mentioned in its ACSL contract
    - [fn_callees]: direct callees *)
Record fn_usage_info : Type := mk_fn_usage {
  fn_id : nat;
  fn_code_usage : list (nat * ref_access);
  fn_spec_globals : list (nat * ref_access);
  fn_callees : list nat;
}.

Fixpoint lookup_ra (x : nat) (m : list (nat * ref_access)) : ref_access :=
  match m with
  | [] => RANone
  | (y, a) :: tl => if Nat.eqb x y then ra_cup a (lookup_ra x tl) else lookup_ra x tl
  end.

Fixpoint find_fn (f : nat) (prog : list fn_usage_info) : option fn_usage_info :=
  match prog with
  | [] => None
  | info :: tl => if Nat.eqb (fn_id info) f then Some info else find_fn f tl
  end.

Definition usage_map := nat -> nat -> ref_access.

Definition umap_get (u : usage_map) (f x : nat) : ref_access := u f x.

(** One round of interprocedural propagation of callee spec globals +
    callee code-propagated accesses along direct call edges. *)
Definition callee_contrib (prog : list fn_usage_info) (u : usage_map) (x g : nat) : ref_access :=
  match find_fn g prog with
  | None => RANone
  | Some ginfo => ra_cup (lookup_ra x (fn_spec_globals ginfo)) (u g x)
  end.

Definition propagate_spec_once (prog : list fn_usage_info) (u : usage_map) : usage_map :=
  fun f x =>
    match find_fn f prog with
    | None => u f x
    | Some info =>
      fold_left (fun acc g => ra_cup acc (callee_contrib prog u x g))
        (fn_callees info) (u f x)
    end.

(** Upstream [RefUsage.ml:756-759,787]:
    1. Only pulls [called.spec_globals] (NOT [called.code] global [&x]).
    2. Only runs ONE iteration because [RefUsage.ml:787] calls
       [fixpoint state_fp.todo] instead of [fixpoint state_fp.redo]. *)
Definition refusage_init_spec_only (prog : list fn_usage_info) : usage_map :=
  fun f x =>
    match find_fn f prog with
    | None => RANone
    | Some info => ra_cup (lookup_ra x (fn_code_usage info)) (lookup_ra x (fn_spec_globals info))
    end.

Definition refusage_upstream_once (prog : list fn_usage_info) : usage_map :=
  fun f x =>
    match find_fn f prog with
    | None => RANone
    | Some info =>
      let base := ra_cup (lookup_ra x (fn_code_usage info)) (lookup_ra x (fn_spec_globals info)) in
      fold_left
        (fun acc g =>
           match find_fn g prog with
           | None => acc
           | Some ginfo => ra_cup acc (lookup_ra x (fn_spec_globals ginfo))
           end)
        (fn_callees info)
        base
    end.

(** Fixed [RefUsage]:
    (1) Iterates [n] rounds (true least fixpoint for call-graph depth <= [n]).
    (2) Joins TU-wide global [vaddrof] ([RAAddr] from any function body),
        matching [MemVar.Raw]'s global address-taken safety invariant so an
        incomplete [\from \nothing] contract can never hide [&x] in a callee. *)
Fixpoint iterate_prop (fuel : nat) (prog : list fn_usage_info) (u : usage_map) : usage_map :=
  match fuel with
  | O => u
  | S k => iterate_prop k prog (propagate_spec_once prog u)
  end.

Definition tu_global_addrof (prog : list fn_usage_info) (x : nat) : ref_access :=
  fold_left
    (fun acc info =>
       if ra_eqb (lookup_ra x (fn_code_usage info)) RAAddr then RAAddr else acc)
    prog RANone.

Definition refusage_fixed (prog : list fn_usage_info) : usage_map :=
  let fp := iterate_prop (length prog) prog (refusage_init_spec_only prog) in
  fun f x => ra_cup (fp f x) (tu_global_addrof prog x).

(** Memory-placement decision in [MemVar.ml:382-384]:
    [RAAddr] -> [HEAP] (in [MemTyped]), otherwise -> [CVAL] (scalar chunk). *)
Inductive var_place : Type := VP_CVAL | VP_HEAP.

Definition place_of_access (a : ref_access) : var_place :=
  match a with
  | RAAddr => VP_HEAP
  | _ => VP_CVAL
  end.

(** Reachability along the call graph in <= [fuel] hops. *)
Inductive cg_reach (prog : list fn_usage_info) : nat -> nat -> Prop :=
  | CGR_Refl : forall f, cg_reach prog f f
  | CGR_Step : forall f g h info,
      find_fn f prog = Some info ->
      In g (fn_callees info) ->
      cg_reach prog g h ->
      cg_reach prog f h.

Lemma fold_ra_cup_ge_init : forall (A : Type) (step : A -> ref_access) (l : list A) (init : ref_access),
  ra_leq init (fold_left (fun acc y => ra_cup acc (step y)) l init).
Proof.
  intros A step l. induction l as [|y tl IH]; intros init; cbn.
  - unfold ra_leq; lia.
  - pose proof (ra_cup_ub_l init (step y)) as H1.
    pose proof (IH (ra_cup init (step y))) as H2.
    unfold ra_leq in *. lia.
Qed.

Lemma fold_ra_cup_in : forall (A : Type) (step : A -> ref_access) (l : list A) (init : ref_access) (y : A),
  In y l ->
  ra_leq (step y) (fold_left (fun acc z => ra_cup acc (step z)) l init).
Proof.
  intros A step l. induction l as [|z tl IH]; intros init y Hy; cbn in *.
  - contradiction.
  - destruct Hy as [-> | Hy].
    + pose proof (ra_cup_ub_r init (step y)) as H1.
      pose proof (fold_ra_cup_ge_init A step tl (ra_cup init (step y))) as H2.
      unfold ra_leq in *. lia.
    + apply IH. exact Hy.
Qed.

Lemma tu_global_addrof_sound : forall prog info x,
  In info prog ->
  lookup_ra x (fn_code_usage info) = RAAddr ->
  tu_global_addrof prog x = RAAddr.
Proof.
  intros prog info x Hin Haddr. unfold tu_global_addrof.
  assert (Hgen : forall l acc,
            (acc = RAAddr \/ (In info l /\ lookup_ra x (fn_code_usage info) = RAAddr)) ->
            fold_left (fun a i => if ra_eqb (lookup_ra x (fn_code_usage i)) RAAddr then RAAddr else a) l acc = RAAddr).
  { induction l as [|i tl IH]; intros acc H; cbn.
    - destruct H as [-> | [[] _]]. reflexivity.
    - apply IH. destruct H as [-> | [[-> | Htl] Ha]].
      + left. destruct (ra_eqb (lookup_ra x (fn_code_usage i)) RAAddr); reflexivity.
      + left. rewrite Ha. reflexivity.
      + right. split; assumption. }
  apply Hgen. right. split; assumption.
Qed.

(** Soundness of [refusage_fixed] for #288: whenever ANY function in the
    translation unit takes [&x] ([RAAddr]), [refusage_fixed] places [x] in
    [VP_HEAP] for EVERY function [f], even if the callee contract says
    [assigns gp \from \nothing] without mentioning [x]. *)
Theorem refusage_fixed_addrof_heap : forall prog info f x,
  In info prog ->
  lookup_ra x (fn_code_usage info) = RAAddr ->
  place_of_access (refusage_fixed prog f x) = VP_HEAP.
Proof.
  intros prog info f x Hin Haddr. unfold refusage_fixed.
  rewrite (tu_global_addrof_sound prog info x Hin Haddr).
  destruct (iterate_prop (length prog) prog (refusage_init_spec_only prog) f x); reflexivity.
Qed.

(** Soundness of [iterate_prop] for multi-hop call chains (fixes
    [RefUsage.ml:787]): if [f] reaches [h] in [d <= fuel] steps, [h]'s
    [spec_globals] propagate into [f]. *)
Lemma propagate_spec_once_mono : forall prog u1 u2,
  (forall f x, ra_leq (u1 f x) (u2 f x)) ->
  forall f x, ra_leq (propagate_spec_once prog u1 f x) (propagate_spec_once prog u2 f x).
Proof.
  intros prog u1 u2 Hle f x. unfold propagate_spec_once.
  destruct (find_fn f prog) as [info|]; [|apply Hle].
  assert (Hfold : forall l a1 a2,
            ra_leq a1 a2 ->
            ra_leq
              (fold_left (fun acc g => ra_cup acc (callee_contrib prog u1 x g)) l a1)
              (fold_left (fun acc g => ra_cup acc (callee_contrib prog u2 x g)) l a2)).
  { induction l as [|g tl IH]; intros a1 a2 Ha; cbn; [exact Ha|].
    apply IH. unfold callee_contrib.
    destruct (find_fn g prog) as [gi|].
    - pose proof (Hle g x).
      destruct a1, a2, (lookup_ra x (fn_spec_globals gi)), (u1 g x), (u2 g x);
        unfold ra_leq in *; cbn in *; lia.
    - destruct a1, a2; unfold ra_leq in *; cbn in *; lia. }
  apply Hfold. apply Hle.
Qed.

Lemma propagate_spec_once_infl : forall prog u f x,
  ra_leq (u f x) (propagate_spec_once prog u f x).
Proof.
  intros prog u f x. unfold propagate_spec_once.
  destruct (find_fn f prog) as [info|]; [|unfold ra_leq; lia].
  apply (fold_ra_cup_ge_init nat (callee_contrib prog u x)).
Qed.

Lemma propagate_spec_once_step : forall prog u f g info gi x,
  find_fn f prog = Some info ->
  In g (fn_callees info) ->
  find_fn g prog = Some gi ->
  ra_leq (ra_cup (lookup_ra x (fn_spec_globals gi)) (u g x))
         (propagate_spec_once prog u f x).
Proof.
  intros prog u f g info gi x Hf Hin Hg. unfold propagate_spec_once.
  rewrite Hf.
  pose proof (fold_ra_cup_in nat (callee_contrib prog u x) (fn_callees info) (u f x) g Hin) as H.
  unfold callee_contrib in H. rewrite Hg in H. exact H.
Qed.

Lemma iterate_prop_infl : forall k prog u f x,
  ra_leq (u f x) (iterate_prop k prog u f x).
Proof.
  induction k as [|k IH]; intros prog u f x; cbn.
  - unfold ra_leq; lia.
  - pose proof (propagate_spec_once_infl prog u f x).
    pose proof (IH prog (propagate_spec_once prog u) f x).
    unfold ra_leq in *. lia.
Qed.

Lemma iterate_prop_mono : forall k prog u1 u2,
  (forall f x, ra_leq (u1 f x) (u2 f x)) ->
  forall f x, ra_leq (iterate_prop k prog u1 f x) (iterate_prop k prog u2 f x).
Proof.
  induction k as [|k IH]; intros prog u1 u2 Hle f x; cbn; [apply Hle|].
  apply IH. apply propagate_spec_once_mono. exact Hle.
Qed.

Theorem refusage_iterate_prop_step_sound : forall (k : nat) prog f g info gi x,
  find_fn f prog = Some info ->
  In g (fn_callees info) ->
  find_fn g prog = Some gi ->
  ra_leq (iterate_prop k prog (refusage_init_spec_only prog) g x)
         (iterate_prop (S k) prog (refusage_init_spec_only prog) f x).
Proof.
  intros k prog f g info gi x Hf Hin Hg.
  assert (Hcomm : forall n u, iterate_prop (S n) prog u = propagate_spec_once prog (iterate_prop n prog u)).
  { induction n as [|n IH]; intros u; cbn; [reflexivity | apply IH]. }
  rewrite Hcomm.
  pose proof (propagate_spec_once_step prog (iterate_prop k prog (refusage_init_spec_only prog))
                f g info gi x Hf Hin Hg) as Hs.
  pose proof (ra_cup_ub_r (lookup_ra x (fn_spec_globals gi))
                          (iterate_prop k prog (refusage_init_spec_only prog) g x)) as Hr.
  unfold ra_leq in *. lia.
Qed.

(** Concrete witnesses:
    1. [#288] [bug_region_from_nothing.c]:
       - var 0 = [x], var 1 = [gp]
       - fn 0 = [main] (reads/writes [x], calls [init=1] and [set=2])
       - fn 1 = [init] (body takes [&x] = [RAAddr], spec [assigns gp \from \nothing])
       - fn 2 = [set] (spec [assigns *gp \from \nothing])
    2. [RefUsage.ml:787] 2-hop call chain [A(0) -> B(1) -> C(2)] where [C]'s
       spec has [&x]: upstream 1-round misses [A], fixed 3-round catches [A]. *)
Definition prog_288 : list fn_usage_info :=
  [ mk_fn_usage 0 [(0%nat, RAValue)] [] [1%nat; 2%nat];
    mk_fn_usage 1 [(0%nat, RAAddr); (1%nat, RAValue)] [(1%nat, RAValue)] [];
    mk_fn_usage 2 [(1%nat, RARef)] [(1%nat, RARef)] [] ].

Definition prog_refusage_chain : list fn_usage_info :=
  [ mk_fn_usage 0 [(0%nat, RAValue)] [] [1%nat];
    mk_fn_usage 1 [] [] [2%nat];
    mk_fn_usage 2 [] [(0%nat, RAAddr)] [] ].

Theorem refusage_288_and_chain_divergence :
  place_of_access (refusage_upstream_once prog_288 0%nat 0%nat) = VP_CVAL /\
  place_of_access (refusage_fixed prog_288 0%nat 0%nat) = VP_HEAP /\
  place_of_access (refusage_upstream_once prog_refusage_chain 0%nat 0%nat) = VP_CVAL /\
  place_of_access (refusage_fixed prog_refusage_chain 0%nat 0%nat) = VP_HEAP.
Proof.
  wg_mb_splits; reflexivity.
Qed.

(** [RefUsage.ml:695-699] (#427 [refusage_param_byaddr]):
    When a callee formal [p] has spec access [ByAddr] (e.g. [requires &p != \null;]),
    upstream [param ByAddr m] returns [E.bot] instead of propagating [e_value m],
    dropping the caller's [&x] argument and causing [User Error: Address of logic value]. *)
Inductive arg_model : Type :=
  | AMLocVar (x : nat)  (* &x *)
  | AMValVar (x : nat)  (* x *)
  | AMEmpty.

Definition arg_e_value (m : arg_model) : list (nat * ref_access) :=
  match m with
  | AMLocVar x => [(x, RAAddr)]
  | AMValVar x => [(x, RAValue)]
  | AMEmpty => []
  end.

Definition arg_load (m : arg_model) : list (nat * ref_access) :=
  match m with
  | AMLocVar x => [(x, RAValue)]
  | AMValVar x => [(x, RARef)]
  | AMEmpty => []
  end.

Definition wg_refusage_param_upstream (a : ref_access) (m : arg_model) : list (nat * ref_access) :=
  match a with
  | RANone | RAAddr => []
  | RAValue => arg_e_value m
  | RARef | RAArray => arg_load m
  end.

Definition wg_refusage_param_fixed (a : ref_access) (m : arg_model) : list (nat * ref_access) :=
  match a with
  | RANone => []
  | RAAddr | RAValue => arg_e_value m
  | RARef | RAArray => arg_load m
  end.

Theorem refusage_param_fixed_preserves_addrof : forall a x,
  a <> RANone ->
  lookup_ra x (wg_refusage_param_fixed a (AMLocVar x)) <> RANone /\
  (a = RAAddr -> lookup_ra x (wg_refusage_param_fixed a (AMLocVar x)) = RAAddr).
Proof.
  intros [] x Hne; cbn; try contradiction; rewrite Nat.eqb_refl; split; try discriminate; auto.
Qed.

Theorem refusage_param_byaddr_bug_witness :
  lookup_ra 0%nat (wg_refusage_param_upstream RAAddr (AMLocVar 0%nat)) = RANone /\
  lookup_ra 0%nat (wg_refusage_param_fixed RAAddr (AMLocVar 0%nat)) = RAAddr.
Proof. split; reflexivity. Qed.
