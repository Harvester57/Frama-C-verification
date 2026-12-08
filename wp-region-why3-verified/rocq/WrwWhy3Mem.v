(** * WrwWhy3Mem: a model of the WP Why3 theories memaddr, memory, membytes

    Frama-C 35.0~~dev (commit 438c6df4c2),
    [plugins/wp/share/why3/frama_c_wp/{memaddr,memory,membytes_le,membytes_be}.mlw].

    - Section 1 (memaddr): addresses, [valid_rw] / [valid_rd] /
      [valid_obj] / [invalid] / [included] / [separated] as in the
      theory, with boolean deciders; the Why3 lemmas of the theory; a
      model of every axiom ([addr_le_def], [addr_lt_def],
      [addr_le_bool_def], [addr_lt_bool_def], [addr_of_null],
      [addr_of_int_bijection], [table_to_offset_zero],
      [table_to_offset_monotonic]) in which the unproved lemma
      [valid_pointers_are_statically_allocated] also holds; and the
      pigeonhole argument showing that [addr_of_int_bijection] is
      inconsistent with the [pointers_int_range] lemma that
      [MemBytes.ml] admits in the Machine integer model.
    - Section 2 (memory): [eqmem] and the address-level [memcpy], with the
      five lemmas of the theory.
    - Section 3 (membytes): the byte codec (little and big endian share
      [decode_uintN] / [encode_uintN]; the big-endian theory reverses the
      byte positions in [bread_Nbits] / [bwrite_Nbits]), the block-level
      [to_seq] / [bwrite_seq] / [memcpy], the upstream [memcpy] (an end
      index passed where a length is expected) and the fixed one. *)

From Stdlib Require Import ZArith Lia Bool List Cantor.
Import ListNotations.
Open Scope Z_scope.

Ltac splits := repeat match goal with |- _ /\ _ => split | |- _ <-> _ => split end.

(* ========================================================================= *)
(* Section 1: memaddr                                                        *)
(* ========================================================================= *)

Record addr : Type := mkaddr { base : Z; offset : Z }.
Definition malloc : Type := Z -> Z.
Definition null : addr := mkaddr 0 0.
Definition shift (p : addr) (k : Z) : addr := mkaddr (base p) (offset p + k).

Definition addr_eqb (p q : addr) : bool := Z.eqb (base p) (base q) && Z.eqb (offset p) (offset q).

Lemma addr_eqb_spec : forall p q, addr_eqb p q = true <-> p = q.
Proof.
  intros [b1 o1] [b2 o2]. unfold addr_eqb. cbn. rewrite andb_true_iff, !Z.eqb_eq.
  split; [intros [-> ->]; reflexivity | intros E; injection E; auto].
Qed.

Definition valid_rw (m : malloc) (p : addr) (n : Z) : Prop :=
  n > 0 -> 0 < base p /\ 0 <= offset p /\ offset p + n <= m (base p).
Definition valid_rd (m : malloc) (p : addr) (n : Z) : Prop :=
  n > 0 -> 0 <> base p /\ 0 <= offset p /\ offset p + n <= m (base p).
Definition valid_obj (m : malloc) (p : addr) : Prop :=
  0 <> base p /\ 0 <= offset p /\ offset p <= m (base p) /\ m (base p) > 0.
Definition invalid (m : malloc) (p : addr) (n : Z) : Prop :=
  n <= 0 \/ base p = 0 \/ m (base p) <= offset p \/ offset p + n <= 0.
Definition included (p : addr) (lp : Z) (q : addr) (lq : Z) : Prop :=
  lp > 0 -> lq >= 0 /\ base p = base q /\ offset q <= offset p /\ offset p + lp <= offset q + lq.
Definition separated (p : addr) (lp : Z) (q : addr) (lq : Z) : Prop :=
  lp <= 0 \/ lq <= 0 \/ base p <> base q \/ offset q + lq <= offset p \/ offset p + lp <= offset q.

Definition separatedb (p : addr) (lp : Z) (q : addr) (lq : Z) : bool :=
  (lp <=? 0) || (lq <=? 0) || negb (Z.eqb (base p) (base q))
  || (offset q + lq <=? offset p) || (offset p + lp <=? offset q).

Definition includedb (p : addr) (lp : Z) (q : addr) (lq : Z) : bool :=
  negb (lp >? 0) || ((lq >=? 0) && Z.eqb (base p) (base q)
                     && (offset q <=? offset p) && (offset p + lp <=? offset q + lq)).

Definition valid_rwb (m : malloc) (p : addr) (n : Z) : bool :=
  negb (n >? 0) || ((0 <? base p) && (0 <=? offset p) && (offset p + n <=? m (base p))).

Theorem separatedb_spec : forall p lp q lq, separatedb p lp q lq = true <-> separated p lp q lq.
Proof.
  intros. unfold separatedb, separated. rewrite !orb_true_iff, negb_true_iff, !Z.leb_le, Z.eqb_neq. tauto.
Qed.

Theorem includedb_spec : forall p lp q lq, includedb p lp q lq = true <-> included p lp q lq.
Proof.
  intros. unfold includedb, included. rewrite orb_true_iff, negb_true_iff, !andb_true_iff,
    Z.gtb_ltb, Z.geb_le, Z.ltb_ge, !Z.leb_le, Z.eqb_eq. lia.
Qed.

Theorem valid_rwb_spec : forall m p n, valid_rwb m p n = true <-> valid_rw m p n.
Proof.
  intros. unfold valid_rwb, valid_rw. rewrite orb_true_iff, negb_true_iff, !andb_true_iff,
    Z.gtb_ltb, Z.ltb_ge, Z.ltb_lt, !Z.leb_le. lia.
Qed.

(** The Why3-proved lemmas of [memaddr.mlw]: [valid_rw_rd],
    [valid_string], [separated_1], [separated_included], [included_trans],
    [separated_trans], [separated_sym]. *)
Theorem memaddr_lemmas :
  (forall m p n, valid_rw m p n -> valid_rd m p n) /\
  (forall m p, base p < 0 -> 0 <= offset p < m (base p) -> valid_rd m p 1 /\ ~ valid_rw m p 1) /\
  (forall p q lp lq i j, separated p lp q lq -> offset p <= i < offset p + lp ->
     offset q <= j < offset q + lq -> mkaddr (base p) i <> mkaddr (base q) j) /\
  (forall p q lp lq, lp > 0 -> lq > 0 -> separated p lp q lq -> included p lp q lq -> False) /\
  (forall p q r lp lq lr, included p lp q lq -> included q lq r lr -> included p lp r lr) /\
  (forall p q r lp lq lr, included p lp q lq -> separated q lq r lr -> separated p lp r lr) /\
  (forall p q lp lq, separated p lp q lq <-> separated q lq p lp).
Proof.
  unfold valid_rw, valid_rd, separated, included. splits.
  - intros m p n H Hn. specialize (H Hn). lia.
  - intros m p Hb Ho. split; [intros _; lia | intros H; specialize (H ltac:(lia)); lia].
  - intros p q lp lq i j H Hi Hj E. injection E as E1 E2. lia.
  - intros p q lp lq Hp Hq Hs Hi. specialize (Hi Hp). lia.
  - intros p q r lp lq lr H1 H2 Hp. specialize (H1 Hp).
    assert (lq > 0) by lia. specialize (H2 ltac:(lia)). lia.
  - intros p q r lp lq lr H1 H2.
    destruct (Z.le_gt_cases lp 0) as [Hp|Hp]; [left; exact Hp|].
    specialize (H1 ltac:(lia)). lia.
  - intros p q lp lq. lia.
Qed.

(** A model of the memaddr axioms. Address order: lexicographic. *)
Definition addr_le (p q : addr) : Prop := base p < base q \/ (base p = base q /\ offset p <= offset q).
Definition addr_lt (p q : addr) : Prop := base p < base q \/ (base p = base q /\ offset p < offset q).
Definition addr_le_bool (p q : addr) : bool := (base p <? base q) || (Z.eqb (base p) (base q) && (offset p <=? offset q)).
Definition addr_lt_bool (p q : addr) : bool := (base p <? base q) || (Z.eqb (base p) (base q) && (offset p <? offset q)).

(** Every base is statically allocated; [int_of_addr] is an injection
    of [Z * Z] into [Z] (Cantor pairing of the zig-zag codes). *)
Definition static_malloc (b : Z) : Z := 1.
Definition statically_allocated (b : Z) : Prop := b = 0 \/ static_malloc b > 0.

Definition zz (z : Z) : nat := Z.to_nat (if 0 <=? z then 2 * z else - 2 * z - 1).
Definition unzz (n : nat) : Z :=
  let z := Z.of_nat n in if Z.even z then z / 2 else - ((z + 1) / 2).

Lemma unzz_zz : forall z, unzz (zz z) = z.
Proof.
  intros z. unfold unzz, zz. destruct (Z.leb_spec 0 z) as [H|H]; rewrite Z2Nat.id by lia; cbv zeta.
  - assert (E : Z.even (2 * z) = true) by (apply Z.even_spec; exists z; ring).
    rewrite E, Z.mul_comm, Z.div_mul by lia. reflexivity.
  - assert (E : Z.even (- 2 * z - 1) = false).
    { apply Bool.not_true_iff_false. rewrite Z.even_spec. intros [k Hk]. lia. }
    rewrite E. replace (- 2 * z - 1 + 1) with ((- z) * 2) by ring. rewrite Z.div_mul by lia. lia.
Qed.

Definition int_of_addr (p : addr) : Z := Z.of_nat (Cantor.to_nat (zz (base p), zz (offset p))).
Definition addr_of_int (n : Z) : addr :=
  let '(a, b) := Cantor.of_nat (Z.to_nat n) in mkaddr (unzz a) (unzz b).

Definition table : Type := unit.
Definition table_of_base (_ : Z) : table := tt.
Definition table_to_offset (_ : table) (o : Z) : Z := o.

Theorem memaddr_axioms_model :
  (forall p q, base p = base q -> (addr_le p q <-> offset p <= offset q)) /\
  (forall p q, base p = base q -> (addr_lt p q <-> offset p < offset q)) /\
  (forall p q, addr_le p q <-> addr_le_bool p q = true) /\
  (forall p q, addr_lt p q <-> addr_lt_bool p q = true) /\
  int_of_addr null = 0 /\
  (forall p, statically_allocated (base p) -> addr_of_int (int_of_addr p) = p) /\
  (forall t, table_to_offset t 0 = 0) /\
  (forall t o1 o2, o1 <= o2 <-> table_to_offset t o1 <= table_to_offset t o2) /\
  (forall a m n, n > 0 -> valid_rd m a n -> statically_allocated (base a)).
Proof.
  unfold addr_le, addr_lt, addr_le_bool, addr_lt_bool. splits; intros.
  all: try (rewrite ?orb_true_iff, ?andb_true_iff, ?Z.ltb_lt, ?Z.leb_le, ?Z.eqb_eq in *; lia).
  all: try reflexivity.
  all: try (right; unfold static_malloc; lia).
  destruct p as [b o]. unfold addr_of_int, int_of_addr. cbn [base offset].
  rewrite Nat2Z.id, Cantor.cancel_of_to, !unzz_zz. reflexivity.
Qed.

(** [MemBytes.ml] admits [pointers_int_range]: in the Machine integer
    model every [int_of_addr a] lies in [[0, 2^64)]. With
    [addr_of_int_bijection] on base [0] (statically allocated by
    definition) the [2^64 + 1] addresses [{0, k}] would need pairwise
    distinct codes in a set of size [2^64]: no interpretation satisfies
    both. *)
Lemma pigeonhole_Z : forall (N : nat) (f : Z -> Z),
  (forall k, (k <= N)%nat -> 0 <= f (Z.of_nat k) < Z.of_nat N) ->
  (forall k1 k2, (k1 <= N)%nat -> (k2 <= N)%nat -> f (Z.of_nat k1) = f (Z.of_nat k2) -> k1 = k2) ->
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
  pose proof (NoDup_incl_length Hnd Hincl). rewrite length_map, !length_seq in H. lia.
Qed.

Theorem memaddr_machine_range_inconsistent :
  forall (int_of : addr -> Z) (addr_of : Z -> addr),
  (forall p, statically_allocated (base p) -> addr_of (int_of p) = p) ->
  (forall a, 0 <= int_of a < 2 ^ 64) ->
  False.
Proof.
  intros int_of addr_of Hb Hr.
  apply (pigeonhole_Z (Z.to_nat (2 ^ 64)) (fun k => int_of (mkaddr 0 k))).
  - intros k _. rewrite Z2Nat.id by lia. apply Hr.
  - intros k1 k2 _ _ E.
    assert (E' : addr_of (int_of (mkaddr 0 (Z.of_nat k1))) = addr_of (int_of (mkaddr 0 (Z.of_nat k2))))
      by (rewrite E; reflexivity).
    rewrite !Hb in E' by (left; reflexivity). injection E' as E'. lia.
Qed.

(* ========================================================================= *)
(* Section 2: memory (address-level maps)                                    *)
(* ========================================================================= *)

Section AddrMaps.
Variable A : Type.

Definition amap : Type := addr -> A.
Definition aset (m : amap) (p : addr) (v : A) : amap := fun q => if addr_eqb q p then v else m q.

Definition eqmem (m1 m2 : amap) (p : addr) (n : Z) : Prop :=
  forall q, included q 1 p n -> m1 q = m2 q.

Definition amemcpy (m0 : amap) (a0 : addr) (m1 : amap) (a1 : addr) (s : Z) : amap :=
  fun p => if separatedb p 1 a0 s then m0 p else m1 (mkaddr (base a1) (offset a1 - offset a0 + offset p)).

(** [eqmem_single], [eqmem_included], [eqmem_sym], [eqmem_update],
    [eqmem_memcpy]. *)
Theorem memory_lemmas :
  (forall m1 m2 p, eqmem m1 m2 p 1 <-> m1 p = m2 p) /\
  (forall m1 m2 p q a b, included p a q b -> eqmem m1 m2 q b -> eqmem m1 m2 p a) /\
  (forall m1 m2 p a, eqmem m1 m2 p a -> eqmem m2 m1 p a) /\
  (forall m0 v p q n', separated p 1 q n' -> eqmem m0 (aset m0 p v) q n') /\
  (forall m0 m1 p p' q n n', separated p n p' n' -> eqmem m0 (amemcpy m0 p m1 q n) p' n').
Proof.
  unfold eqmem. splits.
  - intros m1 m2 p. split.
    + intros H. apply H. unfold included. destruct p. lia.
    + intros E q Hq. destruct p as [b o], q as [b' o'].
      unfold included in Hq. specialize (Hq ltac:(lia)). cbn in Hq. destruct Hq as (_ & -> & H1 & H2).
      replace o' with o by lia. exact E.
  - intros m1 m2 p q a b Hi He r Hr. apply He. unfold included in *. intros _.
    specialize (Hr ltac:(lia)). destruct (Z.le_gt_cases a 0) as [Ha|Ha]; [lia|].
    specialize (Hi ltac:(lia)). lia.
  - intros m1 m2 p a H q Hq. symmetry. apply H, Hq.
  - intros m0 v p q n' Hs r Hr. unfold aset.
    destruct (addr_eqb r p) eqn:E; [|reflexivity]. apply addr_eqb_spec in E. subst r.
    exfalso. unfold included, separated in *. specialize (Hr ltac:(lia)). lia.
  - intros m0 m1 p p' q n n' Hs r Hr. unfold amemcpy.
    destruct (separatedb r 1 p n) eqn:E; [reflexivity|]. exfalso.
    assert (Hn : ~ separated r 1 p n) by (rewrite <- separatedb_spec; congruence).
    apply Hn. unfold included, separated in *. specialize (Hr ltac:(lia)). lia.
Qed.

End AddrMaps.

(* ========================================================================= *)
(* Section 3: membytes                                                       *)
(* ========================================================================= *)

(** [decode_uintN] / [encode_uintN] (shared by both theories): first list
    element least significant; [encode] uses truncated [div] / [mod]. *)
Fixpoint decode_le (l : list Z) : Z :=
  match l with [] => 0 | b :: tl => b + 256 * decode_le tl end.

Fixpoint encode_le (n : nat) (v : Z) : list Z :=
  match n with O => [] | S k => Z.rem v 256 :: encode_le k (Z.quot v 256) end.

Definition bytes_ok (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Lemma decode_le_bound : forall l, bytes_ok l -> 0 <= decode_le l < 256 ^ Z.of_nat (length l).
Proof.
  induction l as [|b tl IH]; intros H; cbn [decode_le length]; [cbn; lia|]. inversion H; subst.
  specialize (IH H3). rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. nia.
Qed.

Theorem membytes_codec_roundtrip : forall n v l,
  (0 <= v < 256 ^ Z.of_nat n -> decode_le (encode_le n v) = v /\ bytes_ok (encode_le n v)) /\
  (bytes_ok l -> encode_le (length l) (decode_le l) = l).
Proof.
  intros n v l. split.
  - revert v. induction n as [|k IH]; intros v Hv; cbn [encode_le decode_le] in *.
    + split; [lia | constructor].
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hv by lia.
      rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.
      assert (0 <= v / 256 < 256 ^ Z.of_nat k).
      { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
      destruct (IH (v / 256) H) as [E B]. rewrite E. split.
      * pose proof (Z.div_mod v 256). lia.
      * constructor; [apply Z.mod_pos_bound; lia | exact B].
  - induction l as [|b tl IH]; intros H; cbn [encode_le decode_le length]; [reflexivity|]. inversion H; subst.
    pose proof (decode_le_bound tl H3).
    rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.
    replace (b + 256 * decode_le tl) with (b + decode_le tl * 256) by ring.
    rewrite Z.mod_add, Z.div_add, Z.mod_small, Z.div_small by lia. rewrite Z.add_0_l, IH by exact H3.
    reflexivity.
Qed.

(** Blocks, [to_seq], [bwrite_seq]. *)
Definition block : Type := Z -> Z.
Definition bset (b : block) (o v : Z) : block := fun i => if Z.eqb i o then v else b i.

Fixpoint to_seq_n (a : block) (b : Z) (n : nat) : list Z :=
  match n with O => [] | S k => a b :: to_seq_n a (b + 1) k end.

(** [to_seq a b e] = [a[b .. e-1]] ([[]] when [e <= b]). *)
Definition to_seq (a : block) (b e : Z) : list Z := to_seq_n a b (Z.to_nat (e - b)).

Fixpoint bwrite_seq (b : block) (o : Z) (s : list Z) : block :=
  match s with [] => b | h :: tl => bset (bwrite_seq b (o + 1) tl) o h end.

Definition memory : Type := Z -> block.
Definition mset (m : memory) (k : Z) (b : block) : memory := fun i => if Z.eqb i k then b else m i.

(** Upstream [membytes_le.mlw:1548-1552] (identical in the big-endian
    theory): the third argument of [to_seq] is an end index, [size] is a
    length. *)
Definition memcpy_upstream (mt : memory) (pt : addr) (ms : memory) (ps : addr) (size : Z) : memory :=
  mset mt (base pt) (bwrite_seq (mt (base pt)) (offset pt) (to_seq (ms (base ps)) (offset ps) size)).

Definition memcpy_fixed (mt : memory) (pt : addr) (ms : memory) (ps : addr) (size : Z) : memory :=
  mset mt (base pt) (bwrite_seq (mt (base pt)) (offset pt)
         (to_seq (ms (base ps)) (offset ps) (offset ps + size))).

Lemma bwrite_seq_spec : forall s b o i,
  bwrite_seq b o s i = if (o <=? i) && (i <? o + Z.of_nat (length s))
                       then nth (Z.to_nat (i - o)) s 0 else b i.
Proof.
  induction s as [|h tl IH]; intros b o i; cbn [bwrite_seq length].
  - change (Z.of_nat 0) with 0. destruct ((o <=? i) && (i <? o + 0)) eqn:E; [|reflexivity].
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in E. lia.
  - unfold bset. rewrite IH, Nat2Z.inj_succ. destruct (Z.eqb_spec i o) as [->|Hne].
    + rewrite Z.leb_refl, Z.sub_diag. replace (o <? o + Z.succ (Z.of_nat (length tl))) with true
        by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    + destruct (Z.leb_spec (o + 1) i), (Z.leb_spec o i), (Z.ltb_spec i (o + 1 + Z.of_nat (length tl))),
        (Z.ltb_spec i (o + Z.succ (Z.of_nat (length tl)))); cbn [andb]; try lia; try reflexivity.
      replace (Z.to_nat (i - o)) with (S (Z.to_nat (i - (o + 1)))) by lia. reflexivity.
Qed.

Lemma to_seq_n_length : forall n a b, length (to_seq_n a b n) = n.
Proof. induction n; intros; cbn; [reflexivity | rewrite IHn; reflexivity]. Qed.

Lemma to_seq_n_nth : forall n a b k, (k < n)%nat -> nth k (to_seq_n a b n) 0 = a (b + Z.of_nat k).
Proof.
  induction n as [|n IH]; intros a b k Hk; [lia|]. destruct k as [|k]; cbn.
  - f_equal. lia.
  - rewrite IH by lia. f_equal. lia.
Qed.

(** Specification of a block copy of [size] bytes. *)
Definition memcpy_spec (cp : memory -> addr -> memory -> addr -> Z -> memory) : Prop :=
  forall mt pt ms ps size i,
    0 <= size ->
    cp mt pt ms ps size (base pt) i =
      if (offset pt <=? i) && (i <? offset pt + size)
      then ms (base ps) (offset ps + (i - offset pt)) else mt (base pt) i.

Theorem memcpy_fixed_spec : memcpy_spec memcpy_fixed.
Proof.
  intros mt pt ms ps size i Hs. unfold memcpy_fixed, mset. rewrite Z.eqb_refl, bwrite_seq_spec.
  unfold to_seq. rewrite to_seq_n_length. replace (offset ps + size - offset ps) with size by lia.
  rewrite Z2Nat.id by lia.
  destruct ((offset pt <=? i) && (i <? offset pt + size)) eqn:E; [|reflexivity].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in E. rewrite to_seq_n_nth by lia. f_equal. lia.
Qed.

(** The framing lemma that [membytes_*.mlw] states (unproved) for every
    read width, e.g. [read_uint8_copy_sep]: a read separated from the
    written range is unchanged. *)
Definition copy_sep_lemma (cp : memory -> addr -> memory -> addr -> Z -> memory) : Prop :=
  forall mw mc size ar aw ac, separated ar 1 aw size ->
    cp mw aw mc ac size (base ar) (offset ar) = mw (base ar) (offset ar).

Theorem memcpy_fixed_copy_sep : copy_sep_lemma memcpy_fixed.
Proof.
  intros mw mc size ar aw ac Hs. unfold memcpy_fixed, mset.
  destruct (Z.eqb_spec (base ar) (base aw)) as [E|E]; [|reflexivity].
  rewrite E in *. rewrite bwrite_seq_spec. unfold to_seq. rewrite to_seq_n_length.
  destruct ((offset aw <=? offset ar) && (offset ar <? offset aw + Z.of_nat (Z.to_nat (offset ac + size - offset ac)))) eqn:F;
    [|reflexivity].
  exfalso. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in F. unfold separated in Hs. lia.
Qed.
