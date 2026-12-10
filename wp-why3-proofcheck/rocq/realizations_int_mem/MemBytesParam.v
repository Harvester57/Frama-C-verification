(** * MemBytesParam: Endianness- and width-parametric core for [membytes_{le,be}.mlw].

    Proves once, for arbitrary [endian] ([Little] or [Big]) and arbitrary byte
    width [n >= 1], all codec, block read/write, separation, and [memcpy]
    (with the #282 [psrc.offset + size] fix) theorem families instantiated in
    [MemBytesLERealization.v] and [MemBytesBERealization.v].

    Every theorem is strictly [Closed under the global context]. *)

From WpWhy3IntMem Require Import
  IntMemPrelude
  CdivRealization
  CintRealization
  MemAddrRealization
  SequenceRealization.
Open Scope Z_scope.

Module MemBytesParam.
  Import Map.
  Import ComputerDivision.
  Import CintHelpers.

  Inductive endian : Type :=
    | Little
    | Big.

  (* ======================================================================= *)
  (* Section 1: Parametric ValueCodec                                        *)
  (* ======================================================================= *)

  Fixpoint decode_le_raw (s : list Z) : Z :=
    match s with
    | nil => 0
    | b :: tl => b + 256 * decode_le_raw tl
    end.

  Definition decode_uint_p (n : nat) (s : list Z) : Z :=
    if Nat.eqb (List.length s) n then decode_le_raw s else 0.

  Definition decode_sint_p (n : nat) (s : list Z) : Z :=
    to_sint_w (8 * Z.of_nat n) (decode_uint_p n s).

  Fixpoint encode_uint_rec (n : nat) (v : Z) : list Z :=
    match n with
    | O => nil
    | S k => cmod v 256 :: encode_uint_rec k (div v 256)
    end.

  Fixpoint encode_uint_step (v p : Z) (n : nat) : list Z :=
    match n with
    | O => nil
    | S k => cmod (div v p) 256 :: encode_uint_step v (p * 256) k
    end.

  Definition encode_uint_p (n : nat) (v : Z) : list Z :=
    encode_uint_step v 1 n.

  Definition encode_sint_p (n : nat) (v : Z) : list Z :=
    encode_uint_p n (to_uint_w (8 * Z.of_nat n) v).

  Lemma pow2_8n_eq : forall n : nat, 256 ^ Z.of_nat n = 2 ^ (8 * Z.of_nat n).
  Proof.
    intros n. replace 256 with (2 ^ 8) by reflexivity.
    rewrite <- Z.pow_mul_r by lia. reflexivity.
  Qed.

  Lemma encode_uint_step_length : forall n v p,
    List.length (encode_uint_step v p n) = n.
  Proof.
    induction n as [|k IH]; intros v p; cbn; [reflexivity | f_equal; apply IH].
  Qed.

  Lemma encode_uint_p_length : forall n v,
    List.length (encode_uint_p n v) = n.
  Proof. intros n v. unfold encode_uint_p. apply encode_uint_step_length. Qed.

  Lemma encode_sint_p_length : forall n v,
    List.length (encode_sint_p n v) = n.
  Proof. intros n v. unfold encode_sint_p. apply encode_uint_p_length. Qed.

  Lemma encode_uint_step_eq_rec : forall n v p,
    0 <= v -> 0 < p ->
    encode_uint_step v p n = encode_uint_rec n (div v p).
  Proof.
    induction n as [|k IH]; intros v p Hv Hp; cbn; [reflexivity|].
    f_equal. rewrite IH by lia. f_equal.
    unfold div. rewrite Z.quot_div_nonneg with (a := v) (b := p * 256) by lia.
    rewrite Z.quot_div_nonneg with (a := v) (b := p) by lia.
    assert (Hvp : 0 <= v / p) by (apply Z.div_pos; lia).
    rewrite Z.quot_div_nonneg by lia.
    rewrite Z.div_div by lia. reflexivity.
  Qed.

  Lemma encode_uint_p_eq_rec : forall n v,
    0 <= v -> encode_uint_p n v = encode_uint_rec n v.
  Proof.
    intros n v Hv. unfold encode_uint_p.
    rewrite encode_uint_step_eq_rec by lia.
    unfold div. rewrite Z.quot_1_r. reflexivity.
  Qed.

  Lemma decode_le_encode_uint_rec : forall n v,
    0 <= v < 256 ^ Z.of_nat n -> decode_le_raw (encode_uint_rec n v) = v.
  Proof.
    induction n as [|k IH]; intros v Hv; cbn [encode_uint_rec decode_le_raw] in *.
    - lia.
    - rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hv by lia.
      unfold cmod, div.
      rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.
      assert (Hdiv : 0 <= v / 256 < 256 ^ Z.of_nat k).
      { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      rewrite IH by exact Hdiv.
      pose proof (Z.div_mod v 256 ltac:(lia)). lia.
  Qed.

  Theorem decode_uint_encode_uint_p : forall n v,
    (1 <= n)%nat ->
    is_uint_w (8 * Z.of_nat n) v ->
    decode_uint_p n (encode_uint_p n v) = v.
  Proof.
    intros n v Hn Hv. unfold is_uint_w, max_uint_w in Hv.
    unfold decode_uint_p. rewrite encode_uint_p_length, Nat.eqb_refl.
    rewrite encode_uint_p_eq_rec by lia.
    apply decode_le_encode_uint_rec. rewrite pow2_8n_eq. exact Hv.
  Qed.

  Theorem decode_sint_encode_uint_p : forall n v,
    (1 <= n)%nat ->
    is_uint_w (8 * Z.of_nat n) v ->
    decode_sint_p n (encode_uint_p n v) = to_sint_w (8 * Z.of_nat n) v.
  Proof.
    intros n v Hn Hv. unfold decode_sint_p.
    rewrite decode_uint_encode_uint_p by assumption. reflexivity.
  Qed.

  Theorem decode_uint_encode_sint_p : forall n v,
    (1 <= n)%nat ->
    is_sint_w (8 * Z.of_nat n) v ->
    decode_uint_p n (encode_sint_p n v) = to_uint_w (8 * Z.of_nat n) v.
  Proof.
    intros n v Hn Hv. unfold encode_sint_p.
    apply decode_uint_encode_uint_p; [exact Hn|].
    apply is_to_uint_w. lia.
  Qed.

  Theorem decode_sint_encode_sint_p : forall n v,
    (1 <= n)%nat ->
    is_sint_w (8 * Z.of_nat n) v ->
    decode_sint_p n (encode_sint_p n v) = v.
  Proof.
    intros n v Hn Hv. unfold decode_sint_p, encode_sint_p.
    rewrite decode_uint_encode_uint_p by (try exact Hn; apply is_to_uint_w; lia).
    rewrite proj_int_w by lia.
    apply id_sint_w; [lia | exact Hv].
  Qed.

  (* ======================================================================= *)
  (* Section 2: Parametric InitCodec                                         *)
  (* ======================================================================= *)

  Definition encode_init_p (n : nat) (v : bool) : Seq.seq bool :=
    Seq.create v (Z.of_nat n).

  Definition decode_init_p (n : nat) (s : Seq.seq bool) : bool :=
    if Nat.eqb (List.length s) n then fold_right andb true s else false.

  Lemma fold_andb_repeat : forall n v,
    (1 <= n)%nat -> fold_right andb true (List.repeat v n) = v.
  Proof.
    induction n as [|k IH]; intros v Hn; [lia|].
    destruct k as [|k'].
    - cbn. destruct v; reflexivity.
    - change (List.repeat v (S (S k'))) with (v :: List.repeat v (S k')).
      cbn [fold_right]. rewrite IH by lia. destruct v; reflexivity.
  Qed.

  Theorem decode_init_encode_init_p : forall n v,
    (1 <= n)%nat -> decode_init_p n (encode_init_p n v) = v.
  Proof.
    intros n v Hn. unfold decode_init_p, encode_init_p, Seq.create.
    rewrite Nat2Z.id, List.repeat_length, Nat.eqb_refl.
    apply fold_andb_repeat. exact Hn.
  Qed.

  (* ======================================================================= *)
  (* Section 3: Offset & Block RW (Parametric over Little / Big endian)      *)
  (* ======================================================================= *)

  Definition offset_t : Type := Z.

  Definition sepoffset (po lp qo lq : Z) : Prop :=
    qo + lq <= po \/ po + lp <= qo.

  Definition block (A : Type) : Type := map Z A.

  Definition block_ext {A : Type} (b1 b2 : block A) : Prop :=
    forall i : Z, get b1 i = get b2 i.

  Fixpoint bwrite_seq {A : Type} (b : block A) (o : Z) (s : Seq.seq A) : block A :=
    match s with
    | nil => b
    | h :: tl => set (bwrite_seq b (o + 1) tl) o h
    end.

  Definition beq_blocks {A : Type} (b1 b2 : block A) (o l : Z) : Prop :=
    forall i : Z, o <= i < o + l -> get b1 i = get b2 i.

  Fixpoint bread_le {A : Type} (n : nat) (b : block A) (o : Z) : Seq.seq A :=
    match n with
    | O => nil
    | S k => get b o :: bread_le k b (o + 1)
    end.

  Definition bread_p {A : Type} (e : endian) (n : nat) (b : block A) (o : Z) : Seq.seq A :=
    match e with
    | Little => bread_le n b o
    | Big => List.rev (bread_le n b o)
    end.

  Definition bwrite_p {A : Type} (e : endian) (n : nat) (b : block A) (o : Z) (s : Seq.seq A) : block A :=
    if Nat.leb n (List.length s)
    then bwrite_seq b o (match e with Little => List.firstn n s | Big => List.rev (List.firstn n s) end)
    else b.

  Lemma bread_le_ext : forall {A : Type} n (b1 b2 : block A) o,
    (forall i, o <= i < o + Z.of_nat n -> get b1 i = get b2 i) ->
    bread_le n b1 o = bread_le n b2 o.
  Proof.
    intros A n. induction n as [|k IH]; intros b1 b2 o He; cbn; [reflexivity|].
    f_equal; [apply He; lia | apply IH; intros i Hi; apply He; lia].
  Qed.

  Lemma bread_p_ext : forall {A : Type} e n (b1 b2 : block A) o,
    block_ext b1 b2 -> bread_p e n b1 o = bread_p e n b2 o.
  Proof.
    intros A e n b1 b2 o He. unfold bread_p.
    destruct e; [|f_equal]; apply bread_le_ext; intros i _; apply He.
  Qed.

  Lemma bwrite_seq_out : forall {A : Type} (s : Seq.seq A) (b : block A) (ow i : Z),
    i < ow \/ ow + Seq.length s <= i ->
    get (bwrite_seq b ow s) i = get b i.
  Proof.
    intros A s. induction s as [|h tl IH]; intros b ow i Hi;
      cbn [bwrite_seq]; unfold Seq.length, WhyList.length in *.
    - reflexivity.
    - cbn [List.length] in Hi.
      rewrite get_set_other by lia.
      apply IH. lia.
  Qed.

  Lemma bread_le_bwrite_seq_eq : forall {A : Type} (s : Seq.seq A) (b : block A) (o : Z),
    bread_le (List.length s) (bwrite_seq b o s) o = s.
  Proof.
    intros A s. induction s as [|h tl IH]; intros b o; cbn [List.length bwrite_seq bread_le].
    - reflexivity.
    - rewrite get_set_same. f_equal.
      rewrite (bread_le_ext (List.length tl) (set (bwrite_seq b (o + 1) tl) o h) (bwrite_seq b (o + 1) tl) (o + 1)).
      + apply IH.
      + intros i Hi. rewrite get_set_other by lia. reflexivity.
  Qed.

  Lemma bread_le_bwrite_seq_sep : forall {A : Type} (nr : nat) (b : block A) (or ow : Z) (s : Seq.seq A),
    sepoffset ow (Seq.length s) or (Z.of_nat nr) ->
    bread_le nr (bwrite_seq b ow s) or = bread_le nr b or.
  Proof.
    intros A nr. induction nr as [|k IH]; intros b or ow s Hsep; cbn [bread_le].
    - reflexivity.
    - f_equal.
      + apply bwrite_seq_out. unfold sepoffset in Hsep. lia.
      + apply IH. unfold sepoffset in *. lia.
  Qed.

  Theorem bread_p_bwrite_p_eq : forall {A : Type} (e : endian) (n : nat) (b : block A) (o : Z) (s : Seq.seq A),
    Seq.length s = Z.of_nat n ->
    bread_p e n (bwrite_p e n b o s) o = s.
  Proof.
    intros A e n b o s Hlen. unfold Seq.length, WhyList.length in Hlen.
    assert (Hn : List.length s = n) by lia.
    unfold bread_p, bwrite_p. rewrite Hn, Nat.leb_refl.
    rewrite List.firstn_all2 by lia.
    destruct e.
    - rewrite <- Hn at 1. apply bread_le_bwrite_seq_eq.
    - replace n with (List.length (List.rev s)) at 1 by (rewrite List.length_rev; exact Hn).
      rewrite bread_le_bwrite_seq_eq, List.rev_involutive. reflexivity.
  Qed.

  Theorem bread_p_bwrite_seq_sep : forall {A : Type} (e : endian) (nr : nat) (b : block A) (or ow : Z) (s : Seq.seq A),
    sepoffset ow (Seq.length s) or (Z.of_nat nr) ->
    bread_p e nr (bwrite_seq b ow s) or = bread_p e nr b or.
  Proof.
    intros A e nr b or ow s Hsep. unfold bread_p.
    rewrite bread_le_bwrite_seq_sep by exact Hsep. reflexivity.
  Qed.

  Theorem bread_p_bwrite_seq_sep_sym : forall {A : Type} (e : endian) (nr : nat) (b : block A) (or ow : Z) (s : Seq.seq A),
    sepoffset or (Z.of_nat nr) ow (Seq.length s) ->
    bread_p e nr (bwrite_seq b ow s) or = bread_p e nr b or.
  Proof.
    intros A e nr b or ow s Hsep. apply bread_p_bwrite_seq_sep.
    unfold sepoffset in *. lia.
  Qed.

  Theorem bread_p_bwrite_p_sep : forall {A : Type} (e : endian) (nr nw : nat) (b : block A) (or ow : Z) (s : Seq.seq A),
    sepoffset ow (Z.of_nat nw) or (Z.of_nat nr) ->
    bread_p e nr (bwrite_p e nw b ow s) or = bread_p e nr b or.
  Proof.
    intros A e nr nw b or ow s Hsep. unfold bwrite_p.
    destruct (Nat.leb_spec nw (List.length s)) as [Hle | _]; [|reflexivity].
    apply bread_p_bwrite_seq_sep.
    unfold Seq.length, WhyList.length.
    destruct e.
    - rewrite List.length_firstn. replace (Z.of_nat (Nat.min nw (List.length s))) with (Z.of_nat nw) by lia. exact Hsep.
    - rewrite List.length_rev, List.length_firstn.
      replace (Z.of_nat (Nat.min nw (List.length s))) with (Z.of_nat nw) by lia. exact Hsep.
  Qed.

  (* ======================================================================= *)
  (* Section 4: to_seq & MemBytes memcpy (with #282 psrc.offset + size fix)  *)
  (* ======================================================================= *)

  Fixpoint to_seq_n {A : Type} (a : map Z A) (b : Z) (n : nat) : Seq.seq A :=
    match n with
    | O => nil
    | S k => get a b :: to_seq_n a (b + 1) k
    end.

  Definition to_seq {A : Type} (a : map Z A) (b e : Z) : Seq.seq A :=
    if e <=? b then nil else to_seq_n a b (Z.to_nat (e - b)).

  Lemma to_seq_n_length : forall {A : Type} (a : map Z A) (b : Z) (n : nat),
    List.length (to_seq_n a b n) = n.
  Proof.
    intros A a b n. revert b. induction n as [|k IH]; intros b; cbn; [reflexivity | f_equal; apply IH].
  Qed.

  Lemma to_seq_length_nonneg : forall {A : Type} (a : map Z A) (b e : Z),
    e - b >= 0 -> Seq.length (to_seq a b e) = e - b.
  Proof.
    intros A a b e H. unfold Seq.length, WhyList.length, to_seq.
    destruct (Z.leb_spec e b); [cbn; lia | rewrite to_seq_n_length; lia].
  Qed.

  Lemma to_seq_length_neg : forall {A : Type} (a : map Z A) (b e : Z),
    e <= b -> to_seq a b e = nil.
  Proof.
    intros A a b e H. unfold to_seq. destruct (Z.leb_spec e b); [reflexivity | lia].
  Qed.

  Lemma to_seq_n_get : forall {A : Type} `{Inhabited A} (a : map Z A) (b : Z) (n k : nat),
    (k < n)%nat -> List.nth k (to_seq_n a b n) default_val = get a (b + Z.of_nat k).
  Proof.
    intros A H a b n. revert b. induction n as [|n' IH]; intros b k Hk; [lia|].
    destruct k as [|k']; cbn.
    - f_equal. lia.
    - rewrite IH by lia. f_equal. lia.
  Qed.

  Lemma to_seq_get : forall {A : Type} `{Inhabited A} (a : map Z A) (b e i : Z),
    b <= i < e -> Seq.get (to_seq a b e) (i - b) = get a i.
  Proof.
    intros A H a b e i Hi. unfold Seq.get, to_seq.
    destruct (Z.leb_spec e b); [lia|].
    rewrite to_seq_n_get by lia. f_equal. lia.
  Qed.

  Definition memcpy_p {A : Type}
    (mtgt : map Z (block A)) (ptgt : MemAddr.addr)
    (msrc : map Z (block A)) (psrc : MemAddr.addr) (size : Z)
    : map Z (block A) :=
    set mtgt (MemAddr.base ptgt)
      (bwrite_seq (get mtgt (MemAddr.base ptgt)) (MemAddr.offset ptgt)
        (to_seq (get msrc (MemAddr.base psrc)) (MemAddr.offset psrc) (MemAddr.offset psrc + size))).

  Theorem bread_p_memcpy_sep : forall {A : Type} (e : endian) (nr : nat)
    (mw mc : map Z (block A)) (size : Z) (ar aw ac : MemAddr.addr),
    (1 <= nr)%nat ->
    MemAddr.separated ar (Z.of_nat nr) aw size ->
    bread_p e nr (get (memcpy_p mw aw mc ac size) (MemAddr.base ar)) (MemAddr.offset ar) =
    bread_p e nr (get mw (MemAddr.base ar)) (MemAddr.offset ar).
  Proof.
    intros A e nr mw mc size ar aw ac Hnr Hsep.
    unfold memcpy_p.
    destruct (Z.eq_dec (MemAddr.base ar) (MemAddr.base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same.
      destruct (Z.le_gt_cases size 0) as [Hsz | Hsz].
      + rewrite to_seq_length_neg by lia. reflexivity.
      + apply bread_p_bwrite_seq_sep.
        rewrite to_seq_length_nonneg by lia.
        replace (MemAddr.offset ac + size - MemAddr.offset ac) with size by lia.
        unfold MemAddr.separated, sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  Theorem bread_p_mwrite_p_sep : forall {A : Type} (e : endian) (nr nw : nat)
    (m : map Z (block A)) (ar aw : MemAddr.addr) (s : Seq.seq A),
    (1 <= nr)%nat -> (1 <= nw)%nat ->
    MemAddr.separated aw (Z.of_nat nw) ar (Z.of_nat nr) ->
    bread_p e nr (get (set m (MemAddr.base aw) (bwrite_p e nw (get m (MemAddr.base aw)) (MemAddr.offset aw) s)) (MemAddr.base ar)) (MemAddr.offset ar) =
    bread_p e nr (get m (MemAddr.base ar)) (MemAddr.offset ar).
  Proof.
    intros A e nr nw m ar aw s Hnr Hnw Hsep.
    destruct (Z.eq_dec (MemAddr.base ar) (MemAddr.base aw)) as [Eb | Eb].
    - rewrite Eb, get_set_same.
      apply bread_p_bwrite_p_sep.
      unfold MemAddr.separated, sepoffset in *. lia.
    - rewrite get_set_other by exact Eb. reflexivity.
  Qed.

  (* ======================================================================= *)
  (* Section 5: Fast helper lemmas for bwrite_Nbits pointwise equivalence    *)
  (* ======================================================================= *)

  Lemma bwrite_seq_cons_swap : forall {A : Type} (b : block A) (o : Z) (h : A) (tl : Seq.seq A),
    block_ext (set (bwrite_seq b (o + 1) tl) o h) (bwrite_seq b o (h :: tl)).
  Proof. intros A b o h tl i. reflexivity. Qed.

  Lemma set_swap : forall {A : Type} (b : block A) (o1 o2 : Z) (v1 v2 : A),
    o1 <> o2 ->
    block_ext (set (set b o1 v1) o2 v2) (set (set b o2 v2) o1 v1).
  Proof.
    intros A b o1 o2 v1 v2 Hneq i.
    destruct (Z.eq_dec i o2) as [-> | H2].
    - rewrite get_set_same, get_set_other, get_set_same by lia. reflexivity.
    - rewrite get_set_other by exact H2.
      destruct (Z.eq_dec i o1) as [-> | H1].
      + rewrite !get_set_same. reflexivity.
      + rewrite !get_set_other by lia. reflexivity.
  Qed.

  Lemma get_bwrite_seq_in : forall {A : Type} (b : block A) (o : Z) (s : Seq.seq A) (k : nat) (d : A),
    (k < List.length s)%nat ->
    get (bwrite_seq b o s) (o + Z.of_nat k) = List.nth k s d.
  Proof.
    intros A b o s. revert b o.
    induction s as [|h tl IH]; intros b o k d Hk; cbn [List.length] in Hk; [lia|].
    destruct k as [|k']; cbn [bwrite_seq List.nth].
    - rewrite Z.add_0_r, get_set_same. reflexivity.
    - rewrite get_set_other by lia.
      replace (o + Z.of_nat (S k')) with ((o + 1) + Z.of_nat k') by lia.
      apply IH. lia.
  Qed.

  Lemma bwrite_seq_snoc : forall {A : Type} (b : block A) (o : Z) (s : Seq.seq A) (x : A),
    block_ext (set (bwrite_seq b o s) (o + Z.of_nat (List.length s)) x)
              (bwrite_seq b o (s ++ [x])).
  Proof.
    intros A b o s x. revert b o.
    induction s as [|h tl IH]; intros b o i; cbn [List.length bwrite_seq app].
    - rewrite Z.add_0_r. reflexivity.
    - destruct (Z.eq_dec i (o + Z.of_nat (S (List.length tl)))) as [-> | Hneq2].
      + rewrite get_set_same, get_set_other by lia.
        replace (o + Z.of_nat (S (List.length tl))) with ((o + 1) + Z.of_nat (List.length tl)) by lia.
        rewrite <- IH, get_set_same. reflexivity.
      + rewrite get_set_other by exact Hneq2.
        destruct (Z.eq_dec i o) as [-> | Hneq].
        * rewrite !get_set_same. reflexivity.
        * rewrite !get_set_other by exact Hneq.
          rewrite <- IH, get_set_other by lia. reflexivity.
  Qed.

  Lemma block_ext_refl : forall {A : Type} (b : block A), block_ext b b.
  Proof. intros A b i. reflexivity. Qed.

  Lemma block_ext_trans : forall {A : Type} (b1 b2 b3 : block A),
    block_ext b1 b2 -> block_ext b2 b3 -> block_ext b1 b3.
  Proof. intros A b1 b2 b3 H1 H2 i. rewrite H1, H2. reflexivity. Qed.

  Lemma set_congr : forall {A : Type} (b1 b2 : block A) (o1 o2 : Z) (v : A),
    block_ext b1 b2 -> o1 = o2 -> block_ext (set b1 o1 v) (set b2 o2 v).
  Proof.
    intros A b1 b2 o1 o2 v Hb Ho i. subst o2.
    destruct (Z.eq_dec i o1) as [-> | Hneq].
    - rewrite !get_set_same. reflexivity.
    - rewrite !get_set_other by exact Hneq. apply Hb.
  Qed.

  Lemma bwrite_seq_snoc_step : forall {A : Type} (b1 b : block A) (o k : Z) (s : Seq.seq A) (x : A),
    block_ext b1 (bwrite_seq b o s) ->
    k = o + Z.of_nat (List.length s) ->
    block_ext (set b1 k x) (bwrite_seq b o (s ++ [x])).
  Proof.
    intros A b1 b o k s x Hb Hk.
    eapply block_ext_trans; [apply set_congr; [exact Hb | exact Hk]|].
    apply bwrite_seq_snoc.
  Qed.

End MemBytesParam.

(* ======================================================================= *)
(* Section 6: Exact unrolled definitions & O(n) bridge lemmas              *)
(* ======================================================================= *)

Module MemBytesUnrolled.
  Import Map.
  Import ComputerDivision.
  Import Cint.
  Import MemBytesParam.

  Definition seq (A : Type) : Type := Seq.seq A.

  Definition decode_uint8 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: nil =>
      b0 * 1
    | _ => 0
    end.

  Definition decode_sint8 (s : Seq.seq Z) : Z :=
    to_sint8 (decode_uint8 s).

  Definition encode_uint8 (v : Z) : Seq.seq Z :=
    cmod v 256 :: nil.

  Definition encode_sint8 (v : Z) : Seq.seq Z :=
    encode_uint8 (to_uint8 v).

  Definition decode_uint16 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: nil =>
      b0 * 1 + b1 * 256
    | _ => 0
    end.

  Definition decode_sint16 (s : Seq.seq Z) : Z :=
    to_sint16 (decode_uint16 s).

  Definition encode_uint16 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: nil.

  Definition encode_sint16 (v : Z) : Seq.seq Z :=
    encode_uint16 (to_uint16 v).

  Definition decode_uint32 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: nil =>
      b0 * 1 + b1 * 256 + b2 * 65536 + b3 * 16777216
    | _ => 0
    end.

  Definition decode_sint32 (s : Seq.seq Z) : Z :=
    to_sint32 (decode_uint32 s).

  Definition encode_uint32 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: cmod (div v 65536) 256 :: cmod (div v 16777216) 256 :: nil.

  Definition encode_sint32 (v : Z) : Seq.seq Z :=
    encode_uint32 (to_uint32 v).

  Definition decode_uint64 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nil =>
      b0 * 1 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936
    | _ => 0
    end.

  Definition decode_sint64 (s : Seq.seq Z) : Z :=
    to_sint64 (decode_uint64 s).

  Definition encode_uint64 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: cmod (div v 65536) 256 :: cmod (div v 16777216) 256 :: cmod (div v 4294967296) 256 :: cmod (div v 1099511627776) 256 :: cmod (div v 281474976710656) 256 :: cmod (div v 72057594037927936) 256 :: nil.

  Definition encode_sint64 (v : Z) : Seq.seq Z :=
    encode_uint64 (to_uint64 v).

  Definition decode_uint128 (s : Seq.seq Z) : Z :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: nil =>
      b0 * 1 + b1 * 256 + b2 * 65536 + b3 * 16777216 + b4 * 4294967296 + b5 * 1099511627776 + b6 * 281474976710656 + b7 * 72057594037927936 + b8 * 18446744073709551616 + b9 * 4722366482869645213696 + b10 * 1208925819614629174706176 + b11 * 309485009821345068724781056 + b12 * 79228162514264337593543950336 + b13 * 20282409603651670423947251286016 + b14 * 5192296858534827628530496329220096 + b15 * 1329227995784915872903807060280344576
    | _ => 0
    end.

  Definition decode_sint128 (s : Seq.seq Z) : Z :=
    to_sint128 (decode_uint128 s).

  Definition encode_uint128 (v : Z) : Seq.seq Z :=
    cmod v 256 :: cmod (div v 256) 256 :: cmod (div v 65536) 256 :: cmod (div v 16777216) 256 :: cmod (div v 4294967296) 256 :: cmod (div v 1099511627776) 256 :: cmod (div v 281474976710656) 256 :: cmod (div v 72057594037927936) 256 :: cmod (div v 18446744073709551616) 256 :: cmod (div v 4722366482869645213696) 256 :: cmod (div v 1208925819614629174706176) 256 :: cmod (div v 309485009821345068724781056) 256 :: cmod (div v 79228162514264337593543950336) 256 :: cmod (div v 20282409603651670423947251286016) 256 :: cmod (div v 5192296858534827628530496329220096) 256 :: cmod (div v 1329227995784915872903807060280344576) 256 :: nil.

  Definition encode_sint128 (v : Z) : Seq.seq Z :=
    encode_uint128 (to_uint128 v).

  Definition decode_init8 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: nil =>
      b0
    | _ => false
    end.

  Definition encode_init8 (v : bool) : Seq.seq bool :=
    Seq.create v 1.

  Definition decode_init16 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: nil =>
      b0 && b1
    | _ => false
    end.

  Definition encode_init16 (v : bool) : Seq.seq bool :=
    Seq.create v 2.

  Definition decode_init32 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: nil =>
      b0 && b1 && b2 && b3
    | _ => false
    end.

  Definition encode_init32 (v : bool) : Seq.seq bool :=
    Seq.create v 4.

  Definition decode_init64 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: nil =>
      b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7
    | _ => false
    end.

  Definition encode_init64 (v : bool) : Seq.seq bool :=
    Seq.create v 8.

  Definition decode_init128 (s : Seq.seq bool) : bool :=
    match s with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: nil =>
      b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13 && b14 && b15
    | _ => false
    end.

  Definition encode_init128 (v : bool) : Seq.seq bool :=
    Seq.create v 16.

  Lemma decode_uint8_eq : forall s : Seq.seq Z, decode_uint8 s = decode_uint_p 1 s.
  Proof.
    intros s. unfold decode_uint8, decode_uint_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb decode_le_raw]. ring.
  Qed.

  Lemma decode_sint8_eq : forall s : Seq.seq Z, decode_sint8 s = decode_sint_p 1 s.
  Proof.
    intros s. unfold decode_sint8, decode_sint_p, to_sint8. rewrite decode_uint8_eq. reflexivity.
  Qed.

  Lemma encode_uint8_eq : forall v : Z, encode_uint8 v = encode_uint_p 1 v.
  Proof.
    intros v. unfold encode_uint8, encode_uint_p. cbn [encode_uint_step Z.mul]. unfold div. rewrite Z.quot_1_r. reflexivity.
  Qed.

  Lemma encode_sint8_eq : forall v : Z, encode_sint8 v = encode_sint_p 1 v.
  Proof.
    intros v. unfold encode_sint8, encode_sint_p, to_uint8. apply encode_uint8_eq.
  Qed.

  Lemma decode_init8_eq : forall s : Seq.seq bool, decode_init8 s = decode_init_p 1 s.
  Proof.
    intros s. unfold decode_init8, decode_init_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb fold_right]. rewrite andb_true_r. repeat rewrite andb_assoc. reflexivity.
  Qed.

  Lemma encode_init8_eq : forall v : bool, encode_init8 v = encode_init_p 1 v.
  Proof. intros v. reflexivity. Qed.

  Lemma decode_uint16_eq : forall s : Seq.seq Z, decode_uint16 s = decode_uint_p 2 s.
  Proof.
    intros s. unfold decode_uint16, decode_uint_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb decode_le_raw]. ring.
  Qed.

  Lemma decode_sint16_eq : forall s : Seq.seq Z, decode_sint16 s = decode_sint_p 2 s.
  Proof.
    intros s. unfold decode_sint16, decode_sint_p, to_sint16. rewrite decode_uint16_eq. reflexivity.
  Qed.

  Lemma encode_uint16_eq : forall v : Z, encode_uint16 v = encode_uint_p 2 v.
  Proof.
    intros v. unfold encode_uint16, encode_uint_p. cbn [encode_uint_step Z.mul]. unfold div. rewrite Z.quot_1_r. reflexivity.
  Qed.

  Lemma encode_sint16_eq : forall v : Z, encode_sint16 v = encode_sint_p 2 v.
  Proof.
    intros v. unfold encode_sint16, encode_sint_p, to_uint16. apply encode_uint16_eq.
  Qed.

  Lemma decode_init16_eq : forall s : Seq.seq bool, decode_init16 s = decode_init_p 2 s.
  Proof.
    intros s. unfold decode_init16, decode_init_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb fold_right]. rewrite andb_true_r. repeat rewrite andb_assoc. reflexivity.
  Qed.

  Lemma encode_init16_eq : forall v : bool, encode_init16 v = encode_init_p 2 v.
  Proof. intros v. reflexivity. Qed.

  Lemma decode_uint32_eq : forall s : Seq.seq Z, decode_uint32 s = decode_uint_p 4 s.
  Proof.
    intros s. unfold decode_uint32, decode_uint_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|b2 s2]; [reflexivity|].
    destruct s2 as [|b3 s3]; [reflexivity|].
    destruct s3 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb decode_le_raw]. ring.
  Qed.

  Lemma decode_sint32_eq : forall s : Seq.seq Z, decode_sint32 s = decode_sint_p 4 s.
  Proof.
    intros s. unfold decode_sint32, decode_sint_p, to_sint32. rewrite decode_uint32_eq. reflexivity.
  Qed.

  Lemma encode_uint32_eq : forall v : Z, encode_uint32 v = encode_uint_p 4 v.
  Proof.
    intros v. unfold encode_uint32, encode_uint_p. cbn [encode_uint_step Z.mul]. unfold div. rewrite Z.quot_1_r. reflexivity.
  Qed.

  Lemma encode_sint32_eq : forall v : Z, encode_sint32 v = encode_sint_p 4 v.
  Proof.
    intros v. unfold encode_sint32, encode_sint_p, to_uint32. apply encode_uint32_eq.
  Qed.

  Lemma decode_init32_eq : forall s : Seq.seq bool, decode_init32 s = decode_init_p 4 s.
  Proof.
    intros s. unfold decode_init32, decode_init_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|b2 s2]; [reflexivity|].
    destruct s2 as [|b3 s3]; [reflexivity|].
    destruct s3 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb fold_right]. rewrite andb_true_r. repeat rewrite andb_assoc. reflexivity.
  Qed.

  Lemma encode_init32_eq : forall v : bool, encode_init32 v = encode_init_p 4 v.
  Proof. intros v. reflexivity. Qed.

  Lemma decode_uint64_eq : forall s : Seq.seq Z, decode_uint64 s = decode_uint_p 8 s.
  Proof.
    intros s. unfold decode_uint64, decode_uint_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|b2 s2]; [reflexivity|].
    destruct s2 as [|b3 s3]; [reflexivity|].
    destruct s3 as [|b4 s4]; [reflexivity|].
    destruct s4 as [|b5 s5]; [reflexivity|].
    destruct s5 as [|b6 s6]; [reflexivity|].
    destruct s6 as [|b7 s7]; [reflexivity|].
    destruct s7 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb decode_le_raw]. ring.
  Qed.

  Lemma decode_sint64_eq : forall s : Seq.seq Z, decode_sint64 s = decode_sint_p 8 s.
  Proof.
    intros s. unfold decode_sint64, decode_sint_p, to_sint64. rewrite decode_uint64_eq. reflexivity.
  Qed.

  Lemma encode_uint64_eq : forall v : Z, encode_uint64 v = encode_uint_p 8 v.
  Proof.
    intros v. unfold encode_uint64, encode_uint_p. cbn [encode_uint_step Z.mul]. unfold div. rewrite Z.quot_1_r. reflexivity.
  Qed.

  Lemma encode_sint64_eq : forall v : Z, encode_sint64 v = encode_sint_p 8 v.
  Proof.
    intros v. unfold encode_sint64, encode_sint_p, to_uint64. apply encode_uint64_eq.
  Qed.

  Lemma decode_init64_eq : forall s : Seq.seq bool, decode_init64 s = decode_init_p 8 s.
  Proof.
    intros s. unfold decode_init64, decode_init_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|b2 s2]; [reflexivity|].
    destruct s2 as [|b3 s3]; [reflexivity|].
    destruct s3 as [|b4 s4]; [reflexivity|].
    destruct s4 as [|b5 s5]; [reflexivity|].
    destruct s5 as [|b6 s6]; [reflexivity|].
    destruct s6 as [|b7 s7]; [reflexivity|].
    destruct s7 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb fold_right]. rewrite andb_true_r. repeat rewrite andb_assoc. reflexivity.
  Qed.

  Lemma encode_init64_eq : forall v : bool, encode_init64 v = encode_init_p 8 v.
  Proof. intros v. reflexivity. Qed.

  Lemma decode_uint128_eq : forall s : Seq.seq Z, decode_uint128 s = decode_uint_p 16 s.
  Proof.
    intros s. unfold decode_uint128, decode_uint_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|b2 s2]; [reflexivity|].
    destruct s2 as [|b3 s3]; [reflexivity|].
    destruct s3 as [|b4 s4]; [reflexivity|].
    destruct s4 as [|b5 s5]; [reflexivity|].
    destruct s5 as [|b6 s6]; [reflexivity|].
    destruct s6 as [|b7 s7]; [reflexivity|].
    destruct s7 as [|b8 s8]; [reflexivity|].
    destruct s8 as [|b9 s9]; [reflexivity|].
    destruct s9 as [|b10 s10]; [reflexivity|].
    destruct s10 as [|b11 s11]; [reflexivity|].
    destruct s11 as [|b12 s12]; [reflexivity|].
    destruct s12 as [|b13 s13]; [reflexivity|].
    destruct s13 as [|b14 s14]; [reflexivity|].
    destruct s14 as [|b15 s15]; [reflexivity|].
    destruct s15 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb decode_le_raw]. ring.
  Qed.

  Lemma decode_sint128_eq : forall s : Seq.seq Z, decode_sint128 s = decode_sint_p 16 s.
  Proof.
    intros s. unfold decode_sint128, decode_sint_p, to_sint128. rewrite decode_uint128_eq. reflexivity.
  Qed.

  Lemma encode_uint128_eq : forall v : Z, encode_uint128 v = encode_uint_p 16 v.
  Proof.
    intros v. unfold encode_uint128, encode_uint_p. cbn [encode_uint_step Z.mul]. unfold div. rewrite Z.quot_1_r. reflexivity.
  Qed.

  Lemma encode_sint128_eq : forall v : Z, encode_sint128 v = encode_sint_p 16 v.
  Proof.
    intros v. unfold encode_sint128, encode_sint_p, to_uint128. apply encode_uint128_eq.
  Qed.

  Lemma decode_init128_eq : forall s : Seq.seq bool, decode_init128 s = decode_init_p 16 s.
  Proof.
    intros s. unfold decode_init128, decode_init_p.
    destruct s as [|b0 s0]; [reflexivity|].
    destruct s0 as [|b1 s1]; [reflexivity|].
    destruct s1 as [|b2 s2]; [reflexivity|].
    destruct s2 as [|b3 s3]; [reflexivity|].
    destruct s3 as [|b4 s4]; [reflexivity|].
    destruct s4 as [|b5 s5]; [reflexivity|].
    destruct s5 as [|b6 s6]; [reflexivity|].
    destruct s6 as [|b7 s7]; [reflexivity|].
    destruct s7 as [|b8 s8]; [reflexivity|].
    destruct s8 as [|b9 s9]; [reflexivity|].
    destruct s9 as [|b10 s10]; [reflexivity|].
    destruct s10 as [|b11 s11]; [reflexivity|].
    destruct s11 as [|b12 s12]; [reflexivity|].
    destruct s12 as [|b13 s13]; [reflexivity|].
    destruct s13 as [|b14 s14]; [reflexivity|].
    destruct s14 as [|b15 s15]; [reflexivity|].
    destruct s15 as [|bx sx]; [|reflexivity].
    cbn [List.length Nat.eqb fold_right]. rewrite andb_true_r. repeat rewrite andb_assoc. reflexivity.
  Qed.

  Lemma encode_init128_eq : forall v : bool, encode_init128 v = encode_init_p 16 v.
  Proof. intros v. reflexivity. Qed.

  Module LE.
    Definition bread_8bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b o :: nil.

    Definition bread_16bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b o :: get b (o + 1) :: nil.

    Definition bread_32bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b o :: get b (o + 1) :: get b (o + 2) :: get b (o + 3) :: nil.

    Definition bread_64bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b o :: get b (o + 1) :: get b (o + 2) :: get b (o + 3) :: get b (o + 4) :: get b (o + 5) :: get b (o + 6) :: get b (o + 7) :: nil.

    Definition bread_128bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b o :: get b (o + 1) :: get b (o + 2) :: get b (o + 3) :: get b (o + 4) :: get b (o + 5) :: get b (o + 6) :: get b (o + 7) :: get b (o + 8) :: get b (o + 9) :: get b (o + 10) :: get b (o + 11) :: get b (o + 12) :: get b (o + 13) :: get b (o + 14) :: get b (o + 15) :: nil.

    Definition bwrite_8bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: _ =>
        set (b) o b0
      | _ => b
      end.

    Definition bwrite_16bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: _ =>
        set (set (b) (o + 1) b1) o b0
      | _ => b
      end.

    Definition bwrite_32bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: b2 :: b3 :: _ =>
        set (set (set (set (b) (o + 3) b3) (o + 2) b2) (o + 1) b1) o b0
      | _ => b
      end.

    Definition bwrite_64bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
        set (set (set (set (set (set (set (set (b) (o + 7) b7) (o + 6) b6) (o + 5) b5) (o + 4) b4) (o + 3) b3) (o + 2) b2) (o + 1) b1) o b0
      | _ => b
      end.

    Definition bwrite_128bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: _ =>
        set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (b) (o + 15) b15) (o + 14) b14) (o + 13) b13) (o + 12) b12) (o + 11) b11) (o + 10) b10) (o + 9) b9) (o + 8) b8) (o + 7) b7) (o + 6) b6) (o + 5) b5) (o + 4) b4) (o + 3) b3) (o + 2) b2) (o + 1) b1) o b0
      | _ => b
      end.

    Lemma bread_8bits_eq : forall {A : Type} (b : block A) (o : Z), bread_8bits b o = bread_p Little 1 b o.
    Proof.
      intros A b o. unfold bread_8bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_8bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_8bits b o s) (bwrite_p Little 1 b o s).
    Proof.
      intros A b o s. unfold bwrite_8bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      cbn [bwrite_seq].
      repeat (apply set_congr; [| lia]); apply block_ext_refl.
    Qed.

    Lemma bread_16bits_eq : forall {A : Type} (b : block A) (o : Z), bread_16bits b o = bread_p Little 2 b o.
    Proof.
      intros A b o. unfold bread_16bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_16bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_16bits b o s) (bwrite_p Little 2 b o s).
    Proof.
      intros A b o s. unfold bwrite_16bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      cbn [bwrite_seq].
      repeat (apply set_congr; [| lia]); apply block_ext_refl.
    Qed.

    Lemma bread_32bits_eq : forall {A : Type} (b : block A) (o : Z), bread_32bits b o = bread_p Little 4 b o.
    Proof.
      intros A b o. unfold bread_32bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_32bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_32bits b o s) (bwrite_p Little 4 b o s).
    Proof.
      intros A b o s. unfold bwrite_32bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      destruct s1 as [|b2 s2]; [apply block_ext_refl|].
      destruct s2 as [|b3 s3]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      cbn [bwrite_seq].
      repeat (apply set_congr; [| lia]); apply block_ext_refl.
    Qed.

    Lemma bread_64bits_eq : forall {A : Type} (b : block A) (o : Z), bread_64bits b o = bread_p Little 8 b o.
    Proof.
      intros A b o. unfold bread_64bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_64bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_64bits b o s) (bwrite_p Little 8 b o s).
    Proof.
      intros A b o s. unfold bwrite_64bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      destruct s1 as [|b2 s2]; [apply block_ext_refl|].
      destruct s2 as [|b3 s3]; [apply block_ext_refl|].
      destruct s3 as [|b4 s4]; [apply block_ext_refl|].
      destruct s4 as [|b5 s5]; [apply block_ext_refl|].
      destruct s5 as [|b6 s6]; [apply block_ext_refl|].
      destruct s6 as [|b7 s7]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      cbn [bwrite_seq].
      repeat (apply set_congr; [| lia]); apply block_ext_refl.
    Qed.

    Lemma bread_128bits_eq : forall {A : Type} (b : block A) (o : Z), bread_128bits b o = bread_p Little 16 b o.
    Proof.
      intros A b o. unfold bread_128bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_128bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_128bits b o s) (bwrite_p Little 16 b o s).
    Proof.
      intros A b o s. unfold bwrite_128bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      destruct s1 as [|b2 s2]; [apply block_ext_refl|].
      destruct s2 as [|b3 s3]; [apply block_ext_refl|].
      destruct s3 as [|b4 s4]; [apply block_ext_refl|].
      destruct s4 as [|b5 s5]; [apply block_ext_refl|].
      destruct s5 as [|b6 s6]; [apply block_ext_refl|].
      destruct s6 as [|b7 s7]; [apply block_ext_refl|].
      destruct s7 as [|b8 s8]; [apply block_ext_refl|].
      destruct s8 as [|b9 s9]; [apply block_ext_refl|].
      destruct s9 as [|b10 s10]; [apply block_ext_refl|].
      destruct s10 as [|b11 s11]; [apply block_ext_refl|].
      destruct s11 as [|b12 s12]; [apply block_ext_refl|].
      destruct s12 as [|b13 s13]; [apply block_ext_refl|].
      destruct s13 as [|b14 s14]; [apply block_ext_refl|].
      destruct s14 as [|b15 s15]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      cbn [bwrite_seq].
      repeat (apply set_congr; [| lia]); apply block_ext_refl.
    Qed.

  End LE.

  Module BE.
    Definition bread_8bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b o :: nil.

    Definition bread_16bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b (o + 1) :: get b o :: nil.

    Definition bread_32bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b (o + 3) :: get b (o + 2) :: get b (o + 1) :: get b o :: nil.

    Definition bread_64bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b (o + 7) :: get b (o + 6) :: get b (o + 5) :: get b (o + 4) :: get b (o + 3) :: get b (o + 2) :: get b (o + 1) :: get b o :: nil.

    Definition bread_128bits {A : Type} (b : block A) (o : Z) : seq A :=
      get b (o + 15) :: get b (o + 14) :: get b (o + 13) :: get b (o + 12) :: get b (o + 11) :: get b (o + 10) :: get b (o + 9) :: get b (o + 8) :: get b (o + 7) :: get b (o + 6) :: get b (o + 5) :: get b (o + 4) :: get b (o + 3) :: get b (o + 2) :: get b (o + 1) :: get b o :: nil.

    Definition bwrite_8bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: _ =>
        set (b) o b0
      | _ => b
      end.

    Definition bwrite_16bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: _ =>
        set (set (b) o b1) (o + 1) b0
      | _ => b
      end.

    Definition bwrite_32bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: b2 :: b3 :: _ =>
        set (set (set (set (b) o b3) (o + 1) b2) (o + 2) b1) (o + 3) b0
      | _ => b
      end.

    Definition bwrite_64bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
        set (set (set (set (set (set (set (set (b) o b7) (o + 1) b6) (o + 2) b5) (o + 3) b4) (o + 4) b3) (o + 5) b2) (o + 6) b1) (o + 7) b0
      | _ => b
      end.

    Definition bwrite_128bits {A : Type} (b : block A) (o : Z) (s : seq A) : block A :=
      match s with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: _ =>
        set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (set (b) o b15) (o + 1) b14) (o + 2) b13) (o + 3) b12) (o + 4) b11) (o + 5) b10) (o + 6) b9) (o + 7) b8) (o + 8) b7) (o + 9) b6) (o + 10) b5) (o + 11) b4) (o + 12) b3) (o + 13) b2) (o + 14) b1) (o + 15) b0
      | _ => b
      end.

    Lemma bread_8bits_eq : forall {A : Type} (b : block A) (o : Z), bread_8bits b o = bread_p Big 1 b o.
    Proof.
      intros A b o. unfold bread_8bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_8bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_8bits b o s) (bwrite_p Big 1 b o s).
    Proof.
      intros A b o s. unfold bwrite_8bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      apply (bwrite_seq_snoc_step _ b o _ nil b0); [| cbn [List.length]; lia].
      apply block_ext_refl.
    Qed.

    Lemma bread_16bits_eq : forall {A : Type} (b : block A) (o : Z), bread_16bits b o = bread_p Big 2 b o.
    Proof.
      intros A b o. unfold bread_16bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_16bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_16bits b o s) (bwrite_p Big 2 b o s).
    Proof.
      intros A b o s. unfold bwrite_16bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      apply (bwrite_seq_snoc_step _ b o _ [b1] b0); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ nil b1); [| cbn [List.length]; lia].
      apply block_ext_refl.
    Qed.

    Lemma bread_32bits_eq : forall {A : Type} (b : block A) (o : Z), bread_32bits b o = bread_p Big 4 b o.
    Proof.
      intros A b o. unfold bread_32bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_32bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_32bits b o s) (bwrite_p Big 4 b o s).
    Proof.
      intros A b o s. unfold bwrite_32bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      destruct s1 as [|b2 s2]; [apply block_ext_refl|].
      destruct s2 as [|b3 s3]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      apply (bwrite_seq_snoc_step _ b o _ [b3; b2; b1] b0); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b3; b2] b1); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b3] b2); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ nil b3); [| cbn [List.length]; lia].
      apply block_ext_refl.
    Qed.

    Lemma bread_64bits_eq : forall {A : Type} (b : block A) (o : Z), bread_64bits b o = bread_p Big 8 b o.
    Proof.
      intros A b o. unfold bread_64bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_64bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_64bits b o s) (bwrite_p Big 8 b o s).
    Proof.
      intros A b o s. unfold bwrite_64bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      destruct s1 as [|b2 s2]; [apply block_ext_refl|].
      destruct s2 as [|b3 s3]; [apply block_ext_refl|].
      destruct s3 as [|b4 s4]; [apply block_ext_refl|].
      destruct s4 as [|b5 s5]; [apply block_ext_refl|].
      destruct s5 as [|b6 s6]; [apply block_ext_refl|].
      destruct s6 as [|b7 s7]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      apply (bwrite_seq_snoc_step _ b o _ [b7; b6; b5; b4; b3; b2; b1] b0); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b7; b6; b5; b4; b3; b2] b1); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b7; b6; b5; b4; b3] b2); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b7; b6; b5; b4] b3); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b7; b6; b5] b4); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b7; b6] b5); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b7] b6); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ nil b7); [| cbn [List.length]; lia].
      apply block_ext_refl.
    Qed.

    Lemma bread_128bits_eq : forall {A : Type} (b : block A) (o : Z), bread_128bits b o = bread_p Big 16 b o.
    Proof.
      intros A b o. unfold bread_128bits, bread_p. cbn [bread_le List.rev List.app].
      repeat (apply f_equal2; [f_equal; lia |]); reflexivity.
    Qed.

    Lemma bwrite_128bits_ext : forall {A : Type} (b : block A) (o : Z) (s : seq A), block_ext (bwrite_128bits b o s) (bwrite_p Big 16 b o s).
    Proof.
      intros A b o s. unfold bwrite_128bits, bwrite_p.
      destruct s as [|b0 s0]; [apply block_ext_refl|].
      destruct s0 as [|b1 s1]; [apply block_ext_refl|].
      destruct s1 as [|b2 s2]; [apply block_ext_refl|].
      destruct s2 as [|b3 s3]; [apply block_ext_refl|].
      destruct s3 as [|b4 s4]; [apply block_ext_refl|].
      destruct s4 as [|b5 s5]; [apply block_ext_refl|].
      destruct s5 as [|b6 s6]; [apply block_ext_refl|].
      destruct s6 as [|b7 s7]; [apply block_ext_refl|].
      destruct s7 as [|b8 s8]; [apply block_ext_refl|].
      destruct s8 as [|b9 s9]; [apply block_ext_refl|].
      destruct s9 as [|b10 s10]; [apply block_ext_refl|].
      destruct s10 as [|b11 s11]; [apply block_ext_refl|].
      destruct s11 as [|b12 s12]; [apply block_ext_refl|].
      destruct s12 as [|b13 s13]; [apply block_ext_refl|].
      destruct s13 as [|b14 s14]; [apply block_ext_refl|].
      destruct s14 as [|b15 s15]; [apply block_ext_refl|].
      cbn [List.length Nat.leb List.firstn List.rev List.app].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7; b6; b5; b4; b3; b2; b1] b0); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7; b6; b5; b4; b3; b2] b1); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7; b6; b5; b4; b3] b2); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7; b6; b5; b4] b3); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7; b6; b5] b4); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7; b6] b5); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8; b7] b6); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9; b8] b7); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10; b9] b8); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11; b10] b9); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12; b11] b10); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13; b12] b11); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14; b13] b12); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15; b14] b13); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ [b15] b14); [| cbn [List.length]; lia].
      apply (bwrite_seq_snoc_step _ b o _ nil b15); [| cbn [List.length]; lia].
      apply block_ext_refl.
    Qed.

  End BE.

End MemBytesUnrolled.
