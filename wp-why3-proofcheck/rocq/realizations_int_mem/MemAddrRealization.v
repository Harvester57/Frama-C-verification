(** * MemAddrRealization: Track B Rocq 9.2 realization of [frama_c_wp/memaddr.mlw].

    Realizes [theory MemAddr] (8 axioms, 8 lemmas = 16 named theorems) with
    lexicographic pointer order, Cantor-pairing zig-zag [int_of_addr]/[addr_of_int]
    bijection, and identity offset table. Every theorem is strictly
    [Closed under the global context]. *)

From Stdlib Require Import Cantor.
From WpWhy3IntMem Require Import IntMemPrelude.
Open Scope Z_scope.

Module MemAddrHelpers.
  Definition zz (z : Z) : nat := Z.to_nat (if 0 <=? z then 2 * z else - 2 * z - 1).

  Definition unzz (n : nat) : Z :=
    let z := Z.of_nat n in if Z.even z then z / 2 else - ((z + 1) / 2).

  Lemma unzz_zz : forall z : Z, unzz (zz z) = z.
  Proof.
    intros z. unfold unzz, zz.
    destruct (Z.leb_spec 0 z) as [H|H]; rewrite Z2Nat.id by lia; cbv zeta.
    - assert (E : Z.even (2 * z) = true) by (apply Z.even_spec; exists z; ring).
      rewrite E, Z.mul_comm, Z.div_mul by lia. reflexivity.
    - assert (E : Z.even (- 2 * z - 1) = false).
      { apply Bool.not_true_iff_false. rewrite Z.even_spec. intros [k Hk]. lia. }
      rewrite E. replace (- 2 * z - 1 + 1) with ((- z) * 2) by ring.
      rewrite Z.div_mul by lia. lia.
  Qed.
End MemAddrHelpers.

Module MemAddr.
  Import Map.

  Record addr : Type := mkaddr { base : Z; offset : Z }.
  Definition malloc : Type := map Z Z.

  Definition addr_eqb (p q : addr) : bool :=
    Z.eqb (base p) (base q) && Z.eqb (offset p) (offset q).

  Lemma addr_eqb_spec : forall p q : addr, addr_eqb p q = true <-> p = q.
  Proof.
    intros [b1 o1] [b2 o2]. unfold addr_eqb. cbn.
    rewrite andb_true_iff, !Z.eqb_eq.
    split; [intros [-> ->]; reflexivity | intros E; injection E; auto].
  Qed.

  #[export] Instance Inhabited_addr : Inhabited addr := { default_val := mkaddr 0 0 }.
  #[export] Instance DecEq_addr : DecEq addr := {
    dec_eqb := addr_eqb;
    dec_eqb_spec := addr_eqb_spec
  }.

  (* Special addresses *)

  Definition null : addr := mkaddr 0 0.
  Definition global (b : Z) : addr := mkaddr b 0.

  (* Pointer arithmetic *)

  Definition addr_le (p q : addr) : Prop :=
    base p < base q \/ (base p = base q /\ offset p <= offset q).
  Definition addr_lt (p q : addr) : Prop :=
    base p < base q \/ (base p = base q /\ offset p < offset q).
  Definition addr_le_bool (p q : addr) : bool :=
    (base p <? base q) || (Z.eqb (base p) (base q) && (offset p <=? offset q)).
  Definition addr_lt_bool (p q : addr) : bool :=
    (base p <? base q) || (Z.eqb (base p) (base q) && (offset p <? offset q)).

  Theorem addr_le_def : forall p q : addr,
    base p = base q -> (addr_le p q <-> offset p <= offset q).
  Proof. intros p q Hb. unfold addr_le. lia. Qed.

  Theorem addr_lt_def : forall p q : addr,
    base p = base q -> (addr_lt p q <-> offset p < offset q).
  Proof. intros p q Hb. unfold addr_lt. lia. Qed.

  Theorem addr_le_bool_def : forall p q : addr,
    addr_le p q <-> addr_le_bool p q = true.
  Proof.
    intros p q. unfold addr_le, addr_le_bool.
    rewrite orb_true_iff, andb_true_iff, Z.ltb_lt, Z.eqb_eq, Z.leb_le. reflexivity.
  Qed.

  Theorem addr_lt_bool_def : forall p q : addr,
    addr_lt p q <-> addr_lt_bool p q = true.
  Proof.
    intros p q. unfold addr_lt, addr_lt_bool.
    rewrite orb_true_iff, andb_true_iff, !Z.ltb_lt, Z.eqb_eq. reflexivity.
  Qed.

  Definition shift (p : addr) (k : Z) : addr := mkaddr (base p) (offset p + k).

  (* Validity *)

  Definition valid_rw (m : malloc) (p : addr) (n : Z) : Prop :=
    n > 0 -> (0 < base p /\ 0 <= offset p /\ offset p + n <= get m (base p)).

  Definition valid_rd (m : malloc) (p : addr) (n : Z) : Prop :=
    n > 0 -> (0 <> base p /\ 0 <= offset p /\ offset p + n <= get m (base p)).

  Definition valid_obj (m : malloc) (p : addr) : Prop :=
    0 <> base p /\ 0 <= offset p /\ offset p <= get m (base p) /\ get m (base p) > 0.

  Definition invalid (m : malloc) (p : addr) (n : Z) : Prop :=
    n <= 0 \/ base p = 0 \/ get m (base p) <= offset p \/ offset p + n <= 0.

  Theorem valid_rw_rd : forall (m : malloc) (p : addr) (n : Z),
    valid_rw m p n -> valid_rd m p n.
  Proof. intros m p n H Hn. unfold valid_rw, valid_rd in *. specialize (H Hn). lia. Qed.

  Theorem valid_string : forall (m : malloc) (p : addr),
    base p < 0 -> 0 <= offset p < get m (base p) ->
    (valid_rd m p 1 /\ ~ valid_rw m p 1).
  Proof.
    intros m p Hb Ho. unfold valid_rd, valid_rw.
    split; [intros _; lia | intros H; specialize (H ltac:(lia)); lia].
  Qed.

  (* Separation and inclusion *)

  Definition included (p : addr) (lp : Z) (q : addr) (lq : Z) : Prop :=
    lp > 0 -> (lq >= 0 /\ base p = base q /\ offset q <= offset p /\ offset p + lp <= offset q + lq).

  Definition separated (p : addr) (lp : Z) (q : addr) (lq : Z) : Prop :=
    lp <= 0 \/ lq <= 0 \/ base p <> base q \/ offset q + lq <= offset p \/ offset p + lp <= offset q.

  Definition separatedb (p : addr) (lp : Z) (q : addr) (lq : Z) : bool :=
    (lp <=? 0) || (lq <=? 0) || negb (Z.eqb (base p) (base q))
    || (offset q + lq <=? offset p) || (offset p + lp <=? offset q).

  Lemma separatedb_spec : forall p lp q lq,
    separatedb p lp q lq = true <-> separated p lp q lq.
  Proof.
    intros p lp q lq. unfold separatedb, separated.
    rewrite !orb_true_iff, negb_true_iff, !Z.leb_le, Z.eqb_neq. tauto.
  Qed.

  Theorem separated_1 : forall (p q : addr) (lp lq i j : Z),
    separated p lp q lq ->
    offset p <= i < offset p + lp ->
    offset q <= j < offset q + lq ->
    mkaddr (base p) i <> mkaddr (base q) j.
  Proof.
    intros p q lp lq i j Hs Hi Hj E. unfold separated in Hs.
    injection E as E1 E2. lia.
  Qed.

  Theorem separated_included : forall (p q : addr) (lp lq : Z),
    lp > 0 -> lq > 0 -> separated p lp q lq -> included p lp q lq -> False.
  Proof.
    intros p q lp lq Hp Hq Hs Hi. unfold separated, included in *.
    specialize (Hi Hp). lia.
  Qed.

  Theorem included_trans : forall (p q r : addr) (lp lq lr : Z),
    included p lp q lq -> included q lq r lr -> included p lp r lr.
  Proof.
    intros p q r lp lq lr H1 H2 Hp. unfold included in *.
    specialize (H1 Hp). specialize (H2 ltac:(lia)). lia.
  Qed.

  Theorem separated_trans : forall (p q r : addr) (lp lq lr : Z),
    included p lp q lq -> separated q lq r lr -> separated p lp r lr.
  Proof.
    intros p q r lp lq lr H1 H2. unfold included, separated in *.
    destruct (Z.le_gt_cases lp 0) as [Hp|Hp]; [left; exact Hp|].
    specialize (H1 ltac:(lia)). lia.
  Qed.

  Theorem separated_sym : forall (p q : addr) (lp lq : Z),
    separated p lp q lq <-> separated q lq p lp.
  Proof. intros p q lp lq. unfold separated. lia. Qed.

  (* Regions *)

  Definition binit (_ : Z) : Prop := False.
  Definition region (_ : Z) : Z := 0.
  Definition linked (_ : malloc) : Prop := True.

  (* Physical Address *)

  Definition static_malloc (_ : Z) : Z := 1.

  Definition statically_allocated (b : Z) : Prop :=
    b = 0 \/ static_malloc b > 0.

  Theorem valid_pointers_are_statically_allocated : forall (a : addr) (m : malloc) (n : Z),
    n > 0 -> valid_rd m a n -> statically_allocated (base a).
  Proof.
    intros a m n _ _. right. unfold static_malloc. lia.
  Qed.

  Definition int_of_addr (p : addr) : Z :=
    Z.of_nat (Cantor.to_nat (MemAddrHelpers.zz (base p), MemAddrHelpers.zz (offset p))).

  Definition addr_of_int (n : Z) : addr :=
    let '(a, b) := Cantor.of_nat (Z.to_nat n) in
    mkaddr (MemAddrHelpers.unzz a) (MemAddrHelpers.unzz b).

  Theorem addr_of_null : int_of_addr null = 0.
  Proof. reflexivity. Qed.

  Theorem addr_of_int_bijection : forall p : addr,
    statically_allocated (base p) -> addr_of_int (int_of_addr p) = p.
  Proof.
    intros [b o] _. unfold addr_of_int, int_of_addr. cbn [base offset].
    rewrite Nat2Z.id, Cantor.cancel_of_to, !MemAddrHelpers.unzz_zz. reflexivity.
  Qed.

  (* Table of offsets *)

  Definition table : Type := unit.
  Definition table_of_base (_ : Z) : table := tt.
  Definition table_to_offset (_ : table) (o : Z) : Z := o.

  Theorem table_to_offset_zero : forall t : table, table_to_offset t 0 = 0.
  Proof. intros t. reflexivity. Qed.

  Theorem table_to_offset_monotonic : forall (t : table) (o1 o2 : Z),
    o1 <= o2 <-> table_to_offset t o1 <= table_to_offset t o2.
  Proof. intros t o1 o2. unfold table_to_offset. reflexivity. Qed.

  (* Constructive pointer-shift, separation, and validity subrange lemmas *)

  Lemma base_shift : forall (p : addr) (i : Z),
    base (shift p i) = base p.
  Proof. intros p i. reflexivity. Qed.

  Lemma offset_shift : forall (p : addr) (i : Z),
    offset (shift p i) = offset p + i.
  Proof. intros p i. reflexivity. Qed.

  Lemma shift_0 : forall p : addr,
    shift p 0 = p.
  Proof. intros [b o]. unfold shift. cbn [base offset]. f_equal. lia. Qed.

  Lemma shift_shift : forall (p : addr) (i j : Z),
    shift (shift p i) j = shift p (i + j).
  Proof. intros [b o] i j. unfold shift. cbn [base offset]. f_equal. lia. Qed.

  Lemma shift_inj : forall (p : addr) (i j : Z),
    shift p i = shift p j <-> i = j.
  Proof.
    intros [b o] i j. unfold shift. cbn [base offset].
    split; [intro H; injection H; lia | intros ->; reflexivity].
  Qed.

  Lemma shift_neq_iff : forall (p q : addr) (i j : Z),
    shift p i <> shift q j <-> base p <> base q \/ offset p + i <> offset q + j.
  Proof.
    intros [bp op] [bq oq] i j. unfold shift. cbn [base offset].
    split.
    - intros Hneq. destruct (Z.eq_dec bp bq) as [Hb|Hb]; [|left; exact Hb].
      right. intros Ho. apply Hneq. subst. f_equal. exact Ho.
    - intros [Hb|Ho] E; injection E as E1 E2; contradiction.
  Qed.

  Lemma separated_shift_neq : forall (p : addr) (lp : Z) (q : addr) (lq i j : Z),
    separated p lp q lq ->
    0 <= i < lp ->
    0 <= j < lq ->
    shift p i <> shift q j.
  Proof.
    intros [bp op] lp [bq oq] lq i j Hs Hi Hj E.
    unfold separated, shift in *. cbn [base offset] in *.
    injection E as E1 E2. lia.
  Qed.

  Lemma separated_shift_neq_sym : forall (p : addr) (lp : Z) (q : addr) (lq i j : Z),
    separated p lp q lq ->
    0 <= i < lp ->
    0 <= j < lq ->
    shift q j <> shift p i.
  Proof.
    intros p lp q lq i j Hs Hi Hj E.
    exact (separated_shift_neq p lp q lq i j Hs Hi Hj (eq_sym E)).
  Qed.

  Lemma valid_rw_shift_subrange : forall (m : malloc) (p : addr) (n i k : Z),
    valid_rw m p n ->
    0 <= i ->
    0 <= k ->
    i + k <= n ->
    valid_rw m (shift p i) k.
  Proof.
    intros m [b o] n i k H Hi Hk Hik Hkpos.
    unfold valid_rw, shift in *. cbn [base offset] in *.
    specialize (H ltac:(lia)). lia.
  Qed.

  Lemma valid_rd_shift_subrange : forall (m : malloc) (p : addr) (n i k : Z),
    valid_rd m p n ->
    0 <= i ->
    0 <= k ->
    i + k <= n ->
    valid_rd m (shift p i) k.
  Proof.
    intros m [b o] n i k H Hi Hk Hik Hkpos.
    unfold valid_rd, shift in *. cbn [base offset] in *.
    specialize (H ltac:(lia)). lia.
  Qed.

  Lemma valid_rw_shift_1 : forall (m : malloc) (p : addr) (n i : Z),
    valid_rw m p n ->
    0 <= i < n ->
    valid_rw m (shift p i) 1.
  Proof.
    intros m p n i H Hi.
    apply (valid_rw_shift_subrange m p n i 1 H); lia.
  Qed.

  Lemma valid_rd_shift_1 : forall (m : malloc) (p : addr) (n i : Z),
    valid_rd m p n ->
    0 <= i < n ->
    valid_rd m (shift p i) 1.
  Proof.
    intros m p n i H Hi.
    apply (valid_rd_shift_subrange m p n i 1 H); lia.
  Qed.

  Lemma valid_rw_mono : forall (m : malloc) (p : addr) (n k : Z),
    valid_rw m p n ->
    k <= n ->
    valid_rw m p k.
  Proof.
    intros m p n k H Hkn Hkpos. unfold valid_rw in *.
    specialize (H ltac:(lia)). lia.
  Qed.

  Lemma valid_rd_mono : forall (m : malloc) (p : addr) (n k : Z),
    valid_rd m p n ->
    k <= n ->
    valid_rd m p k.
  Proof.
    intros m p n k H Hkn Hkpos. unfold valid_rd in *.
    specialize (H ltac:(lia)). lia.
  Qed.

  Lemma included_shift_subrange : forall (p : addr) (n i k : Z),
    0 <= i ->
    0 <= k ->
    i + k <= n ->
    included (shift p i) k p n.
  Proof.
    intros [b o] n i k Hi Hk Hik Hkpos.
    unfold included, shift. cbn [base offset]. lia.
  Qed.

  Lemma included_shift_1 : forall (p : addr) (n i : Z),
    0 <= i < n ->
    included (shift p i) 1 p n.
  Proof.
    intros p n i Hi. apply (included_shift_subrange p n i 1); lia.
  Qed.

  Lemma separated_shift_subrange : forall (p : addr) (lp : Z) (q : addr) (lq ip kp iq kq : Z),
    separated p lp q lq ->
    0 <= ip -> 0 <= kp -> ip + kp <= lp ->
    0 <= iq -> 0 <= kq -> iq + kq <= lq ->
    separated (shift p ip) kp (shift q iq) kq.
  Proof.
    intros p lp q lq ip kp iq kq Hs Hip Hkp Hipk Hiq Hkq Hiqk.
    apply (separated_trans (shift p ip) p (shift q iq) kp lp kq).
    - apply (included_shift_subrange p lp ip kp); assumption.
    - apply separated_sym.
      apply (separated_trans (shift q iq) q p kq lq lp).
      + apply (included_shift_subrange q lq iq kq); assumption.
      + apply separated_sym. exact Hs.
  Qed.

  Lemma separated_shift_disjoint : forall (p : addr) (a b c d : Z),
    b <= c \/ d <= a ->
    separated (shift p a) (b - a) (shift p c) (d - c).
  Proof.
    intros [bp op] a b c d H. unfold separated, shift. cbn [base offset]. lia.
  Qed.

End MemAddr.
