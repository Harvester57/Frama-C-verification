(** * MemoryRealization: Track B Rocq 9.2 realization of [frama_c_wp/memory.mlw].

    Realizes [theory Memory] (0 axioms, 5 lemmas) over address-indexed maps.
    Every theorem is strictly [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude MemAddrRealization.
Open Scope Z_scope.

Module Memory.
  Import Map.
  Import MemAddr.

  (* Memories *)

  Definition sconst (_ : map addr Z) : Prop := True.

  Definition framed (m : map addr addr) : Prop :=
    forall p : addr, region (base p) <= 0 -> region (base (get m p)) <= 0.

  Definition scinit (m : map addr bool) : Prop :=
    forall b : Z, binit b ->
    forall p : addr, base p = b -> get m p = true.

  Definition eqmem {A : Type} (m1 m2 : map addr A) (p : addr) (n : Z) : Prop :=
    forall q : addr, included q 1 p n -> get m1 q = get m2 q.

  Definition memcpy {A : Type}
    (m0 : map addr A) (a0 : addr)
    (m1 : map addr A) (a1 : addr) (s : Z) : map addr A :=
    fun p : addr =>
      if separatedb p 1 a0 s then get m0 p
      else
        let off := offset a1 - offset a0 + offset p in
        get m1 (mkaddr (base a1) off).

  Theorem eqmem_single : forall {A : Type} (m1 m2 : map addr A) (p : addr),
    eqmem m1 m2 p 1 <-> get m1 p = get m2 p.
  Proof.
    intros A m1 m2 p. unfold eqmem. split.
    - intros H. apply H. unfold included. destruct p. lia.
    - intros E q Hq. destruct p as [b o], q as [b' o'].
      unfold included in Hq. specialize (Hq ltac:(lia)). cbn in Hq.
      destruct Hq as (_ & -> & H1 & H2).
      replace o' with o by lia. exact E.
  Qed.

  Theorem eqmem_included : forall {A : Type} (m1 m2 : map addr A) (p q : addr) (a b : Z),
    included p a q b -> eqmem m1 m2 q b -> eqmem m1 m2 p a.
  Proof.
    intros A m1 m2 p q a b Hi He r Hr. apply He.
    unfold included in *. intros _.
    specialize (Hr ltac:(lia)).
    destruct (Z.le_gt_cases a 0) as [Ha|Ha]; [lia|].
    specialize (Hi ltac:(lia)). lia.
  Qed.

  Theorem eqmem_sym : forall {A : Type} (m1 m2 : map addr A) (p : addr) (a : Z),
    eqmem m1 m2 p a -> eqmem m2 m1 p a.
  Proof.
    intros A m1 m2 p a H q Hq. symmetry. apply H. exact Hq.
  Qed.

  Theorem eqmem_update : forall {A : Type} (m0 : map addr A) (v : A) (p q : addr) (n' : Z),
    separated p 1 q n' -> eqmem m0 (set m0 p v) q n'.
  Proof.
    intros A m0 v p q n' Hs r Hr. unfold get, set. cbn [dec_eqb DecEq_addr].
    destruct (addr_eqb r p) eqn:E; [|reflexivity].
    apply addr_eqb_spec in E. subst r.
    exfalso. unfold included, separated in *. specialize (Hr ltac:(lia)). lia.
  Qed.

  Theorem eqmem_memcpy : forall {A : Type} (m0 m1 : map addr A) (p p' q : addr) (n n' : Z),
    separated p n p' n' -> eqmem m0 (memcpy m0 p m1 q n) p' n'.
  Proof.
    intros A m0 m1 p p' q n n' Hs r Hr. unfold get, memcpy.
    destruct (separatedb r 1 p n) eqn:E; [reflexivity|].
    exfalso.
    assert (Hn : ~ separated r 1 p n) by (rewrite <- separatedb_spec; congruence).
    apply Hn. unfold included, separated in *. specialize (Hr ltac:(lia)). lia.
  Qed.

  (* Constructive shift, separation, eqmem, and memcpy helper lemmas *)

  Lemma get_set_shift_same : forall {A : Type} (m : map addr A) (p : addr) (i j : Z) (v : A),
    i = j -> get (set m (shift p i) v) (shift p j) = v.
  Proof.
    intros A m p i j v ->. apply get_set_same.
  Qed.

  Lemma get_set_shift_other : forall {A : Type} (m : map addr A) (p : addr) (i j : Z) (v : A),
    i <> j -> get (set m (shift p i) v) (shift p j) = get m (shift p j).
  Proof.
    intros A m p i j v Hneq. apply get_set_other.
    intro E. apply shift_inj in E. apply Hneq. symmetry. exact E.
  Qed.

  Lemma get_set_shift_separated : forall {A : Type} (m : map addr A) (p : addr) (lp : Z) (q : addr) (lq i j : Z) (v : A),
    separated p lp q lq ->
    0 <= i < lp ->
    0 <= j < lq ->
    get (set m (shift p i) v) (shift q j) = get m (shift q j).
  Proof.
    intros A m p lp q lq i j v Hs Hi Hj.
    apply get_set_other.
    exact (separated_shift_neq_sym p lp q lq i j Hs Hi Hj).
  Qed.

  Lemma get_set_separated : forall {A : Type} (m : map addr A) (p q : addr) (v : A),
    separated p 1 q 1 ->
    get (set m p v) q = get m q.
  Proof.
    intros A m p q v Hs.
    rewrite <- (shift_0 p), <- (shift_0 q).
    apply (get_set_shift_separated m p 1 q 1 0 0 v Hs); lia.
  Qed.

  Lemma eqmem_refl : forall {A : Type} (m : map addr A) (p : addr) (n : Z),
    eqmem m m p n.
  Proof. intros A m p n q _. reflexivity. Qed.

  Lemma eqmem_trans : forall {A : Type} (m1 m2 m3 : map addr A) (p : addr) (n : Z),
    eqmem m1 m2 p n -> eqmem m2 m3 p n -> eqmem m1 m3 p n.
  Proof.
    intros A m1 m2 m3 p n H12 H23 q Hq.
    transitivity (get m2 q); [apply H12 | apply H23]; exact Hq.
  Qed.

  Lemma eqmem_get_shift : forall {A : Type} (m1 m2 : map addr A) (p : addr) (n i : Z),
    eqmem m1 m2 p n ->
    0 <= i < n ->
    get m1 (shift p i) = get m2 (shift p i).
  Proof.
    intros A m1 m2 p n i He Hi.
    apply He. apply included_shift_1. exact Hi.
  Qed.

  Lemma eqmem_shift_subrange : forall {A : Type} (m1 m2 : map addr A) (p : addr) (n i k : Z),
    eqmem m1 m2 p n ->
    0 <= i -> 0 <= k -> i + k <= n ->
    eqmem m1 m2 (shift p i) k.
  Proof.
    intros A m1 m2 p n i k He Hi Hk Hik.
    apply (eqmem_included m1 m2 (shift p i) p k n); [|exact He].
    apply included_shift_subrange; assumption.
  Qed.

  Lemma eqmem_set_shift_outside : forall {A : Type} (m : map addr A) (p : addr) (n i : Z) (v : A),
    (i < 0 \/ n <= i) ->
    eqmem m (set m (shift p i) v) p n.
  Proof.
    intros A m p n i v Hout. apply eqmem_update.
    unfold separated, shift. cbn [base offset]. lia.
  Qed.

  Lemma get_memcpy_inside : forall {A : Type} (m0 m1 : map addr A) (a0 a1 : addr) (s i : Z),
    0 <= i < s ->
    get (memcpy m0 a0 m1 a1 s) (shift a0 i) = get m1 (shift a1 i).
  Proof.
    intros A m0 m1 [b0 o0] [b1 o1] s i Hi.
    unfold memcpy, get, shift. cbn [base offset].
    destruct (separatedb (mkaddr b0 (o0 + i)) 1 (mkaddr b0 o0) s) eqn:E.
    - apply separatedb_spec in E. unfold separated in E. cbn [base offset] in E. lia.
    - cbv zeta. cbn [base offset]. f_equal. f_equal. lia.
  Qed.

  Lemma get_memcpy_outside : forall {A : Type} (m0 m1 : map addr A) (a0 a1 p : addr) (s : Z),
    separated p 1 a0 s ->
    get (memcpy m0 a0 m1 a1 s) p = get m0 p.
  Proof.
    intros A m0 m1 a0 a1 p s Hs.
    unfold get, memcpy.
    apply separatedb_spec in Hs. rewrite Hs. reflexivity.
  Qed.

  Lemma get_memcpy_separated : forall {A : Type} (m0 m1 : map addr A) (a0 a1 q : addr) (s lq j : Z),
    separated a0 s q lq ->
    0 <= j < lq ->
    get (memcpy m0 a0 m1 a1 s) (shift q j) = get m0 (shift q j).
  Proof.
    intros A m0 m1 a0 a1 q s lq j Hs Hj.
    apply get_memcpy_outside.
    unfold separated, shift in *. cbn [base offset] in *. lia.
  Qed.

End Memory.
