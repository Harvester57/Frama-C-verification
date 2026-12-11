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

End Memory.
