(** * VsetRealization: Track B Rocq 9.2 realization of [frama_c_wp/vset.mlw].

    Realizes [theory Vset] (all 5 functions: [memb], [range], [range_sup],
    [range_inf], [range_all], plus constructive specification lemmas).
    Every theorem is strictly [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude.
Open Scope Z_scope.

Module Vset.
  Import Const.

  Definition set (A : Type) : Type := A -> bool.

  Definition memb {A : Type} (x : A) (s : set A) : bool := s x.

  Definition range (inf sup : Z) : set Z :=
    fun elt => (inf <=? elt) && (elt <=? sup).

  Definition range_sup (sup : Z) : set Z :=
    fun elt => elt <=? sup.

  Definition range_inf (inf : Z) : set Z :=
    fun elt => inf <=? elt.

  Definition range_all : set Z := const true.

  (* Constructive specification lemmas *)

  Theorem memb_range : forall x inf sup : Z,
    memb x (range inf sup) = true <-> inf <= x <= sup.
  Proof.
    intros x inf sup. unfold memb, range.
    rewrite Bool.andb_true_iff, !Z.leb_le. reflexivity.
  Qed.

  Theorem memb_range_sup : forall x sup : Z,
    memb x (range_sup sup) = true <-> x <= sup.
  Proof.
    intros x sup. unfold memb, range_sup. apply Z.leb_le.
  Qed.

  Theorem memb_range_inf : forall x inf : Z,
    memb x (range_inf inf) = true <-> inf <= x.
  Proof.
    intros x inf. unfold memb, range_inf. apply Z.leb_le.
  Qed.

  Theorem memb_range_all : forall x : Z,
    memb x range_all = true.
  Proof. intros x. reflexivity. Qed.

  Theorem range_disjoint_iff : forall a1 b1 a2 b2 : Z,
    a1 <= b1 -> a2 <= b2 ->
    ((forall x : Z, ~ (memb x (range a1 b1) = true /\ memb x (range a2 b2) = true)) <->
     (b1 < a2 \/ b2 < a1)).
  Proof.
    intros a1 b1 a2 b2 H1 H2. split.
    - intros Hd.
      destruct (Z_lt_ge_dec b1 a2) as [Hlt1 | Hge1]; [left; exact Hlt1|].
      destruct (Z_lt_ge_dec b2 a1) as [Hlt2 | Hge2]; [right; exact Hlt2|].
      exfalso. apply (Hd (Z.max a1 a2)). rewrite !memb_range. lia.
    - intros [H | H] x [Hx1 Hx2]; rewrite memb_range in Hx1, Hx2; lia.
  Qed.

End Vset.
