From Stdlib Require Import ZArith Bool List Lia.
From HptmapVerified Require Import HptKeyBits.
Import ListNotations.
Open Scope Z_scope.

(** * Core Pure Big-Endian Patricia Tree ([ptree V])

    Canonical representation of finite maps [Z -> V] with path compression:
    - [Empty] represents the empty map.
    - [Leaf k v] represents the singleton map [{k |-> v}].
    - [Branch p b l r] represents the disjoint union of two non-empty subtrees
      [l] and [r] sharing masked prefix [p = mask_prefix u b] on encoded keys
      [u = encode_key k], with bit [b = false] in [l] and [b = true] in [r].

    Every constructor-allocating operation comes in an [_hc] form parameterized
    by a pure interning hook [intern : ptree V -> ptree V] (specification:
    [forall t, intern t = t]), so extracted OCaml stays 100% pure while the
    adapter can pass weak-table hash-consing. The standard operations specialize
    [intern := fun t => t]. *)

Inductive ptree (V : Type) : Type :=
| Empty : ptree V
| Leaf : Z -> V -> ptree V
| Branch : Z -> Z -> ptree V -> ptree V -> ptree V.

Arguments Empty {V}.
Arguments Leaf {V} _ _.
Arguments Branch {V} _ _ _ _.

(** * Basic Metadata and Lookup *)

Definition ne_prefix {V : Type} (t : ptree V) : Z :=
  match t with
  | Empty => 0
  | Leaf k _ => encode_key k
  | Branch p _ _ _ => p
  end.

Definition ne_bit {V : Type} (t : ptree V) : Z :=
  match t with
  | Empty => -1
  | Leaf _ _ => -1
  | Branch _ b _ _ => b
  end.

Fixpoint pt_find_aux {V : Type} (k u : Z) (t : ptree V) : option V :=
  match t with
  | Empty => None
  | Leaf k' v => if Z.eqb k k' then Some v else None
  | Branch _ b l r =>
      if Z.testbit u b then pt_find_aux k u r else pt_find_aux k u l
  end.

Definition pt_find {V : Type} (k : Z) (t : ptree V) : option V :=
  pt_find_aux k (encode_key k) t.

Definition pt_mem {V : Type} (k : Z) (t : ptree V) : bool :=
  match pt_find k t with
  | Some _ => true
  | None => false
  end.

Definition pt_empty {V : Type} : ptree V := Empty.

Definition pt_is_empty {V : Type} (t : ptree V) : bool :=
  match t with
  | Empty => true
  | _ => false
  end.

Definition pt_singleton_hc {V : Type} (intern : ptree V -> ptree V)
    (k : Z) (v : V) : ptree V :=
  intern (Leaf k v).

Definition pt_singleton {V : Type} (k : Z) (v : V) : ptree V :=
  Leaf k v.

Definition pt_is_singleton {V : Type} (t : ptree V) : option (Z * V) :=
  match t with
  | Leaf k v => Some (k, v)
  | _ => None
  end.

(** * Canonical Well-Formedness Invariant *)

Inductive wf_ne {V : Type} : ptree V -> Prop :=
| wf_leaf : forall k v, wf_ne (Leaf k v)
| wf_branch : forall p b l r,
    0 <= b ->
    0 <= p ->
    mask_prefix p b = p ->
    wf_ne l ->
    wf_ne r ->
    ne_bit l < b ->
    ne_bit r < b ->
    match_prefix (ne_prefix l) p b = true ->
    match_prefix (ne_prefix r) p b = true ->
    Z.testbit (ne_prefix l) b = false ->
    Z.testbit (ne_prefix r) b = true ->
    wf_ne (Branch p b l r).

Inductive wf_ptree {V : Type} : ptree V -> Prop :=
| wf_empty : wf_ptree Empty
| wf_some : forall t, wf_ne t -> wf_ptree t.

Lemma wf_ne_not_empty : forall {V : Type}, ~ wf_ne (@Empty V).
Proof.
  intros V H. inversion H.
Qed.

Lemma wf_ne_prefix_nonneg : forall {V : Type} (t : ptree V),
  wf_ne t -> 0 <= ne_prefix t.
Proof.
  intros V t H. destruct H; simpl.
  - apply encode_key_nonneg.
  - exact H0.
Qed.

Lemma wf_ne_bit_lower : forall {V : Type} (t : ptree V),
  wf_ne t -> -1 <= ne_bit t.
Proof.
  intros V t H. destruct H; simpl; lia.
Qed.

Lemma wf_ne_key_bits : forall {V : Type} (t : ptree V),
  wf_ne t ->
  forall k v, pt_find k t = Some v ->
  forall i, ne_bit t < i ->
  Z.testbit (encode_key k) i = Z.testbit (ne_prefix t) i.
Proof.
  intros V t Hwf. induction Hwf; intros k0 v0 Hfind i Hi.
  - unfold pt_find in Hfind. simpl in Hfind.
    destruct (Z.eqb k0 k) eqn:Hk; [| discriminate].
    apply Z.eqb_eq in Hk. subst k0. reflexivity.
  - unfold pt_find in Hfind. simpl in Hfind.
    simpl in Hi. simpl.
    destruct (Z.testbit (encode_key k0) b) eqn:Hb.
    + specialize (IHHwf2 k0 v0 Hfind i ltac:(lia)).
      rewrite IHHwf2.
      apply match_prefix_testbit_above with (b := b); lia || exact H5.
    + specialize (IHHwf1 k0 v0 Hfind i ltac:(lia)).
      rewrite IHHwf1.
      apply match_prefix_testbit_above with (b := b); lia || exact H4.
Qed.

Lemma wf_ne_find_l : forall {V : Type} p b (l r : ptree V),
  wf_ne (Branch p b l r) ->
  forall k v, pt_find k l = Some v ->
  match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = false.
Proof.
  intros V p b l r Hwf k v Hfind.
  inversion Hwf as [| ? ? ? ? Hb Hp Hmp Hwfl Hwfr Hbl Hbr Hpl Hpr Htl Htr]; subst.
  split.
  - apply match_prefix_bits; [exact Hb | exact Hmp |].
    intros i Hi.
    rewrite (wf_ne_key_bits l Hwfl k v Hfind i ltac:(lia)).
    apply match_prefix_testbit_above with (b := b); [exact Hb | exact Hi | exact Hpl].
  - rewrite (wf_ne_key_bits l Hwfl k v Hfind b ltac:(lia)).
    exact Htl.
Qed.

Lemma wf_ne_find_r : forall {V : Type} p b (l r : ptree V),
  wf_ne (Branch p b l r) ->
  forall k v, pt_find k r = Some v ->
  match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = true.
Proof.
  intros V p b l r Hwf k v Hfind.
  inversion Hwf as [| ? ? ? ? Hb Hp Hmp Hwfl Hwfr Hbl Hbr Hpl Hpr Htl Htr]; subst.
  split.
  - apply match_prefix_bits; [exact Hb | exact Hmp |].
    intros i Hi.
    rewrite (wf_ne_key_bits r Hwfr k v Hfind i ltac:(lia)).
    apply match_prefix_testbit_above with (b := b); [exact Hb | exact Hi | exact Hpr].
  - rewrite (wf_ne_key_bits r Hwfr k v Hfind b ltac:(lia)).
    exact Htr.
Qed.

Lemma wf_ne_find_branch_prefix : forall {V : Type} p b (l r : ptree V),
  wf_ne (Branch p b l r) ->
  forall k v, pt_find k (Branch p b l r) = Some v ->
  match_prefix (encode_key k) p b = true.
Proof.
  intros V p b l r Hwf k v Hfind.
  unfold pt_find in Hfind. simpl in Hfind.
  destruct (Z.testbit (encode_key k) b) eqn:Hb.
  - eapply wf_ne_find_r; eauto.
  - eapply wf_ne_find_l; eauto.
Qed.

Lemma wf_ne_find_outside_branch : forall {V : Type} p b (l r : ptree V),
  wf_ne (Branch p b l r) ->
  forall k, match_prefix (encode_key k) p b = false ->
  pt_find k (Branch p b l r) = None.
Proof.
  intros V p b l r Hwf k Hmp.
  destruct (pt_find k (Branch p b l r)) as [v|] eqn:Hfind; [| reflexivity].
  pose proof (wf_ne_find_branch_prefix p b l r Hwf k v Hfind) as Htrue.
  congruence.
Qed.

Lemma wf_ne_find_l_none_if_bit_true : forall {V : Type} p b (l r : ptree V),
  wf_ne (Branch p b l r) ->
  forall k, Z.testbit (encode_key k) b = true ->
  pt_find k l = None.
Proof.
  intros V p b l r Hwf k Hb.
  destruct (pt_find k l) as [v|] eqn:Hfind; [| reflexivity].
  pose proof (wf_ne_find_l p b l r Hwf k v Hfind) as [_ Hfalse].
  congruence.
Qed.

Lemma wf_ne_find_r_none_if_bit_false : forall {V : Type} p b (l r : ptree V),
  wf_ne (Branch p b l r) ->
  forall k, Z.testbit (encode_key k) b = false ->
  pt_find k r = None.
Proof.
  intros V p b l r Hwf k Hb.
  destruct (pt_find k r) as [v|] eqn:Hfind; [| reflexivity].
  pose proof (wf_ne_find_r p b l r Hwf k v Hfind) as [_ Htrue].
  congruence.
Qed.

Lemma wf_ne_nonempty : forall {V : Type} (t : ptree V),
  wf_ne t -> exists k v, pt_find k t = Some v.
Proof.
  intros V t Hwf. induction Hwf.
  - exists k, v. unfold pt_find. simpl. rewrite Z.eqb_refl. reflexivity.
  - destruct IHHwf1 as [k [v Hfind]].
    exists k, v.
    assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
    pose proof (wf_ne_find_l p b l r Hbr k v Hfind) as [_ Hbit].
    unfold pt_find. simpl. rewrite Hbit. exact Hfind.
Qed.

Lemma wf_ne_find_match_prefix_above : forall {V : Type} (t : ptree V) p b,
  wf_ne t ->
  0 <= b -> 0 <= p -> mask_prefix p b = p ->
  ne_bit t < b ->
  match_prefix (ne_prefix t) p b = true ->
  forall k v, pt_find k t = Some v ->
  match_prefix (encode_key k) p b = true /\
  Z.testbit (encode_key k) b = Z.testbit (ne_prefix t) b.
Proof.
  intros V t p b Hwf Hb Hp Hmp Hlt Hpref k v Hfind.
  split.
  - apply match_prefix_bits; [exact Hb | exact Hmp |].
    intros i Hi.
    rewrite (wf_ne_key_bits t Hwf k v Hfind i ltac:(lia)).
    apply match_prefix_testbit_above with (b := b); [exact Hb | exact Hi | exact Hpref].
  - apply wf_ne_key_bits with (v := v); [exact Hwf | exact Hfind | exact Hlt].
Qed.

(** Key structural lemma: any well-formed non-empty tree whose keys all lie
    under [(p, b)] with bit [b = bval] satisfies the local child invariant
    for [Branch p b]. *)
Lemma wf_ne_subset_prefix : forall {V : Type} (t : ptree V) p b bval,
  wf_ne t ->
  0 <= b -> 0 <= p -> mask_prefix p b = p ->
  (forall k v, pt_find k t = Some v ->
     match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = bval) ->
  ne_bit t < b /\
  match_prefix (ne_prefix t) p b = true /\
  Z.testbit (ne_prefix t) b = bval.
Proof.
  intros V t p b bval Hwf Hb Hp Hmp Hkeys.
  destruct Hwf as [k v | p' b' l r Hb' Hp' Hmp' Hwfl Hwfr Hbl Hbr Hpl Hpr Htl Htr].
  - simpl.
    assert (Hf : pt_find k (Leaf k v) = Some v).
    { unfold pt_find. simpl. rewrite Z.eqb_refl. reflexivity. }
    destruct (Hkeys k v Hf) as [H1 H2].
    repeat split; try lia; assumption.
  - simpl.
    assert (Hnode : wf_ne (Branch p' b' l r)) by (constructor; assumption).
    destruct (wf_ne_nonempty l Hwfl) as [kl [vl Hfl]].
    destruct (wf_ne_nonempty r Hwfr) as [kr [vr Hfr]].
    pose proof (wf_ne_find_l p' b' l r Hnode kl vl Hfl) as [Hmpl Hbitl].
    pose proof (wf_ne_find_r p' b' l r Hnode kr vr Hfr) as [Hmpr Hbitr].
    assert (Hfl' : pt_find kl (Branch p' b' l r) = Some vl).
    { unfold pt_find. simpl. rewrite Hbitl. exact Hfl. }
    assert (Hfr' : pt_find kr (Branch p' b' l r) = Some vr).
    { unfold pt_find. simpl. rewrite Hbitr. exact Hfr. }
    destruct (Hkeys kl vl Hfl') as [Hkl_p Hkl_b].
    destruct (Hkeys kr vr Hfr') as [Hkr_p Hkr_b].
    assert (Hlt : b' < b).
    { destruct (Z_lt_ge_dec b' b) as [Hlt | Hge]; [exact Hlt |].
      exfalso.
      destruct (Z.eq_dec b' b) as [Heq | Hne].
      - subst b'. congruence.
      - assert (Hgt : b < b') by lia.
        pose proof (match_prefix_testbit_above (encode_key kl) p b b' Hb Hgt Hkl_p) as El.
        pose proof (match_prefix_testbit_above (encode_key kr) p b b' Hb Hgt Hkr_p) as Er.
        congruence. }
    repeat split; [exact Hlt | |].
    + apply match_prefix_bits; [exact Hb | exact Hmp |].
      intros i Hi.
      rewrite <- (match_prefix_testbit_above (encode_key kl) p' b' i Hb' ltac:(lia) Hmpl).
      apply match_prefix_testbit_above with (b := b); [exact Hb | exact Hi | exact Hkl_p].
    + rewrite <- (match_prefix_testbit_above (encode_key kl) p' b' b Hb' Hlt Hmpl).
      exact Hkl_b.
Qed.

(** * Canonicality Theorem

    Two well-formed Patricia trees with identical lookup behavior are
    structurally equal. *)

Theorem wf_ne_canonical : forall {V : Type} (t1 t2 : ptree V),
  wf_ne t1 -> wf_ne t2 ->
  (forall k, pt_find k t1 = pt_find k t2) ->
  t1 = t2.
Proof.
  intros V t1. induction t1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1];
    intros t2 Hwf1 Hwf2 Hext.
  - exfalso. exact (wf_ne_not_empty Hwf1).
  - destruct t2 as [| k2 v2 | p2 b2 l2 r2].
    + exfalso. exact (wf_ne_not_empty Hwf2).
    + specialize (Hext k1). unfold pt_find in Hext. simpl in Hext.
      rewrite Z.eqb_refl in Hext.
      destruct (Z.eqb k1 k2) eqn:Hk; [| discriminate].
      apply Z.eqb_eq in Hk. inversion Hext. subst. reflexivity.
    + exfalso.
      inversion Hwf2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      destruct (wf_ne_nonempty l2 Hwfl2) as [kl [vl Hfl]].
      destruct (wf_ne_nonempty r2 Hwfr2) as [kr [vr Hfr]].
      pose proof (wf_ne_find_l p2 b2 l2 r2 Hwf2 kl vl Hfl) as [_ Hbitl].
      pose proof (wf_ne_find_r p2 b2 l2 r2 Hwf2 kr vr Hfr) as [_ Hbitr].
      assert (Hkl : pt_find kl (Leaf k1 v1) = Some vl).
      { rewrite Hext. unfold pt_find. simpl. rewrite Hbitl. exact Hfl. }
      assert (Hkr : pt_find kr (Leaf k1 v1) = Some vr).
      { rewrite Hext. unfold pt_find. simpl. rewrite Hbitr. exact Hfr. }
      unfold pt_find in Hkl, Hkr. simpl in Hkl, Hkr.
      destruct (Z.eqb kl k1) eqn:El; [| discriminate].
      destruct (Z.eqb kr k1) eqn:Er; [| discriminate].
      apply Z.eqb_eq in El. apply Z.eqb_eq in Er.
      subst kl kr. congruence.
  - destruct t2 as [| k2 v2 | p2 b2 l2 r2].
    + exfalso. exact (wf_ne_not_empty Hwf2).
    + exfalso.
      inversion Hwf1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
      destruct (wf_ne_nonempty l1 Hwfl1) as [kl [vl Hfl]].
      destruct (wf_ne_nonempty r1 Hwfr1) as [kr [vr Hfr]].
      pose proof (wf_ne_find_l p1 b1 l1 r1 Hwf1 kl vl Hfl) as [_ Hbitl].
      pose proof (wf_ne_find_r p1 b1 l1 r1 Hwf1 kr vr Hfr) as [_ Hbitr].
      assert (Hkl : pt_find kl (Leaf k2 v2) = Some vl).
      { rewrite <- Hext. unfold pt_find. simpl. rewrite Hbitl. exact Hfl. }
      assert (Hkr : pt_find kr (Leaf k2 v2) = Some vr).
      { rewrite <- Hext. unfold pt_find. simpl. rewrite Hbitr. exact Hfr. }
      unfold pt_find in Hkl, Hkr. simpl in Hkl, Hkr.
      destruct (Z.eqb kl k2) eqn:El; [| discriminate].
      destruct (Z.eqb kr k2) eqn:Er; [| discriminate].
      apply Z.eqb_eq in El. apply Z.eqb_eq in Er.
      subst kl kr. congruence.
    + inversion Hwf1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
      inversion Hwf2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      destruct (wf_ne_nonempty l1 Hwfl1) as [kl1 [vl1 Hfl1]].
      destruct (wf_ne_nonempty r1 Hwfr1) as [kr1 [vr1 Hfr1]].
      destruct (wf_ne_nonempty l2 Hwfl2) as [kl2 [vl2 Hfl2]].
      destruct (wf_ne_nonempty r2 Hwfr2) as [kr2 [vr2 Hfr2]].
      pose proof (wf_ne_find_l p1 b1 l1 r1 Hwf1 kl1 vl1 Hfl1) as [Hmpl1 Hbitl1].
      pose proof (wf_ne_find_r p1 b1 l1 r1 Hwf1 kr1 vr1 Hfr1) as [Hmpr1 Hbitr1].
      pose proof (wf_ne_find_l p2 b2 l2 r2 Hwf2 kl2 vl2 Hfl2) as [Hmpl2 Hbitl2].
      pose proof (wf_ne_find_r p2 b2 l2 r2 Hwf2 kr2 vr2 Hfr2) as [Hmpr2 Hbitr2].
      assert (Hb_eq : b1 = b2).
      { destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
        - exfalso.
          assert (Hf_kl2 : pt_find kl2 (Branch p1 b1 l1 r1) = Some vl2).
          { rewrite Hext. unfold pt_find. simpl. rewrite Hbitl2. exact Hfl2. }
          assert (Hf_kr2 : pt_find kr2 (Branch p1 b1 l1 r1) = Some vr2).
          { rewrite Hext. unfold pt_find. simpl. rewrite Hbitr2. exact Hfr2. }
          pose proof (wf_ne_find_branch_prefix p1 b1 l1 r1 Hwf1 kl2 vl2 Hf_kl2) as M1.
          pose proof (wf_ne_find_branch_prefix p1 b1 l1 r1 Hwf1 kr2 vr2 Hf_kr2) as M2.
          pose proof (match_prefix_testbit_above (encode_key kl2) p1 b1 b2 Hb1 Hlt M1) as E1.
          pose proof (match_prefix_testbit_above (encode_key kr2) p1 b1 b2 Hb1 Hlt M2) as E2.
          congruence.
        - exact Heq.
        - exfalso.
          assert (Hf_kl1 : pt_find kl1 (Branch p2 b2 l2 r2) = Some vl1).
          { rewrite <- Hext. unfold pt_find. simpl. rewrite Hbitl1. exact Hfl1. }
          assert (Hf_kr1 : pt_find kr1 (Branch p2 b2 l2 r2) = Some vr1).
          { rewrite <- Hext. unfold pt_find. simpl. rewrite Hbitr1. exact Hfr1. }
          pose proof (wf_ne_find_branch_prefix p2 b2 l2 r2 Hwf2 kl1 vl1 Hf_kl1) as M1.
          pose proof (wf_ne_find_branch_prefix p2 b2 l2 r2 Hwf2 kr1 vr1 Hf_kr1) as M2.
          pose proof (match_prefix_testbit_above (encode_key kl1) p2 b2 b1 Hb2 Hgt M1) as E1.
          pose proof (match_prefix_testbit_above (encode_key kr1) p2 b2 b1 Hb2 Hgt M2) as E2.
          congruence. }
      subst b2.
      assert (Hp_eq : p1 = p2).
      { assert (Hf_kl1 : pt_find kl1 (Branch p2 b1 l2 r2) = Some vl1).
        { rewrite <- Hext. unfold pt_find. simpl. rewrite Hbitl1. exact Hfl1. }
        pose proof (wf_ne_find_branch_prefix p2 b1 l2 r2 Hwf2 kl1 vl1 Hf_kl1) as M2.
        rewrite match_prefix_iff in Hmpl1, M2. congruence. }
      subst p2.
      assert (Hl_eq : l1 = l2).
      { apply IHl1; [exact Hwfl1 | exact Hwfl2 |].
        intro k.
        destruct (Z.testbit (encode_key k) b1) eqn:Hbit.
        - rewrite (wf_ne_find_l_none_if_bit_true p1 b1 l1 r1 Hwf1 k Hbit).
          rewrite (wf_ne_find_l_none_if_bit_true p1 b1 l2 r2 Hwf2 k Hbit).
          reflexivity.
        - specialize (Hext k). unfold pt_find in Hext. simpl in Hext.
          rewrite Hbit in Hext. exact Hext. }
      assert (Hr_eq : r1 = r2).
      { apply IHr1; [exact Hwfr1 | exact Hwfr2 |].
        intro k.
        destruct (Z.testbit (encode_key k) b1) eqn:Hbit.
        - specialize (Hext k). unfold pt_find in Hext. simpl in Hext.
          rewrite Hbit in Hext. exact Hext.
        - rewrite (wf_ne_find_r_none_if_bit_false p1 b1 l1 r1 Hwf1 k Hbit).
          rewrite (wf_ne_find_r_none_if_bit_false p1 b1 l2 r2 Hwf2 k Hbit).
          reflexivity. }
      subst l2 r2. reflexivity.
Qed.

Theorem wf_ptree_canonical : forall {V : Type} (t1 t2 : ptree V),
  wf_ptree t1 -> wf_ptree t2 ->
  (forall k, pt_find k t1 = pt_find k t2) ->
  t1 = t2.
Proof.
  intros V t1 t2 H1 H2 Hext.
  destruct H1 as [| t1 H1]; destruct H2 as [| t2 H2].
  - reflexivity.
  - exfalso. destruct (wf_ne_nonempty t2 H2) as [k [v Hfind]].
    specialize (Hext k). unfold pt_find in Hext, Hfind. simpl in Hext. congruence.
  - exfalso. destruct (wf_ne_nonempty t1 H1) as [k [v Hfind]].
    specialize (Hext k). unfold pt_find in Hext, Hfind. simpl in Hext. congruence.
  - apply wf_ne_canonical; assumption.
Qed.

(** * Smart Constructors *)

Definition mk_branch_hc {V : Type} (intern : ptree V -> ptree V)
    (p b : Z) (l r : ptree V) : ptree V :=
  match l, r with
  | Empty, _ => r
  | _, Empty => l
  | _, _ => intern (Branch p b l r)
  end.

Definition mk_branch {V : Type} (p b : Z) (l r : ptree V) : ptree V :=
  mk_branch_hc (fun t => t) p b l r.

Definition join_ne_hc {V : Type} (intern : ptree V -> ptree V)
    (p1 : Z) (t1 : ptree V) (p2 : Z) (t2 : ptree V) : ptree V :=
  let b := branch_bit p1 p2 in
  let p := mask_prefix p1 b in
  if Z.testbit p1 b
  then intern (Branch p b t2 t1)
  else intern (Branch p b t1 t2).

Definition join_opt_hc {V : Type} (intern : ptree V -> ptree V)
    (p1 : Z) (t1 : ptree V) (p2 : Z) (t2 : ptree V) : ptree V :=
  match t1, t2 with
  | Empty, _ => t2
  | _, Empty => t1
  | _, _ => join_ne_hc intern p1 t1 p2 t2
  end.

Lemma wf_mk_branch_hc : forall {V : Type} (intern : ptree V -> ptree V)
    p b (l r : ptree V),
  (forall t, intern t = t) ->
  0 <= b -> 0 <= p -> mask_prefix p b = p ->
  wf_ptree l -> wf_ptree r ->
  (forall k v, pt_find k l = Some v ->
     match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = false) ->
  (forall k v, pt_find k r = Some v ->
     match_prefix (encode_key k) p b = true /\ Z.testbit (encode_key k) b = true) ->
  wf_ptree (mk_branch_hc intern p b l r).
Proof.
  intros V intern p b l r Hintern Hb Hp Hmp Hwfl Hwfr Hkl Hkr.
  unfold mk_branch_hc.
  destruct l as [| kl vl | pl bl ll rl].
  - exact Hwfr.
  - destruct r as [| kr vr | pr br lr rr].
    + exact Hwfl.
    + rewrite Hintern. apply wf_some.
      inversion Hwfl as [| ? Hnel]; subst. inversion Hwfr as [| ? Hner]; subst.
      destruct (wf_ne_subset_prefix (Leaf kl vl) p b false Hnel Hb Hp Hmp Hkl) as [? [? ?]].
      destruct (wf_ne_subset_prefix (Leaf kr vr) p b true Hner Hb Hp Hmp Hkr) as [? [? ?]].
      constructor; assumption.
    + rewrite Hintern. apply wf_some.
      inversion Hwfl as [| ? Hnel]; subst. inversion Hwfr as [| ? Hner]; subst.
      destruct (wf_ne_subset_prefix (Leaf kl vl) p b false Hnel Hb Hp Hmp Hkl) as [? [? ?]].
      destruct (wf_ne_subset_prefix (Branch pr br lr rr) p b true Hner Hb Hp Hmp Hkr) as [? [? ?]].
      constructor; assumption.
  - destruct r as [| kr vr | pr br lr rr].
    + exact Hwfl.
    + rewrite Hintern. apply wf_some.
      inversion Hwfl as [| ? Hnel]; subst. inversion Hwfr as [| ? Hner]; subst.
      destruct (wf_ne_subset_prefix (Branch pl bl ll rl) p b false Hnel Hb Hp Hmp Hkl) as [? [? ?]].
      destruct (wf_ne_subset_prefix (Leaf kr vr) p b true Hner Hb Hp Hmp Hkr) as [? [? ?]].
      constructor; assumption.
    + rewrite Hintern. apply wf_some.
      inversion Hwfl as [| ? Hnel]; subst. inversion Hwfr as [| ? Hner]; subst.
      destruct (wf_ne_subset_prefix (Branch pl bl ll rl) p b false Hnel Hb Hp Hmp Hkl) as [? [? ?]].
      destruct (wf_ne_subset_prefix (Branch pr br lr rr) p b true Hner Hb Hp Hmp Hkr) as [? [? ?]].
      constructor; assumption.
Qed.

Lemma pt_find_mk_branch_hc : forall {V : Type} (intern : ptree V -> ptree V)
    p b (l r : ptree V) k,
  (forall t, intern t = t) ->
  (forall k0 v0, pt_find k0 l = Some v0 -> Z.testbit (encode_key k0) b = false) ->
  (forall k0 v0, pt_find k0 r = Some v0 -> Z.testbit (encode_key k0) b = true) ->
  pt_find k (mk_branch_hc intern p b l r) =
  if Z.testbit (encode_key k) b then pt_find k r else pt_find k l.
Proof.
  intros V intern p b l r k Hintern Hkl Hkr.
  unfold mk_branch_hc.
  destruct l as [| kl vl | pl bl ll rl].
  - destruct (Z.testbit (encode_key k) b) eqn:Hb; [reflexivity |].
    destruct (pt_find k r) as [v|] eqn:Hfr; [| reflexivity].
    pose proof (Hkr k v Hfr). congruence.
  - destruct r as [| kr vr | pr br lr rr].
    + destruct (Z.testbit (encode_key k) b) eqn:Hb; [| reflexivity].
      destruct (pt_find k (Leaf kl vl)) as [v|] eqn:Hfl; [| reflexivity].
      pose proof (Hkl k v Hfl). congruence.
    + rewrite Hintern. unfold pt_find. simpl. reflexivity.
    + rewrite Hintern. unfold pt_find. simpl. reflexivity.
  - destruct r as [| kr vr | pr br lr rr].
    + destruct (Z.testbit (encode_key k) b) eqn:Hb; [| reflexivity].
      destruct (pt_find k (Branch pl bl ll rl)) as [v|] eqn:Hfl; [| reflexivity].
      pose proof (Hkl k v Hfl). congruence.
    + rewrite Hintern. unfold pt_find. simpl. reflexivity.
    + rewrite Hintern. unfold pt_find. simpl. reflexivity.
Qed.

Lemma wf_join_ne_hc : forall {V : Type} (intern : ptree V -> ptree V)
    p1 (t1 : ptree V) p2 (t2 : ptree V),
  (forall t, intern t = t) ->
  wf_ne t1 -> wf_ne t2 ->
  0 <= p1 -> 0 <= p2 -> p1 <> p2 ->
  ne_bit t1 < branch_bit p1 p2 ->
  ne_bit t2 < branch_bit p1 p2 ->
  match_prefix (ne_prefix t1) (mask_prefix p1 (branch_bit p1 p2)) (branch_bit p1 p2) = true ->
  match_prefix (ne_prefix t2) (mask_prefix p1 (branch_bit p1 p2)) (branch_bit p1 p2) = true ->
  Z.testbit (ne_prefix t1) (branch_bit p1 p2) = Z.testbit p1 (branch_bit p1 p2) ->
  Z.testbit (ne_prefix t2) (branch_bit p1 p2) = Z.testbit p2 (branch_bit p1 p2) ->
  wf_ne (join_ne_hc intern p1 t1 p2 t2).
Proof.
  intros V intern p1 t1 p2 t2 Hintern Hwf1 Hwf2 Hp1 Hp2 Hneq Hlt1 Hlt2 Hm1 Hm2 Hb1 Hb2.
  unfold join_ne_hc.
  set (b := branch_bit p1 p2) in *.
  set (p := mask_prefix p1 b) in *.
  pose proof (branch_bit_nonneg p1 p2) as Hb_nn.
  fold b in Hb_nn.
  pose proof (branch_bit_diff p1 p2 Hp1 Hp2 Hneq) as Hdiff.
  fold b in Hdiff.
  destruct (Z.testbit p1 b) eqn:E1; rewrite Hintern.
  - assert (E2 : Z.testbit p2 b = false) by (destruct (Z.testbit p2 b); congruence).
    constructor; try assumption;
      try (apply mask_prefix_nonneg; assumption);
      try (apply mask_prefix_idempotent; assumption);
      congruence.
  - assert (E2 : Z.testbit p2 b = true) by (destruct (Z.testbit p2 b); congruence).
    constructor; try assumption;
      try (apply mask_prefix_nonneg; assumption);
      try (apply mask_prefix_idempotent; assumption);
      congruence.
Qed.

Lemma wf_join_ne_direct : forall {V : Type} (intern : ptree V -> ptree V)
    (t1 t2 : ptree V),
  (forall t, intern t = t) ->
  wf_ne t1 -> wf_ne t2 ->
  ne_prefix t1 <> ne_prefix t2 ->
  ne_bit t1 < branch_bit (ne_prefix t1) (ne_prefix t2) ->
  ne_bit t2 < branch_bit (ne_prefix t1) (ne_prefix t2) ->
  wf_ne (join_ne_hc intern (ne_prefix t1) t1 (ne_prefix t2) t2).
Proof.
  intros V intern t1 t2 Hintern Hwf1 Hwf2 Hneq Hlt1 Hlt2.
  pose proof (wf_ne_prefix_nonneg t1 Hwf1) as Hp1.
  pose proof (wf_ne_prefix_nonneg t2 Hwf2) as Hp2.
  apply wf_join_ne_hc; try assumption; try reflexivity.
  - apply match_prefix_iff. reflexivity.
  - apply match_prefix_iff. symmetry. apply mask_prefix_branch_bit_eq; assumption.
Qed.

Lemma pt_find_join_ne_hc : forall {V : Type} (intern : ptree V -> ptree V)
    p1 (t1 : ptree V) p2 (t2 : ptree V) k,
  (forall t, intern t = t) ->
  wf_ne (join_ne_hc intern p1 t1 p2 t2) ->
  pt_find k (join_ne_hc intern p1 t1 p2 t2) =
  match pt_find k t1 with
  | Some v => Some v
  | None => pt_find k t2
  end.
Proof.
  intros V intern p1 t1 p2 t2 k Hintern Hwf.
  unfold join_ne_hc in *.
  set (b := branch_bit p1 p2) in *.
  set (p := mask_prefix p1 b) in *.
  destruct (Z.testbit p1 b) eqn:E1; rewrite Hintern in *.
  - unfold pt_find. simpl.
    destruct (Z.testbit (encode_key k) b) eqn:Ek.
    + pose proof (wf_ne_find_l_none_if_bit_true p b t2 t1 Hwf k Ek) as Hnone.
      unfold pt_find in Hnone. rewrite Hnone.
      destruct (pt_find_aux k (encode_key k) t1); reflexivity.
    + pose proof (wf_ne_find_r_none_if_bit_false p b t2 t1 Hwf k Ek) as Hnone.
      unfold pt_find in Hnone. rewrite Hnone. reflexivity.
  - unfold pt_find. simpl.
    destruct (Z.testbit (encode_key k) b) eqn:Ek.
    + pose proof (wf_ne_find_l_none_if_bit_true p b t1 t2 Hwf k Ek) as Hnone.
      unfold pt_find in Hnone. rewrite Hnone. reflexivity.
    + pose proof (wf_ne_find_r_none_if_bit_false p b t1 t2 Hwf k Ek) as Hnone.
      unfold pt_find in Hnone. rewrite Hnone.
      destruct (pt_find_aux k (encode_key k) t1); reflexivity.
Qed.

(** * Core Single-Tree Operations *)

(** ** Insertion ([pt_add_hc] / [pt_add]) *)

Fixpoint pt_add_aux {V : Type} (intern : ptree V -> ptree V)
    (k u : Z) (v : V) (t : ptree V) : ptree V :=
  match t with
  | Empty => intern (Leaf k v)
  | Leaf k' _ =>
      if Z.eqb k k' then intern (Leaf k v)
      else join_ne_hc intern u (intern (Leaf k v)) (encode_key k') t
  | Branch p b l r =>
      if match_prefix u p b then
        if Z.testbit u b
        then intern (Branch p b l (pt_add_aux intern k u v r))
        else intern (Branch p b (pt_add_aux intern k u v l) r)
      else join_ne_hc intern u (intern (Leaf k v)) p t
  end.

Definition pt_add_hc {V : Type} (intern : ptree V -> ptree V)
    (k : Z) (v : V) (t : ptree V) : ptree V :=
  pt_add_aux intern k (encode_key k) v t.

Definition pt_add {V : Type} (k : Z) (v : V) (t : ptree V) : ptree V :=
  pt_add_hc (fun x => x) k v t.

Lemma pt_add_aux_wf_and_find : forall {V : Type} (intern : ptree V -> ptree V)
    k v (t : ptree V),
  (forall x, intern x = x) ->
  wf_ptree t ->
  wf_ne (pt_add_aux intern k (encode_key k) v t) /\
  (forall k', pt_find k' (pt_add_aux intern k (encode_key k) v t) =
              if Z.eqb k' k then Some v else pt_find k' t).
Proof.
  intros V intern k v t Hintern Hwf.
  destruct Hwf as [| t Hne].
  - simpl. rewrite Hintern. split; [constructor |].
    intro k'. unfold pt_find. simpl. reflexivity.
  - induction Hne.
    + simpl.
      destruct (Z.eqb k k0) eqn:Hk.
      * apply Z.eqb_eq in Hk. subst k0. rewrite Hintern.
        split; [constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k); reflexivity.
      * apply Z.eqb_neq in Hk.
        assert (Huneq : encode_key k <> encode_key k0).
        { intro Heq. apply Hk, encode_key_inj, Heq. }
        assert (Hwf_j : wf_ne (join_ne_hc intern (encode_key k) (intern (Leaf k v))
                                (encode_key k0) (Leaf k0 v0))).
        { rewrite Hintern.
          apply (wf_join_ne_direct intern (Leaf k v) (Leaf k0 v0) Hintern);
            try constructor; simpl; try exact Huneq;
            pose proof (branch_bit_nonneg (encode_key k) (encode_key k0)); lia. }
        split; [exact Hwf_j |].
        intro k'.
        rewrite (pt_find_join_ne_hc intern _ _ _ _ k' Hintern Hwf_j).
        rewrite Hintern. unfold pt_find. simpl.
        destruct (Z.eqb k' k); reflexivity.
    + simpl.
      assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      destruct (match_prefix (encode_key k) p b) eqn:Hmp.
      * destruct (Z.testbit (encode_key k) b) eqn:Hb.
        -- destruct IHHne2 as [Hwf_r Hfind_r].
           assert (Hsub : ne_bit (pt_add_aux intern k (encode_key k) v r) < b /\
                          match_prefix (ne_prefix (pt_add_aux intern k (encode_key k) v r)) p b = true /\
                          Z.testbit (ne_prefix (pt_add_aux intern k (encode_key k) v r)) b = true).
           { apply wf_ne_subset_prefix; try assumption.
             intros k' v' Hf'. rewrite Hfind_r in Hf'.
             destruct (Z.eqb k' k) eqn:Ek.
             - apply Z.eqb_eq in Ek. subst k'. split; assumption.
             - eapply wf_ne_find_r; eauto. }
           destruct Hsub as [Hbr_lt [Hbr_p Hbr_b]].
           rewrite Hintern. split.
           ++ constructor; assumption.
           ++ intro k'. unfold pt_find. simpl.
              destruct (Z.testbit (encode_key k') b) eqn:Hb'.
              ** apply Hfind_r.
              ** destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
                 apply Z.eqb_eq in Ek. subst k'. congruence.
        -- destruct IHHne1 as [Hwf_l Hfind_l].
           assert (Hsub : ne_bit (pt_add_aux intern k (encode_key k) v l) < b /\
                          match_prefix (ne_prefix (pt_add_aux intern k (encode_key k) v l)) p b = true /\
                          Z.testbit (ne_prefix (pt_add_aux intern k (encode_key k) v l)) b = false).
           { apply wf_ne_subset_prefix; try assumption.
             intros k' v' Hf'. rewrite Hfind_l in Hf'.
             destruct (Z.eqb k' k) eqn:Ek.
             - apply Z.eqb_eq in Ek. subst k'. split; assumption.
             - eapply wf_ne_find_l; eauto. }
           destruct Hsub as [Hbl_lt [Hbl_p Hbl_b]].
           rewrite Hintern. split.
           ++ constructor; assumption.
           ++ intro k'. unfold pt_find. simpl.
              destruct (Z.testbit (encode_key k') b) eqn:Hb'.
              ** destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
                 apply Z.eqb_eq in Ek. subst k'. congruence.
              ** apply Hfind_l.
      * assert (Hneq : encode_key k <> p).
        { intro Heq. rewrite <- Heq in Hmp.
          unfold match_prefix in Hmp. rewrite <- Heq in H1.
          rewrite H1, Z.eqb_refl in Hmp. discriminate. }
        assert (Hlt_b : b < branch_bit (encode_key k) p).
        { apply branch_bit_gt_of_prefix_mismatch; try assumption.
          - apply encode_key_nonneg.
          - rewrite H1. unfold match_prefix in Hmp. apply Z.eqb_neq. exact Hmp. }
        assert (Hwf_j : wf_ne (join_ne_hc intern (encode_key k) (intern (Leaf k v))
                                p (Branch p b l r))).
        { rewrite Hintern.
          apply (wf_join_ne_direct intern (Leaf k v) (Branch p b l r) Hintern);
            try constructor; simpl; try assumption; try lia. }
        split; [exact Hwf_j |].
        intro k'.
        rewrite (pt_find_join_ne_hc intern _ _ _ _ k' Hintern Hwf_j).
        rewrite Hintern. unfold pt_find. simpl.
        destruct (Z.eqb k' k); reflexivity.
Qed.

Theorem wf_pt_add_hc : forall {V : Type} (intern : ptree V -> ptree V) k v (t : ptree V),
  (forall x, intern x = x) -> wf_ptree t -> wf_ptree (pt_add_hc intern k v t).
Proof.
  intros V intern k v t Hintern Hwf.
  apply wf_some. apply (proj1 (pt_add_aux_wf_and_find intern k v t Hintern Hwf)).
Qed.

Theorem wf_pt_add : forall {V : Type} k v (t : ptree V),
  wf_ptree t -> wf_ptree (pt_add k v t).
Proof.
  intros V k v t Hwf. apply wf_pt_add_hc; auto.
Qed.

Theorem pt_find_add_hc : forall {V : Type} (intern : ptree V -> ptree V) k v (t : ptree V) k',
  (forall x, intern x = x) -> wf_ptree t ->
  pt_find k' (pt_add_hc intern k v t) =
  if Z.eqb k' k then Some v else pt_find k' t.
Proof.
  intros V intern k v t k' Hintern Hwf.
  apply (proj2 (pt_add_aux_wf_and_find intern k v t Hintern Hwf)).
Qed.

Theorem pt_find_add : forall {V : Type} k v (t : ptree V) k',
  wf_ptree t ->
  pt_find k' (pt_add k v t) = if Z.eqb k' k then Some v else pt_find k' t.
Proof.
  intros V k v t k' Hwf. apply pt_find_add_hc; auto.
Qed.

(** ** Removal ([pt_remove_hc] / [pt_remove]) *)

Fixpoint pt_remove_aux {V : Type} (intern : ptree V -> ptree V)
    (k u : Z) (t : ptree V) : ptree V :=
  match t with
  | Empty => Empty
  | Leaf k' _ => if Z.eqb k k' then Empty else t
  | Branch p b l r =>
      if match_prefix u p b then
        if Z.testbit u b
        then mk_branch_hc intern p b l (pt_remove_aux intern k u r)
        else mk_branch_hc intern p b (pt_remove_aux intern k u l) r
      else t
  end.

Definition pt_remove_hc {V : Type} (intern : ptree V -> ptree V)
    (k : Z) (t : ptree V) : ptree V :=
  pt_remove_aux intern k (encode_key k) t.

Definition pt_remove {V : Type} (k : Z) (t : ptree V) : ptree V :=
  pt_remove_hc (fun x => x) k t.

Lemma pt_remove_aux_wf_and_find : forall {V : Type} (intern : ptree V -> ptree V)
    k (t : ptree V),
  (forall x, intern x = x) ->
  wf_ptree t ->
  wf_ptree (pt_remove_aux intern k (encode_key k) t) /\
  (forall k', pt_find k' (pt_remove_aux intern k (encode_key k) t) =
              if Z.eqb k' k then None else pt_find k' t).
Proof.
  intros V intern k t Hintern Hwf.
  destruct Hwf as [| t Hne].
  - simpl. split; [constructor |].
    intro k'. destruct (Z.eqb k' k); reflexivity.
  - induction Hne.
    + simpl. destruct (Z.eqb k k0) eqn:Hk.
      * apply Z.eqb_eq in Hk. subst k0.
        split; [constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k); reflexivity.
      * apply Z.eqb_neq in Hk.
        split; [apply wf_some; constructor |].
        intro k'. unfold pt_find. simpl.
        destruct (Z.eqb k' k) eqn:E1; [| reflexivity].
        apply Z.eqb_eq in E1. subst k'.
        destruct (Z.eqb k k0) eqn:E2; [apply Z.eqb_eq in E2; congruence | reflexivity].
    + simpl.
      assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      destruct (match_prefix (encode_key k) p b) eqn:Hmp.
      * destruct (Z.testbit (encode_key k) b) eqn:Hb.
        -- destruct IHHne2 as [Hwf_r Hfind_r].
           assert (Hkr' : forall k0 v0,
                     pt_find k0 (pt_remove_aux intern k (encode_key k) r) = Some v0 ->
                     match_prefix (encode_key k0) p b = true /\
                     Z.testbit (encode_key k0) b = true).
           { intros k0 v0 Hf0. rewrite Hfind_r in Hf0.
             destruct (Z.eqb k0 k); [discriminate | eapply wf_ne_find_r; eauto]. }
           split.
           ++ apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hne1 |].
              intros k0 v0 Hf0. eapply wf_ne_find_l; eauto.
           ++ intro k'.
              rewrite pt_find_mk_branch_hc; try assumption.
              ** destruct (Z.testbit (encode_key k') b) eqn:Hb'.
                 --- rewrite Hfind_r. unfold pt_find. simpl. rewrite Hb'. reflexivity.
                 --- unfold pt_find. simpl. rewrite Hb'.
                     destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
                     apply Z.eqb_eq in Ek. subst k'. congruence.
              ** intros k0 v0 Hf0. eapply wf_ne_find_l; eauto.
              ** intros k0 v0 Hf0. apply (proj2 (Hkr' k0 v0 Hf0)).
        -- destruct IHHne1 as [Hwf_l Hfind_l].
           assert (Hkl' : forall k0 v0,
                     pt_find k0 (pt_remove_aux intern k (encode_key k) l) = Some v0 ->
                     match_prefix (encode_key k0) p b = true /\
                     Z.testbit (encode_key k0) b = false).
           { intros k0 v0 Hf0. rewrite Hfind_l in Hf0.
             destruct (Z.eqb k0 k); [discriminate | eapply wf_ne_find_l; eauto]. }
           split.
           ++ apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hne2 |].
              intros k0 v0 Hf0. eapply wf_ne_find_r; eauto.
           ++ intro k'.
              rewrite pt_find_mk_branch_hc; try assumption.
              ** destruct (Z.testbit (encode_key k') b) eqn:Hb'.
                 --- unfold pt_find. simpl. rewrite Hb'.
                     destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
                     apply Z.eqb_eq in Ek. subst k'. congruence.
                 --- rewrite Hfind_l. unfold pt_find. simpl. rewrite Hb'. reflexivity.
              ** intros k0 v0 Hf0. apply (proj2 (Hkl' k0 v0 Hf0)).
              ** intros k0 v0 Hf0. eapply wf_ne_find_r; eauto.
      * split; [apply wf_some; exact Hbr |].
        intro k'. destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
        apply Z.eqb_eq in Ek. subst k'.
        apply wf_ne_find_outside_branch; assumption.
Qed.

Theorem wf_pt_remove_hc : forall {V : Type} (intern : ptree V -> ptree V) k (t : ptree V),
  (forall x, intern x = x) -> wf_ptree t -> wf_ptree (pt_remove_hc intern k t).
Proof.
  intros V intern k t Hintern Hwf.
  apply (proj1 (pt_remove_aux_wf_and_find intern k t Hintern Hwf)).
Qed.

Theorem wf_pt_remove : forall {V : Type} k (t : ptree V),
  wf_ptree t -> wf_ptree (pt_remove k t).
Proof.
  intros V k t Hwf. apply wf_pt_remove_hc; auto.
Qed.

Theorem pt_find_remove_hc : forall {V : Type} (intern : ptree V -> ptree V) k (t : ptree V) k',
  (forall x, intern x = x) -> wf_ptree t ->
  pt_find k' (pt_remove_hc intern k t) =
  if Z.eqb k' k then None else pt_find k' t.
Proof.
  intros V intern k t k' Hintern Hwf.
  apply (proj2 (pt_remove_aux_wf_and_find intern k t Hintern Hwf)).
Qed.

Theorem pt_find_remove : forall {V : Type} k (t : ptree V) k',
  wf_ptree t ->
  pt_find k' (pt_remove k t) = if Z.eqb k' k then None else pt_find k' t.
Proof.
  intros V k t k' Hwf. apply pt_find_remove_hc; auto.
Qed.

(** ** Verified In-Place Replace ([pt_replace_hc] / [pt_replace])

    Unlike upstream Frama-C 35.0~~dev [Hptmap.replace] (which calls [wrap_Branch]
    directly and leaves non-canonical [Branch] nodes with [Empty] children when
    [f (Some v) = None]), our [pt_replace_hc] uses [mk_branch_hc] to collapse
    [Empty] children and preserve canonicality unconditionally. *)

Fixpoint pt_replace_aux {V : Type} (intern : ptree V -> ptree V)
    (f : option V -> option V) (k u : Z) (t : ptree V) : ptree V :=
  match t with
  | Empty =>
      match f None with
      | None => Empty
      | Some v => intern (Leaf k v)
      end
  | Leaf k' v' =>
      if Z.eqb k k' then
        match f (Some v') with
        | None => Empty
        | Some v => intern (Leaf k v)
        end
      else
        match f None with
        | None => t
        | Some v => join_ne_hc intern u (intern (Leaf k v)) (encode_key k') t
        end
  | Branch p b l r =>
      if match_prefix u p b then
        if Z.testbit u b
        then mk_branch_hc intern p b l (pt_replace_aux intern f k u r)
        else mk_branch_hc intern p b (pt_replace_aux intern f k u l) r
      else
        match f None with
        | None => t
        | Some v => join_ne_hc intern u (intern (Leaf k v)) p t
        end
  end.

Definition pt_replace_hc {V : Type} (intern : ptree V -> ptree V)
    (f : option V -> option V) (k : Z) (t : ptree V) : ptree V :=
  pt_replace_aux intern f k (encode_key k) t.

Definition pt_replace {V : Type} (f : option V -> option V)
    (k : Z) (t : ptree V) : ptree V :=
  pt_replace_hc (fun x => x) f k t.

Lemma pt_replace_aux_wf_and_find : forall {V : Type} (intern : ptree V -> ptree V)
    (f : option V -> option V) k (t : ptree V),
  (forall x, intern x = x) ->
  wf_ptree t ->
  wf_ptree (pt_replace_aux intern f k (encode_key k) t) /\
  (forall k', pt_find k' (pt_replace_aux intern f k (encode_key k) t) =
              if Z.eqb k' k then f (pt_find k t) else pt_find k' t).
Proof.
  intros V intern f k t Hintern Hwf.
  destruct Hwf as [| t Hne].
  - simpl. destruct (f None) as [v|] eqn:Hf.
    + rewrite Hintern. split; [apply wf_some; constructor |].
      intro k'. unfold pt_find. simpl.
      destruct (Z.eqb k' k); [symmetry; exact Hf | reflexivity].
    + split; [constructor |].
      intro k'. unfold pt_find. simpl.
      destruct (Z.eqb k' k); [symmetry; exact Hf | reflexivity].
  - induction Hne.
    + simpl. destruct (Z.eqb k k0) eqn:Hk.
      * apply Z.eqb_eq in Hk. subst k0.
        destruct (f (Some v)) as [v'|] eqn:Hf.
        -- rewrite Hintern. split; [apply wf_some; constructor |].
           intro k'. unfold pt_find. simpl. rewrite Z.eqb_refl.
           destruct (Z.eqb k' k); [symmetry; exact Hf | reflexivity].
        -- split; [constructor |].
           intro k'. unfold pt_find. simpl. rewrite Z.eqb_refl.
           destruct (Z.eqb k' k); [symmetry; exact Hf | reflexivity].
      * apply Z.eqb_neq in Hk.
        assert (Hfk : pt_find k (Leaf k0 v) = None).
        { unfold pt_find. simpl.
          destruct (Z.eqb k k0) eqn:E; [apply Z.eqb_eq in E; congruence | reflexivity]. }
        destruct (f None) as [v'|] eqn:Hf.
        -- assert (Huneq : encode_key k <> encode_key k0).
           { intro Heq. apply Hk, encode_key_inj, Heq. }
           assert (Hwf_j : wf_ne (join_ne_hc intern (encode_key k) (intern (Leaf k v'))
                                   (encode_key k0) (Leaf k0 v))).
           { rewrite Hintern.
             apply (wf_join_ne_direct intern (Leaf k v') (Leaf k0 v) Hintern);
               try constructor; simpl; try exact Huneq;
               pose proof (branch_bit_nonneg (encode_key k) (encode_key k0)); lia. }
           split; [apply wf_some; exact Hwf_j |].
           intro k'.
           rewrite (pt_find_join_ne_hc intern _ _ _ _ k' Hintern Hwf_j).
           rewrite Hintern, Hfk. unfold pt_find. simpl.
           destruct (Z.eqb k' k); [symmetry; exact Hf | reflexivity].
        -- split; [apply wf_some; constructor |].
           intro k'. rewrite Hfk.
           destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
           apply Z.eqb_eq in Ek. subst k'. rewrite Hf. exact Hfk.
    + simpl.
      assert (Hbr : wf_ne (Branch p b l r)) by (constructor; assumption).
      destruct (match_prefix (encode_key k) p b) eqn:Hmp.
      * destruct (Z.testbit (encode_key k) b) eqn:Hb.
        -- destruct IHHne2 as [Hwf_r Hfind_r].
           assert (Hkr' : forall k0 v0,
                     pt_find k0 (pt_replace_aux intern f k (encode_key k) r) = Some v0 ->
                     match_prefix (encode_key k0) p b = true /\
                     Z.testbit (encode_key k0) b = true).
           { intros k0 v0 Hf0. rewrite Hfind_r in Hf0.
             destruct (Z.eqb k0 k) eqn:Ek.
             - apply Z.eqb_eq in Ek. subst k0. split; assumption.
             - eapply wf_ne_find_r; eauto. }
           split.
           ++ apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hne1 |].
              intros k0 v0 Hf0. eapply wf_ne_find_l; eauto.
           ++ intro k'.
              rewrite pt_find_mk_branch_hc; try assumption.
              ** destruct (Z.testbit (encode_key k') b) eqn:Hb'.
                 --- rewrite Hfind_r. unfold pt_find. simpl. rewrite Hb, Hb'. reflexivity.
                 --- unfold pt_find. simpl. rewrite Hb, Hb'.
                     destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
                     apply Z.eqb_eq in Ek. subst k'. congruence.
              ** intros k0 v0 Hf0. eapply wf_ne_find_l; eauto.
              ** intros k0 v0 Hf0. apply (proj2 (Hkr' k0 v0 Hf0)).
        -- destruct IHHne1 as [Hwf_l Hfind_l].
           assert (Hkl' : forall k0 v0,
                     pt_find k0 (pt_replace_aux intern f k (encode_key k) l) = Some v0 ->
                     match_prefix (encode_key k0) p b = true /\
                     Z.testbit (encode_key k0) b = false).
           { intros k0 v0 Hf0. rewrite Hfind_l in Hf0.
             destruct (Z.eqb k0 k) eqn:Ek.
             - apply Z.eqb_eq in Ek. subst k0. split; assumption.
             - eapply wf_ne_find_l; eauto. }
           split.
           ++ apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hne2 |].
              intros k0 v0 Hf0. eapply wf_ne_find_r; eauto.
           ++ intro k'.
              rewrite pt_find_mk_branch_hc; try assumption.
              ** destruct (Z.testbit (encode_key k') b) eqn:Hb'.
                 --- unfold pt_find. simpl. rewrite Hb, Hb'.
                     destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
                     apply Z.eqb_eq in Ek. subst k'. congruence.
                 --- rewrite Hfind_l. unfold pt_find. simpl. rewrite Hb, Hb'. reflexivity.
              ** intros k0 v0 Hf0. apply (proj2 (Hkl' k0 v0 Hf0)).
              ** intros k0 v0 Hf0. eapply wf_ne_find_r; eauto.
      * assert (Hfk : pt_find k (Branch p b l r) = None).
        { apply wf_ne_find_outside_branch; assumption. }
        destruct (f None) as [v'|] eqn:Hf.
        -- assert (Hneq : encode_key k <> p).
           { intro Heq. rewrite <- Heq in Hmp, H1.
             unfold match_prefix in Hmp. rewrite H1, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt_b : b < branch_bit (encode_key k) p).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption.
             - apply encode_key_nonneg.
             - rewrite H1. unfold match_prefix in Hmp. apply Z.eqb_neq. exact Hmp. }
           assert (Hwf_j : wf_ne (join_ne_hc intern (encode_key k) (intern (Leaf k v'))
                                   p (Branch p b l r))).
           { rewrite Hintern.
             apply (wf_join_ne_direct intern (Leaf k v') (Branch p b l r) Hintern);
               try constructor; simpl; try assumption; try lia. }
           split; [apply wf_some; exact Hwf_j |].
           intro k'.
           rewrite (pt_find_join_ne_hc intern _ _ _ _ k' Hintern Hwf_j).
           rewrite Hintern, Hfk. unfold pt_find. simpl.
           destruct (Z.eqb k' k); [symmetry; exact Hf | reflexivity].
        -- split; [apply wf_some; exact Hbr |].
           intro k'. rewrite Hfk.
           destruct (Z.eqb k' k) eqn:Ek; [| reflexivity].
           apply Z.eqb_eq in Ek. subst k'. rewrite Hf. exact Hfk.
Qed.

Theorem wf_pt_replace_hc : forall {V : Type} (intern : ptree V -> ptree V)
    (f : option V -> option V) k (t : ptree V),
  (forall x, intern x = x) -> wf_ptree t -> wf_ptree (pt_replace_hc intern f k t).
Proof.
  intros V intern f k t Hintern Hwf.
  apply (proj1 (pt_replace_aux_wf_and_find intern f k t Hintern Hwf)).
Qed.

Theorem wf_pt_replace : forall {V : Type} (f : option V -> option V) k (t : ptree V),
  wf_ptree t -> wf_ptree (pt_replace f k t).
Proof.
  intros V f k t Hwf. apply wf_pt_replace_hc; auto.
Qed.

Theorem pt_find_replace_hc : forall {V : Type} (intern : ptree V -> ptree V)
    (f : option V -> option V) k (t : ptree V) k',
  (forall x, intern x = x) -> wf_ptree t ->
  pt_find k' (pt_replace_hc intern f k t) =
  if Z.eqb k' k then f (pt_find k t) else pt_find k' t.
Proof.
  intros V intern f k t k' Hintern Hwf.
  apply (proj2 (pt_replace_aux_wf_and_find intern f k t Hintern Hwf)).
Qed.

Theorem pt_find_replace : forall {V : Type} (f : option V -> option V) k (t : ptree V) k',
  wf_ptree t ->
  pt_find k' (pt_replace f k t) =
  if Z.eqb k' k then f (pt_find k t) else pt_find k' t.
Proof.
  intros V f k t k' Hwf. apply pt_find_replace_hc; auto.
Qed.

(** ** Subtree Containment & [pt_may_hold] *)

Definition pt_may_hold {V : Type} (tr c : ptree V) (q : Z) : bool :=
  match tr with
  | Branch p b _ _ =>
      (match c with
       | Branch _ bc _ _ => bc <? b
       | Leaf _ _ | Empty => true
       end) && match_prefix q p b
  | Empty | Leaf _ _ => false
  end.

Inductive pt_subtree {V : Type} : ptree V -> ptree V -> Prop :=
| sub_refl : forall t, pt_subtree t t
| sub_left : forall p b l r c, pt_subtree c l -> pt_subtree c (Branch p b l r)
| sub_right : forall p b l r c, pt_subtree c r -> pt_subtree c (Branch p b l r).

Inductive pt_proper_subtree {V : Type} : ptree V -> ptree V -> Prop :=
| psub_left : forall p b l r c, pt_subtree c l -> pt_proper_subtree c (Branch p b l r)
| psub_right : forall p b l r c, pt_subtree c r -> pt_proper_subtree c (Branch p b l r).

Lemma wf_ne_subtree : forall {V : Type} (c t : ptree V),
  wf_ne t -> pt_subtree c t ->
  wf_ne c /\ ne_bit c <= ne_bit t.
Proof.
  intros V c t Hwf Hsub.
  induction Hsub.
  - split; [exact Hwf | lia].
  - inversion Hwf as [| ? ? ? ? ? ? ? Hwfl Hwfr Hbl Hbr ? ? ? ?]; subst.
    destruct (IHHsub Hwfl) as [Hwfc Hbc].
    split; [exact Hwfc | simpl; lia].
  - inversion Hwf as [| ? ? ? ? ? ? ? Hwfl Hwfr Hbl Hbr ? ? ? ?]; subst.
    destruct (IHHsub Hwfr) as [Hwfc Hbc].
    split; [exact Hwfc | simpl; lia].
Qed.

Lemma wf_ne_subtree_prefix : forall {V : Type} (c t : ptree V) p b,
  wf_ne t -> pt_subtree c t ->
  0 <= b ->
  ne_bit t < b ->
  match_prefix (ne_prefix t) p b = true ->
  match_prefix (ne_prefix c) p b = true.
Proof.
  intros V c t p b Hwf Hsub Hb Hlt Hmp.
  revert p b Hb Hlt Hmp.
  induction Hsub; intros p0 b0 Hb0 Hlt0 Hmp0.
  - exact Hmp0.
  - inversion Hwf as [| ? ? ? ? Hb1 ? ? Hwfl Hwfr Hbl Hbr Hpl Hpr ? ?]; subst.
    simpl in Hlt0, Hmp0.
    apply IHHsub; try assumption; [lia |].
    exact (match_prefix_trans_higher (ne_prefix l) p p0 b b0 Hb1 Hlt0 Hpl Hmp0).
  - inversion Hwf as [| ? ? ? ? Hb1 ? ? Hwfl Hwfr Hbl Hbr Hpl Hpr ? ?]; subst.
    simpl in Hlt0, Hmp0.
    apply IHHsub; try assumption; [lia |].
    exact (match_prefix_trans_higher (ne_prefix r) p p0 b b0 Hb1 Hlt0 Hpr Hmp0).
Qed.

Lemma wf_ne_subtree_bit_above : forall {V : Type} (c t : ptree V) i,
  wf_ne t -> pt_subtree c t -> ne_bit t < i ->
  Z.testbit (ne_prefix c) i = Z.testbit (ne_prefix t) i.
Proof.
  intros V c t i Hwf Hsub Hi.
  induction Hsub.
  - reflexivity.
  - inversion Hwf as [| ? ? ? ? Hb1 ? ? Hwfl Hwfr Hbl Hbr Hpl Hpr ? ?]; subst.
    simpl in Hi |- *.
    rewrite IHHsub; [| exact Hwfl | lia].
    apply match_prefix_testbit_above with (b := b); assumption.
  - inversion Hwf as [| ? ? ? ? Hb1 ? ? Hwfl Hwfr Hbl Hbr Hpl Hpr ? ?]; subst.
    simpl in Hi |- *.
    rewrite IHHsub; [| exact Hwfr | lia].
    apply match_prefix_testbit_above with (b := b); assumption.
Qed.

Theorem pt_may_hold_of_proper_subtree : forall {V : Type} (tr c : ptree V),
  wf_ne tr ->
  pt_proper_subtree c tr ->
  pt_may_hold tr c (ne_prefix c) = true.
Proof.
  intros V tr c Hwf Hpsub.
  destruct Hpsub as [p b l r c Hsub | p b l r c Hsub];
  inversion Hwf as [| ? ? ? ? Hb ? ? Hwfl Hwfr Hbl Hbr Hpl Hpr ? ?]; subst.
  - destruct (wf_ne_subtree c l Hwfl Hsub) as [Hwfc Hbc].
    pose proof (wf_ne_subtree_prefix c l p b Hwfl Hsub Hb Hbl Hpl) as Hmp.
    simpl. rewrite Hmp, Bool.andb_true_r.
    destruct c; simpl in *; [inversion Hwfc | reflexivity | apply Z.ltb_lt; lia].
  - destruct (wf_ne_subtree c r Hwfr Hsub) as [Hwfc Hbc].
    pose proof (wf_ne_subtree_prefix c r p b Hwfr Hsub Hb Hbr Hpr) as Hmp.
    simpl. rewrite Hmp, Bool.andb_true_r.
    destruct c; simpl in *; [inversion Hwfc | reflexivity | apply Z.ltb_lt; lia].
Qed.

