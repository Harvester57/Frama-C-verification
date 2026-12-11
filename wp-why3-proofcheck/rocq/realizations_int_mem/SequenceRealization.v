(** * SequenceRealization: Track B Rocq 9.2 realization of [frama_c_wp/sequence.mlw].

    Realizes [module Seq] (4 lemmas + 2 goals + all operation specifications)
    and [module Codomain] ([codomain] + [codomain_spec]).
    Every theorem is strictly [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude.
Open Scope Z_scope.

Module Seq.

  Definition seq (A : Type) : Type := list A.

  Definition length {A : Type} (u : seq A) : Z := WhyList.length u.

  Definition get {A : Type} `{Inhabited A} (u : seq A) (k : Z) : A :=
    List.nth (Z.to_nat k) u default_val.

  Theorem head : forall {A : Type} `{Inhabited A} (x : A) (u : seq A),
    get (cons x u) 0 = x.
  Proof. intros A H x u. reflexivity. Qed.

  Theorem tail : forall {A : Type} `{Inhabited A} (x : A) (u : seq A) (k : Z),
    0 < k <= length u -> get (cons x u) k = get u (k - 1).
  Proof.
    intros A H x u k Hk. unfold get.
    replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
    reflexivity.
  Qed.

  Definition seq_eq {A : Type} `{Inhabited A} (u v : seq A) : Prop :=
    length u = length v /\ forall k : Z, 0 <= k < length u -> get u k = get v k.

  Theorem reflexivity : forall {A : Type} `{Inhabited A} (u : seq A),
    seq_eq u u.
  Proof.
    intros A H u. split; [exact eq_refl | intros k _; exact eq_refl].
  Qed.

  Theorem extensivity : forall {A : Type} `{Inhabited A} (a b : seq A),
    seq_eq a b -> a = b.
  Proof.
    intros A H a. induction a as [|x a' IH]; intros [|y b'] [Hlen Hget];
      unfold length, WhyList.length in *.
    - exact eq_refl.
    - cbn in Hlen. lia.
    - cbn in Hlen. lia.
    - cbn [List.length] in Hlen, Hget.
      assert (H0 : get (x :: a') 0 = get (y :: b') 0) by (apply Hget; lia).
      cbn in H0. subst y. f_equal. apply IH.
      unfold seq_eq, length, WhyList.length. split; [lia|].
      intros k Hk.
      specialize (Hget (k + 1) ltac:(lia)).
      unfold get in Hget.
      replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) in Hget by lia.
      exact Hget.
  Qed.

  Fixpoint equal {A : Type} (eq : A -> A -> bool) (u v : seq A) : bool :=
    match u, v with
    | nil, nil => true
    | cons x u', cons y v' => eq x y && equal eq u' v'
    | _, _ => false
    end.

  Lemma equal_spec : forall {A : Type} (eq : A -> A -> bool) (u v : seq A),
    (forall x y, WhyList.mem x u -> WhyList.mem y v -> (eq x y = true <-> x = y)) ->
    (equal eq u v = true <-> u = v).
  Proof.
    intros A eq u. induction u as [|x u IH]; intros [|y v] Heq; cbn.
    - tauto.
    - split; discriminate.
    - split; discriminate.
    - rewrite Bool.andb_true_iff, Heq, IH;
        [ split; [intros [-> ->]; exact eq_refl | intros E; injection E; auto]
        | intros x' y' Hx' Hy'; apply Heq; right; assumption
        | left; exact eq_refl
        | left; exact eq_refl ].
  Qed.

  (* Constructors *)

  Definition empty {A : Type} : seq A := nil.

  Definition elt {A : Type} (e : A) : seq A := cons e nil.

  Definition hd {A : Type} `{Inhabited A} (s : seq A) : A :=
    match s with
    | nil => default_val
    | cons x _ => x
    end.

  Definition tl {A : Type} `{Inhabited A} (s : seq A) : A :=
    get s (length s - 1).

  Definition create {A : Type} (e : A) (n : Z) : seq A :=
    List.repeat e (Z.to_nat n).

  Definition reset {A B : Type} (e : A) (s : seq B) : seq A :=
    create e (length s).

  Fixpoint init_aux {A : Type} (f : Z -> A) (a : Z) (n : nat) : seq A :=
    match n with
    | O => nil
    | S k => cons (f a) (init_aux f (a + 1) k)
    end.

  Definition init {A : Type} (f : Z -> A) (a b : Z) : seq A :=
    if a <? b then init_aux f a (Z.to_nat (b - a)) else nil.

  Definition map {A B : Type} (f : A -> B) (s : seq A) : seq B :=
    List.map f s.

  (* Slices & concatenation *)

  Definition concat {A : Type} (u v : seq A) : seq A := u ++ v.

  Definition slice {A : Type} (u : seq A) (i j : Z) : seq A :=
    List.firstn (Z.to_nat (j - i)) (List.skipn (Z.to_nat i) u).

  Definition prefix {A : Type} (u : seq A) (i : Z) : seq A :=
    slice u 0 i.

  Definition suffix {A : Type} (u : seq A) (i : Z) : seq A :=
    slice u i (length u).

  Lemma create_length : forall {A : Type} (e : A) (n : Z),
    0 <= n -> length (create e n) = n.
  Proof.
    intros A e n Hn. unfold length, WhyList.length, create.
    rewrite List.repeat_length. lia.
  Qed.

  Lemma create_get : forall {A : Type} `{Inhabited A} (e : A) (n k : Z),
    0 <= n -> 0 <= k < length (create e n) -> get (create e n) k = e.
  Proof.
    intros A H e n k Hn Hk. rewrite create_length in Hk by exact Hn.
    unfold get, create.
    assert (Hk' : (Z.to_nat k < Z.to_nat n)%nat) by lia.
    clear Hn Hk. revert Hk'. generalize (Z.to_nat k) (Z.to_nat n).
    induction n0 as [|k' IH]; intros [|m] Hlt; [lia | exact eq_refl | lia |].
    cbn. apply IH. lia.
  Qed.

  Lemma init_aux_length : forall {A : Type} (f : Z -> A) (a : Z) (n : nat),
    List.length (init_aux f a n) = n.
  Proof.
    intros A f a n. revert a. induction n as [|k IH]; intros a; cbn; [exact eq_refl | f_equal; apply IH].
  Qed.

  Lemma init_length : forall {A : Type} (f : Z -> A) (a b : Z),
    a <= b -> length (init f a b) = b - a.
  Proof.
    intros A f a b Hab. unfold length, WhyList.length, init.
    destruct (Z.ltb_spec a b); [rewrite init_aux_length; lia | cbn; lia].
  Qed.

  Lemma init_aux_get : forall {A : Type} `{Inhabited A} (f : Z -> A) (a : Z) (n k : nat),
    (k < n)%nat -> List.nth k (init_aux f a n) default_val = f (a + Z.of_nat k).
  Proof.
    intros A H f a n. revert a. induction n as [|n' IH]; intros a k Hk; [lia|].
    destruct k as [|k']; cbn.
    - f_equal. lia.
    - rewrite IH by lia. f_equal. lia.
  Qed.

  Lemma init_get : forall {A : Type} `{Inhabited A} (f : Z -> A) (a b k : Z),
    a <= b -> 0 <= k < length (init f a b) -> get (init f a b) k = f (a + k).
  Proof.
    intros A H f a b k Hab Hk. rewrite init_length in Hk by exact Hab.
    unfold get, init. destruct (Z.ltb_spec a b); [|lia].
    rewrite init_aux_get by lia. f_equal. lia.
  Qed.

  Lemma concat_length : forall {A : Type} (u v : seq A),
    length (concat u v) = length u + length v.
  Proof. intros A u v. apply WhyList.length_app. Qed.

  Lemma slice_length : forall {A : Type} (u : seq A) (i j : Z),
    0 <= i <= j /\ j <= length u -> length (slice u i j) = j - i.
  Proof.
    intros A u i j [Hij Hju]. unfold length, WhyList.length, slice in *.
    rewrite List.length_firstn, List.length_skipn. lia.
  Qed.

  Theorem split : forall {A : Type} (u : seq A) (i : Z),
    0 <= i <= length u -> concat (prefix u i) (suffix u i) = u.
  Proof.
    intros A u i Hi. unfold concat, prefix, suffix, slice, length, WhyList.length in *.
    rewrite Z.sub_0_r. change (List.skipn (Z.to_nat 0) u) with u.
    rewrite List.firstn_all2 with (l := List.skipn (Z.to_nat i) u)
      by (rewrite List.length_skipn; lia).
    apply List.firstn_skipn.
  Qed.

  Theorem fullsplit : forall {A : Type} (u : seq A) (i j : Z),
    0 <= i <= j /\ j <= length u ->
    concat (concat (prefix u i) (slice u i j)) (suffix u j) = u.
  Proof.
    intros A u i j [Hij Hju]. unfold concat, prefix, suffix, slice, length, WhyList.length in *.
    rewrite Z.sub_0_r. change (List.skipn (Z.to_nat 0) u) with u.
    rewrite List.firstn_all2 with (l := List.skipn (Z.to_nat j) u)
      by (rewrite List.length_skipn; lia).
    rewrite <- List.app_assoc.
    replace (Z.to_nat j) with (Z.to_nat (j - i) + Z.to_nat i)%nat by lia.
    rewrite <- List.skipn_skipn.
    rewrite List.firstn_skipn.
    apply List.firstn_skipn.
  Qed.

  (* Tail / head insertion *)

  Definition snoc {A : Type} (s : seq A) (e : A) : seq A := concat s (elt e).
  Definition cons_elt {A : Type} (e : A) (s : seq A) : seq A := concat (elt e) s.

  (* Updates & Copies *)

  Fixpoint update_nat {A : Type} (u : seq A) (i : nat) (x : A) : seq A :=
    match u with
    | nil => nil
    | cons x0 w =>
        match i with
        | O => cons x w
        | S i' => cons x0 (update_nat w i' x)
        end
    end.

  Definition update {A : Type} (u : seq A) (i : Z) (x : A) : seq A :=
    if i <? 0 then u else update_nat u (Z.to_nat i) x.

  Definition memcpy {A : Type} (u : seq A) (i : Z) (v : seq A) (j n : Z) : seq A :=
    concat (concat (prefix u i) (slice v j (j + n))) (suffix u (i + n)).

  Definition havoc {A : Type} `{Inhabited A} (u v : seq A) (p n : Z) : Prop :=
    length u = length v /\
    (forall k : Z, 0 <= k < p -> get u k = get v k) /\
    (forall k : Z, p + n <= k < length u -> get u k = get v k).

End Seq.

Module Codomain.

  Fixpoint codomain {A : Type} (s : Seq.seq A) : PSet.set A :=
    match s with
    | nil => PSet.empty
    | cons x xs => PSet.add x (codomain xs)
    end.

  Theorem codomain_spec : forall {A : Type} `{Inhabited A} (s : Seq.seq A) (v : A),
    PSet.mem v (codomain s) <-> exists i : Z, 0 <= i < Seq.length s /\ Seq.get s i = v.
  Proof.
    intros A H s v. induction s as [|x xs IH]; cbn.
    - unfold PSet.mem, PSet.empty, Seq.length, WhyList.length. cbn.
      split; [tauto | intros [i [Hi _]]; lia].
    - unfold PSet.mem, PSet.add in *. rewrite IH.
      unfold Seq.length, WhyList.length, Seq.get in *. cbn [List.length].
      split.
      + intros [-> | [i [Hi Hget]]].
        * exists 0. split; [lia | reflexivity].
        * exists (i + 1). split; [lia|].
          replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
          exact Hget.
      + intros [i [Hi Hget]].
        destruct (Z.eq_dec i 0) as [-> | Hnz].
        * left. symmetry. exact Hget.
        * right. exists (i - 1). split; [lia|].
          replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) in Hget by lia.
          exact Hget.
  Qed.

End Codomain.
