(** * VlistRealization: Track B Rocq 9.2 realization of [frama_c_wp/vlist.mlw].

    Realizes [theory Vlist] (7 axioms + 34 lemmas = 41 named theorems).
    Every theorem is strictly [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude CdivRealization.
Open Scope Z_scope.

Module VlistHelpers.
  Fixpoint repeat_n {A : Type} (xs : list A) (n : nat) : list A :=
    match n with
    | O => nil
    | S k => xs ++ repeat_n xs k
    end.

  Lemma repeat_n_add : forall {A : Type} (xs : list A) (a b : nat),
    repeat_n xs (a + b) = repeat_n xs a ++ repeat_n xs b.
  Proof.
    intros A xs a b. induction a as [|a IH]; cbn; [reflexivity|].
    rewrite IH, app_assoc. reflexivity.
  Qed.

  Lemma repeat_n_snoc : forall {A : Type} (xs : list A) (n : nat),
    repeat_n xs (S n) = repeat_n xs n ++ xs.
  Proof.
    intros A xs n. replace (S n) with (n + 1)%nat by lia.
    rewrite repeat_n_add. cbn. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma repeat_n_length : forall {A : Type} (xs : list A) (n : nat),
    List.length (repeat_n xs n) = (n * List.length xs)%nat.
  Proof.
    intros A xs n. induction n as [|k IH]; cbn; [reflexivity|].
    rewrite List.length_app, IH. reflexivity.
  Qed.

  Lemma repeat_n_nil : forall {A : Type} (n : nat),
    repeat_n (@nil A) n = nil.
  Proof. induction n as [|k IH]; cbn; [reflexivity | exact IH]. Qed.
End VlistHelpers.

Module Vlist.
  Import ComputerDivision.

  Definition nil {A : Type} : list A := @List.nil A.
  Definition cons {A : Type} (x : A) (xs : list A) : list A := List.cons x xs.

  Definition length {A : Type} (l : list A) : Z := WhyList.length l.

  Definition head {A : Type} `{Inhabited A} (l : list A) : A :=
    match l with
    | List.nil => default_val
    | List.cons h _ => h
    end.

  Definition tail {A : Type} (l : list A) : list A :=
    match l with
    | List.nil => List.nil
    | List.cons _ t => t
    end.

  Definition concat {A : Type} (xs ys : list A) : list A := xs ++ ys.
  Definition elt {A : Type} (x : A) : list A := cons x nil.

  (* repeat *)

  Definition repeat {A : Type} (xs : list A) (n : Z) : list A :=
    VlistHelpers.repeat_n xs (Z.to_nat n).

  Theorem repeat_empty : forall {A : Type} (xs : list A),
    repeat xs 0 = nil.
  Proof. intros A xs. reflexivity. Qed.

  Theorem repeat_pos : forall {A : Type} (xs : list A) (n : Z),
    n > 0 -> repeat xs n = xs ++ repeat xs (n - 1).
  Proof.
    intros A xs n Hn. unfold repeat.
    replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia.
    reflexivity.
  Qed.

  (* nth *)

  Definition nth {A : Type} `{Inhabited A} (l : list A) (n : Z) : A :=
    List.nth (Z.to_nat n) l default_val.

  Theorem nth_zero : forall {A : Type} `{Inhabited A} (l : list A) (x : A),
    nth (cons x l) 0 = x.
  Proof. intros A H l x. reflexivity. Qed.

  Theorem nth_pos : forall {A : Type} `{Inhabited A} (l : list A) (n : Z),
    l <> nil -> 0 < n < length l -> nth l n = nth (tail l) (n - 1).
  Proof.
    intros A H l n Hl Hn. destruct l as [|x l']; [contradiction|].
    unfold nth, tail. replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia.
    reflexivity.
  Qed.

  (* concat *)

  Theorem concat_cons : forall {A : Type} (u v : list A) (x : A),
    concat (cons x u) v = cons x (concat u v).
  Proof. intros A u v x. reflexivity. Qed.

  Theorem head_concat : forall {A : Type} `{Inhabited A} (u v : list A),
    u <> nil -> head (concat u v) = head u.
  Proof. intros A H [|x u'] v Hu; [contradiction | reflexivity]. Qed.

  Theorem concat_tail : forall {A : Type} (u v : list A),
    u <> nil -> concat (tail u) v = tail (concat u v).
  Proof. intros A [|x u'] v Hu; [contradiction | reflexivity]. Qed.

  (* length *)

  Theorem length_pos : forall {A : Type} (w : list A), 0 <= length w.
  Proof. intros A w. apply WhyList.length_nonneg. Qed.

  Theorem length_nil : forall {A : Type}, length (@nil A) = 0.
  Proof. intros A. reflexivity. Qed.

  Theorem length_nil_bis : forall {A : Type} (w : list A), length w = 0 -> w = nil.
  Proof.
    intros A [|x w'] H; [reflexivity|].
    unfold length, WhyList.length in H. cbn [List.length] in H. lia.
  Qed.

  Theorem length_not_nil : forall {A : Type} (w : list A), w <> nil -> 0 < length w.
  Proof.
    intros A [|x w'] H; [contradiction|].
    unfold length, WhyList.length. cbn [List.length]. lia.
  Qed.

  Theorem length_cons : forall {A : Type} (x : A) (w : list A),
    length (cons x w) = 1 + length w.
  Proof. intros A x w. apply WhyList.length_cons. Qed.

  Theorem length_tail : forall {A : Type} (w : list A),
    w <> nil -> length (tail w) = length w - 1.
  Proof.
    intros A [|x w'] H; [contradiction|].
    unfold length, WhyList.length, tail. cbn [List.length]. lia.
  Qed.

  Theorem singleton_tail : forall {A : Type} (w : list A),
    length w = 1 -> tail w = nil.
  Proof.
    intros A [|x [|y w']] H; unfold length, WhyList.length in H; cbn [List.length] in H;
      [lia | reflexivity | lia].
  Qed.

  Theorem length_concat : forall {A : Type} (u v : list A),
    length (concat u v) = length u + length v.
  Proof. intros A u v. apply WhyList.length_app. Qed.

  Theorem length_repeat : forall {A : Type} (w : list A) (n : Z),
    0 <= n -> length (repeat w n) = n * length w.
  Proof.
    intros A w n Hn. unfold length, WhyList.length, repeat.
    rewrite VlistHelpers.repeat_n_length, Nat2Z.inj_mul, Z2Nat.id by exact Hn.
    reflexivity.
  Qed.

  (* nth lemmas *)

  Theorem nth_cons : forall {A : Type} `{Inhabited A} (k : Z) (x : A) (w : list A),
    0 <= k <= length w -> nth (cons x w) k = if Z.eqb k 0 then x else nth w (k - 1).
  Proof.
    intros A H k x w Hk. destruct (Z.eqb_spec k 0) as [-> | Hnz].
    - reflexivity.
    - unfold nth. replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia. reflexivity.
  Qed.

  Theorem nth_head : forall {A : Type} `{Inhabited A} (w : list A),
    w <> nil -> nth w 0 = head w.
  Proof. intros A H [|x w'] Hw; [contradiction | reflexivity]. Qed.

  Theorem nth_tail : forall {A : Type} `{Inhabited A} (k : Z) (w : list A),
    0 < k < length w - 1 -> nth (tail w) (k - 1) = nth w k.
  Proof.
    intros A H k [|x w'] Hk; unfold length, WhyList.length in Hk; cbn in Hk; [lia|].
    unfold nth, tail. replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia.
    reflexivity.
  Qed.

  Theorem nth_concat : forall {A : Type} `{Inhabited A} (u v : list A) (k : Z),
    0 <= k < length u + length v ->
    nth (concat u v) k = if k <? length u then nth u k else nth v (k - length u).
  Proof.
    intros A H u v k Hk. unfold nth, concat, length, WhyList.length in *.
    destruct (Z.ltb_spec k (Z.of_nat (List.length u))) as [Hlt | Hge].
    - apply List.app_nth1. lia.
    - rewrite List.app_nth2 by lia. f_equal. lia.
  Qed.

  (* equality of Lists *)

  Definition vlist_eq {A : Type} `{Inhabited A} (u v : list A) : Prop :=
    length u = length v /\ forall i : Z, 0 <= i < length u -> nth u i = nth v i.

  Theorem extensionality : forall {A : Type} `{Inhabited A} (u v : list A),
    vlist_eq u v -> u = v.
  Proof.
    intros A H u. induction u as [|x u' IH]; intros [|y v'] [Hlen Hnth];
      unfold length, WhyList.length in *.
    - reflexivity.
    - cbn in Hlen. lia.
    - cbn in Hlen. lia.
    - cbn [List.length] in Hlen, Hnth.
      assert (H0 : nth (x :: u') 0 = nth (y :: v') 0) by (apply Hnth; lia).
      cbn in H0. subst y. f_equal. apply IH.
      unfold vlist_eq, length, WhyList.length. split; [lia|].
      intros i Hi.
      specialize (Hnth (i + 1) ltac:(lia)).
      unfold nth in Hnth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) in Hnth by lia.
      exact Hnth.
  Qed.

  (* neutral elements *)

  Lemma vlist_eq_refl : forall {A : Type} `{Inhabited A} (w : list A), vlist_eq w w.
  Proof. intros A H w. split; reflexivity. Qed.

  Theorem eq_nil_concat : forall {A : Type} `{Inhabited A} (w : list A),
    vlist_eq (concat nil w) w /\ vlist_eq (concat w nil) w.
  Proof.
    intros A H w. unfold concat, nil. rewrite app_nil_l, app_nil_r.
    split; apply vlist_eq_refl.
  Qed.

  Theorem rw_nil_concat_left : forall {A : Type} (w : list A), concat nil w = w.
  Proof. intros A w. reflexivity. Qed.

  Theorem rw_nil_concat_right : forall {A : Type} (w : list A), concat w nil = w.
  Proof. intros A w. apply app_nil_r. Qed.

  (* normalization *)

  Theorem eq_cons_concat : forall {A : Type} `{Inhabited A} (x : A) (v w : list A),
    vlist_eq (concat (cons x v) w) (cons x (concat v w)).
  Proof. intros A H x v w. apply vlist_eq_refl. Qed.

  Theorem rw_cons_concat : forall {A : Type} (x : A) (v w : list A),
    concat (cons x v) w = cons x (concat v w).
  Proof. intros A x v w. reflexivity. Qed.

  Theorem rw_nil_cons_concat : forall {A : Type} (x : A) (w : list A),
    concat (cons x nil) w = cons x w.
  Proof. intros A x w. reflexivity. Qed.

  (* associativity *)

  Theorem eq_assoc_concat : forall {A : Type} `{Inhabited A} (u v w : list A),
    vlist_eq (concat (concat u v) w) (concat u (concat v w)).
  Proof.
    intros A H u v w. unfold concat. rewrite app_assoc. apply vlist_eq_refl.
  Qed.

  (* repeat *)

  Theorem rw_nil_repeat : forall {A : Type} (n : Z),
    n >= 0 -> repeat (@nil A) n = nil.
  Proof. intros A n _. apply VlistHelpers.repeat_n_nil. Qed.

  Theorem rw_repeat_zero : forall {A : Type} (w : list A),
    repeat w 0 = nil.
  Proof. intros A w. reflexivity. Qed.

  Theorem eq_repeat_one : forall {A : Type} `{Inhabited A} (w : list A),
    vlist_eq (repeat w 1) w.
  Proof.
    intros A H w. unfold repeat. change (Z.to_nat 1) with 1%nat.
    cbn [VlistHelpers.repeat_n]. rewrite app_nil_r. apply vlist_eq_refl.
  Qed.

  Theorem rw_repeat_one : forall {A : Type} (w : list A),
    repeat w 1 = w.
  Proof.
    intros A w. unfold repeat. change (Z.to_nat 1) with 1%nat.
    cbn [VlistHelpers.repeat_n]. apply app_nil_r.
  Qed.

  Theorem repeat_more : forall {A : Type} (w : list A) (n : Z),
    0 <= n -> repeat w (n + 1) = concat (repeat w n) w.
  Proof.
    intros A w n Hn. unfold repeat, concat.
    replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
    apply VlistHelpers.repeat_n_snoc.
  Qed.

  Theorem rw_repeat_concat : forall {A : Type} (p q : Z) (w : list A),
    0 <= p -> 0 <= q -> repeat w (p + q) = concat (repeat w p) (repeat w q).
  Proof.
    intros A p q w Hp Hq. unfold repeat, concat.
    rewrite Z2Nat.inj_add by lia. apply VlistHelpers.repeat_n_add.
  Qed.

  Theorem eq_repeat_concat : forall {A : Type} `{Inhabited A} (p q : Z) (w : list A),
    0 <= p -> 0 <= q -> vlist_eq (repeat w (p + q)) (concat (repeat w p) (repeat w q)).
  Proof.
    intros A H p q w Hp Hq. rewrite rw_repeat_concat by lia. apply vlist_eq_refl.
  Qed.

  Theorem rw_repeat_after : forall {A : Type} (p : Z) (w : list A),
    0 <= p -> concat (repeat w p) w = repeat w (p + 1).
  Proof.
    intros A p w Hp. symmetry. apply repeat_more. exact Hp.
  Qed.

  Theorem rw_repeat_before : forall {A : Type} (p : Z) (w : list A),
    0 <= p -> concat w (repeat w p) = repeat w (p + 1).
  Proof.
    intros A p w Hp. unfold repeat, concat.
    replace (Z.to_nat (p + 1)) with (S (Z.to_nat p)) by lia.
    reflexivity.
  Qed.

  Theorem nth_repeat : forall {A : Type} `{Inhabited A} (w : list A) (n k : Z),
    0 <= k < n * length w -> nth (repeat w n) k = nth w (cmod k (length w)).
  Proof.
    intros A H w n k Hk.
    assert (Hlw : 0 < length w).
    { pose proof (length_pos w) as Hp.
      destruct (Z.eq_dec (length w) 0) as [Ez | Hnz]; [rewrite Ez in Hk; lia | lia]. }
    assert (Hn : 0 < n) by nia.
    remember (Z.to_nat n) as m eqn:Hm.
    assert (Hnm : n = Z.of_nat m) by lia.
    subst n. clear Hm.
    revert k Hk. induction m as [|m' IH]; intros k Hk; [cbn in Hk; lia|].
    assert (Hstep : repeat w (Z.of_nat (S m')) = concat w (repeat w (Z.of_nat m'))).
    { unfold repeat, concat. rewrite !Nat2Z.id. reflexivity. }
    rewrite Hstep.
    rewrite nth_concat by (rewrite length_repeat by lia; nia).
    destruct (Z.ltb_spec k (length w)) as [Hlt | Hge].
    - f_equal. unfold cmod. rewrite Z.rem_mod_nonneg, Z.mod_small by lia. reflexivity.
    - rewrite IH by nia. f_equal.
      unfold cmod. rewrite !Z.rem_mod_nonneg by lia.
      replace k with ((k - length w) + 1 * length w) at 2 by lia.
      rewrite Z.mod_add by lia. reflexivity.
  Qed.

  (* repeat_box *)

  Definition repeat_box {A : Type} (xs : list A) (n : Z) : list A := repeat xs n.

  Theorem rw_repeat_box_unfold : forall {A : Type} (w : list A) (n : Z),
    repeat_box w n = repeat w n.
  Proof. intros A w n. reflexivity. Qed.

  Theorem rw_repeat_plus_box_unfold : forall {A : Type} (w : list A) (a b : Z),
    0 <= a -> 0 <= b -> repeat_box w (a + b) = concat (repeat w a) (repeat w b).
  Proof.
    intros A w a b Ha Hb. unfold repeat_box. apply rw_repeat_concat; assumption.
  Qed.

  Theorem rw_repeat_plus_one_box_unfold : forall {A : Type} (w : list A) (n : Z),
    0 < n ->
    repeat_box w n = concat (repeat w (n - 1)) w /\
    repeat_box w (n + 1) = concat (repeat w n) w.
  Proof.
    intros A w n Hn. unfold repeat_box. split.
    - replace n with ((n - 1) + 1) at 1 by lia. apply repeat_more. lia.
    - apply repeat_more. lia.
  Qed.

End Vlist.
