(** * WrwWhy3Coll: a model of the WP Why3 theories vlist, vset, sequence, cmath

    Frama-C 35.0~~dev (commit 438c6df4c2),
    [plugins/wp/share/why3/frama_c_wp/{vlist,vset,sequence,cmath}.mlw].

    - Section 1 (vlist): [repeat] and [nth] are abstract functions
      constrained by the seven axioms [repeat_empty], [repeat_pos],
      [nth_zero], [nth_pos], [rw_repeat_box_unfold],
      [rw_repeat_plus_box_unfold], [rw_repeat_plus_one_box_unfold]. They
      are realized by list functions ([repeat] with [n <= 0] gives [[]],
      the convention of [Vlist.ml]; [nth] out of range gives a default),
      and every axiom is proved.
    - Section 2 (vset): all four interval constructors of [vset.mlw]
      ([range], [range_sup], [range_inf], [range_all]) plus [empty],
      [singleton], [union], [inter], [vsubset], and [vdisjoint].
    - Section 3 (sequence): finite sequences over lists ([seq_len],
      [seq_get], definitional equality [seq_eq], [seq_head], [seq_tail],
      [seq_extensivity], and [seq_equal_spec]), covering the four lemmas
      of [sequence.mlw].
    - Section 4 (cmath): the twelve [ExpLog] axioms ([Exp_zero],
      [Exp_sum], [exp_increasing], [exp_positive], [exp_inv], [Log_one],
      [Log_mul], [log_increasing], [Log_exp], [Exp_log], [exp_pos],
      [Pow_def]) realized by [Rexp], [ln] and [Rpower]. Note that
      [cmath.mlw] declares both [exp_positive] (line 53) and [exp_pos]
      (line 75) with the same formula [exp x > 0]. *)

From Stdlib Require Import ZArith Lia Bool List Reals.
Import ListNotations.

Ltac splits := repeat match goal with |- _ /\ _ => split | |- _ <-> _ => split end.

(* ========================================================================= *)
(* Section 1: vlist                                                          *)
(* ========================================================================= *)

Section Vlist.
Variable A : Type.
Variable dflt : A.

Fixpoint repeat_n (xs : list A) (n : nat) : list A :=
  match n with O => [] | S k => xs ++ repeat_n xs k end.

Definition vrepeat (xs : list A) (n : Z) : list A := repeat_n xs (Z.to_nat n).
Definition vnth (l : list A) (n : Z) : A := nth (Z.to_nat n) l dflt.
Definition vrepeat_box (xs : list A) (n : Z) : list A := vrepeat xs n.

Lemma repeat_n_add : forall xs a b, repeat_n xs (a + b) = repeat_n xs a ++ repeat_n xs b.
Proof. intros xs a b. induction a as [|a IH]; cbn; [reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.

Lemma repeat_n_snoc : forall xs n, repeat_n xs (S n) = repeat_n xs n ++ xs.
Proof.
  intros xs n. replace (S n) with (n + 1)%nat by lia. rewrite repeat_n_add. cbn. rewrite app_nil_r.
  reflexivity.
Qed.

Theorem vlist_axioms_model :
  (forall xs, vrepeat xs 0 = []) /\
  (forall xs n, (n > 0)%Z -> vrepeat xs n = xs ++ vrepeat xs (n - 1)) /\
  (forall l x, vnth (x :: l) 0 = x) /\
  (forall l n, l <> [] -> (0 < n < Z.of_nat (length l))%Z -> vnth l n = vnth (tl l) (n - 1)) /\
  (forall w n, vrepeat_box w n = vrepeat w n) /\
  (forall w a b, (0 <= a)%Z -> (0 <= b)%Z -> vrepeat_box w (a + b) = vrepeat w a ++ vrepeat w b) /\
  (forall w n, (0 < n)%Z ->
     vrepeat_box w n = vrepeat w (n - 1) ++ w /\ vrepeat_box w (n + 1) = vrepeat w n ++ w).
Proof.
  unfold vrepeat_box, vrepeat, vnth. splits.
  - reflexivity.
  - intros xs n Hn. replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. reflexivity.
  - reflexivity.
  - intros l n Hl Hn. destruct l as [|x l]; [congruence|]. cbn [tl].
    replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. reflexivity.
  - reflexivity.
  - intros w a b Ha Hb. rewrite Z2Nat.inj_add by lia. apply repeat_n_add.
  - intros w n Hn. split.
    + replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. apply repeat_n_snoc.
    + replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia. apply repeat_n_snoc.
Qed.

End Vlist.

(* ========================================================================= *)
(* Section 2: vset (closed and half-open integer ranges)                     *)
(* ========================================================================= *)

Inductive vset : Type :=
  | VEmpty
  | VSingle (x : Z)
  | VRange (a b : Z)
  | VRangeSup (b : Z)
  | VRangeInf (a : Z)
  | VAll
  | VUnion (s1 s2 : vset)
  | VInter (s1 s2 : vset).

Fixpoint vmember (x : Z) (s : vset) : bool :=
  match s with
  | VEmpty => false
  | VSingle y => Z.eqb x y
  | VRange a b => (a <=? x)%Z && (x <=? b)%Z
  | VRangeSup b => (x <=? b)%Z
  | VRangeInf a => (a <=? x)%Z
  | VAll => true
  | VUnion s1 s2 => vmember x s1 || vmember x s2
  | VInter s1 s2 => vmember x s1 && vmember x s2
  end.

Definition vsubset (s1 s2 : vset) : Prop :=
  forall x, vmember x s1 = true -> vmember x s2 = true.

Definition vdisjoint (s1 s2 : vset) : Prop :=
  forall x, ~ (vmember x s1 = true /\ vmember x s2 = true).

Theorem vset_range_closed : forall x a b,
  vmember x (VRange a b) = true <-> (a <= x <= b)%Z.
Proof. intros. cbn. rewrite Bool.andb_true_iff, !Z.leb_le. reflexivity. Qed.

Theorem vset_ranges_spec : forall x a b s1 s2,
  (vmember x VEmpty = false) /\
  (vmember x (VSingle a) = true <-> x = a) /\
  (vmember x (VRangeSup b) = true <-> (x <= b)%Z) /\
  (vmember x (VRangeInf a) = true <-> (a <= x)%Z) /\
  (vmember x VAll = true) /\
  (vmember x (VUnion s1 s2) = true <-> vmember x s1 = true \/ vmember x s2 = true) /\
  (vmember x (VInter s1 s2) = true <-> vmember x s1 = true /\ vmember x s2 = true).
Proof.
  intros. cbn. splits;
    rewrite ?Z.eqb_eq, ?Z.leb_le, ?Bool.orb_true_iff, ?Bool.andb_true_iff; tauto.
Qed.

Theorem vset_range_disjoint_iff : forall a1 b1 a2 b2,
  (a1 <= b1)%Z -> (a2 <= b2)%Z ->
  (vdisjoint (VRange a1 b1) (VRange a2 b2) <-> (b1 < a2 \/ b2 < a1)%Z).
Proof.
  intros a1 b1 a2 b2 H1 H2. unfold vdisjoint. split.
  - intros Hd. destruct (Z_lt_ge_dec b1 a2) as [|Hge1]; [left; exact l|].
    destruct (Z_lt_ge_dec b2 a1) as [|Hge2]; [right; exact l|].
    exfalso. apply (Hd (Z.max a1 a2)). rewrite !vset_range_closed. lia.
  - intros [H|H] x [Hx1 Hx2]; rewrite vset_range_closed in Hx1, Hx2; lia.
Qed.

(* ========================================================================= *)
(* Section 3: sequence (finite sequences over lists)                         *)
(* ========================================================================= *)

Section Sequence.
Variable A : Type.

Definition seq_len (u : list A) : Z := Z.of_nat (length u).
Definition seq_get (u : list A) (k : Z) : option A :=
  if (k <? 0)%Z then None else nth_error u (Z.to_nat k).

Definition seq_eq (u v : list A) : Prop :=
  seq_len u = seq_len v /\ forall k, (0 <= k < seq_len u)%Z -> seq_get u k = seq_get v k.

Theorem sequence_lemmas :
  (forall x u, seq_get (x :: u) 0 = Some x) /\
  (forall x u k, (0 < k <= seq_len u)%Z -> seq_get (x :: u) k = seq_get u (k - 1)) /\
  (forall u, seq_eq u u) /\
  (forall u v, seq_eq u v -> u = v).
Proof.
  splits.
  - intros x u. reflexivity.
  - intros x u k Hk. unfold seq_get, seq_len in *.
    destruct (Z.ltb_spec k 0); [lia|].
    destruct (Z.ltb_spec (k - 1) 0); [lia|].
    replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia. reflexivity.
  - intros u. split; [reflexivity | intros; reflexivity].
  - intros u. induction u as [|x u IH]; intros [|y v] [Hlen Hget]; unfold seq_len in *.
    + reflexivity.
    + cbn in Hlen. lia.
    + cbn in Hlen. lia.
    + cbn [length] in Hlen, Hget.
      assert (H0 : seq_get (x :: u) 0 = seq_get (y :: v) 0) by (apply Hget; lia).
      cbn in H0. injection H0 as ->. f_equal. apply IH. unfold seq_eq, seq_len. split; [lia|].
      intros k Hk.
      specialize (Hget (k + 1)%Z ltac:(lia)).
      unfold seq_get in Hget.
      destruct (Z.ltb_spec (k + 1) 0); [lia|].
      replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) in Hget by lia.
      cbn [nth_error] in Hget. unfold seq_get.
      destruct (Z.ltb_spec k 0); [lia|]. exact Hget.
Qed.

Fixpoint seq_equal (eqb : A -> A -> bool) (u v : list A) : bool :=
  match u, v with
  | [], [] => true
  | x :: u', y :: v' => eqb x y && seq_equal eqb u' v'
  | _, _ => false
  end.

Theorem sequence_equal_spec : forall (eqb : A -> A -> bool) u v,
  (forall x y, In x u -> In y v -> (eqb x y = true <-> x = y)) ->
  (seq_equal eqb u v = true <-> u = v).
Proof.
  intros eqb u. induction u as [|x u IH]; intros [|y v] Heq; cbn.
  - tauto.
  - split; discriminate.
  - split; discriminate.
  - rewrite Bool.andb_true_iff, Heq, IH;
      [ split; [intros [-> ->]; reflexivity | intros E; injection E; auto]
      | intros x' y' Hx' Hy'; apply Heq; right; assumption
      | left; reflexivity
      | left; reflexivity ].
Qed.

End Sequence.

(* ========================================================================= *)
(* Section 4: cmath ExpLog                                                   *)
(* ========================================================================= *)

Open Scope R_scope.

Definition rpow (x y : R) : R := Rpower x y.

(** All 12 [ExpLog] axioms of [cmath.mlw]: [Exp_zero], [Exp_sum],
    [exp_increasing], [exp_positive], [exp_inv], [Log_one], [Log_mul],
    [log_increasing], [Log_exp], [Exp_log], [exp_pos] (duplicate of
    [exp_positive] at line 75), [Pow_def]. *)
Theorem cmath_explog_model :
  exp 0 = 1 /\
  (forall x y, exp (x + y) = exp x * exp y) /\
  (forall x y, x <= y -> exp x <= exp y) /\
  (forall x, exp x > 0) /\
  (forall x, exp (- x) = / exp x) /\
  ln 1 = 0 /\
  (forall x y, x > 0 /\ y > 0 -> ln (x * y) = ln x + ln y) /\
  (forall x y, 0 < x <= y -> ln x <= ln y) /\
  (forall x, ln (exp x) = x) /\
  (forall x, x > 0 -> exp (ln x) = x) /\
  (forall x, exp x > 0) /\
  (forall x y, x > 0 -> rpow x y = exp (y * ln x)).
Proof.
  splits.
  - apply exp_0.
  - apply exp_plus.
  - intros x y H. destruct (Rle_lt_or_eq_dec x y H) as [Hl | ->]; [left; apply exp_increasing, Hl | right; reflexivity].
  - apply exp_pos.
  - apply exp_Ropp.
  - apply ln_1.
  - intros x y [Hx Hy]. apply ln_mult; assumption.
  - intros x y [Hx Hxy]. destruct (Rle_lt_or_eq_dec x y Hxy) as [Hl | ->];
      [left; apply ln_increasing; assumption | right; reflexivity].
  - apply ln_exp.
  - intros x Hx. apply exp_ln, Hx.
  - apply exp_pos.
  - intros x y Hx. reflexivity.
Qed.
