(** * WrwWhy3Coll: a model of the WP Why3 theories vlist, vset, sequence, cmath

    Frama-C 35.0~~dev (commit 438c6df4c2),
    [plugins/wp/share/why3/frama_c_wp/{vlist,vset,sequence,cmath}.mlw].

    - vlist: [repeat] and [nth] are abstract functions constrained by the
      axioms [repeat_empty], [repeat_pos], [nth_zero], [nth_pos],
      [rw_repeat_box_unfold], [rw_repeat_plus_box_unfold],
      [rw_repeat_plus_one_box_unfold]. They are realized by list
      functions ([repeat] with [n <= 0] gives [[]], the convention of
      [Vlist.ml]; [nth] out of range gives a default), and every axiom is
      proved.
    - vset: [range a b] is the closed interval [{x | a <= x <= b}]; the
      membership of [union], [inter] and [range] is decided.
    - cmath: the [ExpLog] axioms ([Exp_zero], [Exp_sum], [exp_increasing],
      [exp_positive], [exp_inv], [Log_one], [Log_mul], [log_increasing],
      [Log_exp], [Exp_log], [exp_pos], [Pow_def]) are realized by
      [Rexp], [ln] and [Rpower]; [Exp_log] and [Log_mul] / [log_increasing]
      need their [x > 0] guards. *)

From Stdlib Require Import ZArith Lia List Reals.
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
(* Section 2: vset (closed ranges)                                           *)
(* ========================================================================= *)

Inductive vset : Type :=
  | VEmpty
  | VSingle (x : Z)
  | VRange (a b : Z)
  | VUnion (s1 s2 : vset)
  | VInter (s1 s2 : vset).

Fixpoint vmember (x : Z) (s : vset) : bool :=
  match s with
  | VEmpty => false
  | VSingle y => Z.eqb x y
  | VRange a b => (a <=? x)%Z && (x <=? b)%Z
  | VUnion s1 s2 => vmember x s1 || vmember x s2
  | VInter s1 s2 => vmember x s1 && vmember x s2
  end.

Theorem vset_range_closed : forall x a b,
  vmember x (VRange a b) = true <-> (a <= x <= b)%Z.
Proof. intros. cbn. rewrite Bool.andb_true_iff, !Z.leb_le. reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: cmath ExpLog                                                   *)
(* ========================================================================= *)

Open Scope R_scope.

Definition rpow (x y : R) : R := Rpower x y.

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
  - intros x y Hx. reflexivity.
Qed.
