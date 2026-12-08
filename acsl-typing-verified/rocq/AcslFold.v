(* AcslFold.v -- Stage 40 (AcslTyping_core).

   Integer constant folding of ACSL terms:
   Logic_utils.constFoldTermToInt / constFoldUnOpToInt /
   constFoldBinOpToInt (src/kernel/services/ast_queries/logic_utils.ml,
   lines 2441-2556), used by Eva (loop unroll, widen hints, unfold
   loops) and E-ACSL.

   ACSL integer arithmetic is mathematical, [/] and [%] round toward
   zero (ACSL manual 2.2.4, as in C99 6.5.5), [>>] on integers is the
   arithmetic (floor) shift, bitwise operators act on the infinite
   two's-complement representation.

   [fold_upstream] mirrors the upstream code, including its outcome
   [FCrash] for the uncaught [Division_by_zero] raised by
   [Z.erem i1 0] in the guard of the [Div] case, and its Euclidean
   [Z.ediv]/[Z.erem]. [fold] is the corrected folder; [fold_sound]
   proves that every folded constant is the value of the term under
   every environment (issue #238). *)

From Stdlib Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

Inductive fbop : Type :=
  | FAdd | FSub | FMul | FDiv | FMod | FBAnd | FBOr | FBXor
  | FShl | FShr | FEq | FNe | FLe | FGe | FLt | FGt | FLAnd | FLOr.

Inductive fuop : Type := FNeg | FBNot | FLNot.

Inductive fterm : Type :=
  | FK (z : Z)
  | FVar (n : nat)
  | FUn (op : fuop) (t : fterm)
  | FBin (op : fbop) (a b : fterm).

Definition b2z (b : bool) : Z := if b then 1 else 0.

(* Mathematical semantics (total: division by zero, whose value ACSL
   leaves unspecified, is given the value of Z.quot/Z.rem, and a shift by
   a negative amount is given the value of Z.shiftl/Z.shiftr). *)
Definition sem_fbop (op : fbop) (a b : Z) : Z :=
  match op with
  | FAdd => a + b
  | FSub => a - b
  | FMul => a * b
  | FDiv => Z.quot a b
  | FMod => Z.rem a b
  | FBAnd => Z.land a b
  | FBOr => Z.lor a b
  | FBXor => Z.lxor a b
  | FShl => Z.shiftl a b
  | FShr => Z.shiftr a b
  | FEq => b2z (Z.eqb a b)
  | FNe => b2z (negb (Z.eqb a b))
  | FLe => b2z (Z.leb a b)
  | FGe => b2z (Z.geb a b)
  | FLt => b2z (Z.ltb a b)
  | FGt => b2z (Z.gtb a b)
  | FLAnd => b2z (negb (Z.eqb a 0) && negb (Z.eqb b 0))
  | FLOr => b2z (negb (Z.eqb a 0) || negb (Z.eqb b 0))
  end.

Definition sem_fuop (op : fuop) (a : Z) : Z :=
  match op with
  | FNeg => - a
  | FBNot => Z.lnot a
  | FLNot => b2z (Z.eqb a 0)
  end.

Fixpoint fsem (e : nat -> Z) (t : fterm) : Z :=
  match t with
  | FK z => z
  | FVar n => e n
  | FUn op u => sem_fuop op (fsem e u)
  | FBin op a b => sem_fbop op (fsem e a) (fsem e b)
  end.

(* Zarith's Euclidean quotient and remainder: Z.ediv a b =
   sign(b) * floor(a / |b|), Z.erem a b = a mod |b| (in [0, |b|)). *)
Definition zediv (a b : Z) : Z := Z.sgn b * Z.div a (Z.abs b).
Definition zerem (a b : Z) : Z := Z.modulo a (Z.abs b).

(* ------------------------------------------------------------------ *)
(* Upstream folder (logic_utils.ml:2518-2553).                          *)
(* ------------------------------------------------------------------ *)

Inductive fres : Type :=
  | FCrash                 (* uncaught exception (Division_by_zero) *)
  | FVal (v : option Z).

Definition fold_bop_upstream (op : fbop) (i1 i2 : Z) : fres :=
  match op with
  | FAdd => FVal (Some (i1 + i2))
  | FSub => FVal (Some (i1 - i2))
  | FMul => FVal (Some (i1 * i2))
  | FDiv =>
      (* if Z.(equal zero i2) && Z.(is_zero (erem i1 i2)) then None
         else Some (Z.ediv i1 i2): the guard evaluates Z.erem i1 0. *)
      if Z.eqb i2 0 then FCrash else FVal (Some (zediv i1 i2))
  | FMod => if Z.eqb i2 0 then FVal None else FVal (Some (zerem i1 i2))
  | FBAnd => FVal (Some (Z.land i1 i2))
  | FBOr => FVal (Some (Z.lor i1 i2))
  | FBXor => FVal (Some (Z.lxor i1 i2))
  | FShl => if Z.geb i2 0 then FVal (Some (Z.shiftl i1 i2)) else FVal None
  | FShr => if Z.geb i2 0 then FVal (Some (Z.shiftr i1 i2)) else FVal None
  | _ => FVal (Some (sem_fbop op i1 i2))
  end.

Fixpoint fold_upstream (t : fterm) : fres :=
  match t with
  | FK z => FVal (Some z)
  | FVar _ => FVal None
  | FUn op u =>
      match fold_upstream u with
      | FVal (Some i) => FVal (Some (sem_fuop op i))
      | r => r
      end
  | FBin op a b =>
      match fold_upstream a, fold_upstream b with
      | FVal (Some i1), FVal (Some i2) => fold_bop_upstream op i1 i2
      | FCrash, _ | _, FCrash => FCrash
      | _, _ => FVal None
      end
  end.

(* ------------------------------------------------------------------ *)
(* Corrected folder.                                                   *)
(* ------------------------------------------------------------------ *)

Definition fold_bop (op : fbop) (i1 i2 : Z) : option Z :=
  match op with
  | FDiv => if Z.eqb i2 0 then None else Some (Z.quot i1 i2)
  | FMod => if Z.eqb i2 0 then None else Some (Z.rem i1 i2)
  | FShl | FShr => if Z.geb i2 0 then Some (sem_fbop op i1 i2) else None
  | _ => Some (sem_fbop op i1 i2)
  end.

Fixpoint fold (t : fterm) : option Z :=
  match t with
  | FK z => Some z
  | FVar _ => None
  | FUn op u =>
      match fold u with Some i => Some (sem_fuop op i) | None => None end
  | FBin op a b =>
      match fold a, fold b with
      | Some i1, Some i2 => fold_bop op i1 i2
      | _, _ => None
      end
  end.

Theorem fold_sound : forall t z e, fold t = Some z -> fsem e t = z.
Proof.
  induction t as [z0|n|op u IH|op a IHa b IHb]; intros z e H; simpl in *.
  - congruence.
  - discriminate.
  - destruct (fold u) as [i|] eqn:E; [|discriminate].
    inversion H; subst. rewrite (IH i e eq_refl). reflexivity.
  - destruct (fold a) as [i1|] eqn:E1; [|discriminate].
    destruct (fold b) as [i2|] eqn:E2; [|discriminate].
    rewrite (IHa i1 e eq_refl), (IHb i2 e eq_refl).
    destruct op; simpl in H;
      try (destruct (Z.eqb i2 0); [discriminate|]);
      try (destruct (Z.geb i2 0); [|discriminate]);
      inversion H; reflexivity.
Qed.

Theorem fold_div_mod_zero_none : forall a,
  fold (FBin FDiv a (FK 0)) = None /\ fold (FBin FMod a (FK 0)) = None.
Proof. intros a. split; simpl; destruct (fold a); reflexivity. Qed.

Lemma zediv_zerem : forall a b, b <> 0 -> a = b * zediv a b + zerem a b.
Proof.
  intros a b Hb. unfold zediv, zerem.
  pose proof (Z.div_mod a (Z.abs b) ltac:(lia)).
  destruct (Z.sgn_spec b) as [[Hp Hs] | [[Hz Hs] | [Hn Hs]]]; [| lia |];
    rewrite Hs.
  - rewrite Z.abs_eq in * by lia. lia.
  - rewrite Z.abs_neq in * by lia. lia.
Qed.

Lemma zerem_range : forall a b, b <> 0 -> 0 <= zerem a b < Z.abs b.
Proof. intros a b Hb. unfold zerem. apply Z.mod_pos_bound. lia. Qed.

(* Where upstream agrees with the corrected folder: on non-negative
   dividends and positive divisors, Euclidean and truncated division
   coincide. *)
Theorem upstream_agrees_nonneg : forall i1 i2,
  0 <= i1 -> 0 < i2 ->
  fold_bop_upstream FDiv i1 i2 = FVal (fold_bop FDiv i1 i2) /\
  fold_bop_upstream FMod i1 i2 = FVal (fold_bop FMod i1 i2).
Proof.
  intros i1 i2 H1 H2. unfold fold_bop_upstream, fold_bop, zediv, zerem.
  destruct (Z.eqb_spec i2 0); [lia|].
  rewrite Z.sgn_pos, Z.abs_eq by lia.
  rewrite Z.quot_div_nonneg, Z.rem_mod_nonneg by lia.
  split; f_equal; f_equal; lia.
Qed.
