(* WbSequent: the WP sequent language of Conditions.ml (Frama-C 35.0~~dev,
   plugins/wp/src/Conditions.ml) with nested If / Either steps and the
   global pre-order step numbering used by tactic scripts
   (Conditions.index_step, step_at, in_sequence_add_list).

   Terms are integer terms with uninterpreted unary logic functions,
   C-like integer operators (Qed truncated division, Cint bitwise
   operators) and functional arrays. Formulas are first-order with
   quantifiers that range over a finite carrier [dom]; every theorem of
   this development is universally quantified over [dom], and formulas
   without quantifiers are evaluated exactly. The semantics is boolean,
   so it is decidable and extractable, and no classical axiom is used. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Syntax                                                               *)
(* ------------------------------------------------------------------ *)

Inductive term : Type :=
| TVar (x : nat)
| TCst (z : Z)
| TAdd (a b : term)
| TSub (a b : term)
| TMul (a b : term)
| TQuot (a b : term)
| TRem (a b : term)
| TFun (f : nat) (a : term)
| TLand (a b : term)
| TLsl (a b : term)
| TLsr (a b : term)
| TGet (a : aterm) (i : term)
with aterm : Type :=
| AVar (n : nat)
| ASet (a : aterm) (i v : term).

Inductive form : Type :=
| FTrue
| FFalse
| FEq (a b : term)
| FLe (a b : term)
| FLt (a b : term)
| FPred (p : nat) (a : term)
| FBit (a : term) (k : Z)
| FNot (p : form)
| FAnd (p q : form)
| FOr (p q : form)
| FImp (p q : form)
| FIf (c p q : form)
| FAll (x : nat) (p : form)
| FEx (x : nat) (p : form).

(* Conditions.condition restricted to its logical content: Have / When /
   Type / Core / Init all denote a hypothesis (SHave); State and Probe
   carry no logical content and are omitted. *)
Inductive step : Type :=
| SHave (p : form)
| SBranch (c : form) (a b : seq)
| SEither (cs : cases)
with seq : Type :=
| SNil
| SCons (s : step) (r : seq)
with cases : Type :=
| CNil
| CCons (q : seq) (r : cases).

Definition sequent : Type := (seq * form)%type.

(* ------------------------------------------------------------------ *)
(* Semantics                                                            *)
(* ------------------------------------------------------------------ *)

Record model : Type := mkModel {
  mv : nat -> Z;
  mf : nat -> Z -> Z;
  mp : nat -> Z -> bool;
  ma : nat -> Z -> Z
}.

Definition upd (m : model) (x : nat) (v : Z) : model :=
  mkModel (fun y => if Nat.eqb y x then v else mv m y) (mf m) (mp m) (ma m).

Fixpoint teval (m : model) (t : term) : Z :=
  match t with
  | TVar x => mv m x
  | TCst z => z
  | TAdd a b => teval m a + teval m b
  | TSub a b => teval m a - teval m b
  | TMul a b => teval m a * teval m b
  | TQuot a b => Z.quot (teval m a) (teval m b)
  | TRem a b => Z.rem (teval m a) (teval m b)
  | TFun f a => mf m f (teval m a)
  | TLand a b => Z.land (teval m a) (teval m b)
  | TLsl a b => Z.shiftl (teval m a) (teval m b)
  | TLsr a b => Z.shiftr (teval m a) (teval m b)
  | TGet a i => aeval m a (teval m i)
  end
with aeval (m : model) (a : aterm) : Z -> Z :=
  match a with
  | AVar n => ma m n
  | ASet a i v =>
      fun z => if Z.eqb z (teval m i) then teval m v else aeval m a z
  end.

Fixpoint feval (dom : list Z) (m : model) (p : form) : bool :=
  match p with
  | FTrue => true
  | FFalse => false
  | FEq a b => Z.eqb (teval m a) (teval m b)
  | FLe a b => Z.leb (teval m a) (teval m b)
  | FLt a b => Z.ltb (teval m a) (teval m b)
  | FPred q a => mp m q (teval m a)
  | FBit a k => Z.testbit (teval m a) k
  | FNot p => negb (feval dom m p)
  | FAnd p q => feval dom m p && feval dom m q
  | FOr p q => feval dom m p || feval dom m q
  | FImp p q => implb (feval dom m p) (feval dom m q)
  | FIf c p q => if feval dom m c then feval dom m p else feval dom m q
  | FAll x p => forallb (fun v => feval dom (upd m x v) p) dom
  | FEx x p => existsb (fun v => feval dom (upd m x v) p) dom
  end.

Fixpoint step_eval (dom : list Z) (m : model) (s : step) : bool :=
  match s with
  | SHave p => feval dom m p
  | SBranch c a b =>
      if feval dom m c then seq_eval dom m a else seq_eval dom m b
  | SEither cs => cases_eval dom m cs
  end
with seq_eval (dom : list Z) (m : model) (q : seq) : bool :=
  match q with
  | SNil => true
  | SCons s r => step_eval dom m s && seq_eval dom m r
  end
with cases_eval (dom : list Z) (m : model) (cs : cases) : bool :=
  match cs with
  | CNil => false
  | CCons q r => seq_eval dom m q || cases_eval dom m r
  end.

(* A model refutes a sequent when it satisfies every hypothesis and
   falsifies the goal. *)
Definition refutes (dom : list Z) (m : model) (s : sequent) : bool :=
  seq_eval dom m (fst s) && negb (feval dom m (snd s)).

Definition holds (dom : list Z) (s : sequent) : Prop :=
  forall m, refutes dom m s = false.

(* ------------------------------------------------------------------ *)
(* Tacticals                                                            *)
(* ------------------------------------------------------------------ *)

(* Tactical.process: a tactic returns the list of sub-goals, or None when
   it is not applicable. *)
Definition tactic : Type := sequent -> option (list sequent).

(* Soundness: valid sub-goals entail the goal. *)
Definition tactical_sound (t : tactic) : Prop :=
  forall dom s subs,
    t s = Some subs -> (forall s', In s' subs -> holds dom s') -> holds dom s.

(* Model-local soundness: every model refuting the goal refutes one of the
   sub-goals. It is decidable on a given model, which the differential
   harness exploits. *)
Definition local_sound (t : tactic) : Prop :=
  forall dom s subs m,
    t s = Some subs -> refutes dom m s = true ->
    exists s', In s' subs /\ refutes dom m s' = true.

(* Same, for a carrier that is not empty (tactics introducing an
   existential from a universal). *)
Definition local_sound_ne (t : tactic) : Prop :=
  forall dom s subs m,
    dom <> [] -> t s = Some subs -> refutes dom m s = true ->
    exists s', In s' subs /\ refutes dom m s' = true.

(* Completeness (precision): a valid goal yields valid sub-goals. *)
Definition tactical_complete (t : tactic) : Prop :=
  forall dom s subs,
    t s = Some subs -> holds dom s -> forall s', In s' subs -> holds dom s'.

Theorem local_sound_tactical_sound :
  forall t, local_sound t -> tactical_sound t.
Proof.
  intros t Hl dom s subs Ht Hsub m.
  destruct (refutes dom m s) eqn:E; [|reflexivity].
  destruct (Hl dom s subs m Ht E) as [s' [Hin Hr]].
  rewrite (Hsub s' Hin m) in Hr. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Decidable equality of terms                                          *)
(* ------------------------------------------------------------------ *)

Fixpoint term_eqb (a b : term) : bool :=
  match a, b with
  | TVar x, TVar y => Nat.eqb x y
  | TCst x, TCst y => Z.eqb x y
  | TAdd a1 a2, TAdd b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TSub a1 a2, TSub b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TMul a1 a2, TMul b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TQuot a1 a2, TQuot b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TRem a1 a2, TRem b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TFun f a1, TFun g b1 => Nat.eqb f g && term_eqb a1 b1
  | TLand a1 a2, TLand b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TLsl a1 a2, TLsl b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TLsr a1 a2, TLsr b1 b2 => term_eqb a1 b1 && term_eqb a2 b2
  | TGet a1 i1, TGet b1 j1 => aterm_eqb a1 b1 && term_eqb i1 j1
  | _, _ => false
  end
with aterm_eqb (a b : aterm) : bool :=
  match a, b with
  | AVar x, AVar y => Nat.eqb x y
  | ASet a1 i1 v1, ASet b1 j1 w1 =>
      aterm_eqb a1 b1 && term_eqb i1 j1 && term_eqb v1 w1
  | _, _ => false
  end.

Lemma term_eqb_eq_mut :
  (forall a b, term_eqb a b = true -> a = b) /\
  (forall a b, aterm_eqb a b = true -> a = b).
Proof.
  apply (term_aterm_mutind
           (fun a => forall b, term_eqb a b = true -> a = b)
           (fun a => forall b, aterm_eqb a b = true -> a = b));
    intros; destruct b; simpl in *; try discriminate;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
           | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
           | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst
           end;
    try reflexivity;
    repeat match goal with
           | IH : forall b, term_eqb ?x b = true -> ?x = b,
             H : term_eqb ?x ?y = true |- _ => apply IH in H; subst
           | IH : forall b, aterm_eqb ?x b = true -> ?x = b,
             H : aterm_eqb ?x ?y = true |- _ => apply IH in H; subst
           end; reflexivity.
Qed.

Lemma term_eqb_eq : forall a b, term_eqb a b = true -> a = b.
Proof. exact (proj1 term_eqb_eq_mut). Qed.

(* ------------------------------------------------------------------ *)
(* Free variables and substitution of a term by a term                  *)
(* ------------------------------------------------------------------ *)

Fixpoint tfree (x : nat) (t : term) : bool :=
  match t with
  | TVar y => Nat.eqb x y
  | TCst _ => false
  | TAdd a b | TSub a b | TMul a b | TQuot a b | TRem a b
  | TLand a b | TLsl a b | TLsr a b => tfree x a || tfree x b
  | TFun _ a => tfree x a
  | TGet a i => afree x a || tfree x i
  end
with afree (x : nat) (a : aterm) : bool :=
  match a with
  | AVar _ => false
  | ASet a i v => afree x a || tfree x i || tfree x v
  end.

Fixpoint ffree (x : nat) (p : form) : bool :=
  match p with
  | FTrue | FFalse => false
  | FEq a b | FLe a b | FLt a b => tfree x a || tfree x b
  | FPred _ a | FBit a _ => tfree x a
  | FNot p => ffree x p
  | FAnd p q | FOr p q | FImp p q => ffree x p || ffree x q
  | FIf c p q => ffree x c || ffree x p || ffree x q
  | FAll y p | FEx y p => negb (Nat.eqb x y) && ffree x p
  end.

Lemma teval_upd_mut :
  forall m x v,
    (forall t, tfree x t = false -> teval (upd m x v) t = teval m t) /\
    (forall a, afree x a = false -> forall z, aeval (upd m x v) a z = aeval m a z).
Proof.
  intros m x v.
  apply (term_aterm_mutind
           (fun t => tfree x t = false -> teval (upd m x v) t = teval m t)
           (fun a => afree x a = false -> forall z, aeval (upd m x v) a z = aeval m a z));
    simpl; intros;
    repeat match goal with
           | H : _ || _ = false |- _ => apply orb_false_iff in H; destruct H
           end;
    try (rewrite ?H, ?H0, ?H1 by assumption; reflexivity).
  - rewrite Nat.eqb_sym in H. rewrite H. reflexivity.
  - rewrite H by assumption. reflexivity.
  - rewrite H0 by assumption. rewrite H by assumption. reflexivity.
  - rewrite H0 by assumption. rewrite H1 by assumption.
    rewrite H by assumption. reflexivity.
Qed.

Lemma teval_upd : forall m x v t,
  tfree x t = false -> teval (upd m x v) t = teval m t.
Proof. intros. apply (proj1 (teval_upd_mut m x v)); assumption. Qed.

Lemma feval_upd : forall dom p m x v,
  ffree x p = false -> feval dom (upd m x v) p = feval dom m p.
Proof.
  intros dom p. induction p; intros m x v H; simpl in *;
    repeat match goal with
           | H : _ || _ = false |- _ => apply orb_false_iff in H; destruct H
           end;
    try (rewrite ?teval_upd by assumption; reflexivity);
    try (rewrite ?IHp, ?IHp1, ?IHp2, ?IHp3 by assumption; reflexivity).
  - (* FAll *)
    destruct (Nat.eqb x0 x) eqn:E.
    + apply Nat.eqb_eq in E; subst.
      f_equal. apply functional_extensionality_free_forallb.
    + simpl in H. f_equal.
Abort.
