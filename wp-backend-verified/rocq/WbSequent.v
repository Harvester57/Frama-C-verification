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

Scheme term_ind_m := Induction for term Sort Prop
with aterm_ind_m := Induction for aterm Sort Prop.
Combined Scheme term_aterm_mutind from term_ind_m, aterm_ind_m.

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
    intros;
    match goal with |- _ = ?b => destruct b end;
    simpl in *; try discriminate;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
           end;
    repeat match goal with
           | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
           | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst
           end;
    f_equal; auto.
Qed.

Lemma term_eqb_eq : forall a b, term_eqb a b = true -> a = b.
Proof. exact (proj1 term_eqb_eq_mut). Qed.

Arguments term_eqb : simpl never.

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

(* ------------------------------------------------------------------ *)
(* Pointwise equality of models                                         *)
(* ------------------------------------------------------------------ *)

Definition meq (m1 m2 : model) : Prop :=
  (forall y, mv m1 y = mv m2 y) /\ mf m1 = mf m2 /\ mp m1 = mp m2 /\ ma m1 = ma m2.

Lemma teval_meq_mut : forall m1 m2, meq m1 m2 ->
  (forall t, teval m1 t = teval m2 t) /\
  (forall a z, aeval m1 a z = aeval m2 a z).
Proof.
  intros m1 m2 [Hv [Hf [Hp Ha]]].
  apply term_aterm_mutind; simpl; intros; rewrite ?Hv, ?Hf, ?Ha;
    repeat match goal with
           | H : forall z, aeval m1 _ z = aeval m2 _ z |- _ => rewrite H; clear H
           end;
    repeat match goal with
           | H : teval m1 ?t = teval m2 ?t |- _ => rewrite H; clear H
           end;
    reflexivity.
Qed.

Lemma forallb_ext_in : forall (A : Type) (f g : A -> bool) (l : list A),
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption).
  reflexivity.
Qed.

Lemma existsb_ext_in : forall (A : Type) (f g : A -> bool) (l : list A),
  (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
Proof.
  intros A f g l H. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption).
  reflexivity.
Qed.

Lemma meq_upd : forall m1 m2 x v, meq m1 m2 -> meq (upd m1 x v) (upd m2 x v).
Proof.
  intros m1 m2 x v [Hv [Hf [Hp Ha]]]. unfold meq, upd; simpl.
  repeat split; try assumption. intros y. destruct (Nat.eqb y x); auto.
Qed.

Lemma feval_meq : forall dom p m1 m2,
  meq m1 m2 -> feval dom m1 p = feval dom m2 p.
Proof.
  intros dom p. induction p; intros m1 m2 H; simpl; try reflexivity;
    pose proof (proj1 (teval_meq_mut m1 m2 H)) as Ht;
    try (rewrite !Ht; reflexivity);
    try (rewrite (IHp m1 m2 H); reflexivity);
    try (rewrite (IHp1 m1 m2 H), (IHp2 m1 m2 H); reflexivity);
    try (rewrite (IHp1 m1 m2 H), (IHp2 m1 m2 H), (IHp3 m1 m2 H); reflexivity).
  - destruct H as [_ [_ [Hp _]]]. rewrite Hp, Ht. reflexivity.
  - apply forallb_ext_in. intros v _. apply IHp. apply meq_upd. assumption.
  - apply existsb_ext_in. intros v _. apply IHp. apply meq_upd. assumption.
Qed.

Lemma meq_upd_upd_same : forall m x v w, meq (upd (upd m x v) x w) (upd m x w).
Proof.
  intros. unfold meq, upd; simpl. repeat split. intros y.
  destruct (Nat.eqb y x); reflexivity.
Qed.

Lemma meq_upd_swap : forall m x y v w, x <> y ->
  meq (upd (upd m x v) y w) (upd (upd m y w) x v).
Proof.
  intros. unfold meq, upd; simpl. repeat split. intros z.
  destruct (Nat.eqb z y) eqn:E1; destruct (Nat.eqb z x) eqn:E2; try reflexivity.
  apply Nat.eqb_eq in E1. apply Nat.eqb_eq in E2. subst. contradiction.
Qed.

Lemma teval_upd_mut : forall m x v,
  (forall t, tfree x t = false -> teval (upd m x v) t = teval m t) /\
  (forall a, afree x a = false -> forall z, aeval (upd m x v) a z = aeval m a z).
Proof.
  intros m x v.
  apply term_aterm_mutind; simpl; intros;
    repeat match goal with
           | H : _ || _ = false |- _ => apply orb_false_iff in H; destruct H
           end;
    repeat match goal with
           | IH : ?P = false -> _, H : ?P = false |- _ => specialize (IH H)
           end;
    repeat match goal with
           | H : forall z, aeval (upd m x v) ?a z = aeval m ?a z |- _ => rewrite H; clear H
           | H : teval (upd m x v) ?t = teval m ?t |- _ => rewrite H; clear H
           end;
    try reflexivity.
  rewrite Nat.eqb_sym in H. rewrite H. reflexivity.
Qed.

Lemma teval_upd : forall m x v t,
  tfree x t = false -> teval (upd m x v) t = teval m t.
Proof. intros. apply (proj1 (teval_upd_mut m x v)); assumption. Qed.

Lemma feval_upd : forall dom p m x v,
  ffree x p = false -> feval dom (upd m x v) p = feval dom m p.
Proof.
  intros dom p. induction p; intros m x0 v H; simpl in *;
    repeat match goal with
           | H : _ || _ = false |- _ => apply orb_false_iff in H; destruct H
           end;
    try (rewrite ?teval_upd by assumption; reflexivity);
    try (rewrite ?IHp, ?IHp1, ?IHp2, ?IHp3 by assumption; reflexivity).
  - apply forallb_ext_in. intros w _.
    destruct (Nat.eqb x0 x) eqn:E.
    + apply Nat.eqb_eq in E. subst. apply feval_meq. apply meq_upd_upd_same.
    + apply Nat.eqb_neq in E. simpl in H.
      rewrite (feval_meq dom p _ _ (meq_upd_swap m x0 x v w E)). apply IHp. assumption.
  - apply existsb_ext_in. intros w _.
    destruct (Nat.eqb x0 x) eqn:E.
    + apply Nat.eqb_eq in E. subst. apply feval_meq. apply meq_upd_upd_same.
    + apply Nat.eqb_neq in E. simpl in H.
      rewrite (feval_meq dom p _ _ (meq_upd_swap m x0 x v w E)). apply IHp. assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Substitution of a term by a term (Conditions.subst / Lang.p_subst)   *)
(* ------------------------------------------------------------------ *)

Fixpoint tsubst (s t u : term) : term :=
  if term_eqb u s then t else
  match u with
  | TVar _ | TCst _ => u
  | TAdd a b => TAdd (tsubst s t a) (tsubst s t b)
  | TSub a b => TSub (tsubst s t a) (tsubst s t b)
  | TMul a b => TMul (tsubst s t a) (tsubst s t b)
  | TQuot a b => TQuot (tsubst s t a) (tsubst s t b)
  | TRem a b => TRem (tsubst s t a) (tsubst s t b)
  | TFun f a => TFun f (tsubst s t a)
  | TLand a b => TLand (tsubst s t a) (tsubst s t b)
  | TLsl a b => TLsl (tsubst s t a) (tsubst s t b)
  | TLsr a b => TLsr (tsubst s t a) (tsubst s t b)
  | TGet a i => TGet (asubst s t a) (tsubst s t i)
  end
with asubst (s t : term) (a : aterm) : aterm :=
  match a with
  | AVar n => AVar n
  | ASet a i v => ASet (asubst s t a) (tsubst s t i) (tsubst s t v)
  end.

Lemma tsubst_eval_mut : forall m s t, teval m s = teval m t ->
  (forall u, teval m (tsubst s t u) = teval m u) /\
  (forall a z, aeval m (asubst s t a) z = aeval m a z).
Proof.
  intros m s t Hst.
  apply term_aterm_mutind; intros; simpl;
    try (destruct (term_eqb _ s) eqn:E;
         [apply term_eqb_eq in E; subst; symmetry; exact Hst | simpl]);
    repeat match goal with
           | H : forall z, aeval m (asubst s t ?a) z = aeval m ?a z |- _ => rewrite H; clear H
           | H : teval m (tsubst s t ?u) = teval m ?u |- _ => rewrite H; clear H
           end;
    reflexivity.
Qed.

Lemma tsubst_eval : forall m s t u,
  teval m s = teval m t -> teval m (tsubst s t u) = teval m u.
Proof. intros. apply (proj1 (tsubst_eval_mut m s t H)). Qed.

Fixpoint fsubst (s t : term) (p : form) : form :=
  match p with
  | FTrue | FFalse => p
  | FEq a b => FEq (tsubst s t a) (tsubst s t b)
  | FLe a b => FLe (tsubst s t a) (tsubst s t b)
  | FLt a b => FLt (tsubst s t a) (tsubst s t b)
  | FPred q a => FPred q (tsubst s t a)
  | FBit a k => FBit (tsubst s t a) k
  | FNot p => FNot (fsubst s t p)
  | FAnd p q => FAnd (fsubst s t p) (fsubst s t q)
  | FOr p q => FOr (fsubst s t p) (fsubst s t q)
  | FImp p q => FImp (fsubst s t p) (fsubst s t q)
  | FIf c p q => FIf (fsubst s t c) (fsubst s t p) (fsubst s t q)
  | FAll x q => if tfree x s || tfree x t then p else FAll x (fsubst s t q)
  | FEx x q => if tfree x s || tfree x t then p else FEx x (fsubst s t q)
  end.

Lemma fsubst_eval : forall dom p m s t,
  teval m s = teval m t -> feval dom m (fsubst s t p) = feval dom m p.
Proof.
  intros dom p. induction p; intros m s t H; simpl;
    try (rewrite ?(tsubst_eval m s t _ H); reflexivity);
    try (rewrite ?IHp, ?IHp1, ?IHp2, ?IHp3 by assumption; reflexivity).
  - destruct (tfree x s || tfree x t) eqn:E; [reflexivity|]. simpl.
    apply orb_false_iff in E. destruct E as [E1 E2].
    apply forallb_ext_in. intros v _. apply IHp.
    rewrite !teval_upd by assumption. assumption.
  - destruct (tfree x s || tfree x t) eqn:E; [reflexivity|]. simpl.
    apply orb_false_iff in E. destruct E as [E1 E2].
    apply existsb_ext_in. intros v _. apply IHp.
    rewrite !teval_upd by assumption. assumption.
Qed.

Fixpoint ssubst_step (s t : term) (x : step) : step :=
  match x with
  | SHave p => SHave (fsubst s t p)
  | SBranch c a b => SBranch (fsubst s t c) (ssubst_seq s t a) (ssubst_seq s t b)
  | SEither cs => SEither (ssubst_cases s t cs)
  end
with ssubst_seq (s t : term) (q : seq) : seq :=
  match q with
  | SNil => SNil
  | SCons x r => SCons (ssubst_step s t x) (ssubst_seq s t r)
  end
with ssubst_cases (s t : term) (cs : cases) : cases :=
  match cs with
  | CNil => CNil
  | CCons q r => CCons (ssubst_seq s t q) (ssubst_cases s t r)
  end.

Scheme step_mut := Induction for step Sort Prop
with seq_mut := Induction for seq Sort Prop
with cases_mut := Induction for cases Sort Prop.
Combined Scheme sqc_mutind from step_mut, seq_mut, cases_mut.

Lemma ssubst_eval_mut : forall dom m s t, teval m s = teval m t ->
  (forall x, step_eval dom m (ssubst_step s t x) = step_eval dom m x) /\
  (forall q, seq_eval dom m (ssubst_seq s t q) = seq_eval dom m q) /\
  (forall cs, cases_eval dom m (ssubst_cases s t cs) = cases_eval dom m cs).
Proof.
  intros dom m s t H. apply sqc_mutind; intros; simpl;
    rewrite ?(fsubst_eval dom _ m s t H);
    repeat match goal with
           | Hx : step_eval dom m (ssubst_step s t _) = _ |- _ => rewrite Hx; clear Hx
           | Hx : seq_eval dom m (ssubst_seq s t _) = _ |- _ => rewrite Hx; clear Hx
           | Hx : cases_eval dom m (ssubst_cases s t _) = _ |- _ => rewrite Hx; clear Hx
           end;
    reflexivity.
Qed.

Lemma ssubst_seq_eval : forall dom m s t q,
  teval m s = teval m t -> seq_eval dom m (ssubst_seq s t q) = seq_eval dom m q.
Proof. intros. apply (proj1 (proj2 (ssubst_eval_mut dom m s t H))). Qed.

(* Tactical.rewrite: substitution in the whole sequent. *)
Definition sequent_subst (s t : term) (sq : sequent) : sequent :=
  (ssubst_seq s t (fst sq), fsubst s t (snd sq)).

Lemma sequent_subst_refutes : forall dom m s t sq,
  teval m s = teval m t ->
  refutes dom m (sequent_subst s t sq) = refutes dom m sq.
Proof.
  intros dom m s t [hs g] H. unfold refutes, sequent_subst; simpl.
  rewrite ssubst_seq_eval, fsubst_eval by assumption. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Global pre-order numbering of steps (Conditions.index_step)          *)
(* ------------------------------------------------------------------ *)

Fixpoint ssize (x : step) : nat :=
  match x with
  | SHave _ => 1
  | SBranch _ a b => S (qsize a + qsize b)
  | SEither cs => S (csize cs)
  end
with qsize (q : seq) : nat :=
  match q with
  | SNil => 0
  | SCons x r => ssize x + qsize r
  end
with csize (cs : cases) : nat :=
  match cs with
  | CNil => 0
  | CCons q r => qsize q + csize r
  end.

(* Conditions.step_at: the step of global index k, possibly nested. *)
Fixpoint s_at (x : step) (k : nat) : option step :=
  match k with
  | O => Some x
  | S k' =>
      match x with
      | SHave _ => None
      | SBranch _ a b => if Nat.ltb k' (qsize a) then q_at a k' else q_at b (k' - qsize a)
      | SEither cs => c_at cs k'
      end
  end
with q_at (q : seq) (k : nat) : option step :=
  match q with
  | SNil => None
  | SCons x r => if Nat.ltb k (ssize x) then s_at x k else q_at r (k - ssize x)
  end
with c_at (cs : cases) (k : nat) : option step :=
  match cs with
  | CNil => None
  | CCons q r => if Nat.ltb k (qsize q) then q_at q k else c_at r (k - qsize q)
  end.

(* The step of global index k only when it is a top-level step. *)
Fixpoint q_top (q : seq) (k : nat) : option step :=
  match q with
  | SNil => None
  | SCons x r =>
      if Nat.eqb k 0 then Some x
      else if Nat.ltb k (ssize x) then None
      else q_top r (k - ssize x)
  end.

Lemma q_top_eval : forall dom m q k x,
  q_top q k = Some x -> seq_eval dom m q = true -> step_eval dom m x = true.
Proof.
  intros dom m q. induction q as [|y r IH]; intros k x Ht He; simpl in *; [discriminate|].
  apply andb_prop in He. destruct He as [Hy Hr].
  destruct (Nat.eqb k 0); [injection Ht; intros; subst; assumption|].
  destruct (Nat.ltb k (ssize y)); [discriminate|]. eapply IH; eassumption.
Qed.

Lemma ssize_pos : forall x, (1 <= ssize x)%nat.
Proof. destruct x; simpl; lia. Qed.

Lemma q_top_at : forall q k x, q_top q k = Some x -> q_at q k = Some x.
Proof.
  intros q. induction q as [|y r IH]; intros k x Ht; simpl in *; [discriminate|].
  destruct (Nat.eqb k 0) eqn:E.
  - apply Nat.eqb_eq in E. subst. pose proof (ssize_pos y).
    destruct (Nat.ltb 0 (ssize y)) eqn:F; [|apply Nat.ltb_ge in F; lia].
    injection Ht; intros; subst. destruct x; reflexivity.
  - destruct (Nat.ltb k (ssize y)); [discriminate|]. apply IH. assumption.
Qed.

(* Replacement of the step of global index k (Conditions.replace). *)
Fixpoint s_rep (x : step) (k : nat) (n : step) : step :=
  match k with
  | O => n
  | S k' =>
      match x with
      | SHave _ => x
      | SBranch c a b =>
          if Nat.ltb k' (qsize a) then SBranch c (q_rep a k' n) b
          else SBranch c a (q_rep b (k' - qsize a) n)
      | SEither cs => SEither (c_rep cs k' n)
      end
  end
with q_rep (q : seq) (k : nat) (n : step) : seq :=
  match q with
  | SNil => SNil
  | SCons x r =>
      if Nat.ltb k (ssize x) then SCons (s_rep x k n) r
      else SCons x (q_rep r (k - ssize x) n)
  end
with c_rep (cs : cases) (k : nat) (n : step) : cases :=
  match cs with
  | CNil => CNil
  | CCons q r =>
      if Nat.ltb k (qsize q) then CCons (q_rep q k n) r
      else CCons q (c_rep r (k - qsize q) n)
  end.

(* Insertion before the step of global index k (Conditions.insert);
   past the end, the step is appended. *)
Fixpoint s_ins (x : step) (k : nat) (n : step) : step :=
  match k with
  | O => x
  | S k' =>
      match x with
      | SHave _ => x
      | SBranch c a b =>
          if Nat.ltb k' (qsize a) then SBranch c (q_ins a k' n) b
          else SBranch c a (q_ins b (k' - qsize a) n)
      | SEither cs => SEither (c_ins cs k' n)
      end
  end
with q_ins (q : seq) (k : nat) (n : step) : seq :=
  match q with
  | SNil => SCons n SNil
  | SCons x r =>
      if Nat.eqb k 0 then SCons n q
      else if Nat.ltb k (ssize x) then SCons (s_ins x k n) r
      else SCons x (q_ins r (k - ssize x) n)
  end
with c_ins (cs : cases) (k : nat) (n : step) : cases :=
  match cs with
  | CNil => CNil
  | CCons q r =>
      if Nat.ltb k (qsize q) then CCons (q_ins q k n) r
      else CCons q (c_ins r (k - qsize q) n)
  end.

(* Replacing a step by a step that holds whenever it holds weakens the
   hypotheses, at any depth: an inactive branch is not evaluated. *)
Lemma rep_weaken_mut : forall dom m n,
  (forall x k, (forall y, s_at x k = Some y -> step_eval dom m y = true ->
                          step_eval dom m n = true) ->
     step_eval dom m x = true -> step_eval dom m (s_rep x k n) = true) /\
  (forall q k, (forall y, q_at q k = Some y -> step_eval dom m y = true ->
                          step_eval dom m n = true) ->
     seq_eval dom m q = true -> seq_eval dom m (q_rep q k n) = true) /\
  (forall cs k, (forall y, c_at cs k = Some y -> step_eval dom m y = true ->
                           step_eval dom m n = true) ->
     cases_eval dom m cs = true -> cases_eval dom m (c_rep cs k n) = true).
Proof.
  intros dom m n. apply sqc_mutind.
  - intros p k Hk He. destruct k; simpl in *; [apply (Hk _ eq_refl He)|exact He].
  - intros c a IHa b IHb k Hk He. destruct k; simpl in *; [apply (Hk _ eq_refl He)|].
    destruct (Nat.ltb k (qsize a)); simpl;
      destruct (feval dom m c); auto.
  - intros cs IH k Hk He. destruct k; simpl in *; [apply (Hk _ eq_refl He)|].
    apply IH; assumption.
  - intros k _ He. exact He.
  - intros x IHx r IHr k Hk He. simpl in *. apply andb_prop in He. destruct He as [Hx Hr].
    destruct (Nat.ltb k (ssize x)); simpl; apply andb_true_intro; split; auto.
  - intros k _ He. exact He.
  - intros q IHq r IHr k Hk He. simpl in *.
    destruct (Nat.ltb k (qsize q)); simpl; apply orb_true_iff in He;
      apply orb_true_iff; destruct He; auto.
Qed.

Lemma q_rep_weaken : forall dom m q k n,
  (forall y, q_at q k = Some y -> step_eval dom m y = true -> step_eval dom m n = true) ->
  seq_eval dom m q = true -> seq_eval dom m (q_rep q k n) = true.
Proof. intros dom m q k n. apply (proj1 (proj2 (rep_weaken_mut dom m n))). Qed.

Lemma ins_weaken_mut : forall dom m n, step_eval dom m n = true ->
  (forall x k, step_eval dom m x = true -> step_eval dom m (s_ins x k n) = true) /\
  (forall q k, seq_eval dom m q = true -> seq_eval dom m (q_ins q k n) = true) /\
  (forall cs k, cases_eval dom m cs = true -> cases_eval dom m (c_ins cs k n) = true).
Proof.
  intros dom m n Hn. apply sqc_mutind.
  - intros p k He. destruct k; exact He.
  - intros c a IHa b IHb k He. destruct k; simpl in *; [exact He|].
    destruct (Nat.ltb k (qsize a)); simpl; destruct (feval dom m c); auto.
  - intros cs IH k He. destruct k; simpl in *; [exact He|]. apply IH. assumption.
  - intros k _. simpl. rewrite Hn. reflexivity.
  - intros x IHx r IHr k He. simpl in *. apply andb_prop in He. destruct He as [Hx Hr].
    destruct (Nat.eqb k 0); simpl; [rewrite Hn, Hx, Hr; reflexivity|].
    destruct (Nat.ltb k (ssize x)); simpl; apply andb_true_intro; split; auto.
  - intros k He. exact He.
  - intros q IHq r IHr k He. simpl in *.
    destruct (Nat.ltb k (qsize q)); simpl; apply orb_true_iff in He;
      apply orb_true_iff; destruct He; auto.
Qed.

Lemma q_ins_weaken : forall dom m q k n,
  step_eval dom m n = true -> seq_eval dom m q = true ->
  seq_eval dom m (q_ins q k n) = true.
Proof. intros dom m q k n Hn. apply (proj1 (proj2 (ins_weaken_mut dom m n Hn))). Qed.

(* Sequences built from lists. *)
Fixpoint seq_of_list (l : list step) : seq :=
  match l with [] => SNil | x :: r => SCons x (seq_of_list r) end.
