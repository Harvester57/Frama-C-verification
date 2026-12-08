(* AcslInductive.v -- Stage 40 (AcslTyping_core).

   Well-formedness of ACSL inductive definitions: the polarity check of
   Logic_typing (src/kernel/services/ast_queries/logic_typing.ml,
   lines 4225-4589: invert_polarity, check_var_polarity,
   check_horn_clause_pred, check_horn_clause_main, check_horn_clause).

   We model one inductive predicate P over integers, defined by a list
   of cases, each universally quantified over one integer variable x.
   A case is a conclusion built from P-applications, implications whose
   premises are arbitrary predicates (that may mention P), and
   conditionals.

   The meaning of an inductive definition is the least predicate closed
   under its cases (ACSL manual 2.6.3).  It exists when the case
   operator is monotone; the checker must therefore only accept
   definitions in which P occurs positively in premises.

   - [check_def] (corrected checker: the condition of an if and both
     operands of a xor are positive AND negative positions, checked
     with polarity Both, as Piff already is) implies [monotone]
     ([check_def_monotone]), hence the least fixpoint [lfp] exists and
     is a fixpoint ([lfp_fixpoint]).
   - [check_def_upstream] keeps the incoming polarity on if-conditions
     and xor operands, and checks the condition of a conclusion-level if
     as a conclusion: NegativeWitnesses.v exhibits accepted definitions
     whose operator has no fixpoint at all (issue #241). *)

From Stdlib Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

(* Arguments of P: x + k or a constant. *)
Inductive arg : Type := AX (k : Z) | AK (z : Z).

Definition aeval (x : Z) (a : arg) : Z :=
  match a with AX k => x + k | AK z => z end.

(* Premises (arbitrary predicates). *)
Inductive hyp : Type :=
  | HP (a : arg)                  (* P(a) *)
  | HTrue
  | HFalse
  | HLe (a b : arg)               (* a <= b, no P *)
  | HAnd (h1 h2 : hyp)
  | HOr (h1 h2 : hyp)
  | HXor (h1 h2 : hyp)
  | HNot (h : hyp)
  | HImp (h1 h2 : hyp)
  | HIff (h1 h2 : hyp)
  | HIf (c h1 h2 : hyp).

(* Conclusions of a case (check_horn_clause_main). *)
Inductive concl : Type :=
  | CP (a : arg)                  (* P(a) *)
  | CImp (h : hyp) (c : concl)    (* h ==> c *)
  | CIf (cond : hyp) (c1 c2 : concl).  (* cond ? c1 : c2 *)

Definition pset := Z -> Prop.

Fixpoint hholds (S : pset) (x : Z) (h : hyp) : Prop :=
  match h with
  | HP a => S (aeval x a)
  | HTrue => True
  | HFalse => False
  | HLe a b => aeval x a <= aeval x b
  | HAnd h1 h2 => hholds S x h1 /\ hholds S x h2
  | HOr h1 h2 => hholds S x h1 \/ hholds S x h2
  | HXor h1 h2 => (hholds S x h1 /\ ~ hholds S x h2) \/ (~ hholds S x h1 /\ hholds S x h2)
  | HNot h => ~ hholds S x h
  | HImp h1 h2 => hholds S x h1 -> hholds S x h2
  | HIff h1 h2 => hholds S x h1 <-> hholds S x h2
  | HIf c h1 h2 => (hholds S x c -> hholds S x h1) /\ (~ hholds S x c -> hholds S x h2)
  end.

(* The values a case derives for P from the current approximation S. *)
Fixpoint derives (S : pset) (x : Z) (c : concl) (y : Z) : Prop :=
  match c with
  | CP a => y = aeval x a
  | CImp h c => hholds S x h /\ derives S x c y
  | CIf cond c1 c2 =>
      (hholds S x cond /\ derives S x c1 y) \/
      (~ hholds S x cond /\ derives S x c2 y)
  end.

(* One-step operator of a definition (list of cases). *)
Definition step (cases : list concl) (S : pset) : pset :=
  fun y => exists c x, In c cases /\ derives S x c y.

Definition monotone (F : pset -> pset) : Prop :=
  forall S S', (forall z, S z -> S' z) -> forall z, F S z -> F S' z.

(* ------------------------------------------------------------------ *)
(* Polarity checkers.                                                  *)
(* ------------------------------------------------------------------ *)

Inductive polarity : Type := Pos | Neg | Both.

Definition invert (p : polarity) : polarity :=
  match p with Pos => Neg | Neg => Pos | Both => Both end.

(* check_var_polarity with pos_use = {P}, neg_use = {}: P is only
   allowed at a positive occurrence. *)
Definition var_ok (p : polarity) : bool :=
  match p with Pos => true | _ => false end.

(* check_horn_clause_pred, verbatim polarity propagation. *)
Fixpoint check_hyp_upstream (p : polarity) (h : hyp) : bool :=
  match h with
  | HP _ => var_ok p
  | HTrue | HFalse | HLe _ _ => true
  | HAnd h1 h2 | HOr h1 h2 => check_hyp_upstream p h1 && check_hyp_upstream p h2
  | HXor h1 h2 => check_hyp_upstream p h1 && check_hyp_upstream p h2
  | HNot h => check_hyp_upstream (invert p) h
  | HImp h1 h2 => check_hyp_upstream (invert p) h1 && check_hyp_upstream p h2
  | HIff h1 h2 => check_hyp_upstream Both h1 && check_hyp_upstream Both h2
  | HIf c h1 h2 =>
      check_hyp_upstream p c && check_hyp_upstream p h1 && check_hyp_upstream p h2
  end.

(* check_horn_clause_main applied to the condition of a conclusion-level
   Pif: the condition must itself look like a conclusion. *)
Fixpoint check_main_hyp_upstream (h : hyp) : bool :=
  match h with
  | HP _ => true
  | HImp h1 h2 => check_hyp_upstream Pos h1 && check_main_hyp_upstream h2
  | HIf c h1 h2 =>
      check_main_hyp_upstream c && check_main_hyp_upstream h1 && check_main_hyp_upstream h2
  | _ => false
  end.

Fixpoint check_concl_upstream (c : concl) : bool :=
  match c with
  | CP _ => true
  | CImp h c => check_hyp_upstream Pos h && check_concl_upstream c
  | CIf cond c1 c2 =>
      check_main_hyp_upstream cond && check_concl_upstream c1 && check_concl_upstream c2
  end.

Definition check_def_upstream (cases : list concl) : bool :=
  forallb check_concl_upstream cases.

(* Corrected: if-conditions and xor operands are checked with Both. *)
Fixpoint check_hyp (p : polarity) (h : hyp) : bool :=
  match h with
  | HP _ => var_ok p
  | HTrue | HFalse | HLe _ _ => true
  | HAnd h1 h2 | HOr h1 h2 => check_hyp p h1 && check_hyp p h2
  | HXor h1 h2 => check_hyp Both h1 && check_hyp Both h2
  | HNot h => check_hyp (invert p) h
  | HImp h1 h2 => check_hyp (invert p) h1 && check_hyp p h2
  | HIff h1 h2 => check_hyp Both h1 && check_hyp Both h2
  | HIf c h1 h2 => check_hyp Both c && check_hyp p h1 && check_hyp p h2
  end.

Fixpoint check_concl (c : concl) : bool :=
  match c with
  | CP _ => true
  | CImp h c => check_hyp Pos h && check_concl c
  | CIf cond c1 c2 => check_hyp Both cond && check_concl c1 && check_concl c2
  end.

Definition check_def (cases : list concl) : bool := forallb check_concl cases.

(* ------------------------------------------------------------------ *)
(* Soundness of the corrected checker.                                 *)
(* ------------------------------------------------------------------ *)

Definition respects (p : polarity) (h : hyp) : Prop :=
  forall S S' x, (forall z, S z -> S' z) ->
    match p with
    | Pos => hholds S x h -> hholds S' x h
    | Neg => hholds S' x h -> hholds S x h
    | Both => hholds S x h <-> hholds S' x h
    end.

(* With polarity Both, P does not occur: the premise does not depend on
   the approximation at all. *)
Definition invariant (h : hyp) : Prop :=
  forall S S' x, hholds S x h <-> hholds S' x h.

Lemma check_both_invariant : forall h, check_hyp Both h = true -> invariant h.
Proof.
  induction h; simpl; intros H S S' x; simpl; try discriminate; try tauto;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
    end;
    repeat match goal with
    | IH : check_hyp Both ?g = true -> invariant ?g, H : check_hyp Both ?g = true |- _ =>
        let I := fresh "I" in pose proof (IH H S S' x) as I; clear IH
    end; tauto.
Qed.

Lemma check_hyp_respects : forall h p, check_hyp p h = true -> respects p h.
Proof.
  induction h; intros p H S S' x Hsub; simpl in H;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
    end;
    repeat match goal with
    | H : check_hyp Both ?g = true |- _ =>
        let I := fresh "I" in pose proof (check_both_invariant g H S S' x) as I; clear H
    end;
    repeat match goal with
    | IH : forall q, check_hyp q ?g = true -> respects q ?g, H : check_hyp ?q ?g = true |- _ =>
        let I := fresh "R" in pose proof (IH q H S S' x Hsub) as I; clear H
    end;
    destruct p; simpl in *; try discriminate; try tauto; apply Hsub; assumption.
Qed.

Lemma check_concl_monotone : forall c S S' x y,
  check_concl c = true -> (forall z, S z -> S' z) ->
  derives S x c y -> derives S' x c y.
Proof.
  induction c as [a | h c IHc | cond c1 IHc1 c2 IHc2];
    simpl; intros S S' x y H Hsub D.
  - exact D.
  - apply andb_prop in H as [Hh Hc]. destruct D as [Dh Dc]. split.
    + exact (check_hyp_respects h Pos Hh S S' x Hsub Dh).
    + exact (IHc S S' x y Hc Hsub Dc).
  - apply andb_prop in H as [H Hc2]. apply andb_prop in H as [Hcond Hc1].
    pose proof (check_both_invariant cond Hcond S S' x) as Inv.
    destruct D as [[Dh Dc] | [Dh Dc]].
    + left. split; [apply Inv; exact Dh | exact (IHc1 S S' x y Hc1 Hsub Dc)].
    + right. split; [rewrite <- Inv; exact Dh | exact (IHc2 S S' x y Hc2 Hsub Dc)].
Qed.

Theorem check_def_monotone : forall cases,
  check_def cases = true -> monotone (step cases).
Proof.
  intros cases H S S' Hsub z [c [x [Hin D]]].
  unfold check_def in H. rewrite forallb_forall in H.
  exists c, x. split; [exact Hin|].
  exact (check_concl_monotone c S S' x z (H c Hin) Hsub D).
Qed.

(* Least fixpoint (impredicative Knaster-Tarski, axiom-free). *)
Definition lfp (F : pset -> pset) : pset :=
  fun y => forall S, (forall z, F S z -> S z) -> S y.

Theorem lfp_fixpoint : forall F, monotone F ->
  forall y, lfp F y <-> F (lfp F) y.
Proof.
  intros F Hm.
  assert (Hpre : forall y, F (lfp F) y -> lfp F y).
  { intros y Hy S HS. apply HS.
    apply (Hm (lfp F) S); [|exact Hy].
    intros z Hz. apply Hz. exact HS. }
  intros y. split; [|apply Hpre].
  intros Hy. apply Hy. intros z Hz.
  apply (Hm (F (lfp F)) (lfp F)); [exact Hpre | exact Hz].
Qed.

Theorem lfp_least : forall F S, (forall z, F S z -> S z) ->
  forall y, lfp F y -> S y.
Proof. intros F S HS y Hy. exact (Hy S HS). Qed.

(* Final statement: every definition accepted by the corrected checker
   denotes a well-defined least predicate. *)
Theorem check_def_has_lfp : forall cases,
  check_def cases = true ->
  exists P : pset, (forall y, P y <-> step cases P y) /\
    (forall S, (forall z, step cases S z -> S z) -> forall y, P y -> S y).
Proof.
  intros cases H. exists (lfp (step cases)). split.
  - apply lfp_fixpoint. apply check_def_monotone. exact H.
  - apply lfp_least.
Qed.

(* The corrected checker never rejects a definition that upstream
   accepts for a reason other than an if-condition or a xor operand:
   on if/xor-free premises the two checkers coincide. *)
Fixpoint no_if_xor (h : hyp) : bool :=
  match h with
  | HXor _ _ | HIf _ _ _ => false
  | HAnd h1 h2 | HOr h1 h2 | HImp h1 h2 | HIff h1 h2 => no_if_xor h1 && no_if_xor h2
  | HNot h => no_if_xor h
  | _ => true
  end.

Theorem check_hyp_agrees : forall h p, no_if_xor h = true ->
  check_hyp p h = check_hyp_upstream p h.
Proof.
  induction h; intros p H; simpl in *; try reflexivity; try discriminate;
    repeat match goal with
    | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
    end;
    try (rewrite IHh1, IHh2 by assumption; reflexivity).
  rewrite IHh by assumption. reflexivity.
Qed.
