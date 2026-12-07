(** * QedCore: Deep-Embedded Qed Term Algebra and Verified Core Simplifier

    Formalizes the core term language, mathematical semantics, and
    simplifier rewrite rules of Frama-C 34.0~beta Qed ([qed/term.ml]).
    Includes both verified fixed operations and faithful [_upstream] models
    for confirmed soundness defects in [consequence], [eq_symb]/[neq_symb]
    on [Aset]/[Acst], and [lc_alpha]/[rebuild] substitution into [Acst]. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Finite-Support Array Semantics *)

Fixpoint arr_assoc (u : list (Z * Z)) (k def : Z) : Z :=
  match u with [] => def | (k', v') :: tl => if Z.eqb k k' then v' else arr_assoc tl k def end.
Definition arr_lookup (a : Z * list (Z * Z)) (k : Z) : Z := arr_assoc (snd a) k (fst a).
Definition arr_eqb (a1 a2 : Z * list (Z * Z)) : bool :=
  Z.eqb (fst a1) (fst a2) &&
  forallb (fun kv => Z.eqb (arr_lookup a1 (fst kv)) (arr_lookup a2 (fst kv))) (snd a1 ++ snd a2).

Lemma arr_assoc_not_in : forall u k def,
  ~ In k (map fst u) -> arr_assoc u k def = def.
Proof.
  induction u as [| [k' v'] tl IH]; intros k def Hnin; simpl in *; [reflexivity |].
  destruct (Z.eqb_spec k k') as [Heq | Hneq].
  - exfalso. apply Hnin. left. symmetry. exact Heq.
  - apply IH. intro Hin. apply Hnin. right. exact Hin.
Qed.

Definition list_max_Z (l : list Z) : Z := fold_right Z.max 0 l.

Lemma list_max_Z_ge : forall l x, In x l -> x <= list_max_Z l.
Proof.
  induction l as [| h tl IH]; intros x Hin; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin]; [subst; lia | specialize (IH x Hin); lia].
Qed.

Lemma exists_fresh_Z : forall l, exists k : Z, ~ In k l.
Proof.
  intro l. exists (list_max_Z l + 1).
  intro Hin. pose proof (list_max_Z_ge l _ Hin). lia.
Qed.

Lemma arr_eqb_spec : forall a1 a2,
  arr_eqb a1 a2 = true <-> (forall k : Z, arr_lookup a1 k = arr_lookup a2 k).
Proof.
  intros [d1 u1] [d2 u2]. unfold arr_eqb, arr_lookup. simpl. split.
  - intro H. apply andb_true_iff in H as [Hd Hall].
    apply Z.eqb_eq in Hd. subst d2. rewrite forallb_forall in Hall. intro k.
    destruct (in_dec Z.eq_dec k (map fst (u1 ++ u2))) as [Hin | Hnin].
    + apply in_map_iff in Hin as [[k' v'] [Hk Hin]]. simpl in Hk. subst k'.
      specialize (Hall (k, v') Hin). simpl in Hall. apply Z.eqb_eq in Hall. exact Hall.
    + rewrite map_app in Hnin.
      rewrite (arr_assoc_not_in u1 k d1); [| intro Hc; apply Hnin; apply in_or_app; left; exact Hc].
      rewrite (arr_assoc_not_in u2 k d1); [reflexivity | intro Hc; apply Hnin; apply in_or_app; right; exact Hc].
  - intro Hext. apply andb_true_iff. split.
    + apply Z.eqb_eq.
      destruct (exists_fresh_Z (map fst u1 ++ map fst u2)) as [kf Hkf].
      specialize (Hext kf).
      rewrite (arr_assoc_not_in u1 kf d1) in Hext; [| intro Hc; apply Hkf; apply in_or_app; left; exact Hc].
      rewrite (arr_assoc_not_in u2 kf d2) in Hext; [exact Hext | intro Hc; apply Hkf; apply in_or_app; right; exact Hc].
    + apply forallb_forall. intros [k v] _. simpl. apply Z.eqb_eq. apply Hext.
Qed.

(** ** 2. Deep-Embedded Qed Term Algebra *)

Inductive qint : Type :=
| QIKint : Z -> qint | QIVar : Z -> qint
| QIAdd : qint -> qint -> qint | QISub : qint -> qint -> qint
| QIMul : qint -> qint -> qint | QITimes : Z -> qint -> qint
| QIDiv : qint -> qint -> qint | QIMod : qint -> qint -> qint
| QIIf : qbool -> qint -> qint -> qint | QIAget : qarr -> qint -> qint
with qarr : Type :=
| QAVar : Z -> qarr | QAAcst : qint -> qarr | QAAset : qarr -> qint -> qint -> qarr
with qbool : Type :=
| QBTrue : qbool | QBFalse : qbool | QBVar : Z -> qbool
| QBNot : qbool -> qbool | QBAnd : qbool -> qbool -> qbool
| QBOr : qbool -> qbool -> qbool | QBImply : qbool -> qbool -> qbool
| QBIf : qbool -> qbool -> qbool -> qbool
| QBEq : qint -> qint -> qbool | QBNeq : qint -> qint -> qbool
| QBLt : qint -> qint -> qbool | QBLeq : qint -> qint -> qbool
| QBAeq : qarr -> qarr -> qbool.

Scheme qint_mut_ind := Induction for qint Sort Prop
  with qarr_mut_ind := Induction for qarr Sort Prop
  with qbool_mut_ind := Induction for qbool Sort Prop.
Combined Scheme qterm_mut_ind from qint_mut_ind, qarr_mut_ind, qbool_mut_ind.

(** ** 3. Structural Equality *)

Fixpoint qint_eqb (a b : qint) : bool :=
  match a, b with
  | QIKint x, QIKint y | QIVar x, QIVar y => Z.eqb x y
  | QIAdd a1 a2, QIAdd b1 b2 | QISub a1 a2, QISub b1 b2
  | QIMul a1 a2, QIMul b1 b2 | QIDiv a1 a2, QIDiv b1 b2
  | QIMod a1 a2, QIMod b1 b2 => qint_eqb a1 b1 && qint_eqb a2 b2
  | QITimes k1 a1, QITimes k2 b1 => Z.eqb k1 k2 && qint_eqb a1 b1
  | QIIf c1 a1 a2, QIIf c2 b1 b2 => qbool_eqb c1 c2 && qint_eqb a1 b1 && qint_eqb a2 b2
  | QIAget m1 k1, QIAget m2 k2 => qarr_eqb m1 m2 && qint_eqb k1 k2
  | _, _ => false
  end
with qarr_eqb (m1 m2 : qarr) : bool :=
  match m1, m2 with
  | QAVar x, QAVar y => Z.eqb x y
  | QAAcst v1, QAAcst v2 => qint_eqb v1 v2
  | QAAset a1 k1 v1, QAAset a2 k2 v2 => qarr_eqb a1 a2 && qint_eqb k1 k2 && qint_eqb v1 v2
  | _, _ => false
  end
with qbool_eqb (p q : qbool) : bool :=
  match p, q with
  | QBTrue, QBTrue | QBFalse, QBFalse => true
  | QBVar x, QBVar y => Z.eqb x y
  | QBNot a, QBNot b => qbool_eqb a b
  | QBAnd a1 a2, QBAnd b1 b2 | QBOr a1 a2, QBOr b1 b2
  | QBImply a1 a2, QBImply b1 b2 => qbool_eqb a1 b1 && qbool_eqb a2 b2
  | QBIf c1 a1 a2, QBIf c2 b1 b2 => qbool_eqb c1 c2 && qbool_eqb a1 b1 && qbool_eqb a2 b2
  | QBEq a1 a2, QBEq b1 b2 | QBNeq a1 a2, QBNeq b1 b2
  | QBLt a1 a2, QBLt b1 b2 | QBLeq a1 a2, QBLeq b1 b2 => qint_eqb a1 b1 && qint_eqb a2 b2
  | QBAeq m1 m2, QBAeq n1 n2 => qarr_eqb m1 n1 && qarr_eqb m2 n2
  | _, _ => false
  end.

Lemma qterm_eqb_sound :
  (forall a b, qint_eqb a b = true -> a = b) /\
  (forall m1 m2, qarr_eqb m1 m2 = true -> m1 = m2) /\
  (forall p q, qbool_eqb p q = true -> p = q).
Proof.
  apply qterm_mut_ind; intros;
  match goal with
  | [ H : qint_eqb _ ?y = true |- _ ] => destruct y; try discriminate
  | [ H : qarr_eqb _ ?y = true |- _ ] => destruct y; try discriminate
  | [ H : qbool_eqb _ ?y = true |- _ ] => destruct y; try discriminate
  end; simpl in *;
  repeat match goal with
  | [ H : _ && _ = true |- _ ] => apply andb_true_iff in H as [? ?]
  | [ H : Z.eqb _ _ = true |- _ ] => apply Z.eqb_eq in H
  | [ IH : forall _, _ = true -> _ = _, H : _ = true |- _ ] => specialize (IH _ H)
  end; subst; reflexivity.
Qed.

Lemma qint_eqb_eq : forall a b, qint_eqb a b = true -> a = b.
Proof. exact (proj1 qterm_eqb_sound). Qed.
Lemma qarr_eqb_eq : forall m1 m2, qarr_eqb m1 m2 = true -> m1 = m2.
Proof. exact (proj1 (proj2 qterm_eqb_sound)). Qed.
Lemma qbool_eqb_eq : forall p q, qbool_eqb p q = true -> p = q.
Proof. exact (proj2 (proj2 qterm_eqb_sound)). Qed.

(** ** 4. Exact Mathematical Semantics *)

Record qenv : Type := mkQEnv {
  env_int : Z -> Z; env_bool : Z -> bool; env_arr : Z -> (Z * list (Z * Z))
}.

Fixpoint eval_qint (env : qenv) (t : qint) : Z :=
  match t with
  | QIKint z => z | QIVar x => env_int env x
  | QIAdd a b => eval_qint env a + eval_qint env b
  | QISub a b => eval_qint env a - eval_qint env b
  | QIMul a b => eval_qint env a * eval_qint env b
  | QITimes k a => k * eval_qint env a
  | QIDiv a b => Z.quot (eval_qint env a) (eval_qint env b)
  | QIMod a b => Z.rem (eval_qint env a) (eval_qint env b)
  | QIIf c a b => if eval_qbool env c then eval_qint env a else eval_qint env b
  | QIAget m k => arr_lookup (eval_qarr_raw env m) (eval_qint env k)
  end
with eval_qarr_raw (env : qenv) (m : qarr) : Z * list (Z * Z) :=
  match m with
  | QAVar x => env_arr env x
  | QAAcst v => (eval_qint env v, [])
  | QAAset m' k v => let r := eval_qarr_raw env m' in (fst r, (eval_qint env k, eval_qint env v) :: snd r)
  end
with eval_qbool (env : qenv) (p : qbool) : bool :=
  match p with
  | QBTrue => true | QBFalse => false | QBVar x => env_bool env x
  | QBNot a => negb (eval_qbool env a)
  | QBAnd a b => andb (eval_qbool env a) (eval_qbool env b)
  | QBOr a b => orb (eval_qbool env a) (eval_qbool env b)
  | QBImply a b => implb (eval_qbool env a) (eval_qbool env b)
  | QBIf c a b => if eval_qbool env c then eval_qbool env a else eval_qbool env b
  | QBEq a b => Z.eqb (eval_qint env a) (eval_qint env b)
  | QBNeq a b => negb (Z.eqb (eval_qint env a) (eval_qint env b))
  | QBLt a b => Z.ltb (eval_qint env a) (eval_qint env b)
  | QBLeq a b => Z.leb (eval_qint env a) (eval_qint env b)
  | QBAeq m1 m2 => arr_eqb (eval_qarr_raw env m1) (eval_qarr_raw env m2)
  end.

Definition eval_qarr (env : qenv) (m : qarr) : Z -> Z :=
  arr_lookup (eval_qarr_raw env m).

Lemma eval_qbool_baeq_iff : forall env m1 m2,
  eval_qbool env (QBAeq m1 m2) = true <->
  (forall i : Z, eval_qarr env m1 i = eval_qarr env m2 i).
Proof. intros env m1 m2. simpl. apply arr_eqb_spec. Qed.

(** ** 5. Verified Boolean Simplifiers *)

Definition qed_not (p : qbool) : qbool :=
  match p with
  | QBTrue => QBFalse | QBFalse => QBTrue | QBNot a => a
  | QBEq a b => QBNeq a b | QBNeq a b => QBEq a b
  | QBLt a b => QBLeq b a | QBLeq a b => QBLt b a | _ => QBNot p
  end.

Theorem qed_not_sound : forall env p,
  eval_qbool env (qed_not p) = eval_qbool env (QBNot p).
Proof.
  intros env p. destruct p; simpl; try reflexivity; try (rewrite negb_involutive; reflexivity).
  - destruct (Z.ltb_spec (eval_qint env q) (eval_qint env q0));
    destruct (Z.leb_spec (eval_qint env q0) (eval_qint env q)); simpl; try reflexivity; lia.
  - destruct (Z.leb_spec (eval_qint env q) (eval_qint env q0));
    destruct (Z.ltb_spec (eval_qint env q0) (eval_qint env q)); simpl; try reflexivity; lia.
Qed.

Definition qed_and_pair (a b : qbool) : qbool :=
  if qbool_eqb a b then a else if qbool_eqb a (qed_not b) then QBFalse else QBAnd a b.

Lemma qed_and_pair_sound : forall env a b,
  eval_qbool env (qed_and_pair a b) = eval_qbool env (QBAnd a b).
Proof.
  intros env a b. unfold qed_and_pair.
  destruct (qbool_eqb a b) eqn:E1.
  - apply qbool_eqb_eq in E1. subst. simpl. destruct (eval_qbool env b); reflexivity.
  - destruct (qbool_eqb a (qed_not b)) eqn:E2; [| reflexivity].
    apply qbool_eqb_eq in E2. subst. simpl. rewrite qed_not_sound. simpl.
    destruct (eval_qbool env b); reflexivity.
Qed.

Definition qed_and (p q : qbool) : qbool :=
  match p, q with
  | QBFalse, _ | _, QBFalse => QBFalse | QBTrue, b => b | a, QBTrue => a | a, b => qed_and_pair a b
  end.

Theorem qed_and_sound : forall env p q,
  eval_qbool env (qed_and p q) = eval_qbool env (QBAnd p q).
Proof.
  intros env p q. destruct p; destruct q; unfold qed_and;
  try apply qed_and_pair_sound; simpl;
  rewrite ?andb_true_r, ?andb_false_r; reflexivity.
Qed.

Definition qed_or_pair (a b : qbool) : qbool :=
  if qbool_eqb a b then a else if qbool_eqb a (qed_not b) then QBTrue else QBOr a b.

Lemma qed_or_pair_sound : forall env a b,
  eval_qbool env (qed_or_pair a b) = eval_qbool env (QBOr a b).
Proof.
  intros env a b. unfold qed_or_pair.
  destruct (qbool_eqb a b) eqn:E1.
  - apply qbool_eqb_eq in E1. subst. simpl. destruct (eval_qbool env b); reflexivity.
  - destruct (qbool_eqb a (qed_not b)) eqn:E2; [| reflexivity].
    apply qbool_eqb_eq in E2. subst. simpl. rewrite qed_not_sound. simpl.
    destruct (eval_qbool env b); reflexivity.
Qed.

Definition qed_or (p q : qbool) : qbool :=
  match p, q with
  | QBTrue, _ | _, QBTrue => QBTrue | QBFalse, b => b | a, QBFalse => a | a, b => qed_or_pair a b
  end.

Theorem qed_or_sound : forall env p q,
  eval_qbool env (qed_or p q) = eval_qbool env (QBOr p q).
Proof.
  intros env p q. destruct p; destruct q; unfold qed_or;
  try apply qed_or_pair_sound; simpl;
  rewrite ?orb_true_r, ?orb_false_r; reflexivity.
Qed.

Definition qed_imply_pair (a b : qbool) : qbool :=
  if qbool_eqb a b then QBTrue else if qbool_eqb a (qed_not b) then b else QBImply a b.

Lemma qed_imply_pair_sound : forall env a b,
  eval_qbool env (qed_imply_pair a b) = eval_qbool env (QBImply a b).
Proof.
  intros env a b. unfold qed_imply_pair.
  destruct (qbool_eqb a b) eqn:E1.
  - apply qbool_eqb_eq in E1. subst. simpl. destruct (eval_qbool env b); reflexivity.
  - destruct (qbool_eqb a (qed_not b)) eqn:E2; [| reflexivity].
    apply qbool_eqb_eq in E2. subst. simpl. rewrite qed_not_sound. simpl.
    destruct (eval_qbool env b); reflexivity.
Qed.

Definition qed_imply (p q : qbool) : qbool :=
  match p, q with
  | QBFalse, _ | _, QBTrue => QBTrue | QBTrue, b => b | a, QBFalse => qed_not a | a, b => qed_imply_pair a b
  end.

Lemma implb_true_r : forall b, implb b true = true.
Proof. destruct b; reflexivity. Qed.
Lemma implb_false_r : forall b, implb b false = negb b.
Proof. destruct b; reflexivity. Qed.

Theorem qed_imply_sound : forall env p q,
  eval_qbool env (qed_imply p q) = eval_qbool env (QBImply p q).
Proof.
  intros env p q. destruct p; destruct q; unfold qed_imply;
  try apply qed_imply_pair_sound;
  rewrite ?qed_not_sound; simpl;
  rewrite ?implb_true_r, ?implb_false_r; reflexivity.
Qed.

Definition qed_if_branch (c p q : qbool) : qbool :=
  if qbool_eqb p q then p
  else match p, q with
       | QBTrue, QBFalse => c | QBFalse, QBTrue => qed_not c
       | QBTrue, b => qed_or c b | a, QBTrue => qed_imply c a
       | QBFalse, b => qed_and (qed_not c) b | a, QBFalse => qed_and c a
       | _, _ => QBIf c p q
       end.

Lemma qed_if_branch_sound : forall env c p q,
  eval_qbool env (qed_if_branch c p q) = eval_qbool env (QBIf c p q).
Proof.
  intros env c p q. unfold qed_if_branch.
  destruct (qbool_eqb p q) eqn:Heq.
  - apply qbool_eqb_eq in Heq. subst. simpl. destruct (eval_qbool env c); reflexivity.
  - destruct p; destruct q;
    rewrite ?qed_or_sound, ?qed_imply_sound, ?qed_and_sound; simpl;
    rewrite ?qed_not_sound; simpl;
    destruct (eval_qbool env c); simpl;
    rewrite ?andb_true_r, ?andb_false_r, ?orb_true_r, ?orb_false_r; reflexivity.
Qed.

Definition qed_if (c p q : qbool) : qbool :=
  match c with QBTrue => p | QBFalse => q | _ => qed_if_branch c p q end.

Theorem qed_if_sound : forall env c p q,
  eval_qbool env (qed_if c p q) = eval_qbool env (QBIf c p q).
Proof.
  intros env c p q. destruct c; unfold qed_if;
  try apply qed_if_branch_sound; reflexivity.
Qed.

(** ** 6. Contextual Simplifier [qed_consequence] and Upstream Bug Model *)

Definition consequence_atom (h p : qbool) : option bool :=
  if qbool_eqb p h then Some true
  else if qbool_eqb p (qed_not h) || qbool_eqb (qed_not p) h then Some false
  else None.

Lemma consequence_atom_sound : forall env h p b,
  eval_qbool env h = true ->
  consequence_atom h p = Some b ->
  eval_qbool env p = b.
Proof.
  intros env h p b Hh Hca. unfold consequence_atom in Hca.
  destruct (qbool_eqb p h) eqn:E1.
  - inversion Hca; subst. apply qbool_eqb_eq in E1. subst. exact Hh.
  - destruct (qbool_eqb p (qed_not h)) eqn:E2; simpl in Hca.
    + inversion Hca; subst. apply qbool_eqb_eq in E2. subst.
      rewrite qed_not_sound. simpl. rewrite Hh. reflexivity.
    + destruct (qbool_eqb (qed_not p) h) eqn:E3; try discriminate.
      inversion Hca; subst. apply qbool_eqb_eq in E3.
      pose proof (qed_not_sound env p) as Hn. rewrite E3, Hh in Hn. simpl in Hn.
      destruct (eval_qbool env p); simpl in Hn; congruence.
Qed.

Definition consequence_and_bin (a' b' : qbool) (mk : qbool -> qbool -> qbool) : qbool :=
  match a', b' with
  | QBFalse, _ | _, QBFalse => QBFalse | QBTrue, x | x, QBTrue => x | _, _ => mk a' b'
  end.

Definition qed_consequence_imply (buggy : bool) (a' b' : qbool) : qbool :=
  match a' with
  | QBFalse => if buggy then QBFalse else QBTrue
  | QBTrue => b'
  | _ => qed_imply a' b'
  end.

Lemma qed_consequence_imply_sound : forall env a' b',
  eval_qbool env (qed_consequence_imply false a' b') =
  implb (eval_qbool env a') (eval_qbool env b').
Proof.
  intros env a' b'. destruct a'; unfold qed_consequence_imply;
  rewrite ?qed_imply_sound; reflexivity.
Qed.

Fixpoint qed_consequence_gen (upstream_buggy : bool) (h p : qbool) : qbool :=
  match consequence_atom h p with
  | Some true => QBTrue
  | Some false => QBFalse
  | None =>
      match p with
      | QBNot a => qed_not (qed_consequence_gen upstream_buggy h a)
      | QBAnd a b =>
          if upstream_buggy then consequence_and_bin (qed_consequence_gen true h a) (qed_consequence_gen true h b) qed_and
          else qed_and (qed_consequence_gen false h a) (qed_consequence_gen false h b)
      | QBOr a b =>
          if upstream_buggy then consequence_and_bin (qed_consequence_gen true h a) (qed_consequence_gen true h b) qed_or
          else qed_or (qed_consequence_gen false h a) (qed_consequence_gen false h b)
      | QBImply a b => qed_consequence_imply upstream_buggy (qed_consequence_gen upstream_buggy h a) (qed_consequence_gen upstream_buggy h b)
      | QBIf c a b => qed_if (qed_consequence_gen upstream_buggy h c) (qed_consequence_gen upstream_buggy h a) (qed_consequence_gen upstream_buggy h b)
      | _ => p
      end
  end.

Definition qed_consequence (h p : qbool) : qbool := qed_consequence_gen false h p.

(** Faithful model of [qed/term.ml:1750-1770]: calls [consequence_and] on
    [Or] and returns [QBFalse] on contradictory [Imply] premise. *)
Definition qed_consequence_upstream (h p : qbool) : qbool := qed_consequence_gen true h p.

Theorem qed_consequence_sound : forall env h p,
  eval_qbool env h = true ->
  eval_qbool env (qed_consequence h p) = eval_qbool env p.
Proof.
  intros env h p Hh. unfold qed_consequence. induction p; simpl;
  destruct (consequence_atom h _) eqn:Hca;
  try (apply (consequence_atom_sound env h _ _ Hh) in Hca;
       destruct b; simpl; symmetry; exact Hca);
  try reflexivity.
  - rewrite qed_not_sound. simpl. rewrite IHp. reflexivity.
  - rewrite qed_and_sound. simpl. rewrite IHp1, IHp2. reflexivity.
  - rewrite qed_or_sound. simpl. rewrite IHp1, IHp2. reflexivity.
  - rewrite qed_consequence_imply_sound, IHp1, IHp2. reflexivity.
  - rewrite qed_if_sound. simpl. rewrite IHp1, IHp2, IHp3. reflexivity.
Qed.

(** ** 7. Verified Arithmetic Simplifiers *)

Fixpoint qed_times_rec (k : Z) (a : qint) : qint :=
  match a with
  | QIKint c => QIKint (k * c)
  | QITimes k' x =>
      let kk := k * k' in
      if Z.eqb kk 0 then QIKint 0 else if Z.eqb kk 1 then x else QITimes kk x
  | QIAdd x y => QIAdd (qed_times_rec k x) (qed_times_rec k y)
  | QISub x y => QISub (qed_times_rec k x) (qed_times_rec k y)
  | _ => QITimes k a
  end.

Definition qed_times (k : Z) (a : qint) : qint :=
  if Z.eqb k 0 then QIKint 0 else if Z.eqb k 1 then a else qed_times_rec k a.

Lemma qed_times_rec_sound : forall env k a,
  eval_qint env (qed_times_rec k a) = k * eval_qint env a.
Proof.
  intros env k a. induction a; simpl; try reflexivity; try lia.
  destruct (Z.eqb_spec (k * z) 0) as [H0 | Hn0]; simpl; [rewrite Z.mul_assoc, H0; lia |].
  destruct (Z.eqb_spec (k * z) 1) as [H1 | Hn1]; simpl;
  rewrite Z.mul_assoc; [rewrite H1; lia | reflexivity].
Qed.

Theorem qed_times_sound : forall env k a,
  eval_qint env (qed_times k a) = eval_qint env (QITimes k a).
Proof.
  intros env k a. unfold qed_times.
  destruct (Z.eqb k 0) eqn:H0.
  - apply Z.eqb_eq in H0. subst. cbn [eval_qint]. lia.
  - destruct (Z.eqb k 1) eqn:H1.
    + apply Z.eqb_eq in H1. subst. cbn [eval_qint]. lia.
    + cbn [eval_qint]. apply qed_times_rec_sound.
Qed.

Definition qed_add_pair (a b : qint) : qint :=
  if qint_eqb a b then qed_times 2 a else QIAdd a b.

Definition qed_add (a b : qint) : qint :=
  match a, b with
  | QIKint c1, QIKint c2 => QIKint (c1 + c2)
  | QIKint c1, y => if Z.eqb c1 0 then y else QIAdd a y
  | x, QIKint c2 => if Z.eqb c2 0 then x else QIAdd x b
  | QITimes k1 x, QITimes k2 y => if qint_eqb x y then qed_times (k1 + k2) x else QIAdd a b
  | QITimes k x, y => if qint_eqb x y then qed_times (k + 1) x else QIAdd a b
  | x, QITimes k y => if qint_eqb x y then qed_times (1 + k) y else QIAdd a b
  | x, y => qed_add_pair x y
  end.

Lemma qed_add_pair_sound : forall env a b,
  eval_qint env (qed_add_pair a b) = eval_qint env (QIAdd a b).
Proof.
  intros env a b. unfold qed_add_pair.
  destruct (qint_eqb a b) eqn:E; [apply qint_eqb_eq in E; subst; rewrite qed_times_sound |];
  cbn [eval_qint]; lia.
Qed.

Theorem qed_add_sound : forall env a b,
  eval_qint env (qed_add a b) = eval_qint env (QIAdd a b).
Proof.
  intros env a b. destruct a; destruct b; unfold qed_add;
  try apply qed_add_pair_sound;
  try (match goal with |- context[Z.eqb ?z 0] =>
         destruct (Z.eqb_spec z 0); [subst |]
       end; cbn [eval_qint]; lia);
  try (match goal with |- context[qint_eqb ?x ?y] =>
         destruct (qint_eqb x y) eqn:E;
         [apply qint_eqb_eq in E; subst; rewrite qed_times_sound |]
       end; cbn [eval_qint]; lia);
  cbn [eval_qint]; lia.
Qed.

Definition qed_sub_pair (a b : qint) : qint :=
  if qint_eqb a b then QIKint 0 else qed_add a (qed_times (-1) b).

Lemma qed_sub_pair_sound : forall env a b,
  eval_qint env (qed_sub_pair a b) = eval_qint env (QISub a b).
Proof.
  intros env a b. unfold qed_sub_pair.
  destruct (qint_eqb a b) eqn:E; [apply qint_eqb_eq in E; subst; cbn [eval_qint]; lia |].
  rewrite qed_add_sound; cbn [eval_qint]; rewrite qed_times_sound; cbn [eval_qint]; lia.
Qed.

Definition qed_sub (a b : qint) : qint :=
  match a, b with
  | QIKint c1, QIKint c2 => QIKint (c1 - c2)
  | x, QIKint c2 => if Z.eqb c2 0 then x else qed_sub_pair x b
  | QIKint c1, y => if Z.eqb c1 0 then qed_times (-1) y else qed_sub_pair a y
  | x, y => qed_sub_pair x y
  end.

Theorem qed_sub_sound : forall env a b,
  eval_qint env (qed_sub a b) = eval_qint env (QISub a b).
Proof.
  intros env a b. destruct a; destruct b; unfold qed_sub;
  try apply qed_sub_pair_sound;
  try (match goal with |- context[Z.eqb ?z 0] =>
         destruct (Z.eqb_spec z 0);
         [subst; rewrite ?qed_times_sound; cbn [eval_qint]; lia | apply qed_sub_pair_sound]
       end);
  cbn [eval_qint]; lia.
Qed.

Definition qed_mul (a b : qint) : qint :=
  match a, b with
  | QIKint k, y => qed_times k y | x, QIKint k => qed_times k x
  | QITimes k1 x, QITimes k2 y => qed_times (k1 * k2) (QIMul x y)
  | QITimes k x, y => qed_times k (QIMul x y) | x, QITimes k y => qed_times k (QIMul x y)
  | x, y => QIMul x y
  end.

Theorem qed_mul_sound : forall env a b,
  eval_qint env (qed_mul a b) = eval_qint env (QIMul a b).
Proof.
  intros env a b. destruct a; destruct b; unfold qed_mul;
  rewrite ?qed_times_sound; cbn [eval_qint]; lia.
Qed.

Definition qed_div (a b : qint) : qint :=
  match b with
  | QIKint k' =>
      if Z.eqb k' 1 then a
      else if Z.eqb k' (-1) then qed_times (-1) a
      else if Z.eqb k' 0 then QIDiv a b
      else match a with
           | QIKint c1 => QIKint (Z.quot c1 k')
           | QITimes k e =>
               if Z.eqb (Z.rem k k') 0 then qed_times (Z.quot k k') e else QIDiv a b
           | _ => QIDiv a b
           end
  | _ => match a with QIKint c => if Z.eqb c 0 then QIKint 0 else QIDiv a b | _ => QIDiv a b end
  end.

Lemma Z_quot_0_l : forall x, Z.quot 0 x = 0.
Proof. destruct x; reflexivity. Qed.

Lemma Z_quot_mul_exact : forall k k' x,
  k' <> 0 -> Z.rem k k' = 0 -> Z.quot (k * x) k' = Z.quot k k' * x.
Proof.
  intros k k' x Hnz Hrem.
  pose proof (Z.quot_rem' k k') as Hqr. rewrite Hrem, Z.add_0_r in Hqr.
  replace (k * x) with ((Z.quot k k' * x) * k') by nia.
  apply Z.quot_mul. exact Hnz.
Qed.

Theorem qed_div_sound : forall env a b,
  eval_qint env (qed_div a b) = eval_qint env (QIDiv a b).
Proof.
  intros env a b. unfold qed_div.
  destruct b;
  [| destruct a; try reflexivity;
     match goal with |- context[Z.eqb ?c 0] =>
       destruct (Z.eqb_spec c 0); [subst; simpl; rewrite Z_quot_0_l; reflexivity | reflexivity]
     end .. ].
  destruct (Z.eqb_spec z 1) as [H1 | Hn1]; [subst; simpl; rewrite Z.quot_1_r; reflexivity |].
  destruct (Z.eqb_spec z (-1)) as [Hm1 | Hnm1];
  [subst; rewrite qed_times_sound; cbn [eval_qint];
   change (Z.quot (eval_qint env a) (-1)) with (Z.quot (eval_qint env a) (Z.opp 1));
   rewrite Z.quot_opp_r, Z.quot_1_r by lia; lia |].
  destruct (Z.eqb_spec z 0) as [H0 | Hnz]; [reflexivity |].
  destruct a; try reflexivity.
  destruct (Z.eqb_spec (Z.rem z0 z) 0) as [Hrem | Hnrem]; [| reflexivity].
  rewrite qed_times_sound. cbn [eval_qint]. symmetry. apply Z_quot_mul_exact; assumption.
Qed.

Definition qed_mod (a b : qint) : qint :=
  match b with
  | QIKint k' =>
      if Z.eqb k' 1 || Z.eqb k' (-1) then QIKint 0
      else if Z.eqb k' 0 then QIMod a b
      else match a with
           | QIKint c1 => QIKint (Z.rem c1 k')
           | QITimes k e => if Z.eqb (Z.rem k k') 0 then QIKint 0 else QIMod a b
           | _ => QIMod a b
           end
  | _ => match a with QIKint c => if Z.eqb c 0 then QIKint 0 else QIMod a b | _ => QIMod a b end
  end.

Lemma Z_rem_0_l : forall x, Z.rem 0 x = 0.
Proof. destruct x; reflexivity. Qed.

Lemma Z_rem_mul_exact : forall k k' x,
  k' <> 0 -> Z.rem k k' = 0 -> Z.rem (k * x) k' = 0.
Proof.
  intros k k' x Hnz Hrem.
  pose proof (Z.quot_rem' k k') as Hqr. rewrite Hrem, Z.add_0_r in Hqr.
  replace (k * x) with ((Z.quot k k' * x) * k') by nia.
  apply Z.rem_mul. exact Hnz.
Qed.

Theorem qed_mod_sound : forall env a b,
  eval_qint env (qed_mod a b) = eval_qint env (QIMod a b).
Proof.
  intros env a b. unfold qed_mod.
  destruct b;
  [| destruct a; try reflexivity;
     match goal with |- context[Z.eqb ?c 0] =>
       destruct (Z.eqb_spec c 0); [subst; simpl; rewrite Z_rem_0_l; reflexivity | reflexivity]
     end .. ].
  destruct (Z.eqb_spec z 1) as [H1 | Hn1]; simpl; [subst; rewrite Z.rem_1_r; reflexivity |].
  destruct (Z.eqb_spec z (-1)) as [Hm1 | Hnm1]; simpl;
  [subst; change (Z.rem (eval_qint env a) (-1)) with (Z.rem (eval_qint env a) (Z.opp 1));
   rewrite Z.rem_opp_r, Z.rem_1_r by lia; reflexivity |].
  destruct (Z.eqb_spec z 0) as [H0 | Hnz]; [reflexivity |].
  destruct a; try reflexivity.
  destruct (Z.eqb_spec (Z.rem z0 z) 0) as [Hrem | Hnrem]; [| reflexivity].
  cbn [eval_qint]. symmetry. apply Z_rem_mul_exact; assumption.
Qed.

(** GCD congruence [relation] checks on [g * x + k0 = 0] and [g * x + k0 < 0]. *)

Definition qed_gcd_cong_eq (g k0 : Z) (x : qint) : qbool :=
  if Z.ltb 1 g then
    if Z.eqb (Z.modulo k0 g) 0 then QBEq x (QIKint (- Z.div k0 g)) else QBFalse
  else QBEq (QIAdd (QITimes g x) (QIKint k0)) (QIKint 0).

Theorem qed_gcd_cong_eq_sound : forall env g k0 x,
  eval_qbool env (qed_gcd_cong_eq g k0 x) =
  eval_qbool env (QBEq (QIAdd (QITimes g x) (QIKint k0)) (QIKint 0)).
Proof.
  intros env g k0 x. unfold qed_gcd_cong_eq.
  destruct (Z.ltb_spec 1 g) as [Hg | Hng]; [| reflexivity].
  pose proof (Z.div_mod k0 g ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound k0 g ltac:(lia)) as Hmb.
  destruct (Z.eqb_spec (k0 mod g) 0) as [Hrem | Hnrem]; simpl.
  - destruct (Z.eqb_spec (eval_qint env x) (- (k0 / g)));
    destruct (Z.eqb_spec (g * eval_qint env x + k0) 0); try reflexivity; nia.
  - destruct (Z.eqb_spec (g * eval_qint env x + k0) 0) as [Heq | Hneq]; [| reflexivity].
    assert (Hmul : k0 mod g = g * (- eval_qint env x - k0 / g)) by nia.
    assert (Hq0 : - eval_qint env x - k0 / g = 0) by nia. nia.
Qed.

Definition qed_gcd_cong_lt (g k0 : Z) (x : qint) : qbool :=
  if Z.ltb 1 g then QBLt x (QIKint (- Z.div k0 g))
  else QBLt (QIAdd (QITimes g x) (QIKint k0)) (QIKint 0).

Theorem qed_gcd_cong_lt_sound : forall env g k0 x,
  eval_qbool env (qed_gcd_cong_lt g k0 x) =
  eval_qbool env (QBLt (QIAdd (QITimes g x) (QIKint k0)) (QIKint 0)).
Proof.
  intros env g k0 x. unfold qed_gcd_cong_lt.
  destruct (Z.ltb_spec 1 g) as [Hg | Hng]; [| reflexivity]. simpl.
  pose proof (Z.div_mod k0 g ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound k0 g ltac:(lia)) as Hmb.
  destruct (Z.ltb_spec (eval_qint env x) (- (k0 / g)));
  destruct (Z.ltb_spec (g * eval_qint env x + k0) 0); try reflexivity; nia.
Qed.

(** Truncated division ([Z.quot]) bound elimination for [c + a/k <= b]
    and [b <= c + a/k] when [k > 0]. *)

Definition qed_ratio_max_le (c : Z) (a : qint) (k b : Z) : qbool :=
  if Z.ltb 0 k then let m := b - c in QBLeq a (QIKint (m * k + (if Z.leb 0 m then k - 1 else 0)))
  else QBLeq (QIAdd (QIKint c) (QIDiv a (QIKint k))) (QIKint b).

Lemma Z_quot_le_iff : forall a k m,
  0 < k -> (Z.quot a k <= m <-> a <= m * k + (if Z.leb 0 m then k - 1 else 0)).
Proof.
  intros a k m Hk. pose proof (Z.quot_rem' a k) as Hqr.
  destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
  - pose proof (Z.rem_bound_pos a k Ha Hk) as Hrb. destruct (Z.leb_spec 0 m); nia.
  - pose proof (Z.rem_bound_pos (- a) k ltac:(lia) Hk) as Hrb.
    rewrite Z.rem_opp_l in Hrb by lia. destruct (Z.leb_spec 0 m); nia.
Qed.

Theorem qed_ratio_max_le_sound : forall env c a k b,
  eval_qbool env (qed_ratio_max_le c a k b) =
  eval_qbool env (QBLeq (QIAdd (QIKint c) (QIDiv a (QIKint k))) (QIKint b)).
Proof.
  intros env c a k b. unfold qed_ratio_max_le.
  destruct (Z.ltb_spec 0 k) as [Hk | Hnk]; [| reflexivity]. simpl.
  pose proof (Z_quot_le_iff (eval_qint env a) k (b - c) Hk).
  destruct (Z.leb_spec (eval_qint env a) ((b - c) * k + (if 0 <=? b - c then k - 1 else 0)));
  destruct (Z.leb_spec (c + Z.quot (eval_qint env a) k) b); try reflexivity; lia.
Qed.

Definition qed_ratio_min_le (c : Z) (a : qint) (k b : Z) : qbool :=
  if Z.ltb 0 k then let m := b - c in QBLeq (QIKint (m * k - (if Z.leb m 0 then k - 1 else 0))) a
  else QBLeq (QIKint b) (QIAdd (QIKint c) (QIDiv a (QIKint k))).

Lemma Z_le_quot_iff : forall a k m,
  0 < k -> (m <= Z.quot a k <-> m * k - (if Z.leb m 0 then k - 1 else 0) <= a).
Proof.
  intros a k m Hk. pose proof (Z.quot_rem' a k) as Hqr.
  destruct (Z.le_gt_cases 0 a) as [Ha | Ha].
  - pose proof (Z.rem_bound_pos a k Ha Hk) as Hrb. destruct (Z.leb_spec m 0); nia.
  - pose proof (Z.rem_bound_pos (- a) k ltac:(lia) Hk) as Hrb.
    rewrite Z.rem_opp_l in Hrb by lia. destruct (Z.leb_spec m 0); nia.
Qed.

Theorem qed_ratio_min_le_sound : forall env c a k b,
  eval_qbool env (qed_ratio_min_le c a k b) =
  eval_qbool env (QBLeq (QIKint b) (QIAdd (QIKint c) (QIDiv a (QIKint k)))).
Proof.
  intros env c a k b. unfold qed_ratio_min_le.
  destruct (Z.ltb_spec 0 k) as [Hk | Hnk]; [| reflexivity]. simpl.
  pose proof (Z_le_quot_iff (eval_qint env a) k (b - c) Hk).
  destruct (Z.leb_spec ((b - c) * k - (if b - c <=? 0 then k - 1 else 0)) (eval_qint env a));
  destruct (Z.leb_spec b (c + Z.quot (eval_qint env a) k)); try reflexivity; lia.
Qed.

(** ** 8. Verified Array Simplifiers and Upstream Bug Model *)

Fixpoint qed_aget (m : qarr) (k : qint) : qint :=
  match m with
  | QAAcst v => v
  | QAAset m' k' v =>
      if qint_eqb k k' then v
      else match k, k' with
           | QIKint z1, QIKint z2 => if Z.eqb z1 z2 then v else qed_aget m' k
           | _, _ => QIAget m k
           end
  | QAVar _ => QIAget m k
  end.

Theorem qed_aget_sound : forall env m k,
  eval_qint env (qed_aget m k) = eval_qint env (QIAget m k).
Proof.
  intros env m k. induction m; simpl; try reflexivity.
  destruct (qint_eqb k q) eqn:Heq.
  - apply qint_eqb_eq in Heq. subst. unfold arr_lookup. simpl. rewrite Z.eqb_refl. reflexivity.
  - destruct k; destruct q; try reflexivity.
    unfold arr_lookup in *. simpl in *. destruct (Z.eqb z z0); [reflexivity | exact IHm].
Qed.

Definition qed_aset (m : qarr) (k v : qint) : qarr :=
  match m with
  | QAAcst v0 => if qint_eqb v v0 then QAAcst v0 else QAAset m k v
  | QAAset m' k' _ => if qint_eqb k k' then QAAset m' k v else QAAset m k v
  | QAVar _ => QAAset m k v
  end.

Theorem qed_aset_sound : forall env m k v i,
  eval_qarr env (qed_aset m k v) i = eval_qarr env (QAAset m k v) i.
Proof.
  intros env m k v i. unfold eval_qarr, arr_lookup.
  destruct m; simpl; try reflexivity;
  match goal with [ |- context[if qint_eqb ?a ?b then _ else _] ] =>
    destruct (qint_eqb a b) eqn:Heq; [apply qint_eqb_eq in Heq; subst | reflexivity]
  end; simpl; match goal with |- context[Z.eqb i ?x] => destruct (Z.eqb i x); reflexivity end.
Qed.

(** Fixed [qed_eq_acst_aset]: never rewrites [Aset(m, k, v) = Acst v0] into
    [v = v0 /\ m = Acst v0]. *)
Definition qed_eq_acst_aset (m : qarr) (k v v0 : qint) : qbool :=
  match m with
  | QAAcst v1 =>
      if qint_eqb v1 v0 then QBEq v v0 else QBAeq (QAAset m k v) (QAAcst v0)
  | _ =>
      match v, v0 with
      | QIKint z1, QIKint z2 =>
          if Z.eqb z1 z2 then QBAeq (QAAset m k v) (QAAcst v0) else QBFalse
      | _, _ => QBAeq (QAAset m k v) (QAAcst v0)
      end
  end.

Lemma eval_baeq_aset_acst_false : forall env m k z1 z2,
  z1 <> z2 ->
  eval_qbool env (QBAeq (QAAset m k (QIKint z1)) (QAAcst (QIKint z2))) = false.
Proof.
  intros env m k z1 z2 Hneq.
  destruct (eval_qbool env (QBAeq (QAAset m k (QIKint z1)) (QAAcst (QIKint z2)))) eqn:Hb;
  [| reflexivity].
  rewrite eval_qbool_baeq_iff in Hb. specialize (Hb (eval_qint env k)).
  unfold eval_qarr, arr_lookup in Hb. simpl in Hb. rewrite Z.eqb_refl in Hb. lia.
Qed.

Theorem qed_eq_acst_aset_sound : forall env m k v v0,
  eval_qbool env (qed_eq_acst_aset m k v v0) =
  eval_qbool env (QBAeq (QAAset m k v) (QAAcst v0)).
Proof.
  intros env m k v v0. unfold qed_eq_acst_aset.
  destruct m;
  try (destruct v; destruct v0; try reflexivity;
       match goal with |- context[Z.eqb ?a ?b] =>
         destruct (Z.eqb_spec a b); [reflexivity | symmetry; apply eval_baeq_aset_acst_false; assumption]
       end).
  destruct (qint_eqb q v0) eqn:Heq; [| reflexivity].
  apply qint_eqb_eq in Heq. subst q.
  destruct (eval_qbool env (QBAeq (QAAset (QAAcst v0) k v) (QAAcst v0))) eqn:Hb.
  - rewrite eval_qbool_baeq_iff in Hb. specialize (Hb (eval_qint env k)).
    unfold eval_qarr, arr_lookup in Hb. simpl in Hb.
    rewrite Z.eqb_refl in Hb. simpl. apply Z.eqb_eq. exact Hb.
  - simpl. destruct (Z.eqb_spec (eval_qint env v) (eval_qint env v0)) as [Hv | Hnv]; [| reflexivity].
    exfalso.
    assert (Ht : eval_qbool env (QBAeq (QAAset (QAAcst v0) k v) (QAAcst v0)) = true).
    { apply eval_qbool_baeq_iff. intro i. unfold eval_qarr, arr_lookup. simpl.
      destruct (Z.eqb i (eval_qint env k)); [exact Hv | reflexivity]. }
    congruence.
Qed.

(** Faithful model of [qed/term.ml:1869-1870]. *)
Definition qed_eq_acst_aset_upstream (m : qarr) (k v v0 : qint) : qbool :=
  qed_and (QBEq v v0) (QBAeq m (QAAcst v0)).

(** ** 9. Verified Substitution and Upstream [Acst]-Skipping Bug Model *)

Fixpoint qed_subst_int_gen (rec_acst : bool) (x : Z) (s t : qint) : qint :=
  match t with
  | QIKint z => QIKint z | QIVar y => if Z.eqb y x then s else QIVar y
  | QIAdd a b => QIAdd (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QISub a b => QISub (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QIMul a b => QIMul (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QITimes k a => QITimes k (qed_subst_int_gen rec_acst x s a)
  | QIDiv a b => QIDiv (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QIMod a b => QIMod (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QIIf c a b => QIIf (qed_subst_bool_gen rec_acst x s c) (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QIAget m k => QIAget (qed_subst_arr_gen rec_acst x s m) (qed_subst_int_gen rec_acst x s k)
  end
with qed_subst_arr_gen (rec_acst : bool) (x : Z) (s : qint) (m : qarr) : qarr :=
  match m with
  | QAVar y => QAVar y
  | QAAcst v => QAAcst (if rec_acst then qed_subst_int_gen rec_acst x s v else v)
  | QAAset m' k v => QAAset (qed_subst_arr_gen rec_acst x s m') (qed_subst_int_gen rec_acst x s k) (qed_subst_int_gen rec_acst x s v)
  end
with qed_subst_bool_gen (rec_acst : bool) (x : Z) (s : qint) (p : qbool) : qbool :=
  match p with
  | QBTrue => QBTrue | QBFalse => QBFalse | QBVar y => QBVar y
  | QBNot a => QBNot (qed_subst_bool_gen rec_acst x s a)
  | QBAnd a b => QBAnd (qed_subst_bool_gen rec_acst x s a) (qed_subst_bool_gen rec_acst x s b)
  | QBOr a b => QBOr (qed_subst_bool_gen rec_acst x s a) (qed_subst_bool_gen rec_acst x s b)
  | QBImply a b => QBImply (qed_subst_bool_gen rec_acst x s a) (qed_subst_bool_gen rec_acst x s b)
  | QBIf c a b => QBIf (qed_subst_bool_gen rec_acst x s c) (qed_subst_bool_gen rec_acst x s a) (qed_subst_bool_gen rec_acst x s b)
  | QBEq a b => QBEq (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QBNeq a b => QBNeq (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QBLt a b => QBLt (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QBLeq a b => QBLeq (qed_subst_int_gen rec_acst x s a) (qed_subst_int_gen rec_acst x s b)
  | QBAeq m1 m2 => QBAeq (qed_subst_arr_gen rec_acst x s m1) (qed_subst_arr_gen rec_acst x s m2)
  end.

Definition qed_subst_int (x : Z) (s t : qint) : qint := qed_subst_int_gen true x s t.
Definition qed_subst_arr (x : Z) (s : qint) (m : qarr) : qarr := qed_subst_arr_gen true x s m.
Definition qed_subst_bool (x : Z) (s : qint) (p : qbool) : qbool := qed_subst_bool_gen true x s p.

(** Faithful model of [qed/term.ml:2170,2256]: skips recursing into [Acst]. *)
Definition qed_subst_int_upstream (x : Z) (s t : qint) : qint := qed_subst_int_gen false x s t.
Definition qed_subst_arr_upstream (x : Z) (s : qint) (m : qarr) : qarr := qed_subst_arr_gen false x s m.
Definition qed_subst_bool_upstream (x : Z) (s : qint) (p : qbool) : qbool := qed_subst_bool_gen false x s p.

Definition env_upd_int (env : qenv) (x v : Z) : qenv :=
  mkQEnv (fun y => if Z.eqb y x then v else env_int env y) (env_bool env) (env_arr env).

Lemma qed_subst_mut_sound : forall env x s,
  (forall t, eval_qint env (qed_subst_int x s t) =
             eval_qint (env_upd_int env x (eval_qint env s)) t) /\
  (forall m, eval_qarr_raw env (qed_subst_arr x s m) =
             eval_qarr_raw (env_upd_int env x (eval_qint env s)) m) /\
  (forall p, eval_qbool env (qed_subst_bool x s p) =
             eval_qbool (env_upd_int env x (eval_qint env s)) p).
Proof.
  intros env x s. unfold qed_subst_int, qed_subst_arr, qed_subst_bool.
  apply qterm_mut_ind; intros; simpl; try reflexivity;
  try (destruct (Z.eqb _ x); reflexivity);
  repeat match goal with [ H : _ = _ |- _ ] => rewrite H end; reflexivity.
Qed.

Theorem qed_subst_int_sound : forall env x s t,
  eval_qint env (qed_subst_int x s t) =
  eval_qint (env_upd_int env x (eval_qint env s)) t.
Proof. intros env x s. exact (proj1 (qed_subst_mut_sound env x s)). Qed.

Theorem qed_subst_arr_sound : forall env x s m i,
  eval_qarr env (qed_subst_arr x s m) i =
  eval_qarr (env_upd_int env x (eval_qint env s)) m i.
Proof.
  intros env x s m i. unfold eval_qarr.
  rewrite (proj1 (proj2 (qed_subst_mut_sound env x s)) m). reflexivity.
Qed.

Theorem qed_subst_bool_sound : forall env x s p,
  eval_qbool env (qed_subst_bool x s p) =
  eval_qbool (env_upd_int env x (eval_qint env s)) p.
Proof. intros env x s. exact (proj2 (proj2 (qed_subst_mut_sound env x s))). Qed.
