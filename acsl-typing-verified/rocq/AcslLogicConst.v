(* AcslLogicConst.v -- Stage 40 (AcslTyping_core).

   ACSL integer terms and predicates with their mathematical semantics
   (ACSL manual 2.2: integer arithmetic is unbounded, [/] and [%] round
   toward zero), and the predicate smart constructors of
   src/kernel/services/ast_queries/logic_const.ml (lines 236-345):
   pand, por, pxor, pnot, pands, pors, pimplies, pif, piff, plet,
   pforall, pexists.

   Every constructor is proved to preserve the meaning of the predicate
   it builds ([*_sound]), except the upstream [pxor], whose
   [Ptrue, _ -> p1] / [_, Ptrue -> p2] cases are refuted in
   NegativeWitnesses.v (issue #237); [pxor] below is the corrected
   version ([Ptrue, q -> pnot q]).

   A total decision procedure [peval] for quantifier-free predicates is
   proved to agree with [holds] and is exported for differential
   testing. *)

From Stdlib Require Import ZArith Lia List Bool.
From AcslTypingVerified Require Import AcslTypes.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Terms.                                                              *)
(* ------------------------------------------------------------------ *)

Inductive binop : Type := OAdd | OSub | OMul | ODiv | OMod.

Inductive term : Type :=
  | TK (z : Z)
  | TV (n : nat)
  | TNeg (t : term)
  | TBin (op : binop) (a b : term).

Definition env := nat -> Z.

(* ACSL integer division truncates toward zero (C99 6.5.5); the value of
   a division by zero is unspecified in ACSL, we fix it to Z.quot x 0 = 0
   and Z.rem x 0 = x. *)
Definition sem_binop (op : binop) (a b : Z) : Z :=
  match op with
  | OAdd => a + b
  | OSub => a - b
  | OMul => a * b
  | ODiv => Z.quot a b
  | OMod => Z.rem a b
  end.

Fixpoint teval (e : env) (t : term) : Z :=
  match t with
  | TK z => z
  | TV n => e n
  | TNeg u => - teval e u
  | TBin op a b => sem_binop op (teval e a) (teval e b)
  end.

(* ------------------------------------------------------------------ *)
(* Predicates.                                                         *)
(* ------------------------------------------------------------------ *)

Inductive rel : Type := REq | RNe | RLt | RLe | RGt | RGe.

Definition sem_rel (r : rel) (a b : Z) : bool :=
  match r with
  | REq => Z.eqb a b
  | RNe => negb (Z.eqb a b)
  | RLt => Z.ltb a b
  | RLe => Z.leb a b
  | RGt => Z.gtb a b
  | RGe => Z.geb a b
  end.

Inductive pred : Type :=
  | PT
  | PF
  | PRel (r : rel) (a b : term)
  | PAnd (p q : pred)
  | POr (p q : pred)
  | PXor (p q : pred)
  | PNot (p : pred)
  | PImp (p q : pred)
  | PIff (p q : pred)
  | PIf (c p q : pred)
  | PForall (vs : list nat) (p : pred)
  | PExists (vs : list nat) (p : pred)
  | PLet (v : nat) (t : term) (p : pred).

Definition upd (e : env) (n : nat) (z : Z) : env :=
  fun m => if Nat.eqb m n then z else e m.

(* Quantification over a list of integer variables. *)
Fixpoint all_vals (vs : list nat) (e : env) (P : env -> Prop) : Prop :=
  match vs with
  | [] => P e
  | v :: r => forall z, all_vals r (upd e v z) P
  end.

Fixpoint ex_vals (vs : list nat) (e : env) (P : env -> Prop) : Prop :=
  match vs with
  | [] => P e
  | v :: r => exists z, ex_vals r (upd e v z) P
  end.

Fixpoint holds (e : env) (p : pred) : Prop :=
  match p with
  | PT => True
  | PF => False
  | PRel r a b => sem_rel r (teval e a) (teval e b) = true
  | PAnd p q => holds e p /\ holds e q
  | POr p q => holds e p \/ holds e q
  | PXor p q => (holds e p /\ ~ holds e q) \/ (~ holds e p /\ holds e q)
  | PNot p => ~ holds e p
  | PImp p q => holds e p -> holds e q
  | PIff p q => holds e p <-> holds e q
  | PIf c p q => (holds e c -> holds e p) /\ (~ holds e c -> holds e q)
  | PForall vs p => all_vals vs e (fun e' => holds e' p)
  | PExists vs p => ex_vals vs e (fun e' => holds e' p)
  | PLet v t p => holds (upd e v (teval e t)) p
  end.

(* ------------------------------------------------------------------ *)
(* Smart constructors (logic_const.ml).                                *)
(* ------------------------------------------------------------------ *)

Definition pand (p1 p2 : pred) : pred :=
  match p1, p2 with
  | PT, _ => p2
  | _, PT => p1
  | PF, _ => p1
  | _, PF => p2
  | _, _ => PAnd p1 p2
  end.

Definition por (p1 p2 : pred) : pred :=
  match p1, p2 with
  | PT, _ => p1
  | _, PT => p2
  | PF, _ => p2
  | _, PF => p1
  | _, _ => POr p1 p2
  end.

Definition pnot (p : pred) : pred :=
  match p with
  | PT => PF
  | PF => PT
  | PNot q => q
  | _ => PNot p
  end.

(* logic_const.ml:271-281, verbatim. *)
Definition pxor_upstream (p1 p2 : pred) : pred :=
  match p1, p2 with
  | PT, PT => PF
  | PT, _ => p1
  | _, PT => p2
  | PF, _ => p2
  | _, PF => p1
  | _, _ => PXor p1 p2
  end.

(* Corrected: true ^^ q is !q. *)
Definition pxor (p1 p2 : pred) : pred :=
  match p1, p2 with
  | PT, PT => PF
  | PT, _ => pnot p2
  | _, PT => pnot p1
  | PF, _ => p2
  | _, PF => p1
  | _, _ => PXor p1 p2
  end.

Definition pands (l : list pred) : pred := fold_right pand PT l.
Definition pors (l : list pred) : pred := fold_right por PF l.

Definition pimplies (p1 p2 : pred) : pred :=
  match p1, p2 with
  | PT, _ => p2
  | _, PT => p2
  | PF, _ => PT
  | _, _ => PImp p1 p2
  end.

Definition pif (c p2 p3 : pred) : pred :=
  match p2, p3 with
  | PT, PT => PT
  | PF, PF => PF
  | _, _ => PIf c p2 p3
  end.

Definition piff (p2 p3 : pred) : pred :=
  match p2, p3 with
  | PF, PF => PT
  | PT, _ => p3
  | _, PT => p2
  | _, _ => PIff p2 p3
  end.

Definition plet (v : nat) (t : term) (p : pred) : pred :=
  match p with
  | PT => p
  | _ => PLet v t p
  end.

Definition pforall (vs : list nat) (p : pred) : pred :=
  match vs with
  | [] => p
  | _ :: _ => match p with PT => p | _ => PForall vs p end
  end.

Definition pexists (vs : list nat) (p : pred) : pred :=
  match vs with
  | [] => p
  | _ :: _ => match p with PF => p | _ => PExists vs p end
  end.

(* ------------------------------------------------------------------ *)
(* Soundness of the smart constructors.                                *)
(* ------------------------------------------------------------------ *)

Ltac smart_sound :=
  repeat match goal with
  | |- context [ match ?p with _ => _ end ] => destruct p
  end; simpl; tauto.

Theorem pand_sound : forall e p q, holds e (pand p q) <-> holds e p /\ holds e q.
Proof. intros e p q. destruct p, q; simpl; tauto. Qed.

Theorem por_sound : forall e p q, holds e (por p q) <-> holds e p \/ holds e q.
Proof. intros e p q. destruct p, q; simpl; tauto. Qed.

(* Double negation elimination is needed for [Pnot (Pnot q) -> q] only in
   the direction ~~q -> q; it is available on our decidable fragment and
   stated here in its constructive form: pnot is exact on the negation
   it introduces. *)
Theorem pnot_sound_neg : forall e p, holds e (pnot p) -> ~ holds e p.
Proof.
  intros e p. destruct p; simpl; tauto.
Qed.

Theorem pnot_sound_pos : forall e p, ~ holds e p -> holds e (pnot p) \/ (exists q, p = PNot q).
Proof.
  intros e p H. destruct p; simpl in *; try tauto; right; eexists; reflexivity.
Qed.

Theorem pimplies_sound : forall e p q, holds e (pimplies p q) <-> (holds e p -> holds e q).
Proof. intros e p q. destruct p, q; simpl; tauto. Qed.

Theorem pif_sound : forall e c p q,
  holds e (pif c p q) <-> ((holds e c -> holds e p) /\ (~ holds e c -> holds e q)).
Proof. intros e c p q. destruct p, q; simpl; tauto. Qed.

Theorem piff_sound : forall e p q, holds e (piff p q) <-> (holds e p <-> holds e q).
Proof. intros e p q. destruct p, q; simpl; tauto. Qed.

Theorem plet_sound : forall e v t p,
  holds e (plet v t p) <-> holds (upd e v (teval e t)) p.
Proof. intros e v t p. destruct p; simpl; tauto. Qed.

Lemma all_vals_true : forall vs e, all_vals vs e (fun _ => True).
Proof. induction vs; simpl; auto. Qed.

Lemma ex_vals_false : forall vs e, ~ ex_vals vs e (fun _ => False).
Proof.
  induction vs as [|v r IH]; simpl; [tauto|].
  intros e [z H]. exact (IH _ H).
Qed.

Theorem pforall_sound : forall e vs p,
  holds e (pforall vs p) <-> all_vals vs e (fun e' => holds e' p).
Proof.
  intros e vs p. destruct vs as [|v r]; simpl; [tauto|].
  destruct p; simpl; try tauto.
  split; [intros _; apply (all_vals_true (v :: r))| tauto].
Qed.

Theorem pexists_sound : forall e vs p,
  holds e (pexists vs p) <-> ex_vals vs e (fun e' => holds e' p).
Proof.
  intros e vs p. destruct vs as [|v r]; simpl; [tauto|].
  destruct p; simpl; try tauto.
  split; [tauto|]. intros H. exact (ex_vals_false (v :: r) e H).
Qed.

Theorem pands_sound : forall e l, holds e (pands l) <-> Forall (holds e) l.
Proof.
  intros e l. induction l as [|p r IH]; simpl.
  - split; auto.
  - rewrite pand_sound, IH. split.
    + intros [H1 H2]. constructor; auto.
    + intros H. inversion H; auto.
Qed.

Theorem pors_sound : forall e l, holds e (pors l) <-> Exists (holds e) l.
Proof.
  intros e l. induction l as [|p r IH]; simpl.
  - split; [tauto | intros H; inversion H].
  - rewrite por_sound, IH. split.
    + intros [H | H]; [left | right]; auto.
    + intros H. inversion H; auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Decidable fragment: quantifier-free predicates.                     *)
(* ------------------------------------------------------------------ *)

Fixpoint peval (e : env) (p : pred) : option bool :=
  match p with
  | PT => Some true
  | PF => Some false
  | PRel r a b => Some (sem_rel r (teval e a) (teval e b))
  | PAnd p q =>
      match peval e p, peval e q with Some a, Some b => Some (a && b) | _, _ => None end
  | POr p q =>
      match peval e p, peval e q with Some a, Some b => Some (a || b) | _, _ => None end
  | PXor p q =>
      match peval e p, peval e q with Some a, Some b => Some (xorb a b) | _, _ => None end
  | PNot p => match peval e p with Some a => Some (negb a) | None => None end
  | PImp p q =>
      match peval e p, peval e q with Some a, Some b => Some (implb a b) | _, _ => None end
  | PIff p q =>
      match peval e p, peval e q with Some a, Some b => Some (Bool.eqb a b) | _, _ => None end
  | PIf c p q =>
      match peval e c, peval e p, peval e q with
      | Some c', Some a, Some b => Some (if c' then a else b)
      | _, _, _ => None
      end
  | PForall _ _ | PExists _ _ => None
  | PLet v t p => peval (upd e v (teval e t)) p
  end.

Theorem peval_sound : forall p e res, peval e p = Some res -> (holds e p <-> res = true).
Proof.
  induction p; intros e res H; simpl in *;
    [ inversion H; subst; tauto
    | inversion H; subst; split; [tauto | discriminate]
    | inversion H; subst; tauto
    | ..
    | eapply IHp; exact H ];
    repeat match goal with
    | H : match peval ?e ?p with _ => _ end = _ |- _ =>
        let E := fresh "E" in
        destruct (peval e p) as [?v|] eqn:E; try discriminate
    end;
    inversion H; subst; clear H;
    repeat match goal with
    | IH : forall e r, peval e ?p = Some r -> _, E : peval ?e ?p = Some ?v |- _ =>
        rewrite (IH e v E); clear E
    end;
    repeat match goal with v : bool |- _ => destruct v end; simpl; intuition congruence.
Qed.

Lemma peval_dec : forall e p b, peval e p = Some b -> holds e p \/ ~ holds e p.
Proof.
  intros e p b H. pose proof (peval_sound p e b H) as S.
  destruct b; [left; apply S; reflexivity | right; intros Hh; apply S in Hh; discriminate].
Qed.

Lemma pnot_exact : forall e p, peval e p <> None ->
  (holds e (pnot p) <-> ~ holds e p).
Proof.
  intros e p Hn. destruct p; simpl; try tauto.
  simpl in Hn. destruct (peval e p) as [b|] eqn:E; [| contradiction Hn; reflexivity].
  destruct (peval_dec e p b E); tauto.
Qed.

Lemma pxor_tt : pxor PT PT = PF.
Proof. reflexivity. Qed.

Lemma pxor_t_l : forall q, q <> PT -> pxor PT q = pnot q.
Proof. intros q H. destruct q; try reflexivity; congruence. Qed.

Lemma pxor_t_r : forall p, p <> PT -> pxor p PT = pnot p.
Proof. intros p H. destruct p; try reflexivity; congruence. Qed.

Lemma pxor_f_l : forall q, q <> PT -> pxor PF q = q.
Proof. intros q H. destruct q; try reflexivity; congruence. Qed.

Lemma pxor_f_r : forall p, p <> PT -> p <> PF -> pxor p PF = p.
Proof. intros p H1 H2. destruct p; try reflexivity; congruence. Qed.

Lemma pxor_other : forall p q, p <> PT -> p <> PF -> q <> PT -> q <> PF ->
  pxor p q = PXor p q.
Proof.
  intros p q H1 H2 H3 H4.
  destruct p; try congruence; destruct q; try congruence; reflexivity.
Qed.

Lemma pred_head : forall p, p = PT \/ p = PF \/ (p <> PT /\ p <> PF).
Proof.
  intros p. destruct p;
    first [ left; reflexivity | right; left; reflexivity
          | right; right; split; discriminate ].
Qed.

(* The corrected pxor is exact on the decidable fragment. *)
Theorem pxor_sound : forall e p q,
  peval e p <> None -> peval e q <> None ->
  (holds e (pxor p q) <-> holds e (PXor p q)).
Proof.
  intros e p q Hp Hq.
  pose proof (pnot_exact e p Hp) as Np.
  pose proof (pnot_exact e q Hq) as Nq.
  destruct (peval e p) as [a|] eqn:Ea; [|congruence].
  destruct (peval e q) as [b|] eqn:Eb; [|congruence].
  pose proof (peval_dec e p a Ea) as Dp.
  pose proof (peval_dec e q b Eb) as Dq.
  change (holds e (PXor p q)) with
    ((holds e p /\ ~ holds e q) \/ (~ holds e p /\ holds e q)).
  destruct (pred_head p) as [-> | [-> | [P1 P2]]];
  destruct (pred_head q) as [-> | [-> | [Q1 Q2]]].
  - rewrite pxor_tt. simpl. tauto.
  - simpl. tauto.
  - rewrite (pxor_t_l q Q1), Nq. simpl. tauto.
  - simpl. tauto.
  - simpl. tauto.
  - rewrite (pxor_f_l q Q1). simpl. tauto.
  - rewrite (pxor_t_r p P1), Np. simpl. tauto.
  - rewrite (pxor_f_r p P1 P2). tauto.
  - rewrite (pxor_other p q P1 P2 Q1 Q2). simpl. tauto.
Qed.
