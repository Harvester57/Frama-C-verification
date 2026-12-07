(** * ExtCommon: statuses and three-valued logic shared by LogicEvalExt_core.

    Eva gives every evaluated predicate one of three statuses
    ([Alarmset.True], [Alarmset.False], [Alarmset.Unknown]); a status is
    sound for a set of concrete states when [STrue] is only given if the
    predicate holds in every state of the set and [SFalse] only if it fails
    in every one of them.  This file fixes that reading once, with the
    connectives used by the other files, and the conversion from the
    [truth] type of [FvalVerified]. *)

From Stdlib Require Import ZArith List Bool Lia.
From FvalVerified Require FvalSpec.
Import ListNotations.
Open Scope Z_scope.

Inductive status : Type :=
| STrue
| SFalse
| SUnknown.

Definition status_eqb (a b : status) : bool :=
  match a, b with
  | STrue, STrue | SFalse, SFalse | SUnknown, SUnknown => true
  | _, _ => false
  end.

Lemma status_eqb_eq : forall a b, status_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; intro H; congruence. Qed.

(** Soundness of a status for a predicate [P] over the states [S]. *)
Definition status_sound {St : Type} (S : St -> Prop) (P : St -> Prop) (s : status) : Prop :=
  match s with
  | STrue => forall x, S x -> P x
  | SFalse => forall x, S x -> ~ P x
  | SUnknown => True
  end.

Lemma status_sound_unknown : forall {St : Type} (S : St -> Prop) P,
  status_sound S P SUnknown.
Proof. intros. exact I. Qed.

Lemma status_sound_subset : forall {St : Type} (S S' : St -> Prop) P s,
  (forall x, S' x -> S x) -> status_sound S P s -> status_sound S' P s.
Proof.
  intros St S S' P [] Hsub H; simpl in *; auto.
Qed.

(** Kleene connectives. *)
Definition st_not (s : status) : status :=
  match s with STrue => SFalse | SFalse => STrue | SUnknown => SUnknown end.

Definition st_and (a b : status) : status :=
  match a, b with
  | SFalse, _ | _, SFalse => SFalse
  | STrue, STrue => STrue
  | _, _ => SUnknown
  end.

Definition st_or (a b : status) : status :=
  match a, b with
  | STrue, _ | _, STrue => STrue
  | SFalse, SFalse => SFalse
  | _, _ => SUnknown
  end.

(** Status of [A ==> P] from the status of [A] and the status of [P]
    evaluated in the states where [A] may hold. *)
Definition st_implies (a p : status) : status :=
  match a, p with
  | SFalse, _ => STrue
  | _, STrue => STrue
  | STrue, SFalse => SFalse
  | _, _ => SUnknown
  end.

(** A [SFalse] that cannot be trusted becomes [SUnknown]. *)
Definition st_weaken (s : status) : status :=
  match s with SFalse => SUnknown | _ => s end.

Definition st_join (a b : status) : status :=
  match a, b with
  | STrue, STrue => STrue
  | SFalse, SFalse => SFalse
  | _, _ => SUnknown
  end.

Lemma st_not_sound : forall {St : Type} (S : St -> Prop) P s,
  status_sound S P s -> status_sound S (fun x => ~ P x) (st_not s).
Proof.
  intros St S P [] H; simpl in *; auto.
Qed.

Lemma st_and_sound : forall {St : Type} (S : St -> Prop) P Q a b,
  status_sound S P a -> status_sound S Q b ->
  status_sound S (fun x => P x /\ Q x) (st_and a b).
Proof.
  intros St S P Q [] [] Ha Hb; simpl in *; auto;
    try (intros x Hx [H1 H2]; first [exact (Ha x Hx H1) | exact (Hb x Hx H2)]);
    try (intros x Hx; split; auto).
Qed.

Lemma st_or_sound : forall {St : Type} (S : St -> Prop) P Q a b,
  status_sound S P a -> status_sound S Q b ->
  status_sound S (fun x => P x \/ Q x) (st_or a b).
Proof.
  intros St S P Q [] [] Ha Hb; simpl in *; auto;
    try (intros x Hx; left; auto); try (intros x Hx; right; auto).
  intros x Hx [H1 | H2]; [exact (Ha x Hx H1) | exact (Hb x Hx H2)].
Qed.

Lemma st_weaken_sound : forall {St : Type} (S : St -> Prop) P s,
  status_sound S P s -> status_sound S P (st_weaken s).
Proof. intros St S P [] H; simpl; auto. Qed.

Lemma st_join_sound : forall {St : Type} (S1 S2 : St -> Prop) P a b,
  status_sound S1 P a -> status_sound S2 P b ->
  status_sound (fun x => S1 x \/ S2 x) P (st_join a b).
Proof.
  intros St S1 S2 P [] [] Ha Hb; simpl in *; auto;
    intros x [Hx | Hx]; auto.
Qed.

(** [st_implies] is sound when the status of [P] is computed on any
    superset [SA] of the states of [S] where [A] holds. *)
Lemma st_implies_sound : forall {St : Type} (S SA : St -> Prop) (A P : St -> Prop) a p,
  status_sound S A a ->
  (forall x, S x -> A x -> SA x) ->
  status_sound SA P p ->
  status_sound S (fun x => A x -> P x) (st_implies a p).
Proof.
  intros St S SA A P a p Ha Hsub Hp.
  destruct a, p; simpl in *; auto;
    try (intros x Hx HA; exfalso; exact (Ha x Hx HA));
    try (intros x Hx HA; apply Hp; apply Hsub; assumption).
  intros x Hx Himp. apply (Hp x (Hsub x Hx (Ha x Hx))). apply Himp. apply Ha. exact Hx.
Qed.

(** Conversion from the [truth] of [FvalVerified]. *)
Definition of_truth (t : FvalSpec.truth) : status :=
  match t with
  | FvalSpec.True => STrue
  | FvalSpec.False => SFalse
  | FvalSpec.Unknown => SUnknown
  end.

(** Property statuses as the kernel consolidates them: a status emitted
    with hypotheses is only [Valid] when every hypothesis is. *)
Inductive consolidated : Type :=
| CValid
| CInvalid
| CUnknown
| CNone.

Record emission : Type := mk_emission {
  em_status : status;
  em_hyps : list bool
}.

Definition consolidate (e : option emission) : consolidated :=
  match e with
  | None => CNone
  | Some em =>
      match em_status em with
      | STrue => if forallb (fun h => h) (em_hyps em) then CValid else CUnknown
      | SFalse => CInvalid
      | SUnknown => CUnknown
      end
  end.

Lemma consolidate_valid : forall em,
  consolidate (Some em) = CValid ->
  em_status em = STrue /\ forallb (fun h => h) (em_hyps em) = true.
Proof.
  intros [s hs]; unfold consolidate; simpl.
  destruct s; try discriminate.
  destruct (forallb _ hs) eqn:E; [auto | discriminate].
Qed.
