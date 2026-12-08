(** * EvaGlueTypes: alarms, statuses and alarm maps of Frama-C Eva

    Faithful model of [plugins/eva/src/alarmset.ml:42-63] (Frama-C
    35.0~~dev, commit 438c6df4c2):
    - [status] is [Abstract_interp.truth] restricted to the three values an
      alarm map stores ([True], [False], [Unknown]);
    - an [alarm] is identified by its kind (the constructor of
      [Alarms.alarm]) and an integer naming the expression or lvalue it is
      about (Cil's [eid] / [vid] in the real analyzer);
    - an alarm map is an association list [alarm -> status]; its lookup
      returns the first binding.

    Everything here is closed under the global context and extractable. *)

From Stdlib Require Import ZArith Bool List.
Import ListNotations.
Open Scope Z_scope.

(** Alarm statuses (alarmset.ml:42). *)
Inductive status : Type := STrue | SFalse | SUnknown.

Definition status_eqb (a b : status) : bool :=
  match a, b with
  | STrue, STrue | SFalse, SFalse | SUnknown, SUnknown => true
  | _, _ => false
  end.

Lemma status_eqb_spec : forall a b, status_eqb a b = true <-> a = b.
Proof. intros [] []; simpl; split; congruence. Qed.

Lemma status_eq_dec : forall a b : status, {a = b} + {a <> b}.
Proof. decide equality. Qed.

(** Alarm kinds: the constructors of [Alarms.alarm] that matter to the
    glue (src/kernel/services/ast_data/alarms.mli). *)
Inductive alarm_kind : Type :=
  | KDangling        (** [!\dangling(&lv)]       (Dangling)              *)
  | KUninit          (** [\initialized(&lv)]     (Uninitialized)         *)
  | KValidRead       (** [\valid_read(lv)]       (Memory_access Read)    *)
  | KValidWrite      (** [\valid(lv)]            (Memory_access Write)   *)
  | KSignedOverflow  (** signed overflow         (Overflow Signed)       *)
  | KUnsignedOverflow(** unsigned overflow       (Overflow Unsigned)     *)
  | KSignedDowncast  (** signed downcast         (Overflow Signed_downcast) *)
  | KUnsignedDowncast(** unsigned downcast       (Overflow Unsigned_downcast) *)
  | KDivZero         (** division by zero        (Division_by_zero)      *)
  | KShift           (** invalid shift           (Invalid_shift)         *)
  | KPtrCmp          (** pointer comparison      (Pointer_comparison)    *)
  | KPtrDowncast     (** pointer downcast        (Overflow Pointer_downcast) *)
  | KSpecialFloat    (** NaN / infinite float    (Is_nan_or_infinite / Is_nan) *)
  | KInvalidPointer  (** invalid pointer arith.  (Invalid_pointer)       *)
  | KInvalidBool.    (** invalid _Bool           (Invalid_bool)          *)

Definition kind_code (k : alarm_kind) : Z :=
  match k with
  | KDangling => 0 | KUninit => 1 | KValidRead => 2 | KValidWrite => 3
  | KSignedOverflow => 4 | KUnsignedOverflow => 5 | KSignedDowncast => 6
  | KUnsignedDowncast => 7 | KDivZero => 8 | KShift => 9 | KPtrCmp => 10
  | KPtrDowncast => 11 | KSpecialFloat => 12 | KInvalidPointer => 13
  | KInvalidBool => 14
  end.

Lemma kind_code_inj : forall a b, kind_code a = kind_code b -> a = b.
Proof. intros [] []; simpl; congruence. Qed.

(** An alarm: a kind and the identifier of the expression or lvalue. *)
Record alarm : Type := mk_alarm { a_kind : alarm_kind; a_id : Z }.

Definition alarm_eqb (a b : alarm) : bool :=
  Z.eqb (kind_code (a_kind a)) (kind_code (a_kind b)) && Z.eqb (a_id a) (a_id b).

Lemma alarm_eqb_spec : forall a b, alarm_eqb a b = true <-> a = b.
Proof.
  intros [ka ia] [kb ib]; unfold alarm_eqb; simpl; rewrite andb_true_iff, !Z.eqb_eq; split.
  - intros [H1 H2]; apply kind_code_inj in H1; subst; reflexivity.
  - intros H; injection H as -> ->; split; reflexivity.
Qed.

Lemma alarm_eqb_refl : forall a, alarm_eqb a a = true.
Proof. intros a; apply alarm_eqb_spec; reflexivity. Qed.

Lemma alarm_eqb_sym : forall a b, alarm_eqb a b = alarm_eqb b a.
Proof.
  intros a b; destruct (alarm_eqb a b) eqn:E1, (alarm_eqb b a) eqn:E2; auto.
  - apply alarm_eqb_spec in E1; subst; rewrite alarm_eqb_refl in E2; discriminate.
  - apply alarm_eqb_spec in E2; subst; rewrite alarm_eqb_refl in E1; discriminate.
Qed.

(** Alarm maps ([Alarms.Map.t]) as association lists. *)
Definition amap := list (alarm * status).

Fixpoint find_m (a : alarm) (m : amap) : option status :=
  match m with
  | [] => None
  | (k, s) :: r => if alarm_eqb a k then Some s else find_m a r
  end.

Fixpoint remove_m (a : alarm) (m : amap) : amap :=
  match m with
  | [] => []
  | (k, s) :: r => if alarm_eqb a k then remove_m a r else (k, s) :: remove_m a r
  end.

Lemma find_remove_same : forall a m, find_m a (remove_m a m) = None.
Proof.
  intros a m; induction m as [|[k s] r IH]; simpl; auto.
  destruct (alarm_eqb a k) eqn:E; simpl; [exact IH|rewrite E; exact IH].
Qed.

Lemma find_remove_other : forall a b m, alarm_eqb b a = false -> find_m b (remove_m a m) = find_m b m.
Proof.
  intros a b m Hne; induction m as [|[k s] r IH]; simpl; auto.
  destruct (alarm_eqb a k) eqn:E; simpl.
  - apply alarm_eqb_spec in E; subst. rewrite Hne. exact IH.
  - rewrite IH; reflexivity.
Qed.

(** Keys of a map, in order (with possible repetitions). *)
Definition keys (m : amap) : list alarm := map fst m.

Lemma find_m_some_in : forall a m s, find_m a m = Some s -> existsb (alarm_eqb a) (keys m) = true.
Proof.
  intros a m s; induction m as [|[k t] r IH]; simpl; [discriminate|].
  destruct (alarm_eqb a k); simpl; auto.
Qed.

Lemma find_m_none_notin : forall a m, existsb (alarm_eqb a) (keys m) = false -> find_m a m = None.
Proof.
  intros a m; induction m as [|[k t] r IH]; simpl; auto.
  destruct (alarm_eqb a k); simpl; [discriminate|exact IH].
Qed.

(** Building a map from a key list and a pointwise entry function. *)
Fixpoint build (g : alarm -> option status) (ks : list alarm) : amap :=
  match ks with
  | [] => []
  | k :: r => match g k with Some s => (k, s) :: build g r | None => build g r end
  end.

Lemma find_build : forall g ks a,
  find_m a (build g ks) = if existsb (alarm_eqb a) ks then g a else None.
Proof.
  intros g ks a; induction ks as [|k r IH]; simpl; auto.
  destruct (alarm_eqb a k) eqn:E.
  - apply alarm_eqb_spec in E; subst k. destruct (g a) eqn:G; simpl.
    + rewrite alarm_eqb_refl; reflexivity.
    + rewrite IH. destruct (existsb (alarm_eqb a) r); auto.
  - simpl. destruct (g k); simpl; [rewrite E|]; exact IH.
Qed.
