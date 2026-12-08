(** * EvaAlarmset: the [Alarmset] lattice of Frama-C Eva and its soundness

    Faithful model of [plugins/eva/src/alarmset.ml] (35.0~~dev, 438c6df4c2):
    - [t = Just m | AllBut m] (:56): a missing alarm is [True] in a [Just]
      map and [Unknown] in an [AllBut] map;
    - [none = Just {}] (:62), [all = AllBut {}] (:63), [set] (:79) in normal
      form, [find] (:93), [singleton] (:73), [is_empty] (:100);
    - status [join] (:42) and [inter] (:48, [None] = [Inconsistent]);
    - [merge ~combine f] (:112-132) and its instances [union] (:134),
      [inter] (:141) and [combine] (:145), including the verbatim copy of
      one-sided entries in combine mode.

    Semantics.  An alarmset speaks about a set of concrete states reaching
    a program point.  [V a] means "some concrete state violates the
    property of alarm [a]" and [W a] "every concrete state violates it".
    A status is sound for [a] when [True] implies [~ V a] and [False]
    implies [W a]; an alarmset is sound when the status [find] returns for
    every alarm is.  Main results:
    - [none_sound_iff]: [none] is sound only when no alarm can be violated;
    - [all_sound]: [all] is always sound;
    - [union_sound], [inter_sound], [combine_sound]: the three merges
      preserve soundness (so the domain product is sound when each domain
      is: [EvaEvalMonad.product_sound]);
    - [inter_none_absorbs]: [inter s none = none] when [s] has no [False]
      entry; [inter_none_false_inconsistent]: [Inconsistent] when it has
      one.  These two facts are the mechanism of issue #198. *)

From Stdlib Require Import ZArith Bool List.
From EvaGlueVerified Require Import EvaGlueTypes.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Statuses                                                                  *)
(* ========================================================================= *)

Definition status_join (a b : status) : status :=
  match a, b with
  | STrue, STrue => STrue
  | SFalse, SFalse => SFalse
  | _, _ => SUnknown
  end.

(** [None] is [`Inconsistent]. *)
Definition status_inter (a b : status) : option status :=
  match a, b with
  | SUnknown, y => Some y
  | x, SUnknown => Some x
  | STrue, STrue => Some STrue
  | SFalse, SFalse => Some SFalse
  | _, _ => None
  end.

(* ========================================================================= *)
(* Alarm sets                                                                *)
(* ========================================================================= *)

Inductive t : Type := Just (m : amap) | AllBut (m : amap).

Definition default (s : t) : status :=
  match s with Just _ => STrue | AllBut _ => SUnknown end.

Definition map_of (s : t) : amap := match s with Just m | AllBut m => m end.

Definition with_map (s : t) (m : amap) : t :=
  match s with Just _ => Just m | AllBut _ => AllBut m end.

Definition none : t := Just [].
Definition all : t := AllBut [].

Definition find (a : alarm) (s : t) : status :=
  match find_m a (map_of s) with Some st => st | None => default s end.

(** [set] in normal form: [Just] stores no [True], [AllBut] no [Unknown]. *)
Definition set (a : alarm) (st : status) (s : t) : t :=
  let m := remove_m a (map_of s) in
  if status_eqb st (default s) then with_map s m else with_map s ((a, st) :: m).

Definition singleton (st : status) (a : alarm) : t :=
  match st with STrue => none | _ => Just [(a, st)] end.

Definition is_empty (s : t) : bool :=
  match s with AllBut _ => false | Just m => match m with [] => true | _ => false end end.

Lemma find_none : forall a, find a none = STrue.
Proof. reflexivity. Qed.

Lemma find_all : forall a, find a all = SUnknown.
Proof. reflexivity. Qed.

Lemma find_set_same : forall a st s, find a (set a st s) = st.
Proof.
  intros a st s; unfold set, find.
  destruct (status_eqb st (default s)) eqn:E.
  - apply status_eqb_spec in E; subst. destruct s; simpl; rewrite find_remove_same; reflexivity.
  - destruct s; simpl; rewrite alarm_eqb_refl; reflexivity.
Qed.

Lemma find_set_other : forall a b st s, alarm_eqb b a = false -> find b (set a st s) = find b s.
Proof.
  intros a b st s Hne; unfold set, find.
  destruct (status_eqb st (default s)); destruct s; simpl;
    try rewrite Hne; rewrite find_remove_other by exact Hne; reflexivity.
Qed.

Lemma find_singleton : forall st a b,
  find b (singleton st a) = if alarm_eqb b a then st else STrue.
Proof.
  intros st a b; destruct st; unfold singleton, find; simpl;
    destruct (alarm_eqb b a); reflexivity.
Qed.

(* ========================================================================= *)
(* merge ~combine f (alarmset.ml:112-132)                                    *)
(* ========================================================================= *)

Section Merge.
  Variable combine : bool.
  Variable f : status -> status -> option status.

  (** Result default: closed ([Just]) iff [f d1 d2 = True]. *)
  Definition merge_closed (s1 s2 : t) : bool :=
    match f (default s1) (default s2) with Some STrue => true | _ => false end.

  Definition merge_default (s1 s2 : t) : status :=
    if merge_closed s1 s2 then STrue else SUnknown.

  (** Pointwise status of the merge ([None] = inconsistent). *)
  Definition merge_val (s1 s2 : t) (a : alarm) : option status :=
    match find_m a (map_of s1), find_m a (map_of s2) with
    | Some p1, Some p2 => f p1 p2
    | Some p1, None => if combine then Some p1 else f p1 (default s2)
    | None, Some p2 => if combine then Some p2 else f (default s1) p2
    | None, None => Some (merge_default s1 s2)
    end.

  (** Stored entry: computed entries go through [return] (dropping the
      default of the result); one-sided entries in combine mode are kept
      verbatim. *)
  Definition merge_entry (s1 s2 : t) (a : alarm) : option status :=
    let ret := fun st => if status_eqb st (merge_default s1 s2) then None else Some st in
    match find_m a (map_of s1), find_m a (map_of s2) with
    | Some p1, Some p2 => match f p1 p2 with Some st => ret st | None => None end
    | Some p1, None =>
        if combine then Some p1 else match f p1 (default s2) with Some st => ret st | None => None end
    | None, Some p2 =>
        if combine then Some p2 else match f (default s1) p2 with Some st => ret st | None => None end
    | None, None => None
    end.

  Definition merge_keys (s1 s2 : t) : list alarm := keys (map_of s1) ++ keys (map_of s2).

  Definition merge (s1 s2 : t) : option t :=
    if forallb (fun a => match merge_val s1 s2 a with Some _ => true | None => false end)
               (merge_keys s1 s2)
    then
      let m := build (merge_entry s1 s2) (merge_keys s1 s2) in
      Some (if merge_closed s1 s2 then Just m else AllBut m)
    else None.
End Merge.

Definition union (s1 s2 : t) : t :=
  match merge false (fun a b => Some (status_join a b)) s1 s2 with Some s => s | None => all end.

Definition inter (s1 s2 : t) : option t := merge false status_inter s1 s2.

(** [combine] raises [Self.fatal] on inconsistency; the model returns [all]
    there (never reached on sound inputs, see [combine_consistent]). *)
Definition combine (s1 s2 : t) : t :=
  match merge true status_inter s1 s2 with Some s => s | None => all end.

(* ========================================================================= *)
(* Pointwise characterisation of merge                                       *)
(* ========================================================================= *)

Lemma default_cases : forall s, default s = STrue \/ default s = SUnknown.
Proof. intros []; simpl; auto. Qed.

Lemma find_with_closed : forall (b : bool) m a,
  find a (if b then Just m else AllBut m) =
  match find_m a m with Some st => st | None => if b then STrue else SUnknown end.
Proof. intros [] m a; reflexivity. Qed.

Lemma existsb_app_l : forall (g : alarm -> bool) l1 l2,
  existsb g l1 = true -> existsb g (l1 ++ l2) = true.
Proof. intros g l1 l2 H; rewrite existsb_app, H; reflexivity. Qed.

Lemma existsb_app_r : forall (g : alarm -> bool) l1 l2,
  existsb g l2 = true -> existsb g (l1 ++ l2) = true.
Proof. intros g l1 l2 H; rewrite existsb_app, H, orb_true_r; reflexivity. Qed.

Lemma forallb_existsb_eq : forall (p : alarm -> bool) l a,
  forallb p l = true -> existsb (alarm_eqb a) l = true -> p a = true.
Proof.
  intros p l a Hf He; induction l as [|k r IH]; simpl in *; [discriminate|].
  apply andb_prop in Hf as [Hk Hr]. apply orb_prop in He as [E|E]; auto.
  apply alarm_eqb_spec in E; subst; exact Hk.
Qed.

(** The default of the result is [f d1 d2], for defaults in {True, Unknown}
    and [f] returning [Some] on them. *)
Definition defaults_ok (f : status -> status -> option status) : Prop :=
  forall d1 d2, (d1 = STrue \/ d1 = SUnknown) -> (d2 = STrue \/ d2 = SUnknown) ->
    exists d, f d1 d2 = Some d /\ (d = STrue \/ d = SUnknown).

Lemma join_defaults_ok : defaults_ok (fun a b => Some (status_join a b)).
Proof. intros d1 d2 [->| ->] [->| ->]; simpl; eexists; (split; [reflexivity|auto]). Qed.

Lemma inter_defaults_ok : defaults_ok status_inter.
Proof. intros d1 d2 [->| ->] [->| ->]; simpl; eexists; (split; [reflexivity|auto]). Qed.

Lemma merge_default_eq : forall f s1 s2, defaults_ok f ->
  f (default s1) (default s2) = Some (merge_default f s1 s2).
Proof.
  intros f s1 s2 Hok. destruct (Hok (default s1) (default s2) (default_cases s1) (default_cases s2))
    as [d [Hd [-> | ->]]]; unfold merge_default, merge_closed; rewrite Hd; reflexivity.
Qed.

(** Every alarm of a consistent merge has the status [merge_val] gives. *)
Lemma find_merge : forall c f s1 s2 s a, defaults_ok f ->
  merge c f s1 s2 = Some s -> Some (find a s) = merge_val c f s1 s2 a.
Proof.
  intros c f s1 s2 s a Hok H. unfold merge in H.
  destruct (forallb _ _) eqn:Hall; [|discriminate]. injection H as <-.
  rewrite find_with_closed, find_build.
  assert (Hdef : (if merge_closed f s1 s2 then STrue else SUnknown) = merge_default f s1 s2)
    by reflexivity. rewrite Hdef.
  pose proof (merge_default_eq f s1 s2 Hok) as Hd.
  destruct (existsb (alarm_eqb a) (merge_keys s1 s2)) eqn:Hin.
  - pose proof (forallb_existsb_eq _ _ _ Hall Hin) as Hv. simpl in Hv.
    unfold merge_entry, merge_val in *. cbv zeta.
    set (d := merge_default f s1 s2) in *.
    assert (R : forall st, Some (match (if status_eqb st d then None else Some st) with
                                 | Some x => x | None => d end) = Some st).
    { intros st; destruct (status_eqb st d) eqn:Es; [apply status_eqb_spec in Es; subst|]; reflexivity. }
    destruct (find_m a (map_of s1)) as [p1|], (find_m a (map_of s2)) as [p2|].
    + destruct (f p1 p2) as [st|]; [apply R|discriminate].
    + destruct c; [reflexivity|]. destruct (f p1 (default s2)) as [st|]; [apply R|discriminate].
    + destruct c; [reflexivity|]. destruct (f (default s1) p2) as [st|]; [apply R|discriminate].
    + reflexivity.
  - unfold merge_entry, merge_val, merge_keys in *. rewrite existsb_app in Hin.
    apply orb_false_iff in Hin as [H1 H2].
    rewrite (find_m_none_notin a _ H1), (find_m_none_notin a _ H2). reflexivity.
Qed.

Lemma merge_val_nocombine : forall f s1 s2 a, defaults_ok f ->
  merge_val false f s1 s2 a = f (find a s1) (find a s2).
Proof.
  intros f s1 s2 a Hok. unfold merge_val, find.
  destruct (find_m a (map_of s1)), (find_m a (map_of s2)); auto.
  symmetry; apply merge_default_eq; exact Hok.
Qed.

Theorem find_union : forall a s1 s2, find a (union s1 s2) = status_join (find a s1) (find a s2).
Proof.
  intros a s1 s2. unfold union.
  destruct (merge false _ s1 s2) as [s|] eqn:E.
  - pose proof (find_merge _ _ _ _ _ a join_defaults_ok E) as H.
    rewrite merge_val_nocombine in H by exact join_defaults_ok. congruence.
  - exfalso. unfold merge in E.
    destruct (forallb _ _) eqn:F; [discriminate|].
    apply Bool.not_true_iff_false in F. apply F, forallb_forall. intros x _.
    rewrite merge_val_nocombine by exact join_defaults_ok. reflexivity.
Qed.

Theorem find_inter : forall a s1 s2 s, inter s1 s2 = Some s ->
  status_inter (find a s1) (find a s2) = Some (find a s).
Proof.
  intros a s1 s2 s H. pose proof (find_merge _ _ _ _ _ a inter_defaults_ok H) as E.
  rewrite merge_val_nocombine in E by exact inter_defaults_ok. congruence.
Qed.

(** [inter] is inconsistent exactly when some alarm is [True] on one side
    and [False] on the other (only alarms bound in a map can be [False]). *)
Lemma inter_none_inconsistent : forall s1 s2, inter s1 s2 = None ->
  exists a, status_inter (find a s1) (find a s2) = None.
Proof.
  intros s1 s2 H. unfold inter, merge in H.
  destruct (forallb _ _) eqn:F; [discriminate|].
  apply Bool.not_true_iff_false in F. rewrite forallb_forall in F.
  destruct (existsb (fun a => match merge_val false status_inter s1 s2 a with
                              | Some _ => false | None => true end) (merge_keys s1 s2)) eqn:Ex.
  - apply existsb_exists in Ex as [a [_ Ha]]. exists a.
    rewrite <- merge_val_nocombine by exact inter_defaults_ok.
    destruct (merge_val false status_inter s1 s2 a); [discriminate|reflexivity].
  - exfalso; apply F. intros x Hx.
    assert (Hn : existsb (fun a => match merge_val false status_inter s1 s2 a with
                                   | Some _ => false | None => true end) (merge_keys s1 s2) = true
            -> False) by (rewrite Ex; discriminate).
    destruct (merge_val false status_inter s1 s2 x) eqn:Ev; [reflexivity|].
    exfalso; apply Hn, existsb_exists. exists x; rewrite Ev; auto.
Qed.

(* ========================================================================= *)
(* Soundness                                                                 *)
(* ========================================================================= *)

Section Soundness.
  (** [V a]: some reaching concrete state violates [a]; [W a]: all do. *)
  Variable V W : alarm -> Prop.

  Definition status_sound (st : status) (a : alarm) : Prop :=
    (st = STrue -> ~ V a) /\ (st = SFalse -> W a).

  Definition sound (s : t) : Prop := forall a, status_sound (find a s) a.

  Lemma unknown_sound : forall a, status_sound SUnknown a.
  Proof. intros a; split; discriminate. Qed.

  Theorem all_sound : sound all.
  Proof. intros a; apply unknown_sound. Qed.

  Theorem none_sound_iff : sound none <-> forall a, ~ V a.
  Proof.
    split.
    - intros H a; apply (proj1 (H a)); reflexivity.
    - intros H a; split; [intros _; apply H|discriminate].
  Qed.

  Lemma join_sound : forall a x y, status_sound x a -> status_sound y a ->
    status_sound (status_join x y) a.
  Proof.
    intros a [] [] Hx Hy; simpl; auto using unknown_sound.
  Qed.

  Lemma status_inter_sound : forall a x y z, status_sound x a -> status_sound y a ->
    status_inter x y = Some z -> status_sound z a.
  Proof.
    intros a [] [] z Hx Hy H; simpl in H; try discriminate; injection H as <-; auto.
  Qed.

  Theorem union_sound : forall s1 s2, sound s1 -> sound s2 -> sound (union s1 s2).
  Proof. intros s1 s2 H1 H2 a; rewrite find_union; apply join_sound; auto. Qed.

  Theorem inter_sound : forall s1 s2 s, sound s1 -> sound s2 -> inter s1 s2 = Some s -> sound s.
  Proof.
    intros s1 s2 s H1 H2 E a. eapply status_inter_sound; [apply H1|apply H2|].
    apply find_inter; exact E.
  Qed.

  (** [combine]: one-sided entries keep their (sound) status, the others are
      intersected. *)
  Theorem combine_sound : forall s1 s2, sound s1 -> sound s2 -> sound (combine s1 s2).
  Proof.
    intros s1 s2 H1 H2 a. unfold combine.
    destruct (merge true status_inter s1 s2) as [s|] eqn:E; [|apply all_sound].
    pose proof (find_merge _ _ _ _ _ a inter_defaults_ok E) as F.
    unfold merge_val in F.
    pose proof (H1 a) as S1; pose proof (H2 a) as S2. unfold find in S1, S2.
    destruct (find_m a (map_of s1)) as [p1|], (find_m a (map_of s2)) as [p2|].
    - eapply status_inter_sound; [exact S1|exact S2|congruence].
    - injection F as ->; exact S1.
    - injection F as ->; exact S2.
    - injection F as ->. unfold merge_default, merge_closed.
      destruct (status_inter (default s1) (default s2)) as [[]|] eqn:Ed;
        try apply unknown_sound.
      eapply status_inter_sound; [exact S1|exact S2|exact Ed].
  Qed.

  (** A [False] status is never contradicted by a [True] one when both
      sources are sound and some state reaches the point ([W a -> V a]). *)
  Theorem inter_consistent : forall s1 s2, (forall a, W a -> V a) ->
    sound s1 -> sound s2 -> inter s1 s2 <> None.
  Proof.
    intros s1 s2 HWV H1 H2 E. apply inter_none_inconsistent in E as [a Ha].
    destruct (H1 a) as [T1 F1], (H2 a) as [T2 F2].
    destruct (find a s1), (find a s2); simpl in Ha; try discriminate.
    - apply (T1 eq_refl), HWV, F2; reflexivity.
    - apply (T2 eq_refl), HWV, F1; reflexivity.
  Qed.

  (** [combine] never hits its inconsistent ([Self.fatal]) branch on sound
      inputs when some state reaches the point. *)
  Theorem combine_consistent : forall s1 s2, (forall a, W a -> V a) ->
    sound s1 -> sound s2 -> merge true status_inter s1 s2 <> None.
  Proof.
    intros s1 s2 HWV H1 H2 E. unfold merge in E.
    destruct (forallb _ _) eqn:F; [discriminate|].
    apply Bool.not_true_iff_false in F. apply F, forallb_forall. intros a _.
    unfold merge_val. pose proof (H1 a) as [T1 F1]. pose proof (H2 a) as [T2 F2].
    unfold find in T1, F1, T2, F2.
    destruct (find_m a (map_of s1)) as [p1|], (find_m a (map_of s2)) as [p2|]; try reflexivity.
    destruct p1, p2; try reflexivity; exfalso.
    - apply (T1 eq_refl), HWV, F2; reflexivity.
    - apply (T2 eq_refl), HWV, F1; reflexivity.
  Qed.
End Soundness.

(* ========================================================================= *)
(* The #198 mechanism: [none] absorbs every other source                     *)
(* ========================================================================= *)

Theorem inter_none_absorbs : forall s r, inter s none = Some r -> forall a, find a r = STrue.
Proof.
  intros s r H a. pose proof (find_inter a _ _ _ H) as E. rewrite find_none in E.
  destruct (find a s); simpl in E; congruence.
Qed.

Theorem inter_none_false_inconsistent : forall s a, find a s = SFalse -> inter s none = None.
Proof.
  intros s a Hf. destruct (inter s none) as [r|] eqn:E; [|reflexivity].
  pose proof (find_inter a _ _ _ E) as F. rewrite Hf, find_none in F. discriminate.
Qed.

Theorem inter_all_neutral : forall s r, inter s all = Some r -> forall a, find a r = find a s.
Proof.
  intros s r H a. pose proof (find_inter a _ _ _ H) as E. rewrite find_all in E.
  destruct (find a s); simpl in E; congruence.
Qed.

Theorem inter_all_defined : forall s, inter s all <> None.
Proof.
  intros s E. apply inter_none_inconsistent in E as [a Ha].
  rewrite find_all in Ha. destruct (find a s); discriminate.
Qed.

(** [combine none all = none]: [all] contributes nothing to a closed side
    (alarmset.ml:145). *)
Theorem combine_none_all : forall a, find a (combine none all) = STrue.
Proof. reflexivity. Qed.
