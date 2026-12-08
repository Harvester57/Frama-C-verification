(** * EvaEvalMonad: [Eval] monads, flagged values and alarm emission

    Faithful model of
    - [plugins/eva/src/eval.ml:33-45]: ['a or_bottom], ['t evaluated =
      't or_bottom * Alarmset.t], [>>=] (alarms accumulated with
      [Alarmset.combine]), [>>=:];
    - [eval.ml] flagged values [{v; initialized; escaping}];
    - [engine/evaluation.ml:168] [close_dereference_alarms] and
      [evaluation.ml:185] [indeterminate_copy] (copy mode,
      [-eva-warn-copy-indeterminate] disabled);
    - [domains/domain_product.ml:59-60]: the alarms of a product of domains
      are the [Alarmset.inter] of the domains' alarms, [`Inconsistent]
      giving [(`Bottom, Alarmset.none)];
    - the two emission formulas of [engine/evaluation.ml]:
      compound expressions (:886)
        [Emitted(e) = inter (Fwd e) (inter_d extract_expr_d e)]
      and lvalues (:1139-1153)
        [Emitted(lv) = combine (Loc lv) (close lv (inter_d extract_lval_d lv))]
      where only the [Dangling lv] / [Uninitialized lv] statuses come from
      the domains.

    Main results: [bind_sound], [product_sound], [emitted_expr_sound],
    [emitted_lval_sound] (every formula is sound when every domain returns a
    sound alarmset) and [indeterminate_copy_sound] (the copy flags are sound
    when the domains' dereference statuses are). *)

From Stdlib Require Import ZArith Bool List.
From EvaGlueVerified Require Import EvaGlueTypes EvaAlarmset.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Monads (eval.ml:33-45)                                                    *)
(* ========================================================================= *)

Inductive or_bottom (A : Type) : Type := Bottom | Value (x : A).
Arguments Bottom {A}.
Arguments Value {A} x.

Definition evaluated (A : Type) : Type := (or_bottom A * EvaAlarmset.t)%type.

Definition ev_bind {A B : Type} (e : evaluated A) (f : A -> evaluated B) : evaluated B :=
  match e with
  | (Bottom, a) => (Bottom, a)
  | (Value x, a) => let (y, a') := f x in (y, combine a a')
  end.

Definition ev_map {A B : Type} (f : A -> B) (e : evaluated A) : evaluated B :=
  match e with
  | (Bottom, a) => (Bottom, a)
  | (Value x, a) => (Value (f x), a)
  end.

(** [>>-] on [or_bottom]. *)
Definition ob_bind {A B : Type} (x : or_bottom A) (f : A -> or_bottom B) : or_bottom B :=
  match x with Bottom => Bottom | Value v => f v end.

Lemma ev_bind_bottom : forall A B a (f : A -> evaluated B), ev_bind (Bottom, a) f = (Bottom, a).
Proof. reflexivity. Qed.

Lemma ev_map_alarms : forall A B (f : A -> B) e, snd (ev_map f e) = snd e.
Proof. intros A B f [[|x] a]; reflexivity. Qed.

Lemma ob_bind_assoc : forall A B C (x : or_bottom A) (f : A -> or_bottom B) (g : B -> or_bottom C),
  ob_bind (ob_bind x f) g = ob_bind x (fun v => ob_bind (f v) g).
Proof. intros A B C [|v] f g; reflexivity. Qed.

(** Left identity holds only up to the closedness of the alarms of [f]:
    [return x >>= f] closes an [AllBut] alarmset of [f x]
    ([combine none all = none], alarmset.ml:145). *)
Lemma ev_bind_return_just : forall A B (x : A) (f : A -> evaluated B) m y,
  f x = (y, Just m) -> forall a, find a (snd (ev_bind (Value x, none) f)) = find a (Just m).
Proof.
  intros A B x f m y H a. simpl. rewrite H. simpl.
  unfold combine. destruct (merge true status_inter none (Just m)) as [s|] eqn:E.
  - pose proof (find_merge _ _ _ _ _ a inter_defaults_ok E) as F. unfold merge_val in F.
    simpl in F. destruct (find_m a m) as [p|] eqn:Fm; unfold find at 2; simpl; rewrite Fm.
    + congruence.
    + cbv [merge_default merge_closed status_inter default none] in F. congruence.
  - exfalso. unfold merge in E. destruct (forallb _ _) eqn:Fa; [discriminate|].
    apply Bool.not_true_iff_false in Fa. apply Fa, forallb_forall. intros k _.
    unfold merge_val; simpl. destruct (find_m k m); reflexivity.
Qed.

Section Sound.
  Variable V W : alarm -> Prop.

  Theorem bind_sound : forall A B (e : evaluated A) (f : A -> evaluated B),
    sound V W (snd e) -> (forall x, sound V W (snd (f x))) -> sound V W (snd (ev_bind e f)).
  Proof.
    intros A B [[|x] a] f He Hf; simpl in *; auto.
    specialize (Hf x). destruct (f x) as [y a']. simpl in *. apply combine_sound; auto.
  Qed.

  (* ======================================================================= *)
  (* Product of domains (domain_product.ml:59-60)                            *)
  (* ======================================================================= *)

  Definition product_alarms (a1 a2 : EvaAlarmset.t) : bool * EvaAlarmset.t :=
    match inter a1 a2 with Some a => (true, a) | None => (false, none) end.

  (** The boolean is [false] when the product returns [`Bottom]: never for
      sound domains on a point some concrete state reaches. *)
  Theorem product_sound : forall a1 a2, (forall a, W a -> V a) -> sound V W a1 -> sound V W a2 ->
    exists s, product_alarms a1 a2 = (true, s) /\ sound V W s.
  Proof.
    intros a1 a2 HWV H1 H2. unfold product_alarms. destruct (inter a1 a2) as [s|] eqn:E.
    - exists s; split; [reflexivity|eapply inter_sound; [exact H1|exact H2|exact E]].
    - exfalso; exact (inter_consistent V W a1 a2 HWV H1 H2 E).
  Qed.

  Definition inter_list (l : list EvaAlarmset.t) : option EvaAlarmset.t :=
    fold_right (fun s acc => match acc with Some r => inter s r | None => None end) (Some all) l.

  Theorem inter_list_sound : forall l r, Forall (sound V W) l -> inter_list l = Some r -> sound V W r.
  Proof.
    intros l; induction l as [|s l IH]; intros r Hl E; simpl in E.
    - injection E as <-; apply all_sound.
    - inversion Hl; subst. destruct (inter_list l) as [r'|] eqn:E'; [|discriminate].
      eapply inter_sound; [eassumption|apply IH; [eassumption|reflexivity]|exact E].
  Qed.

  Theorem inter_list_consistent : forall l, (forall a, W a -> V a) ->
    Forall (sound V W) l -> inter_list l <> None.
  Proof.
    intros l HWV; induction l as [|s l IH]; intros Hl; simpl; [discriminate|].
    inversion Hl as [|s' l' Hs Hl']; subst.
    destruct (inter_list l) as [r|] eqn:E; [|exfalso; apply IH; auto].
    assert (Sr : sound V W r) by (eapply inter_list_sound; [exact Hl'|exact E]).
    exact (inter_consistent V W s r HWV Hs Sr).
  Qed.
End Sound.

(* ========================================================================= *)
(* Dereference alarms, flagged values, indeterminate copy                    *)
(* ========================================================================= *)

Definition dangling (lv : Z) : alarm := mk_alarm KDangling lv.
Definition uninit (lv : Z) : alarm := mk_alarm KUninit lv.

(** The two alarms whose status only the domains decide. *)
Definition is_deref (lv : Z) (a : alarm) : bool := alarm_eqb a (dangling lv) || alarm_eqb a (uninit lv).

(** [close_dereference_alarms] (evaluation.ml:168). *)
Definition close_deref (lv : Z) (s : EvaAlarmset.t) : EvaAlarmset.t :=
  set (dangling lv) (find (dangling lv) s) (set (uninit lv) (find (uninit lv) s) none).

Lemma dangling_uninit_diff : forall lv, alarm_eqb (dangling lv) (uninit lv) = false.
Proof. reflexivity. Qed.

Lemma find_close_deref : forall lv s a,
  find a (close_deref lv s) = if is_deref lv a then find a s else STrue.
Proof.
  intros lv s a. unfold close_deref, is_deref.
  destruct (alarm_eqb a (dangling lv)) eqn:E1.
  - apply alarm_eqb_spec in E1; subst. apply find_set_same.
  - rewrite find_set_other by exact E1. simpl.
    destruct (alarm_eqb a (uninit lv)) eqn:E2.
    + apply alarm_eqb_spec in E2; subst. apply find_set_same.
    + rewrite find_set_other by exact E2. reflexivity.
Qed.

Record flagged (A : Type) : Type := { fv : or_bottom A; finit : bool; fesc : bool }.
Arguments fv {A}. Arguments finit {A}. Arguments fesc {A}.

(** [indeterminate_copy] (evaluation.ml:185): the copy flags are read off
    the dereference statuses, which are then removed from the alarms. *)
Definition indeterminate_copy {A : Type} (lv : Z) (v : or_bottom A) (s : EvaAlarmset.t)
  : flagged A * EvaAlarmset.t :=
  let init := status_eqb (find (uninit lv) s) STrue in
  let esc := negb (status_eqb (find (dangling lv) s) STrue) in
  ({| fv := v; finit := init; fesc := esc |},
   set (dangling lv) STrue (set (uninit lv) STrue s)).

(* ========================================================================= *)
(* Sound on a subset of alarms                                               *)
(* ========================================================================= *)

Section SoundOn.
  Variable V W : alarm -> Prop.

  Definition sound_on (P : alarm -> bool) (s : EvaAlarmset.t) : Prop :=
    forall a, P a = true -> status_sound V W (find a s) a.

  Definition keys_in (P : alarm -> bool) (s : EvaAlarmset.t) : Prop :=
    forall a st, find_m a (map_of s) = Some st -> P a = true.

  Definition is_just (s : EvaAlarmset.t) : Prop := exists m, s = Just m.

  Theorem close_deref_sound : forall lv s, sound_on (is_deref lv) s ->
    sound_on (is_deref lv) (close_deref lv s) /\ keys_in (is_deref lv) (close_deref lv s) /\
    is_just (close_deref lv s).
  Proof.
    intros lv s H. split; [|split].
    - intros a Ha. rewrite find_close_deref, Ha. apply H, Ha.
    - intros a st Hf. unfold is_deref.
      destruct (alarm_eqb a (dangling lv)) eqn:E1; [reflexivity|].
      destruct (alarm_eqb a (uninit lv)) eqn:E2; [reflexivity|]. exfalso.
      unfold close_deref, set in Hf.
      destruct (status_eqb (find (uninit lv) s) (default none)),
               (status_eqb (find (dangling lv) _) (default _));
        cbn [find_m remove_m map_of with_map none] in Hf;
        rewrite ?dangling_uninit_diff in Hf; cbn [find_m remove_m] in Hf;
        rewrite ?E1, ?E2 in Hf; discriminate.
    - unfold close_deref, set.
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      simpl; eexists; reflexivity.
  Qed.

  (** [combine] of two closed alarm maps, each sound on the family of
      alarms it binds. *)
  Theorem combine_sound_on : forall P1 P2 s1 s2,
    is_just s1 -> is_just s2 -> keys_in P1 s1 -> keys_in P2 s2 ->
    sound_on P1 s1 -> sound_on P2 s2 ->
    sound_on (fun a => P1 a || P2 a) (combine s1 s2).
  Proof.
    intros P1 P2 s1 s2 [m1 ->] [m2 ->] K1 K2 S1 S2 a Ha. unfold combine.
    destruct (merge true status_inter (Just m1) (Just m2)) as [s|] eqn:E; [|apply unknown_sound].
    pose proof (find_merge _ _ _ _ _ a inter_defaults_ok E) as F. unfold merge_val in F. simpl in F.
    destruct (find_m a m1) as [p1|] eqn:F1, (find_m a m2) as [p2|] eqn:F2.
    - pose proof (S1 a (K1 _ _ F1)) as T1; pose proof (S2 a (K2 _ _ F2)) as T2.
      unfold find in T1, T2; simpl in T1, T2; rewrite F1 in T1; rewrite F2 in T2.
      eapply status_inter_sound; [exact T1|exact T2|symmetry; exact F].
    - injection F as <-. pose proof (S1 a (K1 _ _ F1)) as T1.
      unfold find in T1; simpl in T1; rewrite F1 in T1; exact T1.
    - injection F as <-. pose proof (S2 a (K2 _ _ F2)) as T2.
      unfold find in T2; simpl in T2; rewrite F2 in T2; exact T2.
    - injection F as ->. cbv [merge_default merge_closed status_inter default].
      apply orb_prop in Ha as [Ha|Ha].
      + pose proof (S1 a Ha) as T1; unfold find in T1; simpl in T1; rewrite F1 in T1; exact T1.
      + pose proof (S2 a Ha) as T2; unfold find in T2; simpl in T2; rewrite F2 in T2; exact T2.
  Qed.

  (* ======================================================================= *)
  (* The two emission formulas of evaluation.ml                              *)
  (* ======================================================================= *)

  (** Compound expressions (evaluation.ml:886): forward alarms intersected
      with the product of the domains' [extract_expr] alarms;
      [`Inconsistent] gives [`Bottom] with [none]. *)
  Definition emitted_expr (fwd : EvaAlarmset.t) (doms : list EvaAlarmset.t) : bool * EvaAlarmset.t :=
    match inter_list doms with
    | Some d => match inter fwd d with Some r => (true, r) | None => (false, none) end
    | None => (false, none)
    end.

  (** Lvalues (evaluation.ml:1139-1153): location alarms combined with the
      dereference statuses of the domains' [extract_lval] product. *)
  Definition emitted_lval (lv : Z) (loc : EvaAlarmset.t) (doms : list EvaAlarmset.t)
    : bool * EvaAlarmset.t :=
    match inter_list doms with
    | Some d => (true, combine loc (close_deref lv d))
    | None => (false, none)
    end.

  Theorem emitted_expr_sound : forall fwd doms, (forall a, W a -> V a) ->
    sound V W fwd -> Forall (sound V W) doms ->
    exists r, emitted_expr fwd doms = (true, r) /\ sound V W r.
  Proof.
    intros fwd doms HWV Hf Hd. unfold emitted_expr.
    destruct (inter_list doms) as [d|] eqn:E; [|exfalso; exact (inter_list_consistent V W doms HWV Hd E)].
    assert (Sd : sound V W d) by (eapply inter_list_sound; [exact Hd|exact E]).
    destruct (inter fwd d) as [r|] eqn:E2; [|exfalso; exact (inter_consistent V W fwd d HWV Hf Sd E2)].
    exists r; split; [reflexivity|eapply inter_sound; [exact Hf|exact Sd|exact E2]].
  Qed.

  Theorem emitted_lval_sound : forall lv loc doms, (forall a, W a -> V a) ->
    is_just loc -> keys_in (fun a => negb (is_deref lv a)) loc ->
    sound_on (fun a => negb (is_deref lv a)) loc -> Forall (sound V W) doms ->
    exists r, emitted_lval lv loc doms = (true, r) /\ sound V W r.
  Proof.
    intros lv loc doms HWV Hj Hk Hl Hd. unfold emitted_lval.
    destruct (inter_list doms) as [d|] eqn:E; [|exfalso; exact (inter_list_consistent V W doms HWV Hd E)].
    assert (Sd : sound V W d) by (eapply inter_list_sound; [exact Hd|exact E]).
    destruct (close_deref_sound lv d (fun a _ => Sd a)) as (C1 & C2 & C3).
    eexists; split; [reflexivity|]. intros a.
    apply (combine_sound_on _ (is_deref lv) loc (close_deref lv d) Hj C3 Hk C2 Hl C1 a).
    destruct (is_deref lv a); reflexivity.
  Qed.

  (** Copy mode: the escaping and initialization flags are sound when the
      domains' dereference statuses are. *)
  Theorem indeterminate_copy_sound : forall A lv (v : or_bottom A) s,
    status_sound V W (find (dangling lv) s) (dangling lv) ->
    status_sound V W (find (uninit lv) s) (uninit lv) ->
    let fl := fst (indeterminate_copy lv v s) in
    (V (dangling lv) -> fesc fl = true) /\ (V (uninit lv) -> finit fl = false).
  Proof.
    intros A lv v s [D _] [U _] fl. subst fl; simpl. split; intros Hv.
    - destruct (find (dangling lv) s); simpl; auto. exfalso; apply (D eq_refl Hv).
    - destruct (find (uninit lv) s); simpl; auto. exfalso; apply (U eq_refl Hv).
  Qed.
End SoundOn.
