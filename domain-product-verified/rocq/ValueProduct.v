(** * ValueProduct: reduced product of abstract values, [narrow_any_truth],
    and the cross-value reduction of [Abstractions.Reducer].

    Upstream (Frama-C 34.0~beta, plugins/eva/src):
    - [values/value_product.ml]: [Value_product.Make] (pointwise lattice,
      [narrow] through both sides, [narrow_any_truth] for the [assume_*]
      answers, [reduce] for backward propagators);
    - [engine/abstractions.ml:841-866]: [Reducer] applying the registered
      cross-value reductions (here cvalue intervals x signs);
    - [values/value_lift.ml] / [domains/domain_lift.ml] conversions
      ([extend] / [restrict]) are in [DomainModeLift].

    Instances: [vd_ival] (the cvalue integer component, reusing
    [IvalVerified]'s [itv], [gamma], [join], [narrow] and their soundness
    theorems read-only) and [vd_sign] ([Sign_value]). *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice.
From DomainProductVerified Require Import ProductTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Polymorphic product operators (extracted)                      *)
(** ========================================================================= *)

Definition vp_join {A B : Type} (j1 : A -> A -> A) (j2 : B -> B -> B)
    (x y : A * B) : A * B :=
  (j1 (fst x) (fst y), j2 (snd x) (snd y)).

Definition vp_narrow {A B : Type} (n1 : A -> A -> option A) (n2 : B -> B -> option B)
    (x y : A * B) : option (A * B) :=
  match n1 (fst x) (fst y), n2 (snd x) (snd y) with
  | Some l, Some r => Some (l, r)
  | _, _ => None
  end.

Definition vp_eqb {A B : Type} (e1 : A -> A -> bool) (e2 : B -> B -> bool)
    (x y : A * B) : bool :=
  e1 (fst x) (fst y) && e2 (snd x) (snd y).

(** [Value_product.Make] as a [ValDom]. *)
Definition vprod (V1 V2 : ValDom) : ValDom :=
  mk_valdom (vt V1 * vt V2)
    (fun p x => vg V1 (fst p) x /\ vg V2 (snd p) x)
    (vtop V1, vtop V2)
    (vp_join (vjoin V1) (vjoin V2))
    (vp_narrow (vnarrow V1) (vnarrow V2))
    (vp_eqb (veqb V1) (veqb V2))
    (vp_eqb (vincl V1) (vincl V2)).

Theorem vprod_ok : forall V1 V2, ValDomOk V1 -> ValDomOk V2 -> ValDomOk (vprod V1 V2).
Proof.
  intros V1 V2 H1 H2. constructor; simpl.
  - intros x. split; [apply (vok_top V1 H1) | apply (vok_top V2 H2)].
  - intros [a1 a2] [b1 b2] x [Ha Hb]. unfold vp_join. simpl.
    split; [apply (vok_join_l V1 H1); exact Ha | apply (vok_join_l V2 H2); exact Hb].
  - intros [a1 a2] [b1 b2] x [Ha Hb]. unfold vp_join. simpl.
    split; [apply (vok_join_r V1 H1); exact Ha | apply (vok_join_r V2 H2); exact Hb].
  - intros [a1 a2] [b1 b2] x [Ha1 Ha2] [Hb1 Hb2]. unfold vp_narrow. simpl in *.
    destruct (vok_narrow V1 H1 a1 b1 x Ha1 Hb1) as [r1 [E1 Hr1]].
    destruct (vok_narrow V2 H2 a2 b2 x Ha2 Hb2) as [r2 [E2 Hr2]].
    rewrite E1, E2. exists (r1, r2). split; [reflexivity | split; assumption].
  - intros [a1 a2] [b1 b2] E. unfold vp_eqb in E. simpl in E.
    apply andb_true_iff in E. destruct E as [E1 E2].
    rewrite (vok_eqb V1 H1 _ _ E1), (vok_eqb V2 H2 _ _ E2). reflexivity.
  - intros [a1 a2] [b1 b2] x E [Ha1 Ha2]. unfold vp_eqb in E. simpl in *.
    apply andb_true_iff in E. destruct E as [E1 E2].
    split; [exact (vok_incl V1 H1 _ _ _ E1 Ha1) | exact (vok_incl V2 H2 _ _ _ E2 Ha2)].
Qed.

Theorem vprod_narrow_none_disjoint : forall V1 V2, ValDomOk V1 -> ValDomOk V2 ->
  forall a b, vnarrow (vprod V1 V2) a b = None ->
  forall x, vg (vprod V1 V2) a x -> vg (vprod V1 V2) b x -> False.
Proof.
  intros V1 V2 H1 H2 a b Hn x Ha Hb.
  destruct (vok_narrow _ (vprod_ok V1 V2 H1 H2) a b x Ha Hb) as [r [E _]].
  congruence.
Qed.

(** ========================================================================= *)
(** Section 2: [narrow_any_truth] (value_product.ml:16-35)                    *)
(** ========================================================================= *)

Inductive truth (A : Type) : Type :=
| TUnreachable : truth A
| TFalse : truth A
| TUnknown : A -> truth A
| TTrueReduced : A -> truth A
| TTrue : truth A.

Arguments TUnreachable {A}.
Arguments TFalse {A}.
Arguments TUnknown {A} _.
Arguments TTrueReduced {A} _.
Arguments TTrue {A}.

(** Soundness of an [assume_*] answer [t] for the value [v] and the
    assumed concrete property [P]. *)
Definition truth_ok {A : Type} (g : A -> Z -> Prop) (v : A) (P : Z -> Prop)
    (t : truth A) : Prop :=
  match t with
  | TUnreachable => forall x, g v x -> False
  | TFalse => forall x, g v x -> ~ P x
  | TUnknown v' => forall x, g v x -> P x -> g v' x
  | TTrueReduced v' => (forall x, g v x -> P x) /\ (forall x, g v x -> g v' x)
  | TTrue => forall x, g v x -> P x
  end.

Definition narrow_any_truth {A B C : Type} (combine : A -> B -> C)
    (x : A * truth A) (y : B * truth B) : truth C :=
  let v1 := fst x in
  let t1 := snd x in
  let v2 := fst y in
  let t2 := snd y in
  match t1, t2 with
  | TUnreachable, _ | _, TUnreachable => TUnreachable
  | (TTrue | TTrueReduced _), TFalse => TUnreachable
  | TFalse, (TTrue | TTrueReduced _) => TUnreachable
  | TFalse, _ | _, TFalse => TFalse
  | TUnknown a, TUnknown b => TUnknown (combine a b)
  | (TUnknown a | TTrueReduced a), TTrue => TTrueReduced (combine a v2)
  | TTrue, (TUnknown b | TTrueReduced b) => TTrueReduced (combine v1 b)
  | TUnknown a, TTrueReduced b
  | TTrueReduced a, TUnknown b
  | TTrueReduced a, TTrueReduced b => TTrueReduced (combine a b)
  | TTrue, TTrue => TTrue
  end.

Definition narrow_truth {A B : Type} (x : A * truth A) (y : B * truth B) : truth (A * B) :=
  narrow_any_truth (fun l r => (l, r)) x y.

Definition pair_g {A B : Type} (g1 : A -> Z -> Prop) (g2 : B -> Z -> Prop)
    (p : A * B) (x : Z) : Prop := g1 (fst p) x /\ g2 (snd p) x.

Theorem narrow_truth_sound : forall (A B : Type) (g1 : A -> Z -> Prop) (g2 : B -> Z -> Prop)
    (P : Z -> Prop) (v1 : A) (t1 : truth A) (v2 : B) (t2 : truth B),
  truth_ok g1 v1 P t1 -> truth_ok g2 v2 P t2 ->
  truth_ok (pair_g g1 g2) (v1, v2) P (narrow_truth (v1, t1) (v2, t2)).
Proof.
  intros A B g1 g2 P v1 t1 v2 t2 H1 H2.
  unfold narrow_truth, narrow_any_truth, pair_g; simpl.
  destruct t1 as [| | a | a |], t2 as [| | b | b |]; simpl in *;
    firstorder.
Qed.

(** The answer is never [TTrue] when one side answers [TFalse]. *)
Theorem narrow_truth_false_wins : forall (A B : Type) (v1 : A) (t1 : truth A) (v2 : B),
  match narrow_truth (v1, t1) (v2, @TFalse B) with
  | TTrue | TTrueReduced _ | TUnknown _ => False
  | TFalse | TUnreachable => True
  end.
Proof. intros A B v1 [| | a | a |] v2; simpl; exact I. Qed.

(** ========================================================================= *)
(** Section 3: [vd_ival]: the cvalue integer component over [IvalVerified]    *)
(** ========================================================================= *)

Definition itv := IvalSpec.itv.

Definition ival_g (t : itv) (x : Z) : Prop := IvalSpec.wf t /\ IvalSpec.gamma t x.

Definition ival_narrow (a b : itv) : option itv :=
  match IvalLattice.narrow a b with
  | IvalSpec.Bottom => None
  | IvalSpec.Value t => Some t
  end.

Definition ival_incl (a b : itv) : bool :=
  IvalSpec.itv_eqb a b || IvalSpec.itv_eqb b IvalSpec.top.

(** Decidable well-formedness of an [itv]. *)
Definition ival_wfb (t : itv) : bool :=
  (0 <? IvalSpec.modu t) &&
  (0 <=? IvalSpec.rem t) && (IvalSpec.rem t <? IvalSpec.modu t) &&
  (match IvalSpec.min t with
   | None => true
   | Some a => Z.eqb (Z.modulo a (IvalSpec.modu t)) (IvalSpec.rem t)
   end) &&
  (match IvalSpec.max t with
   | None => true
   | Some b => Z.eqb (Z.modulo b (IvalSpec.modu t)) (IvalSpec.rem t)
   end) &&
  (match IvalSpec.min t, IvalSpec.max t with
   | Some a, Some b => a <=? b
   | _, _ => true
   end).

Lemma ival_wfb_spec : forall t, ival_wfb t = true <-> IvalSpec.wf t.
Proof.
  intros [mn mx r m]. unfold ival_wfb, IvalSpec.wf; simpl.
  rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le, Z.ltb_lt.
  destruct mn as [a|], mx as [b|];
    rewrite ?Z.eqb_eq, ?Z.leb_le; simpl; tauto.
Qed.

Definition ival_join (a b : itv) : itv :=
  if ival_wfb a && ival_wfb b then IvalLattice.join a b else IvalSpec.top.

Definition vd_ival : ValDom :=
  mk_valdom itv ival_g IvalSpec.top ival_join ival_narrow IvalSpec.itv_eqb ival_incl.

Lemma ival_top_g : forall x, ival_g IvalSpec.top x.
Proof. intros x. split; [exact IvalSpec.top_wf | exact (IvalSpec.top_sound x)]. Qed.

Lemma ival_join_g : forall a b x, (ival_g a x \/ ival_g b x) -> ival_g (ival_join a b) x.
Proof.
  intros a b x H. unfold ival_join.
  destruct (ival_wfb a) eqn:Ea, (ival_wfb b) eqn:Eb; simpl; try apply ival_top_g.
  apply ival_wfb_spec in Ea. apply ival_wfb_spec in Eb.
  split; [exact (IvalLattice.join_wf a b Ea Eb) |].
  apply IvalLattice.join_sound; [exact Ea | exact Eb |].
  destruct H as [[_ H] | [_ H]]; [left | right]; exact H.
Qed.

Theorem vd_ival_ok : ValDomOk vd_ival.
Proof.
  constructor; simpl.
  - exact ival_top_g.
  - intros a b x H. apply ival_join_g. left. exact H.
  - intros a b x H. apply ival_join_g. right. exact H.
  - intros a b x [Wa Ha] [Wb Hb]. unfold ival_narrow.
    destruct (IvalLattice.narrow_sound a b Wa Wb x Ha Hb) as [t [E Ht]].
    rewrite E. exists t. split; [reflexivity |].
    split; [exact (IvalLattice.narrow_wf a b t Wa Wb E) | exact Ht].
  - exact IvalLattice.itv_eqb_eq.
  - intros a b x E Ha. unfold ival_incl in E. apply orb_true_iff in E.
    destruct E as [E | E]; apply IvalLattice.itv_eqb_eq in E; subst; [exact Ha | apply ival_top_g].
Qed.

(** Interval of one exact constant and of a closed range. *)
Definition ival_const (n : Z) : itv := IvalSpec.inject_singleton n.

Lemma ival_const_g : forall n, ival_g (ival_const n) n.
Proof.
  intros n. unfold ival_const, IvalSpec.inject_singleton, ival_g, IvalSpec.wf,
    IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
  rewrite !Z.mod_1_r. repeat split; lia.
Qed.

Definition ival_range (lo hi : option Z) : itv := IvalSpec.inject_range lo hi.

Lemma ival_range_wf : forall lo hi,
  (match lo, hi with Some a, Some b => a <= b | _, _ => True end) ->
  IvalSpec.wf (ival_range lo hi).
Proof.
  intros lo hi H. unfold ival_range, IvalSpec.inject_range, IvalSpec.wf; simpl.
  destruct lo as [a|], hi as [b|]; rewrite ?Z.mod_1_r; repeat split; try lia; exact H.
Qed.

Lemma ival_range_gamma : forall lo hi x,
  IvalSpec.bound_le lo x -> IvalSpec.bound_ge hi x -> IvalSpec.gamma (ival_range lo hi) x.
Proof.
  intros lo hi x Hl Hh. unfold ival_range, IvalSpec.inject_range, IvalSpec.gamma; simpl.
  rewrite Z.mod_1_r. repeat split; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: [vd_sign]: [Sign_value] (values/sign_value.ml)                 *)
(** ========================================================================= *)

Record sign : Type := mk_sign { s_neg : bool; s_zero : bool; s_pos : bool }.

Definition sign_g (s : sign) (x : Z) : Prop :=
  (x < 0 -> s_neg s = true) /\ (x = 0 -> s_zero s = true) /\ (0 < x -> s_pos s = true).

Definition sign_top : sign := mk_sign true true true.

Definition sign_join (a b : sign) : sign :=
  mk_sign (s_neg a || s_neg b) (s_zero a || s_zero b) (s_pos a || s_pos b).

Definition sign_narrow (a b : sign) : option sign :=
  let r := mk_sign (s_neg a && s_neg b) (s_zero a && s_zero b) (s_pos a && s_pos b) in
  if s_neg r || s_zero r || s_pos r then Some r else None.

Definition sign_eqb (a b : sign) : bool :=
  Bool.eqb (s_neg a) (s_neg b) && Bool.eqb (s_zero a) (s_zero b) && Bool.eqb (s_pos a) (s_pos b).

Definition sign_incl (a b : sign) : bool :=
  implb (s_neg a) (s_neg b) && implb (s_zero a) (s_zero b) && implb (s_pos a) (s_pos b).

Definition vd_sign : ValDom :=
  mk_valdom sign sign_g sign_top sign_join sign_narrow sign_eqb sign_incl.

Theorem vd_sign_ok : ValDomOk vd_sign.
Proof.
  constructor; simpl.
  - intros x. unfold sign_g, sign_top; simpl. repeat split.
  - intros [n1 z1 p1] [n2 z2 p2] x [Hn [Hz Hp]]. unfold sign_g, sign_join; simpl in *.
    repeat split; intro H;
      first [rewrite (Hn H) | rewrite (Hz H) | rewrite (Hp H)]; reflexivity.
  - intros [n1 z1 p1] [n2 z2 p2] x [Hn [Hz Hp]]. unfold sign_g, sign_join; simpl in *.
    repeat split; intro H;
      first [rewrite (Hn H) | rewrite (Hz H) | rewrite (Hp H)]; apply orb_true_r.
  - intros [n1 z1 p1] [n2 z2 p2] x [Hn1 [Hz1 Hp1]] [Hn2 [Hz2 Hp2]].
    unfold sign_narrow, sign_g; simpl in *.
    destruct (Z.lt_trichotomy x 0) as [Hx | [Hx | Hx]];
      [ pose proof (Hn1 Hx); pose proof (Hn2 Hx)
      | pose proof (Hz1 Hx); pose proof (Hz2 Hx)
      | pose proof (Hp1 Hx); pose proof (Hp2 Hx) ];
      destruct n1, z1, p1, n2, z2, p2; simpl in *; try discriminate;
      eexists; (split; [reflexivity |]); simpl; repeat split; intro; try lia; reflexivity.
  - intros [n1 z1 p1] [n2 z2 p2] E. unfold sign_eqb in E; simpl in E.
    rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3].
    apply Bool.eqb_prop in E1, E2, E3. subst. reflexivity.
  - intros [n1 z1 p1] [n2 z2 p2] x E [Hn [Hz Hp]]. unfold sign_incl in E; simpl in *.
    rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3].
    unfold sign_g; simpl. repeat split; intro H.
    + rewrite (Hn H) in E1. destruct n2; [reflexivity | discriminate].
    + rewrite (Hz H) in E2. destruct z2; [reflexivity | discriminate].
    + rewrite (Hp H) in E3. destruct p2; [reflexivity | discriminate].
Qed.

Definition sign_of_z (x : Z) : sign :=
  mk_sign (x <? 0) (x =? 0) (0 <? x).

Lemma sign_of_z_g : forall x, sign_g (sign_of_z x) x.
Proof.
  intros x. unfold sign_g, sign_of_z; simpl. repeat split; intro H.
  - apply Z.ltb_lt. exact H.
  - apply Z.eqb_eq. exact H.
  - apply Z.ltb_lt. exact H.
Qed.

(** ========================================================================= *)
(** Section 5: Cross-value reduction cvalue x sign ([Reducer.Make.reduce])     *)
(** ========================================================================= *)

(** Interval described by a sign. *)
Definition itv_of_sign (s : sign) : itv :=
  match s_neg s, s_zero s, s_pos s with
  | false, true, false => ival_range (Some 0) (Some 0)
  | false, false, true => ival_range (Some 1) None
  | false, true, true => ival_range (Some 0) None
  | true, false, false => ival_range None (Some (-1))
  | true, true, false => ival_range None (Some 0)
  | _, _, _ => IvalSpec.top
  end.

Lemma itv_of_sign_g : forall s x, sign_g s x -> ival_g (itv_of_sign s) x.
Proof.
  intros [n z p] x [Hn [Hz Hp]]. unfold itv_of_sign; simpl in *.
  destruct n, z, p; try apply ival_top_g;
    (split; [apply ival_range_wf; try lia; exact I |]);
    apply ival_range_gamma; unfold IvalSpec.bound_le, IvalSpec.bound_ge; try exact I;
    destruct (Z.lt_trichotomy x 0) as [H | [H | H]];
    first [ specialize (Hn H); discriminate
          | specialize (Hz H); discriminate
          | specialize (Hp H); discriminate
          | lia ].
Qed.

(** Sign described by an interval: bounds only. *)
Definition sign_of_itv (t : itv) : sign :=
  mk_sign
    (match IvalSpec.min t with Some a => a <? 0 | None => true end)
    (match IvalSpec.min t, IvalSpec.max t with
     | Some a, _ => if 0 <? a then false else
                    match IvalSpec.max t with Some b => 0 <=? b | None => true end
     | None, Some b => 0 <=? b
     | None, None => true
     end)
    (match IvalSpec.max t with Some b => 0 <? b | None => true end).

Lemma sign_of_itv_g : forall t x, ival_g t x -> sign_g (sign_of_itv t) x.
Proof.
  intros [mn mx r m] x [_ [Hl [Hh _]]].
  unfold sign_of_itv, sign_g, IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
  repeat split; intro H.
  - destruct mn as [a|]; [apply Z.ltb_lt; lia | reflexivity].
  - subst x. destruct mn as [a|], mx as [b|];
      try (destruct (Z.ltb_spec 0 a); [lia |]);
      try (apply Z.leb_le; lia); reflexivity.
  - destruct mx as [b|]; [apply Z.ltb_lt; lia | reflexivity].
Qed.

(** One reduction step: narrow each component by the other. *)
Definition reduce_cs (p : itv * sign) : itv * sign :=
  let t := fst p in
  let s := snd p in
  let t' := match ival_narrow t (itv_of_sign s) with Some r => r | None => t end in
  let s' := match sign_narrow s (sign_of_itv t) with Some r => r | None => s end in
  (t', s').

Definition vd_cs : ValDom := vprod vd_ival vd_sign.

Theorem reduce_cs_sound : forall p x, vg vd_cs p x -> vg vd_cs (reduce_cs p) x.
Proof.
  intros [t s] x [Ht Hs]. simpl in *. unfold reduce_cs; simpl. split.
  - destruct (vok_narrow vd_ival vd_ival_ok t (itv_of_sign s) x Ht (itv_of_sign_g s x Hs))
      as [r [E Hr]].
    simpl in E. rewrite E. exact Hr.
  - destruct (vok_narrow vd_sign vd_sign_ok s (sign_of_itv t) x Hs (sign_of_itv_g t x Ht))
      as [r [E Hr]].
    simpl in E. rewrite E. exact Hr.
Qed.

Theorem vd_cs_ok : ValDomOk vd_cs.
Proof. exact (vprod_ok vd_ival vd_sign vd_ival_ok vd_sign_ok). Qed.

(** The reducer is a fold of sound reductions ([Reducer.Make.reduce]). *)
Fixpoint reduce_all {A : Type} (rs : list (A -> A)) (v : A) : A :=
  match rs with
  | [] => v
  | r :: rest => reduce_all rest (r v)
  end.

Theorem reduce_all_sound : forall (A : Type) (g : A -> Z -> Prop) (rs : list (A -> A)) v x,
  (forall r, In r rs -> forall w y, g w y -> g (r w) y) ->
  g v x -> g (reduce_all rs v) x.
Proof.
  intros A g rs. induction rs as [| r rest IH]; intros v x Hrs Hv; simpl; [exact Hv |].
  apply IH; [intros r' Hin; apply Hrs; right; exact Hin |].
  apply (Hrs r (or_introl eq_refl)). exact Hv.
Qed.
