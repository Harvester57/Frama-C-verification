From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
From CvalueVerified Require Import CvalTypes CvalSpec.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes.
Import ListNotations.

Open Scope Z_scope.

(** * The Cvalue wrapper of the float builtins ([builtins_float.ml]).

    [arity1] / [arity2] (builtins_float.ml:27-43, 61-82): project each actual
    ([Cvalue.V.project_ival], then [Ival.project_float]), apply the [Fval]
    transformer, re-inject the result, remove the special values forbidden by
    [-warn-special-float] ([remove_special_float], lines 11-25), and return no
    state when the result is bottom.  An argument that is not based on NULL
    (a pointer, a garbled mix) is topified.  Abstract values are CvalueVerified
    [cval]s, composed read-only. *)

Inductive farg (prec emax : Z) : Type :=
| FA_Float : fval prec emax -> farg prec emax
| FA_Bottom : farg prec emax
| FA_NotNull : farg prec emax.

Arguments FA_Float {prec emax} _.
Arguments FA_Bottom {prec emax}.
Arguments FA_NotNull {prec emax}.

(** [Cvalue.V.project_ival]: the value must be a single binding on NULL.
    Bottom ([CVMap []]) has no lonely key, which upstream also reports as
    [Not_based_on_null]; [arity1] then checks [is_bottom]. *)
Definition project_arg {prec emax : Z} (prj : ival -> farg prec emax) (cv : cval) : farg prec emax :=
  match cv with
  | CVTop _ _ => FA_NotNull
  | CVMap [] => FA_Bottom
  | CVMap [(k, iv)] => if Z.eqb k base_null then prj iv else FA_NotNull
  | CVMap _ => FA_NotNull
  end.

(** [Ival.project_float] for a double argument: the integer zero is +0.
    Upstream raises [Assert_failure] on any other integer; the verified
    projection answers [top]. *)
Definition prj64 (iv : ival) : farg 53 1024 :=
  match iv with
  | IFloat64 v => FA_Float v
  | ISet [] => FA_Bottom
  | ISet [0] => FA_Float (FItv (flt_pos_zero 53 1024) (flt_pos_zero 53 1024) false)
  | _ => FA_Float (FvalSpec.top 53 1024)
  end.

Definition prj32 (iv : ival) : farg 24 128 :=
  match iv with
  | IFloat32 v => FA_Float v
  | ISet [] => FA_Bottom
  | ISet [0] => FA_Float (FItv (flt_pos_zero 24 128) (flt_pos_zero 24 128) false)
  | _ => FA_Float (FvalSpec.top 24 128)
  end.

Definition inj64 (v : fval 53 1024) : cval := CVMap [(base_null, IFloat64 v)].
Definition inj32 (v : fval 24 128) : cval := CVMap [(base_null, IFloat32 v)].

(** [remove_special_float]. *)
Definition remove_special {prec emax : Z} (Hprec : 1 < prec) (Hmax : prec < emax)
  (m : special_float_mode) (v : fval prec emax) : option (fval prec emax) :=
  match m with
  | SF_None => Some v
  | SF_NaN => match v with FNaN => None | FItv b e _ => Some (FItv b e false) end
  | SF_NonFinite =>
      match FvalLattice.narrow prec emax v (FvalSpec.top_finite prec emax Hprec Hmax) with
      | Value w => Some w
      | Bottom => None
      end
  end.

Definition arity1 {prec emax : Z} (Hprec : 1 < prec) (Hmax : prec < emax)
  (prj : ival -> farg prec emax) (inj : fval prec emax -> cval) (m : special_float_mode)
  (F : fval prec emax -> fval prec emax) (arg : cval) : list cval :=
  match project_arg prj arg with
  | FA_Float v => match remove_special Hprec Hmax m (F v) with Some r => [inj r] | None => [] end
  | FA_Bottom => []
  | FA_NotNull => [cv_topify_with_origin 0 arg]
  end.

Definition arity2 {prec emax : Z} (Hprec : 1 < prec) (Hmax : prec < emax)
  (prj : ival -> farg prec emax) (inj : fval prec emax -> cval) (m : special_float_mode)
  (F : fval prec emax -> fval prec emax -> fval prec emax) (a1 a2 : cval) : list cval :=
  match project_arg prj a1, project_arg prj a2 with
  | FA_Float v1, FA_Float v2 =>
      match remove_special Hprec Hmax m (F v1 v2) with Some r => [inj r] | None => [] end
  | FA_Bottom, _ | _, FA_Bottom => []
  | _, _ => [cv_top]
  end.

(** ------------------------------------------------------------------------- *)
(** Soundness.                                                                 *)
(** ------------------------------------------------------------------------- *)

Definition prj_ok {prec emax : Z} (sc : Z) (prj : ival -> farg prec emax)
  (conc : flt prec emax -> cval_conc) : Prop :=
  forall cv a, wf_cval sc cv -> gamma_cval cv (conc a) ->
  match project_arg prj cv with
  | FA_Float v => wf v /\ gamma v a
  | FA_Bottom => Logic.False
  | FA_NotNull => Logic.True
  end.

Definition inj_ok {prec emax : Z} (inj : fval prec emax -> cval) (conc : flt prec emax -> cval_conc) : Prop :=
  forall r a, gamma r a -> gamma_cval (inj r) (conc a).

Theorem remove_special_sound : forall prec emax Hp Hm m (v : fval prec emax) r,
  wf v -> gamma v r -> mode_allows prec emax m r = true ->
  exists w, remove_special Hp Hm m v = Some w /\ wf w /\ gamma w r.
Proof.
  intros prec emax Hp Hm [] v r Hw Hr Ha; simpl.
  - exists v. auto.
  - destruct v as [| b e n].
    + unfold gamma in Hr. simpl in Ha. rewrite Hr in Ha. discriminate.
    + exists (FItv b e false). split; [reflexivity |]. split; [exact Hw |].
      unfold gamma in *. simpl in Ha. destruct (flt_is_nan prec emax r); [discriminate | exact Hr].
  - assert (Hf : gamma (FvalSpec.top_finite prec emax Hp Hm) r) by (apply top_finite_sound; exact Ha).
    destruct (narrow_sound prec emax v _ Hp Hm Hw (top_finite_wf prec emax Hp Hm) r Hr Hf) as [w [Ew Gw]].
    rewrite Ew. exists w. split; [reflexivity |]. split; [| exact Gw].
    exact (narrow_wf prec emax v _ w Hp Hm Hw (top_finite_wf prec emax Hp Hm) Ew).
Qed.

Theorem arity1_sound : forall prec emax Hp Hm sc prj inj (conc : flt prec emax -> cval_conc)
  (F : fval prec emax -> fval prec emax) (f : un_fn prec emax) m arg a,
  (forall v x, wf v -> gamma v x -> gamma (F v) (f x)) ->
  (forall v, wf v -> wf (F v)) ->
  prj_ok sc prj conc -> inj_ok inj conc ->
  (forall bs o x, gamma_cval (CVTop bs o) (conc x)) ->
  wf_cval sc arg -> gamma_cval arg (conc a) ->
  mode_allows prec emax m (f a) = true ->
  exists out, In out (arity1 Hp Hm prj inj m F arg) /\ gamma_cval out (conc (f a)).
Proof.
  intros prec emax Hp Hm sc prj inj conc F f m arg a HF HFw Hprj Hinj Htop Hwf Ha Hm1.
  pose proof (Hprj arg a Hwf Ha) as Hp1. unfold arity1.
  destruct (project_arg prj arg) as [v | |] eqn:Ep.
  - destruct Hp1 as [Hwv Hgv].
    destruct (remove_special_sound prec emax Hp Hm m (F v) (f a) (HFw v Hwv) (HF v a Hwv Hgv) Hm1)
      as [w [Ew [_ Gw]]].
    rewrite Ew. exists (inj w). split; [left; reflexivity | apply Hinj; exact Gw].
  - contradiction.
  - exists (cv_topify_with_origin 0 arg). split; [left; reflexivity |].
    destruct arg as [bs o | l]; [apply Htop |].
    destruct l as [| p rest]; [| apply Htop].
    simpl in Ep. discriminate Ep.
Qed.

Theorem arity2_sound : forall prec emax Hp Hm sc prj inj (conc : flt prec emax -> cval_conc)
  (F : fval prec emax -> fval prec emax -> fval prec emax) (f : bin_fn prec emax) m a1 a2 x y,
  (forall v1 v2 x y, wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y -> gamma (F v1 v2) (f x y)) ->
  (forall v1 v2, wf v1 -> wf v2 -> wf (F v1 v2)) ->
  prj_ok sc prj conc -> inj_ok inj conc ->
  (forall bs o x, gamma_cval (CVTop bs o) (conc x)) ->
  wf_cval sc a1 -> wf_cval sc a2 -> gamma_cval a1 (conc x) -> gamma_cval a2 (conc y) ->
  mode_allows prec emax m (f x y) = true ->
  exists out, In out (arity2 Hp Hm prj inj m F a1 a2) /\ gamma_cval out (conc (f x y)).
Proof.
  intros prec emax Hp Hm sc prj inj conc F f m a1 a2 x y HF HFw Hprj Hinj Htop Hw1 Hw2 Hx Hy Hm1.
  pose proof (Hprj a1 x Hw1 Hx) as P1. pose proof (Hprj a2 y Hw2 Hy) as P2. unfold arity2.
  destruct (project_arg prj a1) as [v1 | |]; destruct (project_arg prj a2) as [v2 | |];
    try contradiction;
    try (exists cv_top; split; [left; reflexivity | apply Htop]).
  destruct P1 as [Hw1' Hg1]. destruct P2 as [Hw2' Hg2].
  destruct (remove_special_sound prec emax Hp Hm m (F v1 v2) (f x y) (HFw v1 v2 Hw1' Hw2')
              (HF v1 v2 x y Hw1' Hw2' Hg1 Hg2) Hm1) as [w [Ew [_ Gw]]].
  rewrite Ew. exists (inj w). split; [left; reflexivity | apply Hinj; exact Gw].
Qed.

(** Instantiation for [double] and [float] builtins. *)

Lemma prj64_ok : forall sc, prj_ok sc prj64 CCFloat64.
Proof.
  intros sc cv a Hwf Ha.
  destruct cv as [bs o | [| [k iv] [| q rest]]]; simpl; try exact I.
  - simpl in Ha. exact Ha.
  - destruct (Z.eqb_spec k base_null) as [Hk0 | Hk]; [subst k | exact I].
    simpl in Ha. destruct Hwf as [_ Hall]. inversion Hall as [| ? ? Hent _]; subst.
    destruct Hent as [_ [Hwi _]].
    destruct iv as [s | v32 | v64 | it]; simpl in Ha |- *.
    + destruct Ha as [Hin ->].
      destruct s as [| z [| z' s']]; [contradiction | |].
      * destruct Hin as [-> | []]; simpl. split.
        -- apply flt_le_refl; [lia | lia | reflexivity].
        -- unfold gamma. simpl. split; apply flt_le_refl; [lia | lia | reflexivity | lia | lia | reflexivity].
      * destruct z; cbn -[gamma wf FvalSpec.top]; (split; [apply top_wf; lia | apply top_gamma; lia]).
    + contradiction.
    + split; [exact Hwi | exact Ha].
    + split; [apply top_wf; lia | apply top_gamma; lia].
Qed.

Lemma prj32_ok : forall sc, prj_ok sc prj32 CCFloat32.
Proof.
  intros sc cv a Hwf Ha.
  destruct cv as [bs o | [| [k iv] [| q rest]]]; simpl; try exact I.
  - simpl in Ha. exact Ha.
  - destruct (Z.eqb_spec k base_null) as [Hk0 | Hk]; [subst k | exact I].
    simpl in Ha. destruct Hwf as [_ Hall]. inversion Hall as [| ? ? Hent _]; subst.
    destruct Hent as [_ [Hwi _]].
    destruct iv as [s | v32 | v64 | it]; simpl in Ha |- *.
    + destruct Ha as [Hin ->].
      destruct s as [| z [| z' s']]; [contradiction | |].
      * destruct Hin as [-> | []]; simpl. split.
        -- apply flt_le_refl; [lia | lia | reflexivity].
        -- unfold gamma. simpl. split; apply flt_le_refl; [lia | lia | reflexivity | lia | lia | reflexivity].
      * destruct z; cbn -[gamma wf FvalSpec.top]; (split; [apply top_wf; lia | apply top_gamma; lia]).
    + split; [exact Hwi | exact Ha].
    + contradiction.
    + split; [apply top_wf; lia | apply top_gamma; lia].
Qed.

Lemma inj64_ok : inj_ok inj64 CCFloat64.
Proof. intros r a H. exact H. Qed.

Lemma inj32_ok : inj_ok inj32 CCFloat32.
Proof. intros r a H. exact H. Qed.

(** End-to-end soundness of a [double] arity-1 float builtin, given any
    transformer proved sound for its libm function. *)
Theorem builtin_float64_arity1_sound : forall (F : fval 53 1024 -> fval 53 1024) (f : un_fn 53 1024)
  m arg a sc,
  (forall v x, wf v -> gamma v x -> gamma (F v) (f x)) ->
  (forall v, wf v -> wf (F v)) ->
  wf_cval sc arg -> gamma_cval arg (CCFloat64 a) ->
  mode_allows 53 1024 m (f a) = true ->
  exists out, In out (arity1 (prec_of_gt_1 Double) (prec_of_lt_emax Double) prj64 inj64 m F arg)
              /\ gamma_cval out (CCFloat64 (f a)).
Proof.
  intros F f m arg a sc HF HFw Hwf Ha Hm1.
  eapply arity1_sound; try eassumption.
  - apply prj64_ok.
  - apply inj64_ok.
  - intros; exact I.
Qed.

Theorem builtin_float32_arity1_sound : forall (F : fval 24 128 -> fval 24 128) (f : un_fn 24 128)
  m arg a sc,
  (forall v x, wf v -> gamma v x -> gamma (F v) (f x)) ->
  (forall v, wf v -> wf (F v)) ->
  wf_cval sc arg -> gamma_cval arg (CCFloat32 a) ->
  mode_allows 24 128 m (f a) = true ->
  exists out, In out (arity1 (prec_of_gt_1 Single) (prec_of_lt_emax Single) prj32 inj32 m F arg)
              /\ gamma_cval out (CCFloat32 (f a)).
Proof.
  intros F f m arg a sc HF HFw Hwf Ha Hm1.
  eapply arity1_sound; try eassumption.
  - apply prj32_ok.
  - apply inj32_ok.
  - intros; exact I.
Qed.

Theorem builtin_float64_arity2_sound : forall (F : fval 53 1024 -> fval 53 1024 -> fval 53 1024)
  (f : bin_fn 53 1024) m a1 a2 x y sc,
  (forall v1 v2 x y, wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y -> gamma (F v1 v2) (f x y)) ->
  (forall v1 v2, wf v1 -> wf v2 -> wf (F v1 v2)) ->
  wf_cval sc a1 -> wf_cval sc a2 -> gamma_cval a1 (CCFloat64 x) -> gamma_cval a2 (CCFloat64 y) ->
  mode_allows 53 1024 m (f x y) = true ->
  exists out, In out (arity2 (prec_of_gt_1 Double) (prec_of_lt_emax Double) prj64 inj64 m F a1 a2)
              /\ gamma_cval out (CCFloat64 (f x y)).
Proof.
  intros F f m a1 a2 x y sc HF HFw Hw1 Hw2 Hx Hy Hm1.
  eapply arity2_sound; try eassumption.
  - apply prj64_ok.
  - apply inj64_ok.
  - intros; exact I.
Qed.

Theorem builtin_float32_arity2_sound : forall (F : fval 24 128 -> fval 24 128 -> fval 24 128)
  (f : bin_fn 24 128) m a1 a2 x y sc,
  (forall v1 v2 x y, wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y -> gamma (F v1 v2) (f x y)) ->
  (forall v1 v2, wf v1 -> wf v2 -> wf (F v1 v2)) ->
  wf_cval sc a1 -> wf_cval sc a2 -> gamma_cval a1 (CCFloat32 x) -> gamma_cval a2 (CCFloat32 y) ->
  mode_allows 24 128 m (f x y) = true ->
  exists out, In out (arity2 (prec_of_gt_1 Single) (prec_of_lt_emax Single) prj32 inj32 m F a1 a2)
              /\ gamma_cval out (CCFloat32 (f x y)).
Proof.
  intros F f m a1 a2 x y sc HF HFw Hw1 Hw2 Hx Hy Hm1.
  eapply arity2_sound; try eassumption.
  - apply prj32_ok.
  - apply inj32_ok.
  - intros; exact I.
Qed.

(** A pointer or garbled actual is topified, whatever the float function. *)
Theorem builtin_arity1_address_topified : forall prec emax Hp Hm prj inj m
  (F : fval prec emax -> fval prec emax) bs o,
  arity1 Hp Hm prj inj m F (CVTop bs o) = [cv_topify_with_origin 0 (CVTop bs o)].
Proof. reflexivity. Qed.

(** A bottom actual yields no state ([Builtins.Result []]). *)
Theorem builtin_arity1_bottom_empty : forall prec emax Hp Hm prj inj m (F : fval prec emax -> fval prec emax),
  arity1 Hp Hm prj inj m F cv_bottom = [].
Proof. reflexivity. Qed.

(** [Frama_C_floor], [Frama_C_ceil], [Frama_C_trunc], [Frama_C_round] on a
    double argument: end-to-end soundness through the wrapper, with the exact
    FvalVerified transformers and the Flocq integral rounding. *)

Definition HpD : 1 < 53 := prec_of_gt_1 Double.
Definition HmD : 53 < 1024 := prec_of_lt_emax Double.

Theorem builtin_floor64_sound : forall m arg a sc,
  wf_cval sc arg -> gamma_cval arg (CCFloat64 a) ->
  mode_allows 53 1024 m (flt_floor 53 1024 HpD HmD a) = true ->
  exists out, In out (arity1 HpD HmD prj64 inj64 m (FvalArith.floor 53 1024 HpD HmD) arg)
              /\ gamma_cval out (CCFloat64 (flt_floor 53 1024 HpD HmD a)).
Proof.
  intros m arg a sc Hw Ha Hm1. apply (builtin_float64_arity1_sound _ _ m arg a sc); try assumption.
  - intros v x Hv Hx. apply FvalArith.floor_sound; assumption.
  - intros v Hv. apply FvalArith.floor_wf; assumption.
Qed.

Theorem builtin_ceil64_sound : forall m arg a sc,
  wf_cval sc arg -> gamma_cval arg (CCFloat64 a) ->
  mode_allows 53 1024 m (flt_ceil 53 1024 HpD HmD a) = true ->
  exists out, In out (arity1 HpD HmD prj64 inj64 m (FvalArith.ceil 53 1024 HpD HmD) arg)
              /\ gamma_cval out (CCFloat64 (flt_ceil 53 1024 HpD HmD a)).
Proof.
  intros m arg a sc Hw Ha Hm1. apply (builtin_float64_arity1_sound _ _ m arg a sc); try assumption.
  - intros v x Hv Hx. apply FvalArith.ceil_sound; assumption.
  - intros v Hv. apply FvalArith.ceil_wf; assumption.
Qed.

Theorem builtin_trunc64_sound : forall m arg a sc,
  wf_cval sc arg -> gamma_cval arg (CCFloat64 a) ->
  mode_allows 53 1024 m (flt_trunc 53 1024 HpD HmD a) = true ->
  exists out, In out (arity1 HpD HmD prj64 inj64 m (FvalArith.trunc 53 1024 HpD HmD) arg)
              /\ gamma_cval out (CCFloat64 (flt_trunc 53 1024 HpD HmD a)).
Proof.
  intros m arg a sc Hw Ha Hm1. apply (builtin_float64_arity1_sound _ _ m arg a sc); try assumption.
  - intros v x Hv Hx. apply FvalArith.trunc_sound; assumption.
  - intros v Hv. apply FvalArith.trunc_wf; assumption.
Qed.

Theorem builtin_round64_sound : forall m arg a sc,
  wf_cval sc arg -> gamma_cval arg (CCFloat64 a) ->
  mode_allows 53 1024 m (flt_round 53 1024 HpD HmD a) = true ->
  exists out, In out (arity1 HpD HmD prj64 inj64 m (FvalArith.round 53 1024 HpD HmD) arg)
              /\ gamma_cval out (CCFloat64 (flt_round 53 1024 HpD HmD a)).
Proof.
  intros m arg a sc Hw Ha Hm1. apply (builtin_float64_arity1_sound _ _ m arg a sc); try assumption.
  - intros v x Hv Hx. apply FvalArith.round_sound; assumption.
  - intros v Hv. apply FvalArith.round_wf; assumption.
Qed.
