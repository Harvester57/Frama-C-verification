(** * FloatReal: floating-point and real ACSL terms (eval_terms.ml).

    - Part 1: [\is_finite], [\is_infinite], [\is_NaN], [\is_plus_infinity]
      and [\is_minus_infinity] on C floating-point values, as
      eval_terms.ml:2743-2751 evaluates them (through [Fval.is_finite],
      [Fval.is_infinite], [Fval.is_not_nan] and [Fval.forward_comp Req]),
      and the backward reductions of eval_terms.ml:2165-2201, both on the
      verified [FvalVerified] intervals.  Signed zeros are covered by the
      IEEE order of [FvalVerified].
    - Part 2: ACSL reals.  A real is a rational; an abstract real is an
      interval with optional rational bounds.  Addition, negation,
      subtraction, scaling and division by a constant, [\abs], [\min],
      [\max] and the six relations are proved sound.  The real value of a
      finite float is exact, so [-0.] and [0.] denote the same real.
    - Part 3: [\max] / [\min] over an integer range with a real body
      ([eval_quantifier_extremum], eval_terms.ml:1640-1680), with the
      upstream evaluation of the empty sub-ranges [lo .. lo-1] and
      [hi+1 .. hi]. *)

From Stdlib Require Import ZArith QArith Qround List Bool Lia Lqa.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalBackward.
From LogicEvalExtVerified Require Import ExtCommon.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: classification predicates on C floating-point values             *)
(** ========================================================================= *)

Definition fset (prec emax : Z) (v : fval prec emax) : flt prec emax -> Prop := fun x => gamma v x.

Definition c_is_finite (prec emax : Z) (x : flt prec emax) : Prop := flt_is_finite prec emax x = true.
Definition c_is_infinite (prec emax : Z) (x : flt prec emax) : Prop := flt_is_inf prec emax x = true.
Definition c_is_nan (prec emax : Z) (x : flt prec emax) : Prop := flt_is_nan prec emax x = true.
Definition c_is_plus_infinity (prec emax : Z) (x : flt prec emax) : Prop :=
  flt_rel_eval prec emax Eq x (flt_pos_inf prec emax) = true.
Definition c_is_minus_infinity (prec emax : Z) (x : flt prec emax) : Prop :=
  flt_rel_eval prec emax Eq x (flt_neg_inf prec emax) = true.

Definition pinf_itv (prec emax : Z) : fval prec emax :=
  FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) false.
Definition minf_itv (prec emax : Z) : fval prec emax :=
  FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false.

Definition a_is_finite (prec emax : Z) (v : fval prec emax) : status := of_truth (is_finite prec emax v).
Definition a_is_infinite (prec emax : Z) (v : fval prec emax) : status := of_truth (is_infinite prec emax v).
(** eval_terms.ml:2751: [inv_truth (unary_float Fval.is_not_nan arg)]. *)
Definition a_is_nan (prec emax : Z) (v : fval prec emax) : status :=
  st_not (of_truth (is_not_nan prec emax v)).
Definition a_is_plus_infinity (prec emax : Z) (v : fval prec emax) : status :=
  of_truth (forward_comp prec emax Eq v (pinf_itv prec emax)).
Definition a_is_minus_infinity (prec emax : Z) (v : fval prec emax) : status :=
  of_truth (forward_comp prec emax Eq v (minf_itv prec emax)).

Lemma truth_status : forall prec emax (t : truth) (S : flt prec emax -> Prop) (P : flt prec emax -> bool),
  match t with
  | True => forall x, S x -> P x = true
  | False => forall x, S x -> P x = false
  | Unknown => Logic.True
  end ->
  status_sound S (fun x => P x = true) (of_truth t).
Proof.
  intros prec emax [] S P H; simpl; auto.
  intros x Hx HP. rewrite (H x Hx) in HP. discriminate.
Qed.

Theorem a_is_finite_sound : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) v,
  wf v -> status_sound (fset prec emax v) (c_is_finite prec emax) (a_is_finite prec emax v).
Proof.
  intros prec emax Hprec Hmax v Hwf. unfold a_is_finite, c_is_finite.
  apply (truth_status _ _ _ _ (flt_is_finite prec emax)).
  exact (is_finite_sound prec emax v Hprec Hmax Hwf).
Qed.

Theorem a_is_infinite_sound : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) v,
  wf v -> status_sound (fset prec emax v) (c_is_infinite prec emax) (a_is_infinite prec emax v).
Proof.
  intros prec emax Hprec Hmax v Hwf. unfold a_is_infinite, c_is_infinite.
  apply (truth_status _ _ _ _ (flt_is_inf prec emax)).
  exact (is_infinite_sound prec emax v Hprec Hmax Hwf).
Qed.

Theorem a_is_nan_sound : forall prec emax v,
  status_sound (fset prec emax v) (c_is_nan prec emax) (a_is_nan prec emax v).
Proof.
  intros prec emax v. unfold a_is_nan, c_is_nan.
  pose proof (is_not_nan_sound prec emax v) as H.
  destruct (is_not_nan prec emax v); simpl; auto;
    intros x Hx; try (intro Hn; rewrite (H x Hx) in Hn; discriminate); exact (H x Hx).
Qed.

Lemma pinf_wf : forall prec emax, 1 < prec -> prec < emax -> wf (pinf_itv prec emax).
Proof. intros prec emax Hprec Hmax. unfold pinf_itv, wf. apply flt_le_refl; [exact Hprec | exact Hmax | reflexivity]. Qed.

Lemma minf_wf : forall prec emax, 1 < prec -> prec < emax -> wf (minf_itv prec emax).
Proof. intros prec emax Hprec Hmax. unfold minf_itv, wf. apply flt_le_refl; [exact Hprec | exact Hmax | reflexivity]. Qed.

Lemma pinf_gamma : forall prec emax, 1 < prec -> prec < emax ->
  fset prec emax (pinf_itv prec emax) (flt_pos_inf prec emax).
Proof. intros prec emax Hprec Hmax. unfold fset, pinf_itv, gamma. simpl. split; apply flt_le_refl; auto. Qed.

Lemma minf_gamma : forall prec emax, 1 < prec -> prec < emax ->
  fset prec emax (minf_itv prec emax) (flt_neg_inf prec emax).
Proof. intros prec emax Hprec Hmax. unfold fset, minf_itv, gamma. simpl. split; apply flt_le_refl; auto. Qed.

Theorem a_is_plus_infinity_sound : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) v,
  wf v -> status_sound (fset prec emax v) (c_is_plus_infinity prec emax) (a_is_plus_infinity prec emax v).
Proof.
  intros prec emax Hprec Hmax v Hwf. unfold a_is_plus_infinity, c_is_plus_infinity.
  pose proof (forward_comp_sound prec emax Eq v (pinf_itv prec emax) Hprec Hmax Hwf
                (pinf_wf prec emax Hprec Hmax)) as H.
  pose proof (pinf_gamma prec emax Hprec Hmax) as Hg.
  destruct (forward_comp prec emax Eq v (pinf_itv prec emax)); simpl; auto;
    intros x Hx; try (intro Hc; rewrite (H x _ Hx Hg) in Hc; discriminate); exact (H x _ Hx Hg).
Qed.

Theorem a_is_minus_infinity_sound : forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) v,
  wf v -> status_sound (fset prec emax v) (c_is_minus_infinity prec emax) (a_is_minus_infinity prec emax v).
Proof.
  intros prec emax Hprec Hmax v Hwf. unfold a_is_minus_infinity, c_is_minus_infinity.
  pose proof (forward_comp_sound prec emax Eq v (minf_itv prec emax) Hprec Hmax Hwf
                (minf_wf prec emax Hprec Hmax)) as H.
  pose proof (minf_gamma prec emax Hprec Hmax) as Hg.
  destruct (forward_comp prec emax Eq v (minf_itv prec emax)); simpl; auto;
    intros x Hx; try (intro Hc; rewrite (H x _ Hx Hg) in Hc; discriminate); exact (H x _ Hx Hg).
Qed.

(** [\is_plus_infinity] is exactly the test of the positive infinity:
    neither a finite value (of either zero sign) nor NaN satisfies it. *)
Lemma is_plus_infinity_iff : forall prec emax x,
  c_is_plus_infinity prec emax x <-> x = flt_pos_inf prec emax.
Proof.
  intros prec emax x. unfold c_is_plus_infinity, flt_rel_eval, flt_ieee_compare, flt_pos_inf, flt_inf.
  split.
  - destruct x as [s | s | | s m e Hb]; simpl; try discriminate;
      try (destruct s; simpl; try discriminate; reflexivity).
  - intros ->. reflexivity.
Qed.

(** Backward reductions (eval_terms.ml:2165-2201): the positive and the
    negative forms of each predicate keep every concrete value that
    satisfies the corresponding literal. *)
Definition reduce_is_finite (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (positive : bool) (v : fval prec emax) : or_bottom (fval prec emax) :=
  backward_is_finite prec emax Hprec Hmax positive v.
Definition reduce_is_infinite (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (positive : bool) (v : fval prec emax) : or_bottom (fval prec emax) :=
  backward_is_infinite prec emax Hprec Hmax positive v.
Definition reduce_is_nan (prec emax : Z) (positive : bool) (v : fval prec emax) : or_bottom (fval prec emax) :=
  backward_is_nan positive v.

Theorem reduce_is_finite_sound : forall prec emax Hprec Hmax positive v x,
  wf v -> gamma v x -> flt_is_finite prec emax x = positive ->
  exists v', reduce_is_finite prec emax Hprec Hmax positive v = Value v' /\ gamma v' x.
Proof. intros. apply backward_is_finite_sound; assumption. Qed.

Theorem reduce_is_infinite_sound : forall prec emax Hprec Hmax positive v x,
  wf v -> gamma v x -> flt_is_inf prec emax x = positive ->
  exists v', reduce_is_infinite prec emax Hprec Hmax positive v = Value v' /\ gamma v' x.
Proof. intros. apply backward_is_infinite_sound; assumption. Qed.

Theorem reduce_is_nan_sound : forall prec emax positive (v : fval prec emax) x,
  gamma v x -> flt_is_nan prec emax x = positive ->
  exists v', reduce_is_nan prec emax positive v = Value v' /\ gamma v' x.
Proof. intros. apply backward_is_nan_sound; assumption. Qed.

(** ========================================================================= *)
(** Part 2: ACSL reals                                                        *)
(** ========================================================================= *)

Open Scope Q_scope.

(** From here on, [True] and [False] are the propositions, not the
    constructors of [FvalSpec.truth]. *)
Local Abbreviation True := Logic.True (only parsing).
Local Abbreviation False := Logic.False (only parsing).

Definition qmin (a b : Q) : Q := if Qle_bool a b then a else b.
Definition qmax (a b : Q) : Q := if Qle_bool a b then b else a.

Lemma qmin_spec : forall a b, (qmin a b == a /\ a <= b) \/ (qmin a b == b /\ b < a).
Proof.
  intros a b. unfold qmin. destruct (Qle_bool a b) eqn:E.
  - left. split; [reflexivity | apply Qle_bool_iff; exact E].
  - right. split; [reflexivity |].
    apply Qnot_le_lt. intro H. apply Qle_bool_iff in H. congruence.
Qed.

Lemma qmax_spec : forall a b, (qmax a b == b /\ a <= b) \/ (qmax a b == a /\ b < a).
Proof.
  intros a b. unfold qmax. destruct (Qle_bool a b) eqn:E.
  - left. split; [reflexivity | apply Qle_bool_iff; exact E].
  - right. split; [reflexivity |].
    apply Qnot_le_lt. intro H. apply Qle_bool_iff in H. congruence.
Qed.

(** ACSL [\abs] on reals. *)
Definition qabs (x : Q) : Q := qmax x (- x).

Inductive ritv : Type :=
| RBot
| RItv (lo hi : option Q).

Definition r_top : ritv := RItv None None.
Definition r_single (q : Q) : ritv := RItv (Some q) (Some q).
Definition r_range (lo hi : Q) : ritv := RItv (Some lo) (Some hi).

Definition lo_ok (lo : option Q) (x : Q) : Prop :=
  match lo with None => Logic.True | Some l => l <= x end.
Definition hi_ok (hi : option Q) (x : Q) : Prop :=
  match hi with None => Logic.True | Some h => x <= h end.

Definition rgamma (r : ritv) (x : Q) : Prop :=
  match r with
  | RBot => False
  | RItv lo hi => lo_ok lo x /\ hi_ok hi x
  end.

Lemma rgamma_compat : forall r x y, x == y -> rgamma r x -> rgamma r y.
Proof.
  intros [| [l |] [h |]] x y E H; simpl in *; auto;
    destruct H as [H1 H2]; split; auto; lra.
Qed.

Definition omap2 (f : Q -> Q -> Q) (a b : option Q) : option Q :=
  match a, b with Some x, Some y => Some (f x y) | _, _ => None end.

Definition r_add (a b : ritv) : ritv :=
  match a, b with
  | RBot, _ | _, RBot => RBot
  | RItv l1 h1, RItv l2 h2 => RItv (omap2 Qplus l1 l2) (omap2 Qplus h1 h2)
  end.

Definition r_neg (a : ritv) : ritv :=
  match a with
  | RBot => RBot
  | RItv l h => RItv (option_map Qopp h) (option_map Qopp l)
  end.

Definition r_sub (a b : ritv) : ritv := r_add a (r_neg b).

(** Multiplication by a constant [c >= 0], then by any constant. *)
Definition r_scale_nonneg (c : Q) (a : ritv) : ritv :=
  match a with
  | RBot => RBot
  | RItv l h => RItv (option_map (Qmult c) l) (option_map (Qmult c) h)
  end.

Definition r_scale (c : Q) (a : ritv) : ritv :=
  if Qle_bool 0 c then r_scale_nonneg c a else r_neg (r_scale_nonneg (- c) a).

Definition omin (a b : option Q) : option Q :=
  match a, b with Some x, Some y => Some (qmin x y) | _, _ => None end.
Definition omax (a b : option Q) : option Q :=
  match a, b with Some x, Some y => Some (qmax x y) | _, _ => None end.
(** Bounds of [\min x y]: the upper bound is the smaller of the upper
    bounds, one of them missing gives the other one. *)
Definition omin_hi (a b : option Q) : option Q :=
  match a, b with
  | Some x, Some y => Some (qmin x y)
  | Some x, None => Some x
  | None, Some y => Some y
  | None, None => None
  end.
Definition omax_lo (a b : option Q) : option Q :=
  match a, b with
  | Some x, Some y => Some (qmax x y)
  | Some x, None => Some x
  | None, Some y => Some y
  | None, None => None
  end.

Definition r_min (a b : ritv) : ritv :=
  match a, b with
  | RBot, _ | _, RBot => RBot
  | RItv l1 h1, RItv l2 h2 => RItv (omin l1 l2) (omin_hi h1 h2)
  end.

Definition r_max (a b : ritv) : ritv :=
  match a, b with
  | RBot, _ | _, RBot => RBot
  | RItv l1 h1, RItv l2 h2 => RItv (omax_lo l1 l2) (omax h1 h2)
  end.

(** [\abs x] is [\max(x, -x)]. *)
Definition r_abs (a : ritv) : ritv := r_max a (r_neg a).

Theorem r_add_sound : forall a b x y,
  rgamma a x -> rgamma b y -> rgamma (r_add a b) (x + y).
Proof.
  intros [| l1 h1] [| l2 h2] x y Ha Hb; simpl in *; try contradiction.
  destruct Ha as [Ha1 Ha2]; destruct Hb as [Hb1 Hb2].
  split.
  - destruct l1, l2; simpl in *; auto; lra.
  - destruct h1, h2; simpl in *; auto; lra.
Qed.

Theorem r_neg_sound : forall a x, rgamma a x -> rgamma (r_neg a) (- x).
Proof.
  intros [| l h] x Ha; simpl in *; try contradiction.
  destruct Ha as [H1 H2]. split.
  - destruct h; simpl in *; auto; lra.
  - destruct l; simpl in *; auto; lra.
Qed.

Theorem r_sub_sound : forall a b x y,
  rgamma a x -> rgamma b y -> rgamma (r_sub a b) (x - y).
Proof.
  intros a b x y Ha Hb. unfold r_sub, Qminus.
  apply r_add_sound; [exact Ha | apply r_neg_sound; exact Hb].
Qed.

Lemma r_scale_nonneg_sound : forall c a x,
  0 <= c -> rgamma a x -> rgamma (r_scale_nonneg c a) (c * x).
Proof.
  intros c [| l h] x Hc Ha; simpl in *; try contradiction.
  destruct Ha as [H1 H2]. split.
  - destruct l as [l |]; simpl in *; auto. rewrite (Qmult_comm c l) || rewrite (Qmult_comm c h); rewrite (Qmult_comm c x); apply Qmult_le_compat_r; assumption.
  - destruct h as [h |]; simpl in *; auto. rewrite (Qmult_comm c l) || rewrite (Qmult_comm c h); rewrite (Qmult_comm c x); apply Qmult_le_compat_r; assumption.
Qed.

Theorem r_scale_sound : forall c a x,
  rgamma a x -> rgamma (r_scale c a) (c * x).
Proof.
  intros c a x Ha. unfold r_scale.
  destruct (Qle_bool 0 c) eqn:E.
  - apply r_scale_nonneg_sound; [apply Qle_bool_iff; exact E | exact Ha].
  - assert (Hc : 0 <= - c).
    { assert (~ 0 <= c) as Hn by (intro H; apply Qle_bool_iff in H; congruence). lra. }
    apply rgamma_compat with (x := - (- c * x)); [ring |].
    apply r_neg_sound. apply r_scale_nonneg_sound; assumption.
Qed.

(** Division by a constant: by zero the result is unconstrained. *)
Definition r_divc (a : ritv) (c : Q) : ritv :=
  if Qeq_bool c 0 then (match a with RBot => RBot | _ => r_top end) else r_scale (/ c) a.

Definition q_div (x c : Q) : option Q := if Qeq_bool c 0 then None else Some (x / c).

Theorem r_divc_sound : forall a c x q,
  rgamma a x -> q_div x c = Some q -> rgamma (r_divc a c) q.
Proof.
  intros a c x q Ha Hq. unfold q_div, r_divc in *.
  destruct (Qeq_bool c 0); [discriminate |].
  inversion Hq; subst q. unfold Qdiv.
  apply rgamma_compat with (x := / c * x); [ring |].
  apply r_scale_sound. exact Ha.
Qed.

Lemma omin_lo_ok : forall l1 l2 x y, lo_ok l1 x -> lo_ok l2 y -> lo_ok (omin l1 l2) (qmin x y).
Proof.
  intros [a |] [b |] x y H1 H2; simpl in *; auto.
  destruct (qmin_spec a b) as [[E1 E2] | [E1 E2]];
    destruct (qmin_spec x y) as [[F1 F2] | [F1 F2]]; lra.
Qed.

Lemma omin_hi_ok : forall h1 h2 x y, hi_ok h1 x -> hi_ok h2 y -> hi_ok (omin_hi h1 h2) (qmin x y).
Proof.
  intros [a |] [b |] x y H1 H2; simpl in *;
    destruct (qmin_spec x y) as [[F1 F2] | [F1 F2]]; auto; try lra;
    destruct (qmin_spec a b) as [[E1 E2] | [E1 E2]]; lra.
Qed.

Lemma omax_lo_ok : forall l1 l2 x y, lo_ok l1 x -> lo_ok l2 y -> lo_ok (omax_lo l1 l2) (qmax x y).
Proof.
  intros [a |] [b |] x y H1 H2; simpl in *;
    destruct (qmax_spec x y) as [[F1 F2] | [F1 F2]]; auto; try lra;
    destruct (qmax_spec a b) as [[E1 E2] | [E1 E2]]; lra.
Qed.

Lemma omax_hi_ok : forall h1 h2 x y, hi_ok h1 x -> hi_ok h2 y -> hi_ok (omax h1 h2) (qmax x y).
Proof.
  intros [a |] [b |] x y H1 H2; simpl in *; auto.
  destruct (qmax_spec a b) as [[E1 E2] | [E1 E2]];
    destruct (qmax_spec x y) as [[F1 F2] | [F1 F2]]; lra.
Qed.

Theorem r_min_sound : forall a b x y,
  rgamma a x -> rgamma b y -> rgamma (r_min a b) (qmin x y).
Proof.
  intros [| l1 h1] [| l2 h2] x y Ha Hb; simpl in *; try contradiction.
  destruct Ha, Hb. split; [apply omin_lo_ok | apply omin_hi_ok]; assumption.
Qed.

Theorem r_max_sound : forall a b x y,
  rgamma a x -> rgamma b y -> rgamma (r_max a b) (qmax x y).
Proof.
  intros [| l1 h1] [| l2 h2] x y Ha Hb; simpl in *; try contradiction.
  destruct Ha, Hb. split; [apply omax_lo_ok | apply omax_hi_ok]; assumption.
Qed.

Theorem r_abs_sound : forall a x, rgamma a x -> rgamma (r_abs a) (qabs x).
Proof.
  intros a x Ha. unfold r_abs, qabs.
  apply r_max_sound; [exact Ha | apply r_neg_sound; exact Ha].
Qed.

(** Relations on reals. *)
Inductive rrel : Type := QLt | QLe | QGt | QGe | QEq | QNe.

Definition c_rel (r : rrel) (x y : Q) : Prop :=
  match r with
  | QLt => x < y
  | QLe => x <= y
  | QGt => y < x
  | QGe => y <= x
  | QEq => x == y
  | QNe => ~ x == y
  end.

Definition qlt_b (a b : Q) : bool := negb (Qle_bool b a).

Lemma qlt_b_iff : forall a b, qlt_b a b = true <-> a < b.
Proof.
  intros a b. unfold qlt_b. split.
  - intro H. apply Qnot_le_lt. intro H'. apply Qle_bool_iff in H'. rewrite H' in H. discriminate.
  - intro H. destruct (Qle_bool b a) eqn:E; [| reflexivity].
    apply Qle_bool_iff in E. lra.
Qed.

(** [x < y] surely when [hi x < lo y], surely not when [hi y <= lo x]. *)
Definition r_lt (a b : ritv) : status :=
  match a, b with
  | RItv _ (Some h1), RItv (Some l2) _ => if qlt_b h1 l2 then STrue else
      match a, b with
      | RItv (Some l1) _, RItv _ (Some h2) => if Qle_bool h2 l1 then SFalse else SUnknown
      | _, _ => SUnknown
      end
  | RItv (Some l1) _, RItv _ (Some h2) => if Qle_bool h2 l1 then SFalse else SUnknown
  | _, _ => SUnknown
  end.

Definition r_le (a b : ritv) : status :=
  match a, b with
  | RItv _ (Some h1), RItv (Some l2) _ => if Qle_bool h1 l2 then STrue else
      match a, b with
      | RItv (Some l1) _, RItv _ (Some h2) => if qlt_b h2 l1 then SFalse else SUnknown
      | _, _ => SUnknown
      end
  | RItv (Some l1) _, RItv _ (Some h2) => if qlt_b h2 l1 then SFalse else SUnknown
  | _, _ => SUnknown
  end.

Definition r_eq (a b : ritv) : status :=
  match a, b with
  | RItv (Some l1) (Some h1), RItv (Some l2) (Some h2) =>
      if Qeq_bool l1 h1 && Qeq_bool l2 h2 && Qeq_bool h1 l2 then STrue
      else if qlt_b h1 l2 || qlt_b h2 l1 then SFalse else SUnknown
  | RItv _ (Some h1), RItv (Some l2) _ => if qlt_b h1 l2 then SFalse else SUnknown
  | RItv (Some l1) _, RItv _ (Some h2) => if qlt_b h2 l1 then SFalse else SUnknown
  | _, _ => SUnknown
  end.

Definition r_cmp (r : rrel) (a b : ritv) : status :=
  match r with
  | QLt => r_lt a b
  | QLe => r_le a b
  | QGt => r_lt b a
  | QGe => r_le b a
  | QEq => r_eq a b
  | QNe => st_not (r_eq a b)
  end.

Definition pairs (a b : ritv) : Q * Q -> Prop := fun p => rgamma a (fst p) /\ rgamma b (snd p).

Ltac qb :=
  repeat match goal with
  | H : Qle_bool _ _ = true |- _ => apply Qle_bool_iff in H
  | H : qlt_b _ _ = true |- _ => apply qlt_b_iff in H
  | H : Qeq_bool _ _ = true |- _ => apply Qeq_bool_iff in H
  | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
  | H : _ || _ = true |- _ => apply orb_true_iff in H; destruct H
  end.

Lemma r_lt_sound : forall a b,
  status_sound (pairs a b) (fun p => fst p < snd p) (r_lt a b).
Proof.
  intros [| [l1 |] [h1 |]] [| [l2 |] [h2 |]]; simpl; auto;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c eqn:? end);
    simpl; auto; qb; intros [x y] [[A1 A2] [B1 B2]]; simpl in *; lra.
Qed.

Lemma r_le_sound : forall a b,
  status_sound (pairs a b) (fun p => fst p <= snd p) (r_le a b).
Proof.
  intros [| [l1 |] [h1 |]] [| [l2 |] [h2 |]]; simpl; auto;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c eqn:? end);
    simpl; auto; qb; intros [x y] [[A1 A2] [B1 B2]]; simpl in *; lra.
Qed.

Lemma r_eq_sound : forall a b,
  status_sound (pairs a b) (fun p => fst p == snd p) (r_eq a b).
Proof.
  intros [| [l1 |] [h1 |]] [| [l2 |] [h2 |]]; simpl; auto;
    repeat (match goal with |- context [if ?c then _ else _] => destruct c eqn:? end);
    simpl; auto; qb; intros [x y] [[A1 A2] [B1 B2]]; simpl in *; lra.
Qed.

Lemma status_swap : forall a b (P : Q -> Q -> Prop) s,
  status_sound (pairs b a) (fun p => P (fst p) (snd p)) s ->
  status_sound (pairs a b) (fun p => P (snd p) (fst p)) s.
Proof.
  intros a b P [] H; simpl in *; auto;
    intros [x y] [Hx Hy]; simpl; exact (H (y, x) (conj Hy Hx)).
Qed.

Theorem r_cmp_sound : forall r a b,
  status_sound (pairs a b) (fun p => c_rel r (fst p) (snd p)) (r_cmp r a b).
Proof.
  intros [] a b; simpl.
  - apply r_lt_sound.
  - apply r_le_sound.
  - apply status_swap. apply r_lt_sound.
  - apply status_swap. apply r_le_sound.
  - apply r_eq_sound.
  - apply (st_not_sound (pairs a b) (fun p => fst p == snd p)). apply r_eq_sound.
Qed.

(** ----- Real value of a C floating-point number ----- *)

(** The exact value of a finite float; [None] for an infinity or NaN,
    which have no real value in ACSL. *)
Definition flt_to_Q {prec emax : Z} (x : flt prec emax) : option Q :=
  match x with
  | B754_zero _ => Some 0
  | B754_finite s m e _ =>
      let n := if s then Z.neg m else Z.pos m in
      if (0 <=? e)%Z then Some (inject_Z (n * 2 ^ e))
      else Some (n # Pos.pow 2 (Z.to_pos (- e)))
  | _ => None
  end.

(** Both zeros denote the real [0]: the comparisons [-0. == 0.],
    [-0. <= 0.] and [0. <= -0.] hold in ACSL. *)
Theorem real_of_signed_zeros : forall prec emax,
  @flt_to_Q prec emax (B754_zero true) = Some 0 /\ @flt_to_Q prec emax (B754_zero false) = Some 0.
Proof. intros. split; reflexivity. Qed.

Theorem real_of_non_finite : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = false -> flt_to_Q x = None.
Proof. intros prec emax [s | s | | s m e Hb]; simpl; intro H; try reflexivity; discriminate. Qed.

(** ========================================================================= *)
(** Part 3: [\max] and [\min] over an integer range with a real body          *)
(** ========================================================================= *)

(** The body of the lambda: real arithmetic on the bound integer. *)
Inductive rexpr : Type :=
| EVar
| EConst (q : Q)
| EAdd (e1 e2 : rexpr)
| ESub (e1 e2 : rexpr)
| EScale (c : Q) (e : rexpr)
| EDivC (e : rexpr) (c : Q).

Fixpoint ceval (e : rexpr) (i : Z) : option Q :=
  match e with
  | EVar => Some (inject_Z i)
  | EConst q => Some q
  | EAdd e1 e2 =>
      match ceval e1 i, ceval e2 i with Some x, Some y => Some (x + y) | _, _ => None end
  | ESub e1 e2 =>
      match ceval e1 i, ceval e2 i with Some x, Some y => Some (x - y) | _, _ => None end
  | EScale c e1 => option_map (Qmult c) (ceval e1 i)
  | EDivC e1 c => match ceval e1 i with Some x => q_div x c | None => None end
  end.

(** Abstract values of the body: a real interval, bottom (the bound
    variable ranges over an empty set), or the integer top that
    [Cvalue_forward.forward_binop_float] returns when it cannot project
    its arguments to floats ([V.topify Origin.Arith]). *)
Inductive nval : Type :=
| NBot
| NReal (r : ritv)
| NTop.

Definition ngamma (v : nval) (q : Q) : Prop :=
  match v with
  | NBot => False
  | NReal r => rgamma r q
  | NTop => Logic.True
  end.

(** [upstream = true]: arithmetic on a bottom operand gives the topified
    integer value; [upstream = false]: bottom is propagated. *)
Definition lift1 (upstream : bool) (f : ritv -> ritv) (a : nval) : nval :=
  match a with
  | NBot => if upstream then NTop else NBot
  | NTop => NTop
  | NReal r => NReal (f r)
  end.

Definition lift2 (upstream : bool) (f : ritv -> ritv -> ritv) (a b : nval) : nval :=
  match a, b with
  | NBot, _ | _, NBot => if upstream then NTop else NBot
  | NTop, _ | _, NTop => NTop
  | NReal x, NReal y => NReal (f x y)
  end.

Fixpoint aeval (upstream : bool) (lo hi : Z) (e : rexpr) : nval :=
  match e with
  | EVar => if (lo <=? hi)%Z then NReal (r_range (inject_Z lo) (inject_Z hi)) else NBot
  | EConst q => NReal (r_single q)
  | EAdd e1 e2 => lift2 upstream r_add (aeval upstream lo hi e1) (aeval upstream lo hi e2)
  | ESub e1 e2 => lift2 upstream r_sub (aeval upstream lo hi e1) (aeval upstream lo hi e2)
  | EScale c e1 => lift1 upstream (r_scale c) (aeval upstream lo hi e1)
  | EDivC e1 c => lift1 upstream (fun r => r_divc r c) (aeval upstream lo hi e1)
  end.

Theorem aeval_sound : forall upstream e lo hi i q,
  (lo <= i <= hi)%Z -> ceval e i = Some q -> ngamma (aeval upstream lo hi e) q.
Proof.
  intros upstream e lo hi i. induction e as [| c0 | | | | ]; intros q Hi Hq; simpl in *.
  - inversion Hq; subst q. destruct (Z.leb_spec lo hi); [| lia].
    simpl. split; rewrite <- Zle_Qle; lia.
  - inversion Hq; subst. simpl. split; apply Qle_refl.
  - destruct (ceval e1 i) as [x |] eqn:E1, (ceval e2 i) as [y |] eqn:E2; try discriminate.
    inversion Hq; subst q.
    specialize (IHe1 x Hi eq_refl). specialize (IHe2 y Hi eq_refl).
    destruct (aeval upstream lo hi e1), (aeval upstream lo hi e2); simpl in *; try contradiction; auto.
    apply r_add_sound; assumption.
  - destruct (ceval e1 i) as [x |] eqn:E1, (ceval e2 i) as [y |] eqn:E2; try discriminate.
    inversion Hq; subst q.
    specialize (IHe1 x Hi eq_refl). specialize (IHe2 y Hi eq_refl).
    destruct (aeval upstream lo hi e1), (aeval upstream lo hi e2); simpl in *; try contradiction; auto.
    apply r_sub_sound; assumption.
  - destruct (ceval e i) as [x |] eqn:E1; try discriminate.
    inversion Hq; subst q. specialize (IHe x Hi eq_refl).
    destruct (aeval upstream lo hi e); simpl in *; try contradiction; auto.
    apply r_scale_sound; assumption.
  - destruct (ceval e i) as [x |] eqn:E1; try discriminate.
    specialize (IHe x Hi eq_refl).
    destruct (aeval upstream lo hi e); simpl in *; try contradiction; auto.
    eapply r_divc_sound; eassumption.
Qed.

(** [Cvalue.V.backward_comp_float_left_true] projects its argument to a
    float; on the topified integer value [Ival.project_float] fails its
    assertion (ival.ml:140): [None] is that crash. *)
Definition backward_left (v r : nval) : option nval :=
  match v with
  | NTop => None
  | _ => Some v
  end.

(** Upstream [eval_quantifier_extremum]: the whole range, then the empty
    sub-ranges below the exact lower bound and above the exact upper
    bound, each reduced by [backward_left]. *)
Definition extremum_upstream (lo hi : Z) (e : rexpr) : option nval :=
  let r := aeval true lo hi e in
  let below := aeval true lo (lo - 1) e in
  let above := aeval true (hi + 1) hi e in
  match backward_left below r, backward_left above r with
  | Some _, Some _ => Some r
  | _, _ => None
  end.

(** Verified evaluation: empty sub-ranges contribute nothing and are
    skipped; bottom is propagated through arithmetic. *)
Definition extremum_fixed (lo hi : Z) (e : rexpr) : option nval :=
  Some (aeval false lo hi e).

(** Specification: the evaluation is total and its value contains the
    value of the body at every point of the range (hence the extremum,
    which is one of them). *)
Definition extremum_spec (impl : Z -> Z -> rexpr -> option nval) : Prop :=
  forall lo hi e, (lo <= hi)%Z ->
    exists v, impl lo hi e = Some v /\
      forall i q, (lo <= i <= hi)%Z -> ceval e i = Some q -> ngamma v q.

Theorem extremum_fixed_satisfies_spec : extremum_spec extremum_fixed.
Proof.
  intros lo hi e Hle. exists (aeval false lo hi e). split; [reflexivity |].
  intros i q Hi Hq. eapply aeval_sound; eassumption.
Qed.

(** The concrete maximum over a range is one of the values of the body,
    so it is contained in every value allowed by [extremum_spec]. *)
Fixpoint cmax_from (e : rexpr) (i : Z) (n : nat) (acc : Q) : option Q :=
  match n with
  | O => Some acc
  | S n' =>
      match ceval e i with
      | Some q => cmax_from e (i + 1) n' (qmax acc q)
      | None => None
      end
  end.

Definition cmax (e : rexpr) (lo hi : Z) : option Q :=
  match ceval e lo with
  | Some q => cmax_from e (lo + 1) (Z.to_nat (hi - lo)) q
  | None => None
  end.

Lemma cmax_from_witness : forall e n i acc m,
  cmax_from e i n acc = Some m ->
  m == acc \/ exists j q, (i <= j < i + Z.of_nat n)%Z /\ ceval e j = Some q /\ m == q.
Proof.
  intros e n. induction n as [| n IH]; intros i acc m H; simpl in H.
  - inversion H; subst. left. reflexivity.
  - destruct (ceval e i) as [q |] eqn:E; [| discriminate].
    destruct (IH _ _ _ H) as [Hm | [j [q' [Hj [Hq' Hm]]]]].
    + destruct (qmax_spec acc q) as [[F1 _] | [F1 _]].
      * right. exists i, q. split; [lia | split; [exact E | rewrite Hm; exact F1]].
      * left. rewrite Hm. exact F1.
    + right. exists j, q'. split; [lia | split; [exact Hq' | exact Hm]].
Qed.

Theorem cmax_in_extremum : forall impl lo hi e m,
  extremum_spec impl -> (lo <= hi)%Z -> cmax e lo hi = Some m ->
  exists v, impl lo hi e = Some v /\ ngamma v m.
Proof.
  intros impl lo hi e m Hspec Hle Hm.
  destruct (Hspec lo hi e Hle) as [v [Hv Hg]].
  exists v. split; [exact Hv |].
  unfold cmax in Hm. destruct (ceval e lo) as [q |] eqn:E; [| discriminate].
  destruct (cmax_from_witness _ _ _ _ _ Hm) as [Hq | [j [q' [Hj [Hq' Hmq]]]]].
  - destruct v; simpl in *; auto.
    + exact (Hg lo q (conj (Z.le_refl _) Hle) E).
    + apply rgamma_compat with (x := q); [symmetry; exact Hq |].
      exact (Hg lo q (conj (Z.le_refl _) Hle) E).
  - destruct v; simpl in *; auto.
    + assert (lo <= j <= hi)%Z by lia. exact (Hg j q' H Hq').
    + assert (lo <= j <= hi)%Z by lia.
      apply rgamma_compat with (x := q'); [symmetry; exact Hmq |].
      exact (Hg j q' H Hq').
Qed.
