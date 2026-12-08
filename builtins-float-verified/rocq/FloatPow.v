From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes PowParity FloatBuiltins.
Import ListNotations.

Open Scope Z_scope.

(** * pow ([Float_interval.pow], float_interval.ml:871-929).

    The transformer mirrors upstream: the base interval is split by sign; a
    non-negative base is evaluated at the corners of its box, a non-positive
    one at the corners of its even-exponent and odd-exponent boxes, with the
    NaN and special results of non-integer exponents.  The corner evaluation
    is sound under the explicit premise [pow_mono_spec] on the libm [pow].
    [pow] adds the fix of bug_pow_nan_special_values (issue #106) on top of
    the upstream shape [pow_shape]. *)

(** ------------------------------------------------------------------------- *)
(** pow ([pow], float_interval.ml:918-929).                                    *)
(** ------------------------------------------------------------------------- *)

Definition one_v (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : fval prec emax :=
  FItv (f_one prec emax Hprec Hmax) (f_one prec emax Hprec Hmax) false.

Definition is_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv b e n => negb n && flt_eqb prec emax b (f_one prec emax Hprec Hmax)
                  && flt_eqb prec emax e (f_one prec emax Hprec Hmax)
  end.

Definition is_a_zero (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv b e n => negb n && is_zero_flt prec emax b && is_zero_flt prec emax e
  end.

Definition contains_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv b e _ => flt_leb prec emax b (f_one prec emax Hprec Hmax)
                  && flt_leb prec emax (f_one prec emax Hprec Hmax) e
  end.

(** Upstream [extrema] (float_interval.ml:871-876): minimum and maximum of
    [op] at the four corners of [[b1, e1] x [b2, e2]]. *)
Definition extrema (prec emax : Z) (op : bin_fn prec emax) (b1 e1 b2 e2 : flt prec emax)
  : flt prec emax * flt prec emax :=
  let a := op b1 b2 in let b := op b1 e2 in let c := op e1 b2 in let d := op e1 e2 in
  (flt_min prec emax a (flt_min prec emax b (flt_min prec emax c d)),
   flt_max prec emax a (flt_max prec emax b (flt_max prec emax c d))).

(** [Bottom.join] and [Bottom.List.join_values join]. *)
Definition join_opt (prec emax : Z) (a b : option (fval prec emax)) : option (fval prec emax) :=
  match a, b with
  | None, r => r
  | r, None => r
  | Some u, Some v => Some (FvalLattice.join prec emax u v)
  end.

Fixpoint join_all (prec emax : Z) (l : list (option (fval prec emax))) : option (fval prec emax) :=
  match l with
  | nil => None
  | o :: r => join_opt prec emax o (join_all prec emax r)
  end.

(** [split_by_sign] (float_interval.ml:248-251). *)
Definition split_by_sign (prec emax : Z) (b e : flt prec emax)
  : option (flt prec emax * flt prec emax) * option (flt prec emax * flt prec emax) :=
  if flt_leb prec emax e (flt_neg_zero prec emax) then (Some (b, e), None)
  else if flt_leb prec emax (flt_pos_zero prec emax) b then (None, Some (b, e))
  else (Some (b, flt_neg_zero prec emax), Some (flt_pos_zero prec emax, e)).

(** [pow_positive_x] (float_interval.ml:912-916). *)
Definition pow_pos_x (prec emax : Z) (pw : bin_fn prec emax) (bx ex yb ye : flt prec emax) : fval prec emax :=
  let '(mn, mx) := extrema prec emax pw bx ex yb ye in mk_itv prec emax false mn mx.

(** Corner part of [pow_negative_x] (float_interval.ml:878-893, 903). *)
Definition pow_neg_main (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (bx ex yb ye : flt prec emax) : option (fval prec emax) :=
  let sp := split_by_parity prec emax Hprec Hmax yb ye in
  match match fst sp, snd sp with
        | None, None => None
        | Some (l, h), None => Some (extrema prec emax pw bx ex l h)
        | None, Some (l, h) => Some (extrema prec emax pw bx ex l h)
        | Some (l1, h1), Some (l2, h2) =>
            Some (fst (extrema prec emax pw bx ex l2 h2), snd (extrema prec emax pw bx ex l1 h1))
        end with
  | None => None
  | Some (mn, mx) => if flt_leb prec emax mn mx then Some (mk_itv prec emax false mn mx) else None
  end.

(** [pow_negative_x] (float_interval.ml:878-910). *)
Definition pow_neg_x (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (bx ex yb ye : flt prec emax) : option (fval prec emax) :=
  let nonint := contains_finite_nonint prec emax Hprec Hmax yb ye in
  let nan := flt_ltb prec emax (flt_neg_inf prec emax) ex && flt_ltb prec emax bx (flt_neg_zero prec emax)
             && nonint in
  let neg_nonint := nonint && flt_ltb prec emax yb (flt_neg_zero prec emax) in
  let pos_nonint := nonint && flt_ltb prec emax (flt_pos_zero prec emax) ye in
  let ninf := flt_eqb prec emax bx (flt_neg_inf prec emax) in
  let zx := flt_eqb prec emax ex (flt_neg_zero prec emax) in
  join_all prec emax
    (pow_neg_main prec emax Hprec Hmax pw bx ex yb ye ::
     (if nan then Some FNaN else None) ::
     (if ninf && neg_nonint then Some (FvalSpec.singleton prec emax (flt_pos_zero prec emax)) else None) ::
     (if ninf && pos_nonint then Some (FvalSpec.singleton prec emax (flt_pos_inf prec emax)) else None) ::
     (if zx && neg_nonint then Some (FvalSpec.singleton prec emax (flt_pos_inf prec emax)) else None) ::
     (if zx && pos_nonint then Some (FvalSpec.singleton prec emax (flt_pos_zero prec emax)) else None) :: nil).

(** Body of upstream [pow] under the [>>%] monad (float_interval.ml:921-929);
    the [Bottom.non_bottom] failure is replaced by [top]. *)
Definition pow_itv (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (nan : bool) (bx ex yb ye : flt prec emax) : fval prec emax :=
  let '(neg, pos) := split_by_sign prec emax bx ex in
  let pos_r := match pos with Some (b, e) => Some (pow_pos_x prec emax pw b e yb ye) | None => None end in
  let neg_r := match neg with Some (b, e) => pow_neg_x prec emax Hprec Hmax pw b e yb ye | None => None end in
  let nan_r := if nan then Some FNaN else None in
  match join_all prec emax (pos_r :: neg_r :: nan_r :: nil) with
  | Some v => v
  | None => FvalSpec.top prec emax
  end.

(** Upstream [pow] (float_interval.ml:918-929): [is_one x || is_a_zero y]
    first, then the [>>%] monad, which returns NaN as soon as one operand is
    NaN-only. *)
Definition pow_shape (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  if is_one prec emax Hprec Hmax x || is_a_zero prec emax y then one_v prec emax Hprec Hmax
  else match x, y with
       | FItv b1 e1 n1, FItv b2 e2 n2 => pow_itv prec emax Hprec Hmax pw (n1 || n2) b1 e1 b2 e2
       | _, _ => FNaN
       end.

Definition add_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (c : bool) (r : fval prec emax) : fval prec emax :=
  if c then FvalLattice.join prec emax r (one_v prec emax Hprec Hmax) else r.

(** Fix of bug_pow_nan_special_values: C99 F.9.4.4 gives pow(x, +-0) = 1 for
    every x (NaN included) and pow(+1, y) = 1 for every y (NaN included). *)
Definition pow (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  let r := pow_shape prec emax Hprec Hmax pw x y in
  let r := add_one prec emax Hprec Hmax
             (FvalSpec.contains_nan prec emax x && FvalSpec.contains_a_zero prec emax y) r in
  add_one prec emax Hprec Hmax
    (FvalSpec.contains_nan prec emax y && contains_one prec emax Hprec Hmax x) r.

(** Annex F premises on the libm [pow]. *)
Definition pow_zero_spec {prec emax : Z} (one : flt prec emax) (pw : bin_fn prec emax) : Prop :=
  forall a c, is_zero_flt prec emax c = true -> pw a c = one.

Definition pow_one_spec {prec emax : Z} (one : flt prec emax) (pw : bin_fn prec emax) : Prop :=
  forall c, pw one c = one.

Definition pow_nan_spec {prec emax : Z} (one : flt prec emax) (pw : bin_fn prec emax) : Prop :=
  forall a c, (flt_is_nan prec emax a = true \/ flt_is_nan prec emax c = true) ->
  is_zero_flt prec emax c = false -> a <> one -> flt_is_nan prec emax (pw a c) = true.

(** Premises behind the corner evaluation of upstream [pow]: [pw] is
    separately monotone (in either direction) on each box upstream evaluates
    at its corners.  C99 Annex F does not guarantee them for a libm [pow]
    (upstream assumes them, see the comments of [pow_negative_x] and
    [pow_positive_x]); they are recorded in TCB_AUDIT.md. *)
Definition between {prec emax : Z} (a b c : flt prec emax) : Prop :=
  (flt_le a c /\ flt_le c b) \/ (flt_le b c /\ flt_le c a).

(** Base in [+0, +inf], any non-NaN exponent. *)
Definition pow_pos_spec {prec emax : Z} (pw : bin_fn prec emax) : Prop :=
  (forall y x1 x x2, flt_is_nan prec emax y = false -> flt_le (flt_pos_zero prec emax) x1 ->
     flt_le x1 x -> flt_le x x2 -> between (pw x1 y) (pw x2 y) (pw x y)) /\
  (forall x y1 y y2, flt_le (flt_pos_zero prec emax) x -> flt_le y1 y -> flt_le y y2 ->
     between (pw x y1) (pw x y2) (pw x y)).

(** Base in [-inf, -0], exponents in [P] (the even integers and infinities,
    or the odd integers), results satisfying [S] (their sign). *)
Definition pow_neg_spec {prec emax : Z} (P : flt prec emax -> bool) (S : flt prec emax -> Prop)
  (pw : bin_fn prec emax) : Prop :=
  (forall y x1 x x2, P y = true -> flt_le x1 x -> flt_le x x2 -> flt_le x2 (flt_neg_zero prec emax) ->
     between (pw x1 y) (pw x2 y) (pw x y)) /\
  (forall x y1 y y2, flt_le x (flt_neg_zero prec emax) -> P y1 = true -> P y = true -> P y2 = true ->
     flt_le y1 y -> flt_le y y2 -> between (pw x y1) (pw x y2) (pw x y)) /\
  (forall x y, flt_le x (flt_neg_zero prec emax) -> P y = true -> S (pw x y)).

(** C99 F.10.4.4 on a non-positive base and a finite non-integer exponent. *)
Definition pow_nonint_spec {prec emax : Z} (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) : Prop :=
  forall x y, flt_le x (flt_neg_zero prec emax) -> flt_is_finite prec emax y = true ->
    flt_is_int prec emax Hprec Hmax y = false ->
    (flt_lt (flt_neg_inf prec emax) x -> flt_lt x (flt_neg_zero prec emax) ->
       flt_is_nan prec emax (pw x y) = true) /\
    (x = flt_neg_inf prec emax ->
       (flt_lt y (flt_neg_zero prec emax) -> pw x y = flt_pos_zero prec emax) /\
       (flt_lt (flt_pos_zero prec emax) y -> pw x y = flt_pos_inf prec emax)) /\
    (x = flt_neg_zero prec emax ->
       (flt_lt y (flt_neg_zero prec emax) -> pw x y = flt_pos_inf prec emax) /\
       (flt_lt (flt_pos_zero prec emax) y -> pw x y = flt_pos_zero prec emax)).

Definition pow_mono_spec {prec emax : Z} (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) : Prop :=
  pow_pos_spec pw /\
  pow_neg_spec (flt_is_even_inf prec emax Hprec Hmax) (fun r => flt_le (flt_pos_zero prec emax) r) pw /\
  pow_neg_spec (flt_is_odd prec emax Hprec Hmax) (fun r => flt_le r (flt_neg_zero prec emax)) pw /\
  pow_nonint_spec Hprec Hmax pw.

Lemma one_v_wf : forall prec emax Hp Hm, wf (one_v prec emax Hp Hm).
Proof. intros. unfold one_v, wf. apply flt_le_refl; [exact Hp | exact Hm | apply f_one_not_nan]. Qed.

Lemma one_v_gamma : forall prec emax Hp Hm, gamma (one_v prec emax Hp Hm) (f_one prec emax Hp Hm).
Proof.
  intros. unfold one_v, gamma. rewrite f_one_not_nan.
  split; apply flt_le_refl; [exact Hp | exact Hm | apply f_one_not_nan | exact Hp | exact Hm | apply f_one_not_nan].
Qed.

Lemma add_one_wf : forall prec emax Hp Hm c (r : fval prec emax),
  wf r -> wf (add_one prec emax Hp Hm c r).
Proof.
  intros prec emax Hp Hm [] r H; simpl; [apply join_wf; [exact Hp | exact Hm | exact H | apply one_v_wf] | exact H].
Qed.

Lemma add_one_sound : forall prec emax Hp Hm c (r : fval prec emax) z,
  wf r -> gamma r z -> gamma (add_one prec emax Hp Hm c r) z.
Proof.
  intros prec emax Hp Hm [] r z Hw H; simpl; [| exact H].
  apply join_sound_l; [exact Hp | exact Hm | exact Hw | apply one_v_wf | exact H].
Qed.

Lemma add_one_one : forall prec emax Hp Hm (r : fval prec emax),
  wf r -> gamma (add_one prec emax Hp Hm true r) (f_one prec emax Hp Hm).
Proof.
  intros prec emax Hp Hm r Hw. simpl.
  apply join_sound_r; [exact Hp | exact Hm | exact Hw | apply one_v_wf | apply one_v_gamma].
Qed.

Lemma one_rank_ge2 : forall prec emax Hp Hm,
  flt_is_nan prec emax (f_one prec emax Hp Hm) = false.
Proof. intros. apply f_one_not_nan. Qed.

Lemma contains_a_zero_of_gamma : forall prec emax (y : fval prec emax) c,
  1 < prec -> prec < emax ->
  gamma y c -> is_zero_flt prec emax c = true -> FvalSpec.contains_a_zero prec emax y = true.
Proof.
  intros prec emax [| b e n] c Hp Hm Hy Hz.
  - unfold gamma in Hy. rewrite rank_is_zero in Hz by assumption.
    apply flt_is_nan_iff in Hy. subst c. rewrite rank_nan in Hz.
    pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hz.
    destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz; lia.
  - rewrite rank_is_zero in Hz by assumption.
    destruct (gamma_itv_rank prec emax b e c n Hp Hm Hy) as [[Hn _] | [Hn [Hb [He Hr]]]].
    + apply flt_is_nan_iff in Hn. subst c. rewrite rank_nan in Hz.
      pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hz.
      destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz; lia.
    + unfold FvalSpec.contains_a_zero, FvalSpec.contains_neg_zero, FvalSpec.contains_pos_zero.
      rewrite !flt_leb_rank by assumption. rewrite rank_neg_zero, rank_pos_zero.
      apply orb_true_iff in Hz. destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz;
        apply orb_true_iff; [right | left]; apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma contains_one_of_gamma : forall prec emax Hp Hm (x : fval prec emax),
  gamma x (f_one prec emax Hp Hm) -> contains_one prec emax Hp Hm x = true.
Proof.
  intros prec emax Hp Hm [| b e n] Hx.
  - unfold gamma in Hx. rewrite f_one_not_nan in Hx. discriminate.
  - destruct (gamma_itv_rank prec emax b e _ n Hp Hm Hx) as [[Hn _] | [Hn [Hb [He Hr]]]].
    + rewrite f_one_not_nan in Hn. discriminate.
    + simpl. rewrite !flt_leb_rank by assumption. apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma is_one_gamma : forall prec emax Hp Hm (x : fval prec emax) a,
  is_one prec emax Hp Hm x = true -> gamma x a -> a = f_one prec emax Hp Hm.
Proof.
  intros prec emax Hp Hm [| b e n] a H Ha; [discriminate |].
  simpl in H. apply andb_true_iff in H as [H He]. apply andb_true_iff in H as [Hn Hb].
  apply negb_true_iff in Hn. subst n.
  apply (flt_eqb_eq prec emax _ _ Hp Hm) in Hb. apply (flt_eqb_eq prec emax _ _ Hp Hm) in He. subst b e.
  destruct (gamma_itv_rank prec emax _ _ a false Hp Hm Ha) as [[_ Hf] | [_ [_ [_ Hr]]]]; [discriminate |].
  apply flt_rank_inj; [exact Hp | exact Hm | lia].
Qed.

Lemma is_a_zero_gamma : forall prec emax (y : fval prec emax) c,
  1 < prec -> prec < emax ->
  is_a_zero prec emax y = true -> gamma y c -> is_zero_flt prec emax c = true.
Proof.
  intros prec emax [| b e n] c Hp Hm H Hc; [discriminate |].
  simpl in H. apply andb_true_iff in H as [H He]. apply andb_true_iff in H as [Hn Hb].
  apply negb_true_iff in Hn. subst n.
  rewrite rank_is_zero in Hb, He |- * by assumption.
  destruct (gamma_itv_rank prec emax b e c false Hp Hm Hc) as [[_ Hf] | [_ [_ [_ Hr]]]]; [discriminate |].
  apply orb_true_iff in Hb, He.
  destruct Hb as [Hb | Hb]; destruct He as [He | He]; apply Z.eqb_eq in Hb; apply Z.eqb_eq in He;
    apply orb_true_iff; destruct (Z.eq_dec (flt_rank prec emax c) 1);
    [left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia | left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia
    |left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia | left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia].
Qed.


(** ------------------------------------------------------------------------- *)
(** Well-formedness.                                                           *)
(** ------------------------------------------------------------------------- *)

Definition owf {prec emax : Z} (o : option (fval prec emax)) : Prop :=
  match o with Some v => wf v | None => Logic.True end.

Lemma join_opt_wf : forall prec emax (a b : option (fval prec emax)),
  1 < prec -> prec < emax -> owf a -> owf b -> owf (join_opt prec emax a b).
Proof.
  intros prec emax [u |] [v |] Hp Hm Ha Hb; simpl in *; try exact I; try assumption.
  apply join_wf; assumption.
Qed.

Lemma join_all_wf : forall prec emax (l : list (option (fval prec emax))),
  1 < prec -> prec < emax -> (forall o, In o l -> owf o) -> owf (join_all prec emax l).
Proof.
  intros prec emax l Hp Hm. induction l as [| o r IH]; intro H; simpl; [exact I |].
  apply join_opt_wf; [exact Hp | exact Hm | apply H; left; reflexivity |].
  apply IH. intros o' Ho'. apply H. right. exact Ho'.
Qed.

Lemma join_all_sound : forall prec emax (l : list (option (fval prec emax))) v z,
  1 < prec -> prec < emax -> (forall o, In o l -> owf o) ->
  In (Some v) l -> gamma v z -> exists w, join_all prec emax l = Some w /\ gamma w z.
Proof.
  intros prec emax l v z Hp Hm. induction l as [| o r IH]; intros Hw Hin Hv; [destruct Hin |].
  assert (Wr : owf (join_all prec emax r))
    by (apply join_all_wf; [exact Hp | exact Hm | intros; apply Hw; right; assumption]).
  simpl. destruct Hin as [-> | Hin].
  - assert (Wv : wf v) by exact (Hw (Some v) (or_introl eq_refl)).
    destruct (join_all prec emax r) as [u |]; simpl.
    + eexists. split; [reflexivity |]. apply join_sound_l; assumption.
    + eexists. split; [reflexivity | exact Hv].
  - destruct IH as [w [Ew Gw]]; [intros; apply Hw; right; assumption | exact Hin | exact Hv |].
    rewrite Ew. destruct o as [u |]; simpl.
    + assert (Wu : wf u) by exact (Hw (Some u) (or_introl eq_refl)).
      rewrite Ew in Wr. eexists. split; [reflexivity |]. apply join_sound_r; assumption.
    + eexists. split; [reflexivity | exact Gw].
Qed.

Lemma pow_pos_x_wf : forall prec emax (pw : bin_fn prec emax) bx ex yb ye,
  1 < prec -> prec < emax -> wf (pow_pos_x prec emax pw bx ex yb ye).
Proof. intros. unfold pow_pos_x, extrema. apply mk_itv_wf; assumption. Qed.

Lemma pow_neg_main_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) bx ex yb ye,
  owf (pow_neg_main prec emax Hp Hm pw bx ex yb ye).
Proof.
  intros. unfold pow_neg_main. cbv zeta.
  destruct (fst _) as [[l1 h1] |]; destruct (snd _) as [[l2 h2] |]; simpl; try exact I;
    destruct (flt_leb _ _ _ _); simpl; try exact I; apply mk_itv_wf; assumption.
Qed.

Lemma pow_neg_x_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) bx ex yb ye,
  owf (pow_neg_x prec emax Hp Hm pw bx ex yb ye).
Proof.
  intros. unfold pow_neg_x. cbv zeta. apply join_all_wf; [exact Hp | exact Hm |].
  intros o Ho. destruct Ho as [Ho | Ho].
  - subst o. apply pow_neg_main_wf.
  - repeat (destruct Ho as [Ho | Ho];
            [subst o; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
             cbn [owf]; try exact I; apply singleton_wf; assumption |]).
    destruct Ho.
Qed.

Lemma pow_itv_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) nan bx ex yb ye,
  wf (pow_itv prec emax Hp Hm pw nan bx ex yb ye).
Proof.
  intros. unfold pow_itv. destruct (split_by_sign prec emax bx ex) as [neg pos].
  match goal with |- context [join_all prec emax ?l] =>
    assert (W : owf (join_all prec emax l)) end.
  { apply join_all_wf; [exact Hp | exact Hm |].
    intros o [Ho | [Ho | [Ho | []]]]; subst o.
    - destruct pos as [[b e] |]; [apply pow_pos_x_wf; assumption | exact I].
    - destruct neg as [[b e] |]; [apply pow_neg_x_wf | exact I].
    - destruct nan; exact I. }
  destruct (join_all _ _ _); [exact W | apply top_wf; assumption].
Qed.

Lemma pow_shape_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) x y,
  wf (pow_shape prec emax Hp Hm pw x y).
Proof.
  intros prec emax Hp Hm pw x y. unfold pow_shape.
  destruct (_ || _); [apply one_v_wf |].
  destruct x, y; try exact I; apply pow_itv_wf.
Qed.

Theorem pow_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) x y,
  wf (pow prec emax Hp Hm pw x y).
Proof. intros. unfold pow. apply add_one_wf, add_one_wf, pow_shape_wf. Qed.

(** ------------------------------------------------------------------------- *)
(** Corner evaluation.                                                         *)
(** ------------------------------------------------------------------------- *)

Lemma flt_le_ranks : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax -> flt_le u v ->
  flt_is_nan prec emax u = false /\ flt_is_nan prec emax v = false /\
  flt_rank prec emax u <= flt_rank prec emax v.
Proof. intros. apply (flt_le_rank prec emax _ _ H H0). exact H1. Qed.

Ltac nan_mm := unfold flt_min, flt_max; repeat (destruct (flt_leb _ _ _ _)); assumption.

(** The value at a point of a box between the four corner values, when the
    function is between its values at the ends of each coordinate segment. *)
Lemma corner4 : forall prec emax (a1 a2 z c11 c12 c21 c22 : flt prec emax),
  1 < prec -> prec < emax ->
  between a1 a2 z -> between c11 c21 a1 -> between c12 c22 a2 ->
  flt_le (flt_min prec emax c11 (flt_min prec emax c12 (flt_min prec emax c21 c22))) z /\
  flt_le z (flt_max prec emax c11 (flt_max prec emax c12 (flt_max prec emax c21 c22))).
Proof.
  intros prec emax a1 a2 z c11 c12 c21 c22 Hp Hm H1 H2 H3. unfold between in *.
  destruct H1 as [[A B] | [A B]]; destruct H2 as [[C D] | [C D]]; destruct H3 as [[E F] | [E F]];
    apply (flt_le_ranks prec emax _ _ Hp Hm) in A as [NA1 [NA2 A]];
    apply (flt_le_ranks prec emax _ _ Hp Hm) in B as [NB1 [NB2 B]];
    apply (flt_le_ranks prec emax _ _ Hp Hm) in C as [NC1 [NC2 C]];
    apply (flt_le_ranks prec emax _ _ Hp Hm) in D as [ND1 [ND2 D]];
    apply (flt_le_ranks prec emax _ _ Hp Hm) in E as [NE1 [NE2 E]];
    apply (flt_le_ranks prec emax _ _ Hp Hm) in F as [NF1 [NF2 F]];
    (split; apply le_of_rank; try assumption; try nan_mm;
     rewrite ?rank_min, ?rank_max by assumption; lia).
Qed.

Lemma between_l : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax -> flt_is_nan prec emax u = false -> flt_is_nan prec emax v = false ->
  between u v u.
Proof.
  intros prec emax u v Hp Hm Hu Hv. unfold between.
  destruct (flt_le_total prec emax u v Hp Hm Hu Hv); [left | right]; split; try assumption;
    apply flt_le_refl; assumption.
Qed.

Lemma between_r : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax -> flt_is_nan prec emax u = false -> flt_is_nan prec emax v = false ->
  between u v v.
Proof.
  intros prec emax u v Hp Hm Hu Hv. unfold between.
  destruct (flt_le_total prec emax u v Hp Hm Hu Hv); [left | right]; split; try assumption;
    apply flt_le_refl; assumption.
Qed.

Theorem pow_pos_x_sound : forall prec emax (pw : bin_fn prec emax) bx ex yb ye a c,
  1 < prec -> prec < emax -> pow_pos_spec pw ->
  flt_le (flt_pos_zero prec emax) bx -> flt_le bx a -> flt_le a ex ->
  flt_le yb c -> flt_le c ye ->
  gamma (pow_pos_x prec emax pw bx ex yb ye) (pw a c).
Proof.
  intros prec emax pw bx ex yb ye a c Hp Hm [PX PY] H0 Hba Hae Hyc Hce.
  assert (H0a : flt_le (flt_pos_zero prec emax) a) by (eapply flt_le_trans; eassumption).
  pose proof (PY a yb c ye H0a Hyc Hce) as Y.
  pose proof (PX yb bx a ex (flt_le_nan_l _ _ _ _ Hyc) H0 Hba Hae) as X1.
  pose proof (PX ye bx a ex (flt_le_nan_r _ _ _ _ Hce) H0 Hba Hae) as X2.
  destruct (corner4 prec emax _ _ _ _ _ _ _ Hp Hm Y X1 X2) as [L U].
  unfold pow_pos_x, extrema. apply mk_itv_sound; [exact Hp | exact Hm |].
  rewrite (flt_le_nan_r _ _ _ _ L). split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** Negative bases.                                                            *)
(** ------------------------------------------------------------------------- *)

Lemma main_of_bounds : forall prec emax (mn mx z : flt prec emax),
  1 < prec -> prec < emax -> flt_le mn z -> flt_le z mx ->
  exists v, (if flt_leb prec emax mn mx then Some (mk_itv prec emax false mn mx) else None) = Some v /\
            gamma v z.
Proof.
  intros prec emax mn mx z Hp Hm H1 H2.
  assert (H : flt_le mn mx) by (eapply flt_le_trans; eassumption).
  rewrite flt_leb_rank by assumption.
  apply (flt_le_ranks prec emax _ _ Hp Hm) in H as [N1 [N2 R]].
  replace (flt_rank prec emax mn <=? flt_rank prec emax mx) with true by (symmetry; apply Z.leb_le; exact R).
  eexists. split; [reflexivity |]. apply mk_itv_sound; [exact Hp | exact Hm |].
  rewrite (flt_le_nan_r _ _ _ _ H1). split; assumption.
Qed.

Lemma pow_neg_main_even : forall prec emax Hp Hm (pw : bin_fn prec emax) bx ex yb ye a c,
  pow_zero_spec (f_one prec emax Hp Hm) pw -> pow_mono_spec Hp Hm pw ->
  flt_le bx a -> flt_le a ex -> flt_le ex (flt_neg_zero prec emax) ->
  flt_le yb c -> flt_le c ye -> flt_is_even_inf prec emax Hp Hm c = true ->
  exists v, pow_neg_main prec emax Hp Hm pw bx ex yb ye = Some v /\ gamma v (pw a c).
Proof.
  intros prec emax Hp Hm pw bx ex yb ye a c PZ [_ [[EX [EY ES]] [[OX [OY OS]] _]]] Hba Hae He0 Hyc Hce Hc.
  assert (Ha0 : flt_le a (flt_neg_zero prec emax)) by (eapply flt_le_trans; eassumption).
  assert (Hb0 : flt_le bx (flt_neg_zero prec emax)) by (eapply flt_le_trans; eassumption).
  destruct (split_even_cover prec emax Hp Hm yb ye c Hyc Hce Hc) as [lo [hi [Ev [Hlo Hhi]]]].
  destruct (split_even_ends prec emax Hp Hm yb ye lo hi (flt_le_nan_l _ _ _ _ Hyc) (flt_le_nan_r _ _ _ _ Hce) Ev)
    as [Elo Ehi].
  pose proof (ES a lo Ha0 Elo) as Slo. pose proof (ES a hi Ha0 Ehi) as Shi.
  assert (Y : between (pw a lo) (pw a hi) (pw a c)).
  { destruct Hlo as [Hlo | [Zlo Zc]].
    - destruct Hhi as [Hhi | [Zc Zhi]]; [apply EY; assumption |].
      rewrite (PZ a c Zc), <- (PZ a hi Zhi).
      apply between_r; [exact Hp | exact Hm | exact (flt_le_nan_r _ _ _ _ Slo) | exact (flt_le_nan_r _ _ _ _ Shi)].
    - rewrite (PZ a c Zc), <- (PZ a lo Zlo).
      apply between_l; [exact Hp | exact Hm | exact (flt_le_nan_r _ _ _ _ Slo) | exact (flt_le_nan_r _ _ _ _ Shi)]. }
  pose proof (EX lo bx a ex Elo Hba Hae He0) as X1.
  pose proof (EX hi bx a ex Ehi Hba Hae He0) as X2.
  destruct (corner4 prec emax _ _ _ _ _ _ _ Hp Hm Y X1 X2) as [L U].
  pose proof (ES a c Ha0 Hc) as Sc.
  unfold pow_neg_main. cbv zeta. rewrite Ev.
  destruct (snd (split_by_parity prec emax Hp Hm yb ye)) as [[l2 h2] |] eqn:Od.
  - destruct (split_odd_ends prec emax Hp Hm yb ye l2 h2 (flt_le_nan_l _ _ _ _ Hyc) (flt_le_nan_r _ _ _ _ Hce) Od)
      as [Ol2 Oh2].
    assert (So' : forall x y, flt_le x (flt_neg_zero prec emax) -> flt_is_odd prec emax Hp Hm y = true ->
                    flt_is_nan prec emax (pw x y) = false)
      by (intros; exact (flt_le_nan_l _ _ _ _ (OS _ _ H H0))).
    pose proof (OS bx l2 Hb0 Ol2) as So.
    apply main_of_bounds; [exact Hp | exact Hm | | exact U].
    unfold extrema. cbn [fst].
    apply (flt_le_ranks prec emax _ _ Hp Hm) in So as [N1 [_ R1]].
    apply (flt_le_ranks prec emax _ _ Hp Hm) in Sc as [_ [N2 R2]].
    apply le_of_rank; [exact Hp | exact Hm | | exact N2 |].
    + unfold flt_min. repeat (destruct (flt_leb _ _ _ _)); apply So'; assumption.
    + rewrite rank_min by assumption. rewrite rank_neg_zero in R1. change (flt_rank prec emax (flt_pos_zero prec emax)) with 1 in R2. lia.
  - apply main_of_bounds; [exact Hp | exact Hm | exact L | exact U].
Qed.

Lemma pow_neg_main_odd : forall prec emax Hp Hm (pw : bin_fn prec emax) bx ex yb ye a c,
  pow_mono_spec Hp Hm pw ->
  flt_le bx a -> flt_le a ex -> flt_le ex (flt_neg_zero prec emax) ->
  flt_le yb c -> flt_le c ye -> flt_is_odd prec emax Hp Hm c = true ->
  exists v, pow_neg_main prec emax Hp Hm pw bx ex yb ye = Some v /\ gamma v (pw a c).
Proof.
  intros prec emax Hp Hm pw bx ex yb ye a c [_ [[EX [EY ES]] [[OX [OY OS]] _]]] Hba Hae He0 Hyc Hce Hc.
  assert (Ha0 : flt_le a (flt_neg_zero prec emax)) by (eapply flt_le_trans; eassumption).
  assert (Hb0 : flt_le bx (flt_neg_zero prec emax)) by (eapply flt_le_trans; eassumption).
  destruct (split_odd_cover prec emax Hp Hm yb ye c Hyc Hce Hc) as [lo [hi [Od [Hlo Hhi]]]].
  destruct (split_odd_ends prec emax Hp Hm yb ye lo hi (flt_le_nan_l _ _ _ _ Hyc) (flt_le_nan_r _ _ _ _ Hce) Od)
    as [Olo Ohi].
  pose proof (OY a lo c hi Ha0 Olo Hc Ohi Hlo Hhi) as Y.
  pose proof (OX lo bx a ex Olo Hba Hae He0) as X1.
  pose proof (OX hi bx a ex Ohi Hba Hae He0) as X2.
  destruct (corner4 prec emax _ _ _ _ _ _ _ Hp Hm Y X1 X2) as [L U].
  pose proof (OS a c Ha0 Hc) as Sc.
  unfold pow_neg_main. cbv zeta. rewrite Od.
  destruct (fst (split_by_parity prec emax Hp Hm yb ye)) as [[l1 h1] |] eqn:Ev.
  - destruct (split_even_ends prec emax Hp Hm yb ye l1 h1 (flt_le_nan_l _ _ _ _ Hyc) (flt_le_nan_r _ _ _ _ Hce) Ev)
      as [El1 Eh1].
    assert (Se : forall x y, flt_le x (flt_neg_zero prec emax) -> flt_is_even_inf prec emax Hp Hm y = true ->
                   flt_is_nan prec emax (pw x y) = false)
      by (intros; exact (flt_le_nan_r _ _ _ _ (ES _ _ H H0))).
    pose proof (ES bx l1 Hb0 El1) as So.
    apply main_of_bounds; [exact Hp | exact Hm | exact L |].
    unfold extrema. cbn [snd].
    apply (flt_le_ranks prec emax _ _ Hp Hm) in So as [_ [N1 R1]].
    apply (flt_le_ranks prec emax _ _ Hp Hm) in Sc as [N2 [_ R2]].
    apply le_of_rank; [exact Hp | exact Hm | exact N2 | |].
    + unfold flt_max. repeat (destruct (flt_leb _ _ _ _)); apply Se; assumption.
    + rewrite rank_max by assumption. rewrite rank_neg_zero in R2.
      change (flt_rank prec emax (flt_pos_zero prec emax)) with 1 in R1. lia.
  - apply main_of_bounds; [exact Hp | exact Hm | exact L | exact U].
Qed.

Theorem pow_neg_x_sound : forall prec emax Hp Hm (pw : bin_fn prec emax) bx ex yb ye a c,
  pow_zero_spec (f_one prec emax Hp Hm) pw -> pow_mono_spec Hp Hm pw ->
  flt_le bx a -> flt_le a ex -> flt_le ex (flt_neg_zero prec emax) ->
  flt_le yb c -> flt_le c ye ->
  exists w, pow_neg_x prec emax Hp Hm pw bx ex yb ye = Some w /\ gamma w (pw a c).
Proof.
  intros prec emax Hp Hm pw bx ex yb ye a c PZ PM Hba Hae He0 Hyc Hce.
  assert (W : forall o, In o
     (pow_neg_main prec emax Hp Hm pw bx ex yb ye ::
      (if flt_ltb prec emax (flt_neg_inf prec emax) ex && flt_ltb prec emax bx (flt_neg_zero prec emax)
          && contains_finite_nonint prec emax Hp Hm yb ye then Some FNaN else None) ::
      (if flt_eqb prec emax bx (flt_neg_inf prec emax) &&
          (contains_finite_nonint prec emax Hp Hm yb ye && flt_ltb prec emax yb (flt_neg_zero prec emax))
       then Some (FvalSpec.singleton prec emax (flt_pos_zero prec emax)) else None) ::
      (if flt_eqb prec emax bx (flt_neg_inf prec emax) &&
          (contains_finite_nonint prec emax Hp Hm yb ye && flt_ltb prec emax (flt_pos_zero prec emax) ye)
       then Some (FvalSpec.singleton prec emax (flt_pos_inf prec emax)) else None) ::
      (if flt_eqb prec emax ex (flt_neg_zero prec emax) &&
          (contains_finite_nonint prec emax Hp Hm yb ye && flt_ltb prec emax yb (flt_neg_zero prec emax))
       then Some (FvalSpec.singleton prec emax (flt_pos_inf prec emax)) else None) ::
      (if flt_eqb prec emax ex (flt_neg_zero prec emax) &&
          (contains_finite_nonint prec emax Hp Hm yb ye && flt_ltb prec emax (flt_pos_zero prec emax) ye)
       then Some (FvalSpec.singleton prec emax (flt_pos_zero prec emax)) else None) :: nil) -> owf o).
  { intros o Ho. destruct Ho as [Ho | Ho]; [subst o; apply pow_neg_main_wf |].
    repeat (destruct Ho as [Ho | Ho];
            [subst o; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
             cbn [owf]; try exact I; apply singleton_wf; assumption |]).
    destruct Ho. }
  unfold pow_neg_x. cbv zeta.
  pose proof (flt_le_nan_r _ _ _ _ Hyc) as Nc.
  destruct (flt_is_even_inf prec emax Hp Hm c) eqn:CE.
  { destruct (pow_neg_main_even prec emax Hp Hm pw bx ex yb ye a c PZ PM Hba Hae He0 Hyc Hce CE) as [v [Ev Gv]].
    apply (join_all_sound prec emax _ v _ Hp Hm W); [left; exact Ev | exact Gv]. }
  destruct (flt_is_odd prec emax Hp Hm c) eqn:CO.
  { destruct (pow_neg_main_odd prec emax Hp Hm pw bx ex yb ye a c PM Hba Hae He0 Hyc Hce CO) as [v [Ev Gv]].
    apply (join_all_sound prec emax _ v _ Hp Hm W); [left; exact Ev | exact Gv]. }
  (* c is a finite non-integer *)
  assert (Fc : flt_is_finite prec emax c = true).
  { apply flt_is_finite_spec. split; [exact Nc |].
    destruct (flt_is_inf prec emax c) eqn:I; [| reflexivity].
    rewrite (inf_even prec emax Hp Hm c I) in CE. discriminate. }
  assert (Ic : flt_is_int prec emax Hp Hm c = false).
  { destruct (flt_is_int prec emax Hp Hm c) eqn:I; [| reflexivity].
    rewrite (even_of_int prec emax Hp Hm c I CO) in CE. discriminate. }
  assert (Zc : is_zero_flt prec emax c = false).
  { destruct (is_zero_flt prec emax c) eqn:Z; [| reflexivity].
    destruct (zero_int prec emax Hp Hm c Z) as [I _]. congruence. }
  pose proof (nonint_cover prec emax Hp Hm yb ye c Hyc Hce Fc Ic) as NI.
  assert (Ha0 : flt_le a (flt_neg_zero prec emax)) by (eapply flt_le_trans; eassumption).
  destruct PM as [_ [_ [_ PNI]]].
  destruct (PNI a c Ha0 Fc Ic) as [Pnan [Pinf Pzero]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hba) as [Nbx [Na Rba]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hae) as [_ [Nex Rae]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm He0) as [_ [_ Re0]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hyc) as [Nyb [_ Ryc]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hce) as [_ [Nye Rce]].
  rewrite rank_neg_zero in Re0.
  pose proof (flt_rank_bounds prec emax a Hp Hm Na) as Ba.
  pose proof (flt_rank_bounds prec emax bx Hp Hm Nbx) as Bbx.
  rewrite rank_is_zero in Zc by assumption. apply orb_false_iff in Zc as [Zc1 Zc0].
  apply Z.eqb_neq in Zc1. apply Z.eqb_neq in Zc0.
  assert (Csign : flt_rank prec emax c < 0 \/ 1 < flt_rank prec emax c) by lia.
  assert (Lc_neg : flt_rank prec emax c < 0 -> flt_lt c (flt_neg_zero prec emax))
    by (intro; apply (flt_lt_rank prec emax _ _ Hp Hm); split; [exact Nc | split; [reflexivity | rewrite rank_neg_zero; lia]]).
  assert (Lc_pos : 1 < flt_rank prec emax c -> flt_lt (flt_pos_zero prec emax) c)
    by (intro; apply (flt_lt_rank prec emax _ _ Hp Hm); split; [reflexivity | split; [exact Nc | rewrite rank_pos_zero; lia]]).
  assert (Bneg : flt_rank prec emax c < 0 -> flt_ltb prec emax yb (flt_neg_zero prec emax) = true)
    by (intro; rewrite flt_ltb_rank, rank_neg_zero by assumption; apply Z.ltb_lt; lia).
  assert (Bpos : 1 < flt_rank prec emax c -> flt_ltb prec emax (flt_pos_zero prec emax) ye = true)
    by (intro; rewrite flt_ltb_rank, rank_pos_zero by assumption; apply Z.ltb_lt; lia).
  assert (Gsing : forall s, flt_is_nan prec emax s = false -> gamma (FvalSpec.singleton prec emax s) s)
    by (intros; apply singleton_sound; [exact Hp | exact Hm | reflexivity]).
  destruct (Z.eq_dec (flt_rank prec emax a) (- (flt_max_mag prec emax + 1))) as [Ainf | Ainf].
  - (* a = -inf, so bx = -inf *)
    assert (Ea : a = flt_neg_inf prec emax) by (apply flt_rank_inj; [exact Hp | exact Hm | rewrite rank_neg_inf; exact Ainf]).
    destruct (Pinf Ea) as [P1 P2].
    assert (Binf : flt_eqb prec emax bx (flt_neg_inf prec emax) = true)
      by (rewrite flt_eqb_rank, rank_neg_inf by assumption; apply Z.eqb_eq; lia).
    destruct Csign as [Cn | Cp].
    + rewrite (P1 (Lc_neg Cn)).
      apply (join_all_sound prec emax _ (FvalSpec.singleton prec emax (flt_pos_zero prec emax)) _ Hp Hm W);
        [rewrite Binf, NI, (Bneg Cn); simpl; tauto | apply Gsing; reflexivity].
    + rewrite (P2 (Lc_pos Cp)).
      apply (join_all_sound prec emax _ (FvalSpec.singleton prec emax (flt_pos_inf prec emax)) _ Hp Hm W);
        [rewrite Binf, NI, (Bpos Cp); simpl; tauto | apply Gsing; reflexivity].
  - destruct (Z.eq_dec (flt_rank prec emax a) 0) as [Az | Az].
    + (* a = -0, so ex = -0 *)
      assert (Ea : a = flt_neg_zero prec emax) by (apply flt_rank_inj; [exact Hp | exact Hm | rewrite rank_neg_zero; exact Az]).
      destruct (Pzero Ea) as [P1 P2].
      assert (Bz : flt_eqb prec emax ex (flt_neg_zero prec emax) = true)
        by (rewrite flt_eqb_rank, rank_neg_zero by assumption; apply Z.eqb_eq; lia).
      destruct Csign as [Cn | Cp].
      * rewrite (P1 (Lc_neg Cn)).
        apply (join_all_sound prec emax _ (FvalSpec.singleton prec emax (flt_pos_inf prec emax)) _ Hp Hm W);
          [rewrite Bz, NI, (Bneg Cn); simpl; tauto | apply Gsing; reflexivity].
      * rewrite (P2 (Lc_pos Cp)).
        apply (join_all_sound prec emax _ (FvalSpec.singleton prec emax (flt_pos_zero prec emax)) _ Hp Hm W);
          [rewrite Bz, NI, (Bpos Cp); simpl; tauto | apply Gsing; reflexivity].
    + (* -inf < a < -0: NaN *)
      assert (Hn : flt_is_nan prec emax (pw a c) = true).
      { apply Pnan; apply (flt_lt_rank prec emax _ _ Hp Hm); repeat split; try assumption; try reflexivity;
          rewrite ?rank_neg_inf, ?rank_neg_zero; lia. }
      assert (Bn : flt_ltb prec emax (flt_neg_inf prec emax) ex && flt_ltb prec emax bx (flt_neg_zero prec emax) = true).
      { rewrite !flt_ltb_rank, rank_neg_inf, rank_neg_zero by assumption.
        apply andb_true_iff; split; apply Z.ltb_lt; lia. }
      apply (join_all_sound prec emax _ FNaN _ Hp Hm W); [rewrite Bn, NI; simpl; tauto | exact Hn].
Qed.

Theorem pow_itv_sound_val : forall prec emax Hp Hm (pw : bin_fn prec emax) nan bx ex yb ye a c,
  pow_zero_spec (f_one prec emax Hp Hm) pw -> pow_mono_spec Hp Hm pw ->
  flt_le bx a -> flt_le a ex -> flt_le yb c -> flt_le c ye ->
  gamma (pow_itv prec emax Hp Hm pw nan bx ex yb ye) (pw a c).
Proof.
  intros prec emax Hp Hm pw nan bx ex yb ye a c PZ PM Hba Hae Hyc Hce.
  assert (PP : pow_pos_spec pw) by exact (proj1 PM).
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hba) as [Nbx [Na Rba]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hae) as [_ [Nex Rae]].
  assert (Fin : forall l v, (forall o, In o l -> owf o) -> In (Some v) l -> gamma v (pw a c) ->
            gamma (match join_all prec emax l with Some w => w | None => FvalSpec.top prec emax end) (pw a c)).
  { intros l v Hw Hin Hv. destruct (join_all_sound prec emax l v _ Hp Hm Hw Hin Hv) as [w [Ew Gw]].
    rewrite Ew. exact Gw. }
  assert (Wl : forall pos neg, owf pos -> owf neg ->
            forall o, In o (pos :: neg :: (if nan then Some (@FNaN prec emax) else None) :: nil) -> owf o).
  { intros pos neg H1 H2 o [Ho | [Ho | [Ho | []]]]; subst o; try assumption. destruct nan; exact I. }
  unfold pow_itv, split_by_sign.
  rewrite !flt_leb_rank by assumption. rewrite rank_neg_zero, rank_pos_zero.
  destruct (Z.leb_spec (flt_rank prec emax ex) 0) as [S1 | S1].
  - assert (He0 : flt_le ex (flt_neg_zero prec emax)) by (apply le_of_rank; try assumption; try reflexivity; rewrite ?rank_pos_zero, ?rank_neg_zero; lia).
    destruct (pow_neg_x_sound prec emax Hp Hm pw bx ex yb ye a c PZ PM Hba Hae He0 Hyc Hce) as [w [Ew Gw]].
    apply (Fin _ w); [apply Wl; [exact I | apply pow_neg_x_wf] | rewrite Ew; simpl; tauto | exact Gw].
  - destruct (Z.leb_spec 1 (flt_rank prec emax bx)) as [S2 | S2].
    + assert (H0 : flt_le (flt_pos_zero prec emax) bx) by (apply le_of_rank; try assumption; try reflexivity; rewrite ?rank_pos_zero, ?rank_neg_zero; lia).
      apply (Fin _ (pow_pos_x prec emax pw bx ex yb ye));
        [apply Wl; [apply pow_pos_x_wf; assumption | exact I] | simpl; tauto |].
      apply pow_pos_x_sound; assumption.
    + destruct (Z_le_gt_dec (flt_rank prec emax a) 0) as [An | Ap].
      * assert (H0 : flt_le a (flt_neg_zero prec emax)) by (apply le_of_rank; try assumption; try reflexivity; rewrite ?rank_pos_zero, ?rank_neg_zero; lia).
        assert (Hz : flt_le (flt_neg_zero prec emax) (flt_neg_zero prec emax)) by (apply flt_le_refl; [exact Hp | exact Hm | reflexivity]).
        destruct (pow_neg_x_sound prec emax Hp Hm pw bx (flt_neg_zero prec emax) yb ye a c PZ PM Hba H0 Hz Hyc Hce)
          as [w [Ew Gw]].
        apply (Fin _ w); [apply Wl; [apply pow_pos_x_wf; assumption | apply pow_neg_x_wf] | rewrite Ew; simpl; tauto | exact Gw].
      * assert (H0 : flt_le (flt_pos_zero prec emax) a) by (apply le_of_rank; try assumption; try reflexivity; rewrite ?rank_pos_zero, ?rank_neg_zero; lia).
        assert (Hz : flt_le (flt_pos_zero prec emax) (flt_pos_zero prec emax)) by (apply flt_le_refl; [exact Hp | exact Hm | reflexivity]).
        apply (Fin _ (pow_pos_x prec emax pw (flt_pos_zero prec emax) ex yb ye));
          [apply Wl; [apply pow_pos_x_wf; assumption | apply pow_neg_x_wf] | simpl; tauto |].
        apply pow_pos_x_sound; assumption.
Qed.

Theorem pow_itv_sound_nan : forall prec emax Hp Hm (pw : bin_fn prec emax) bx ex yb ye z,
  flt_is_nan prec emax z = true -> gamma (pow_itv prec emax Hp Hm pw true bx ex yb ye) z.
Proof.
  intros prec emax Hp Hm pw bx ex yb ye z Hz. unfold pow_itv.
  destruct (split_by_sign prec emax bx ex) as [neg pos].
  match goal with |- context [join_all prec emax ?l] =>
    destruct (join_all_sound prec emax l FNaN z Hp Hm) as [w [Ew Gw]] end.
  - intros o [Ho | [Ho | [Ho | []]]]; subst o.
    + destruct pos as [[b e] |]; [apply pow_pos_x_wf; assumption | exact I].
    + destruct neg as [[b e] |]; [apply pow_neg_x_wf | exact I].
    + exact I.
  - simpl. tauto.
  - exact Hz.
  - rewrite Ew. exact Gw.
Qed.

Lemma gamma_itv_bounds : forall prec emax (b e x : flt prec emax) n,
  gamma (FItv b e n) x -> flt_is_nan prec emax x = false -> flt_le b x /\ flt_le x e.
Proof. intros prec emax b e x n H N. unfold gamma in H. rewrite N in H. exact H. Qed.

Lemma gamma_itv_nan : forall prec emax (b e x : flt prec emax) n,
  gamma (FItv b e n) x -> flt_is_nan prec emax x = true -> n = true.
Proof. intros prec emax b e x n H N. unfold gamma in H. rewrite N in H. exact H. Qed.

Theorem pow_sound : forall prec emax Hp Hm (pw : bin_fn prec emax) x y a c,
  pow_zero_spec (f_one prec emax Hp Hm) pw ->
  pow_one_spec (f_one prec emax Hp Hm) pw ->
  pow_nan_spec (f_one prec emax Hp Hm) pw ->
  pow_mono_spec Hp Hm pw ->
  wf x -> wf y -> gamma x a -> gamma y c ->
  gamma (pow prec emax Hp Hm pw x y) (pw a c).
Proof.
  intros prec emax Hp Hm pw x y a c PZ P1 PN PM Hwx Hwy Ha Hc. unfold pow.
  set (r := pow_shape prec emax Hp Hm pw x y).
  assert (Hwr : wf r) by apply pow_shape_wf.
  assert (Hwr1 : forall cc, wf (add_one prec emax Hp Hm cc r)) by (intro; apply add_one_wf; exact Hwr).
  assert (Lift : forall z, gamma r z -> gamma (add_one prec emax Hp Hm
            (FvalSpec.contains_nan prec emax y && contains_one prec emax Hp Hm x)
            (add_one prec emax Hp Hm
               (FvalSpec.contains_nan prec emax x && FvalSpec.contains_a_zero prec emax y) r)) z).
  { intros z H. apply add_one_sound; [apply Hwr1 |]. apply add_one_sound; [exact Hwr | exact H]. }
  destruct (is_one prec emax Hp Hm x) eqn:Hone.
  { apply Lift. unfold r, pow_shape. rewrite Hone. simpl.
    rewrite (is_one_gamma prec emax Hp Hm x a Hone Ha), P1. apply one_v_gamma. }
  destruct (is_a_zero prec emax y) eqn:Hz.
  { apply Lift. unfold r, pow_shape. rewrite Hone, Hz. simpl.
    rewrite (PZ a c (is_a_zero_gamma prec emax y c Hp Hm Hz Hc)). apply one_v_gamma. }
  assert (Hr : r = match x, y with
                   | FItv b1 e1 n1, FItv b2 e2 n2 => pow_itv prec emax Hp Hm pw (n1 || n2) b1 e1 b2 e2
                   | _, _ => FNaN
                   end) by (unfold r, pow_shape; rewrite Hone, Hz; reflexivity).
  assert (ZeroNN : is_zero_flt prec emax c = true -> flt_is_nan prec emax c = false).
  { intro Hcz. destruct (flt_is_nan prec emax c) eqn:E; [| reflexivity].
    apply flt_is_nan_iff in E. subst c. rewrite rank_is_zero, rank_nan in Hcz by assumption.
    pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hcz.
    destruct Hcz as [Hcz | Hcz]; apply Z.eqb_eq in Hcz; lia. }
  destruct (is_zero_flt prec emax c) eqn:Hcz.
  - (* pow(a, +-0) = 1 *)
    pose proof (ZeroNN eq_refl) as Nc. rewrite (PZ a c Hcz).
    destruct x as [| b1 e1 n1].
    + apply add_one_sound; [apply Hwr1 |].
      replace (FvalSpec.contains_nan prec emax FNaN && FvalSpec.contains_a_zero prec emax y) with true.
      * apply add_one_one. exact Hwr.
      * symmetry. simpl. apply (contains_a_zero_of_gamma prec emax y c Hp Hm Hc Hcz).
    + destruct y as [| b2 e2 n2]; [unfold gamma in Hc; congruence |].
      rewrite <- (PZ b1 c Hcz). apply Lift. rewrite Hr.
      destruct (gamma_itv_bounds prec emax b2 e2 c n2 Hc Nc) as [H1 H2].
      apply pow_itv_sound_val; try assumption.
      all: apply flt_le_refl; [exact Hp | exact Hm | exact (flt_le_nan_l _ _ _ _ Hwx)].
  - destruct (flt_is_nan prec emax a) eqn:Hna.
    + (* a NaN: result NaN *)
      assert (Hne : a <> f_one prec emax Hp Hm)
        by (intro E; rewrite E, f_one_not_nan in Hna; discriminate).
      pose proof (PN a c (or_introl Hna) Hcz Hne) as Hres.
      apply Lift. rewrite Hr.
      destruct x as [| b1 e1 n1]; [exact Hres |].
      destruct y as [| b2 e2 n2]; [exact Hres |].
      rewrite (gamma_itv_nan prec emax b1 e1 a n1 Ha Hna). apply pow_itv_sound_nan. exact Hres.
    + destruct x as [| b1 e1 n1]; [unfold gamma in Ha; congruence |].
      destruct (gamma_itv_bounds prec emax b1 e1 a n1 Ha Hna) as [Ha1 Ha2].
      destruct (flt_is_nan prec emax c) eqn:Hnc.
      * destruct (flt_eqb prec emax a (f_one prec emax Hp Hm)) eqn:Ha1'.
        -- apply (flt_eqb_eq prec emax _ _ Hp Hm) in Ha1'. subst a. rewrite P1.
           destruct y as [| b2 e2 n2].
           ++ assert (Hco : contains_one prec emax Hp Hm (FItv b1 e1 n1) = true)
                by (apply contains_one_of_gamma; exact Ha).
              replace (FvalSpec.contains_nan prec emax FNaN && contains_one prec emax Hp Hm (FItv b1 e1 n1))
                with true by (rewrite Hco; reflexivity).
              apply add_one_one. apply add_one_wf. exact Hwr.
           ++ rewrite <- (P1 b2). apply Lift. rewrite Hr.
              apply pow_itv_sound_val; try assumption.
              all: apply flt_le_refl; [exact Hp | exact Hm | exact (flt_le_nan_l _ _ _ _ Hwy)].
        -- assert (Hne : a <> f_one prec emax Hp Hm).
           { intro E. rewrite E in Ha1'. rewrite flt_eqb_rank in Ha1' by assumption.
             rewrite Z.eqb_refl in Ha1'. discriminate. }
           pose proof (PN a c (or_intror Hnc) Hcz Hne) as Hres.
           apply Lift. rewrite Hr.
           destruct y as [| b2 e2 n2]; [exact Hres |].
           rewrite (gamma_itv_nan prec emax b2 e2 c n2 Hc Hnc), orb_true_r. apply pow_itv_sound_nan. exact Hres.
      * destruct y as [| b2 e2 n2]; [unfold gamma in Hc; congruence |].
        destruct (gamma_itv_bounds prec emax b2 e2 c n2 Hc Hnc) as [Hc1 Hc2].
        apply Lift. rewrite Hr. apply pow_itv_sound_val; assumption.
Qed.
