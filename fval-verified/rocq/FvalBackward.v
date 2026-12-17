From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice.

Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Discrete IEEE-754 order helpers and local negation (axiom-free)   *)
(** ========================================================================= *)

Definition flt_ieee_rank (prec emax : Z) (x : flt prec emax) : Z :=
  let r := flt_rank prec emax x in
  if Z.leb r 0 then r else r - 1.

Lemma flt_ieee_compare_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_ieee_compare prec emax x y =
  Some (Z.compare (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  rewrite flt_ieee_compare_non_nan by assumption.
  f_equal.
  unfold flt_ieee_rank.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  destruct x as [[] | [] | | [] mx ex Hbx], y as [[] | [] | | [] my ey Hby];
    try discriminate;
    try reflexivity;
    rewrite flt_total_compare_rank by assumption;
    cbn [flt_rank];
    try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hbx));
    try (pose proof (mag_rank_bounds prec emax my ey Hprec Hmax Hby));
    repeat match goal with
    | |- context [Z.leb ?a 0] => destruct (Z.leb_spec a 0); try lia
    end;
    match goal with
    | |- Z.compare ?a ?b = _ => destruct (Z.compare_spec a b)
    end; try reflexivity; symmetry;
    match goal with
    | |- _ = Datatypes.Eq => apply Z.compare_eq_iff; lia
    | |- _ = Datatypes.Lt => apply Z.compare_lt_iff; lia
    | |- _ = Datatypes.Gt => apply Z.compare_gt_iff; lia
    end.
Qed.

Lemma flt_le_ieee_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y ->
  flt_ieee_rank prec emax x <= flt_ieee_rank prec emax y.
Proof.
  intros prec emax x y Hprec Hmax Hle.
  apply flt_le_rank_iff in Hle; try assumption.
  destruct Hle as [_ [_ Hr]].
  unfold flt_ieee_rank.
  destruct (Z.leb_spec (flt_rank prec emax x) 0);
  destruct (Z.leb_spec (flt_rank prec emax y) 0); lia.
Qed.

Definition flt_ieee_ltb (prec emax : Z) (x y : flt prec emax) : bool :=
  match flt_ieee_compare prec emax x y with
  | Some Datatypes.Lt => true
  | _ => false
  end.

Definition flt_ieee_leb (prec emax : Z) (x y : flt prec emax) : bool :=
  match flt_ieee_compare prec emax x y with
  | Some Datatypes.Lt | Some Datatypes.Eq => true
  | _ => false
  end.

Definition flt_ieee_eqb (prec emax : Z) (x y : flt prec emax) : bool :=
  match flt_ieee_compare prec emax x y with
  | Some Datatypes.Eq => true
  | _ => false
  end.

Lemma flt_ieee_ltb_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  (flt_ieee_ltb prec emax x y = true <->
   flt_ieee_rank prec emax x < flt_ieee_rank prec emax y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_ieee_ltb.
  rewrite flt_ieee_compare_rank by assumption.
  destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y));
    intuition (try discriminate; lia).
Qed.

Lemma flt_ieee_leb_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  (flt_ieee_leb prec emax x y = true <->
   flt_ieee_rank prec emax x <= flt_ieee_rank prec emax y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_ieee_leb.
  rewrite flt_ieee_compare_rank by assumption.
  destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y));
    intuition (try discriminate; lia).
Qed.

Lemma flt_ieee_eqb_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  (flt_ieee_eqb prec emax x y = true <->
   flt_ieee_rank prec emax x = flt_ieee_rank prec emax y).
Proof.
  intros prec emax x y Hprec Hmax Hx Hy.
  unfold flt_ieee_eqb.
  rewrite flt_ieee_compare_rank by assumption.
  destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y));
    intuition (try discriminate; lia).
Qed.

Definition flt_is_a_zero (prec emax : Z) (x : flt prec emax) : bool :=
  flt_eqb prec emax x (flt_neg_zero prec emax) ||
  flt_eqb prec emax x (flt_pos_zero prec emax).

Lemma flt_is_a_zero_spec : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_a_zero prec emax x = true <->
  (x = flt_neg_zero prec emax \/ x = flt_pos_zero prec emax).
Proof.
  intros prec emax x Hprec Hmax.
  unfold flt_is_a_zero.
  rewrite orb_true_iff, !flt_eqb_eq by assumption.
  reflexivity.
Qed.

Lemma flt_ieee_rank_eq_0_iff : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  (flt_ieee_rank prec emax x = 0 <-> flt_is_a_zero prec emax x = true).
Proof.
  intros prec emax x Hprec Hmax Hx.
  rewrite flt_is_a_zero_spec by assumption.
  unfold flt_ieee_rank.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  destruct x as [[] | [] | | [] mx ex Hbx];
    cbn [flt_is_nan flt_rank] in *;
    try discriminate;
    try (pose proof (mag_rank_bounds prec emax mx ex Hprec Hmax Hbx));
    repeat match goal with
    | |- context [Z.leb ?a 0] => destruct (Z.leb_spec a 0); try lia
    end;
    split; intro Hzero;
    try (left; reflexivity); try (right; reflexivity);
    try lia;
    try (destruct Hzero as [Hzero | Hzero]; unfold flt_neg_zero, flt_pos_zero, flt_zero in Hzero; discriminate).
Qed.

Definition inv_truth (t : truth) : truth :=
  match t with
  | True => False
  | False => True
  | Unknown => Unknown
  end.

Definition opposite_rel (op : relation) : relation :=
  match op with
  | Lt => Ge
  | Le => Gt
  | Gt => Le
  | Ge => Lt
  | Eq => Ne
  | Ne => Eq
  end.

Lemma flt_rel_eval_non_nan_opposite : forall prec emax op (x y : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_rel_eval prec emax (opposite_rel op) x y = negb (flt_rel_eval prec emax op x y).
Proof.
  intros prec emax op x y Hx Hy.
  unfold flt_rel_eval.
  rewrite flt_ieee_compare_non_nan by assumption.
  destruct (match x, y with
            | B754_zero _, B754_zero _ => Datatypes.Eq
            | _, _ => flt_total_compare prec emax x y
            end);
    destruct op; reflexivity.
Qed.

Definition ob_join (prec emax : Z) (o1 o2 : or_bottom (fval prec emax))
  : or_bottom (fval prec emax) :=
  match o1, o2 with
  | Bottom, o => o
  | o, Bottom => o
  | Value v1, Value v2 => Value (join prec emax v1 v2)
  end.

Lemma ob_join_wf : forall prec emax o1 o2 v,
  1 < prec -> prec < emax ->
  (forall v1, o1 = Value v1 -> wf v1) ->
  (forall v2, o2 = Value v2 -> wf v2) ->
  ob_join prec emax o1 o2 = Value v -> wf v.
Proof.
  intros prec emax [| v1] [| v2] v Hprec Hmax H1 H2 Heq; simpl in Heq;
    try discriminate; inversion Heq; subst; clear Heq.
  - apply H2. reflexivity.
  - apply H1. reflexivity.
  - apply join_wf; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity].
Qed.

Lemma ob_join_sound_l : forall prec emax o1 o2 v1 x,
  1 < prec -> prec < emax ->
  (forall w1, o1 = Value w1 -> wf w1) ->
  (forall w2, o2 = Value w2 -> wf w2) ->
  o1 = Value v1 -> gamma v1 x ->
  exists v, ob_join prec emax o1 o2 = Value v /\ gamma v x.
Proof.
  intros prec emax o1 o2 v1 x Hprec Hmax H1 H2 -> Hx.
  destruct o2 as [| v2]; simpl.
  - exists v1. split; [reflexivity | exact Hx].
  - exists (join prec emax v1 v2). split; [reflexivity |].
    apply join_sound_l; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity | exact Hx].
Qed.

Lemma ob_join_sound_r : forall prec emax o1 o2 v2 x,
  1 < prec -> prec < emax ->
  (forall w1, o1 = Value w1 -> wf w1) ->
  (forall w2, o2 = Value w2 -> wf w2) ->
  o2 = Value v2 -> gamma v2 x ->
  exists v, ob_join prec emax o1 o2 = Value v /\ gamma v x.
Proof.
  intros prec emax o1 o2 v2 x Hprec Hmax H1 H2 -> Hx.
  destruct o1 as [| v1]; simpl.
  - exists v2. split; [reflexivity | exact Hx].
  - exists (join prec emax v1 v2). split; [reflexivity |].
    apply join_sound_r; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity | exact Hx].
Qed.

(** Local negation helper so FvalBackward has zero dependency on FvalArith. *)

Definition bwd_neg_fval (prec emax : Z) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn => FItv (flt_neg prec emax hi) (flt_neg prec emax lo) hn
  end.

Lemma bwd_neg_fval_wf : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v -> wf (bwd_neg_fval prec emax v).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; [exact I |].
  apply flt_neg_antitone; assumption.
Qed.

Lemma bwd_neg_fval_sound : forall prec emax (v : fval prec emax) x,
  1 < prec -> prec < emax ->
  gamma v x -> gamma (bwd_neg_fval prec emax v) (flt_neg prec emax x).
Proof.
  intros prec emax [| lo hi hn] x Hprec Hmax Hx; unfold bwd_neg_fval, gamma in *.
  - rewrite flt_neg_is_nan. exact Hx.
  - rewrite flt_neg_is_nan.
    destruct (flt_is_nan prec emax x) eqn:Hnx; [exact Hx |].
    destruct Hx as [H1 H2]. split; apply flt_neg_antitone; assumption.
Qed.

Lemma bwd_neg_fval_invol : forall prec emax (v : fval prec emax),
  bwd_neg_fval prec emax (bwd_neg_fval prec emax v) = v.
Proof.
  intros prec emax [| lo hi hn]; [reflexivity |].
  unfold bwd_neg_fval. rewrite !flt_neg_invol. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 2: Forward comparison (axiom-free)                                   *)
(** ========================================================================= *)

Definition forward_eq (prec emax : Z) (b1 e1 b2 e2 : flt prec emax) : truth :=
  if flt_ieee_ltb prec emax e2 b1 || flt_ieee_ltb prec emax e1 b2 then False
  else if flt_ieee_eqb prec emax b1 e1 && flt_ieee_eqb prec emax b2 e2 then True
  else Unknown.

Definition forward_le (prec emax : Z) (b1 e1 b2 e2 : flt prec emax) : truth :=
  if flt_ieee_leb prec emax e1 b2 then True
  else if flt_ieee_ltb prec emax e2 b1 then False
  else Unknown.

Definition forward_lt (prec emax : Z) (b1 e1 b2 e2 : flt prec emax) : truth :=
  if flt_ieee_ltb prec emax e1 b2 then True
  else if flt_ieee_leb prec emax e2 b1 then False
  else Unknown.

Definition forward_comp (prec emax : Z) (op : relation) (v1 v2 : fval prec emax) : truth :=
  match v1, v2 with
  | FNaN, _ | _, FNaN =>
      match op with
      | Ne => True
      | _ => False
      end
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      let r :=
        match op with
        | Le => forward_le prec emax b1 e1 b2 e2
        | Ge => forward_le prec emax b2 e2 b1 e1
        | Lt => forward_lt prec emax b1 e1 b2 e2
        | Gt => forward_lt prec emax b2 e2 b1 e1
        | Eq => forward_eq prec emax b1 e1 b2 e2
        | Ne => inv_truth (forward_eq prec emax b1 e1 b2 e2)
        end
      in
      if n1 || n2 then
        match op with
        | Ne => match r with True => True | _ => Unknown end
        | _ => match r with False => False | _ => Unknown end
        end
      else r
  end.

Lemma forward_comp_non_nan_sound : forall prec emax op (b1 e1 b2 e2 : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_le b2 e2 ->
  let r :=
    match op with
    | Le => forward_le prec emax b1 e1 b2 e2
    | Ge => forward_le prec emax b2 e2 b1 e1
    | Lt => forward_lt prec emax b1 e1 b2 e2
    | Gt => forward_lt prec emax b2 e2 b1 e1
    | Eq => forward_eq prec emax b1 e1 b2 e2
    | Ne => inv_truth (forward_eq prec emax b1 e1 b2 e2)
    end in
  match r with
  | True => forall x y, flt_le b1 x -> flt_le x e1 -> flt_le b2 y -> flt_le y e2 ->
              flt_rel_eval prec emax op x y = true
  | False => forall x y, flt_le b1 x -> flt_le x e1 -> flt_le b2 y -> flt_le y e2 ->
               flt_rel_eval prec emax op x y = false
  | Unknown => Logic.True
  end.
Proof.
  intros prec emax op b1 e1 b2 e2 Hprec Hmax Hwf1 Hwf2 r.
  pose proof Hwf1 as [Hb1 [He1 _]]. pose proof Hwf2 as [Hb2 [He2 _]].
  pose proof (flt_le_ieee_rank prec emax b1 e1 Hprec Hmax Hwf1) as Hr1.
  pose proof (flt_le_ieee_rank prec emax b2 e2 Hprec Hmax Hwf2) as Hr2.
  assert (Hhelper : forall x y,
    flt_le b1 x -> flt_le x e1 -> flt_le b2 y -> flt_le y e2 ->
    flt_ieee_rank prec emax b1 <= flt_ieee_rank prec emax x /\
    flt_ieee_rank prec emax x <= flt_ieee_rank prec emax e1 /\
    flt_ieee_rank prec emax b2 <= flt_ieee_rank prec emax y /\
    flt_ieee_rank prec emax y <= flt_ieee_rank prec emax e2 /\
    flt_is_nan prec emax x = false /\
    flt_is_nan prec emax y = false).
  { intros x y Hbx Hxe Hby Hye.
    pose proof Hbx as [_ [Hnx _]]. pose proof Hby as [_ [Hny _]].
    repeat split; try assumption; apply flt_le_ieee_rank; assumption. }
  unfold r, forward_le, forward_lt, forward_eq, inv_truth.
  destruct op.
  - (* Lt *)
    destruct (flt_ieee_ltb prec emax e1 b2) eqn:E1.
    + apply flt_ieee_ltb_rank in E1; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [lia | reflexivity | lia].
    + destruct (flt_ieee_leb prec emax e2 b1) eqn:E2; [| exact I].
      apply flt_ieee_leb_rank in E2; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [reflexivity | lia | reflexivity].
  - (* Le *)
    destruct (flt_ieee_leb prec emax e1 b2) eqn:E1.
    + apply flt_ieee_leb_rank in E1; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [reflexivity | reflexivity | lia].
    + destruct (flt_ieee_ltb prec emax e2 b1) eqn:E2; [| exact I].
      apply flt_ieee_ltb_rank in E2; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [lia | lia | reflexivity].
  - (* Gt *)
    destruct (flt_ieee_ltb prec emax e2 b1) eqn:E1.
    + apply flt_ieee_ltb_rank in E1; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [lia | lia | reflexivity].
    + destruct (flt_ieee_leb prec emax e1 b2) eqn:E2; [| exact I].
      apply flt_ieee_leb_rank in E2; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [reflexivity | reflexivity | lia].
  - (* Ge *)
    destruct (flt_ieee_leb prec emax e2 b1) eqn:E1.
    + apply flt_ieee_leb_rank in E1; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [reflexivity | lia | reflexivity].
    + destruct (flt_ieee_ltb prec emax e1 b2) eqn:E2; [| exact I].
      apply flt_ieee_ltb_rank in E2; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [lia | reflexivity | lia].
  - (* Eq *)
    destruct (flt_ieee_ltb prec emax e2 b1 || flt_ieee_ltb prec emax e1 b2) eqn:Edisj.
    + rewrite orb_true_iff in Edisj.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct Edisj as [E | E]; apply flt_ieee_ltb_rank in E; try assumption;
        destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try lia; reflexivity.
    + rewrite orb_false_iff in Edisj. destruct Edisj as [E1 E2].
      assert (Hge1 : flt_ieee_rank prec emax b1 <= flt_ieee_rank prec emax e2).
      { destruct (Z_le_gt_dec (flt_ieee_rank prec emax b1) (flt_ieee_rank prec emax e2)); [assumption |].
        assert (Hlt : flt_ieee_ltb prec emax e2 b1 = true) by (apply flt_ieee_ltb_rank; try assumption; lia).
        congruence. }
      assert (Hge2 : flt_ieee_rank prec emax b2 <= flt_ieee_rank prec emax e1).
      { destruct (Z_le_gt_dec (flt_ieee_rank prec emax b2) (flt_ieee_rank prec emax e1)); [assumption |].
        assert (Hlt : flt_ieee_ltb prec emax e1 b2 = true) by (apply flt_ieee_ltb_rank; try assumption; lia).
        congruence. }
      destruct (flt_ieee_eqb prec emax b1 e1 && flt_ieee_eqb prec emax b2 e2) eqn:Eeq; [| exact I].
      rewrite andb_true_iff in Eeq. destruct Eeq as [Eq1 Eq2].
      apply flt_ieee_eqb_rank in Eq1; try assumption.
      apply flt_ieee_eqb_rank in Eq2; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [reflexivity | lia | lia].
  - (* Ne *)
    destruct (flt_ieee_ltb prec emax e2 b1 || flt_ieee_ltb prec emax e1 b2) eqn:Edisj.
    + rewrite orb_true_iff in Edisj.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct Edisj as [E | E]; apply flt_ieee_ltb_rank in E; try assumption;
        destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try lia; reflexivity.
    + rewrite orb_false_iff in Edisj. destruct Edisj as [E1 E2].
      assert (Hge1 : flt_ieee_rank prec emax b1 <= flt_ieee_rank prec emax e2).
      { destruct (Z_le_gt_dec (flt_ieee_rank prec emax b1) (flt_ieee_rank prec emax e2)); [assumption |].
        assert (Hlt : flt_ieee_ltb prec emax e2 b1 = true) by (apply flt_ieee_ltb_rank; try assumption; lia).
        congruence. }
      assert (Hge2 : flt_ieee_rank prec emax b2 <= flt_ieee_rank prec emax e1).
      { destruct (Z_le_gt_dec (flt_ieee_rank prec emax b2) (flt_ieee_rank prec emax e1)); [assumption |].
        assert (Hlt : flt_ieee_ltb prec emax e1 b2 = true) by (apply flt_ieee_ltb_rank; try assumption; lia).
        congruence. }
      destruct (flt_ieee_eqb prec emax b1 e1 && flt_ieee_eqb prec emax b2 e2) eqn:Eeq; [| exact I].
      rewrite andb_true_iff in Eeq. destruct Eeq as [Eq1 Eq2].
      apply flt_ieee_eqb_rank in Eq1; try assumption.
      apply flt_ieee_eqb_rank in Eq2; try assumption.
      intros x y Hbx Hxe Hby Hye.
      destruct (Hhelper x y Hbx Hxe Hby Hye) as [? [? [? [? [Hnx Hny]]]]].
      unfold flt_rel_eval. rewrite flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); [reflexivity | lia | lia].
Qed.

Theorem forward_comp_sound : forall prec emax op (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  match forward_comp prec emax op v1 v2 with
  | True => forall x y, gamma v1 x -> gamma v2 y -> flt_rel_eval prec emax op x y = true
  | False => forall x y, gamma v1 x -> gamma v2 y -> flt_rel_eval prec emax op x y = false
  | Unknown => Logic.True
  end.
Proof.
  intros prec emax op [| b1 e1 n1] [| b2 e2 n2] Hprec Hmax Hwf1 Hwf2; unfold forward_comp.
  - destruct op; intros x y Hx Hy;
      apply flt_is_nan_iff in Hx; subst x; reflexivity.
  - destruct op; intros x y Hx Hy;
      apply flt_is_nan_iff in Hx; subst x; reflexivity.
  - destruct op; intros x y Hx Hy;
      apply flt_is_nan_iff in Hy; subst y;
      unfold flt_rel_eval; rewrite flt_ieee_compare_nan_r; reflexivity.
  - pose proof (forward_comp_non_nan_sound prec emax op b1 e1 b2 e2 Hprec Hmax Hwf1 Hwf2) as Hnn.
    cbv zeta in Hnn.
    set (r := match op with
              | Le => forward_le prec emax b1 e1 b2 e2
              | Ge => forward_le prec emax b2 e2 b1 e1
              | Lt => forward_lt prec emax b1 e1 b2 e2
              | Gt => forward_lt prec emax b2 e2 b1 e1
              | Eq => forward_eq prec emax b1 e1 b2 e2
              | Ne => inv_truth (forward_eq prec emax b1 e1 b2 e2)
              end) in *.
    destruct (n1 || n2) eqn:En.
    + destruct op; destruct r; try exact I;
        (intros x y Hx Hy; unfold gamma in Hx, Hy;
         destruct (flt_is_nan prec emax x) eqn:Hnx;
         [apply flt_is_nan_iff in Hnx; subst x; reflexivity |];
         destruct (flt_is_nan prec emax y) eqn:Hny;
         [apply flt_is_nan_iff in Hny; subst y; unfold flt_rel_eval; rewrite flt_ieee_compare_nan_r; reflexivity |];
         destruct Hx as [Hx1 Hx2]; destruct Hy as [Hy1 Hy2];
         apply Hnn; assumption).
    + apply orb_false_iff in En. destruct En as [-> ->].
      destruct r; try exact I;
        (intros x y Hx Hy; unfold gamma in Hx, Hy;
         destruct (flt_is_nan prec emax x) eqn:Hnx; [discriminate |];
         destruct (flt_is_nan prec emax y) eqn:Hny; [discriminate |];
         destruct Hx as [Hx1 Hx2]; destruct Hy as [Hy1 Hy2];
         apply Hnn; assumption).
Qed.

(** ========================================================================= *)
(** Part 3: Backward comparison (axiom-free, matching float_interval.ml)      *)
(** ========================================================================= *)

Definition backward_le_aux (prec emax : Z) (b1 e1 e2 : flt prec emax)
  : or_bottom (fval prec emax) :=
  if negb (flt_leb prec emax b1 e2) then Bottom
  else if flt_leb prec emax e1 e2 then Value (FItv b1 e1 false)
  else Value (FItv b1 e2 false).

Definition backward_le (prec emax : Z) (b1 e1 e2 : flt prec emax)
  : or_bottom (fval prec emax) :=
  let e2' := if flt_is_a_zero prec emax e2 then flt_pos_zero prec emax else e2 in
  backward_le_aux prec emax b1 e1 e2'.

Definition backward_lt (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (b1 e1 e2 : flt prec emax) : or_bottom (fval prec emax) :=
  if flt_ieee_leb prec emax e2 b1 then Bottom
  else backward_le prec emax b1 e1 (flt_prev_ieee prec emax Hprec Hmax e2).

Definition backward_ge_aux (prec emax : Z) (b1 e1 b2 : flt prec emax)
  : or_bottom (fval prec emax) :=
  if negb (flt_leb prec emax b2 e1) then Bottom
  else if flt_leb prec emax b2 b1 then Value (FItv b1 e1 false)
  else Value (FItv b2 e1 false).

Definition backward_ge (prec emax : Z) (b1 e1 b2 : flt prec emax)
  : or_bottom (fval prec emax) :=
  let b2' := if flt_is_a_zero prec emax b2 then flt_neg_zero prec emax else b2 in
  backward_ge_aux prec emax b1 e1 b2'.

Definition backward_gt (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (b1 e1 b2 : flt prec emax) : or_bottom (fval prec emax) :=
  if flt_ieee_leb prec emax e1 b2 then Bottom
  else backward_ge prec emax b1 e1 (flt_next_ieee prec emax Hprec Hmax b2).

Definition backward_comp_left_true_finite (prec emax : Z)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  (op : relation) (b1 e1 b2 e2 : flt prec emax) : or_bottom (fval prec emax) :=
  match op with
  | Le => backward_le prec emax b1 e1 e2
  | Ge => backward_ge prec emax b1 e1 b2
  | Lt => backward_lt prec emax Hprec Hmax b1 e1 e2
  | Gt => backward_gt prec emax Hprec Hmax b1 e1 b2
  | Eq =>
      let v2 := FItv b2 e2 false in
      let v2' :=
        if contains_a_zero prec emax v2 then
          join prec emax v2 (FItv (flt_neg_zero prec emax) (flt_pos_zero prec emax) false)
        else v2
      in
      narrow prec emax (FItv b1 e1 false) v2'
  | Ne =>
      if flt_ieee_eqb prec emax b2 e2 then
        ob_join prec emax
          (backward_lt prec emax Hprec Hmax b1 e1 b2)
          (backward_gt prec emax Hprec Hmax b1 e1 e2)
      else
        Value (FItv b1 e1 false)
  end.

Definition backward_comp_no_nan {prec emax : Z}
  (bf : flt prec emax -> flt prec emax -> flt prec emax -> flt prec emax ->
        or_bottom (fval prec emax))
  (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  match v1, v2 with
  | FNaN, _ | _, FNaN => Bottom
  | FItv b1 e1 _, FItv b2 e2 _ => bf b1 e1 b2 e2
  end.

Definition backward_comp_with_nan (prec emax : Z)
  (bf : flt prec emax -> flt prec emax -> flt prec emax -> flt prec emax ->
        or_bottom (fval prec emax))
  (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  if contains_nan prec emax v2 then Value v1
  else
    match v1, v2 with
    | FNaN, _ => Value FNaN
    | _, FNaN => Value v1
    | FItv b1 e1 n1, FItv b2 e2 _ =>
        let r_nan := if n1 then Value FNaN else Bottom in
        ob_join prec emax (bf b1 e1 b2 e2) r_nan
    end.

Definition backward_comp_left_true (prec emax : Z)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  (op : relation) (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  let bf := backward_comp_left_true_finite prec emax Hprec Hmax op in
  match op with
  | Ne => backward_comp_with_nan prec emax bf v1 v2
  | _ => backward_comp_no_nan bf v1 v2
  end.

Definition backward_comp_left_false (prec emax : Z)
  (Hprec : 1 < prec) (Hmax : prec < emax)
  (op : relation) (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  let bf := backward_comp_left_true_finite prec emax Hprec Hmax (opposite_rel op) in
  match op with
  | Ne => backward_comp_no_nan bf v1 v2
  | _ => backward_comp_with_nan prec emax bf v1 v2
  end.

(** Helper lemmas for backward comparisons. *)

Lemma backward_le_aux_wf : forall prec emax (b1 e1 e2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_is_nan prec emax e2 = false ->
  backward_le_aux prec emax b1 e1 e2 = Value v -> wf v.
Proof.
  intros prec emax b1 e1 e2 v Hprec Hmax H1 He2 Heq.
  pose proof H1 as [Hb1 [He1 _]].
  unfold backward_le_aux in Heq.
  destruct (flt_leb prec emax b1 e2) eqn:Eb; simpl in Heq; [| discriminate].
  destruct (flt_leb prec emax e1 e2); inversion Heq; subst.
  - exact H1.
  - apply flt_leb_le; assumption.
Qed.

Lemma backward_le_wf : forall prec emax (b1 e1 e2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_is_nan prec emax e2 = false ->
  backward_le prec emax b1 e1 e2 = Value v -> wf v.
Proof.
  intros prec emax b1 e1 e2 v Hprec Hmax H1 He2 Heq.
  unfold backward_le in Heq.
  eapply backward_le_aux_wf; [exact Hprec | exact Hmax | exact H1 | | exact Heq].
  destruct (flt_is_a_zero prec emax e2); [reflexivity | exact He2].
Qed.

Lemma backward_lt_wf : forall prec emax Hprec Hmax (b1 e1 e2 : flt prec emax) v,
  flt_le b1 e1 -> flt_is_nan prec emax e2 = false ->
  backward_lt prec emax Hprec Hmax b1 e1 e2 = Value v -> wf v.
Proof.
  intros prec emax Hprec Hmax b1 e1 e2 v H1 He2 Heq.
  unfold backward_lt in Heq.
  destruct (flt_ieee_leb prec emax e2 b1); [discriminate |].
  eapply backward_le_wf; [exact Hprec | exact Hmax | exact H1 | | exact Heq].
  unfold flt_prev_ieee.
  destruct (flt_eqb prec emax e2 (flt_pos_zero prec emax)).
  - apply (proj1 (flt_prev_rank prec emax Hprec Hmax (flt_neg_zero prec emax) eq_refl)).
  - apply (proj1 (flt_prev_rank prec emax Hprec Hmax _ He2)).
Qed.

Lemma backward_ge_aux_wf : forall prec emax (b1 e1 b2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_is_nan prec emax b2 = false ->
  backward_ge_aux prec emax b1 e1 b2 = Value v -> wf v.
Proof.
  intros prec emax b1 e1 b2 v Hprec Hmax H1 Hb2 Heq.
  pose proof H1 as [Hb1 [He1 _]].
  unfold backward_ge_aux in Heq.
  destruct (flt_leb prec emax b2 e1) eqn:Eb; simpl in Heq; [| discriminate].
  destruct (flt_leb prec emax b2 b1); inversion Heq; subst.
  - exact H1.
  - apply flt_leb_le; assumption.
Qed.

Lemma backward_ge_wf : forall prec emax (b1 e1 b2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_is_nan prec emax b2 = false ->
  backward_ge prec emax b1 e1 b2 = Value v -> wf v.
Proof.
  intros prec emax b1 e1 b2 v Hprec Hmax H1 Hb2 Heq.
  unfold backward_ge in Heq.
  eapply backward_ge_aux_wf; [exact Hprec | exact Hmax | exact H1 | | exact Heq].
  destruct (flt_is_a_zero prec emax b2); [reflexivity | exact Hb2].
Qed.

Lemma backward_gt_wf : forall prec emax Hprec Hmax (b1 e1 b2 : flt prec emax) v,
  flt_le b1 e1 -> flt_is_nan prec emax b2 = false ->
  backward_gt prec emax Hprec Hmax b1 e1 b2 = Value v -> wf v.
Proof.
  intros prec emax Hprec Hmax b1 e1 b2 v H1 Hb2 Heq.
  unfold backward_gt in Heq.
  destruct (flt_ieee_leb prec emax e1 b2); [discriminate |].
  eapply backward_ge_wf; [exact Hprec | exact Hmax | exact H1 | | exact Heq].
  unfold flt_next_ieee.
  destruct (flt_eqb prec emax b2 (flt_neg_zero prec emax)).
  - apply (proj1 (flt_next_rank prec emax Hprec Hmax (flt_pos_zero prec emax) eq_refl)).
  - apply (proj1 (flt_next_rank prec emax Hprec Hmax _ Hb2)).
Qed.

Lemma backward_le_sound : forall prec emax (b1 e1 e2 x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b1 x -> flt_le x e1 -> flt_is_nan prec emax e2 = false ->
  flt_ieee_rank prec emax x <= flt_ieee_rank prec emax e2 ->
  exists v', backward_le prec emax b1 e1 e2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax b1 e1 e2 x Hprec Hmax Hbx Hxe He2 Hr.
  pose proof Hbx as [Hb1 [Hnx _]]. pose proof Hxe as [_ [He1 _]].
  set (e2' := if flt_is_a_zero prec emax e2 then flt_pos_zero prec emax else e2).
  assert (He2'_nn : flt_is_nan prec emax e2' = false).
  { unfold e2'. destruct (flt_is_a_zero prec emax e2); [reflexivity | exact He2]. }
  assert (Hx_le_e2' : flt_le x e2').
  { apply flt_le_rank_iff; try assumption. repeat split; try assumption.
    unfold e2'.
    destruct (flt_is_a_zero prec emax e2) eqn:Hz.
    - apply flt_ieee_rank_eq_0_iff in Hz; try assumption.
      unfold flt_ieee_rank in Hr, Hz. cbn [flt_pos_zero flt_zero flt_rank].
      destruct (Z.leb_spec (flt_rank prec emax x) 0); lia.
    - assert (Hnz : flt_ieee_rank prec emax e2 <> 0).
      { intro H0. apply flt_ieee_rank_eq_0_iff in H0; try assumption. congruence. }
      unfold flt_ieee_rank in Hr, Hnz.
      destruct (Z.leb_spec (flt_rank prec emax x) 0);
      destruct (Z.leb_spec (flt_rank prec emax e2) 0); lia. }
  assert (Hb1_e2' : flt_le b1 e2') by (eapply flt_le_trans; eassumption).
  unfold backward_le, backward_le_aux. fold e2'.
  rewrite (proj2 (flt_leb_le prec emax b1 e2' Hprec Hmax Hb1 He2'_nn) Hb1_e2'). simpl.
  destruct (flt_leb prec emax e1 e2').
  - exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
  - exists (FItv b1 e2' false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma backward_ge_sound : forall prec emax (b1 e1 b2 x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b1 x -> flt_le x e1 -> flt_is_nan prec emax b2 = false ->
  flt_ieee_rank prec emax b2 <= flt_ieee_rank prec emax x ->
  exists v', backward_ge prec emax b1 e1 b2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax b1 e1 b2 x Hprec Hmax Hbx Hxe Hb2 Hr.
  pose proof Hbx as [Hb1 [Hnx _]]. pose proof Hxe as [_ [He1 _]].
  set (b2' := if flt_is_a_zero prec emax b2 then flt_neg_zero prec emax else b2).
  assert (Hb2'_nn : flt_is_nan prec emax b2' = false).
  { unfold b2'. destruct (flt_is_a_zero prec emax b2); [reflexivity | exact Hb2]. }
  assert (Hb2'_le_x : flt_le b2' x).
  { apply flt_le_rank_iff; try assumption. repeat split; try assumption.
    unfold b2'.
    destruct (flt_is_a_zero prec emax b2) eqn:Hz.
    - apply flt_ieee_rank_eq_0_iff in Hz; try assumption.
      unfold flt_ieee_rank in Hr, Hz. cbn [flt_neg_zero flt_zero flt_rank].
      destruct (Z.leb_spec (flt_rank prec emax x) 0); lia.
    - assert (Hnz : flt_ieee_rank prec emax b2 <> 0).
      { intro H0. apply flt_ieee_rank_eq_0_iff in H0; try assumption. congruence. }
      unfold flt_ieee_rank in Hr, Hnz.
      destruct (Z.leb_spec (flt_rank prec emax b2) 0);
      destruct (Z.leb_spec (flt_rank prec emax x) 0); lia. }
  assert (Hb2'_e1 : flt_le b2' e1) by (eapply flt_le_trans; eassumption).
  unfold backward_ge, backward_ge_aux. fold b2'.
  rewrite (proj2 (flt_leb_le prec emax b2' e1 Hprec Hmax Hb2'_nn He1) Hb2'_e1). simpl.
  destruct (flt_leb prec emax b2' b1).
  - exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
  - exists (FItv b2' e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma backward_lt_sound : forall prec emax Hprec Hmax (b1 e1 e2 x : flt prec emax),
  flt_le b1 x -> flt_le x e1 -> flt_is_nan prec emax e2 = false ->
  flt_ieee_rank prec emax x < flt_ieee_rank prec emax e2 ->
  exists v', backward_lt prec emax Hprec Hmax b1 e1 e2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax Hprec Hmax b1 e1 e2 x Hbx Hxe He2 Hr.
  pose proof Hbx as [Hb1 [Hnx _]].
  pose proof (flt_le_ieee_rank prec emax b1 x Hprec Hmax Hbx) as Hrb.
  unfold backward_lt.
  destruct (flt_ieee_leb prec emax e2 b1) eqn:Eleb.
  - apply flt_ieee_leb_rank in Eleb; try assumption. lia.
  - assert (Hcmp : flt_ieee_compare prec emax x e2 = Some Datatypes.Lt).
    { rewrite flt_ieee_compare_rank by assumption. apply f_equal, Z.compare_lt_iff. exact Hr. }
    pose proof (flt_prev_ieee_adjacent prec emax Hprec Hmax e2 x He2 Hnx Hcmp) as Hle.
    pose proof Hle as [_ [Hpe2 _]].
    apply backward_le_sound; try assumption.
    apply flt_le_ieee_rank; assumption.
Qed.

Lemma backward_gt_sound : forall prec emax Hprec Hmax (b1 e1 b2 x : flt prec emax),
  flt_le b1 x -> flt_le x e1 -> flt_is_nan prec emax b2 = false ->
  flt_ieee_rank prec emax b2 < flt_ieee_rank prec emax x ->
  exists v', backward_gt prec emax Hprec Hmax b1 e1 b2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax Hprec Hmax b1 e1 b2 x Hbx Hxe Hb2 Hr.
  pose proof Hxe as [Hnx [He1 _]].
  pose proof (flt_le_ieee_rank prec emax x e1 Hprec Hmax Hxe) as Hre.
  unfold backward_gt.
  destruct (flt_ieee_leb prec emax e1 b2) eqn:Eleb.
  - apply flt_ieee_leb_rank in Eleb; try assumption. lia.
  - assert (Hcmp : flt_ieee_compare prec emax b2 x = Some Datatypes.Lt).
    { rewrite flt_ieee_compare_rank by assumption. apply f_equal, Z.compare_lt_iff. exact Hr. }
    pose proof (flt_next_ieee_adjacent prec emax Hprec Hmax b2 x Hb2 Hnx Hcmp) as Hle.
    pose proof Hle as [Hnb2 _].
    apply backward_ge_sound; try assumption.
    apply flt_le_ieee_rank; assumption.
Qed.

Lemma backward_comp_left_true_finite_wf : forall prec emax Hprec Hmax op (b1 e1 b2 e2 : flt prec emax) v,
  flt_le b1 e1 -> flt_le b2 e2 ->
  backward_comp_left_true_finite prec emax Hprec Hmax op b1 e1 b2 e2 = Value v ->
  wf v.
Proof.
  intros prec emax Hprec Hmax op b1 e1 b2 e2 v H1 H2 Heq.
  pose proof H1 as [Hb1 [He1 _]]. pose proof H2 as [Hb2 [He2 _]].
  unfold backward_comp_left_true_finite in Heq.
  destruct op.
  - eapply backward_lt_wf; [exact H1 | exact He2 | exact Heq].
  - eapply backward_le_wf; [exact Hprec | exact Hmax | exact H1 | exact He2 | exact Heq].
  - eapply backward_gt_wf; [exact H1 | exact Hb2 | exact Heq].
  - eapply backward_ge_wf; [exact Hprec | exact Hmax | exact H1 | exact Hb2 | exact Heq].
  - eapply narrow_wf with (v1 := FItv b1 e1 false);
      [exact Hprec | exact Hmax | exact H1 | | exact Heq].
    destruct (contains_a_zero prec emax (FItv b2 e2 false)).
    + apply join_wf; try assumption.
      apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption].
    + exact H2.
  - destruct (flt_ieee_eqb prec emax b2 e2).
    + eapply ob_join_wf; [exact Hprec | exact Hmax | | | exact Heq];
        [intros w Hw; eapply backward_lt_wf; [exact H1 | exact Hb2 | exact Hw]
        | intros w Hw; eapply backward_gt_wf; [exact H1 | exact He2 | exact Hw]].
    + inversion Heq; subst. exact H1.
Qed.

Lemma backward_comp_left_true_finite_sound : forall prec emax Hprec Hmax op
  (b1 e1 b2 e2 x y : flt prec emax),
  flt_le b1 e1 -> flt_le b2 e2 ->
  flt_le b1 x -> flt_le x e1 ->
  flt_le b2 y -> flt_le y e2 ->
  flt_rel_eval prec emax op x y = true ->
  exists v', backward_comp_left_true_finite prec emax Hprec Hmax op b1 e1 b2 e2 = Value v' /\
             gamma v' x.
Proof.
  intros prec emax Hprec Hmax op b1 e1 b2 e2 x y H1 H2 Hbx Hxe Hby Hye Hrel.
  pose proof H1 as [Hb1 [He1 _]]. pose proof H2 as [Hb2 [He2 _]].
  pose proof Hbx as [_ [Hnx _]]. pose proof Hby as [_ [Hny _]].
  pose proof (flt_le_ieee_rank prec emax b2 y Hprec Hmax Hby) as Hrb2.
  pose proof (flt_le_ieee_rank prec emax y e2 Hprec Hmax Hye) as Hre2.
  unfold flt_rel_eval in Hrel.
  rewrite flt_ieee_compare_rank in Hrel by assumption.
  unfold backward_comp_left_true_finite.
  destruct op.
  - (* Lt *)
    destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate.
    apply backward_lt_sound; try assumption; lia.
  - (* Le *)
    destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate;
      apply backward_le_sound; try assumption; lia.
  - (* Gt *)
    destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate.
    apply backward_gt_sound; try assumption; lia.
  - (* Ge *)
    destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate;
      apply backward_ge_sound; try assumption; lia.
  - (* Eq *)
    destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)) as [Heq_r | |]; try discriminate.
    set (v2 := FItv b2 e2 false).
    set (v2' := if contains_a_zero prec emax v2 then
                  join prec emax v2 (FItv (flt_neg_zero prec emax) (flt_pos_zero prec emax) false)
                else v2).
    assert (Hwf_v2' : wf v2').
    { unfold v2'. destruct (contains_a_zero prec emax v2); [| exact H2].
      apply join_wf; try assumption.
      apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption]. }
    assert (Hx_v1 : gamma (FItv b1 e1 false) x) by (unfold gamma; rewrite Hnx; split; assumption).
    assert (Hx_v2' : gamma v2' x).
    { destruct (Z.eq_dec (flt_ieee_rank prec emax x) 0) as [Hx0 | Hxnz].
      - assert (Hy0 : flt_ieee_rank prec emax y = 0) by lia.
        apply flt_ieee_rank_eq_0_iff in Hy0; try assumption.
        apply flt_is_a_zero_spec in Hy0; try assumption.
        assert (Hcz : contains_a_zero prec emax v2 = true).
        { apply contains_a_zero_sound; try assumption.
          destruct Hy0 as [-> | ->]; [left | right]; unfold gamma, v2; split; assumption. }
        unfold v2'. rewrite Hcz.
        apply join_sound_r; try assumption.
        + apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption].
        + apply flt_ieee_rank_eq_0_iff in Hx0; try assumption.
          apply flt_is_a_zero_spec in Hx0; try assumption.
          unfold gamma. rewrite Hnx.
          destruct Hx0 as [-> | ->]; split;
            try (apply flt_le_refl; try assumption; reflexivity);
            (apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption]).
      - assert (Hxy : x = y).
        { apply flt_rank_inj; try assumption.
          unfold flt_ieee_rank in Heq_r, Hxnz.
          destruct (Z.leb_spec (flt_rank prec emax x) 0);
          destruct (Z.leb_spec (flt_rank prec emax y) 0); lia. }
        subst y.
        unfold v2'.
        destruct (contains_a_zero prec emax v2).
        + apply join_sound_l; try assumption.
          * apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption].
          * unfold gamma, v2. rewrite Hnx. split; assumption.
        + unfold gamma, v2. rewrite Hnx. split; assumption. }
    apply narrow_sound; assumption.
  - (* Ne *)
    destruct (flt_ieee_eqb prec emax b2 e2) eqn:Eeq.
    + apply flt_ieee_eqb_rank in Eeq; try assumption.
      destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)) as [| Hlt | Hgt]; try discriminate.
      * destruct (backward_lt_sound prec emax Hprec Hmax b1 e1 b2 x Hbx Hxe Hb2 ltac:(lia)) as [vl [Hvl Hgl]].
        eapply ob_join_sound_l; [exact Hprec | exact Hmax | | | exact Hvl | exact Hgl];
          [intros w Hw; eapply backward_lt_wf; [exact H1 | exact Hb2 | exact Hw]
          | intros w Hw; eapply backward_gt_wf; [exact H1 | exact He2 | exact Hw]].
      * destruct (backward_gt_sound prec emax Hprec Hmax b1 e1 e2 x Hbx Hxe He2 ltac:(lia)) as [vr [Hvr Hgr]].
        eapply ob_join_sound_r; [exact Hprec | exact Hmax | | | exact Hvr | exact Hgr];
          [intros w Hw; eapply backward_lt_wf; [exact H1 | exact Hb2 | exact Hw]
          | intros w Hw; eapply backward_gt_wf; [exact H1 | exact He2 | exact Hw]].
    + exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma backward_comp_no_nan_wf_aux : forall prec emax Hprec Hmax op (v1 v2 v : fval prec emax),
  wf v1 -> wf v2 ->
  backward_comp_no_nan (backward_comp_left_true_finite prec emax Hprec Hmax op) v1 v2 = Value v ->
  wf v.
Proof.
  intros prec emax Hprec Hmax op [| b1 e1 n1] [| b2 e2 n2] v H1 H2 Heq; simpl in Heq;
    try discriminate.
  eapply backward_comp_left_true_finite_wf; [exact H1 | exact H2 | exact Heq].
Qed.

Lemma backward_comp_with_nan_wf_aux : forall prec emax Hprec Hmax op (v1 v2 v : fval prec emax),
  wf v1 -> wf v2 ->
  backward_comp_with_nan prec emax (backward_comp_left_true_finite prec emax Hprec Hmax op) v1 v2 = Value v ->
  wf v.
Proof.
  intros prec emax Hprec Hmax op v1 v2 v H1 H2 Heq.
  unfold backward_comp_with_nan in Heq.
  destruct (contains_nan prec emax v2); [inversion Heq; subst; exact H1 |].
  destruct v1 as [| b1 e1 n1]; [inversion Heq; exact I |].
  destruct v2 as [| b2 e2 n2]; [inversion Heq; subst; exact H1 |].
  eapply ob_join_wf; [exact Hprec | exact Hmax | | | exact Heq].
  - intros w Hw. eapply backward_comp_left_true_finite_wf; [exact H1 | exact H2 | exact Hw].
  - intros w Hw. destruct n1; [inversion Hw; exact I | discriminate].
Qed.

Theorem backward_comp_left_true_wf : forall prec emax Hprec Hmax op (v1 v2 v : fval prec emax),
  wf v1 -> wf v2 ->
  backward_comp_left_true prec emax Hprec Hmax op v1 v2 = Value v ->
  wf v.
Proof.
  intros prec emax Hprec Hmax op v1 v2 v H1 H2 Heq.
  unfold backward_comp_left_true in Heq.
  destruct op;
    [ eapply backward_comp_no_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_no_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_no_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_no_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_no_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_with_nan_wf_aux; [exact H1 | exact H2 | exact Heq] ].
Qed.

Theorem backward_comp_left_false_wf : forall prec emax Hprec Hmax op (v1 v2 v : fval prec emax),
  wf v1 -> wf v2 ->
  backward_comp_left_false prec emax Hprec Hmax op v1 v2 = Value v ->
  wf v.
Proof.
  intros prec emax Hprec Hmax op v1 v2 v H1 H2 Heq.
  unfold backward_comp_left_false in Heq.
  destruct op;
    [ eapply backward_comp_with_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_with_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_with_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_with_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_with_nan_wf_aux; [exact H1 | exact H2 | exact Heq]
    | eapply backward_comp_no_nan_wf_aux; [exact H1 | exact H2 | exact Heq] ].
Qed.

Lemma backward_comp_no_nan_sound_aux : forall prec emax Hprec Hmax op (v1 v2 : fval prec emax) x y,
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  flt_rel_eval prec emax op x y = true ->
  exists v1',
    backward_comp_no_nan (backward_comp_left_true_finite prec emax Hprec Hmax op) v1 v2 = Value v1' /\
    gamma v1' x.
Proof.
  intros prec emax Hprec Hmax op [| b1 e1 n1] [| b2 e2 n2] x y H1 H2 Hx Hy Hnx Hny Hrel;
    unfold backward_comp_no_nan, gamma in *; try congruence.
  rewrite Hnx in Hx. rewrite Hny in Hy.
  destruct Hx as [Hbx Hxe]. destruct Hy as [Hby Hye].
  eapply backward_comp_left_true_finite_sound; eassumption.
Qed.

Lemma backward_comp_with_nan_sound_aux : forall prec emax Hprec Hmax op (v1 v2 : fval prec emax) x y,
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  (flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
   flt_rel_eval prec emax op x y = true) ->
  exists v1',
    backward_comp_with_nan prec emax (backward_comp_left_true_finite prec emax Hprec Hmax op) v1 v2 = Value v1' /\
    gamma v1' x.
Proof.
  intros prec emax Hprec Hmax op v1 v2 x y H1 H2 Hx Hy Hrel.
  unfold backward_comp_with_nan.
  destruct (contains_nan prec emax v2) eqn:Hcn2.
  - exists v1. split; [reflexivity | exact Hx].
  - destruct v2 as [| b2 e2 n2]; [discriminate |].
    simpl in Hcn2. subst n2.
    destruct (flt_is_nan prec emax y) eqn:Hny; [unfold gamma in Hy; rewrite Hny in Hy; discriminate |].
    unfold gamma in Hy. rewrite Hny in Hy. destruct Hy as [Hby Hye].
    destruct v1 as [| b1 e1 n1].
    + exists FNaN. split; [reflexivity | exact Hx].
    + destruct (flt_is_nan prec emax x) eqn:Hnx.
      * unfold gamma in Hx. rewrite Hnx in Hx. subst n1.
        eapply ob_join_sound_r; [exact Hprec | exact Hmax | | | reflexivity | exact Hnx].
        -- intros w Hw. eapply backward_comp_left_true_finite_wf; [exact H1 | exact H2 | exact Hw].
        -- intros w Hw. inversion Hw. exact I.
      * unfold gamma in Hx. rewrite Hnx in Hx. destruct Hx as [Hbx Hxe].
        destruct (backward_comp_left_true_finite_sound prec emax Hprec Hmax op b1 e1 b2 e2 x y
                    H1 H2 Hbx Hxe Hby Hye (Hrel eq_refl eq_refl)) as [vf [Hvf Hgf]].
        eapply ob_join_sound_l; [exact Hprec | exact Hmax | | | exact Hvf | exact Hgf].
        -- intros w Hw. eapply backward_comp_left_true_finite_wf; [exact H1 | exact H2 | exact Hw].
        -- intros w Hw. destruct n1; [inversion Hw; exact I | discriminate].
Qed.

Theorem backward_comp_left_true_sound : forall prec emax Hprec Hmax op (v1 v2 : fval prec emax) x y,
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  flt_rel_eval prec emax op x y = true ->
  exists v1', backward_comp_left_true prec emax Hprec Hmax op v1 v2 = Value v1' /\ gamma v1' x.
Proof.
  intros prec emax Hprec Hmax op v1 v2 x y H1 H2 Hx Hy Hrel.
  unfold backward_comp_left_true.
  destruct op;
    [ | | | | | apply backward_comp_with_nan_sound_aux with (y := y); try assumption; intros _ _; exact Hrel ];
    (destruct (flt_is_nan prec emax x) eqn:Hnx;
     [apply flt_is_nan_iff in Hnx; subst x; discriminate |];
     destruct (flt_is_nan prec emax y) eqn:Hny;
     [apply flt_is_nan_iff in Hny; subst y; unfold flt_rel_eval in Hrel; rewrite flt_ieee_compare_nan_r in Hrel; discriminate |];
     apply backward_comp_no_nan_sound_aux with (y := y); assumption).
Qed.

Theorem backward_comp_left_false_sound : forall prec emax Hprec Hmax op (v1 v2 : fval prec emax) x y,
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  flt_rel_eval prec emax op x y = false ->
  exists v1', backward_comp_left_false prec emax Hprec Hmax op v1 v2 = Value v1' /\ gamma v1' x.
Proof.
  intros prec emax Hprec Hmax op v1 v2 x y H1 H2 Hx Hy Hrel.
  unfold backward_comp_left_false.
  assert (Hopp : flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
                 flt_rel_eval prec emax (opposite_rel op) x y = true).
  { intros Hnx Hny. rewrite flt_rel_eval_non_nan_opposite by assumption. rewrite Hrel. reflexivity. }
  destruct op.
  - apply backward_comp_with_nan_sound_aux with (y := y); assumption.
  - apply backward_comp_with_nan_sound_aux with (y := y); assumption.
  - apply backward_comp_with_nan_sound_aux with (y := y); assumption.
  - apply backward_comp_with_nan_sound_aux with (y := y); assumption.
  - apply backward_comp_with_nan_sound_aux with (y := y); assumption.
  - destruct (flt_is_nan prec emax x) eqn:Hnx;
      [apply flt_is_nan_iff in Hnx; subst x; discriminate |].
    destruct (flt_is_nan prec emax y) eqn:Hny;
      [apply flt_is_nan_iff in Hny; subst y; unfold flt_rel_eval in Hrel; rewrite flt_ieee_compare_nan_r in Hrel; discriminate |].
    apply backward_comp_no_nan_sound_aux with (y := y);
      [exact H1 | exact H2 | exact Hx | exact Hy | exact Hnx | exact Hny | exact (Hopp eq_refl eq_refl)].
Qed.

(** ========================================================================= *)
(** Part 4: Backward classification predicates (axiom-free)                   *)
(** ========================================================================= *)

Definition backward_is_nan {prec emax : Z} (positive : bool) (v : fval prec emax)
  : or_bottom (fval prec emax) :=
  match v with
  | FNaN => if positive then Value FNaN else Bottom
  | FItv b e false => if positive then Bottom else Value (FItv b e false)
  | FItv b e true => if positive then Value FNaN else Value (FItv b e false)
  end.

Definition backward_is_infinite (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (positive : bool) (v : fval prec emax) : or_bottom (fval prec emax) :=
  match v with
  | FNaN => if positive then Bottom else Value FNaN
  | FItv b e hn =>
      if positive then
        match flt_is_inf prec emax b, flt_is_inf prec emax e with
        | true, true => Value (FItv b e false)
        | true, false => Value (FItv b b false)
        | false, true => Value (FItv e e false)
        | false, false => Bottom
        end
      else
        narrow prec emax (add_nan (top_finite prec emax Hprec Hmax)) v
  end.

Definition backward_is_finite (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (positive : bool) (v : fval prec emax) : or_bottom (fval prec emax) :=
  match v with
  | FNaN => if positive then Bottom else Value FNaN
  | FItv b e hn =>
      if positive then
        narrow prec emax (top_finite prec emax Hprec Hmax) v
      else
        match flt_is_inf prec emax b, flt_is_inf prec emax e with
        | true, true => Value (FItv b e hn)
        | true, false => Value (FItv b b hn)
        | false, true => Value (FItv e e hn)
        | false, false => if hn then Value FNaN else Bottom
        end
  end.

Theorem backward_is_nan_wf : forall prec emax positive (v v' : fval prec emax),
  wf v -> backward_is_nan positive v = Value v' -> wf v'.
Proof.
  intros prec emax positive [| b e []] v' Hwf Heq; unfold backward_is_nan in Heq;
    destruct positive; try discriminate; inversion Heq; subst; try exact I; exact Hwf.
Qed.

Theorem backward_is_nan_sound : forall prec emax positive (v : fval prec emax) x,
  gamma v x ->
  flt_is_nan prec emax x = positive ->
  exists v', backward_is_nan positive v = Value v' /\ gamma v' x.
Proof.
  intros prec emax positive [| b e []] x Hx Hnan; unfold backward_is_nan, gamma in *;
    destruct positive;
    try (rewrite Hnan in Hx; discriminate).
  - exists FNaN. split; [reflexivity | exact Hx].
  - exists FNaN. split; [reflexivity | exact Hnan].
  - rewrite Hnan in Hx. exists (FItv b e false). split; [reflexivity |]. rewrite Hnan. exact Hx.
  - rewrite Hnan in Hx. exists (FItv b e false). split; [reflexivity |]. rewrite Hnan. exact Hx.
Qed.

Theorem backward_is_infinite_wf : forall prec emax Hprec Hmax positive (v v' : fval prec emax),
  wf v -> backward_is_infinite prec emax Hprec Hmax positive v = Value v' -> wf v'.
Proof.
  intros prec emax Hprec Hmax positive [| b e hn] v' Hwf Heq;
    unfold backward_is_infinite in Heq.
  - destruct positive; [discriminate | inversion Heq; exact I].
  - pose proof Hwf as [Hb [He _]].
    destruct positive.
    + destruct (flt_is_inf prec emax b), (flt_is_inf prec emax e);
        try discriminate; inversion Heq; subst;
        try exact Hwf; apply flt_le_refl; assumption.
    + eapply narrow_wf; [exact Hprec | exact Hmax | apply add_nan_wf, top_finite_wf | exact Hwf | exact Heq].
Qed.

Theorem backward_is_infinite_sound : forall prec emax Hprec Hmax positive (v : fval prec emax) x,
  wf v -> gamma v x ->
  flt_is_inf prec emax x = positive ->
  exists v', backward_is_infinite prec emax Hprec Hmax positive v = Value v' /\ gamma v' x.
Proof.
  intros prec emax Hprec Hmax positive [| b e hn] x Hwf Hx Hinf;
    unfold backward_is_infinite.
  - destruct positive.
    + apply flt_is_nan_iff in Hx. subst x. discriminate.
    + exists FNaN. split; [reflexivity | exact Hx].
  - pose proof Hwf as [Hb [He _]].
    destruct positive.
    + apply flt_is_inf_iff in Hinf.
      destruct Hinf as [-> | ->]; unfold gamma in Hx; cbn [flt_is_nan] in Hx; destruct Hx as [H1 H2].
      * assert (Hb_eq : b = flt_neg_inf prec emax)
          by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption]).
        subst b. cbn [flt_is_inf].
        destruct (flt_is_inf prec emax e).
        -- exists (FItv (flt_neg_inf prec emax) e false). split; [reflexivity |].
           unfold gamma. cbn [flt_is_nan]. split; assumption.
        -- exists (FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false). split; [reflexivity |].
           unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
      * assert (He_eq : e = flt_pos_inf prec emax)
          by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2]).
        subst e. cbn [flt_is_inf].
        destruct (flt_is_inf prec emax b).
        -- exists (FItv b (flt_pos_inf prec emax) false). split; [reflexivity |].
           unfold gamma. cbn [flt_is_nan]. split; assumption.
        -- exists (FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) false). split; [reflexivity |].
           unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
    + apply narrow_sound; [exact Hprec | exact Hmax | apply add_nan_wf, top_finite_wf | exact Hwf | | exact Hx].
      apply add_nan_sound.
      destruct (flt_is_nan prec emax x) eqn:Hnx; [right; reflexivity |].
      left. apply top_finite_sound. apply flt_is_finite_spec. split; assumption.
Qed.

Theorem backward_is_finite_wf : forall prec emax Hprec Hmax positive (v v' : fval prec emax),
  wf v -> backward_is_finite prec emax Hprec Hmax positive v = Value v' -> wf v'.
Proof.
  intros prec emax Hprec Hmax positive [| b e hn] v' Hwf Heq;
    unfold backward_is_finite in Heq.
  - destruct positive; [discriminate | inversion Heq; exact I].
  - pose proof Hwf as [Hb [He _]].
    destruct positive.
    + eapply narrow_wf; [exact Hprec | exact Hmax | apply top_finite_wf | exact Hwf | exact Heq].
    + destruct (flt_is_inf prec emax b), (flt_is_inf prec emax e);
        try (inversion Heq; subst; try exact Hwf; apply flt_le_refl; assumption).
      destruct hn; [inversion Heq; exact I | discriminate].
Qed.

Theorem backward_is_finite_sound : forall prec emax Hprec Hmax positive (v : fval prec emax) x,
  wf v -> gamma v x ->
  flt_is_finite prec emax x = positive ->
  exists v', backward_is_finite prec emax Hprec Hmax positive v = Value v' /\ gamma v' x.
Proof.
  intros prec emax Hprec Hmax positive [| b e hn] x Hwf Hx Hfin;
    unfold backward_is_finite.
  - destruct positive.
    + apply flt_is_nan_iff in Hx. subst x. discriminate.
    + exists FNaN. split; [reflexivity | exact Hx].
  - pose proof Hwf as [Hb [He _]].
    destruct positive.
    + apply narrow_sound; [exact Hprec | exact Hmax | apply top_finite_wf | exact Hwf | | exact Hx].
      apply top_finite_sound. exact Hfin.
    + destruct (flt_is_nan prec emax x) eqn:Hnx.
      * unfold gamma in Hx. rewrite Hnx in Hx. subst hn.
        destruct (flt_is_inf prec emax b), (flt_is_inf prec emax e);
          eexists; split; try reflexivity; unfold gamma; rewrite Hnx; reflexivity.
      * assert (Hinf : flt_is_inf prec emax x = true).
        { destruct (flt_is_inf prec emax x) eqn:Hi; [reflexivity |].
          assert (Hf : flt_is_finite prec emax x = true) by (apply flt_is_finite_spec; split; assumption).
          congruence. }
        apply flt_is_inf_iff in Hinf.
        destruct Hinf as [-> | ->]; unfold gamma in Hx; cbn [flt_is_nan] in Hx; destruct Hx as [H1 H2].
        -- assert (Hb_eq : b = flt_neg_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption]).
           subst b. cbn [flt_is_inf].
           destruct (flt_is_inf prec emax e).
           ++ exists (FItv (flt_neg_inf prec emax) e hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; assumption.
           ++ exists (FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
        -- assert (He_eq : e = flt_pos_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2]).
           subst e. cbn [flt_is_inf].
           destruct (flt_is_inf prec emax b).
           ++ exists (FItv b (flt_pos_inf prec emax) hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; assumption.
           ++ exists (FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
Qed.

(** ========================================================================= *)
(** Part 5: Backward add & sub (fixing Frama-C 34.0~beta Bugs 2 & 3)          *)
(** ========================================================================= *)

Definition contains_infinity (prec emax : Z) (v : fval prec emax) : bool :=
  contains_neg_infinity prec emax v || contains_pos_infinity prec emax v.

Definition backward_add_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (other result : fval prec emax) : or_bottom (fval prec emax) :=
  if contains_infinity prec emax result ||
     (contains_nan prec emax other && contains_nan prec emax result) then
    Value (top prec emax)
  else
    let reduced_for_nan :=
      if contains_nan prec emax result then
        let t0 := FNaN in
        let t1 :=
          if contains_pos_infinity prec emax other then
            add_neg_infinity prec emax t0
          else t0 in
        let t2 :=
          if contains_neg_infinity prec emax other then
            add_pos_infinity prec emax t1
          else t1 in
        Value t2
      else Bottom
    in
    let reduced_for_finite :=
      match result, narrow prec emax (top_finite prec emax Hprec Hmax) other with
      | FNaN, _ | _, Bottom | _, Value FNaN => Bottom
      | FItv bres eres _, Value (FItv bother eother _) =>
          let bres' := flt_prev_ieee prec emax Hprec Hmax bres in
          let eres' := flt_next_ieee prec emax Hprec Hmax eres in
          let b := flt_sub prec emax Hprec Hmax mode_UP bres' eother in
          let e := flt_sub prec emax Hprec Hmax mode_DN eres' bother in
          inject prec emax false b e
      end
    in
    ob_join prec emax reduced_for_finite reduced_for_nan.

Definition backward_add (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  match backward_add_one prec emax Hprec Hmax right result with
  | Bottom => Bottom
  | Value l_pre =>
      match narrow prec emax left l_pre with
      | Bottom => Bottom
      | Value left' =>
          match backward_add_one prec emax Hprec Hmax left result with
          | Bottom => Bottom
          | Value r_pre =>
              match narrow prec emax right r_pre with
              | Bottom => Bottom
              | Value right' => Value (left', right')
              end
          end
      end
  end.

Definition backward_sub (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  match backward_add prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result with
  | Bottom => Bottom
  | Value (left', nright') => Value (left', bwd_neg_fval prec emax nright')
  end.

Lemma backward_add_one_wf : forall prec emax Hprec Hmax (other result v : fval prec emax),
  backward_add_one prec emax Hprec Hmax other result = Value v -> wf v.
Proof.
  intros prec emax Hprec Hmax other result v Heq.
  unfold backward_add_one in Heq.
  destruct (contains_infinity prec emax result ||
            (contains_nan prec emax other && contains_nan prec emax result)).
  - inversion Heq; subst. apply top_wf; assumption.
  - eapply ob_join_wf; [exact Hprec | exact Hmax | | | exact Heq].
    + intros w Hw.
      destruct result as [| bres eres nres]; [discriminate |].
      destruct (narrow prec emax (top_finite prec emax Hprec Hmax) other) as [| [| bother eother nother]];
        try discriminate.
      eapply inject_wf; eassumption.
    + intros w Hw.
      destruct (contains_nan prec emax result); [| discriminate].
      inversion Hw; subst; clear Hw.
      assert (Hwf0 : wf (@FNaN prec emax)) by exact I.
      assert (Hwf1 : wf (if contains_pos_infinity prec emax other
                         then add_neg_infinity prec emax FNaN else FNaN)).
      { destruct (contains_pos_infinity prec emax other);
          [apply add_neg_infinity_wf; assumption | exact Hwf0]. }
      destruct (contains_neg_infinity prec emax other);
        [apply add_pos_infinity_wf; assumption | exact Hwf1].
Qed.

Theorem backward_add_wf : forall prec emax Hprec Hmax (left right result l' r' : fval prec emax),
  wf left -> wf right ->
  backward_add prec emax Hprec Hmax left right result = Value (l', r') ->
  wf l' /\ wf r'.
Proof.
  intros prec emax Hprec Hmax left right result l' r' Hwl Hwr Heq.
  unfold backward_add in Heq.
  destruct (backward_add_one prec emax Hprec Hmax right result) as [| l_pre] eqn:H1; [discriminate |].
  destruct (narrow prec emax left l_pre) as [| left'] eqn:H2; [discriminate |].
  destruct (backward_add_one prec emax Hprec Hmax left result) as [| r_pre] eqn:H3; [discriminate |].
  destruct (narrow prec emax right r_pre) as [| right'] eqn:H4; [discriminate |].
  inversion Heq; subst; clear Heq.
  split.
  - eapply narrow_wf; [exact Hprec | exact Hmax | exact Hwl | eapply backward_add_one_wf; exact H1 | exact H2].
  - eapply narrow_wf; [exact Hprec | exact Hmax | exact Hwr | eapply backward_add_one_wf; exact H3 | exact H4].
Qed.

Theorem backward_sub_wf : forall prec emax Hprec Hmax (left right result l' r' : fval prec emax),
  wf left -> wf right ->
  backward_sub prec emax Hprec Hmax left right result = Value (l', r') ->
  wf l' /\ wf r'.
Proof.
  intros prec emax Hprec Hmax left right result l' r' Hwl Hwr Heq.
  unfold backward_sub in Heq.
  destruct (backward_add prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result)
    as [| [la ra]] eqn:Hadd; [discriminate |].
  inversion Heq; subst; clear Heq.
  pose proof (backward_add_wf prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result l' ra
                Hwl (bwd_neg_fval_wf prec emax right Hprec Hmax Hwr) Hadd) as [Hw1 Hw2].
  split; [exact Hw1 | apply bwd_neg_fval_wf; assumption].
Qed.

(** Real-arithmetic lemmas for soundness of directed-rounding subtraction pre-image. *)

Lemma B2R_fin_multiple_emin : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax x = true ->
  exists k : Z, B2R x = (IZR k * bpow radix2 (flt_emin prec emax))%R.
Proof.
  intros prec emax x Hprec Hmax Hfx.
  destruct x as [s | | | s m e H]; cbn [flt_is_finite is_finite] in Hfx; try discriminate.
  - exists 0. simpl. lra.
  - pose proof (bounded_elim prec emax m e Hprec Hmax H) as [[He_lo _] _].
    exists (Zaux.cond_Zopp s (Z.pos m) * Z.pow 2 (e - flt_emin prec emax)).
    cbn [B2R]. unfold F2R. cbn [Fnum Fexp].
    rewrite mult_IZR, Rmult_assoc.
    rewrite <- zpower_radix2_eq by lia.
    rewrite IZR_Zpower by lia.
    rewrite <- bpow_plus.
    f_equal. f_equal. lia.
Qed.

Lemma B2R_min_sub : forall prec emax Hprec Hmax,
  B2R (flt_min_sub prec emax Hprec Hmax) = bpow radix2 (flt_emin prec emax).
Proof.
  intros prec emax Hprec Hmax.
  unfold flt_min_sub, B2R, F2R. simpl. lra.
Qed.

Lemma B2R_diff_ge_min_sub : forall prec emax Hprec Hmax (a b : flt prec emax),
  flt_is_finite prec emax a = true ->
  flt_is_finite prec emax b = true ->
  (B2R b < B2R a)%R ->
  (B2R (flt_min_sub prec emax Hprec Hmax) <= B2R a - B2R b)%R.
Proof.
  intros prec emax Hprec Hmax a b Hfa Hfb Hlt.
  destruct (B2R_fin_multiple_emin prec emax a Hprec Hmax Hfa) as [ka Ha].
  destruct (B2R_fin_multiple_emin prec emax b Hprec Hmax Hfb) as [kb Hb].
  rewrite B2R_min_sub, Ha, Hb in *.
  pose proof (bpow_gt_0 radix2 (flt_emin prec emax)) as Hbp.
  assert (Hkab : (IZR kb < IZR ka)%R) by nra.
  apply lt_IZR in Hkab.
  assert (Hge1 : (1 <= IZR ka - IZR kb)%R).
  { rewrite <- minus_IZR. apply IZR_le. lia. }
  nra.
Qed.

Lemma flt_next_ieee_finite_B2R : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  x <> flt_max_fin prec emax Hprec Hmax ->
  flt_is_finite prec emax (flt_next_ieee prec emax Hprec Hmax x) = true /\
  (B2R x < B2R (flt_next_ieee prec emax Hprec Hmax x))%R.
Proof.
  intros prec emax Hprec Hmax x Hfx Hnmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  unfold flt_next_ieee.
  destruct (flt_eqb prec emax x (flt_neg_zero prec emax)) eqn:Ez.
  - apply flt_eqb_eq in Ez; try assumption. subst x.
    rewrite flt_next_pos_zero. split; [reflexivity |].
    rewrite B2R_min_sub. cbn [flt_neg_zero flt_zero B2R]. apply bpow_gt_0.
  - pose proof (proj1 (flt_finite_bounds prec emax Hprec Hmax x) Hfx) as [Hmin Hmax_le].
    apply flt_le_rank_iff in Hmin; try assumption.
    apply flt_le_rank_iff in Hmax_le; try assumption.
    rewrite flt_min_fin_rank in Hmin. rewrite flt_max_fin_rank in Hmax_le.
    assert (Hrk_lt : flt_rank prec emax x < flt_max_mag prec emax + 1).
    { destruct (Z.eq_dec (flt_rank prec emax x) (flt_max_mag prec emax + 1)) as [Heq |]; [| lia].
      exfalso. apply Hnmax. apply flt_rank_inj; try assumption. rewrite flt_max_fin_rank. exact Heq. }
    pose proof (flt_next_rank prec emax Hprec Hmax x Hnx) as [Hn1 Hnr].
    assert (Hfn : flt_is_finite prec emax (flt_next prec emax Hprec Hmax x) = true).
    { apply (proj2 (flt_finite_bounds prec emax Hprec Hmax _)).
      rewrite !flt_le_rank_iff by assumption.
      rewrite flt_min_fin_rank, flt_max_fin_rank, Hnr.
      repeat split; try assumption; try reflexivity; lia. }
    split; [exact Hfn |].
    pose proof (Bcompare_correct prec emax x (flt_next prec emax Hprec Hmax x) Hfx Hfn) as Hbc.
    change (Bcompare x (flt_next prec emax Hprec Hmax x))
      with (flt_ieee_compare prec emax x (flt_next prec emax Hprec Hmax x)) in Hbc.
    rewrite flt_ieee_compare_rank in Hbc by assumption.
    assert (Hx_n0 : flt_rank prec emax x <> 0).
    { intro H0.
      assert (Heqx : x = flt_neg_zero prec emax) by (apply flt_rank_inj; try assumption; exact H0).
      subst x. rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Ez. discriminate. }
    assert (Hir_lt : flt_ieee_rank prec emax x < flt_ieee_rank prec emax (flt_next prec emax Hprec Hmax x)).
    { unfold flt_ieee_rank. rewrite Hnr.
      destruct (Z.leb_spec (flt_rank prec emax x) 0);
      destruct (Z.leb_spec (Z.min (flt_max_mag prec emax + 2) (flt_rank prec emax x + 1)) 0); lia. }
    apply Z.compare_lt_iff in Hir_lt. rewrite Hir_lt in Hbc.
    injection Hbc as Hrc. apply Rcompare_Lt_inv. symmetry. exact Hrc.
Qed.

Lemma flt_prev_ieee_finite_B2R : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  x <> flt_min_fin prec emax Hprec Hmax ->
  flt_is_finite prec emax (flt_prev_ieee prec emax Hprec Hmax x) = true /\
  (B2R (flt_prev_ieee prec emax Hprec Hmax x) < B2R x)%R.
Proof.
  intros prec emax Hprec Hmax x Hfx Hnmin.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  unfold flt_prev_ieee.
  destruct (flt_eqb prec emax x (flt_pos_zero prec emax)) eqn:Ez.
  - apply flt_eqb_eq in Ez; try assumption. subst x.
    rewrite flt_prev_eq_neg_next_neg.
    change (flt_neg prec emax (flt_neg_zero prec emax)) with (flt_pos_zero prec emax).
    rewrite flt_next_pos_zero.
    split; [reflexivity |].
    unfold flt_neg. rewrite B2R_Bopp, B2R_min_sub. cbn [flt_pos_zero flt_zero B2R].
    pose proof (bpow_gt_0 radix2 (flt_emin prec emax)). lra.
  - pose proof (proj1 (flt_finite_bounds prec emax Hprec Hmax x) Hfx) as [Hmin Hmax_le].
    apply flt_le_rank_iff in Hmin; try assumption.
    apply flt_le_rank_iff in Hmax_le; try assumption.
    rewrite flt_min_fin_rank in Hmin. rewrite flt_max_fin_rank in Hmax_le.
    assert (Hrk_gt : - flt_max_mag prec emax < flt_rank prec emax x).
    { destruct (Z.eq_dec (flt_rank prec emax x) (- flt_max_mag prec emax)) as [Heq |]; [| lia].
      exfalso. apply Hnmin. apply flt_rank_inj; try assumption. rewrite flt_min_fin_rank. exact Heq. }
    pose proof (flt_prev_rank prec emax Hprec Hmax x Hnx) as [Hp1 Hpr].
    assert (Hfp : flt_is_finite prec emax (flt_prev prec emax Hprec Hmax x) = true).
    { apply (proj2 (flt_finite_bounds prec emax Hprec Hmax _)).
      rewrite !flt_le_rank_iff by assumption.
      rewrite flt_min_fin_rank, flt_max_fin_rank, Hpr.
      repeat split; try assumption; try reflexivity; lia. }
    split; [exact Hfp |].
    pose proof (Bcompare_correct prec emax (flt_prev prec emax Hprec Hmax x) x Hfp Hfx) as Hbc.
    change (Bcompare (flt_prev prec emax Hprec Hmax x) x)
      with (flt_ieee_compare prec emax (flt_prev prec emax Hprec Hmax x) x) in Hbc.
    rewrite flt_ieee_compare_rank in Hbc by assumption.
    assert (Hx_n1 : flt_rank prec emax x <> 1).
    { intro H1.
      assert (Heqx : x = flt_pos_zero prec emax) by (apply flt_rank_inj; try assumption; exact H1).
      subst x. rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Ez. discriminate. }
    assert (Hir_lt : flt_ieee_rank prec emax (flt_prev prec emax Hprec Hmax x) < flt_ieee_rank prec emax x).
    { unfold flt_ieee_rank. rewrite Hpr.
      destruct (Z.leb_spec (flt_rank prec emax x) 0);
      destruct (Z.leb_spec (Z.max (- (flt_max_mag prec emax + 1)) (flt_rank prec emax x - 1)) 0); lia. }
    apply Z.compare_lt_iff in Hir_lt. rewrite Hir_lt in Hbc.
    injection Hbc as Hrc. apply Rcompare_Lt_inv. symmetry. exact Hrc.
Qed.

Lemma flt_prev_ieee_min_fin : forall prec emax Hprec Hmax,
  flt_prev_ieee prec emax Hprec Hmax (flt_min_fin prec emax Hprec Hmax) = flt_neg_inf prec emax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  unfold flt_prev_ieee.
  destruct (flt_eqb prec emax (flt_min_fin prec emax Hprec Hmax) (flt_pos_zero prec emax)) eqn:Ez.
  - apply flt_eqb_eq in Ez; try assumption.
    pose proof (f_equal (flt_rank prec emax) Ez) as Hr.
    rewrite flt_min_fin_rank in Hr. cbn [flt_pos_zero flt_zero flt_rank] in Hr. lia.
  - apply flt_rank_inj; try assumption.
    pose proof (flt_prev_rank prec emax Hprec Hmax (flt_min_fin prec emax Hprec Hmax) eq_refl) as [_ Hr].
    rewrite Hr, flt_min_fin_rank. cbn [flt_neg_inf flt_inf flt_rank]. lia.
Qed.

Lemma flt_next_ieee_max_fin : forall prec emax Hprec Hmax,
  flt_next_ieee prec emax Hprec Hmax (flt_max_fin prec emax Hprec Hmax) = flt_pos_inf prec emax.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  unfold flt_next_ieee.
  destruct (flt_eqb prec emax (flt_max_fin prec emax Hprec Hmax) (flt_neg_zero prec emax)) eqn:Ez.
  - apply flt_eqb_eq in Ez; try assumption.
    pose proof (f_equal (flt_rank prec emax) Ez) as Hr.
    rewrite flt_max_fin_rank in Hr. cbn [flt_neg_zero flt_zero flt_rank] in Hr. lia.
  - apply flt_next_max_fin.
Qed.

Lemma backward_add_lower_bound : forall prec emax Hprec Hmax (x y z bres eother : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax y = true ->
  flt_is_finite prec emax z = true ->
  flt_is_finite prec emax bres = true ->
  flt_is_finite prec emax eother = true ->
  z = flt_add prec emax Hprec Hmax mode_NE x y ->
  flt_le bres z ->
  flt_le y eother ->
  flt_le (flt_sub prec emax Hprec Hmax mode_UP (flt_prev_ieee prec emax Hprec Hmax bres) eother) x.
Proof.
  intros prec emax Hprec Hmax x y z bres eother Hfx Hfy Hfz Hfbr Hfeo Hz Hbrz Hyeo.
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  destruct (flt_eqb prec emax bres (flt_min_fin prec emax Hprec Hmax)) eqn:Emin.
  - apply flt_eqb_eq in Emin; try assumption. subst bres.
    rewrite flt_prev_ieee_min_fin.
    rewrite flt_sub_eq_add_neg.
    destruct eother; cbn [flt_is_finite is_finite] in Hfeo; try discriminate;
      change (flt_add prec emax Hprec Hmax mode_UP (flt_neg_inf prec emax) _) with (flt_neg_inf prec emax);
      apply flt_neg_inf_le; assumption.
  - assert (Hnmin : bres <> flt_min_fin prec emax Hprec Hmax).
    { intro Heq. subst bres. rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Emin. discriminate. }
    pose proof (flt_prev_ieee_finite_B2R prec emax Hprec Hmax bres Hfbr Hnmin) as [Hfbr' Hbr'_lt].
    set (bres' := flt_prev_ieee prec emax Hprec Hmax bres) in *.
    pose proof (flt_le_B2R prec emax bres z Hprec Hmax Hfbr Hfz Hbrz) as Hbr_z.
    pose proof (flt_le_B2R prec emax y eother Hprec Hmax Hfy Hfeo Hyeo) as Hy_eo.
    pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
    pose proof (valid_rnd_round_mode mode_NE) as HvrNE.
    pose proof (valid_rnd_round_mode mode_UP) as HvrUP.
    (* Strictly: B2R bres' < B2R x + B2R y *)
    assert (Hstrict : (B2R bres' < B2R x + B2R y)%R).
    { destruct (Rlt_le_dec (B2R bres') (B2R x + B2R y)) as [Hlt | Hge]; [exact Hlt |].
      exfalso.
      pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_NE x y Hfx Hfy) as Hzr.
      rewrite <- Hz in Hzr. unfold is_flocq_rounded in Hzr.
      assert (Hgf_br' : generic_format radix2 (SpecFloat.fexp prec emax) (B2R bres'))
        by (apply generic_format_B2R).
      assert (Hrnd_le : (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R x + B2R y) <= B2R bres')%R).
      { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R bres') Hgf_br').
        apply round_le; assumption. }
      destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R x + B2R y)))
                              (bpow radix2 emax)) as [Hb | Hb].
      - destruct Hzr as [Hz_eq _]. lra.
      - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hzr.
        rewrite Hzr in Hfz. destruct (Rlt_bool (B2R x + B2R y) 0); discriminate. }
    assert (Hdiff_lt : (B2R bres' - B2R eother < B2R x)%R) by lra.
    (* Now apply Flocq specification for flt_sub mode_UP bres' eother *)
    rewrite flt_sub_eq_add_neg.
    assert (Hfneo : flt_is_finite prec emax (flt_neg prec emax eother) = true)
      by (unfold flt_is_finite, flt_neg; rewrite is_finite_Bopp; exact Hfeo).
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_UP bres' (flt_neg prec emax eother) Hfbr' Hfneo) as Hsub.
    cbv zeta in Hsub. unfold is_flocq_rounded in Hsub.
    assert (Hneg_eq : B2R (flt_neg prec emax eother) = (- B2R eother)%R) by apply B2R_Bopp.
    rewrite Hneg_eq in Hsub.
    set (d := (B2R bres' + - B2R eother)%R) in *.
    set (b := flt_add prec emax Hprec Hmax mode_UP bres' (flt_neg prec emax eother)) in *.
    assert (Hgf_x : generic_format radix2 (SpecFloat.fexp prec emax) (B2R x))
      by (apply generic_format_B2R).
    assert (Hrnd_le_x : (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) d <= B2R x)%R).
    { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) (B2R x) Hgf_x).
      apply round_le; [exact Hve | exact HvrUP | unfold d; lra]. }
    destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) d))
                            (bpow radix2 emax)) as [Hbd | Hbd].
    + destruct Hsub as [Hb_eq [Hfb _]].
      apply B2R_le_flt_le; [exact Hprec | exact Hmax | exact Hfb | exact Hfx | lra |].
      intros Hb0 Hsb.
      (* If B2R b = 0, then since B2R b <= B2R x, if B2R x > 0 then flt_sign x = false.
         And B2R x = 0 is impossible because d < 0 implies d <= -min_sub implies B2R b <= -min_sub < 0! *)
      destruct (Rle_lt_or_eq_dec _ _ (ltac:(lra) : (0 <= B2R x)%R)) as [Hxpos | Hx0].
      * apply B2R_sign_pos; assumption.
      * exfalso.
        assert (Hlt_e : (B2R bres' < B2R eother)%R) by (unfold d in Hdiff_lt; lra).
        pose proof (B2R_diff_ge_min_sub prec emax Hprec Hmax eother bres' Hfeo Hfbr' Hlt_e) as Hms.
        assert (Hgf_nms : generic_format radix2 (SpecFloat.fexp prec emax) (- B2R (flt_min_sub prec emax Hprec Hmax))%R).
        { apply generic_format_opp, generic_format_B2R. }
        assert (Hle_nms : (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) d <=
                           - B2R (flt_min_sub prec emax Hprec Hmax))%R).
        { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) _ Hgf_nms).
          apply round_le; [exact Hve | exact HvrUP | unfold d; lra]. }
        rewrite B2R_min_sub in Hle_nms.
        pose proof (bpow_gt_0 radix2 (flt_emin prec emax)). lra.
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hsub.
      destruct (Rlt_bool_spec d 0) as [Hd_neg | Hd_pos].
      * rewrite Hsub. cbn [overflow_to_inf].
        apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hfx; tauto.
      * exfalso.
        pose proof (abs_B2R_lt_emax prec emax x) as Hx_bd.
        assert (Hrnd_nn : (0 <= round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) d)%R).
        { rewrite <- (round_0 radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP)).
          apply round_le; assumption. }
        unfold Rabs in Hbd, Hx_bd.
        destruct (Rcase_abs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_UP) d));
        destruct (Rcase_abs (B2R x)); lra.
Qed.

Lemma backward_add_upper_bound : forall prec emax Hprec Hmax (x y z eres bother : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax y = true ->
  flt_is_finite prec emax z = true ->
  flt_is_finite prec emax eres = true ->
  flt_is_finite prec emax bother = true ->
  z = flt_add prec emax Hprec Hmax mode_NE x y ->
  flt_le z eres ->
  flt_le bother y ->
  flt_le x (flt_sub prec emax Hprec Hmax mode_DN (flt_next_ieee prec emax Hprec Hmax eres) bother).
Proof.
  intros prec emax Hprec Hmax x y z eres bother Hfx Hfy Hfz Hfer Hfbo Hz Hzer Hboy.
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  destruct (flt_eqb prec emax eres (flt_max_fin prec emax Hprec Hmax)) eqn:Emax.
  - apply flt_eqb_eq in Emax; try assumption. subst eres.
    rewrite flt_next_ieee_max_fin.
    rewrite flt_sub_eq_add_neg.
    destruct bother; cbn [flt_is_finite is_finite] in Hfbo; try discriminate;
      change (flt_add prec emax Hprec Hmax mode_DN (flt_pos_inf prec emax) _) with (flt_pos_inf prec emax);
      apply flt_le_pos_inf; assumption.
  - assert (Hnmax : eres <> flt_max_fin prec emax Hprec Hmax).
    { intro Heq. subst eres. rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Emax. discriminate. }
    pose proof (flt_next_ieee_finite_B2R prec emax Hprec Hmax eres Hfer Hnmax) as [Hfer' Her'_gt].
    set (eres' := flt_next_ieee prec emax Hprec Hmax eres) in *.
    pose proof (flt_le_B2R prec emax z eres Hprec Hmax Hfz Hfer Hzer) as Hz_er.
    pose proof (flt_le_B2R prec emax bother y Hprec Hmax Hfbo Hfy Hboy) as Hbo_y.
    pose proof (valid_exp_fexp prec emax Hprec Hmax) as Hve.
    pose proof (valid_rnd_round_mode mode_NE) as HvrNE.
    pose proof (valid_rnd_round_mode mode_DN) as HvrDN.
    assert (Hstrict : (B2R x + B2R y < B2R eres')%R).
    { destruct (Rlt_le_dec (B2R x + B2R y) (B2R eres')) as [Hlt | Hge]; [exact Hlt |].
      exfalso.
      pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_NE x y Hfx Hfy) as Hzr.
      rewrite <- Hz in Hzr. unfold is_flocq_rounded in Hzr.
      assert (Hgf_er' : generic_format radix2 (SpecFloat.fexp prec emax) (B2R eres'))
        by (apply generic_format_B2R).
      assert (Hrnd_ge : (B2R eres' <= round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R x + B2R y))%R).
      { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R eres') Hgf_er').
        apply round_le; assumption. }
      destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R x + B2R y)))
                              (bpow radix2 emax)) as [Hb | Hb].
      - destruct Hzr as [Hz_eq _]. lra.
      - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hzr.
        rewrite Hzr in Hfz. destruct (Rlt_bool (B2R x + B2R y) 0); discriminate. }
    assert (Hdiff_gt : (B2R x < B2R eres' - B2R bother)%R) by lra.
    rewrite flt_sub_eq_add_neg.
    assert (Hfnbo : flt_is_finite prec emax (flt_neg prec emax bother) = true)
      by (unfold flt_is_finite, flt_neg; rewrite is_finite_Bopp; exact Hfbo).
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_DN eres' (flt_neg prec emax bother) Hfer' Hfnbo) as Hsub.
    cbv zeta in Hsub. unfold is_flocq_rounded in Hsub.
    assert (Hneg_eq : B2R (flt_neg prec emax bother) = (- B2R bother)%R) by apply B2R_Bopp.
    rewrite Hneg_eq in Hsub.
    set (d := (B2R eres' + - B2R bother)%R) in *.
    set (e := flt_add prec emax Hprec Hmax mode_DN eres' (flt_neg prec emax bother)) in *.
    assert (Hgf_x : generic_format radix2 (SpecFloat.fexp prec emax) (B2R x))
      by (apply generic_format_B2R).
    assert (Hx_le_rnd : (B2R x <= round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) d)%R).
    { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) (B2R x) Hgf_x).
      apply round_le; [exact Hve | exact HvrDN | unfold d; lra]. }
    destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) d))
                            (bpow radix2 emax)) as [Hbd | Hbd].
    + destruct Hsub as [He_eq [Hfe _]].
      apply B2R_le_flt_le; [exact Hprec | exact Hmax | exact Hfx | exact Hfe | lra |].
      intros Hx0 Hsfx.
      (* If B2R x = 0, then d > 0 implies d >= min_sub implies B2R e >= min_sub > 0, so flt_sign e = false! *)
      assert (Hlt_b : (B2R bother < B2R eres')%R) by (unfold d in Hdiff_gt; lra).
      pose proof (B2R_diff_ge_min_sub prec emax Hprec Hmax eres' bother Hfer' Hfbo Hlt_b) as Hms.
      assert (Hgf_ms : generic_format radix2 (SpecFloat.fexp prec emax) (B2R (flt_min_sub prec emax Hprec Hmax)))
        by (apply generic_format_B2R).
      assert (Hge_ms : (B2R (flt_min_sub prec emax Hprec Hmax) <=
                        round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) d)%R).
      { rewrite <- (round_generic radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) _ Hgf_ms).
        apply round_le; [exact Hve | exact HvrDN | unfold d; lra]. }
      rewrite B2R_min_sub in Hge_ms.
      pose proof (bpow_gt_0 radix2 (flt_emin prec emax)).
      apply B2R_sign_pos; [exact Hfe | lra].
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hsub.
      destruct (Rlt_bool_spec d 0) as [Hd_neg | Hd_pos].
      * exfalso.
        pose proof (abs_B2R_lt_emax prec emax x) as Hx_bd.
        assert (Hrnd_np : (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) d <= 0)%R).
        { rewrite <- (round_0 radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN)).
          apply round_le; [exact Hve | exact HvrDN | lra]. }
        unfold Rabs in Hbd, Hx_bd.
        destruct (Rcase_abs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_DN) d));
        destruct (Rcase_abs (B2R x)); lra.
      * rewrite Hsub. cbn [overflow_to_inf].
        apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax) in Hfx; tauto.
Qed.

Lemma backward_add_one_sound : forall prec emax Hprec Hmax (other result : fval prec emax) x y,
  wf other -> wf result ->
  gamma other y ->
  gamma result (flt_add prec emax Hprec Hmax mode_NE x y) ->
  exists v', backward_add_one prec emax Hprec Hmax other result = Value v' /\ gamma v' x.
Proof.
  intros prec emax Hprec Hmax other result x y Hwo Hwr Hy Hz.
  unfold backward_add_one.
  set (z := flt_add prec emax Hprec Hmax mode_NE x y) in *.
  destruct (contains_infinity prec emax result ||
            (contains_nan prec emax other && contains_nan prec emax result)) eqn:Etop.
  - exists (top prec emax). split; [reflexivity | apply top_sound; assumption].
  - apply orb_false_iff in Etop. destruct Etop as [Enoinf Enonans].
    unfold contains_infinity in Enoinf.
    apply orb_false_iff in Enoinf. destruct Enoinf as [Enoni Enopi].
    assert (Hwf_fin : forall w,
      match result, narrow prec emax (top_finite prec emax Hprec Hmax) other with
      | FNaN, _ | _, Bottom | _, Value FNaN => Bottom
      | FItv bres eres _, Value (FItv bother eother _) =>
          inject prec emax false
            (flt_sub prec emax Hprec Hmax mode_UP (flt_prev_ieee prec emax Hprec Hmax bres) eother)
            (flt_sub prec emax Hprec Hmax mode_DN (flt_next_ieee prec emax Hprec Hmax eres) bother)
      end = Value w -> wf w).
    { intros w Hw.
      destruct result as [| bres eres nres]; [discriminate |].
      destruct (narrow prec emax (top_finite prec emax Hprec Hmax) other) as [| [| bother eother nother]];
        try discriminate.
      eapply inject_wf; eassumption. }
    assert (Hwf_nan : forall w,
      (if contains_nan prec emax result then
         Value (if contains_neg_infinity prec emax other then
                  add_pos_infinity prec emax
                    (if contains_pos_infinity prec emax other then add_neg_infinity prec emax FNaN else FNaN)
                else
                  if contains_pos_infinity prec emax other then add_neg_infinity prec emax FNaN else FNaN)
       else Bottom) = Value w -> wf w).
    { intros w Hw.
      destruct (contains_nan prec emax result); [| discriminate].
      inversion Hw; subst; clear Hw.
      assert (Hwf1 : wf (if contains_pos_infinity prec emax other
                         then add_neg_infinity prec emax FNaN else FNaN)).
      { destruct (contains_pos_infinity prec emax other); [apply add_neg_infinity_wf; try assumption; exact I | exact I]. }
      destruct (contains_neg_infinity prec emax other); [apply add_pos_infinity_wf; assumption | exact Hwf1]. }
    (* Helper: z cannot be infinite *)
    assert (Hz_ninf : flt_is_inf prec emax z = false).
    { destruct (flt_is_inf prec emax z) eqn:Hi; [| reflexivity].
      exfalso. apply flt_is_inf_iff in Hi. destruct Hi as [Hzi | Hzi]; rewrite Hzi in Hz.
      - apply (proj2 (contains_neg_infinity_sound prec emax result Hprec Hmax Hwr)) in Hz. congruence.
      - apply (proj2 (contains_pos_infinity_sound prec emax result Hprec Hmax Hwr)) in Hz. congruence. }
    (* Case split on whether x or y is NaN, Inf, or Finite *)
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    { (* x = NaN -> z = NaN -> contains_nan result = true *)
      apply flt_is_nan_iff in Hnx. subst x.
      assert (Hzn : z = flt_nan prec emax) by reflexivity.
      rewrite Hzn in Hz.
      apply (proj2 (contains_nan_sound prec emax result)) in Hz.
      rewrite Hz in *.
      eapply ob_join_sound_r; [exact Hprec | exact Hmax | exact Hwf_fin | exact Hwf_nan | reflexivity |].
      assert (Hgn0 : gamma (@FNaN prec emax) (flt_nan prec emax)) by reflexivity.
      assert (Hwf1 : wf (if contains_pos_infinity prec emax other
                         then add_neg_infinity prec emax FNaN else FNaN)).
      { destruct (contains_pos_infinity prec emax other); [apply add_neg_infinity_wf; try assumption; exact I | exact I]. }
      assert (Hgn1 : gamma (if contains_pos_infinity prec emax other
                            then add_neg_infinity prec emax FNaN else FNaN) (flt_nan prec emax)).
      { destruct (contains_pos_infinity prec emax other);
          [apply add_neg_infinity_sound; [exact Hprec | exact Hmax | exact I | left; exact Hgn0] | exact Hgn0]. }
      destruct (contains_neg_infinity prec emax other);
        [apply add_pos_infinity_sound; [exact Hprec | exact Hmax | exact Hwf1 | left; exact Hgn1] | exact Hgn1]. }
    destruct (flt_is_nan prec emax y) eqn:Hny.
    { (* y = NaN -> z = NaN -> contradiction with Enonans *)
      exfalso. apply flt_is_nan_iff in Hny. subst y.
      assert (Hzn : z = flt_nan prec emax) by (unfold z; destruct x; reflexivity).
      rewrite Hzn in Hz.
      apply (proj2 (contains_nan_sound prec emax other)) in Hy.
      apply (proj2 (contains_nan_sound prec emax result)) in Hz.
      rewrite Hy, Hz in Enonans. discriminate. }
    destruct (flt_is_inf prec emax x) eqn:Hix.
    { (* x = +-inf *)
      apply flt_is_inf_iff in Hix. destruct Hix as [-> | ->].
      - (* x = -inf: y must be +inf (else z = -inf, contradicting Hz_ninf) *)
        destruct y as [| [] | |]; cbn [flt_is_nan] in Hny; try discriminate;
          try (unfold z in Hz_ninf; discriminate).
        (* y = +inf -> z = NaN *)
        assert (Hzn : z = flt_nan prec emax) by reflexivity.
        rewrite Hzn in Hz.
        apply (proj2 (contains_nan_sound prec emax result)) in Hz.
        change (B754_infinity false) with (flt_pos_inf prec emax) in Hy.
        apply (proj2 (contains_pos_infinity_sound prec emax other Hprec Hmax Hwo)) in Hy.
        rewrite Hz, Hy in *.
        eapply ob_join_sound_r; [exact Hprec | exact Hmax | exact Hwf_fin | exact Hwf_nan | reflexivity |].
        assert (Hwf1 : wf (add_neg_infinity prec emax FNaN))
          by (apply add_neg_infinity_wf; [exact Hprec | exact Hmax | exact I]).
        assert (Hg1 : gamma (add_neg_infinity prec emax FNaN) (flt_neg_inf prec emax))
          by (apply add_neg_infinity_sound; [exact Hprec | exact Hmax | exact I | right; reflexivity]).
        destruct (contains_neg_infinity prec emax other);
          [apply add_pos_infinity_sound; [exact Hprec | exact Hmax | exact Hwf1 | left; exact Hg1] | exact Hg1].
      - (* x = +inf: y must be -inf *)
        destruct y as [| [] | |]; cbn [flt_is_nan] in Hny; try discriminate;
          try (unfold z in Hz_ninf; discriminate).
        assert (Hzn : z = flt_nan prec emax) by reflexivity.
        rewrite Hzn in Hz.
        apply (proj2 (contains_nan_sound prec emax result)) in Hz.
        change (B754_infinity true) with (flt_neg_inf prec emax) in Hy.
        apply (proj2 (contains_neg_infinity_sound prec emax other Hprec Hmax Hwo)) in Hy.
        rewrite Hz, Hy in *.
        eapply ob_join_sound_r; [exact Hprec | exact Hmax | exact Hwf_fin | exact Hwf_nan | reflexivity |].
        assert (Hwf1 : wf (if contains_pos_infinity prec emax other
                           then add_neg_infinity prec emax FNaN else FNaN)).
        { destruct (contains_pos_infinity prec emax other); [apply add_neg_infinity_wf; try assumption; exact I | exact I]. }
        apply add_pos_infinity_sound; [exact Hprec | exact Hmax | exact Hwf1 | right; reflexivity]. }
    destruct (flt_is_inf prec emax y) eqn:Hiy.
    { (* x finite, y = +-inf -> z = +-inf, contradicting Hz_ninf *)
      exfalso. apply flt_is_inf_iff in Hiy.
      destruct Hiy as [-> | ->]; destruct x; cbn [flt_is_nan flt_is_inf] in Hnx, Hix; try discriminate;
        unfold z in Hz_ninf; discriminate. }
    (* Now BOTH x and y are finite! *)
    assert (Hfx : flt_is_finite prec emax x = true) by (apply flt_is_finite_spec; split; assumption).
    assert (Hfy : flt_is_finite prec emax y = true) by (apply flt_is_finite_spec; split; assumption).
    assert (Hnz : flt_is_nan prec emax z = false).
    { pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_NE x y Hfx Hfy) as Hzr.
      fold z in Hzr. unfold is_flocq_rounded in Hzr.
      destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode mode_NE) (B2R x + B2R y)))
                         (bpow radix2 emax)).
      - destruct Hzr as [_ [Hfz _]]. apply flt_is_finite_spec in Hfz; tauto.
      - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hzr.
        rewrite Hzr. destruct (Rlt_bool (B2R x + B2R y) 0); reflexivity. }
    assert (Hfz : flt_is_finite prec emax z = true) by (apply flt_is_finite_spec; split; assumption).
    (* result cannot be FNaN *)
    destruct result as [| bres eres nres]; [unfold gamma in Hz; congruence |].
    unfold gamma in Hz. rewrite Hnz in Hz. destruct Hz as [Hbrz Hzer].
    pose proof Hwr as [Hnbr [Hner _]].
    (* bres and eres are finite since contains_neg_infinity = false and contains_pos_infinity = false *)
    assert (Hfbr : flt_is_finite prec emax bres = true).
    { apply flt_is_finite_spec. split; [exact Hnbr |].
      destruct (flt_is_inf prec emax bres) eqn:Hi; [| reflexivity].
      exfalso. apply flt_is_inf_iff in Hi. destruct Hi as [-> | ->].
      - unfold contains_neg_infinity in Enoni.
        rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Enoni. discriminate.
      - pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax z Hprec Hmax Hnz) Hbrz) as Heq.
        rewrite Heq in Hfz. discriminate. }
    assert (Hfer : flt_is_finite prec emax eres = true).
    { apply flt_is_finite_spec. split; [exact Hner |].
      destruct (flt_is_inf prec emax eres) eqn:Hi; [| reflexivity].
      exfalso. apply flt_is_inf_iff in Hi. destruct Hi as [-> | ->].
      - pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hzer (flt_neg_inf_le prec emax z Hprec Hmax Hnz)) as Heq.
        rewrite Heq in Hfz. discriminate.
      - unfold contains_pos_infinity in Enopi.
        rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Enopi. discriminate. }
    (* narrow (top_finite ...) other succeeds and contains y *)
    destruct (narrow_sound prec emax (top_finite prec emax Hprec Hmax) other Hprec Hmax
                (top_finite_wf prec emax Hprec Hmax) Hwo y
                (proj2 (top_finite_sound prec emax Hprec Hmax y) Hfy) Hy) as [other_f [Hnar Hgy_f]].
    rewrite Hnar.
    destruct other_f as [| bother eother nother]; [unfold gamma in Hgy_f; congruence |].
    pose proof (narrow_wf prec emax _ _ _ Hprec Hmax (top_finite_wf prec emax Hprec Hmax) Hwo Hnar) as Hwof.
    pose proof Hwof as [Hnbo [Hneo _]].
    assert (Hfbo : flt_is_finite prec emax bother = true).
    { apply (proj1 (top_finite_sound prec emax Hprec Hmax bother)).
      refine (proj1 (narrow_complete prec emax _ _ _ Hprec Hmax (top_finite_wf prec emax Hprec Hmax) Hwo Hnar bother _)).
      unfold gamma. rewrite Hnbo. split; [apply flt_le_refl; assumption | exact Hwof]. }
    assert (Hfeo : flt_is_finite prec emax eother = true).
    { apply (proj1 (top_finite_sound prec emax Hprec Hmax eother)).
      refine (proj1 (narrow_complete prec emax _ _ _ Hprec Hmax (top_finite_wf prec emax Hprec Hmax) Hwo Hnar eother _)).
      unfold gamma. rewrite Hneo. split; [exact Hwof | apply flt_le_refl; assumption]. }
    unfold gamma in Hgy_f. rewrite Hny in Hgy_f. destruct Hgy_f as [Hboy Hyeo].
    set (b := flt_sub prec emax Hprec Hmax mode_UP (flt_prev_ieee prec emax Hprec Hmax bres) eother).
    set (e := flt_sub prec emax Hprec Hmax mode_DN (flt_next_ieee prec emax Hprec Hmax eres) bother).
    assert (Hbx : flt_le b x)
      by (apply backward_add_lower_bound with (y := y) (z := z); try assumption; reflexivity).
    assert (Hxe : flt_le x e)
      by (apply backward_add_upper_bound with (y := y) (z := z); try assumption; reflexivity).
    assert (Hbe : flt_le b e) by (eapply flt_le_trans; eassumption).
    pose proof Hbe as [Hnb [Hne _]].
    assert (Hinj : inject prec emax false b e = Value (FItv b e false)).
    { unfold inject. rewrite Hnb, Hne. simpl.
      rewrite (proj2 (flt_leb_le prec emax b e Hprec Hmax Hnb Hne) Hbe). reflexivity. }
    eapply ob_join_sound_l; [exact Hprec | exact Hmax | | exact Hwf_nan | exact Hinj |].
    + intros w Hw. eapply inject_wf; eassumption.
    + unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma flt_add_comm : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_add prec emax Hprec Hmax m x y = flt_add prec emax Hprec Hmax m y x.
Proof.
  intros prec emax Hprec Hmax m x y.
  destruct (flt_is_finite prec emax x) eqn:Hfx;
  destruct (flt_is_finite prec emax y) eqn:Hfy.
  - pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m x y Hfx Hfy) as Hxy.
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m y x Hfy Hfx) as Hyx.
    apply flt_le_antisym; [exact Hprec | exact Hmax | |].
    + eapply flocq_round_result_le;
        [exact Hprec | exact Hmax | exact Hxy | exact Hyx | lra |].
      intros _ _ Hsz.
      rewrite (Rplus_comm (B2R y) (B2R x)).
      destruct (Rcompare (B2R x + B2R y) 0); try exact Hsz.
      destruct m; try (rewrite andb_comm; exact Hsz); rewrite orb_comm; exact Hsz.
    + eapply flocq_round_result_le;
        [exact Hprec | exact Hmax | exact Hyx | exact Hxy | lra |].
      intros _ _ Hsz.
      rewrite (Rplus_comm (B2R x) (B2R y)).
      destruct (Rcompare (B2R y + B2R x) 0); try exact Hsz.
      destruct m; try (rewrite andb_comm; exact Hsz); rewrite orb_comm; exact Hsz.
  - destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
      cbn [flt_is_finite is_finite] in Hfx, Hfy; try discriminate;
      try (destruct sx, sy; reflexivity); try (destruct sx; reflexivity);
      try (destruct sy; reflexivity); reflexivity.
  - destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
      cbn [flt_is_finite is_finite] in Hfx, Hfy; try discriminate;
      try (destruct sx, sy; reflexivity); try (destruct sx; reflexivity);
      try (destruct sy; reflexivity); reflexivity.
  - destruct x as [sx | sx | | sx mx ex Hx], y as [sy | sy | | sy my ey Hy];
      cbn [flt_is_finite is_finite] in Hfx, Hfy; try discriminate;
      try (destruct sx, sy; reflexivity); try (destruct sx; reflexivity);
      try (destruct sy; reflexivity); reflexivity.
Qed.

Theorem backward_add_sound : forall prec emax Hprec Hmax (left right result : fval prec emax) x y,
  wf left -> wf right -> wf result ->
  gamma left x -> gamma right y ->
  gamma result (flt_add prec emax Hprec Hmax mode_NE x y) ->
  exists l' r',
    backward_add prec emax Hprec Hmax left right result = Value (l', r') /\
    gamma l' x /\ gamma r' y.
Proof.
  intros prec emax Hprec Hmax left right result x y Hwl Hwr Hwres Hgx Hgy Hgz.
  unfold backward_add.
  destruct (backward_add_one_sound prec emax Hprec Hmax right result x y Hwr Hwres Hgy Hgz)
    as [l_pre [Hl1 Hgl1]].
  rewrite Hl1.
  pose proof (backward_add_one_wf prec emax Hprec Hmax right result l_pre Hl1) as Hwlp.
  destruct (narrow_sound prec emax left l_pre Hprec Hmax Hwl Hwlp x Hgx Hgl1) as [left' [Hnl Hgl']].
  rewrite Hnl.
  rewrite flt_add_comm in Hgz.
  destruct (backward_add_one_sound prec emax Hprec Hmax left result y x Hwl Hwres Hgx Hgz)
    as [r_pre [Hr1 Hgr1]].
  rewrite Hr1.
  pose proof (backward_add_one_wf prec emax Hprec Hmax left result r_pre Hr1) as Hwrp.
  destruct (narrow_sound prec emax right r_pre Hprec Hmax Hwr Hwrp y Hgy Hgr1) as [right' [Hnr Hgr']].
  rewrite Hnr.
  exists left', right'. repeat split; assumption.
Qed.

Theorem backward_sub_sound : forall prec emax Hprec Hmax (left right result : fval prec emax) x y,
  wf left -> wf right -> wf result ->
  gamma left x -> gamma right y ->
  gamma result (flt_sub prec emax Hprec Hmax mode_NE x y) ->
  exists l' r',
    backward_sub prec emax Hprec Hmax left right result = Value (l', r') /\
    gamma l' x /\ gamma r' y.
Proof.
  intros prec emax Hprec Hmax left right result x y Hwl Hwr Hwres Hgx Hgy Hgz.
  rewrite flt_sub_eq_add_neg in Hgz.
  pose proof (bwd_neg_fval_wf prec emax right Hprec Hmax Hwr) as Hwnr.
  pose proof (bwd_neg_fval_sound prec emax right y Hprec Hmax Hgy) as Hgnr.
  destruct (backward_add_sound prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result
              x (flt_neg prec emax y) Hwl Hwnr Hwres Hgx Hgnr Hgz) as [l' [nr' [Hadd [Hgl Hgnr']]]].
  unfold backward_sub. rewrite Hadd.
  exists l', (bwd_neg_fval prec emax nr').
  repeat split; try assumption.
  rewrite <- (flt_neg_invol prec emax y).
  apply bwd_neg_fval_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 6: Inexact ([Long_Double] / [Real]) backward transformers            *)
(**   Matches [Float_interval.Make(Fc_float)] when [F.is_exact prec = false]. *)
(** ========================================================================= *)

Definition backward_lt_inexact (prec emax : Z) (b1 e1 e2 : flt prec emax)
  : or_bottom (fval prec emax) :=
  if flt_ieee_leb prec emax e2 b1 then Bottom
  else
    let e2' := if flt_is_a_zero prec emax e2 then flt_neg_zero prec emax else e2 in
    backward_le_aux prec emax b1 e1 e2'.

Definition backward_gt_inexact (prec emax : Z) (b1 e1 b2 : flt prec emax)
  : or_bottom (fval prec emax) :=
  if flt_ieee_leb prec emax e1 b2 then Bottom
  else
    let b2' := if flt_is_a_zero prec emax b2 then flt_pos_zero prec emax else b2 in
    backward_ge_aux prec emax b1 e1 b2'.

Definition backward_comp_left_true_finite_inexact (prec emax : Z)
  (op : relation) (b1 e1 b2 e2 : flt prec emax) : or_bottom (fval prec emax) :=
  match op with
  | Le => backward_le prec emax b1 e1 e2
  | Ge => backward_ge prec emax b1 e1 b2
  | Lt => backward_lt_inexact prec emax b1 e1 e2
  | Gt => backward_gt_inexact prec emax b1 e1 b2
  | Eq =>
      let v2 := FItv b2 e2 false in
      let v2' :=
        if contains_a_zero prec emax v2 then
          join prec emax v2 (FItv (flt_neg_zero prec emax) (flt_pos_zero prec emax) false)
        else v2
      in
      narrow prec emax (FItv b1 e1 false) v2'
  | Ne =>
      if flt_ieee_eqb prec emax b2 e2 then
        ob_join prec emax
          (backward_lt_inexact prec emax b1 e1 b2)
          (backward_gt_inexact prec emax b1 e1 e2)
      else
        Value (FItv b1 e1 false)
  end.

Definition backward_comp_left_true_inexact (prec emax : Z)
  (op : relation) (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  let bf := backward_comp_left_true_finite_inexact prec emax op in
  match op with
  | Ne => backward_comp_with_nan prec emax bf v1 v2
  | _ => backward_comp_no_nan bf v1 v2
  end.

Definition backward_comp_left_false_inexact (prec emax : Z)
  (op : relation) (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  let bf := backward_comp_left_true_finite_inexact prec emax (opposite_rel op) in
  match op with
  | Ne => backward_comp_no_nan bf v1 v2
  | _ => backward_comp_with_nan prec emax bf v1 v2
  end.

Lemma backward_lt_inexact_wf : forall prec emax (b1 e1 e2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_is_nan prec emax e2 = false ->
  backward_lt_inexact prec emax b1 e1 e2 = Value v -> wf v.
Proof.
  intros prec emax b1 e1 e2 v Hprec Hmax H1 He2 Heq.
  unfold backward_lt_inexact in Heq.
  destruct (flt_ieee_leb prec emax e2 b1); [discriminate |].
  eapply backward_le_aux_wf; [exact Hprec | exact Hmax | exact H1 | | exact Heq].
  destruct (flt_is_a_zero prec emax e2); [reflexivity | exact He2].
Qed.

Lemma backward_gt_inexact_wf : forall prec emax (b1 e1 b2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_is_nan prec emax b2 = false ->
  backward_gt_inexact prec emax b1 e1 b2 = Value v -> wf v.
Proof.
  intros prec emax b1 e1 b2 v Hprec Hmax H1 Hb2 Heq.
  unfold backward_gt_inexact in Heq.
  destruct (flt_ieee_leb prec emax e1 b2); [discriminate |].
  eapply backward_ge_aux_wf; [exact Hprec | exact Hmax | exact H1 | | exact Heq].
  destruct (flt_is_a_zero prec emax b2); [reflexivity | exact Hb2].
Qed.

Lemma backward_lt_inexact_sound : forall prec emax (b1 e1 e2 x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b1 x -> flt_le x e1 -> flt_is_nan prec emax e2 = false ->
  flt_ieee_rank prec emax x < flt_ieee_rank prec emax e2 ->
  exists v', backward_lt_inexact prec emax b1 e1 e2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax b1 e1 e2 x Hprec Hmax Hbx Hxe He2 Hr.
  pose proof Hbx as [Hb1 [Hnx _]]. pose proof Hxe as [_ [He1 _]].
  pose proof (flt_le_ieee_rank prec emax b1 x Hprec Hmax Hbx) as Hrb.
  unfold backward_lt_inexact.
  destruct (flt_ieee_leb prec emax e2 b1) eqn:Eleb.
  { apply flt_ieee_leb_rank in Eleb; try assumption. lia. }
  set (e2' := if flt_is_a_zero prec emax e2 then flt_neg_zero prec emax else e2).
  assert (He2'_nn : flt_is_nan prec emax e2' = false).
  { unfold e2'. destruct (flt_is_a_zero prec emax e2); [reflexivity | exact He2]. }
  assert (Hx_le_e2' : flt_le x e2').
  { apply flt_le_rank_iff; try assumption. repeat split; try assumption.
    unfold e2'.
    destruct (flt_is_a_zero prec emax e2) eqn:Hz.
    - apply flt_ieee_rank_eq_0_iff in Hz; try assumption.
      unfold flt_ieee_rank in Hr, Hz. cbn [flt_neg_zero flt_zero flt_rank].
      destruct (Z.leb_spec (flt_rank prec emax x) 0); lia.
    - unfold flt_ieee_rank in Hr.
      destruct (Z.leb_spec (flt_rank prec emax x) 0);
      destruct (Z.leb_spec (flt_rank prec emax e2) 0); lia. }
  assert (Hb1_e2' : flt_le b1 e2') by (eapply flt_le_trans; eassumption).
  unfold backward_le_aux.
  rewrite (proj2 (flt_leb_le prec emax b1 e2' Hprec Hmax Hb1 He2'_nn) Hb1_e2'). simpl.
  destruct (flt_leb prec emax e1 e2').
  - exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
  - exists (FItv b1 e2' false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma backward_gt_inexact_sound : forall prec emax (b1 e1 b2 x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b1 x -> flt_le x e1 -> flt_is_nan prec emax b2 = false ->
  flt_ieee_rank prec emax b2 < flt_ieee_rank prec emax x ->
  exists v', backward_gt_inexact prec emax b1 e1 b2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax b1 e1 b2 x Hprec Hmax Hbx Hxe Hb2 Hr.
  pose proof Hbx as [Hb1 [Hnx _]]. pose proof Hxe as [_ [He1 _]].
  pose proof (flt_le_ieee_rank prec emax x e1 Hprec Hmax Hxe) as Hre.
  unfold backward_gt_inexact.
  destruct (flt_ieee_leb prec emax e1 b2) eqn:Eleb.
  { apply flt_ieee_leb_rank in Eleb; try assumption. lia. }
  set (b2' := if flt_is_a_zero prec emax b2 then flt_pos_zero prec emax else b2).
  assert (Hb2'_nn : flt_is_nan prec emax b2' = false).
  { unfold b2'. destruct (flt_is_a_zero prec emax b2); [reflexivity | exact Hb2]. }
  assert (Hb2'_le_x : flt_le b2' x).
  { apply flt_le_rank_iff; try assumption. repeat split; try assumption.
    unfold b2'.
    destruct (flt_is_a_zero prec emax b2) eqn:Hz.
    - apply flt_ieee_rank_eq_0_iff in Hz; try assumption.
      unfold flt_ieee_rank in Hr, Hz. cbn [flt_pos_zero flt_zero flt_rank].
      destruct (Z.leb_spec (flt_rank prec emax x) 0); lia.
    - unfold flt_ieee_rank in Hr.
      destruct (Z.leb_spec (flt_rank prec emax b2) 0);
      destruct (Z.leb_spec (flt_rank prec emax x) 0); lia. }
  assert (Hb2'_e1 : flt_le b2' e1) by (eapply flt_le_trans; eassumption).
  unfold backward_ge_aux.
  rewrite (proj2 (flt_leb_le prec emax b2' e1 Hprec Hmax Hb2'_nn He1) Hb2'_e1). simpl.
  destruct (flt_leb prec emax b2' b1).
  - exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
  - exists (FItv b2' e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma backward_comp_left_true_finite_inexact_wf : forall prec emax op (b1 e1 b2 e2 : flt prec emax) v,
  1 < prec -> prec < emax ->
  flt_le b1 e1 -> flt_le b2 e2 ->
  backward_comp_left_true_finite_inexact prec emax op b1 e1 b2 e2 = Value v -> wf v.
Proof.
  intros prec emax op b1 e1 b2 e2 v Hprec Hmax H1 H2 Heq.
  pose proof H2 as [Hb2 [He2 _]].
  destruct op; unfold backward_comp_left_true_finite_inexact in Heq.
  - eapply backward_lt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact He2 | exact Heq].
  - eapply backward_le_wf; [exact Hprec | exact Hmax | exact H1 | exact He2 | exact Heq].
  - eapply backward_gt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact Hb2 | exact Heq].
  - eapply backward_ge_wf; [exact Hprec | exact Hmax | exact H1 | exact Hb2 | exact Heq].
  - set (v2 := FItv b2 e2 false) in *.
    assert (Hw2 : wf (if contains_a_zero prec emax v2 then
                        join prec emax v2 (FItv (flt_neg_zero prec emax) (flt_pos_zero prec emax) false)
                      else v2)).
    { destruct (contains_a_zero prec emax v2); [| exact H2].
      apply join_wf; [exact Hprec | exact Hmax | exact H2 |].
      apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption]. }
    eapply narrow_wf with (v1 := FItv b1 e1 false); [exact Hprec | exact Hmax | exact H1 | exact Hw2 | exact Heq].
  - destruct (flt_ieee_eqb prec emax b2 e2).
    + eapply ob_join_wf; [exact Hprec | exact Hmax | | | exact Heq];
        [intros w Hw; eapply backward_lt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact Hb2 | exact Hw]
        | intros w Hw; eapply backward_gt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact He2 | exact Hw]].
    + inversion Heq; subst; exact H1.
Qed.

Lemma backward_comp_left_true_finite_inexact_sound : forall prec emax op (b1 e1 b2 e2 x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le b1 x -> flt_le x e1 -> flt_le b2 y -> flt_le y e2 ->
  flt_rel_eval prec emax op x y = true ->
  exists v', backward_comp_left_true_finite_inexact prec emax op b1 e1 b2 e2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax op b1 e1 b2 e2 x y Hprec Hmax Hbx Hxe Hby Hye Hrel.
  pose proof Hbx as [Hb1 [Hnx _]]. pose proof Hxe as [_ [He1 _]].
  pose proof Hby as [Hb2 [Hny _]]. pose proof Hye as [_ [He2 _]].
  assert (H1 : flt_le b1 e1) by (eapply flt_le_trans; eassumption).
  assert (H2 : flt_le b2 e2) by (eapply flt_le_trans; eassumption).
  pose proof (flt_le_ieee_rank prec emax b2 y Hprec Hmax Hby) as Hrb2.
  pose proof (flt_le_ieee_rank prec emax y e2 Hprec Hmax Hye) as Hre2.
  unfold flt_rel_eval in Hrel.
  rewrite flt_ieee_compare_rank in Hrel by assumption.
  destruct op; unfold backward_comp_left_true_finite_inexact.
  - destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate.
    apply backward_lt_inexact_sound; try assumption; lia.
  - destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate;
      apply backward_le_sound; try assumption; lia.
  - destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate.
    apply backward_gt_inexact_sound; try assumption; lia.
  - destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)); try discriminate;
      apply backward_ge_sound; try assumption; lia.
  - destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)) as [Heqr | |]; try discriminate.
    set (v2 := FItv b2 e2 false).
    set (v2' := if contains_a_zero prec emax v2 then
                  join prec emax v2 (FItv (flt_neg_zero prec emax) (flt_pos_zero prec emax) false)
                else v2).
    assert (Hwz : wf (FItv (flt_neg_zero prec emax) (flt_pos_zero prec emax) false))
      by (apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption]).
    assert (Hw2' : wf v2').
    { unfold v2'. destruct (contains_a_zero prec emax v2); [apply join_wf; assumption | exact H2]. }
    assert (Hxv2' : gamma v2' x).
    { destruct (Z.eq_dec (flt_ieee_rank prec emax x) 0) as [Hx0 | Hxnz].
      - assert (Hy0 : flt_ieee_rank prec emax y = 0) by lia.
        apply flt_ieee_rank_eq_0_iff in Hy0; try assumption.
        apply flt_is_a_zero_spec in Hy0; try assumption.
        assert (Hcz : contains_a_zero prec emax v2 = true).
        { apply contains_a_zero_sound; [exact Hprec | exact Hmax | exact H2 |].
          destruct Hy0 as [-> | ->]; [left | right]; unfold gamma; cbn [flt_is_nan]; split; assumption. }
        unfold v2'. rewrite Hcz.
        apply join_sound_r; [exact Hprec | exact Hmax | exact H2 | exact Hwz |].
        apply flt_ieee_rank_eq_0_iff in Hx0; try assumption.
        apply flt_is_a_zero_spec in Hx0; try assumption.
        destruct Hx0 as [-> | ->]; unfold gamma; cbn [flt_is_nan]; split;
          try (apply flt_le_refl; try assumption; reflexivity);
          apply flt_lt_le_weak; try assumption; apply flt_neg_zero_lt_pos_zero; assumption.
      - assert (Heqxy : x = y).
        { apply flt_rank_inj; try assumption.
          unfold flt_ieee_rank in Heqr, Hxnz.
          destruct (Z.leb_spec (flt_rank prec emax x) 0);
          destruct (Z.leb_spec (flt_rank prec emax y) 0); lia. }
        subst y.
        assert (Hxv2 : gamma v2 x) by (unfold gamma; rewrite Hnx; split; assumption).
        unfold v2'. destruct (contains_a_zero prec emax v2);
          [apply join_sound_l; assumption | exact Hxv2]. }
    apply narrow_sound; [exact Hprec | exact Hmax | exact H1 | exact Hw2' | | exact Hxv2'].
    unfold gamma. rewrite Hnx. split; assumption.
  - destruct (Z.compare_spec (flt_ieee_rank prec emax x) (flt_ieee_rank prec emax y)) as [| Hlt | Hgt]; try discriminate;
    destruct (flt_ieee_eqb prec emax b2 e2) eqn:Eeq.
    + apply flt_ieee_eqb_rank in Eeq; try assumption.
      destruct (backward_lt_inexact_sound prec emax b1 e1 b2 x Hprec Hmax Hbx Hxe Hb2 ltac:(lia)) as [vl [Hvl Hgl]].
      eapply ob_join_sound_l; [exact Hprec | exact Hmax | | | exact Hvl | exact Hgl];
        [intros w Hw; eapply backward_lt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact Hb2 | exact Hw]
        | intros w Hw; eapply backward_gt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact He2 | exact Hw]].
    + exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
    + apply flt_ieee_eqb_rank in Eeq; try assumption.
      destruct (backward_gt_inexact_sound prec emax b1 e1 e2 x Hprec Hmax Hbx Hxe He2 ltac:(lia)) as [vg [Hvg Hgg]].
      eapply ob_join_sound_r; [exact Hprec | exact Hmax | | | exact Hvg | exact Hgg];
        [intros w Hw; eapply backward_lt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact Hb2 | exact Hw]
        | intros w Hw; eapply backward_gt_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact He2 | exact Hw]].
    + exists (FItv b1 e1 false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
Qed.

Lemma backward_comp_no_nan_inexact_wf : forall prec emax op (v1 v2 v' : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  backward_comp_no_nan (backward_comp_left_true_finite_inexact prec emax op) v1 v2 = Value v' -> wf v'.
Proof.
  intros prec emax op [| b1 e1 n1] [| b2 e2 n2] v' Hprec Hmax H1 H2 Heq;
    unfold backward_comp_no_nan in Heq; try discriminate.
  eapply backward_comp_left_true_finite_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Heq].
Qed.

Lemma backward_comp_with_nan_inexact_wf : forall prec emax op (v1 v2 v' : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  backward_comp_with_nan prec emax (backward_comp_left_true_finite_inexact prec emax op) v1 v2 = Value v' -> wf v'.
Proof.
  intros prec emax op v1 v2 v' Hprec Hmax H1 H2 Heq.
  unfold backward_comp_with_nan in Heq.
  destruct (contains_nan prec emax v2); [inversion Heq; subst; exact H1 |].
  destruct v1 as [| b1 e1 n1]; [inversion Heq; exact I |].
  destruct v2 as [| b2 e2 n2]; [inversion Heq; subst; exact H1 |].
  eapply ob_join_wf; [exact Hprec | exact Hmax | | | exact Heq].
  - intros w Hw. eapply backward_comp_left_true_finite_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Hw].
  - intros w Hw. destruct n1; [inversion Hw; exact I | discriminate].
Qed.

Lemma backward_comp_no_nan_inexact_sound : forall prec emax op (v1 v2 : fval prec emax) x y,
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_rel_eval prec emax op x y = true ->
  exists v1',
    backward_comp_no_nan (backward_comp_left_true_finite_inexact prec emax op) v1 v2 = Value v1' /\
    gamma v1' x.
Proof.
  intros prec emax op [| b1 e1 n1] [| b2 e2 n2] x y Hprec Hmax H1 H2 Hx Hy Hnx Hny Hrel;
    unfold backward_comp_no_nan, gamma in *; try congruence.
  rewrite Hnx in Hx. rewrite Hny in Hy.
  destruct Hx as [Hbx Hxe]. destruct Hy as [Hby Hye].
  eapply backward_comp_left_true_finite_inexact_sound; eassumption.
Qed.

Lemma backward_comp_with_nan_inexact_sound : forall prec emax op (v1 v2 : fval prec emax) x y,
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  (flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
   flt_rel_eval prec emax op x y = true) ->
  exists v1',
    backward_comp_with_nan prec emax (backward_comp_left_true_finite_inexact prec emax op) v1 v2 = Value v1' /\
    gamma v1' x.
Proof.
  intros prec emax op v1 v2 x y Hprec Hmax H1 H2 Hx Hy Hrel.
  unfold backward_comp_with_nan.
  destruct (contains_nan prec emax v2) eqn:Hcn2; [exists v1; split; [reflexivity | exact Hx] |].
  destruct v2 as [| b2 e2 n2]; [discriminate |].
  simpl in Hcn2. subst n2.
  destruct (flt_is_nan prec emax y) eqn:Hny; [unfold gamma in Hy; rewrite Hny in Hy; discriminate |].
  unfold gamma in Hy. rewrite Hny in Hy. destruct Hy as [Hby Hye].
  destruct v1 as [| b1 e1 n1]; [exists FNaN; split; [reflexivity | exact Hx] |].
  destruct (flt_is_nan prec emax x) eqn:Hnx.
  - unfold gamma in Hx. rewrite Hnx in Hx. subst n1.
    eapply ob_join_sound_r; [exact Hprec | exact Hmax | | | reflexivity | exact Hnx].
    + intros w Hw. eapply backward_comp_left_true_finite_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Hw].
    + intros w Hw. inversion Hw. exact I.
  - unfold gamma in Hx. rewrite Hnx in Hx. destruct Hx as [Hbx Hxe].
    destruct (backward_comp_left_true_finite_inexact_sound prec emax op b1 e1 b2 e2 x y
                Hprec Hmax Hbx Hxe Hby Hye (Hrel eq_refl eq_refl)) as [vf [Hvf Hgf]].
    eapply ob_join_sound_l; [exact Hprec | exact Hmax | | | exact Hvf | exact Hgf].
    + intros w Hw. eapply backward_comp_left_true_finite_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Hw].
    + intros w Hw. destruct n1; [inversion Hw; exact I | discriminate].
Qed.

Theorem backward_comp_left_true_inexact_wf : forall prec emax op (v1 v2 v' : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  backward_comp_left_true_inexact prec emax op v1 v2 = Value v' -> wf v'.
Proof.
  intros prec emax op v1 v2 v' Hprec Hmax H1 H2 Heq.
  unfold backward_comp_left_true_inexact in Heq. cbv zeta in Heq.
  destruct op;
    [| | | | | (eapply backward_comp_with_nan_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Heq])];
    (eapply backward_comp_no_nan_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Heq]).
Qed.

Theorem backward_comp_left_false_inexact_wf : forall prec emax op (v1 v2 v' : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  backward_comp_left_false_inexact prec emax op v1 v2 = Value v' -> wf v'.
Proof.
  intros prec emax op v1 v2 v' Hprec Hmax H1 H2 Heq.
  unfold backward_comp_left_false_inexact in Heq. cbv zeta in Heq.
  destruct op;
    [| | | | | (eapply backward_comp_no_nan_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Heq])];
    (eapply backward_comp_with_nan_inexact_wf; [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Heq]).
Qed.

Theorem backward_comp_left_true_inexact_sound : forall prec emax op (v1 v2 : fval prec emax) x y,
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  flt_rel_eval prec emax op x y = true ->
  exists v', backward_comp_left_true_inexact prec emax op v1 v2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax op v1 v2 x y Hprec Hmax H1 H2 Hx Hy Hrel.
  unfold backward_comp_left_true_inexact. cbv zeta.
  destruct op;
    [| | | | | apply backward_comp_with_nan_inexact_sound with (y := y); try assumption; intros _ _; exact Hrel];
    (destruct (flt_is_nan prec emax x) eqn:Hnx;
     [apply flt_is_nan_iff in Hnx; subst x; discriminate |];
     destruct (flt_is_nan prec emax y) eqn:Hny;
     [apply flt_is_nan_iff in Hny; subst y; unfold flt_rel_eval in Hrel; rewrite flt_ieee_compare_nan_r in Hrel; discriminate |];
     apply backward_comp_no_nan_inexact_sound with (y := y); assumption).
Qed.

Theorem backward_comp_left_false_inexact_sound : forall prec emax op (v1 v2 : fval prec emax) x y,
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 y ->
  flt_rel_eval prec emax op x y = false ->
  exists v', backward_comp_left_false_inexact prec emax op v1 v2 = Value v' /\ gamma v' x.
Proof.
  intros prec emax op v1 v2 x y Hprec Hmax H1 H2 Hx Hy Hrel.
  unfold backward_comp_left_false_inexact. cbv zeta.
  assert (Hopp : flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
                 flt_rel_eval prec emax (opposite_rel op) x y = true).
  { intros Hnx Hny. rewrite flt_rel_eval_non_nan_opposite by assumption. rewrite Hrel. reflexivity. }
  destruct op;
    [| | | | | destruct (flt_is_nan prec emax x) eqn:Hnx;
                 [apply flt_is_nan_iff in Hnx; subst x; discriminate |];
               destruct (flt_is_nan prec emax y) eqn:Hny;
                 [apply flt_is_nan_iff in Hny; subst y; unfold flt_rel_eval in Hrel; rewrite flt_ieee_compare_nan_r in Hrel; discriminate |];
               apply backward_comp_no_nan_inexact_sound with (y := y);
                 [exact Hprec | exact Hmax | exact H1 | exact H2 | exact Hx | exact Hy | exact Hnx | exact Hny | exact (Hopp eq_refl eq_refl)]];
    apply backward_comp_with_nan_inexact_sound with (y := y); assumption.
Qed.

(** Inexact [backward_is_finite] / [backward_is_infinite] matching
    [float_interval.ml:451-479] when [top_finite = [-inf, +inf]]. *)

Definition backward_is_finite_inexact (prec emax : Z) (positive : bool) (v : fval prec emax)
  : or_bottom (fval prec emax) :=
  match v with
  | FNaN => if positive then Bottom else Value FNaN
  | FItv b e hn =>
      if positive then
        if flt_eqb prec emax b e && flt_is_inf prec emax b then Bottom
        else Value (FItv b e false)
      else
        match flt_is_inf prec emax b, flt_is_inf prec emax e with
        | true, true => Value v
        | true, false => Value (FItv b b hn)
        | false, true => Value (FItv e e hn)
        | false, false => if hn then Value FNaN else Bottom
        end
  end.

Definition backward_is_infinite_inexact (prec emax : Z) (positive : bool) (v : fval prec emax)
  : or_bottom (fval prec emax) :=
  if positive then
    match v with
    | FNaN => Bottom
    | FItv b e _ =>
        match flt_is_inf prec emax b, flt_is_inf prec emax e with
        | true, true => Value (FItv b e false)
        | true, false => Value (FItv b b false)
        | false, true => Value (FItv e e false)
        | false, false => Bottom
        end
    end
  else Value v.

Theorem backward_is_finite_inexact_wf : forall prec emax positive (v v' : fval prec emax),
  1 < prec -> prec < emax ->
  wf v -> backward_is_finite_inexact prec emax positive v = Value v' -> wf v'.
Proof.
  intros prec emax positive [| b e hn] v' Hprec Hmax Hwf Heq;
    unfold backward_is_finite_inexact in Heq.
  - destruct positive; [discriminate | inversion Heq; exact I].
  - pose proof Hwf as [Hb [He _]].
    destruct positive.
    + destruct (flt_eqb prec emax b e && flt_is_inf prec emax b); [discriminate |].
      inversion Heq; subst; exact Hwf.
    + destruct (flt_is_inf prec emax b), (flt_is_inf prec emax e);
        try (inversion Heq; subst; try exact Hwf; apply flt_le_refl; assumption).
      destruct hn; [inversion Heq; exact I | discriminate].
Qed.

Theorem backward_is_finite_inexact_sound : forall prec emax positive (v : fval prec emax) x,
  1 < prec -> prec < emax ->
  wf v -> gamma v x ->
  flt_is_finite prec emax x = positive ->
  exists v', backward_is_finite_inexact prec emax positive v = Value v' /\ gamma v' x.
Proof.
  intros prec emax positive [| b e hn] x Hprec Hmax Hwf Hx Hfin;
    unfold backward_is_finite_inexact.
  - destruct positive.
    + apply flt_is_nan_iff in Hx. subst x. discriminate.
    + exists FNaN. split; [reflexivity | exact Hx].
  - pose proof Hwf as [Hb [He _]].
    destruct positive.
    + pose proof (proj1 (flt_is_finite_spec prec emax x) Hfin) as [Hnx Hnix].
      unfold gamma in Hx. rewrite Hnx in Hx. destruct Hx as [H1 H2].
      destruct (flt_eqb prec emax b e && flt_is_inf prec emax b) eqn:Einf.
      * apply andb_true_iff in Einf as [Ebe Eib].
        apply flt_eqb_eq in Ebe; try assumption. subst e.
        assert (Hxb : x = b) by (apply flt_le_antisym; assumption).
        subst x. congruence.
      * exists (FItv b e false). split; [reflexivity |]. unfold gamma. rewrite Hnx. split; assumption.
    + destruct (flt_is_nan prec emax x) eqn:Hnx.
      * unfold gamma in Hx. rewrite Hnx in Hx. subst hn.
        destruct (flt_is_inf prec emax b), (flt_is_inf prec emax e);
          eexists; split; try reflexivity; unfold gamma; rewrite Hnx; reflexivity.
      * assert (Hinf : flt_is_inf prec emax x = true).
        { destruct (flt_is_inf prec emax x) eqn:Hi; [reflexivity |].
          assert (Hf : flt_is_finite prec emax x = true) by (apply flt_is_finite_spec; split; assumption).
          congruence. }
        apply flt_is_inf_iff in Hinf.
        destruct Hinf as [-> | ->]; unfold gamma in Hx; cbn [flt_is_nan] in Hx; destruct Hx as [H1 H2].
        -- assert (Hb_eq : b = flt_neg_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption]).
           subst b. cbn [flt_is_inf].
           destruct (flt_is_inf prec emax e).
           ++ exists (FItv (flt_neg_inf prec emax) e hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; assumption.
           ++ exists (FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
        -- assert (He_eq : e = flt_pos_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2]).
           subst e. cbn [flt_is_inf].
           destruct (flt_is_inf prec emax b).
           ++ exists (FItv b (flt_pos_inf prec emax) hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; assumption.
           ++ exists (FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) hn). split; [reflexivity |].
              unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
Qed.

Theorem backward_is_infinite_inexact_wf : forall prec emax positive (v v' : fval prec emax),
  1 < prec -> prec < emax ->
  wf v -> backward_is_infinite_inexact prec emax positive v = Value v' -> wf v'.
Proof.
  intros prec emax positive [| b e hn] v' Hprec Hmax Hwf Heq;
    unfold backward_is_infinite_inexact in Heq; destruct positive.
  - discriminate.
  - inversion Heq; exact I.
  - pose proof Hwf as [Hb [He _]].
    destruct (flt_is_inf prec emax b), (flt_is_inf prec emax e); try discriminate;
      inversion Heq; subst; try exact Hwf; apply flt_le_refl; assumption.
  - inversion Heq; subst; exact Hwf.
Qed.

Theorem backward_is_infinite_inexact_sound : forall prec emax positive (v : fval prec emax) x,
  1 < prec -> prec < emax ->
  wf v -> gamma v x ->
  flt_is_inf prec emax x = positive ->
  exists v', backward_is_infinite_inexact prec emax positive v = Value v' /\ gamma v' x.
Proof.
  intros prec emax positive [| b e hn] x Hprec Hmax Hwf Hx Hinf;
    unfold backward_is_infinite_inexact; destruct positive.
  - apply flt_is_nan_iff in Hx. subst x. discriminate.
  - exists FNaN. split; [reflexivity | exact Hx].
  - pose proof Hwf as [Hb [He _]].
    apply flt_is_inf_iff in Hinf.
    destruct Hinf as [-> | ->]; unfold gamma in Hx; cbn [flt_is_nan] in Hx; destruct Hx as [H1 H2].
    + assert (Hb_eq : b = flt_neg_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption]).
      subst b. cbn [flt_is_inf].
      destruct (flt_is_inf prec emax e).
      * exists (FItv (flt_neg_inf prec emax) e false). split; [reflexivity |].
        unfold gamma. cbn [flt_is_nan]. split; assumption.
      * exists (FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false). split; [reflexivity |].
        unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
    + assert (He_eq : e = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2]).
      subst e. cbn [flt_is_inf].
      destruct (flt_is_inf prec emax b).
      * exists (FItv b (flt_pos_inf prec emax) false). split; [reflexivity |].
        unfold gamma. cbn [flt_is_nan]. split; assumption.
      * exists (FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) false). split; [reflexivity |].
        unfold gamma. cbn [flt_is_nan]. split; apply flt_le_refl; try assumption; reflexivity.
  - exists (FItv b e hn). split; [reflexivity | exact Hx].
Qed.

(** Inexact [backward_add] / [backward_sub] for [Long_Double] and [Real]:
    outward-rounded pre-image ([mode_DN] for lower bound, [mode_UP] for upper bound)
    preserving infinite bounds of [other] (which represent values beyond [DBL_MAX]
    in [Long_Double] / [Real]). Sound for binary64 [mode_NE] as well as real/extended arithmetic. *)

Definition backward_add_one_inexact (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (other result : fval prec emax) : or_bottom (fval prec emax) :=
  if contains_infinity prec emax result ||
     (contains_nan prec emax other && contains_nan prec emax result) then
    Value (top prec emax)
  else
    let reduced_for_nan :=
      if contains_nan prec emax result then
        let t0 := FNaN in
        let t1 :=
          if contains_pos_infinity prec emax other then
            add_neg_infinity prec emax t0
          else t0 in
        let t2 :=
          if contains_neg_infinity prec emax other then
            add_pos_infinity prec emax t1
          else t1 in
        Value t2
      else Bottom
    in
    let reduced_for_finite :=
      match result, backward_is_finite_inexact prec emax true other with
      | FNaN, _ | _, Bottom | _, Value FNaN => Bottom
      | FItv bres eres _, Value (FItv bother eother _) =>
          let bres' := flt_prev_ieee prec emax Hprec Hmax bres in
          let eres' := flt_next_ieee prec emax Hprec Hmax eres in
          let b := flt_sub prec emax Hprec Hmax mode_DN bres' eother in
          let e := flt_sub prec emax Hprec Hmax mode_UP eres' bother in
          inject prec emax false b e
      end
    in
    ob_join prec emax reduced_for_finite reduced_for_nan.

Definition backward_add_inexact (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  match backward_add_one_inexact prec emax Hprec Hmax right result with
  | Bottom => Bottom
  | Value l_pre =>
      match narrow prec emax left l_pre with
      | Bottom => Bottom
      | Value left' =>
          match backward_add_one_inexact prec emax Hprec Hmax left result with
          | Bottom => Bottom
          | Value r_pre =>
              match narrow prec emax right r_pre with
              | Bottom => Bottom
              | Value right' => Value (left', right')
              end
          end
      end
  end.

Definition backward_sub_inexact (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  match backward_add_inexact prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result with
  | Bottom => Bottom
  | Value (left', nright') => Value (left', bwd_neg_fval prec emax nright')
  end.

Lemma backward_add_one_inexact_wf : forall prec emax Hprec Hmax (other result v : fval prec emax),
  backward_add_one_inexact prec emax Hprec Hmax other result = Value v -> wf v.
Proof.
  intros prec emax Hprec Hmax other result v Heq.
  unfold backward_add_one_inexact in Heq.
  destruct (contains_infinity prec emax result ||
            (contains_nan prec emax other && contains_nan prec emax result)).
  - inversion Heq; subst. apply top_wf; assumption.
  - eapply ob_join_wf; [exact Hprec | exact Hmax | | | exact Heq].
    + intros w Hw.
      destruct result as [| bres eres nres]; [discriminate |].
      destruct (backward_is_finite_inexact prec emax true other) as [| [| bother eother nother]];
        try discriminate.
      eapply inject_wf; eassumption.
    + intros w Hw.
      destruct (contains_nan prec emax result); [| discriminate].
      inversion Hw; subst; clear Hw.
      assert (Hwf0 : wf (@FNaN prec emax)) by exact I.
      assert (Hwf1 : wf (if contains_pos_infinity prec emax other
                         then add_neg_infinity prec emax FNaN else FNaN)).
      { destruct (contains_pos_infinity prec emax other);
          [apply add_neg_infinity_wf; assumption | exact Hwf0]. }
      destruct (contains_neg_infinity prec emax other);
        [apply add_pos_infinity_wf; assumption | exact Hwf1].
Qed.

Theorem backward_add_inexact_wf : forall prec emax Hprec Hmax (left right result l' r' : fval prec emax),
  wf left -> wf right ->
  backward_add_inexact prec emax Hprec Hmax left right result = Value (l', r') ->
  wf l' /\ wf r'.
Proof.
  intros prec emax Hprec Hmax left right result l' r' Hwl Hwr Heq.
  unfold backward_add_inexact in Heq.
  destruct (backward_add_one_inexact prec emax Hprec Hmax right result) as [| l_pre] eqn:H1; [discriminate |].
  destruct (narrow prec emax left l_pre) as [| left'] eqn:H2; [discriminate |].
  destruct (backward_add_one_inexact prec emax Hprec Hmax left result) as [| r_pre] eqn:H3; [discriminate |].
  destruct (narrow prec emax right r_pre) as [| right'] eqn:H4; [discriminate |].
  inversion Heq; subst; clear Heq.
  split.
  - eapply narrow_wf; [exact Hprec | exact Hmax | exact Hwl | eapply backward_add_one_inexact_wf; exact H1 | exact H2].
  - eapply narrow_wf; [exact Hprec | exact Hmax | exact Hwr | eapply backward_add_one_inexact_wf; exact H3 | exact H4].
Qed.

Theorem backward_sub_inexact_wf : forall prec emax Hprec Hmax (left right result l' r' : fval prec emax),
  wf left -> wf right ->
  backward_sub_inexact prec emax Hprec Hmax left right result = Value (l', r') ->
  wf l' /\ wf r'.
Proof.
  intros prec emax Hprec Hmax left right result l' r' Hwl Hwr Heq.
  unfold backward_sub_inexact in Heq.
  destruct (backward_add_inexact prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result)
    as [| [la ra]] eqn:Hadd; [discriminate |].
  inversion Heq; subst; clear Heq.
  pose proof (backward_add_inexact_wf prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result l' ra
                Hwl (bwd_neg_fval_wf prec emax right Hprec Hmax Hwr) Hadd) as [Hw1 Hw2].
  split; [exact Hw1 | apply bwd_neg_fval_wf; assumption].
Qed.

Lemma backward_add_one_inexact_sound : forall prec emax Hprec Hmax (other result : fval prec emax) x y,
  wf other -> wf result ->
  gamma other y ->
  gamma result (flt_add prec emax Hprec Hmax mode_NE x y) ->
  exists v', backward_add_one_inexact prec emax Hprec Hmax other result = Value v' /\ gamma v' x.
Proof.
  intros prec emax Hprec Hmax other result x y Hwo Hwr Hy Hz.
  unfold backward_add_one_inexact.
  set (z := flt_add prec emax Hprec Hmax mode_NE x y) in *.
  destruct (contains_infinity prec emax result ||
            (contains_nan prec emax other && contains_nan prec emax result)) eqn:Etop.
  - exists (top prec emax). split; [reflexivity | apply top_sound; assumption].
  - rewrite orb_false_iff, andb_false_iff in Etop.
    destruct Etop as [Hno_inf_res Hnot_both_nan].
    unfold contains_infinity in Hno_inf_res.
    rewrite orb_false_iff in Hno_inf_res.
    destruct Hno_inf_res as [Hno_ninf Hno_pinf].
    assert (Hwf_fin : forall w,
      (match result, backward_is_finite_inexact prec emax true other with
       | FNaN, _ | _, Bottom | _, Value FNaN => Bottom
       | FItv bres eres _, Value (FItv bother eother _) =>
           let bres' := flt_prev_ieee prec emax Hprec Hmax bres in
           let eres' := flt_next_ieee prec emax Hprec Hmax eres in
           let b := flt_sub prec emax Hprec Hmax mode_DN bres' eother in
           let e := flt_sub prec emax Hprec Hmax mode_UP eres' bother in
           inject prec emax false b e
       end) = Value w -> wf w).
    { intros w Hw.
      destruct result as [| bres eres nres]; [discriminate |].
      destruct (backward_is_finite_inexact prec emax true other) as [| [| bother eother nother]]; try discriminate.
      eapply inject_wf; eassumption. }
    assert (Hwf_nan : forall w,
      (if contains_nan prec emax result then
         let t0 := FNaN in
         let t1 := if contains_pos_infinity prec emax other then add_neg_infinity prec emax t0 else t0 in
         let t2 := if contains_neg_infinity prec emax other then add_pos_infinity prec emax t1 else t1 in
         Value t2
       else Bottom) = Value w -> wf w).
    { intros w Hw. destruct (contains_nan prec emax result); [| discriminate].
      inversion Hw; subst; clear Hw.
      assert (Hwf0 : wf (@FNaN prec emax)) by exact I.
      assert (Hwf1 : wf (if contains_pos_infinity prec emax other then add_neg_infinity prec emax FNaN else FNaN)).
      { destruct (contains_pos_infinity prec emax other); [apply add_neg_infinity_wf; assumption | exact Hwf0]. }
      destruct (contains_neg_infinity prec emax other); [apply add_pos_infinity_wf; assumption | exact Hwf1]. }
    assert (Hz_ninf : flt_is_inf prec emax z = false).
    { destruct (flt_is_inf prec emax z) eqn:Hiz; [| reflexivity].
      exfalso. apply flt_is_inf_iff in Hiz. destruct Hiz as [Hz_eq | Hz_eq]; rewrite Hz_eq in Hz.
      - pose proof (proj2 (contains_neg_infinity_sound prec emax result Hprec Hmax Hwr) Hz). congruence.
      - pose proof (proj2 (contains_pos_infinity_sound prec emax result Hprec Hmax Hwr) Hz). congruence. }
    destruct (flt_is_nan prec emax z) eqn:Hz_nan.
    + assert (Hcn_res : contains_nan prec emax result = true).
      { apply contains_nan_sound. apply flt_is_nan_iff in Hz_nan. rewrite <- Hz_nan. exact Hz. }
      assert (Hcn_other : contains_nan prec emax other = false) by (destruct Hnot_both_nan; congruence).
      assert (Hny : flt_is_nan prec emax y = false).
      { destruct (flt_is_nan prec emax y) eqn:E; [| reflexivity].
        apply flt_is_nan_iff in E. subst y.
        pose proof (proj2 (contains_nan_sound prec emax other) Hy). congruence. }
      set (t0 := @FNaN prec emax).
      set (t1 := if contains_pos_infinity prec emax other then add_neg_infinity prec emax t0 else t0).
      set (t2 := if contains_neg_infinity prec emax other then add_pos_infinity prec emax t1 else t1).
      assert (Hr_nan : (if contains_nan prec emax result then Value t2 else Bottom) = Value t2)
        by (rewrite Hcn_res; reflexivity).
      assert (Hwf_t1 : wf t1).
      { unfold t1. destruct (contains_pos_infinity prec emax other); [apply add_neg_infinity_wf; try assumption; exact I | exact I]. }
      assert (Hgx_t2 : gamma t2 x).
      { destruct (flt_is_nan prec emax x) eqn:Hnx.
        - assert (Ht0 : gamma t0 x) by exact Hnx.
          assert (Ht1 : gamma t1 x).
          { unfold t1. destruct (contains_pos_infinity prec emax other);
              [apply add_neg_infinity_sound; [exact Hprec | exact Hmax | exact I | left; exact Ht0] | exact Ht0]. }
          unfold t2. destruct (contains_neg_infinity prec emax other);
            [apply add_pos_infinity_sound; [exact Hprec | exact Hmax | exact Hwf_t1 | left; exact Ht1] | exact Ht1].
        - assert (Hinf_pair : (x = flt_neg_inf prec emax /\ y = flt_pos_inf prec emax) \/
                              (x = flt_pos_inf prec emax /\ y = flt_neg_inf prec emax)).
          { destruct (flt_is_finite prec emax x) eqn:Hfx; destruct (flt_is_finite prec emax y) eqn:Hfy.
            - exfalso. pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_NE x y Hfx Hfy) as Hr.
              unfold is_flocq_rounded in Hr.
              destruct (Rlt_bool _ _).
              + destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf. unfold z in Hz_nan. destruct Hf; congruence.
              + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
                unfold z in Hz_nan. rewrite Hr in Hz_nan. destruct (Rlt_bool _ _); discriminate.
            - destruct x as [| [] | |], y as [| [] | |];
                cbn [z flt_add Bplus flt_is_finite is_finite flt_is_nan] in *; try discriminate.
            - destruct x as [| [] | |], y as [| [] | |];
                cbn [z flt_add Bplus flt_is_finite is_finite flt_is_nan] in *; try discriminate.
            - destruct x as [| [] | |], y as [| [] | |];
                cbn [z flt_add Bplus flt_is_finite is_finite flt_is_nan] in *; try discriminate;
                [left; split; reflexivity | right; split; reflexivity]. }
          destruct Hinf_pair as [[-> ->] | [-> ->]].
          + assert (Hpi : contains_pos_infinity prec emax other = true)
              by (apply (proj2 (contains_pos_infinity_sound prec emax other Hprec Hmax Hwo) Hy)).
            assert (Ht1 : gamma t1 (flt_neg_inf prec emax)).
            { unfold t1. rewrite Hpi. apply add_neg_infinity_sound; [exact Hprec | exact Hmax | exact I | right; reflexivity]. }
            unfold t2. destruct (contains_neg_infinity prec emax other);
              [apply add_pos_infinity_sound; [exact Hprec | exact Hmax | exact Hwf_t1 | left; exact Ht1] | exact Ht1].
          + assert (Hni : contains_neg_infinity prec emax other = true)
              by (apply (proj2 (contains_neg_infinity_sound prec emax other Hprec Hmax Hwo) Hy)).
            unfold t2. rewrite Hni. apply add_pos_infinity_sound; [exact Hprec | exact Hmax | exact Hwf_t1 | right; reflexivity]. }
      eapply ob_join_sound_r; [exact Hprec | exact Hmax | exact Hwf_fin | exact Hwf_nan | exact Hr_nan | exact Hgx_t2].
    + assert (Hfz : flt_is_finite prec emax z = true)
        by (apply flt_is_finite_spec; split; assumption).
      assert (Hfxy : flt_is_finite prec emax x = true /\ flt_is_finite prec emax y = true).
      { destruct x as [sx | [] | |], y as [sy | [] | |];
          cbn [z flt_add Bplus flt_is_finite is_finite] in *; try discriminate; split; reflexivity. }
      destruct Hfxy as [Hfx Hfy].
      destruct result as [| bres eres nres]; [unfold gamma in Hz; congruence |].
      destruct (backward_is_finite_inexact_sound prec emax true other y Hprec Hmax Hwo Hy Hfy)
        as [other_f [Hof Hgy_f]].
      pose proof (backward_is_finite_inexact_wf prec emax true other other_f Hprec Hmax Hwo Hof) as Hwof.
      destruct other_f as [| bother eother nother]; [unfold gamma in Hgy_f; apply flt_is_finite_spec in Hfy; destruct Hfy; congruence |].
      assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
      assert (Hny : flt_is_nan prec emax y = false) by (apply flt_is_finite_spec in Hfy; tauto).
      unfold gamma in Hz, Hgy_f. rewrite Hz_nan in Hz. rewrite Hny in Hgy_f.
      destruct Hz as [Hbrz Hzer], Hgy_f as [Hboy Hyeo].
      pose proof Hwr as [Hnbr [Hner _]].
      pose proof Hwof as [Hnbo [Hneo _]].
      assert (Hfbr : flt_is_finite prec emax bres = true).
      { apply flt_is_finite_spec. split; [exact Hnbr |].
        destruct (flt_is_inf prec emax bres) eqn:E; [| reflexivity].
        apply flt_is_inf_iff in E. destruct E as [Hb_eq | Hb_eq].
        - exfalso. subst bres. cbn [contains_neg_infinity] in Hno_ninf.
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hno_ninf. discriminate.
        - exfalso. subst bres.
          pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hz_nan) Hbrz) as Hzpi.
          rewrite Hzpi in Hfz. discriminate. }
      assert (Hfer : flt_is_finite prec emax eres = true).
      { apply flt_is_finite_spec. split; [exact Hner |].
        destruct (flt_is_inf prec emax eres) eqn:E; [| reflexivity].
        apply flt_is_inf_iff in E. destruct E as [He_eq | He_eq].
        - exfalso. subst eres.
          pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hzer (flt_neg_inf_le prec emax _ Hprec Hmax Hz_nan)) as Hzni.
          rewrite Hzni in Hfz. discriminate.
        - exfalso. subst eres. cbn [contains_pos_infinity] in Hno_pinf.
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hno_pinf. discriminate. }
      assert (Hb_le_x : flt_le (flt_sub prec emax Hprec Hmax mode_DN (flt_prev_ieee prec emax Hprec Hmax bres) eother) x).
      { destruct (flt_is_finite prec emax eother) eqn:Hfeo.
        - eapply flt_le_trans; [exact Hprec | exact Hmax | |
            eapply backward_add_lower_bound; [exact Hfx | exact Hfy | exact Hfz | exact Hfbr | exact Hfeo | reflexivity | exact Hbrz | exact Hyeo]].
          rewrite !flt_sub_eq_add_neg.
          assert (Hn_br' : flt_is_nan prec emax (flt_prev_ieee prec emax Hprec Hmax bres) = false).
          { unfold flt_prev_ieee. destruct (flt_eqb prec emax bres (flt_pos_zero prec emax));
              [apply (proj1 (flt_prev_rank prec emax Hprec Hmax (flt_neg_zero prec emax) eq_refl)) | apply (proj1 (flt_prev_rank prec emax Hprec Hmax bres Hnbr))]. }
          assert (Hn_neo : flt_is_nan prec emax (flt_neg prec emax eother) = false) by (rewrite flt_neg_is_nan; exact Hneo).
          assert (Hnf_neo : flt_is_finite prec emax (flt_neg prec emax eother) = true)
            by (unfold flt_is_finite, flt_neg; rewrite is_finite_Bopp; exact Hfeo).
          apply flt_add_mode_le; [left; reflexivity | apply flt_le_refl; assumption | apply flt_le_refl; assumption | |].
          + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_DN (flt_prev_ieee prec emax Hprec Hmax bres) (flt_neg prec emax eother))) eqn:E; [| reflexivity].
            exfalso.
            destruct (flt_is_finite prec emax (flt_prev_ieee prec emax Hprec Hmax bres)) eqn:Hfbr'.
            * pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_DN _ _ Hfbr' Hnf_neo) as Hr.
              unfold is_flocq_rounded in Hr. destruct (Rlt_bool _ _).
              -- destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf; destruct Hf; congruence.
              -- apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
                 rewrite Hr in E. destruct (overflow_to_inf mode_DN _); [discriminate | destruct (Rlt_bool _ _); discriminate].
            * destruct (flt_prev_ieee prec emax Hprec Hmax bres) as [| [] | |];
                destruct (flt_neg prec emax eother) as [| | |]; cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *; discriminate.
          + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_UP (flt_prev_ieee prec emax Hprec Hmax bres) (flt_neg prec emax eother))) eqn:E; [| reflexivity].
            exfalso.
            destruct (flt_is_finite prec emax (flt_prev_ieee prec emax Hprec Hmax bres)) eqn:Hfbr'.
            * pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_UP _ _ Hfbr' Hnf_neo) as Hr.
              unfold is_flocq_rounded in Hr. destruct (Rlt_bool _ _).
              -- destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf; destruct Hf; congruence.
              -- apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
                 rewrite Hr in E. destruct (overflow_to_inf mode_UP _); [discriminate | destruct (Rlt_bool _ _); discriminate].
            * destruct (flt_prev_ieee prec emax Hprec Hmax bres) as [| [] | |];
                destruct (flt_neg prec emax eother) as [| | |]; cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *; discriminate.
        - assert (Heo_pi : eother = flt_pos_inf prec emax).
          { destruct eother as [| [] | |]; cbn [flt_is_finite is_finite flt_is_nan] in *; try discriminate; try reflexivity.
            exfalso. pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hyeo (flt_neg_inf_le prec emax _ Hprec Hmax Hny)) as Hyi.
            subst y. discriminate. }
          subst eother. rewrite flt_sub_eq_add_neg.
          change (flt_neg prec emax (flt_pos_inf prec emax)) with (flt_neg_inf prec emax).
          assert (Hbr'_npi : flt_prev_ieee prec emax Hprec Hmax bres <> flt_pos_inf prec emax).
          { intro Heq.
            assert (Hle_br : flt_le (flt_prev_ieee prec emax Hprec Hmax bres) bres).
            { unfold flt_prev_ieee. destruct (flt_eqb prec emax bres (flt_pos_zero prec emax)) eqn:Ez.
              - apply flt_eqb_eq in Ez; try assumption. subst bres.
                eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_prev_le; reflexivity |
                  apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption]].
              - apply flt_prev_le; exact Hnbr. }
            rewrite Heq in Hle_br.
            pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hnbr) Hle_br) as Hbpi.
            subst bres. discriminate. }
          assert (Hbr'_nn : flt_is_nan prec emax (flt_prev_ieee prec emax Hprec Hmax bres) = false).
          { unfold flt_prev_ieee. destruct (flt_eqb prec emax bres (flt_pos_zero prec emax));
              [apply (proj1 (flt_prev_rank prec emax Hprec Hmax (flt_neg_zero prec emax) eq_refl)) | apply (proj1 (flt_prev_rank prec emax Hprec Hmax bres Hnbr))]. }
          destruct (flt_prev_ieee prec emax Hprec Hmax bres) as [| [] | |];
            cbn [flt_is_nan flt_add Bplus] in *; try discriminate;
            try (exfalso; apply Hbr'_npi; reflexivity);
            apply flt_neg_inf_le; assumption. }
      assert (Hx_le_e : flt_le x (flt_sub prec emax Hprec Hmax mode_UP (flt_next_ieee prec emax Hprec Hmax eres) bother)).
      { destruct (flt_is_finite prec emax bother) eqn:Hfbo.
        - eapply flt_le_trans; [exact Hprec | exact Hmax |
            eapply backward_add_upper_bound; [exact Hfx | exact Hfy | exact Hfz | exact Hfer | exact Hfbo | reflexivity | exact Hzer | exact Hboy] |].
          rewrite !flt_sub_eq_add_neg.
          assert (Hn_er' : flt_is_nan prec emax (flt_next_ieee prec emax Hprec Hmax eres) = false).
          { unfold flt_next_ieee. destruct (flt_eqb prec emax eres (flt_neg_zero prec emax));
              [apply (proj1 (flt_next_rank prec emax Hprec Hmax (flt_pos_zero prec emax) eq_refl)) | apply (proj1 (flt_next_rank prec emax Hprec Hmax eres Hner))]. }
          assert (Hn_nbo : flt_is_nan prec emax (flt_neg prec emax bother) = false) by (rewrite flt_neg_is_nan; exact Hnbo).
          assert (Hnf_nbo : flt_is_finite prec emax (flt_neg prec emax bother) = true)
            by (unfold flt_is_finite, flt_neg; rewrite is_finite_Bopp; exact Hfbo).
          apply flt_add_mode_le; [right; reflexivity | apply flt_le_refl; assumption | apply flt_le_refl; assumption | |].
          + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_DN (flt_next_ieee prec emax Hprec Hmax eres) (flt_neg prec emax bother))) eqn:E; [| reflexivity].
            exfalso.
            destruct (flt_is_finite prec emax (flt_next_ieee prec emax Hprec Hmax eres)) eqn:Hfer'.
            * pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_DN _ _ Hfer' Hnf_nbo) as Hr.
              unfold is_flocq_rounded in Hr. destruct (Rlt_bool _ _).
              -- destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf; destruct Hf; congruence.
              -- apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
                 rewrite Hr in E. destruct (overflow_to_inf mode_DN _); [discriminate | destruct (Rlt_bool _ _); discriminate].
            * destruct (flt_next_ieee prec emax Hprec Hmax eres) as [| [] | |];
                destruct (flt_neg prec emax bother) as [| | |]; cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *; discriminate.
          + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_UP (flt_next_ieee prec emax Hprec Hmax eres) (flt_neg prec emax bother))) eqn:E; [| reflexivity].
            exfalso.
            destruct (flt_is_finite prec emax (flt_next_ieee prec emax Hprec Hmax eres)) eqn:Hfer'.
            * pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax mode_UP _ _ Hfer' Hnf_nbo) as Hr.
              unfold is_flocq_rounded in Hr. destruct (Rlt_bool _ _).
              -- destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf; destruct Hf; congruence.
              -- apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
                 rewrite Hr in E. destruct (overflow_to_inf mode_UP _); [discriminate | destruct (Rlt_bool _ _); discriminate].
            * destruct (flt_next_ieee prec emax Hprec Hmax eres) as [| [] | |];
                destruct (flt_neg prec emax bother) as [| | |]; cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *; discriminate.
        - assert (Hbo_ni : bother = flt_neg_inf prec emax).
          { destruct bother as [| [] | |]; cbn [flt_is_finite is_finite flt_is_nan] in *; try discriminate; try reflexivity.
            exfalso. pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax _ Hprec Hmax Hny) Hboy) as Hyi.
            subst y. discriminate. }
          subst bother. rewrite flt_sub_eq_add_neg.
          change (flt_neg prec emax (flt_neg_inf prec emax)) with (flt_pos_inf prec emax).
          assert (Her'_nni : flt_next_ieee prec emax Hprec Hmax eres <> flt_neg_inf prec emax).
          { intro Heq.
            assert (Her_le : flt_le eres (flt_next_ieee prec emax Hprec Hmax eres)).
            { unfold flt_next_ieee. destruct (flt_eqb prec emax eres (flt_neg_zero prec emax)) eqn:Ez.
              - apply flt_eqb_eq in Ez; try assumption. subst eres.
                eapply flt_le_trans; [exact Hprec | exact Hmax |
                  apply flt_lt_le_weak; [exact Hprec | exact Hmax | apply flt_neg_zero_lt_pos_zero; assumption] |
                  apply flt_next_ge; reflexivity].
              - apply flt_next_ge; exact Hner. }
            rewrite Heq in Her_le.
            pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Her_le (flt_neg_inf_le prec emax _ Hprec Hmax Hner)) as Heni.
            subst eres. discriminate. }
          assert (Her'_nn : flt_is_nan prec emax (flt_next_ieee prec emax Hprec Hmax eres) = false).
          { unfold flt_next_ieee. destruct (flt_eqb prec emax eres (flt_neg_zero prec emax));
              [apply (proj1 (flt_next_rank prec emax Hprec Hmax (flt_pos_zero prec emax) eq_refl)) | apply (proj1 (flt_next_rank prec emax Hprec Hmax eres Hner))]. }
          destruct (flt_next_ieee prec emax Hprec Hmax eres) as [| [] | |];
            cbn [flt_is_nan flt_add Bplus] in *; try discriminate;
            try (exfalso; apply Her'_nni; reflexivity);
            apply flt_le_pos_inf; assumption. }
      set (b := flt_sub prec emax Hprec Hmax mode_DN (flt_prev_ieee prec emax Hprec Hmax bres) eother) in *.
      set (e := flt_sub prec emax Hprec Hmax mode_UP (flt_next_ieee prec emax Hprec Hmax eres) bother) in *.
      assert (Hbe : flt_le b e) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hb_le_x | exact Hx_le_e]).
      pose proof Hbe as [Hnb [Hne _]].
      assert (Hinj : inject prec emax false b e = Value (FItv b e false)).
      { unfold inject. rewrite Hnb, Hne. simpl.
        rewrite (proj2 (flt_leb_le prec emax b e Hprec Hmax Hnb Hne) Hbe). reflexivity. }
      assert (Hr_fin :
        (match FItv bres eres nres, backward_is_finite_inexact prec emax true other with
         | FNaN, _ | _, Bottom | _, Value FNaN => Bottom
         | FItv bres0 eres0 _, Value (FItv bother0 eother0 _) =>
             inject prec emax false
               (flt_sub prec emax Hprec Hmax mode_DN (flt_prev_ieee prec emax Hprec Hmax bres0) eother0)
               (flt_sub prec emax Hprec Hmax mode_UP (flt_next_ieee prec emax Hprec Hmax eres0) bother0)
         end) = Value (FItv b e false)).
      { rewrite Hof. exact Hinj. }
      eapply ob_join_sound_l; [exact Hprec | exact Hmax | exact Hwf_fin | exact Hwf_nan | exact Hr_fin |].
      unfold gamma. rewrite Hnx. split; assumption.
Qed.

Theorem backward_add_inexact_sound : forall prec emax Hprec Hmax (left right result : fval prec emax) x y,
  wf left -> wf right -> wf result ->
  gamma left x -> gamma right y ->
  gamma result (flt_add prec emax Hprec Hmax mode_NE x y) ->
  exists l' r',
    backward_add_inexact prec emax Hprec Hmax left right result = Value (l', r') /\
    gamma l' x /\ gamma r' y.
Proof.
  intros prec emax Hprec Hmax left right result x y Hwl Hwr Hwres Hgx Hgy Hgz.
  unfold backward_add_inexact.
  destruct (backward_add_one_inexact_sound prec emax Hprec Hmax right result x y Hwr Hwres Hgy Hgz)
    as [l_pre [Hl1 Hgl1]].
  rewrite Hl1.
  pose proof (backward_add_one_inexact_wf prec emax Hprec Hmax right result l_pre Hl1) as Hwlp.
  destruct (narrow_sound prec emax left l_pre Hprec Hmax Hwl Hwlp x Hgx Hgl1) as [left' [Hnl Hgl']].
  rewrite Hnl.
  rewrite flt_add_comm in Hgz.
  destruct (backward_add_one_inexact_sound prec emax Hprec Hmax left result y x Hwl Hwres Hgx Hgz)
    as [r_pre [Hr1 Hgr1]].
  rewrite Hr1.
  pose proof (backward_add_one_inexact_wf prec emax Hprec Hmax left result r_pre Hr1) as Hwrp.
  destruct (narrow_sound prec emax right r_pre Hprec Hmax Hwr Hwrp y Hgy Hgr1) as [right' [Hnr Hgr']].
  rewrite Hnr.
  exists left', right'. repeat split; assumption.
Qed.

Theorem backward_sub_inexact_sound : forall prec emax Hprec Hmax (left right result : fval prec emax) x y,
  wf left -> wf right -> wf result ->
  gamma left x -> gamma right y ->
  gamma result (flt_sub prec emax Hprec Hmax mode_NE x y) ->
  exists l' r',
    backward_sub_inexact prec emax Hprec Hmax left right result = Value (l', r') /\
    gamma l' x /\ gamma r' y.
Proof.
  intros prec emax Hprec Hmax left right result x y Hwl Hwr Hwres Hgx Hgy Hgz.
  rewrite flt_sub_eq_add_neg in Hgz.
  pose proof (bwd_neg_fval_wf prec emax right Hprec Hmax Hwr) as Hwnr.
  pose proof (bwd_neg_fval_sound prec emax right y Hprec Hmax Hgy) as Hgnr.
  destruct (backward_add_inexact_sound prec emax Hprec Hmax left (bwd_neg_fval prec emax right) result
              x (flt_neg prec emax y) Hwl Hwnr Hwres Hgx Hgnr Hgz) as [l' [nr' [Hadd [Hgl Hgnr']]]].
  unfold backward_sub_inexact. rewrite Hadd.
  exists l', (bwd_neg_fval prec emax nr').
  repeat split; try assumption.
  rewrite <- (flt_neg_invol prec emax y).
  apply bwd_neg_fval_sound; assumption.
Qed.
