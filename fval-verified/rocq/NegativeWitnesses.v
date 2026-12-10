From Stdlib Require Import ZArith Reals Lia Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalBackward FvalCast.

Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Purely discrete witness float constants (1.0 and 2.0, axiom-free) *)
(** ========================================================================= *)

Lemma flt_one_bounded : forall prec emax,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax (Z.to_pos (Z.pow 2 (prec - 1))) (1 - prec) = true.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_full_mant, flt_half_mant in *.
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - rewrite Z2Pos.id by lia. lia.
  - right. rewrite Z2Pos.id by lia. lia.
Qed.

Definition flt_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  @B754_finite prec emax false (Z.to_pos (Z.pow 2 (prec - 1))) (1 - prec)
    (flt_one_bounded prec emax Hprec Hmax).

Lemma flt_two_bounded : forall prec emax,
  1 < prec -> prec < emax ->
  SpecFloat.bounded prec emax (Z.to_pos (Z.pow 2 (prec - 1))) (2 - prec) = true.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_full_eq_2_half prec Hprec) as Hfull.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  unfold flt_full_mant, flt_half_mant in *.
  apply bounded_intro; try assumption.
  - unfold flt_emin. lia.
  - rewrite Z2Pos.id by lia. lia.
  - right. rewrite Z2Pos.id by lia. lia.
Qed.

Definition flt_two (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  @B754_finite prec emax false (Z.to_pos (Z.pow 2 (prec - 1))) (2 - prec)
    (flt_two_bounded prec emax Hprec Hmax).

Lemma flt_one_rank : forall prec emax Hprec Hmax,
  flt_rank prec emax (flt_one prec emax Hprec Hmax) =
  1 + (emax - 1) * flt_half_mant prec.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  cbn [flt_one flt_rank].
  unfold mag_rank, flt_emin, flt_half_mant in *.
  rewrite Z2Pos.id by lia. nia.
Qed.

Lemma flt_two_rank : forall prec emax Hprec Hmax,
  flt_rank prec emax (flt_two prec emax Hprec Hmax) =
  1 + emax * flt_half_mant prec.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  cbn [flt_two flt_rank].
  unfold mag_rank, flt_emin, flt_half_mant in *.
  rewrite Z2Pos.id by lia. nia.
Qed.

Lemma flt_one_le_two : forall prec emax Hprec Hmax,
  flt_le (flt_one prec emax Hprec Hmax) (flt_two prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  apply flt_le_rank_iff; try assumption.
  rewrite flt_one_rank, flt_two_rank.
  repeat split; try reflexivity; nia.
Qed.

Lemma flt_min_fin_le_one : forall prec emax Hprec Hmax,
  flt_le (flt_min_fin prec emax Hprec Hmax) (flt_one prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  apply flt_le_rank_iff; try assumption.
  rewrite flt_min_fin_rank, flt_one_rank.
  repeat split; try reflexivity; nia.
Qed.

Lemma flt_next_ieee_one_finite : forall prec emax Hprec Hmax,
  flt_is_finite prec emax (flt_next_ieee prec emax Hprec Hmax (flt_one prec emax Hprec Hmax)) = true.
Proof.
  intros prec emax Hprec Hmax.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  unfold flt_next_ieee.
  destruct (flt_eqb prec emax (flt_one prec emax Hprec Hmax) (flt_neg_zero prec emax)) eqn:Ez.
  - rewrite flt_next_pos_zero. reflexivity.
  - apply flt_finite_bounds with (Hprec := Hprec) (Hmax := Hmax).
    pose proof (flt_next_rank prec emax Hprec Hmax (flt_one prec emax Hprec Hmax) eq_refl) as [Hnn Hnr].
    rewrite !flt_le_rank_iff by assumption.
    rewrite flt_min_fin_rank, flt_max_fin_rank, Hnr, flt_one_rank.
    unfold flt_max_mag, flt_half_mant in *.
    repeat split; try assumption; try reflexivity; nia.
Qed.

(** ========================================================================= *)
(** Part 2: Bug 1 - Frama-C 34.0~beta float_interval.ml:1100-1101             *)
(**   backward_cast ~src:Double ~dst:Single drops -inf and +inf               *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta float_interval.ml:1100-1101,
    parametric in any IEEE-754 compliant Single->Double conversion [conv_s2d]. *)

Definition buggy_backward_cast_d2s_op
  (conv_s2d : flt (prec_of Single) (emax_of Single) -> flt (prec_of Double) (emax_of Double))
  (v : fval (prec_of Single) (emax_of Single))
  : or_bottom (fval (prec_of Double) (emax_of Double)) :=
  match v with
  | FNaN => Value FNaN
  | FItv lo hi hn =>
      let lo' :=
        flt_next (prec_of Double) (emax_of Double)
          (prec_of_gt_1 Double) (prec_of_lt_emax Double)
          (conv_s2d (flt_prev (prec_of Single) (emax_of Single)
                       (prec_of_gt_1 Single) (prec_of_lt_emax Single) lo))
      in
      let hi' :=
        flt_prev (prec_of Double) (emax_of Double)
          (prec_of_gt_1 Double) (prec_of_lt_emax Double)
          (conv_s2d (flt_next (prec_of Single) (emax_of Single)
                       (prec_of_gt_1 Single) (prec_of_lt_emax Single) hi))
      in
      Value (FItv lo' hi' hn)
  end.

Definition buggy_backward_cast_d2s (v : fval (prec_of Single) (emax_of Single))
  : or_bottom (fval (prec_of Double) (emax_of Double)) :=
  buggy_backward_cast_d2s_op
    (flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
              (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE)
    v.

(** Soundness specification for Double -> Single backward cast. *)
Definition backward_cast_d2s_spec
  (conv_d2s : flt (prec_of Double) (emax_of Double) -> flt (prec_of Single) (emax_of Single))
  (fn : fval (prec_of Single) (emax_of Single) ->
        or_bottom (fval (prec_of Double) (emax_of Double))) : Prop :=
  (forall v v', wf v -> fn v = Value v' -> wf v') /\
  (forall v x, wf v -> gamma v (conv_d2s x) ->
     exists v', fn v = Value v' /\ gamma v' x).

(** Refutation 1 (axiom-free: Closed under the global context!):
    Witness: v = [-inf .. 1.0], x = -inf (for ANY IEEE-754 conv preserving -inf). *)
Theorem refute_buggy_backward_cast_d2s :
  forall conv_s2d conv_d2s,
    conv_s2d (flt_neg_inf (prec_of Single) (emax_of Single)) =
      flt_neg_inf (prec_of Double) (emax_of Double) ->
    conv_d2s (flt_neg_inf (prec_of Double) (emax_of Double)) =
      flt_neg_inf (prec_of Single) (emax_of Single) ->
    ~ backward_cast_d2s_spec conv_d2s (buggy_backward_cast_d2s_op conv_s2d).
Proof.
  intros conv_s2d conv_d2s Hs2d Hd2s [_ Hsound].
  set (one_s := flt_one (prec_of Single) (emax_of Single)
                  (prec_of_gt_1 Single) (prec_of_lt_emax Single)).
  set (b := FItv (flt_neg_inf (prec_of Single) (emax_of Single)) one_s false).
  set (x := flt_neg_inf (prec_of Double) (emax_of Double)).
  assert (Hwf_b : wf b).
  { apply flt_neg_inf_le; [apply prec_of_gt_1 | apply prec_of_lt_emax | reflexivity]. }
  assert (Hgb : gamma b (conv_d2s x)).
  { unfold x. rewrite Hd2s. unfold b, gamma. cbn [flt_is_nan].
    split; [apply flt_le_refl | apply flt_neg_inf_le];
      try apply prec_of_gt_1; try apply prec_of_lt_emax; reflexivity. }
  destruct (Hsound b x Hwf_b Hgb) as [v' [Hv' Hgx]].
  unfold buggy_backward_cast_d2s_op, b in Hv'. cbv zeta in Hv'.
  rewrite flt_prev_neg_inf, Hs2d, flt_next_neg_inf in Hv'.
  inversion Hv'; subst v'; clear Hv'.
  unfold gamma, x in Hgx. cbn [flt_is_nan] in Hgx.
  destruct Hgx as [Hle _].
  apply (proj1 (flt_le_rank_iff (prec_of Double) (emax_of Double) _ _
                  (prec_of_gt_1 Double) (prec_of_lt_emax Double))) in Hle.
  rewrite flt_min_fin_rank in Hle.
  destruct Hle as [_ [_ Hle]].
  change (flt_rank (prec_of Double) (emax_of Double) (flt_neg_inf (prec_of Double) (emax_of Double)))
    with (- (flt_max_mag 53 1024 + 1)) in Hle.
  lia.
Qed.

(** Symmetric +inf refutation (axiom-free: Closed under the global context!):
    Witness: v = [1.0 .. +inf], x = +inf. *)
Theorem refute_buggy_backward_cast_d2s_pos_inf :
  forall conv_s2d conv_d2s,
    conv_s2d (flt_pos_inf (prec_of Single) (emax_of Single)) =
      flt_pos_inf (prec_of Double) (emax_of Double) ->
    conv_d2s (flt_pos_inf (prec_of Double) (emax_of Double)) =
      flt_pos_inf (prec_of Single) (emax_of Single) ->
    ~ backward_cast_d2s_spec conv_d2s (buggy_backward_cast_d2s_op conv_s2d).
Proof.
  intros conv_s2d conv_d2s Hs2d Hd2s [_ Hsound].
  set (one_s := flt_one (prec_of Single) (emax_of Single)
                  (prec_of_gt_1 Single) (prec_of_lt_emax Single)).
  set (b := FItv one_s (flt_pos_inf (prec_of Single) (emax_of Single)) false).
  set (x := flt_pos_inf (prec_of Double) (emax_of Double)).
  assert (Hwf_b : wf b).
  { apply flt_le_pos_inf; [apply prec_of_gt_1 | apply prec_of_lt_emax | reflexivity]. }
  assert (Hgb : gamma b (conv_d2s x)).
  { unfold x. rewrite Hd2s. unfold b, gamma. cbn [flt_is_nan].
    split; [apply flt_le_pos_inf | apply flt_le_refl];
      try apply prec_of_gt_1; try apply prec_of_lt_emax; reflexivity. }
  destruct (Hsound b x Hwf_b Hgb) as [v' [Hv' Hgx]].
  unfold buggy_backward_cast_d2s_op, b in Hv'. cbv zeta in Hv'.
  rewrite flt_next_pos_inf, Hs2d, flt_prev_pos_inf in Hv'.
  inversion Hv'; subst v'; clear Hv'.
  unfold gamma, x in Hgx. cbn [flt_is_nan] in Hgx.
  destruct Hgx as [_ Hle].
  apply (proj1 (flt_le_rank_iff (prec_of Double) (emax_of Double) _ _
                  (prec_of_gt_1 Double) (prec_of_lt_emax Double))) in Hle.
  rewrite flt_max_fin_rank in Hle.
  destruct Hle as [_ [_ Hle]].
  change (flt_rank (prec_of Double) (emax_of Double) (flt_pos_inf (prec_of Double) (emax_of Double)))
    with (flt_max_mag 53 1024 + 2) in Hle.
  lia.
Qed.

(** Direct instantiation on Flocq's flt_conv. *)
Theorem refute_buggy_backward_cast_d2s_flocq :
  ~ backward_cast_d2s_spec
      (flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
                (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE)
      buggy_backward_cast_d2s.
Proof.
  apply refute_buggy_backward_cast_d2s; reflexivity.
Qed.

(** Our fixed backward_cast_d2s satisfies the exact same specification. *)
Theorem fixed_backward_cast_d2s_satisfies_spec :
  backward_cast_d2s_spec
    (flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
              (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE)
    backward_cast_d2s.
Proof.
  split; [exact backward_cast_d2s_wf | exact backward_cast_d2s_sound].
Qed.

(** ========================================================================= *)
(** Part 3: Bug 2 - Frama-C 34.0~beta float_interval.ml:798-805               *)
(**   backward_add computes (-inf) - (-inf) = NaN and violates wf / crashes   *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta float_interval.ml:774-812,
    parametric in any IEEE-754 compliant directed-rounding [sub_up]/[sub_dn]. *)

Definition buggy_backward_add_one_op (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (sub_up sub_dn : flt prec emax -> flt prec emax -> flt prec emax)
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
      match result, other with
      | FNaN, _ | _, FNaN => Bottom
      | FItv bres eres _, FItv bother eother _ =>
          let bres' := flt_prev_ieee prec emax Hprec Hmax bres in
          let eres' := flt_next_ieee prec emax Hprec Hmax eres in
          let b := sub_up bres' eother in
          let e := sub_dn eres' bother in
          if flt_leb prec emax b e then Value (FItv b e false) else Bottom
      end
    in
    ob_join prec emax reduced_for_finite reduced_for_nan.

Definition buggy_backward_add_op (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (sub_up sub_dn : flt prec emax -> flt prec emax -> flt prec emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  match buggy_backward_add_one_op prec emax Hprec Hmax sub_up sub_dn right result with
  | Bottom => Bottom
  | Value l' =>
      match buggy_backward_add_one_op prec emax Hprec Hmax sub_up sub_dn left result with
      | Bottom => Bottom
      | Value r' => Value (l', r')
      end
  end.

Definition buggy_backward_add (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  buggy_backward_add_op prec emax Hprec Hmax
    (flt_sub prec emax Hprec Hmax mode_UP)
    (flt_sub prec emax Hprec Hmax mode_DN)
    left right result.

(** Well-formedness preservation specification for backward binary ops. *)
Definition backward_bin_wf_spec (prec emax : Z)
  (fn : fval prec emax -> fval prec emax -> fval prec emax ->
        or_bottom (fval prec emax * fval prec emax)) : Prop :=
  forall left right result l' r',
    wf left -> wf right -> wf result ->
    fn left right result = Value (l', r') ->
    wf l' /\ wf r'.

(** Full specification (wf + soundness) for backward addition. *)
Definition backward_add_spec (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fn : fval prec emax -> fval prec emax -> fval prec emax ->
        or_bottom (fval prec emax * fval prec emax)) : Prop :=
  backward_bin_wf_spec prec emax fn /\
  (forall left right result x y,
     wf left -> wf right -> wf result ->
     gamma left x -> gamma right y ->
     gamma result (flt_add prec emax Hprec Hmax mode_NE x y) ->
     exists l' r', fn left right result = Value (l', r') /\ gamma l' x /\ gamma r' y).

(** Helper: on the exact witness (left = {-inf}, right = [1..2], result = [-MAX_FIN..1]),
    buggy_backward_add_one produces an ill-formed interval [NaN .. +inf]. *)
Lemma buggy_backward_add_one_witness_ill_formed :
  forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) sub_up sub_dn,
    sub_up (flt_neg_inf prec emax) (flt_neg_inf prec emax) = flt_nan prec emax ->
    (forall a, flt_is_finite prec emax a = true ->
       sub_dn a (flt_neg_inf prec emax) = flt_pos_inf prec emax) ->
    let left := FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false in
    let result := FItv (flt_min_fin prec emax Hprec Hmax) (flt_one prec emax Hprec Hmax) false in
    buggy_backward_add_one_op prec emax Hprec Hmax sub_up sub_dn left result =
    Value (FItv (flt_nan prec emax) (flt_pos_inf prec emax) false).
Proof.
  intros prec emax Hprec Hmax sub_up sub_dn Hnini Hfin_ni left result.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  assert (Hres_ninf : contains_infinity prec emax result = false).
  { unfold contains_infinity, contains_neg_infinity, contains_pos_infinity, result.
    assert (H1 : flt_eqb prec emax (flt_min_fin prec emax Hprec Hmax) (flt_neg_inf prec emax) = false).
    { destruct (flt_eqb prec emax (flt_min_fin prec emax Hprec Hmax) (flt_neg_inf prec emax)) eqn:E; [| reflexivity].
      apply flt_eqb_eq in E; try assumption.
      pose proof (f_equal (flt_rank prec emax) E) as Hr.
      rewrite flt_min_fin_rank in Hr. cbn [flt_neg_inf flt_inf flt_rank] in Hr. lia. }
    assert (H2 : flt_eqb prec emax (flt_one prec emax Hprec Hmax) (flt_pos_inf prec emax) = false).
    { destruct (flt_eqb prec emax (flt_one prec emax Hprec Hmax) (flt_pos_inf prec emax)) eqn:E; [| reflexivity].
      apply flt_eqb_eq in E; try assumption.
      pose proof (f_equal (flt_rank prec emax) E) as Hr.
      rewrite flt_one_rank in Hr. cbn [flt_pos_inf flt_inf flt_rank] in Hr.
      unfold flt_max_mag, flt_half_mant in *. nia. }
    rewrite H1, H2. reflexivity. }
  unfold buggy_backward_add_one_op.
  rewrite Hres_ninf. cbn [contains_nan andb orb result left].
  rewrite flt_prev_ieee_min_fin.
  rewrite Hnini.
  rewrite Hfin_ni by apply flt_next_ieee_one_finite.
  cbn [flt_leb flt_total_compare flt_nan flt_pos_inf flt_inf ob_join].
  reflexivity.
Qed.

Lemma buggy_backward_add_one_witness_other_ok :
  forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) sub_up sub_dn,
    (forall a, flt_is_finite prec emax a = true ->
       sub_up (flt_neg_inf prec emax) a = flt_neg_inf prec emax) ->
    (forall a b, flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
       flt_is_nan prec emax (sub_dn a b) = false) ->
    let right := FItv (flt_one prec emax Hprec Hmax) (flt_two prec emax Hprec Hmax) false in
    let result := FItv (flt_min_fin prec emax Hprec Hmax) (flt_one prec emax Hprec Hmax) false in
    exists v', buggy_backward_add_one_op prec emax Hprec Hmax sub_up sub_dn right result = Value v'.
Proof.
  intros prec emax Hprec Hmax sub_up sub_dn Hni_fin Hfin_nn right result.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax) as Hmg.
  pose proof (flt_half_mant_ge_2 prec Hprec) as Hhalf.
  assert (Hres_ninf : contains_infinity prec emax result = false).
  { unfold contains_infinity, contains_neg_infinity, contains_pos_infinity, result.
    assert (H1 : flt_eqb prec emax (flt_min_fin prec emax Hprec Hmax) (flt_neg_inf prec emax) = false).
    { destruct (flt_eqb prec emax (flt_min_fin prec emax Hprec Hmax) (flt_neg_inf prec emax)) eqn:E; [| reflexivity].
      apply flt_eqb_eq in E; try assumption.
      pose proof (f_equal (flt_rank prec emax) E) as Hr.
      rewrite flt_min_fin_rank in Hr. cbn [flt_neg_inf flt_inf flt_rank] in Hr. lia. }
    assert (H2 : flt_eqb prec emax (flt_one prec emax Hprec Hmax) (flt_pos_inf prec emax) = false).
    { destruct (flt_eqb prec emax (flt_one prec emax Hprec Hmax) (flt_pos_inf prec emax)) eqn:E; [| reflexivity].
      apply flt_eqb_eq in E; try assumption.
      pose proof (f_equal (flt_rank prec emax) E) as Hr.
      rewrite flt_one_rank in Hr. cbn [flt_pos_inf flt_inf flt_rank] in Hr.
      unfold flt_max_mag, flt_half_mant in *. nia. }
    rewrite H1, H2. reflexivity. }
  unfold buggy_backward_add_one_op.
  rewrite Hres_ninf. cbn [contains_nan andb orb result right].
  rewrite flt_prev_ieee_min_fin.
  rewrite Hni_fin by reflexivity.
  assert (Hnn_e : flt_is_nan prec emax
    (sub_dn (flt_next_ieee prec emax Hprec Hmax (flt_one prec emax Hprec Hmax))
            (flt_one prec emax Hprec Hmax)) = false).
  { apply Hfin_nn; [apply flt_next_ieee_one_finite | reflexivity]. }
  assert (Hleb : flt_leb prec emax (flt_neg_inf prec emax)
    (sub_dn (flt_next_ieee prec emax Hprec Hmax (flt_one prec emax Hprec Hmax))
            (flt_one prec emax Hprec Hmax)) = true).
  { apply flt_leb_le; [exact Hprec | exact Hmax | reflexivity | exact Hnn_e |].
    apply flt_neg_inf_le; assumption. }
  rewrite Hleb. eexists; reflexivity.
Qed.

(** Refutation 2 (axiom-free: Closed under the global context!):
    Witness: left = {-inf}, right = [1.0 .. 2.0], result = [-MAX_FIN .. 1.0]. *)
Theorem refute_buggy_backward_add :
  forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) sub_up sub_dn,
    sub_up (flt_neg_inf prec emax) (flt_neg_inf prec emax) = flt_nan prec emax ->
    (forall a, flt_is_finite prec emax a = true ->
       sub_up (flt_neg_inf prec emax) a = flt_neg_inf prec emax) ->
    (forall a, flt_is_finite prec emax a = true ->
       sub_dn a (flt_neg_inf prec emax) = flt_pos_inf prec emax) ->
    (forall a b, flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
       flt_is_nan prec emax (sub_dn a b) = false) ->
    ~ backward_bin_wf_spec prec emax (buggy_backward_add_op prec emax Hprec Hmax sub_up sub_dn).
Proof.
  intros prec emax Hprec Hmax sub_up sub_dn Hnini Hni_fin Hfin_ni Hfin_nn Hwf_spec.
  set (left := FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false).
  set (right := FItv (flt_one prec emax Hprec Hmax) (flt_two prec emax Hprec Hmax) false).
  set (result := FItv (flt_min_fin prec emax Hprec Hmax) (flt_one prec emax Hprec Hmax) false).
  assert (Hwl : wf left) by (apply flt_le_refl; try assumption; reflexivity).
  assert (Hwr : wf right) by apply flt_one_le_two.
  assert (Hwres : wf result) by apply flt_min_fin_le_one.
  destruct (buggy_backward_add_one_witness_other_ok prec emax Hprec Hmax sub_up sub_dn
              Hni_fin Hfin_nn) as [l' Hl'].
  pose proof (buggy_backward_add_one_witness_ill_formed prec emax Hprec Hmax sub_up sub_dn
                Hnini Hfin_ni) as Hr'.
  assert (Hcall : buggy_backward_add_op prec emax Hprec Hmax sub_up sub_dn left right result =
                  Value (l', FItv (flt_nan prec emax) (flt_pos_inf prec emax) false)).
  { unfold buggy_backward_add_op, left, right, result. rewrite Hl', Hr'. reflexivity. }
  destruct (Hwf_spec left right result l' (FItv (flt_nan prec emax) (flt_pos_inf prec emax) false)
              Hwl Hwr Hwres Hcall) as [_ [Hnan_false _]].
  discriminate.
Qed.

(** Direct instantiation on Flocq's flt_sub. *)
Lemma flt_sub_fin_not_nan : forall prec emax Hprec Hmax m (a b : flt prec emax),
  flt_is_finite prec emax a = true ->
  flt_is_finite prec emax b = true ->
  flt_is_nan prec emax (flt_sub prec emax Hprec Hmax m a b) = false.
Proof.
  intros prec emax Hprec Hmax m a b Hfa Hfb.
  rewrite flt_sub_eq_add_neg.
  assert (Hfnb : flt_is_finite prec emax (flt_neg prec emax b) = true)
    by (unfold flt_is_finite, flt_neg; rewrite is_finite_Bopp; exact Hfb).
  pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m a (flt_neg prec emax b) Hfa Hfnb) as Hr.
  cbv zeta in Hr. unfold is_flocq_rounded in Hr.
  destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp prec emax) (round_mode m)
               (B2R a + B2R (flt_neg prec emax b))))
             (bpow radix2 emax)).
  - destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf; tauto.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
    rewrite Hr. destruct (overflow_to_inf m _); [reflexivity | destruct (Rlt_bool _ _); reflexivity].
Qed.

Theorem refute_buggy_backward_add_flocq : forall prec emax Hprec Hmax,
  ~ backward_add_spec prec emax Hprec Hmax (buggy_backward_add prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax [Hwf _].
  eapply refute_buggy_backward_add; [| | | | exact Hwf].
  - reflexivity.
  - intros a Hfa. destruct a; cbn [flt_is_finite is_finite] in Hfa; try discriminate; reflexivity.
  - intros a Hfa. destruct a; cbn [flt_is_finite is_finite] in Hfa; try discriminate; reflexivity.
  - intros a b Hfa Hfb. apply flt_sub_fin_not_nan; assumption.
Qed.

(** Our fixed backward_add satisfies the full specification. *)
Theorem fixed_backward_add_satisfies_spec : forall prec emax Hprec Hmax,
  backward_add_spec prec emax Hprec Hmax (backward_add prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax. split.
  - intros left right result l' r' Hwl Hwr _ Heq.
    eapply backward_add_wf; [exact Hwl | exact Hwr | exact Heq].
  - intros left right result x y Hwl Hwr Hwres Hgx Hgy Hgz.
    apply backward_add_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 4: Bug 3 - Frama-C 34.0~beta float_interval.ml:814-817               *)
(**   backward_sub negates right={+inf} to {-inf} and triggers the same crash *)
(** ========================================================================= *)

Definition buggy_backward_sub_op (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (sub_up sub_dn : flt prec emax -> flt prec emax -> flt prec emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  match buggy_backward_add_op prec emax Hprec Hmax sub_up sub_dn
          left (bwd_neg_fval prec emax right) result with
  | Bottom => Bottom
  | Value (l', nr') => Value (l', bwd_neg_fval prec emax nr')
  end.

Definition buggy_backward_sub (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (left right result : fval prec emax) : or_bottom (fval prec emax * fval prec emax) :=
  buggy_backward_sub_op prec emax Hprec Hmax
    (flt_sub prec emax Hprec Hmax mode_UP)
    (flt_sub prec emax Hprec Hmax mode_DN)
    left right result.

Definition backward_sub_spec (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fn : fval prec emax -> fval prec emax -> fval prec emax ->
        or_bottom (fval prec emax * fval prec emax)) : Prop :=
  backward_bin_wf_spec prec emax fn /\
  (forall left right result x y,
     wf left -> wf right -> wf result ->
     gamma left x -> gamma right y ->
     gamma result (flt_sub prec emax Hprec Hmax mode_NE x y) ->
     exists l' r', fn left right result = Value (l', r') /\ gamma l' x /\ gamma r' y).

(** Refutation 3 (axiom-free: Closed under the global context!):
    Witness: left = [1.0 .. 2.0], right = {+inf}, result = [-MAX_FIN .. 1.0]. *)
Theorem refute_buggy_backward_sub :
  forall prec emax (Hprec : 1 < prec) (Hmax : prec < emax) sub_up sub_dn,
    sub_up (flt_neg_inf prec emax) (flt_neg_inf prec emax) = flt_nan prec emax ->
    (forall a, flt_is_finite prec emax a = true ->
       sub_up (flt_neg_inf prec emax) a = flt_neg_inf prec emax) ->
    (forall a, flt_is_finite prec emax a = true ->
       sub_dn a (flt_neg_inf prec emax) = flt_pos_inf prec emax) ->
    (forall a b, flt_is_finite prec emax a = true -> flt_is_finite prec emax b = true ->
       flt_is_nan prec emax (sub_dn a b) = false) ->
    ~ backward_bin_wf_spec prec emax (buggy_backward_sub_op prec emax Hprec Hmax sub_up sub_dn).
Proof.
  intros prec emax Hprec Hmax sub_up sub_dn Hnini Hni_fin Hfin_ni Hfin_nn Hwf_spec.
  set (left := FItv (flt_one prec emax Hprec Hmax) (flt_two prec emax Hprec Hmax) false).
  set (right := FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) false).
  set (result := FItv (flt_min_fin prec emax Hprec Hmax) (flt_one prec emax Hprec Hmax) false).
  assert (Hwl : wf left) by apply flt_one_le_two.
  assert (Hwr : wf right) by (apply flt_le_refl; try assumption; reflexivity).
  assert (Hwres : wf result) by apply flt_min_fin_le_one.
  assert (Hneg_r : bwd_neg_fval prec emax right =
                   FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false) by reflexivity.
  pose proof (buggy_backward_add_one_witness_ill_formed prec emax Hprec Hmax sub_up sub_dn
                Hnini Hfin_ni) as Hl'.
  destruct (buggy_backward_add_one_witness_other_ok prec emax Hprec Hmax sub_up sub_dn
              Hni_fin Hfin_nn) as [nr' Hnr'].
  assert (Hcall : buggy_backward_sub_op prec emax Hprec Hmax sub_up sub_dn left right result =
                  Value (FItv (flt_nan prec emax) (flt_pos_inf prec emax) false,
                         bwd_neg_fval prec emax nr')).
  { unfold buggy_backward_sub_op, buggy_backward_add_op.
    rewrite Hneg_r. unfold left, result. rewrite Hl', Hnr'. reflexivity. }
  destruct (Hwf_spec left right result
              (FItv (flt_nan prec emax) (flt_pos_inf prec emax) false)
              (bwd_neg_fval prec emax nr')
              Hwl Hwr Hwres Hcall) as [[Hnan_false _] _].
  discriminate.
Qed.

(** Direct instantiation on Flocq's flt_sub. *)
Theorem refute_buggy_backward_sub_flocq : forall prec emax Hprec Hmax,
  ~ backward_sub_spec prec emax Hprec Hmax (buggy_backward_sub prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax [Hwf _].
  eapply refute_buggy_backward_sub; [| | | | exact Hwf].
  - reflexivity.
  - intros a Hfa. destruct a; cbn [flt_is_finite is_finite] in Hfa; try discriminate; reflexivity.
  - intros a Hfa. destruct a; cbn [flt_is_finite is_finite] in Hfa; try discriminate; reflexivity.
  - intros a b Hfa Hfb. apply flt_sub_fin_not_nan; assumption.
Qed.

(** Our fixed backward_sub satisfies the full specification. *)
Theorem fixed_backward_sub_satisfies_spec : forall prec emax Hprec Hmax,
  backward_sub_spec prec emax Hprec Hmax (backward_sub prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax. split.
  - intros left right result l' r' Hwl Hwr _ Heq.
    eapply backward_sub_wf; [exact Hwl | exact Hwr | exact Heq].
  - intros left right result x y Hwl Hwr Hwres Hgx Hgy Hgz.
    apply backward_sub_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 5: Bug 4 - Frama-C fc_float.ml:54-56                                 *)
(**   Fc_float.of_integer rounds Z -> binary64 -> binary32 (double rounding), *)
(**   making Float_interval.cast_int_to_float Single unsound on int64 values! *)
(**   Concrete witness: z = 9007200865353727 = 2^53 + 3 * 2^29 - 1.           *)
(**   Exact single-rounded (float)z = (2^23 + 1) * 2^30 = 9007200328482816.   *)
(**   Double-rounded (float)(double)z = (2^23 + 2) * 2^30 = 9007201402224640. *)
(** ========================================================================= *)

Definition z_double_round_witness : Z := 9007200865353727.

Definition buggy_of_integer_single (z : Z) : flt (prec_of Single) (emax_of Single) :=
  flt_conv (prec_of Double) (emax_of Double)
    (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
    (flt_of_Z (prec_of Double) (emax_of Double)
       (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE z).

Definition buggy_cast_int_to_float_single (lo_opt hi_opt : option Z)
  : fval (prec_of Single) (emax_of Single) :=
  let lo :=
    match lo_opt with
    | None => flt_neg_inf (prec_of Single) (emax_of Single)
    | Some z => buggy_of_integer_single z
    end in
  let hi :=
    match hi_opt with
    | None => flt_pos_inf (prec_of Single) (emax_of Single)
    | Some z => buggy_of_integer_single z
    end in
  FItv lo hi false.

Definition cast_int_to_float_single_spec
  (fn : option Z -> option Z -> fval (prec_of Single) (emax_of Single)) : Prop :=
  (forall lo_opt hi_opt,
     (match lo_opt, hi_opt with
      | Some lo, Some hi => lo <= hi
      | _, _ => Logic.True
      end) ->
     wf (fn lo_opt hi_opt)) /\
  (forall lo_opt hi_opt (z : Z),
     (match lo_opt with None => Logic.True | Some lo => lo <= z end) ->
     (match hi_opt with None => Logic.True | Some hi => z <= hi end) ->
     gamma (fn lo_opt hi_opt)
           (flt_of_Z (prec_of Single) (emax_of Single)
              (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE z)).

Lemma double_round_witness_ranks :
  flt_is_nan (prec_of Single) (emax_of Single)
    (flt_of_Z (prec_of Single) (emax_of Single)
       (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE z_double_round_witness) = false /\
  flt_is_nan (prec_of Single) (emax_of Single)
    (buggy_of_integer_single z_double_round_witness) = false /\
  flt_rank (prec_of Single) (emax_of Single)
    (flt_of_Z (prec_of Single) (emax_of Single)
       (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE z_double_round_witness) <
  flt_rank (prec_of Single) (emax_of Single)
    (buggy_of_integer_single z_double_round_witness).
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(** Refutation 4 (100% purely computational / axiom-free: Closed under the global context!):
    Witness: lo = hi = z = 9007200865353727 (fits in C99 int64_t). *)
Theorem refute_buggy_double_round_int_to_single :
  ~ cast_int_to_float_single_spec buggy_cast_int_to_float_single.
Proof.
  intros [_ Hsound].
  specialize (Hsound (Some z_double_round_witness) (Some z_double_round_witness)
                     z_double_round_witness (Z.le_refl _) (Z.le_refl _)).
  unfold buggy_cast_int_to_float_single, gamma in Hsound.
  destruct double_round_witness_ranks as [Hn_ex [Hn_bg Hlt]].
  rewrite Hn_ex in Hsound.
  destruct Hsound as [Hle _].
  apply (proj1 (flt_le_rank_iff (prec_of Single) (emax_of Single) _ _
                  (prec_of_gt_1 Single) (prec_of_lt_emax Single))) in Hle.
  destruct Hle as [_ [_ Hrk]].
  lia.
Qed.

(** Our verified [cast_int_to_float Single] satisfies the exact single-rounding specification. *)
Theorem fixed_cast_int_to_float_single_exact :
  cast_int_to_float_single_spec
    (cast_int_to_float (prec_of Single) (emax_of Single)
       (prec_of_gt_1 Single) (prec_of_lt_emax Single)).
Proof.
  split.
  - intros lo_opt hi_opt Hle. apply cast_int_to_float_wf. exact Hle.
  - intros lo_opt hi_opt z Hlo Hhi. apply cast_int_to_float_sound; assumption.
Qed.
