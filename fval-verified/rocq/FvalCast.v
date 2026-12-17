From Stdlib Require Import ZArith Reals Lra Lia Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice.

Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Forward floating-point casts                                      *)
(** ========================================================================= *)

Definition forward_cast_gen (p1 e1 p2 e2 : Z) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p1 e1) : fval p2 e2 :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn =>
      FItv (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE lo)
           (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE hi)
           hn
  end.

Definition forward_cast_s2d (v : fval (prec_of Single) (emax_of Single))
  : fval (prec_of Double) (emax_of Double) :=
  forward_cast_gen (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) v.

Definition forward_cast_d2s (v : fval (prec_of Double) (emax_of Double))
  : fval (prec_of Single) (emax_of Single) :=
  forward_cast_gen (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) v.

Definition forward_cast_id {p e : Z} (v : fval p e) : fval p e := v.

Theorem forward_cast_gen_wf : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p1 e1),
  wf v -> wf (forward_cast_gen p1 e1 p2 e2 Hprec2 Hmax2 v).
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 [| lo hi hn] Hwf; [exact I |].
  apply flt_conv_mono; assumption.
Qed.

Theorem forward_cast_gen_sound : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p1 e1) (x : flt p1 e1),
  gamma v x ->
  gamma (forward_cast_gen p1 e1 p2 e2 Hprec2 Hmax2 v)
        (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE x).
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 [| lo hi hn] x Hx;
    unfold forward_cast_gen, gamma in *;
    rewrite flt_conv_is_nan.
  - exact Hx.
  - destruct (flt_is_nan p1 e1 x) eqn:Hnx; [exact Hx |].
    destruct Hx as [H1 H2]. split; apply flt_conv_mono; assumption.
Qed.

Theorem forward_cast_s2d_wf : forall v,
  wf v -> wf (forward_cast_s2d v).
Proof.
  intros v Hwf.
  apply forward_cast_gen_wf; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf].
Qed.

Theorem forward_cast_s2d_sound : forall v x,
  gamma v x ->
  gamma (forward_cast_s2d v)
        (flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
                  (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE x).
Proof.
  intros v x Hx.
  apply forward_cast_gen_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hx].
Qed.

Theorem forward_cast_d2s_wf : forall v,
  wf v -> wf (forward_cast_d2s v).
Proof.
  intros v Hwf.
  apply forward_cast_gen_wf; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf].
Qed.

Theorem forward_cast_d2s_sound : forall v x,
  gamma v x ->
  gamma (forward_cast_d2s v)
        (flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
                  (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE x).
Proof.
  intros v x Hx.
  apply forward_cast_gen_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hx].
Qed.

Theorem forward_cast_id_wf : forall p e (v : fval p e),
  wf v -> wf (forward_cast_id v).
Proof. intros p e v H. exact H. Qed.

Theorem forward_cast_id_sound : forall p e (v : fval p e) x,
  gamma v x -> gamma (forward_cast_id v) x.
Proof. intros p e v x H. exact H. Qed.

(** ========================================================================= *)
(** Part 2: Exact widening & round-trip properties for floating-point casts   *)
(** ========================================================================= *)

Lemma generic_format_widen : forall p1 e1 p2 e2 (x : flt p1 e1),
  1 < p1 -> p1 < e1 -> p1 <= p2 -> e1 <= e2 ->
  generic_format radix2 (SpecFloat.fexp p2 e2) (B2R x).
Proof.
  intros p1 e1 p2 e2 x Hprec1 Hmax1 Hp12 He12.
  eapply generic_inclusion_mag; [| apply generic_format_B2R].
  intros _. unfold SpecFloat.fexp, FLT.FLT_exp, SpecFloat.emin. lia.
Qed.

Lemma flt_conv_widen_exact : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  m (x : flt p1 e1),
  p1 <= p2 -> e1 <= e2 ->
  flt_is_finite p1 e1 x = true ->
  flt_is_finite p2 e2 (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x) = true /\
  B2R (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x) = B2R x /\
  flt_sign p2 e2 (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x) = flt_sign p1 e1 x.
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 m x Hp12 He12 Hfx.
  pose proof (flt_conv_is_flocq_rounded p1 e1 p2 e2 Hprec2 Hmax2 m x Hfx) as Hc.
  unfold is_flocq_rounded in Hc.
  assert (Hgf : generic_format radix2 (SpecFloat.fexp p2 e2) (B2R x))
    by (apply generic_format_widen with (p1 := p1) (e1 := e1); assumption).
  rewrite round_generic in Hc by (try apply valid_rnd_round_mode; exact Hgf).
  assert (Hbd : (Rabs (B2R x) < bpow radix2 e2)%R).
  { eapply Rlt_le_trans; [apply abs_B2R_lt_emax | apply bpow_le; exact He12]. }
  rewrite Rlt_bool_true in Hc by exact Hbd.
  destruct Hc as [Hr [Hf Hs]].
  repeat split; try assumption.
  destruct (Req_dec (B2R x) 0%R) as [Hz | Hnz].
  - apply Hs. exact Hz.
  - destruct (Rtotal_order (B2R x) 0%R) as [Hneg | [Heq | Hpos]]; [| contradiction |].
    + rewrite (B2R_sign_neg p1 e1 x Hfx Hneg).
      apply B2R_sign_neg; [exact Hf | lra].
    + rewrite (B2R_sign_pos p1 e1 x Hfx Hpos).
      apply B2R_sign_pos; [exact Hf | lra].
Qed.

Lemma flt_conv_roundtrip : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  m1 m2 (x : flt p1 e1),
  p1 <= p2 -> e1 <= e2 ->
  flt_conv p2 e2 p1 e1 Hprec1 Hmax1 m2
    (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m1 x) = x.
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 m1 m2 x Hp12 He12.
  destruct (flt_is_finite p1 e1 x) eqn:Hfx.
  - pose proof (flt_conv_widen_exact p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 m1 x Hp12 He12 Hfx)
      as [Hfy [Hry Hsy]].
    set (y := flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m1 x) in *.
    pose proof (flt_conv_is_flocq_rounded p2 e2 p1 e1 Hprec1 Hmax1 m2 y Hfy) as Hz.
    unfold is_flocq_rounded in Hz.
    rewrite Hry, Hsy in Hz.
    assert (Hgf : generic_format radix2 (SpecFloat.fexp p1 e1) (B2R x)) by apply generic_format_B2R.
    rewrite round_generic in Hz by (try apply valid_rnd_round_mode; exact Hgf).
    rewrite Rlt_bool_true in Hz by apply abs_B2R_lt_emax.
    destruct Hz as [Hrz [Hfz Hsz]].
    set (z := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 m2 y) in *.
    apply flt_le_antisym; try assumption;
      (apply B2R_le_flt_le; try assumption; try lra;
       intros H0 Hsign; rewrite ?Hrz in H0; specialize (Hsz H0); congruence).
  - destruct x as [| s | |]; cbn [flt_is_finite is_finite] in Hfx; try discriminate; reflexivity.
Qed.

Lemma flt_conv_widen_strict_mono : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  m (x y : flt p1 e1),
  p1 <= p2 -> e1 <= e2 ->
  flt_lt x y ->
  flt_lt (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x)
         (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m y).
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 m x y Hp12 He12 Hlt.
  assert (Hle : flt_le (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x)
                       (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m y)).
  { apply flt_conv_mono; [exact Hprec1 | exact Hmax1 |].
    apply flt_lt_le_weak; assumption. }
  apply flt_le_rank_iff in Hle; try assumption.
  destruct Hle as [Hnx [Hny Hrk]].
  apply flt_lt_rank_iff; try assumption.
  repeat split; try assumption.
  destruct (Z.eq_dec (flt_rank p2 e2 (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m x))
                     (flt_rank p2 e2 (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 m y))) as [Heq | Hneq];
    [| lia].
  exfalso.
  apply flt_rank_inj in Heq; try assumption.
  pose proof (f_equal (flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_NE) Heq) as Hrt.
  rewrite !flt_conv_roundtrip in Hrt by assumption.
  subst y.
  apply flt_lt_rank_iff in Hlt; try assumption. lia.
Qed.

(** ========================================================================= *)
(** Part 3: Backward casts (narrowing s2d and widening d2s fixing Bug 1!)     *)
(** ========================================================================= *)

Definition backward_cast_narrow_gen (p1 e1 p2 e2 : Z) (Hprec1 : 1 < p1) (Hmax1 : p1 < e1)
  (v : fval p2 e2) : or_bottom (fval p1 e1) :=
  match v with
  | FNaN => Value FNaN
  | FItv lo hi hn =>
      let lo' := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_UP lo in
      let hi' := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_DN hi in
      if flt_leb p1 e1 lo' hi' then Value (FItv lo' hi' hn)
      else if hn then Value FNaN
      else Bottom
  end.

Definition backward_cast_s2d (v : fval (prec_of Double) (emax_of Double))
  : or_bottom (fval (prec_of Single) (emax_of Single)) :=
  backward_cast_narrow_gen (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single) v.

(** Fixed backward_cast for widening pre-image (Double -> Single):
    preserves [-inf] when [lo = -inf] and [+inf] when [hi = +inf], fixing
    Frama-C 34.0~beta float_interval.ml:1100-1101 (Bug 1). *)

Definition backward_cast_widen_gen (p1 e1 p2 e2 : Z)
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p1 e1) : or_bottom (fval p2 e2) :=
  match v with
  | FNaN => Value FNaN
  | FItv lo hi hn =>
      let lo' :=
        if flt_eqb p1 e1 lo (flt_neg_inf p1 e1) then flt_neg_inf p2 e2
        else flt_next p2 e2 Hprec2 Hmax2
               (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE
                  (flt_prev p1 e1 Hprec1 Hmax1 lo))
      in
      let hi' :=
        if flt_eqb p1 e1 hi (flt_pos_inf p1 e1) then flt_pos_inf p2 e2
        else flt_prev p2 e2 Hprec2 Hmax2
               (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE
                  (flt_next p1 e1 Hprec1 Hmax1 hi))
      in
      Value (FItv lo' hi' hn)
  end.

Definition backward_cast_d2s (v : fval (prec_of Single) (emax_of Single))
  : or_bottom (fval (prec_of Double) (emax_of Double)) :=
  backward_cast_widen_gen (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
    (prec_of_gt_1 Single) (prec_of_lt_emax Single)
    (prec_of_gt_1 Double) (prec_of_lt_emax Double) v.

Definition backward_cast_id {p e : Z} (v : fval p e) : or_bottom (fval p e) :=
  Value v.

Theorem backward_cast_narrow_gen_wf : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1)
  (v : fval p2 e2) (v' : fval p1 e1),
  wf v ->
  backward_cast_narrow_gen p1 e1 p2 e2 Hprec1 Hmax1 v = Value v' ->
  wf v'.
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 [| lo hi hn] v' Hwf Heq;
    unfold backward_cast_narrow_gen in Heq.
  - inversion Heq; exact I.
  - pose proof Hwf as [Hlo [Hhi _]].
    set (lo' := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_UP lo) in *.
    set (hi' := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_DN hi) in *.
    destruct (flt_leb p1 e1 lo' hi') eqn:Hle.
    + inversion Heq; subst; clear Heq.
      apply flt_leb_le; try assumption; unfold lo', hi'; rewrite flt_conv_is_nan; assumption.
    + destruct hn; [inversion Heq; exact I | discriminate].
Qed.

Theorem backward_cast_s2d_wf : forall v v',
  wf v -> backward_cast_s2d v = Value v' -> wf v'.
Proof.
  intros v v' Hwf Heq.
  eapply backward_cast_narrow_gen_wf; eassumption.
Qed.

Theorem backward_cast_narrow_gen_sound : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p2 e2) (x : flt p1 e1),
  p1 <= p2 -> e1 <= e2 ->
  wf v ->
  gamma v (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE x) ->
  exists v', backward_cast_narrow_gen p1 e1 p2 e2 Hprec1 Hmax1 v = Value v' /\ gamma v' x.
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 [| lo hi hn] x Hp12 He12 Hwf Hy;
    unfold backward_cast_narrow_gen.
  - unfold gamma in Hy. rewrite flt_conv_is_nan in Hy.
    exists FNaN. split; [reflexivity | exact Hy].
  - pose proof Hwf as [Hnlo [Hnhi _]].
    set (lo' := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_UP lo).
    set (hi' := flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_DN hi).
    assert (Hnlo' : flt_is_nan p1 e1 lo' = false) by (unfold lo'; rewrite flt_conv_is_nan; exact Hnlo).
    assert (Hnhi' : flt_is_nan p1 e1 hi' = false) by (unfold hi'; rewrite flt_conv_is_nan; exact Hnhi).
    destruct (flt_is_nan p1 e1 x) eqn:Hnx.
    + unfold gamma in Hy. rewrite flt_conv_is_nan, Hnx in Hy. subst hn.
      destruct (flt_leb p1 e1 lo' hi').
      * exists (FItv lo' hi' true). split; [reflexivity | unfold gamma; rewrite Hnx; reflexivity].
      * exists FNaN. split; [reflexivity | exact Hnx].
    + unfold gamma in Hy. rewrite flt_conv_is_nan, Hnx in Hy.
      destruct Hy as [Hlo_y Hy_hi].
      assert (Hlo'_x : flt_le lo' x).
      { destruct (flt_is_finite p1 e1 x) eqn:Hfx.
        - pose proof (flt_conv_widen_exact p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 mode_NE x Hp12 He12 Hfx)
            as [Hfy [Hry Hsy]].
          destruct (flt_is_finite p2 e2 lo) eqn:Hflo.
          + pose proof (flt_le_B2R p2 e2 lo _ Hprec2 Hmax2 Hflo Hfy Hlo_y) as HleR.
            rewrite Hry in HleR.
            pose proof (flt_conv_is_flocq_rounded p2 e2 p1 e1 Hprec1 Hmax1 mode_UP lo Hflo) as Hc.
            fold lo' in Hc. unfold is_flocq_rounded in Hc.
            pose proof (valid_exp_fexp p1 e1 Hprec1 Hmax1) as Hve.
            pose proof (valid_rnd_round_mode mode_UP) as Hvr.
            assert (Hgf_x : generic_format radix2 (SpecFloat.fexp p1 e1) (B2R x)) by apply generic_format_B2R.
            assert (Hrnd_le : (round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP) (B2R lo) <= B2R x)%R).
            { rewrite <- (round_generic radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP) (B2R x) Hgf_x).
              apply round_le; assumption. }
            destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP) (B2R lo)))
                                    (bpow radix2 e1)) as [Hbd | Hbd].
            * destruct Hc as [Hlo'_eq [Hflo' Hslo']].
              apply B2R_le_flt_le; [exact Hprec1 | exact Hmax1 | exact Hflo' | exact Hfx | lra |].
              intros Hlo'0 Hslo'_f.
              destruct (Rle_lt_or_eq_dec _ _ (ltac:(lra) : (0 <= B2R x)%R)) as [Hxpos | Hx0].
              -- apply B2R_sign_pos; assumption.
              -- assert (Hrnd0 : round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP) (B2R lo) = 0%R) by lra.
                 rewrite Hslo' in Hslo'_f by exact Hrnd0.
                 rewrite <- Hsy.
                 apply flt_sign_ge_pos_zero; [exact Hprec2 | exact Hmax2 | rewrite flt_conv_is_nan; exact Hnx |].
                 eapply flt_le_trans; [exact Hprec2 | exact Hmax2 | | exact Hlo_y].
                 apply flt_sign_ge_pos_zero; assumption.
            * apply binary_overflow_eq with (Hprec := Hprec1) (Hmax := Hmax1) in Hc.
              destruct (Rlt_bool_spec (B2R lo) 0) as [Hneg | Hpos].
              -- rewrite Hc. cbn [overflow_to_inf].
                 apply flt_finite_bounds with (Hprec := Hprec1) (Hmax := Hmax1) in Hfx; tauto.
              -- exfalso.
                 pose proof (abs_B2R_lt_emax p1 e1 x) as Hx_bd.
                 assert (Hrnd_nn : (0 <= round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP) (B2R lo))%R).
                 { rewrite <- (round_0 radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP)).
                   apply round_le; assumption. }
                 unfold Rabs in Hbd, Hx_bd.
                 destruct (Rcase_abs (round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_UP) (B2R lo)));
                 destruct (Rcase_abs (B2R x)); lra.
          + destruct lo as [| [] | |]; cbn [flt_is_finite is_finite flt_is_nan] in Hflo, Hnlo; try discriminate.
            * unfold lo'. change (flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_UP (B754_infinity true)) with (flt_neg_inf p1 e1).
              apply flt_neg_inf_le; assumption.
            * exfalso.
              pose proof (flt_le_antisym p2 e2 _ _ Hprec2 Hmax2
                            (flt_le_pos_inf p2 e2 _ Hprec2 Hmax2 ltac:(rewrite flt_conv_is_nan; exact Hnx)) Hlo_y) as Heq.
              rewrite Heq in Hfy. discriminate.
        - destruct x as [| [] | |]; cbn [flt_is_finite is_finite flt_is_nan] in Hfx, Hnx; try discriminate.
          + assert (Hlo_ni : lo = flt_neg_inf p2 e2).
            { apply flt_le_antisym; [exact Hprec2 | exact Hmax2 | exact Hlo_y | apply flt_neg_inf_le; assumption]. }
            subst lo. unfold lo'. apply flt_le_refl; try assumption; reflexivity.
          + change (B754_infinity false) with (flt_pos_inf p1 e1).
            apply flt_le_pos_inf; assumption. }
      assert (Hx_hi' : flt_le x hi').
      { destruct (flt_is_finite p1 e1 x) eqn:Hfx.
        - pose proof (flt_conv_widen_exact p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 mode_NE x Hp12 He12 Hfx)
            as [Hfy [Hry Hsy]].
          destruct (flt_is_finite p2 e2 hi) eqn:Hfhi.
          + pose proof (flt_le_B2R p2 e2 _ hi Hprec2 Hmax2 Hfy Hfhi Hy_hi) as HleR.
            rewrite Hry in HleR.
            pose proof (flt_conv_is_flocq_rounded p2 e2 p1 e1 Hprec1 Hmax1 mode_DN hi Hfhi) as Hc.
            fold hi' in Hc. unfold is_flocq_rounded in Hc.
            pose proof (valid_exp_fexp p1 e1 Hprec1 Hmax1) as Hve.
            pose proof (valid_rnd_round_mode mode_DN) as Hvr.
            assert (Hgf_x : generic_format radix2 (SpecFloat.fexp p1 e1) (B2R x)) by apply generic_format_B2R.
            assert (Hx_le_rnd : (B2R x <= round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN) (B2R hi))%R).
            { rewrite <- (round_generic radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN) (B2R x) Hgf_x).
              apply round_le; assumption. }
            destruct (Rlt_bool_spec (Rabs (round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN) (B2R hi)))
                                    (bpow radix2 e1)) as [Hbd | Hbd].
            * destruct Hc as [Hhi'_eq [Hfhi' Hshi']].
              apply B2R_le_flt_le; [exact Hprec1 | exact Hmax1 | exact Hfx | exact Hfhi' | lra |].
              intros Hx0 Hsx_f.
              destruct (Rle_lt_or_eq_dec _ _ (ltac:(lra) : (0 <= B2R hi')%R)) as [Hhipos | Hhi0].
              -- apply B2R_sign_pos; assumption.
              -- assert (Hrnd0 : round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN) (B2R hi) = 0%R) by lra.
                 rewrite Hshi' by exact Hrnd0.
                 apply flt_sign_ge_pos_zero; try assumption.
                 eapply flt_le_trans; [exact Hprec2 | exact Hmax2 | | exact Hy_hi].
                 apply flt_sign_ge_pos_zero; [exact Hprec2 | exact Hmax2 | rewrite flt_conv_is_nan; exact Hnx |].
                 rewrite Hsy. exact Hsx_f.
            * apply binary_overflow_eq with (Hprec := Hprec1) (Hmax := Hmax1) in Hc.
              destruct (Rlt_bool_spec (B2R hi) 0) as [Hneg | Hpos].
              -- exfalso.
                 pose proof (abs_B2R_lt_emax p1 e1 x) as Hx_bd.
                 assert (Hrnd_np : (round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN) (B2R hi) <= 0)%R).
                 { rewrite <- (round_0 radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN)).
                   apply round_le; [exact Hve | exact Hvr | lra]. }
                 unfold Rabs in Hbd, Hx_bd.
                 destruct (Rcase_abs (round radix2 (SpecFloat.fexp p1 e1) (round_mode mode_DN) (B2R hi)));
                 destruct (Rcase_abs (B2R x)); lra.
              -- rewrite Hc. cbn [overflow_to_inf].
                 apply flt_finite_bounds with (Hprec := Hprec1) (Hmax := Hmax1) in Hfx; tauto.
          + destruct hi as [| [] | |]; cbn [flt_is_finite is_finite flt_is_nan] in Hfhi, Hnhi; try discriminate.
            * exfalso.
              pose proof (flt_le_antisym p2 e2 _ _ Hprec2 Hmax2
                            Hy_hi (flt_neg_inf_le p2 e2 _ Hprec2 Hmax2 ltac:(rewrite flt_conv_is_nan; exact Hnx))) as Heq.
              rewrite Heq in Hfy. discriminate.
            * unfold hi'. change (flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_DN (B754_infinity false)) with (flt_pos_inf p1 e1).
              apply flt_le_pos_inf; assumption.
        - destruct x as [| [] | |]; cbn [flt_is_finite is_finite flt_is_nan] in Hfx, Hnx; try discriminate.
          + change (B754_infinity true) with (flt_neg_inf p1 e1).
            apply flt_neg_inf_le; assumption.
          + assert (Hhi_pi : hi = flt_pos_inf p2 e2).
            { apply flt_le_antisym; [exact Hprec2 | exact Hmax2 | apply flt_le_pos_inf; assumption | exact Hy_hi]. }
            subst hi. unfold hi'. apply flt_le_refl; try assumption; reflexivity. }
      assert (Hlo'_hi' : flt_le lo' hi') by (eapply flt_le_trans; eassumption).
      rewrite (proj2 (flt_leb_le p1 e1 lo' hi' Hprec1 Hmax1 Hnlo' Hnhi') Hlo'_hi').
      exists (FItv lo' hi' hn). split; [reflexivity | unfold gamma; rewrite Hnx; split; assumption].
Qed.

Theorem backward_cast_s2d_sound : forall v x,
  wf v ->
  gamma v (flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
                    (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE x) ->
  exists v', backward_cast_s2d v = Value v' /\ gamma v' x.
Proof.
  intros v x Hwf Hy.
  apply backward_cast_narrow_gen_sound with
    (Hprec2 := prec_of_gt_1 Double) (Hmax2 := prec_of_lt_emax Double);
    try assumption; unfold prec_of, emax_of; lia.
Qed.

Theorem backward_cast_widen_gen_wf : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p1 e1) (v' : fval p2 e2),
  p1 <= p2 -> e1 <= e2 ->
  wf v ->
  backward_cast_widen_gen p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 v = Value v' ->
  wf v'.
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 [| lo hi hn] v' Hp12 He12 Hwf Heq;
    unfold backward_cast_widen_gen in Heq;
    inversion Heq; subst; clear Heq; [exact I |].
  pose proof Hwf as [Hnlo [Hnhi _]].
  set (lo' := if flt_eqb p1 e1 lo (flt_neg_inf p1 e1) then flt_neg_inf p2 e2
              else flt_next p2 e2 Hprec2 Hmax2
                     (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE
                        (flt_prev p1 e1 Hprec1 Hmax1 lo))).
  set (hi' := if flt_eqb p1 e1 hi (flt_pos_inf p1 e1) then flt_pos_inf p2 e2
              else flt_prev p2 e2 Hprec2 Hmax2
                     (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE
                        (flt_next p1 e1 Hprec1 Hmax1 hi))).
  assert (Hnlo' : flt_is_nan p2 e2 lo' = false).
  { unfold lo'. destruct (flt_eqb p1 e1 lo (flt_neg_inf p1 e1)); [reflexivity |].
    refine (proj1 (flt_next_rank p2 e2 Hprec2 Hmax2 _ _)).
    rewrite flt_conv_is_nan.
    apply (proj1 (flt_prev_rank p1 e1 Hprec1 Hmax1 lo Hnlo)). }
  assert (Hnhi' : flt_is_nan p2 e2 hi' = false).
  { unfold hi'. destruct (flt_eqb p1 e1 hi (flt_pos_inf p1 e1)); [reflexivity |].
    refine (proj1 (flt_prev_rank p2 e2 Hprec2 Hmax2 _ _)).
    rewrite flt_conv_is_nan.
    apply (proj1 (flt_next_rank p1 e1 Hprec1 Hmax1 hi Hnhi)). }
  unfold wf. fold lo' hi'.
  unfold lo', hi'.
  destruct (flt_eqb p1 e1 lo (flt_neg_inf p1 e1)) eqn:Elo.
  - apply flt_neg_inf_le; try assumption.
  - destruct (flt_eqb p1 e1 hi (flt_pos_inf p1 e1)) eqn:Ehi.
    + apply flt_le_pos_inf; try assumption.
    + assert (Hlo_ni : lo <> flt_neg_inf p1 e1).
      { intro Hc. subst lo. rewrite (proj2 (flt_eqb_eq p1 e1 _ _ Hprec1 Hmax1) eq_refl) in Elo. discriminate. }
      assert (Hhi_pi : hi <> flt_pos_inf p1 e1).
      { intro Hc. subst hi. rewrite (proj2 (flt_eqb_eq p1 e1 _ _ Hprec1 Hmax1) eq_refl) in Ehi. discriminate. }
      pose proof (flt_prev_lt p1 e1 Hprec1 Hmax1 lo Hnlo Hlo_ni) as Hp_lt.
      pose proof (flt_next_gt p1 e1 Hprec1 Hmax1 hi Hnhi Hhi_pi) as Hn_gt.
      pose proof (flt_conv_widen_strict_mono p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 mode_NE _ _ Hp12 He12 Hp_lt) as Hcd1.
      pose proof (flt_conv_widen_strict_mono p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 mode_NE _ _ Hp12 He12 Hn_gt) as Hcd2.
      pose proof (flt_next_adjacent p2 e2 Hprec2 Hmax2 _ _ Hcd1) as H1.
      pose proof (flt_conv_mono p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 mode_NE lo hi Hwf) as H2.
      pose proof (flt_prev_adjacent p2 e2 Hprec2 Hmax2 _ _ Hcd2) as H3.
      eapply flt_le_trans; [exact Hprec2 | exact Hmax2 | exact H1 |].
      eapply flt_le_trans; [exact Hprec2 | exact Hmax2 | exact H2 | exact H3].
Qed.

Theorem backward_cast_d2s_wf : forall v v',
  wf v -> backward_cast_d2s v = Value v' -> wf v'.
Proof.
  intros v v' Hwf Heq.
  eapply backward_cast_widen_gen_wf; try eassumption; unfold prec_of, emax_of; lia.
Qed.

Theorem backward_cast_widen_gen_sound : forall p1 e1 p2 e2
  (Hprec1 : 1 < p1) (Hmax1 : p1 < e1) (Hprec2 : 1 < p2) (Hmax2 : p2 < e2)
  (v : fval p1 e1) (x : flt p2 e2),
  p1 <= p2 -> e1 <= e2 ->
  wf v ->
  gamma v (flt_conv p2 e2 p1 e1 Hprec1 Hmax1 mode_NE x) ->
  exists v', backward_cast_widen_gen p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 v = Value v' /\ gamma v' x.
Proof.
  intros p1 e1 p2 e2 Hprec1 Hmax1 Hprec2 Hmax2 [| lo hi hn] x Hp12 He12 Hwf Hy;
    unfold backward_cast_widen_gen.
  - unfold gamma in Hy. rewrite flt_conv_is_nan in Hy.
    exists FNaN. split; [reflexivity | exact Hy].
  - pose proof Hwf as [Hnlo [Hnhi _]].
    set (lo' := if flt_eqb p1 e1 lo (flt_neg_inf p1 e1) then flt_neg_inf p2 e2
                else flt_next p2 e2 Hprec2 Hmax2
                       (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE
                          (flt_prev p1 e1 Hprec1 Hmax1 lo))).
    set (hi' := if flt_eqb p1 e1 hi (flt_pos_inf p1 e1) then flt_pos_inf p2 e2
                else flt_prev p2 e2 Hprec2 Hmax2
                       (flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE
                          (flt_next p1 e1 Hprec1 Hmax1 hi))).
    exists (FItv lo' hi' hn). split; [reflexivity |].
    unfold gamma in *. rewrite flt_conv_is_nan in Hy.
    destruct (flt_is_nan p2 e2 x) eqn:Hnx; [exact Hy |].
    destruct Hy as [Hlo_y Hy_hi].
    split.
    + unfold lo'. destruct (flt_eqb p1 e1 lo (flt_neg_inf p1 e1)) eqn:Elo.
      * apply flt_neg_inf_le; assumption.
      * assert (Hlo_ni : lo <> flt_neg_inf p1 e1).
        { intro Hc. subst lo. rewrite (proj2 (flt_eqb_eq p1 e1 _ _ Hprec1 Hmax1) eq_refl) in Elo. discriminate. }
        pose proof (flt_prev_lt p1 e1 Hprec1 Hmax1 lo Hnlo Hlo_ni) as Hp_lt.
        set (p := flt_prev p1 e1 Hprec1 Hmax1 lo) in *.
        set (pd := flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE p).
        assert (Hnpd : flt_is_nan p2 e2 pd = false).
        { unfold pd. rewrite flt_conv_is_nan. destruct Hp_lt as [Hnp _]; exact Hnp. }
        apply flt_next_adjacent; try assumption.
        apply flt_lt_rank_iff; try assumption. repeat split; try assumption.
        destruct (Z_lt_ge_dec (flt_rank p2 e2 pd) (flt_rank p2 e2 x)) as [Hlt | Hge]; [exact Hlt |].
        exfalso.
        assert (Hx_le_pd : flt_le x pd).
        { apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia. }
        pose proof (flt_conv_mono p2 e2 p1 e1 Hprec2 Hmax2 Hprec1 Hmax1 mode_NE x pd Hx_le_pd) as Hcm.
        unfold pd in Hcm. rewrite flt_conv_roundtrip in Hcm by assumption.
        pose proof (flt_le_trans p1 e1 _ _ _ Hprec1 Hmax1 Hlo_y Hcm) as Hlop.
        apply flt_le_rank_iff in Hlop; try assumption.
        apply flt_lt_rank_iff in Hp_lt; try assumption. lia.
    + unfold hi'. destruct (flt_eqb p1 e1 hi (flt_pos_inf p1 e1)) eqn:Ehi.
      * apply flt_le_pos_inf; assumption.
      * assert (Hhi_pi : hi <> flt_pos_inf p1 e1).
        { intro Hc. subst hi. rewrite (proj2 (flt_eqb_eq p1 e1 _ _ Hprec1 Hmax1) eq_refl) in Ehi. discriminate. }
        pose proof (flt_next_gt p1 e1 Hprec1 Hmax1 hi Hnhi Hhi_pi) as Hn_gt.
        set (n := flt_next p1 e1 Hprec1 Hmax1 hi) in *.
        set (nd := flt_conv p1 e1 p2 e2 Hprec2 Hmax2 mode_NE n).
        assert (Hnnd : flt_is_nan p2 e2 nd = false).
        { unfold nd. rewrite flt_conv_is_nan. destruct Hn_gt as [_ [Hnn _]]; exact Hnn. }
        apply flt_prev_adjacent; try assumption.
        apply flt_lt_rank_iff; try assumption. repeat split; try assumption.
        destruct (Z_lt_ge_dec (flt_rank p2 e2 x) (flt_rank p2 e2 nd)) as [Hlt | Hge]; [exact Hlt |].
        exfalso.
        assert (Hnd_le_x : flt_le nd x).
        { apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia. }
        pose proof (flt_conv_mono p2 e2 p1 e1 Hprec2 Hmax2 Hprec1 Hmax1 mode_NE nd x Hnd_le_x) as Hcm.
        unfold nd in Hcm. rewrite flt_conv_roundtrip in Hcm by assumption.
        pose proof (flt_le_trans p1 e1 _ _ _ Hprec1 Hmax1 Hcm Hy_hi) as Hnhi_le.
        apply flt_le_rank_iff in Hnhi_le; try assumption.
        apply flt_lt_rank_iff in Hn_gt; try assumption. lia.
Qed.

Theorem backward_cast_d2s_sound : forall v x,
  wf v ->
  gamma v (flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
                    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE x) ->
  exists v', backward_cast_d2s v = Value v' /\ gamma v' x.
Proof.
  intros v x Hwf Hy.
  apply backward_cast_widen_gen_sound; try assumption; unfold prec_of, emax_of; lia.
Qed.

Theorem backward_cast_id_wf : forall p e (v v' : fval p e),
  wf v -> backward_cast_id v = Value v' -> wf v'.
Proof. intros p e v v' Hwf Heq. inversion Heq; subst; exact Hwf. Qed.

Theorem backward_cast_id_sound : forall p e (v : fval p e) x,
  gamma v x -> exists v', backward_cast_id v = Value v' /\ gamma v' x.
Proof. intros p e v x Hx. exists v. split; [reflexivity | exact Hx]. Qed.

(** Inexact-source backward casts for [Long_Double] / [Real]:
    - [backward_cast_inexact_s]: [(Long_Double | Real) -> Single]
      omits the final binary64 [next]/[prev] tightening (matching
      [Fc_float.next_float Long_Double = id], [float_interval.ml:1099-1110]).
    - [backward_cast_inexact_d]: [(Long_Double | Real) -> Double]
      widens by one binary64 ulp on each finite bound. *)

Definition backward_cast_inexact_s (v : fval (prec_of Single) (emax_of Single))
  : or_bottom (fval (prec_of Double) (emax_of Double)) :=
  match v with
  | FNaN => Value FNaN
  | FItv lo hi hn =>
      let lo' :=
        if flt_eqb (prec_of Single) (emax_of Single) lo (flt_neg_inf (prec_of Single) (emax_of Single))
        then flt_neg_inf (prec_of Double) (emax_of Double)
        else flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
               (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
               (flt_prev (prec_of Single) (emax_of Single) (prec_of_gt_1 Single) (prec_of_lt_emax Single) lo)
      in
      let hi' :=
        if flt_eqb (prec_of Single) (emax_of Single) hi (flt_pos_inf (prec_of Single) (emax_of Single))
        then flt_pos_inf (prec_of Double) (emax_of Double)
        else flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
               (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
               (flt_next (prec_of Single) (emax_of Single) (prec_of_gt_1 Single) (prec_of_lt_emax Single) hi)
      in
      Value (FItv lo' hi' hn)
  end.

Theorem backward_cast_inexact_s_wf : forall v v',
  wf v -> backward_cast_inexact_s v = Value v' -> wf v'.
Proof.
  intros [| lo hi hn] v' Hwf Heq; unfold backward_cast_inexact_s in Heq;
    inversion Heq; subst; clear Heq; [exact I |].
  pose proof Hwf as [Hnlo [Hnhi _]].
  unfold prec_of, emax_of in *.
  destruct (flt_eqb 24 128 lo (flt_neg_inf 24 128)) eqn:Elo;
  destruct (flt_eqb 24 128 hi (flt_pos_inf 24 128)) eqn:Ehi.
  - apply flt_neg_inf_le; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | reflexivity].
  - apply flt_neg_inf_le; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) |].
    rewrite flt_conv_is_nan. apply (proj1 (flt_next_rank _ _ _ _ _ Hnhi)).
  - apply flt_le_pos_inf; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) |].
    rewrite flt_conv_is_nan. apply (proj1 (flt_prev_rank _ _ _ _ _ Hnlo)).
  - apply flt_conv_mono; [apply (prec_of_gt_1 Single) | apply (prec_of_lt_emax Single) |].
    eapply flt_le_trans; [apply (prec_of_gt_1 Single) | apply (prec_of_lt_emax Single) | apply flt_prev_le; exact Hnlo |].
    eapply flt_le_trans; [apply (prec_of_gt_1 Single) | apply (prec_of_lt_emax Single) | exact Hwf | apply flt_next_ge; exact Hnhi].
Qed.

Theorem backward_cast_inexact_s_sound : forall v x,
  wf v ->
  gamma v (flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
                    (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE x) ->
  exists v', backward_cast_inexact_s v = Value v' /\ gamma v' x.
Proof.
  intros [| lo hi hn] x Hwf Hy.
  - exists FNaN. split; [reflexivity |]. unfold gamma in *. rewrite flt_conv_is_nan in Hy. exact Hy.
  - pose proof (backward_cast_d2s_sound (FItv lo hi hn) x Hwf Hy) as [v_d [Hd Hgd]].
    unfold backward_cast_d2s, backward_cast_widen_gen in Hd. inversion Hd; subst; clear Hd.
    eexists. split; [reflexivity |].
    unfold gamma in Hgd |- *.
    destruct (flt_is_nan (prec_of Double) (emax_of Double) x) eqn:Hnx; [exact Hgd |].
    destruct Hgd as [Hlo_x Hx_hi]. pose proof Hwf as [Hnlo [Hnhi _]].
    unfold prec_of, emax_of in *.
    split.
    + destruct (flt_eqb 24 128 lo (flt_neg_inf 24 128)); [exact Hlo_x |].
      eapply flt_le_trans; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | | exact Hlo_x].
      apply flt_next_ge. rewrite flt_conv_is_nan. apply (proj1 (flt_prev_rank _ _ _ _ _ Hnlo)).
    + destruct (flt_eqb 24 128 hi (flt_pos_inf 24 128)); [exact Hx_hi |].
      eapply flt_le_trans; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | exact Hx_hi |].
      apply flt_prev_le. rewrite flt_conv_is_nan. apply (proj1 (flt_next_rank _ _ _ _ _ Hnhi)).
Qed.

Definition backward_cast_inexact_d (v : fval (prec_of Double) (emax_of Double))
  : or_bottom (fval (prec_of Double) (emax_of Double)) :=
  match v with
  | FNaN => Value FNaN
  | FItv lo hi hn =>
      let lo' :=
        if flt_eqb (prec_of Double) (emax_of Double) lo (flt_neg_inf (prec_of Double) (emax_of Double))
        then flt_neg_inf (prec_of Double) (emax_of Double)
        else flt_prev (prec_of Double) (emax_of Double) (prec_of_gt_1 Double) (prec_of_lt_emax Double) lo
      in
      let hi' :=
        if flt_eqb (prec_of Double) (emax_of Double) hi (flt_pos_inf (prec_of Double) (emax_of Double))
        then flt_pos_inf (prec_of Double) (emax_of Double)
        else flt_next (prec_of Double) (emax_of Double) (prec_of_gt_1 Double) (prec_of_lt_emax Double) hi
      in
      Value (FItv lo' hi' hn)
  end.

Theorem backward_cast_inexact_d_wf : forall v v',
  wf v -> backward_cast_inexact_d v = Value v' -> wf v'.
Proof.
  intros [| lo hi hn] v' Hwf Heq; unfold backward_cast_inexact_d in Heq;
    inversion Heq; subst; clear Heq; [exact I |].
  pose proof Hwf as [Hnlo [Hnhi _]].
  unfold prec_of, emax_of in *.
  destruct (flt_eqb 53 1024 lo (flt_neg_inf 53 1024));
  destruct (flt_eqb 53 1024 hi (flt_pos_inf 53 1024)).
  - apply flt_neg_inf_le; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | reflexivity].
  - apply flt_neg_inf_le; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | apply (proj1 (flt_next_rank _ _ _ _ _ Hnhi))].
  - apply flt_le_pos_inf; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | apply (proj1 (flt_prev_rank _ _ _ _ _ Hnlo))].
  - eapply flt_le_trans; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | apply flt_prev_le; exact Hnlo |].
    eapply flt_le_trans; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | exact Hwf | apply flt_next_ge; exact Hnhi].
Qed.

Theorem backward_cast_inexact_d_sound : forall v x,
  wf v -> gamma v x ->
  exists v', backward_cast_inexact_d v = Value v' /\ gamma v' x.
Proof.
  intros [| lo hi hn] x Hwf Hx.
  - exists FNaN. split; [reflexivity | exact Hx].
  - eexists. split; [reflexivity |].
    unfold gamma in Hx |- *.
    destruct (flt_is_nan (prec_of Double) (emax_of Double) x) eqn:Hnx; [exact Hx |].
    destruct Hx as [Hlo Hhi]. pose proof Hwf as [Hnlo [Hnhi _]].
    unfold prec_of, emax_of in *.
    split.
    + destruct (flt_eqb 53 1024 lo (flt_neg_inf 53 1024));
        [apply flt_neg_inf_le; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | exact Hnx] |].
      eapply flt_le_trans; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | apply flt_prev_le; exact Hnlo | exact Hlo].
    + destruct (flt_eqb 53 1024 hi (flt_pos_inf 53 1024));
        [apply flt_le_pos_inf; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | exact Hnx] |].
      eapply flt_le_trans; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | exact Hhi | apply flt_next_ge; exact Hnhi].
Qed.

(** ========================================================================= *)
(** Part 4: Integer-to-float cast                                             *)
(** ========================================================================= *)

Definition cast_int_to_float (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (lo_opt hi_opt : option Z) : fval prec emax :=
  let lo :=
    match lo_opt with
    | None => flt_neg_inf prec emax
    | Some z => flt_of_Z prec emax Hprec Hmax mode_NE z
    end in
  let hi :=
    match hi_opt with
    | None => flt_pos_inf prec emax
    | Some z => flt_of_Z prec emax Hprec Hmax mode_NE z
    end in
  FItv lo hi false.

Theorem cast_int_to_float_wf : forall prec emax Hprec Hmax (lo_opt hi_opt : option Z),
  (match lo_opt, hi_opt with
   | Some lo, Some hi => lo <= hi
   | _, _ => Logic.True
   end) ->
  wf (cast_int_to_float prec emax Hprec Hmax lo_opt hi_opt).
Proof.
  intros prec emax Hprec Hmax [lo|] [hi|] Hle; unfold cast_int_to_float, wf.
  - apply flt_of_Z_mono. exact Hle.
  - apply flt_le_pos_inf; try assumption. apply flt_of_Z_is_not_nan.
  - apply flt_neg_inf_le; try assumption. apply flt_of_Z_is_not_nan.
  - apply flt_neg_inf_le; try assumption. reflexivity.
Qed.

Theorem cast_int_to_float_sound : forall prec emax Hprec Hmax (lo_opt hi_opt : option Z) (z : Z),
  (match lo_opt with None => Logic.True | Some lo => lo <= z end) ->
  (match hi_opt with None => Logic.True | Some hi => z <= hi end) ->
  gamma (cast_int_to_float prec emax Hprec Hmax lo_opt hi_opt)
        (flt_of_Z prec emax Hprec Hmax mode_NE z).
Proof.
  intros prec emax Hprec Hmax lo_opt hi_opt z Hlo Hhi.
  unfold cast_int_to_float, gamma.
  rewrite flt_of_Z_is_not_nan.
  split.
  - destruct lo_opt as [lo|].
    + apply flt_of_Z_mono. exact Hlo.
    + apply flt_neg_inf_le; try assumption. apply flt_of_Z_is_not_nan.
  - destruct hi_opt as [hi|].
    + apply flt_of_Z_mono. exact Hhi.
    + apply flt_le_pos_inf; try assumption. apply flt_of_Z_is_not_nan.
Qed.

(** Outward-rounded integer-to-float cast for [Long_Double] and [Real]
    (matching [float_interval.ml:1114-1127]: [mode_DN] for lower bound,
    [mode_UP] for upper bound). Sound for every rounding mode [m]. *)

Definition cast_int_to_float_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (lo_opt hi_opt : option Z) : fval prec emax :=
  let lo :=
    match lo_opt with
    | None => flt_neg_inf prec emax
    | Some z => flt_of_Z prec emax Hprec Hmax mode_DN z
    end in
  let hi :=
    match hi_opt with
    | None => flt_pos_inf prec emax
    | Some z => flt_of_Z prec emax Hprec Hmax mode_UP z
    end in
  FItv lo hi false.

Theorem cast_int_to_float_outward_wf : forall prec emax Hprec Hmax (lo_opt hi_opt : option Z),
  (match lo_opt, hi_opt with
   | Some lo, Some hi => lo <= hi
   | _, _ => Logic.True
   end) ->
  wf (cast_int_to_float_outward prec emax Hprec Hmax lo_opt hi_opt).
Proof.
  intros prec emax Hprec Hmax [lo|] [hi|] Hle; unfold cast_int_to_float_outward, wf.
  - apply flt_of_Z_mode_le; [left; reflexivity | exact Hle].
  - apply flt_le_pos_inf; try assumption. apply flt_of_Z_is_not_nan.
  - apply flt_neg_inf_le; try assumption. apply flt_of_Z_is_not_nan.
  - apply flt_neg_inf_le; try assumption. reflexivity.
Qed.

Theorem cast_int_to_float_outward_sound : forall prec emax Hprec Hmax m (lo_opt hi_opt : option Z) (z : Z),
  (match lo_opt with None => Logic.True | Some lo => lo <= z end) ->
  (match hi_opt with None => Logic.True | Some hi => z <= hi end) ->
  gamma (cast_int_to_float_outward prec emax Hprec Hmax lo_opt hi_opt)
        (flt_of_Z prec emax Hprec Hmax m z).
Proof.
  intros prec emax Hprec Hmax m lo_opt hi_opt z Hlo Hhi.
  unfold cast_int_to_float_outward, gamma.
  rewrite flt_of_Z_is_not_nan.
  split.
  - destruct lo_opt as [lo|].
    + apply flt_of_Z_mode_le; [left; reflexivity | exact Hlo].
    + apply flt_neg_inf_le; try assumption. apply flt_of_Z_is_not_nan.
  - destruct hi_opt as [hi|].
    + apply flt_of_Z_mode_le; [right; reflexivity | exact Hhi].
    + apply flt_le_pos_inf; try assumption. apply flt_of_Z_is_not_nan.
Qed.

(** ========================================================================= *)
(** Part 5: Float-to-integer cast (C99 6.3.1.4 truncation, axiom-free!)       *)
(** ========================================================================= *)

Definition min_int (signed : bool) (size : Z) : Z :=
  if signed then - Z.pow 2 (size - 1) else 0.

Definition max_int (signed : bool) (size : Z) : Z :=
  if signed then Z.pow 2 (size - 1) - 1 else Z.pow 2 size - 1.

Lemma min_le_max_int : forall signed size,
  0 < size -> min_int signed size <= max_int signed size.
Proof.
  intros signed size Hsz.
  unfold min_int, max_int.
  destruct signed.
  - pose proof (zpow2_pos (size - 1) ltac:(lia)). lia.
  - pose proof (zpow2_pos size ltac:(lia)). lia.
Qed.

Inductive trunc_bound : Type :=
| TB_Underflow : trunc_bound
| TB_InRange : Z -> trunc_bound
| TB_Overflow : trunc_bound.

Definition classify_trunc_bound (prec emax : Z) (min_i max_i : Z)
  (x : flt prec emax) : trunc_bound :=
  match flt_trunc_to_Z prec emax x with
  | None => if flt_sign prec emax x then TB_Underflow else TB_Overflow
  | Some z =>
      if Z.ltb z min_i then TB_Underflow
      else if Z.ltb max_i z then TB_Overflow
      else TB_InRange z
  end.

Definition cast_float_to_int (prec emax : Z) (signed : bool) (size : Z)
  (v : fval prec emax) : or_bottom (Z * Z) :=
  if Z.leb size 0 then Bottom
  else
    match v with
    | FNaN => Bottom
    | FItv lo hi _ =>
        let min_i := min_int signed size in
        let max_i := max_int signed size in
        match classify_trunc_bound prec emax min_i max_i lo,
              classify_trunc_bound prec emax min_i max_i hi with
        | TB_InRange a, TB_InRange b =>
            if Z.leb a b then Value (a, b) else Bottom
        | TB_Underflow, TB_InRange b => Value (min_i, b)
        | TB_InRange a, TB_Overflow => Value (a, max_i)
        | TB_Underflow, TB_Overflow => Value (min_i, max_i)
        | _, _ => Bottom
        end
    end.

Lemma classify_trunc_bound_in_range : forall prec emax min_i max_i (x : flt prec emax) z,
  classify_trunc_bound prec emax min_i max_i x = TB_InRange z ->
  flt_trunc_to_Z prec emax x = Some z /\ min_i <= z <= max_i.
Proof.
  intros prec emax min_i max_i x z Hc.
  unfold classify_trunc_bound in Hc.
  destruct (flt_trunc_to_Z prec emax x) as [zx|] eqn:Ht.
  - destruct (Z.ltb_spec zx min_i); [discriminate |].
    destruct (Z.ltb_spec max_i zx); [discriminate |].
    inversion Hc; subst. split; [reflexivity | lia].
  - destruct (flt_sign prec emax x); discriminate.
Qed.

Theorem cast_float_to_int_wf : forall prec emax signed size (v : fval prec emax) lo hi,
  cast_float_to_int prec emax signed size v = Value (lo, hi) ->
  0 < size /\ min_int signed size <= lo /\ lo <= hi /\ hi <= max_int signed size.
Proof.
  intros prec emax signed size v lo hi Heq.
  unfold cast_float_to_int in Heq.
  destruct (Z.leb_spec size 0) as [Hle0 | Hpos]; [discriminate |].
  pose proof (min_le_max_int signed size ltac:(lia)) as Hmm.
  destruct v as [| flo fhi hn]; [discriminate |].
  destruct (classify_trunc_bound prec emax (min_int signed size) (max_int signed size) flo)
    as [| a |] eqn:Hclo;
  destruct (classify_trunc_bound prec emax (min_int signed size) (max_int signed size) fhi)
    as [| b |] eqn:Hchi;
    try discriminate.
  - inversion Heq; subst; clear Heq.
    apply classify_trunc_bound_in_range in Hchi. lia.
  - inversion Heq; subst; clear Heq. lia.
  - destruct (Z.leb_spec a b) as [Hab |]; [| discriminate].
    inversion Heq; subst; clear Heq.
    apply classify_trunc_bound_in_range in Hclo.
    apply classify_trunc_bound_in_range in Hchi. lia.
  - inversion Heq; subst; clear Heq.
    apply classify_trunc_bound_in_range in Hclo. lia.
Qed.

Theorem cast_float_to_int_sound : forall prec emax signed size (v : fval prec emax) x z,
  1 < prec -> prec < emax ->
  0 < size -> wf v ->
  gamma v x ->
  flt_trunc_to_Z prec emax x = Some z ->
  min_int signed size <= z <= max_int signed size ->
  exists lo hi,
    cast_float_to_int prec emax signed size v = Value (lo, hi) /\
    lo <= z <= hi.
Proof.
  intros prec emax signed size v x z Hprec Hmax Hsz Hwf Hx Htx [Hzlo Hzhi].
  assert (Hfx : flt_is_finite prec emax x = true).
  { apply flt_trunc_to_Z_finite_iff. exists z. exact Htx. }
  assert (Hnx : flt_is_nan prec emax x = false) by (apply flt_is_finite_spec in Hfx; tauto).
  destruct v as [| flo fhi hn]; [unfold gamma in Hx; congruence |].
  unfold gamma in Hx. rewrite Hnx in Hx. destruct Hx as [Hlo_x Hx_hi].
  pose proof Hwf as [Hnlo [Hnhi _]].
  unfold cast_float_to_int.
  rewrite (proj2 (Z.leb_gt size 0) Hsz).
  set (min_i := min_int signed size) in *.
  set (max_i := max_int signed size) in *.
  (* Analyze classify_trunc_bound on flo: cannot be TB_Overflow *)
  assert (Hclo_ok :
    classify_trunc_bound prec emax min_i max_i flo = TB_Underflow \/
    exists a, classify_trunc_bound prec emax min_i max_i flo = TB_InRange a /\ a <= z).
  { unfold classify_trunc_bound.
    destruct (flt_trunc_to_Z prec emax flo) as [zlo|] eqn:Htlo.
    - pose proof (flt_trunc_to_Z_mono prec emax flo x zlo z Hprec Hmax Hlo_x Htlo Htx) as Hzlo_z.
      destruct (Z.ltb_spec zlo min_i); [left; reflexivity |].
      destruct (Z.ltb_spec max_i zlo); [lia |].
      right. exists zlo. split; [reflexivity | exact Hzlo_z].
    - destruct flo as [| [] | |]; cbn [flt_trunc_to_Z flt_is_nan flt_sign Bsign] in Htlo, Hnlo;
        try discriminate; [left; reflexivity |].
      exfalso.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax x Hprec Hmax Hnx) Hlo_x) as Heq.
      subst x. discriminate. }
  (* Analyze classify_trunc_bound on fhi: cannot be TB_Underflow *)
  assert (Hchi_ok :
    classify_trunc_bound prec emax min_i max_i fhi = TB_Overflow \/
    exists b, classify_trunc_bound prec emax min_i max_i fhi = TB_InRange b /\ z <= b).
  { unfold classify_trunc_bound.
    destruct (flt_trunc_to_Z prec emax fhi) as [zhi|] eqn:Hthi.
    - pose proof (flt_trunc_to_Z_mono prec emax x fhi z zhi Hprec Hmax Hx_hi Htx Hthi) as Hz_zhi.
      destruct (Z.ltb_spec zhi min_i); [lia |].
      destruct (Z.ltb_spec max_i zhi); [left; reflexivity |].
      right. exists zhi. split; [reflexivity | exact Hz_zhi].
    - destruct fhi as [| [] | |]; cbn [flt_trunc_to_Z flt_is_nan flt_sign Bsign] in Hthi, Hnhi;
        try discriminate; [| left; reflexivity].
      exfalso.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax Hx_hi (flt_neg_inf_le prec emax x Hprec Hmax Hnx)) as Heq.
      subst x. discriminate. }
  destruct Hclo_ok as [Hclo | [a [Hclo Ha]]]; destruct Hchi_ok as [Hchi | [b [Hchi Hb]]];
    rewrite Hclo, Hchi.
  - exists min_i, max_i. split; [reflexivity | lia].
  - exists min_i, b. split; [reflexivity | lia].
  - exists a, max_i. split; [reflexivity | lia].
  - rewrite (proj2 (Z.leb_le a b) ltac:(lia)).
    exists a, b. split; [reflexivity | lia].
Qed.
