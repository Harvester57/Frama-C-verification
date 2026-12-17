From Stdlib Require Import ZArith Reals Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalSpec FvalLattice.

Open Scope Z_scope.

(** Helper: combine optional [fval] results via [join]. *)

Definition join_opt (prec emax : Z) (o1 o2 : option (fval prec emax))
  : option (fval prec emax) :=
  match o1, o2 with
  | None, o => o
  | o, None => o
  | Some v1, Some v2 => Some (join prec emax v1 v2)
  end.

Lemma join_opt_wf : forall prec emax (o1 o2 : option (fval prec emax)) v,
  1 < prec -> prec < emax ->
  (forall v1, o1 = Some v1 -> wf v1) ->
  (forall v2, o2 = Some v2 -> wf v2) ->
  join_opt prec emax o1 o2 = Some v -> wf v.
Proof.
  intros prec emax [v1|] [v2|] v Hprec Hmax H1 H2 Heq; simpl in Heq;
    try discriminate; inversion Heq; subst.
  - apply join_wf; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity].
  - apply H1; reflexivity.
  - apply H2; reflexivity.
Qed.

Lemma join_opt_sound_l : forall prec emax (o1 o2 : option (fval prec emax)) v1 x,
  1 < prec -> prec < emax ->
  (forall a, o1 = Some a -> wf a) ->
  (forall b, o2 = Some b -> wf b) ->
  o1 = Some v1 -> gamma v1 x ->
  exists v, join_opt prec emax o1 o2 = Some v /\ gamma v x.
Proof.
  intros prec emax o1 [v2|] v1 x Hprec Hmax H1 H2 -> Hx; simpl.
  - exists (join prec emax v1 v2). split; [reflexivity |].
    apply join_sound_l; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity | exact Hx].
  - exists v1. split; [reflexivity | exact Hx].
Qed.

Lemma join_opt_sound_r : forall prec emax (o1 o2 : option (fval prec emax)) v2 x,
  1 < prec -> prec < emax ->
  (forall a, o1 = Some a -> wf a) ->
  (forall b, o2 = Some b -> wf b) ->
  o2 = Some v2 -> gamma v2 x ->
  exists v, join_opt prec emax o1 o2 = Some v /\ gamma v x.
Proof.
  intros prec emax [v1|] o2 v2 x Hprec Hmax H1 H2 -> Hx; simpl.
  - exists (join prec emax v1 v2). split; [reflexivity |].
    apply join_sound_r; [exact Hprec | exact Hmax | apply H1; reflexivity | apply H2; reflexivity | exact Hx].
  - exists v2. split; [reflexivity | exact Hx].
Qed.

(** ========================================================================= *)
(** 1. Negation ([neg])                                                       *)
(** ========================================================================= *)

Definition neg (prec emax : Z) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn => FItv (flt_neg prec emax hi) (flt_neg prec emax lo) hn
  end.

Theorem neg_wf : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v -> wf (neg prec emax v).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold neg, wf in *; [exact I |].
  apply flt_neg_antitone; assumption.
Qed.

Theorem neg_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v ->
  forall x, gamma v x -> gamma (neg prec emax v) (flt_neg prec emax x).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf x Hx; unfold neg, gamma in *.
  - rewrite flt_neg_is_nan. exact Hx.
  - rewrite flt_neg_is_nan.
    destruct (flt_is_nan prec emax x); [exact Hx |].
    destruct Hx as [H1 H2]. split; apply flt_neg_antitone; assumption.
Qed.

(** ========================================================================= *)
(** 2. Absolute value ([abs])                                                 *)
(** ========================================================================= *)

Definition abs (prec emax : Z) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn =>
      if flt_sign prec emax hi then
        FItv (flt_abs prec emax hi) (flt_abs prec emax lo) hn
      else if negb (flt_sign prec emax lo) then
        FItv lo hi hn
      else
        FItv (flt_pos_zero prec emax)
             (flt_max prec emax (flt_abs prec emax lo) (flt_abs prec emax hi))
             hn
  end.

Lemma flt_abs_eq_neg_when_neg : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_sign prec emax x = true ->
  flt_abs prec emax x = flt_neg prec emax x.
Proof.
  intros prec emax x Hx Hs.
  destruct x as [[] | [] | | [] m e H]; simpl in *; try discriminate; reflexivity.
Qed.

Lemma flt_abs_eq_id_when_pos : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_sign prec emax x = false ->
  flt_abs prec emax x = x.
Proof.
  intros prec emax x Hx Hs.
  destruct x as [[] | [] | | [] m e H]; simpl in *; try discriminate; reflexivity.
Qed.

Lemma flt_abs_ge_pos_zero : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false ->
  flt_le (flt_pos_zero prec emax) (flt_abs prec emax x).
Proof.
  intros prec emax x Hprec Hmax Hx.
  apply flt_sign_ge_pos_zero; try assumption.
  - rewrite flt_abs_is_nan. exact Hx.
  - destruct x; simpl in *; try discriminate; reflexivity.
Qed.

Theorem abs_wf : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v -> wf (abs prec emax v).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold abs, wf in *; [exact I |].
  pose proof Hwf as [Hlo [Hhi _]].
  destruct (flt_sign prec emax hi) eqn:Hshi.
  - assert (Hslo : flt_sign prec emax lo = true).
    { apply flt_sign_le_neg_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hwf |].
      apply flt_sign_le_neg_zero; assumption. }
    rewrite !flt_abs_eq_neg_when_neg by assumption.
    apply flt_neg_antitone; assumption.
  - destruct (flt_sign prec emax lo) eqn:Hslo; simpl; [| exact Hwf].
    eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_abs_ge_pos_zero; [exact Hprec | exact Hmax | exact Hlo] |].
    apply flt_max_ge_l; try assumption; rewrite flt_abs_is_nan; assumption.
Qed.

Theorem abs_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v ->
  forall x, gamma v x -> gamma (abs prec emax v) (flt_abs prec emax x).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf x Hx; unfold abs, gamma in *.
  - rewrite flt_abs_is_nan. exact Hx.
  - pose proof Hwf as [Hlo [Hhi _]].
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + destruct (flt_sign prec emax hi); [| destruct (negb (flt_sign prec emax lo))];
        unfold gamma; rewrite flt_abs_is_nan, Hnx; exact Hx.
    + destruct Hx as [H1 H2].
      destruct (flt_sign prec emax hi) eqn:Hshi.
      * assert (Hslo : flt_sign prec emax lo = true).
        { apply flt_sign_le_neg_zero; try assumption.
          eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hwf |].
          apply flt_sign_le_neg_zero; assumption. }
        assert (Hsx : flt_sign prec emax x = true).
        { apply flt_sign_le_neg_zero; try assumption.
          eapply flt_le_trans; [exact Hprec | exact Hmax | exact H2 |].
          apply flt_sign_le_neg_zero; assumption. }
        unfold gamma. rewrite flt_abs_is_nan, Hnx.
        rewrite !flt_abs_eq_neg_when_neg by assumption.
        split; apply flt_neg_antitone; assumption.
      * destruct (flt_sign prec emax lo) eqn:Hslo; simpl.
        -- unfold gamma. rewrite flt_abs_is_nan, Hnx.
           split; [apply flt_abs_ge_pos_zero; assumption |].
           destruct (flt_sign prec emax x) eqn:Hsx.
           ++ rewrite flt_abs_eq_neg_when_neg by assumption.
              eapply flt_le_trans; [exact Hprec | exact Hmax | | apply flt_max_ge_l; try assumption; rewrite flt_abs_is_nan; assumption].
              rewrite flt_abs_eq_neg_when_neg by assumption.
              apply flt_neg_antitone; assumption.
           ++ rewrite flt_abs_eq_id_when_pos by assumption.
              eapply flt_le_trans; [exact Hprec | exact Hmax | | apply flt_max_ge_r; try assumption; rewrite flt_abs_is_nan; assumption].
              rewrite flt_abs_eq_id_when_pos by assumption.
              exact H2.
        -- assert (Hsx : flt_sign prec emax x = false).
           { apply flt_sign_ge_pos_zero; try assumption.
             eapply flt_le_trans; [exact Hprec | exact Hmax | | exact H1].
             apply flt_sign_ge_pos_zero; assumption. }
           unfold gamma. rewrite flt_abs_is_nan, Hnx.
           rewrite flt_abs_eq_id_when_pos by assumption.
           split; assumption.
Qed.

(** ========================================================================= *)
(** 3-6. Round-to-integral ([floor], [ceil], [trunc], [round])                *)
(** ========================================================================= *)

Definition round_integral_fval (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (rm : int_round_mode) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn =>
      FItv (flt_round_integral prec emax Hprec Hmax rm lo)
           (flt_round_integral prec emax Hprec Hmax rm hi) hn
  end.

Definition floor (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : fval prec emax :=
  round_integral_fval prec emax Hprec Hmax IRM_Floor v.

Definition ceil (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : fval prec emax :=
  round_integral_fval prec emax Hprec Hmax IRM_Ceil v.

Definition trunc (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : fval prec emax :=
  round_integral_fval prec emax Hprec Hmax IRM_Trunc v.

Definition round (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : fval prec emax :=
  round_integral_fval prec emax Hprec Hmax IRM_Round v.

Lemma round_integral_fval_wf : forall prec emax Hprec Hmax rm (v : fval prec emax),
  wf v -> wf (round_integral_fval prec emax Hprec Hmax rm v).
Proof.
  intros prec emax Hprec Hmax rm [| lo hi hn] Hwf; unfold round_integral_fval, wf in *; [exact I |].
  apply flt_round_integral_mono; exact Hwf.
Qed.

Lemma round_integral_fval_sound : forall prec emax Hprec Hmax rm (v : fval prec emax),
  wf v ->
  forall x, gamma v x ->
  gamma (round_integral_fval prec emax Hprec Hmax rm v)
        (flt_round_integral prec emax Hprec Hmax rm x).
Proof.
  intros prec emax Hprec Hmax rm [| lo hi hn] Hwf x Hx; unfold round_integral_fval, gamma in *.
  - rewrite flt_round_integral_is_nan. exact Hx.
  - rewrite flt_round_integral_is_nan.
    destruct (flt_is_nan prec emax x); [exact Hx |].
    destruct Hx as [H1 H2]. split; apply flt_round_integral_mono; assumption.
Qed.

Theorem floor_wf : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> wf (floor prec emax Hprec Hmax v).
Proof. intros. apply round_integral_fval_wf; assumption. Qed.

Theorem floor_sound : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> forall x, gamma v x ->
  gamma (floor prec emax Hprec Hmax v) (flt_floor prec emax Hprec Hmax x).
Proof. intros. apply round_integral_fval_sound; assumption. Qed.

Theorem ceil_wf : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> wf (ceil prec emax Hprec Hmax v).
Proof. intros. apply round_integral_fval_wf; assumption. Qed.

Theorem ceil_sound : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> forall x, gamma v x ->
  gamma (ceil prec emax Hprec Hmax v) (flt_ceil prec emax Hprec Hmax x).
Proof. intros. apply round_integral_fval_sound; assumption. Qed.

Theorem trunc_wf : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> wf (trunc prec emax Hprec Hmax v).
Proof. intros. apply round_integral_fval_wf; assumption. Qed.

Theorem trunc_sound : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> forall x, gamma v x ->
  gamma (trunc prec emax Hprec Hmax v) (flt_trunc prec emax Hprec Hmax x).
Proof. intros. apply round_integral_fval_sound; assumption. Qed.

Theorem round_wf : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> wf (round prec emax Hprec Hmax v).
Proof. intros. apply round_integral_fval_wf; assumption. Qed.

Theorem round_sound : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> forall x, gamma v x ->
  gamma (round prec emax Hprec Hmax v) (flt_round prec emax Hprec Hmax x).
Proof. intros. apply round_integral_fval_sound; assumption. Qed.

(** ========================================================================= *)
(** 7. Square root ([sqrt])                                                   *)
(** ========================================================================= *)

Definition sqrt (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn =>
      if flt_ltb prec emax hi (flt_neg_zero prec emax) then FNaN
      else
        let hn' := hn || flt_ltb prec emax lo (flt_neg_zero prec emax) in
        let lo' := flt_max prec emax lo (flt_neg_zero prec emax) in
        FItv (flt_sqrt prec emax Hprec Hmax mode_NE lo')
             (flt_sqrt prec emax Hprec Hmax mode_NE hi) hn'
  end.

Theorem sqrt_wf : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> wf (sqrt prec emax Hprec Hmax v).
Proof.
  intros prec emax Hprec Hmax [| lo hi hn] Hwf; unfold sqrt, wf in *; [exact I |].
  pose proof Hwf as [Hlo [Hhi _]].
  destruct (flt_ltb prec emax hi (flt_neg_zero prec emax)) eqn:Hlt; [exact I |].
  assert (Hnz_hi : flt_le (flt_neg_zero prec emax) hi).
  { destruct (flt_le_total prec emax (flt_neg_zero prec emax) hi Hprec Hmax eq_refl Hhi) as [H | H]; [exact H |].
    apply flt_le_rank_iff in H; try assumption.
    apply flt_le_rank_iff; try assumption.
    destruct (Z.eq_dec (flt_rank prec emax hi) (flt_rank prec emax (flt_neg_zero prec emax))) as [Heq | Hneq].
    - repeat split; try assumption; lia.
    - exfalso.
      assert (Hlt' : flt_lt hi (flt_neg_zero prec emax)).
      { apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
      apply flt_ltb_lt in Hlt'; try assumption; [congruence | reflexivity]. }
  apply flt_sqrt_mono.
  - apply flt_max_ge_r; try assumption; reflexivity.
  - apply flt_max_le; assumption.
Qed.

Theorem sqrt_sound : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v ->
  forall x, gamma v x ->
  gamma (sqrt prec emax Hprec Hmax v) (flt_sqrt prec emax Hprec Hmax mode_NE x).
Proof.
  intros prec emax Hprec Hmax [| lo hi hn] Hwf x Hx; unfold sqrt, gamma in *.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - pose proof Hwf as [Hlo [Hhi _]].
    destruct (flt_ltb prec emax hi (flt_neg_zero prec emax)) eqn:Hlt.
    + apply flt_ltb_lt in Hlt; try assumption; [| reflexivity].
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x. reflexivity.
      * destruct Hx as [_ H2].
        assert (Hlt_x : flt_lt x (flt_neg_zero prec emax)).
        { apply flt_le_rank_iff in H2; try assumption.
          apply flt_lt_rank_iff in Hlt; try assumption.
          apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
        rewrite flt_sqrt_neg_is_nan by exact Hlt_x. reflexivity.
    + destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x. subst hn. reflexivity.
      * destruct Hx as [H1 H2].
        destruct (flt_ltb prec emax x (flt_neg_zero prec emax)) eqn:Hlx.
        -- apply flt_ltb_lt in Hlx; try assumption; [| reflexivity].
           rewrite flt_sqrt_neg_is_nan by exact Hlx. simpl.
           assert (Hlt_lo : flt_lt lo (flt_neg_zero prec emax)).
           { apply flt_le_rank_iff in H1; try assumption.
             apply flt_lt_rank_iff in Hlx; try assumption.
             apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
           apply flt_ltb_lt in Hlt_lo; try assumption; [| reflexivity].
           rewrite Hlt_lo, orb_true_r. reflexivity.
        -- assert (Hnz_x : flt_le (flt_neg_zero prec emax) x).
           { destruct (flt_le_total prec emax (flt_neg_zero prec emax) x Hprec Hmax eq_refl Hnx) as [H | H]; [exact H |].
             apply flt_le_rank_iff in H; try assumption.
             apply flt_le_rank_iff; try assumption.
             destruct (Z.eq_dec (flt_rank prec emax x) (flt_rank prec emax (flt_neg_zero prec emax))) as [Heq | Hneq].
             - repeat split; try assumption; lia.
             - exfalso.
               assert (Hlt' : flt_lt x (flt_neg_zero prec emax)).
               { apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
               apply flt_ltb_lt in Hlt'; try assumption; [congruence | reflexivity]. }
           assert (Hsq_le1 : flt_le (flt_sqrt prec emax Hprec Hmax mode_NE (flt_max prec emax lo (flt_neg_zero prec emax)))
                                    (flt_sqrt prec emax Hprec Hmax mode_NE x)).
           { apply flt_sqrt_mono; [apply flt_max_ge_r; try assumption; reflexivity | apply flt_max_le; assumption]. }
           assert (Hsq_le2 : flt_le (flt_sqrt prec emax Hprec Hmax mode_NE x)
                                    (flt_sqrt prec emax Hprec Hmax mode_NE hi)).
           { apply flt_sqrt_mono; assumption. }
           pose proof Hsq_le2 as [Hnsq _]. rewrite Hnsq. split; assumption.
Qed.

(** ========================================================================= *)
(** 8-9. Addition ([add]) and Subtraction ([sub])                             *)
(** ========================================================================= *)

Definition add (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  match v1, v2 with
  | FNaN, _ | _, FNaN => FNaN
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      let b1_ni := flt_eqb prec emax b1 (flt_neg_inf prec emax) in
      let e1_ni := flt_eqb prec emax e1 (flt_neg_inf prec emax) in
      let b1_pi := flt_eqb prec emax b1 (flt_pos_inf prec emax) in
      let e1_pi := flt_eqb prec emax e1 (flt_pos_inf prec emax) in
      let b2_ni := flt_eqb prec emax b2 (flt_neg_inf prec emax) in
      let e2_ni := flt_eqb prec emax e2 (flt_neg_inf prec emax) in
      let b2_pi := flt_eqb prec emax b2 (flt_pos_inf prec emax) in
      let e2_pi := flt_eqb prec emax e2 (flt_pos_inf prec emax) in
      if (b1_pi && e2_ni) || (e1_ni && b2_pi) then FNaN
      else
        let hn := n1 || n2 || (b1_ni && e2_pi) || (e1_pi && b2_ni) in
        let lo :=
          if (b1_ni && b2_pi) || (b1_pi && b2_ni) then flt_pos_inf prec emax
          else flt_add prec emax Hprec Hmax mode_NE b1 b2
        in
        let hi :=
          if (e1_ni && e2_pi) || (e1_pi && e2_ni) then flt_neg_inf prec emax
          else flt_add prec emax Hprec Hmax mode_NE e1 e2
        in
        FItv lo hi hn
  end.

Lemma flt_add_is_nan_iff : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_is_nan prec emax y = false ->
  (flt_is_nan prec emax (flt_add prec emax Hprec Hmax m x y) = true <->
   ((x = flt_neg_inf prec emax /\ y = flt_pos_inf prec emax) \/
    (x = flt_pos_inf prec emax /\ y = flt_neg_inf prec emax))).
Proof.
  intros prec emax Hprec Hmax m x y Hnx Hny.
  destruct (flt_is_finite prec emax x) eqn:Hfx; destruct (flt_is_finite prec emax y) eqn:Hfy.
  - split; [| intros [[-> _] | [-> _]]; discriminate].
    intro Hn. exfalso.
    pose proof (Bplus_is_flocq_rounded prec emax Hprec Hmax m x y Hfx Hfy) as Hr.
    unfold is_flocq_rounded in Hr.
    destruct (Rlt_bool (Rabs (Generic_fmt.round radix2 (SpecFloat.fexp prec emax) (round_mode m) (B2R x + B2R y)))
                       (bpow radix2 emax)).
    + destruct Hr as [_ [Hf _]]. apply flt_is_finite_spec in Hf. destruct Hf; congruence.
    + apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hr.
      rewrite Hr in Hn. destruct (overflow_to_inf m _); [discriminate | destruct (Rlt_bool _ _); discriminate].
  - destruct x as [| [] | |]; destruct y as [| [] | |];
      cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *;
      try discriminate;
      split; intro H; try discriminate; try reflexivity;
      try (destruct H as [[H1 H2] | [H1 H2]]; unfold flt_neg_inf, flt_pos_inf, flt_inf in *; discriminate).
  - destruct x as [| [] | |]; destruct y as [| [] | |];
      cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *;
      try discriminate;
      split; intro H; try discriminate; try reflexivity;
      try (destruct H as [[H1 H2] | [H1 H2]]; unfold flt_neg_inf, flt_pos_inf, flt_inf in *; discriminate).
  - destruct x as [| [] | |]; destruct y as [| [] | |];
      cbn [flt_is_finite is_finite flt_add Bplus flt_is_nan] in *;
      try discriminate;
      split; intro H; try discriminate; try reflexivity;
      try (left; split; reflexivity); try (right; split; reflexivity);
      try (destruct H as [[H1 H2] | [H1 H2]]; unfold flt_neg_inf, flt_pos_inf, flt_inf in *; discriminate).
Qed.

Theorem add_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (add prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax [| b1 e1 n1] [| b2 e2 n2] Hwf1 Hwf2;
    unfold add, wf in *; try exact I.
  pose proof Hwf1 as [Hb1 [He1 _]]. pose proof Hwf2 as [Hb2 [He2 _]].
  set (b1_ni := flt_eqb prec emax b1 (flt_neg_inf prec emax)).
  set (e1_ni := flt_eqb prec emax e1 (flt_neg_inf prec emax)).
  set (b1_pi := flt_eqb prec emax b1 (flt_pos_inf prec emax)).
  set (e1_pi := flt_eqb prec emax e1 (flt_pos_inf prec emax)).
  set (b2_ni := flt_eqb prec emax b2 (flt_neg_inf prec emax)).
  set (e2_ni := flt_eqb prec emax e2 (flt_neg_inf prec emax)).
  set (b2_pi := flt_eqb prec emax b2 (flt_pos_inf prec emax)).
  set (e2_pi := flt_eqb prec emax e2 (flt_pos_inf prec emax)).
  destruct ((b1_pi && e2_ni) || (e1_ni && b2_pi)) eqn:Hall; [exact I |].
  rewrite orb_false_iff, !andb_false_iff in Hall.
  destruct Hall as [Hnot_pn Hnot_np].
  destruct ((b1_ni && b2_pi) || (b1_pi && b2_ni)) eqn:Hlo;
  destruct ((e1_ni && e2_pi) || (e1_pi && e2_ni)) eqn:Hhi.
  - (* impossible: lo = +inf and hi = -inf *)
    exfalso.
    rewrite orb_true_iff, !andb_true_iff in Hlo, Hhi.
    destruct Hlo as [[Hb1n Hb2p] | [Hb1p Hb2n]]; destruct Hhi as [[He1n He2p] | [He1p He2n]].
    + destruct Hnot_np; congruence.
    + apply flt_eqb_eq in Hb2p; try assumption. apply flt_eqb_eq in He2n; try assumption. subst b2 e2.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_neg_inf prec emax) Hprec Hmax eq_refl) Hwf2) as Heq.
      unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq. discriminate.
    + apply flt_eqb_eq in Hb1p; try assumption. apply flt_eqb_eq in He1n; try assumption. subst b1 e1.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_neg_inf prec emax) Hprec Hmax eq_refl) Hwf1) as Heq.
      unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq. discriminate.
    + destruct Hnot_pn; congruence.
  - (* lo = +inf, hi = e1 + e2 -> show e1 + e2 = +inf *)
    rewrite orb_true_iff, !andb_true_iff in Hlo.
    destruct Hlo as [[Hb1n Hb2p] | [Hb1p Hb2n]].
    + apply flt_eqb_eq in Hb2p; try assumption. subst b2.
      assert (He2' : e2 = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hwf2]). subst e2.
      assert (He1_nni : e1 <> flt_neg_inf prec emax).
      { intro Heq. subst e1. destruct Hnot_np as [H | H]; unfold e1_ni, b2_pi in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct e1 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply He1_nni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in Hb1p; try assumption. subst b1.
      assert (He1' : e1 = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hwf1]). subst e1.
      assert (He2_nni : e2 <> flt_neg_inf prec emax).
      { intro Heq. subst e2. destruct Hnot_pn as [H | H]; unfold b1_pi, e2_ni in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct e2 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply He2_nni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - (* lo = b1 + b2, hi = -inf -> show b1 + b2 = -inf *)
    rewrite orb_true_iff, !andb_true_iff in Hhi.
    destruct Hhi as [[He1n He2p] | [He1p He2n]].
    + apply flt_eqb_eq in He1n; try assumption. subst e1.
      assert (Hb1' : b1 = flt_neg_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hwf1 | apply flt_neg_inf_le; assumption]). subst b1.
      assert (Hb2_npi : b2 <> flt_pos_inf prec emax).
      { intro Heq. subst b2. destruct Hnot_np as [H | H]; unfold e1_ni, b2_pi in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct b2 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply Hb2_npi; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in He2n; try assumption. subst e2.
      assert (Hb2' : b2 = flt_neg_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hwf2 | apply flt_neg_inf_le; assumption]). subst b2.
      assert (Hb1_npi : b1 <> flt_pos_inf prec emax).
      { intro Heq. subst b1. destruct Hnot_pn as [H | H]; unfold b1_pi, e2_ni in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct b1 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply Hb1_npi; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - (* general case: b1 + b2 <= e1 + e2 *)
    apply flt_add_mono; try assumption.
    + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_NE b1 b2)) eqn:E; [| reflexivity].
      apply flt_add_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold b1_ni, b2_pi, b1_pi, b2_ni in Hlo;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo;
        simpl in Hlo; rewrite ?orb_true_r in Hlo; discriminate.
    + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_NE e1 e2)) eqn:E; [| reflexivity].
      apply flt_add_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold e1_ni, e2_pi, e1_pi, e2_ni in Hhi;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi;
        simpl in Hhi; rewrite ?orb_true_r in Hhi; discriminate.
Qed.

Theorem add_sound : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (add prec emax Hprec Hmax v1 v2) (flt_add prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax [| b1 e1 n1] [| b2 e2 n2] Hwf1 Hwf2 x y Hx Hy; unfold add.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - apply flt_is_nan_iff in Hy. subst y. destruct x; reflexivity.
  - pose proof Hwf1 as [Hb1 [He1 _]]. pose proof Hwf2 as [Hb2 [He2 _]].
    set (b1_ni := flt_eqb prec emax b1 (flt_neg_inf prec emax)).
    set (e1_ni := flt_eqb prec emax e1 (flt_neg_inf prec emax)).
    set (b1_pi := flt_eqb prec emax b1 (flt_pos_inf prec emax)).
    set (e1_pi := flt_eqb prec emax e1 (flt_pos_inf prec emax)).
    set (b2_ni := flt_eqb prec emax b2 (flt_neg_inf prec emax)).
    set (e2_ni := flt_eqb prec emax e2 (flt_neg_inf prec emax)).
    set (b2_pi := flt_eqb prec emax b2 (flt_pos_inf prec emax)).
    set (e2_pi := flt_eqb prec emax e2 (flt_pos_inf prec emax)).
    destruct ((b1_pi && e2_ni) || (e1_ni && b2_pi)) eqn:Hallnan.
    + unfold gamma in *.
      destruct (flt_is_nan prec emax x) eqn:Hnx; [apply flt_is_nan_iff in Hnx; subst x; reflexivity |].
      destruct (flt_is_nan prec emax y) eqn:Hny; [apply flt_is_nan_iff in Hny; subst y; destruct x; reflexivity |].
      destruct Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
      rewrite orb_true_iff, !andb_true_iff in Hallnan.
      destruct Hallnan as [[Hp1 Hn2] | [Hn1 Hp2]].
      * apply flt_eqb_eq in Hp1; try assumption. apply flt_eqb_eq in Hn2; try assumption. subst b1 e2.
        assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hx1]).
        assert (y = flt_neg_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hy2 | apply flt_neg_inf_le; assumption]).
        subst x y. reflexivity.
      * apply flt_eqb_eq in Hn1; try assumption. apply flt_eqb_eq in Hp2; try assumption. subst e1 b2.
        assert (x = flt_neg_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hx2 | apply flt_neg_inf_le; assumption]).
        assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hy1]).
        subst x y. reflexivity.
    + unfold gamma in *.
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x n1. reflexivity.
      * destruct (flt_is_nan prec emax y) eqn:Hny.
        -- apply flt_is_nan_iff in Hny. subst y n2.
           assert (Hres : flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_NE x (flt_nan prec emax)) = true)
             by (destruct x; reflexivity).
           rewrite Hres. rewrite orb_true_r. reflexivity.
        -- destruct Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
           destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_NE x y)) eqn:Hadd_nan.
           ++ apply flt_add_is_nan_iff in Hadd_nan; try assumption.
              destruct Hadd_nan as [[-> ->] | [-> ->]].
              ** assert (Hb1' : b1 = flt_neg_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hx1 | apply flt_neg_inf_le; assumption]).
                 assert (He2' : e2 = flt_pos_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hy2]).
                 unfold b1_ni, e2_pi. subst b1 e2.
                 rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl).
                 rewrite !orb_true_r, ?orb_true_l. reflexivity.
              ** assert (He1' : e1 = flt_pos_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hx2]).
                 assert (Hb2' : b2 = flt_neg_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hy1 | apply flt_neg_inf_le; assumption]).
                 unfold e1_pi, b2_ni. subst e1 b2.
                 rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl).
                 rewrite !orb_true_r. reflexivity.
           ++ split.
              ** destruct ((b1_ni && b2_pi) || (b1_pi && b2_ni)) eqn:Hlo_inf.
                 --- rewrite orb_true_iff, !andb_true_iff in Hlo_inf.
                     destruct Hlo_inf as [[Hni1 Hpi2] | [Hpi1 Hni2]].
                     +++ apply flt_eqb_eq in Hpi2; try assumption. subst b2.
                         assert (Hy_pi : y = flt_pos_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hy1]).
                         subst y.
                         destruct x as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                     +++ apply flt_eqb_eq in Hpi1; try assumption. subst b1.
                         assert (Hx_pi : x = flt_pos_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hx1]).
                         subst x.
                         destruct y as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                 --- apply flt_add_mono; try assumption.
                     destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_NE b1 b2)) eqn:E; [| reflexivity].
                     apply flt_add_is_nan_iff in E; try assumption.
                     destruct E as [[-> ->] | [-> ->]]; unfold b1_ni, b2_pi, b1_pi, b2_ni in Hlo_inf;
                       rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo_inf;
                       simpl in Hlo_inf; rewrite ?orb_true_r in Hlo_inf; discriminate.
              ** destruct ((e1_ni && e2_pi) || (e1_pi && e2_ni)) eqn:Hhi_inf.
                 --- rewrite orb_true_iff, !andb_true_iff in Hhi_inf.
                     destruct Hhi_inf as [[Hni1 Hpi2] | [Hpi1 Hni2]].
                     +++ apply flt_eqb_eq in Hni1; try assumption. subst e1.
                         assert (Hx_ni : x = flt_neg_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hx2 | apply flt_neg_inf_le; assumption]).
                         subst x.
                         destruct y as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                     +++ apply flt_eqb_eq in Hni2; try assumption. subst e2.
                         assert (Hy_ni : y = flt_neg_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hy2 | apply flt_neg_inf_le; assumption]).
                         subst y.
                         destruct x as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                 --- apply flt_add_mono; try assumption.
                     destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_NE e1 e2)) eqn:E; [| reflexivity].
                     apply flt_add_is_nan_iff in E; try assumption.
                     destruct E as [[-> ->] | [-> ->]]; unfold e1_ni, e2_pi, e1_pi, e2_ni in Hhi_inf;
                       rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi_inf;
                       simpl in Hhi_inf; rewrite ?orb_true_r in Hhi_inf; discriminate.
Qed.

Definition sub (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  add prec emax Hprec Hmax v1 (neg prec emax v2).

Theorem sub_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (sub prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2.
  apply add_wf; [exact H1 | apply neg_wf; assumption].
Qed.

Theorem sub_sound : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (sub prec emax Hprec Hmax v1 v2) (flt_sub prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2 x y Hx Hy.
  rewrite flt_sub_eq_add_neg.
  apply add_sound; [exact H1 | apply neg_wf; assumption | exact Hx | apply neg_sound; assumption].
Qed.

(** ========================================================================= *)
(** Quadrant-splitting helper for [mul] and [div]                             *)
(** ========================================================================= *)

Definition split_sign_bounds (prec emax : Z) (lo hi : flt prec emax)
  : option (flt prec emax * flt prec emax) * option (flt prec emax * flt prec emax) :=
  let neg_p :=
    if flt_sign prec emax lo then Some (lo, flt_min prec emax hi (flt_neg_zero prec emax))
    else None
  in
  let pos_p :=
    if negb (flt_sign prec emax hi) then Some (flt_max prec emax lo (flt_pos_zero prec emax), hi)
    else None
  in
  (neg_p, pos_p).

Lemma split_sign_bounds_wf : forall prec emax (lo hi : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le lo hi ->
  let '(np, pp) := split_sign_bounds prec emax lo hi in
  (forall a b, np = Some (a, b) -> flt_le a b /\ flt_le b (flt_neg_zero prec emax)) /\
  (forall a b, pp = Some (a, b) -> flt_le (flt_pos_zero prec emax) a /\ flt_le a b).
Proof.
  intros prec emax lo hi Hprec Hmax Hle.
  pose proof Hle as [Hlo [Hhi _]].
  unfold split_sign_bounds. split.
  - intros a b Heq. destruct (flt_sign prec emax lo) eqn:Hslo; [| discriminate].
    inversion Heq; subst; clear Heq.
    split.
    + apply flt_le_min; try assumption. apply flt_sign_le_neg_zero; assumption.
    + apply flt_min_le_r; try assumption; reflexivity.
  - intros a b Heq. destruct (flt_sign prec emax hi) eqn:Hshi; simpl in Heq; [discriminate |].
    inversion Heq; subst; clear Heq.
    split.
    + apply flt_max_ge_r; try assumption; reflexivity.
    + apply flt_max_le; try assumption. apply flt_sign_ge_pos_zero; assumption.
Qed.

Lemma split_sign_bounds_cover : forall prec emax (lo hi x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le lo x -> flt_le x hi ->
  let '(np, pp) := split_sign_bounds prec emax lo hi in
  (exists a b, np = Some (a, b) /\ flt_le a x /\ flt_le x b) \/
  (exists a b, pp = Some (a, b) /\ flt_le a x /\ flt_le x b).
Proof.
  intros prec emax lo hi x Hprec Hmax H1 H2.
  pose proof H1 as [Hlo [Hx _]]. pose proof H2 as [_ [Hhi _]].
  unfold split_sign_bounds.
  destruct (flt_sign prec emax x) eqn:Hsx.
  - left.
    assert (Hxz : flt_le x (flt_neg_zero prec emax)) by (apply flt_sign_le_neg_zero; assumption).
    assert (Hslo : flt_sign prec emax lo = true).
    { apply flt_sign_le_neg_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | exact H1 | exact Hxz]. }
    rewrite Hslo.
    exists lo, (flt_min prec emax hi (flt_neg_zero prec emax)).
    split; [reflexivity | split; [exact H1 | apply flt_le_min; assumption]].
  - right.
    assert (Hzx : flt_le (flt_pos_zero prec emax) x) by (apply flt_sign_ge_pos_zero; assumption).
    assert (Hshi : flt_sign prec emax hi = false).
    { apply flt_sign_ge_pos_zero; try assumption.
      eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hzx | exact H2]. }
    rewrite Hshi. simpl.
    exists (flt_max prec emax lo (flt_pos_zero prec emax)), hi.
    split; [reflexivity | split; [apply flt_max_le; assumption | exact H2]].
Qed.

Definition combine_quadrants (prec emax : Z)
  (op_pp : flt prec emax -> flt prec emax -> flt prec emax -> flt prec emax -> fval prec emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  match v1, v2 with
  | FNaN, _ | _, FNaN => FNaN
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      let '(neg1, pos1) := split_sign_bounds prec emax lo1 hi1 in
      let '(neg2, pos2) := split_sign_bounds prec emax lo2 hi2 in
      let q_pp :=
        match pos1, pos2 with
        | Some (a, b), Some (c, d) => Some (op_pp a b c d)
        | _, _ => None
        end
      in
      let q_nn :=
        match neg1, neg2 with
        | Some (a, b), Some (c, d) =>
            Some (op_pp (flt_neg prec emax b) (flt_neg prec emax a)
                        (flt_neg prec emax d) (flt_neg prec emax c))
        | _, _ => None
        end
      in
      let q_np :=
        match neg1, pos2 with
        | Some (a, b), Some (c, d) =>
            Some (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d))
        | _, _ => None
        end
      in
      let q_pn :=
        match pos1, neg2 with
        | Some (a, b), Some (c, d) =>
            Some (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c)))
        | _, _ => None
        end
      in
      let joined :=
        join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn)
      in
      match joined with
      | None => FNaN
      | Some r => if n1 || n2 then add_nan r else r
      end
  end.

Lemma combine_quadrants_wf : forall prec emax op_pp (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  (forall a b c d,
     flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
     flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
     wf (op_pp a b c d)) ->
  wf v1 -> wf v2 ->
  wf (combine_quadrants prec emax op_pp v1 v2).
Proof.
  intros prec emax op_pp [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax Hop_wf Hwf1 Hwf2;
    unfold combine_quadrants; try exact I.
  pose proof (split_sign_bounds_wf prec emax lo1 hi1 Hprec Hmax Hwf1) as Hw1.
  pose proof (split_sign_bounds_wf prec emax lo2 hi2 Hprec Hmax Hwf2) as Hw2.
  destruct (split_sign_bounds prec emax lo1 hi1) as [neg1 pos1].
  destruct (split_sign_bounds prec emax lo2 hi2) as [neg2 pos2].
  destruct Hw1 as [Hn1 Hp1], Hw2 as [Hn2 Hp2].
  assert (Hneg_pos : forall a b,
    flt_le a b -> flt_le b (flt_neg_zero prec emax) ->
    flt_le (flt_pos_zero prec emax) (flt_neg prec emax b) /\
    flt_le (flt_neg prec emax b) (flt_neg prec emax a)).
  { intros a b Hab Hbz. split.
    - change (flt_pos_zero prec emax) with (flt_neg prec emax (flt_neg_zero prec emax)).
      apply flt_neg_antitone; assumption.
    - apply flt_neg_antitone; assumption. }
  assert (Hq_pp : forall v,
    (match pos1, pos2 with Some (a, b), Some (c, d) => Some (op_pp a b c d) | _, _ => None end) = Some v -> wf v).
  { intros v Heq. destruct pos1 as [[a b]|]; destruct pos2 as [[c d]|]; try discriminate.
    inversion Heq; subst.
    destruct (Hp1 a b eq_refl), (Hp2 c d eq_refl). apply Hop_wf; assumption. }
  assert (Hq_nn : forall v,
    (match neg1, neg2 with Some (a, b), Some (c, d) =>
      Some (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)) | _, _ => None end) = Some v -> wf v).
  { intros v Heq. destruct neg1 as [[a b]|]; destruct neg2 as [[c d]|]; try discriminate.
    inversion Heq; subst.
    destruct (Hn1 a b eq_refl) as [H1a H1b], (Hn2 c d eq_refl) as [H2a H2b].
    destruct (Hneg_pos a b H1a H1b), (Hneg_pos c d H2a H2b). apply Hop_wf; assumption. }
  assert (Hq_np : forall v,
    (match neg1, pos2 with Some (a, b), Some (c, d) =>
      Some (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)) | _, _ => None end) = Some v -> wf v).
  { intros v Heq. destruct neg1 as [[a b]|]; destruct pos2 as [[c d]|]; try discriminate.
    inversion Heq; subst.
    destruct (Hn1 a b eq_refl) as [H1a H1b], (Hp2 c d eq_refl).
    destruct (Hneg_pos a b H1a H1b). apply neg_wf; [exact Hprec | exact Hmax | apply Hop_wf; assumption]. }
  assert (Hq_pn : forall v,
    (match pos1, neg2 with Some (a, b), Some (c, d) =>
      Some (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))) | _, _ => None end) = Some v -> wf v).
  { intros v Heq. destruct pos1 as [[a b]|]; destruct neg2 as [[c d]|]; try discriminate.
    inversion Heq; subst.
    destruct (Hp1 a b eq_refl), (Hn2 c d eq_refl) as [H2a H2b].
    destruct (Hneg_pos c d H2a H2b). apply neg_wf; [exact Hprec | exact Hmax | apply Hop_wf; assumption]. }
  match goal with
  | |- wf (match ?J with None => FNaN | Some r => _ end) =>
      destruct J as [r|] eqn:HJ; [| exact I]
  end.
  assert (Hr : wf r).
  { eapply join_opt_wf; [exact Hprec | exact Hmax | | | exact HJ].
    - intros ? Hsub. eapply join_opt_wf; [exact Hprec | exact Hmax | exact Hq_pp | exact Hq_nn | exact Hsub].
    - intros ? Hsub. eapply join_opt_wf; [exact Hprec | exact Hmax | exact Hq_np | exact Hq_pn | exact Hsub]. }
  destruct (n1 || n2); [apply add_nan_wf; exact Hr | exact Hr].
Qed.

Lemma combine_quadrants_sound : forall prec emax f op_pp (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  (forall y, flt_is_nan prec emax (f (flt_nan prec emax) y) = true) ->
  (forall x, flt_is_nan prec emax (f x (flt_nan prec emax)) = true) ->
  (forall x y, f (flt_neg prec emax x) y = flt_neg prec emax (f x y)) ->
  (forall x y, f x (flt_neg prec emax y) = flt_neg prec emax (f x y)) ->
  (forall a b c d,
     flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
     flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
     wf (op_pp a b c d)) ->
  (forall a b c d x y,
     flt_le (flt_pos_zero prec emax) a -> flt_le a x -> flt_le x b ->
     flt_le (flt_pos_zero prec emax) c -> flt_le c y -> flt_le y d ->
     gamma (op_pp a b c d) (f x y)) ->
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (combine_quadrants prec emax op_pp v1 v2) (f x y).
Proof.
  intros prec emax f op_pp [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax
    Hnan_l Hnan_r Hneg_l Hneg_r Hop_wf Hop_sound Hwf1 Hwf2 x y Hx Hy;
    unfold combine_quadrants.
  - apply flt_is_nan_iff in Hx. subst x. apply Hnan_l.
  - apply flt_is_nan_iff in Hx. subst x. apply Hnan_l.
  - apply flt_is_nan_iff in Hy. subst y. apply Hnan_r.
  - pose proof (split_sign_bounds_wf prec emax lo1 hi1 Hprec Hmax Hwf1) as Hw1.
    pose proof (split_sign_bounds_wf prec emax lo2 hi2 Hprec Hmax Hwf2) as Hw2.
    destruct (split_sign_bounds prec emax lo1 hi1) as [neg1 pos1] eqn:Es1.
    destruct (split_sign_bounds prec emax lo2 hi2) as [neg2 pos2] eqn:Es2.
    destruct Hw1 as [Hn1 Hp1], Hw2 as [Hn2 Hp2].
    assert (Hneg_pos : forall a b,
      flt_le a b -> flt_le b (flt_neg_zero prec emax) ->
      flt_le (flt_pos_zero prec emax) (flt_neg prec emax b) /\
      flt_le (flt_neg prec emax b) (flt_neg prec emax a)).
    { intros a b Hab Hbz. split.
      - change (flt_pos_zero prec emax) with (flt_neg prec emax (flt_neg_zero prec emax)).
        apply flt_neg_antitone; assumption.
      - apply flt_neg_antitone; assumption. }
    set (q_pp := match pos1, pos2 with Some (a, b), Some (c, d) => Some (op_pp a b c d) | _, _ => None end).
    set (q_nn := match neg1, neg2 with Some (a, b), Some (c, d) =>
                   Some (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)) | _, _ => None end).
    set (q_np := match neg1, pos2 with Some (a, b), Some (c, d) =>
                   Some (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)) | _, _ => None end).
    set (q_pn := match pos1, neg2 with Some (a, b), Some (c, d) =>
                   Some (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))) | _, _ => None end).
    assert (Hq_pp : forall v, q_pp = Some v -> wf v).
    { intros v Heq. unfold q_pp in Heq. destruct pos1 as [[a b]|]; destruct pos2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hp1 a b eq_refl), (Hp2 c d eq_refl). apply Hop_wf; assumption. }
    assert (Hq_nn : forall v, q_nn = Some v -> wf v).
    { intros v Heq. unfold q_nn in Heq. destruct neg1 as [[a b]|]; destruct neg2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hn1 a b eq_refl) as [H1a H1b], (Hn2 c d eq_refl) as [H2a H2b].
      destruct (Hneg_pos a b H1a H1b), (Hneg_pos c d H2a H2b). apply Hop_wf; assumption. }
    assert (Hq_np : forall v, q_np = Some v -> wf v).
    { intros v Heq. unfold q_np in Heq. destruct neg1 as [[a b]|]; destruct pos2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hn1 a b eq_refl) as [H1a H1b], (Hp2 c d eq_refl).
      destruct (Hneg_pos a b H1a H1b). apply neg_wf; [exact Hprec | exact Hmax | apply Hop_wf; assumption]. }
    assert (Hq_pn : forall v, q_pn = Some v -> wf v).
    { intros v Heq. unfold q_pn in Heq. destruct pos1 as [[a b]|]; destruct neg2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hp1 a b eq_refl), (Hn2 c d eq_refl) as [H2a H2b].
      destruct (Hneg_pos c d H2a H2b). apply neg_wf; [exact Hprec | exact Hmax | apply Hop_wf; assumption]. }
    assert (H12 : forall v, join_opt prec emax q_pp q_nn = Some v -> wf v)
      by (intros; eapply join_opt_wf; [exact Hprec | exact Hmax | exact Hq_pp | exact Hq_nn | eassumption]).
    assert (H34 : forall v, join_opt prec emax q_np q_pn = Some v -> wf v)
      by (intros; eapply join_opt_wf; [exact Hprec | exact Hmax | exact Hq_np | exact Hq_pn | eassumption]).
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    { unfold gamma in Hx. rewrite Hnx in Hx. subst n1.
      apply flt_is_nan_iff in Hnx. subst x.
      destruct (join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn));
        [simpl; apply add_nan_sound; right; apply Hnan_l | apply Hnan_l]. }
    destruct (flt_is_nan prec emax y) eqn:Hny.
    { unfold gamma in Hy. rewrite Hny in Hy. subst n2.
      apply flt_is_nan_iff in Hny. subst y.
      rewrite orb_true_r.
      destruct (join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn));
        [apply add_nan_sound; right; apply Hnan_r | apply Hnan_r]. }
    unfold gamma in Hx, Hy. rewrite Hnx in Hx. rewrite Hny in Hy.
    destruct Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
    pose proof (split_sign_bounds_cover prec emax lo1 hi1 x Hprec Hmax Hx1 Hx2) as Hc1.
    pose proof (split_sign_bounds_cover prec emax lo2 hi2 y Hprec Hmax Hy1 Hy2) as Hc2.
    rewrite Es1 in Hc1. rewrite Es2 in Hc2.
    assert (Hjoined : exists r,
      join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn) = Some r /\
      gamma r (f x y)).
    { destruct Hc1 as [[a [b [Hn1' [Hax Hxb]]]] | [a [b [Hp1' [Hax Hxb]]]]];
      destruct Hc2 as [[c [d [Hn2' [Hcy Hyd]]]] | [c [d [Hp2' [Hcy Hyd]]]]].
      - (* neg * neg -> q_nn *)
        destruct (Hn1 a b Hn1') as [Hab Hbz], (Hn2 c d Hn2') as [Hcd Hdz].
        destruct (Hneg_pos a b Hab Hbz) as [Hnb_pos _], (Hneg_pos c d Hcd Hdz) as [Hnd_pos _].
        assert (Hq : q_nn = Some (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)))
          by (unfold q_nn; rewrite Hn1', Hn2'; reflexivity).
        assert (Hg : gamma (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)) (f x y)).
        { replace (f x y) with (f (flt_neg prec emax x) (flt_neg prec emax y))
            by (rewrite Hneg_l, Hneg_r, flt_neg_invol; reflexivity).
          apply Hop_sound; try assumption; apply flt_neg_antitone; assumption. }
        destruct (join_opt_sound_r prec emax q_pp q_nn _ _ Hprec Hmax Hq_pp Hq_nn Hq Hg) as [r1 [Hr1 Hgr1]].
        eapply join_opt_sound_l; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr1 | exact Hgr1].
      - (* neg * pos -> q_np *)
        destruct (Hn1 a b Hn1') as [Hab Hbz], (Hp2 c d Hp2') as [Hc_pos _].
        destruct (Hneg_pos a b Hab Hbz) as [Hnb_pos Hnb_na].
        assert (Hq : q_np = Some (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)))
          by (unfold q_np; rewrite Hn1', Hp2'; reflexivity).
        assert (Hg : gamma (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)) (f x y)).
        { replace (f x y) with (flt_neg prec emax (f (flt_neg prec emax x) y))
            by (rewrite Hneg_l, flt_neg_invol; reflexivity).
          apply neg_sound; [exact Hprec | exact Hmax | apply Hop_wf; try assumption; eapply flt_le_trans; eassumption |].
          apply Hop_sound; try assumption; apply flt_neg_antitone; assumption. }
        destruct (join_opt_sound_l prec emax q_np q_pn _ _ Hprec Hmax Hq_np Hq_pn Hq Hg) as [r2 [Hr2 Hgr2]].
        eapply join_opt_sound_r; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr2 | exact Hgr2].
      - (* pos * neg -> q_pn *)
        destruct (Hp1 a b Hp1') as [Ha_pos _], (Hn2 c d Hn2') as [Hcd Hdz].
        destruct (Hneg_pos c d Hcd Hdz) as [Hnd_pos Hnd_nc].
        assert (Hq : q_pn = Some (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))))
          by (unfold q_pn; rewrite Hp1', Hn2'; reflexivity).
        assert (Hg : gamma (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))) (f x y)).
        { replace (f x y) with (flt_neg prec emax (f x (flt_neg prec emax y)))
            by (rewrite Hneg_r, flt_neg_invol; reflexivity).
          apply neg_sound; [exact Hprec | exact Hmax | apply Hop_wf; try assumption; eapply flt_le_trans; eassumption |].
          apply Hop_sound; try assumption; apply flt_neg_antitone; assumption. }
        destruct (join_opt_sound_r prec emax q_np q_pn _ _ Hprec Hmax Hq_np Hq_pn Hq Hg) as [r2 [Hr2 Hgr2]].
        eapply join_opt_sound_r; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr2 | exact Hgr2].
      - (* pos * pos -> q_pp *)
        destruct (Hp1 a b Hp1') as [Ha_pos _], (Hp2 c d Hp2') as [Hc_pos _].
        assert (Hq : q_pp = Some (op_pp a b c d)) by (unfold q_pp; rewrite Hp1', Hp2'; reflexivity).
        assert (Hg : gamma (op_pp a b c d) (f x y)) by (apply Hop_sound; assumption).
        destruct (join_opt_sound_l prec emax q_pp q_nn _ _ Hprec Hmax Hq_pp Hq_nn Hq Hg) as [r1 [Hr1 Hgr1]].
        eapply join_opt_sound_l; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr1 | exact Hgr1]. }
    destruct Hjoined as [r [Hr Hgr]].
    rewrite Hr. destruct (n1 || n2); [apply add_nan_sound; left; exact Hgr | exact Hgr].
Qed.

(** ========================================================================= *)
(** 10. Multiplication ([mul]) via quadrant splitting                         *)
(** ========================================================================= *)

Lemma flt_mul_pos_is_nan_iff : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) x ->
  flt_le (flt_pos_zero prec emax) y ->
  (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m x y) = true <->
   ((x = flt_pos_zero prec emax /\ y = flt_pos_inf prec emax) \/
    (x = flt_pos_inf prec emax /\ y = flt_pos_zero prec emax))).
Proof.
  intros prec emax Hprec Hmax m x y Hpx Hpy.
  pose proof Hpx as [_ [Hnx _]]. pose proof Hpy as [_ [Hny _]].
  assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
  destruct x as [[] | [] | | [] mx ex Hx]; destruct y as [[] | [] | | [] my ey Hy];
    cbn [flt_sign Bsign flt_is_nan] in Hnx, Hny, Hsx, Hsy; try discriminate;
    try (cbn [flt_mul Bmult flt_is_nan]; split; intro H; try discriminate; try reflexivity;
         try (left; split; reflexivity); try (right; split; reflexivity);
         destruct H as [[H1 H2] | [H1 H2]]; unfold flt_pos_zero, flt_zero, flt_pos_inf, flt_inf in *; discriminate).
  split; [| intros [[H1 _] | [H1 _]]; unfold flt_pos_zero, flt_zero, flt_pos_inf, flt_inf in *; discriminate].
  intro Hn. unfold flt_mul in Hn. exfalso.
  pose proof (Bmult_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m
                (B754_finite false mx ex Hx) (B754_finite false my ey Hy)) as Hc.
  cbn [is_finite andb] in Hc.
  destruct (Rlt_bool (Rabs (Generic_fmt.round radix2 (SpecFloat.fexp prec emax) (round_mode m)
               (B2R (B754_finite false mx ex Hx) * B2R (B754_finite false my ey Hy))))
             (bpow radix2 emax)).
  - destruct Hc as [_ [Hf _]].
    set (r := @Bmult prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m
                (B754_finite false mx ex Hx) (B754_finite false my ey Hy)) in *.
    destruct r; simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hc.
    rewrite Hc in Hn.
    destruct (overflow_to_inf m _); [discriminate | destruct (xorb _ _); discriminate].
Qed.

Definition mul_pp (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (a b c d : flt prec emax) : fval prec emax :=
  let a_z := flt_eqb prec emax a (flt_pos_zero prec emax) in
  let b_z := flt_eqb prec emax b (flt_pos_zero prec emax) in
  let a_i := flt_eqb prec emax a (flt_pos_inf prec emax) in
  let b_i := flt_eqb prec emax b (flt_pos_inf prec emax) in
  let c_z := flt_eqb prec emax c (flt_pos_zero prec emax) in
  let d_z := flt_eqb prec emax d (flt_pos_zero prec emax) in
  let c_i := flt_eqb prec emax c (flt_pos_inf prec emax) in
  let d_i := flt_eqb prec emax d (flt_pos_inf prec emax) in
  if (b_z && c_i) || (a_i && d_z) then FNaN
  else
    let hn := (a_z && d_i) || (b_i && c_z) in
    let lo :=
      if b_z || d_z then flt_pos_zero prec emax
      else if a_i || c_i then flt_pos_inf prec emax
      else flt_mul prec emax Hprec Hmax mode_NE a c
    in
    let hi :=
      if b_z || d_z then flt_pos_zero prec emax
      else if a_i || c_i then flt_pos_inf prec emax
      else flt_mul prec emax Hprec Hmax mode_NE b d
    in
    FItv lo hi hn.

Lemma mul_pp_wf : forall prec emax Hprec Hmax (a b c d : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
  wf (mul_pp prec emax Hprec Hmax a b c d).
Proof.
  intros prec emax Hprec Hmax a b c d Hpa Hab Hpc Hcd.
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hab]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcd]).
  unfold mul_pp, wf.
  destruct (flt_eqb prec emax b (flt_pos_zero prec emax)) eqn:Ebz;
  destruct (flt_eqb prec emax d (flt_pos_zero prec emax)) eqn:Edz;
  destruct (flt_eqb prec emax a (flt_pos_inf prec emax)) eqn:Eai;
  destruct (flt_eqb prec emax c (flt_pos_inf prec emax)) eqn:Eci;
    simpl;
    try (apply flt_le_refl; try assumption; reflexivity);
    try exact I.
  - (* none of b=0, d=0, a=+inf, c=+inf *)
    apply flt_mul_pos_mono; try assumption.
    + destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_NE a c)) eqn:E; [| reflexivity].
      apply flt_mul_pos_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]];
        rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
    + destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_NE b d)) eqn:E; [| reflexivity].
      apply flt_mul_pos_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]];
        rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
Qed.

Lemma mul_pp_sound : forall prec emax Hprec Hmax (a b c d x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a x -> flt_le x b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c y -> flt_le y d ->
  gamma (mul_pp prec emax Hprec Hmax a b c d) (flt_mul prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax a b c d x y Hpa Hax Hxb Hpc Hcy Hyd.
  assert (Hpx : flt_le (flt_pos_zero prec emax) x) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hax]).
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx | exact Hxb]).
  assert (Hpy : flt_le (flt_pos_zero prec emax) y) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcy]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy | exact Hyd]).
  pose proof Hpx as [_ [Hnx _]]. pose proof Hpy as [_ [Hny _]].
  pose proof Hpb as [_ [Hnb _]]. pose proof Hpd as [_ [Hnd _]].
  pose proof Hpa as [_ [Hna _]]. pose proof Hpc as [_ [Hnc _]].
  unfold mul_pp.
  set (a_z := flt_eqb prec emax a (flt_pos_zero prec emax)).
  set (b_z := flt_eqb prec emax b (flt_pos_zero prec emax)).
  set (a_i := flt_eqb prec emax a (flt_pos_inf prec emax)).
  set (b_i := flt_eqb prec emax b (flt_pos_inf prec emax)).
  set (c_z := flt_eqb prec emax c (flt_pos_zero prec emax)).
  set (d_z := flt_eqb prec emax d (flt_pos_zero prec emax)).
  set (c_i := flt_eqb prec emax c (flt_pos_inf prec emax)).
  set (d_i := flt_eqb prec emax d (flt_pos_inf prec emax)).
  destruct ((b_z && c_i) || (a_i && d_z)) eqn:Hall.
  - rewrite orb_true_iff, !andb_true_iff in Hall.
    destruct Hall as [[Hbz Hci] | [Hai Hdz]].
    + apply flt_eqb_eq in Hbz; try assumption. apply flt_eqb_eq in Hci; try assumption. subst b c.
      assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]).
      subst x y. reflexivity.
    + apply flt_eqb_eq in Hai; try assumption. apply flt_eqb_eq in Hdz; try assumption. subst a d.
      assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]).
      assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      subst x y. reflexivity.
  - unfold gamma.
    destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_NE x y)) eqn:Hmn.
    + apply flt_mul_pos_is_nan_iff in Hmn; try assumption.
      destruct Hmn as [[-> ->] | [-> ->]].
      * assert (a = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        assert (d = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hyd]).
        unfold a_z, d_i. subst a d.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl). reflexivity.
      * assert (b = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hxb]).
        assert (c = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        unfold b_i, c_z. subst b c.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl), orb_true_r. reflexivity.
    + destruct (b_z || d_z) eqn:Hz.
      * rewrite orb_true_iff in Hz. destruct Hz as [Hbz | Hdz].
        -- apply flt_eqb_eq in Hbz; try assumption. subst b.
           assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst x.
           assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
           destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
             split; apply flt_le_refl; try assumption; reflexivity.
        -- apply flt_eqb_eq in Hdz; try assumption. subst d.
           assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst y.
           assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
           destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
             split; apply flt_le_refl; try assumption; reflexivity.
      * destruct (a_i || c_i) eqn:Hi.
        -- rewrite orb_true_iff in Hi. destruct Hi as [Hai | Hci].
           ++ apply flt_eqb_eq in Hai; try assumption. subst a.
              assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]). subst x.
              assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
              destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
                split; apply flt_le_refl; try assumption; reflexivity.
           ++ apply flt_eqb_eq in Hci; try assumption. subst c.
              assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]). subst y.
              assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
              destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
                split; apply flt_le_refl; try assumption; reflexivity.
        -- rewrite orb_false_iff in Hz, Hi. destruct Hz as [Hbz Hdz], Hi as [Hai Hci].
           split; apply flt_mul_pos_mono; try assumption.
           ++ destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_NE a c)) eqn:E; [| reflexivity].
              apply flt_mul_pos_is_nan_iff in E; try assumption.
              destruct E as [[-> ->] | [-> ->]]; unfold a_i, c_i in *;
                rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
           ++ destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_NE b d)) eqn:E; [| reflexivity].
              apply flt_mul_pos_is_nan_iff in E; try assumption.
              destruct E as [[-> ->] | [-> ->]]; unfold b_z, d_z in *;
                rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
Qed.

Definition mul (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  combine_quadrants prec emax (mul_pp prec emax Hprec Hmax) v1 v2.

Theorem mul_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (mul prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2.
  apply combine_quadrants_wf; [exact Hprec | exact Hmax | apply mul_pp_wf | exact H1 | exact H2].
Qed.

Theorem mul_sound : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (mul prec emax Hprec Hmax v1 v2) (flt_mul prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2 x y Hx Hy.
  apply combine_quadrants_sound;
    [exact Hprec | exact Hmax
    | intros; reflexivity
    | intros z; destruct z; reflexivity
    | apply flt_mul_neg_l
    | apply flt_mul_neg_r
    | apply mul_pp_wf
    | apply mul_pp_sound
    | exact H1 | exact H2 | exact Hx | exact Hy].
Qed.

(** ========================================================================= *)
(** 11. Division ([div]) via quadrant splitting                               *)
(** ========================================================================= *)

Lemma flt_div_pos_is_nan_iff : forall prec emax Hprec Hmax m (x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) x ->
  flt_le (flt_pos_zero prec emax) y ->
  (flt_is_nan prec emax (flt_div prec emax Hprec Hmax m x y) = true <->
   ((x = flt_pos_zero prec emax /\ y = flt_pos_zero prec emax) \/
    (x = flt_pos_inf prec emax /\ y = flt_pos_inf prec emax))).
Proof.
  intros prec emax Hprec Hmax m x y Hpx Hpy.
  pose proof Hpx as [_ [Hnx _]]. pose proof Hpy as [_ [Hny _]].
  assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
  destruct x as [[] | [] | | [] mx ex Hx]; destruct y as [[] | [] | | [] my ey Hy];
    cbn [flt_sign Bsign flt_is_nan] in Hnx, Hny, Hsx, Hsy; try discriminate;
    try (cbn [flt_div Bdiv flt_is_nan]; split; intro H; try discriminate; try reflexivity;
         try (left; split; reflexivity); try (right; split; reflexivity);
         destruct H as [[H1 H2] | [H1 H2]]; unfold flt_pos_zero, flt_zero, flt_pos_inf, flt_inf in *; discriminate).
  split; [| intros [[H1 _] | [H1 _]]; unfold flt_pos_zero, flt_zero, flt_pos_inf, flt_inf in *; discriminate].
  intro Hn. unfold flt_div in Hn. exfalso.
  assert (Hy_nz : B2R (B754_finite false my ey Hy) <> 0%R).
  { intro H0. apply B2R_zero_iff in H0; [destruct H0; discriminate | reflexivity]. }
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hprec)
                (prec_lt_emax_of_lt prec emax Hmax) m
                (B754_finite false mx ex Hx) (B754_finite false my ey Hy) Hy_nz) as Hc.
  cbn [is_finite] in Hc.
  destruct (Rlt_bool (Rabs (Generic_fmt.round radix2 (SpecFloat.fexp prec emax) (round_mode m)
               (B2R (B754_finite false mx ex Hx) / B2R (B754_finite false my ey Hy))))
             (bpow radix2 emax)).
  - destruct Hc as [_ [Hf _]].
    set (r := @Bdiv prec emax (prec_gt_0_of_gt_1 prec Hprec) (prec_lt_emax_of_lt prec emax Hmax) m
                (B754_finite false mx ex Hx) (B754_finite false my ey Hy)) in *.
    destruct r; simpl in *; congruence.
  - apply binary_overflow_eq with (Hprec := Hprec) (Hmax := Hmax) in Hc.
    rewrite Hc in Hn.
    destruct (overflow_to_inf m _); [discriminate | destruct (xorb _ _); discriminate].
Qed.

Definition div_pp (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (a b c d : flt prec emax) : fval prec emax :=
  let a_z := flt_eqb prec emax a (flt_pos_zero prec emax) in
  let b_z := flt_eqb prec emax b (flt_pos_zero prec emax) in
  let a_i := flt_eqb prec emax a (flt_pos_inf prec emax) in
  let b_i := flt_eqb prec emax b (flt_pos_inf prec emax) in
  let c_z := flt_eqb prec emax c (flt_pos_zero prec emax) in
  let d_z := flt_eqb prec emax d (flt_pos_zero prec emax) in
  let c_i := flt_eqb prec emax c (flt_pos_inf prec emax) in
  let d_i := flt_eqb prec emax d (flt_pos_inf prec emax) in
  if (b_z && d_z) || (a_i && c_i) then FNaN
  else
    let hn := (a_z && c_z) || (b_i && d_i) in
    let lo :=
      if (a_z && d_z) || (a_i && d_i) then flt_pos_inf prec emax
      else flt_div prec emax Hprec Hmax mode_NE a d
    in
    let hi :=
      if (b_z && c_z) || (b_i && c_i) then flt_pos_zero prec emax
      else flt_div prec emax Hprec Hmax mode_NE b c
    in
    FItv lo hi hn.

Lemma div_pp_wf : forall prec emax Hprec Hmax (a b c d : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
  wf (div_pp prec emax Hprec Hmax a b c d).
Proof.
  intros prec emax Hprec Hmax a b c d Hpa Hab Hpc Hcd.
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hab]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcd]).
  pose proof Hpa as [_ [Hna _]]. pose proof Hpb as [_ [Hnb _]].
  pose proof Hpc as [_ [Hnc _]]. pose proof Hpd as [_ [Hnd _]].
  assert (Hsb : flt_sign prec emax b = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsc : flt_sign prec emax c = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsa : flt_sign prec emax a = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsd : flt_sign prec emax d = false) by (apply flt_sign_ge_pos_zero; assumption).
  unfold div_pp, wf.
  set (a_z := flt_eqb prec emax a (flt_pos_zero prec emax)).
  set (b_z := flt_eqb prec emax b (flt_pos_zero prec emax)).
  set (a_i := flt_eqb prec emax a (flt_pos_inf prec emax)).
  set (b_i := flt_eqb prec emax b (flt_pos_inf prec emax)).
  set (c_z := flt_eqb prec emax c (flt_pos_zero prec emax)).
  set (d_z := flt_eqb prec emax d (flt_pos_zero prec emax)).
  set (c_i := flt_eqb prec emax c (flt_pos_inf prec emax)).
  set (d_i := flt_eqb prec emax d (flt_pos_inf prec emax)).
  destruct ((b_z && d_z) || (a_i && c_i)) eqn:Hall; [exact I |].
  rewrite orb_false_iff, !andb_false_iff in Hall.
  destruct Hall as [Hnot_zz Hnot_ii].
  destruct ((a_z && d_z) || (a_i && d_i)) eqn:Hlo;
  destruct ((b_z && c_z) || (b_i && c_i)) eqn:Hhi.
  - (* impossible: lo = +inf and hi = +0.0 *)
    exfalso.
    rewrite orb_true_iff, !andb_true_iff in Hlo, Hhi.
    destruct Hlo as [[Haz Hdz] | [Hai Hdi]]; destruct Hhi as [[Hbz Hcz] | [Hbi Hci]].
    + destruct Hnot_zz; congruence.
    + apply flt_eqb_eq in Hdz; try assumption. apply flt_eqb_eq in Hci; try assumption. subst d c.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_pos_zero prec emax) Hprec Hmax eq_refl) Hcd) as Heq.
      unfold flt_pos_inf, flt_pos_zero, flt_inf, flt_zero in Heq. discriminate.
    + apply flt_eqb_eq in Hai; try assumption. apply flt_eqb_eq in Hbz; try assumption. subst a b.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_pos_zero prec emax) Hprec Hmax eq_refl) Hab) as Heq.
      unfold flt_pos_inf, flt_pos_zero, flt_inf, flt_zero in Heq. discriminate.
    + destruct Hnot_ii; congruence.
  - (* lo = +inf, hi = b / c -> show b / c = +inf *)
    rewrite orb_true_iff, !andb_true_iff in Hlo.
    destruct Hlo as [[Haz Hdz] | [Hai Hdi]].
    + apply flt_eqb_eq in Hdz; try assumption. subst d.
      assert (Hc_eq : c = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst c.
      assert (Hb_nz : b <> flt_pos_zero prec emax).
      { intro Heq. subst b.
        destruct Hnot_zz as [H | H]; unfold b_z, d_z in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct b as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Hb_nz; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in Hai; try assumption. subst a.
      assert (Hb_eq : b = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hab]). subst b.
      assert (Hc_ni : c <> flt_pos_inf prec emax).
      { intro Heq. subst c.
        destruct Hnot_ii as [H | H]; unfold a_i, c_i in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct c as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Hc_ni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - (* lo = a / d, hi = +0.0 -> show a / d = +0.0 *)
    rewrite orb_true_iff, !andb_true_iff in Hhi.
    destruct Hhi as [[Hbz Hcz] | [Hbi Hci]].
    + apply flt_eqb_eq in Hbz; try assumption. subst b.
      assert (Ha_eq : a = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst a.
      assert (Hd_nz : d <> flt_pos_zero prec emax).
      { intro Heq. subst d.
        destruct Hnot_zz as [H | H]; unfold b_z, d_z in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct d as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Hd_nz; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in Hci; try assumption. subst c.
      assert (Hd_eq : d = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcd]). subst d.
      assert (Ha_ni : a <> flt_pos_inf prec emax).
      { intro Heq. subst a.
        destruct Hnot_ii as [H | H]; unfold a_i, c_i in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct a as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Ha_ni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - (* general case: a / d <= b / c *)
    apply flt_div_pos_mono; try assumption.
    + destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_NE a d)) eqn:E; [| reflexivity].
      apply flt_div_pos_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold a_z, d_z, a_i, d_i in Hlo;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo;
        simpl in Hlo; rewrite ?orb_true_r in Hlo; discriminate.
    + destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_NE b c)) eqn:E; [| reflexivity].
      apply flt_div_pos_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold b_z, c_z, b_i, c_i in Hhi;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi;
        simpl in Hhi; rewrite ?orb_true_r in Hhi; discriminate.
Qed.

Lemma div_pp_sound : forall prec emax Hprec Hmax (a b c d x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a x -> flt_le x b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c y -> flt_le y d ->
  gamma (div_pp prec emax Hprec Hmax a b c d) (flt_div prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax a b c d x y Hpa Hax Hxb Hpc Hcy Hyd.
  assert (Hpx : flt_le (flt_pos_zero prec emax) x) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hax]).
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx | exact Hxb]).
  assert (Hpy : flt_le (flt_pos_zero prec emax) y) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcy]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy | exact Hyd]).
  pose proof Hpx as [_ [Hnx _]]. pose proof Hpy as [_ [Hny _]].
  pose proof Hpb as [_ [Hnb _]]. pose proof Hpd as [_ [Hnd _]].
  pose proof Hpa as [_ [Hna _]]. pose proof Hpc as [_ [Hnc _]].
  assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
  unfold div_pp.
  set (a_z := flt_eqb prec emax a (flt_pos_zero prec emax)).
  set (b_z := flt_eqb prec emax b (flt_pos_zero prec emax)).
  set (a_i := flt_eqb prec emax a (flt_pos_inf prec emax)).
  set (b_i := flt_eqb prec emax b (flt_pos_inf prec emax)).
  set (c_z := flt_eqb prec emax c (flt_pos_zero prec emax)).
  set (d_z := flt_eqb prec emax d (flt_pos_zero prec emax)).
  set (c_i := flt_eqb prec emax c (flt_pos_inf prec emax)).
  set (d_i := flt_eqb prec emax d (flt_pos_inf prec emax)).
  destruct ((b_z && d_z) || (a_i && c_i)) eqn:Hall.
  - rewrite orb_true_iff, !andb_true_iff in Hall.
    destruct Hall as [[Hbz Hdz] | [Hai Hci]].
    + apply flt_eqb_eq in Hbz; try assumption. apply flt_eqb_eq in Hdz; try assumption. subst b d.
      assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      subst x y. reflexivity.
    + apply flt_eqb_eq in Hai; try assumption. apply flt_eqb_eq in Hci; try assumption. subst a c.
      assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]).
      assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]).
      subst x y. reflexivity.
  - unfold gamma.
    destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_NE x y)) eqn:Hdn.
    + apply flt_div_pos_is_nan_iff in Hdn; try assumption.
      destruct Hdn as [[-> ->] | [-> ->]].
      * assert (a = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        assert (c = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        unfold a_z, c_z. subst a c.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl). reflexivity.
      * assert (b = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hxb]).
        assert (d = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hyd]).
        unfold b_i, d_i. subst b d.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl), orb_true_r. reflexivity.
    + split.
      * destruct ((a_z && d_z) || (a_i && d_i)) eqn:Hlo.
        -- rewrite orb_true_iff, !andb_true_iff in Hlo.
           destruct Hlo as [[Haz Hdz] | [Hai Hdi]].
           ++ apply flt_eqb_eq in Hdz; try assumption. subst d.
              assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst y.
              destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
           ++ apply flt_eqb_eq in Hai; try assumption. subst a.
              assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]). subst x.
              destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
        -- apply flt_div_pos_mono; try assumption.
           destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_NE a d)) eqn:E; [| reflexivity].
           apply flt_div_pos_is_nan_iff in E; try assumption.
           destruct E as [[-> ->] | [-> ->]]; unfold a_z, d_z, a_i, d_i in Hlo;
             rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo;
             simpl in Hlo; rewrite ?orb_true_r in Hlo; discriminate.
      * destruct ((b_z && c_z) || (b_i && c_i)) eqn:Hhi.
        -- rewrite orb_true_iff, !andb_true_iff in Hhi.
           destruct Hhi as [[Hbz Hcz] | [Hbi Hci]].
           ++ apply flt_eqb_eq in Hbz; try assumption. subst b.
              assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst x.
              destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
           ++ apply flt_eqb_eq in Hci; try assumption. subst c.
              assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]). subst y.
              destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
        -- apply flt_div_pos_mono; try assumption.
           destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_NE b c)) eqn:E; [| reflexivity].
           apply flt_div_pos_is_nan_iff in E; try assumption.
           destruct E as [[-> ->] | [-> ->]]; unfold b_z, c_z, b_i, c_i in Hhi;
             rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi;
             simpl in Hhi; rewrite ?orb_true_r in Hhi; discriminate.
Qed.

Definition div (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  combine_quadrants prec emax (div_pp prec emax Hprec Hmax) v1 v2.

Theorem div_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (div prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2.
  apply combine_quadrants_wf; [exact Hprec | exact Hmax | apply div_pp_wf | exact H1 | exact H2].
Qed.

Theorem div_sound : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (div prec emax Hprec Hmax v1 v2) (flt_div prec emax Hprec Hmax mode_NE x y).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2 x y Hx Hy.
  apply combine_quadrants_sound;
    [exact Hprec | exact Hmax
    | intros; reflexivity
    | intros z; destruct z; reflexivity
    | apply flt_div_neg_l
    | apply flt_div_neg_r
    | apply div_pp_wf
    | apply div_pp_sound
    | exact H1 | exact H2 | exact Hx | exact Hy].
Qed.

(** ========================================================================= *)
(** 12. Outward-rounded arithmetic ([sqrt_outward], [add_outward],            *)
(**     [sub_outward], [mul_outward], [div_outward]) for [Long_Double]/[Real] *)
(**     Sound for EVERY IEEE-754 rounding mode [m] via [mode_DN] / [mode_UP]. *)
(** ========================================================================= *)

Definition sqrt_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi hn =>
      if flt_ltb prec emax hi (flt_neg_zero prec emax) then FNaN
      else
        let hn' := hn || flt_ltb prec emax lo (flt_neg_zero prec emax) in
        let lo' := flt_max prec emax lo (flt_neg_zero prec emax) in
        FItv (flt_sqrt prec emax Hprec Hmax mode_DN lo')
             (flt_sqrt prec emax Hprec Hmax mode_UP hi) hn'
  end.

Theorem sqrt_outward_wf : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v -> wf (sqrt_outward prec emax Hprec Hmax v).
Proof.
  intros prec emax Hprec Hmax [| lo hi hn] Hwf; unfold sqrt_outward, wf in *; [exact I |].
  pose proof Hwf as [Hlo [Hhi _]].
  destruct (flt_ltb prec emax hi (flt_neg_zero prec emax)) eqn:Hlt; [exact I |].
  assert (Hnz_hi : flt_le (flt_neg_zero prec emax) hi).
  { destruct (flt_le_total prec emax (flt_neg_zero prec emax) hi Hprec Hmax eq_refl Hhi) as [H | H]; [exact H |].
    apply flt_le_rank_iff in H; try assumption.
    apply flt_le_rank_iff; try assumption.
    destruct (Z.eq_dec (flt_rank prec emax hi) (flt_rank prec emax (flt_neg_zero prec emax))) as [Heq | Hneq].
    - repeat split; try assumption; lia.
    - exfalso.
      assert (Hlt' : flt_lt hi (flt_neg_zero prec emax)).
      { apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
      apply flt_ltb_lt in Hlt'; try assumption; [congruence | reflexivity]. }
  apply flt_sqrt_mode_le; [left; reflexivity | |].
  - apply flt_max_ge_r; try assumption; reflexivity.
  - apply flt_max_le; assumption.
Qed.

Theorem sqrt_outward_sound : forall prec emax Hprec Hmax m (v : fval prec emax),
  wf v ->
  forall x, gamma v x ->
  gamma (sqrt_outward prec emax Hprec Hmax v) (flt_sqrt prec emax Hprec Hmax m x).
Proof.
  intros prec emax Hprec Hmax m [| lo hi hn] Hwf x Hx; unfold sqrt_outward, gamma in *.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - pose proof Hwf as [Hlo [Hhi _]].
    destruct (flt_ltb prec emax hi (flt_neg_zero prec emax)) eqn:Hlt.
    + apply flt_ltb_lt in Hlt; try assumption; [| reflexivity].
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x. reflexivity.
      * destruct Hx as [_ H2].
        assert (Hlt_x : flt_lt x (flt_neg_zero prec emax)).
        { apply flt_le_rank_iff in H2; try assumption.
          apply flt_lt_rank_iff in Hlt; try assumption.
          apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
        rewrite flt_sqrt_neg_is_nan by exact Hlt_x. reflexivity.
    + destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x. subst hn. reflexivity.
      * destruct Hx as [H1 H2].
        destruct (flt_ltb prec emax x (flt_neg_zero prec emax)) eqn:Hlx.
        -- apply flt_ltb_lt in Hlx; try assumption; [| reflexivity].
           rewrite flt_sqrt_neg_is_nan by exact Hlx. simpl.
           assert (Hlt_lo : flt_lt lo (flt_neg_zero prec emax)).
           { apply flt_le_rank_iff in H1; try assumption.
             apply flt_lt_rank_iff in Hlx; try assumption.
             apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
           apply flt_ltb_lt in Hlt_lo; try assumption; [| reflexivity].
           rewrite Hlt_lo, orb_true_r. reflexivity.
        -- assert (Hnz_x : flt_le (flt_neg_zero prec emax) x).
           { destruct (flt_le_total prec emax (flt_neg_zero prec emax) x Hprec Hmax eq_refl Hnx) as [H | H]; [exact H |].
             apply flt_le_rank_iff in H; try assumption.
             apply flt_le_rank_iff; try assumption.
             destruct (Z.eq_dec (flt_rank prec emax x) (flt_rank prec emax (flt_neg_zero prec emax))) as [Heq | Hneq].
             - repeat split; try assumption; lia.
             - exfalso.
               assert (Hlt' : flt_lt x (flt_neg_zero prec emax)).
               { apply flt_lt_rank_iff; try assumption. repeat split; try assumption; lia. }
               apply flt_ltb_lt in Hlt'; try assumption; [congruence | reflexivity]. }
           assert (Hlo'_le : flt_le (flt_max prec emax lo (flt_neg_zero prec emax)) x)
             by (apply flt_max_le; assumption).
           assert (Hnz_lo' : flt_le (flt_neg_zero prec emax) (flt_max prec emax lo (flt_neg_zero prec emax)))
             by (apply flt_max_ge_r; try assumption; reflexivity).
           assert (Hsq_le1 : flt_le (flt_sqrt prec emax Hprec Hmax mode_DN (flt_max prec emax lo (flt_neg_zero prec emax)))
                                    (flt_sqrt prec emax Hprec Hmax m x))
             by (apply flt_sqrt_mode_le; [left; reflexivity | exact Hnz_lo' | exact Hlo'_le]).
           assert (Hsq_le2 : flt_le (flt_sqrt prec emax Hprec Hmax m x)
                                    (flt_sqrt prec emax Hprec Hmax mode_UP hi))
             by (apply flt_sqrt_mode_le; [right; reflexivity | exact Hnz_x | exact H2]).
           destruct Hsq_le1 as [_ [Hnsq _]]. rewrite Hnsq.
           split; [apply flt_sqrt_mode_le; [left; reflexivity | exact Hnz_lo' | exact Hlo'_le]
                  | exact Hsq_le2].
Qed.

Definition add_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  match v1, v2 with
  | FNaN, _ | _, FNaN => FNaN
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      let b1_ni := flt_eqb prec emax b1 (flt_neg_inf prec emax) in
      let e1_ni := flt_eqb prec emax e1 (flt_neg_inf prec emax) in
      let b1_pi := flt_eqb prec emax b1 (flt_pos_inf prec emax) in
      let e1_pi := flt_eqb prec emax e1 (flt_pos_inf prec emax) in
      let b2_ni := flt_eqb prec emax b2 (flt_neg_inf prec emax) in
      let e2_ni := flt_eqb prec emax e2 (flt_neg_inf prec emax) in
      let b2_pi := flt_eqb prec emax b2 (flt_pos_inf prec emax) in
      let e2_pi := flt_eqb prec emax e2 (flt_pos_inf prec emax) in
      if (b1_pi && e2_ni) || (e1_ni && b2_pi) then FNaN
      else
        let hn := n1 || n2 || (b1_ni && e2_pi) || (e1_pi && b2_ni) in
        let lo :=
          if (b1_ni && b2_pi) || (b1_pi && b2_ni) then flt_pos_inf prec emax
          else flt_add prec emax Hprec Hmax mode_DN b1 b2
        in
        let hi :=
          if (e1_ni && e2_pi) || (e1_pi && e2_ni) then flt_neg_inf prec emax
          else flt_add prec emax Hprec Hmax mode_UP e1 e2
        in
        FItv lo hi hn
  end.

Theorem add_outward_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (add_outward prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax [| b1 e1 n1] [| b2 e2 n2] Hwf1 Hwf2;
    unfold add_outward, wf in *; try exact I.
  pose proof Hwf1 as [Hb1 [He1 _]]. pose proof Hwf2 as [Hb2 [He2 _]].
  set (b1_ni := flt_eqb prec emax b1 (flt_neg_inf prec emax)).
  set (e1_ni := flt_eqb prec emax e1 (flt_neg_inf prec emax)).
  set (b1_pi := flt_eqb prec emax b1 (flt_pos_inf prec emax)).
  set (e1_pi := flt_eqb prec emax e1 (flt_pos_inf prec emax)).
  set (b2_ni := flt_eqb prec emax b2 (flt_neg_inf prec emax)).
  set (e2_ni := flt_eqb prec emax e2 (flt_neg_inf prec emax)).
  set (b2_pi := flt_eqb prec emax b2 (flt_pos_inf prec emax)).
  set (e2_pi := flt_eqb prec emax e2 (flt_pos_inf prec emax)).
  destruct ((b1_pi && e2_ni) || (e1_ni && b2_pi)) eqn:Hall; [exact I |].
  rewrite orb_false_iff, !andb_false_iff in Hall.
  destruct Hall as [Hnot_pn Hnot_np].
  destruct ((b1_ni && b2_pi) || (b1_pi && b2_ni)) eqn:Hlo;
  destruct ((e1_ni && e2_pi) || (e1_pi && e2_ni)) eqn:Hhi.
  - exfalso. rewrite orb_true_iff, !andb_true_iff in Hlo, Hhi.
    destruct Hlo as [[Hb1n Hb2p] | [Hb1p Hb2n]]; destruct Hhi as [[He1n He2p] | [He1p He2n]].
    + destruct Hnot_np; congruence.
    + apply flt_eqb_eq in Hb2p; try assumption. apply flt_eqb_eq in He2n; try assumption. subst b2 e2.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_neg_inf prec emax) Hprec Hmax eq_refl) Hwf2) as Heq.
      unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq. discriminate.
    + apply flt_eqb_eq in Hb1p; try assumption. apply flt_eqb_eq in He1n; try assumption. subst b1 e1.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_neg_inf prec emax) Hprec Hmax eq_refl) Hwf1) as Heq.
      unfold flt_pos_inf, flt_neg_inf, flt_inf in Heq. discriminate.
    + destruct Hnot_pn; congruence.
  - rewrite orb_true_iff, !andb_true_iff in Hlo.
    destruct Hlo as [[Hb1n Hb2p] | [Hb1p Hb2n]].
    + apply flt_eqb_eq in Hb2p; try assumption. subst b2.
      assert (He2' : e2 = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hwf2]). subst e2.
      assert (He1_nni : e1 <> flt_neg_inf prec emax).
      { intro Heq. subst e1. destruct Hnot_np as [H | H]; unfold e1_ni, b2_pi in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct e1 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply He1_nni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in Hb1p; try assumption. subst b1.
      assert (He1' : e1 = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hwf1]). subst e1.
      assert (He2_nni : e2 <> flt_neg_inf prec emax).
      { intro Heq. subst e2. destruct Hnot_pn as [H | H]; unfold b1_pi, e2_ni in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct e2 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply He2_nni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - rewrite orb_true_iff, !andb_true_iff in Hhi.
    destruct Hhi as [[He1n He2p] | [He1p He2n]].
    + apply flt_eqb_eq in He1n; try assumption. subst e1.
      assert (Hb1' : b1 = flt_neg_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hwf1 | apply flt_neg_inf_le; assumption]). subst b1.
      assert (Hb2_npi : b2 <> flt_pos_inf prec emax).
      { intro Heq. subst b2. destruct Hnot_np as [H | H]; unfold e1_ni, b2_pi in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct b2 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply Hb2_npi; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in He2n; try assumption. subst e2.
      assert (Hb2' : b2 = flt_neg_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hwf2 | apply flt_neg_inf_le; assumption]). subst b2.
      assert (Hb1_npi : b1 <> flt_pos_inf prec emax).
      { intro Heq. subst b1. destruct Hnot_pn as [H | H]; unfold b1_pi, e2_ni in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct b1 as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
        try (exfalso; apply Hb1_npi; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - apply flt_add_mode_le; [left; reflexivity | exact Hwf1 | exact Hwf2 | |].
    + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_DN b1 b2)) eqn:E; [| reflexivity].
      apply flt_add_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold b1_ni, b2_pi, b1_pi, b2_ni in Hlo;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo;
        simpl in Hlo; rewrite ?orb_true_r in Hlo; discriminate.
    + destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_UP e1 e2)) eqn:E; [| reflexivity].
      apply flt_add_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold e1_ni, e2_pi, e1_pi, e2_ni in Hhi;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi;
        simpl in Hhi; rewrite ?orb_true_r in Hhi; discriminate.
Qed.

Theorem add_outward_sound : forall prec emax Hprec Hmax m (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (add_outward prec emax Hprec Hmax v1 v2) (flt_add prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m [| b1 e1 n1] [| b2 e2 n2] Hwf1 Hwf2 x y Hx Hy; unfold add_outward.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - apply flt_is_nan_iff in Hy. subst y. destruct x; reflexivity.
  - pose proof Hwf1 as [Hb1 [He1 _]]. pose proof Hwf2 as [Hb2 [He2 _]].
    set (b1_ni := flt_eqb prec emax b1 (flt_neg_inf prec emax)).
    set (e1_ni := flt_eqb prec emax e1 (flt_neg_inf prec emax)).
    set (b1_pi := flt_eqb prec emax b1 (flt_pos_inf prec emax)).
    set (e1_pi := flt_eqb prec emax e1 (flt_pos_inf prec emax)).
    set (b2_ni := flt_eqb prec emax b2 (flt_neg_inf prec emax)).
    set (e2_ni := flt_eqb prec emax e2 (flt_neg_inf prec emax)).
    set (b2_pi := flt_eqb prec emax b2 (flt_pos_inf prec emax)).
    set (e2_pi := flt_eqb prec emax e2 (flt_pos_inf prec emax)).
    destruct ((b1_pi && e2_ni) || (e1_ni && b2_pi)) eqn:Hallnan.
    + unfold gamma in *.
      destruct (flt_is_nan prec emax x) eqn:Hnx; [apply flt_is_nan_iff in Hnx; subst x; reflexivity |].
      destruct (flt_is_nan prec emax y) eqn:Hny; [apply flt_is_nan_iff in Hny; subst y; destruct x; reflexivity |].
      destruct Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
      rewrite orb_true_iff, !andb_true_iff in Hallnan.
      destruct Hallnan as [[Hp1 Hn2] | [Hn1 Hp2]].
      * apply flt_eqb_eq in Hp1; try assumption. apply flt_eqb_eq in Hn2; try assumption. subst b1 e2.
        assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hx1]).
        assert (y = flt_neg_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hy2 | apply flt_neg_inf_le; assumption]).
        subst x y. reflexivity.
      * apply flt_eqb_eq in Hn1; try assumption. apply flt_eqb_eq in Hp2; try assumption. subst e1 b2.
        assert (x = flt_neg_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hx2 | apply flt_neg_inf_le; assumption]).
        assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hy1]).
        subst x y. reflexivity.
    + unfold gamma in *.
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x n1. reflexivity.
      * destruct (flt_is_nan prec emax y) eqn:Hny.
        -- apply flt_is_nan_iff in Hny. subst y n2.
           assert (Hres : flt_is_nan prec emax (flt_add prec emax Hprec Hmax m x (flt_nan prec emax)) = true)
             by (destruct x; reflexivity).
           rewrite Hres. rewrite orb_true_r. reflexivity.
        -- destruct Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
           destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax m x y)) eqn:Hadd_nan.
           ++ apply flt_add_is_nan_iff in Hadd_nan; try assumption.
              destruct Hadd_nan as [[-> ->] | [-> ->]].
              ** assert (Hb1' : b1 = flt_neg_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hx1 | apply flt_neg_inf_le; assumption]).
                 assert (He2' : e2 = flt_pos_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hy2]).
                 unfold b1_ni, e2_pi. subst b1 e2.
                 rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl).
                 rewrite !orb_true_r, ?orb_true_l. reflexivity.
              ** assert (He1' : e1 = flt_pos_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hx2]).
                 assert (Hb2' : b2 = flt_neg_inf prec emax)
                   by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hy1 | apply flt_neg_inf_le; assumption]).
                 unfold e1_pi, b2_ni. subst e1 b2.
                 rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl).
                 rewrite !orb_true_r. reflexivity.
           ++ split.
              ** destruct ((b1_ni && b2_pi) || (b1_pi && b2_ni)) eqn:Hlo_inf.
                 --- rewrite orb_true_iff, !andb_true_iff in Hlo_inf.
                     destruct Hlo_inf as [[Hni1 Hpi2] | [Hpi1 Hni2]].
                     +++ apply flt_eqb_eq in Hpi2; try assumption. subst b2.
                         assert (Hy_pi : y = flt_pos_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hy1]).
                         subst y.
                         destruct x as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                     +++ apply flt_eqb_eq in Hpi1; try assumption. subst b1.
                         assert (Hx_pi : x = flt_pos_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hx1]).
                         subst x.
                         destruct y as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                 --- apply flt_add_mode_le; [left; reflexivity | exact Hx1 | exact Hy1 | | exact Hadd_nan].
                     destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_DN b1 b2)) eqn:E; [| reflexivity].
                     apply flt_add_is_nan_iff in E; try assumption.
                     destruct E as [[-> ->] | [-> ->]]; unfold b1_ni, b2_pi, b1_pi, b2_ni in Hlo_inf;
                       rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo_inf;
                       simpl in Hlo_inf; rewrite ?orb_true_r in Hlo_inf; discriminate.
              ** destruct ((e1_ni && e2_pi) || (e1_pi && e2_ni)) eqn:Hhi_inf.
                 --- rewrite orb_true_iff, !andb_true_iff in Hhi_inf.
                     destruct Hhi_inf as [[Hni1 Hpi2] | [Hpi1 Hni2]].
                     +++ apply flt_eqb_eq in Hni1; try assumption. subst e1.
                         assert (Hx_ni : x = flt_neg_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hx2 | apply flt_neg_inf_le; assumption]).
                         subst x.
                         destruct y as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                     +++ apply flt_eqb_eq in Hni2; try assumption. subst e2.
                         assert (Hy_ni : y = flt_neg_inf prec emax)
                           by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hy2 | apply flt_neg_inf_le; assumption]).
                         subst y.
                         destruct x as [| [] | |]; cbn [flt_add Bplus flt_is_nan] in *; try discriminate;
                           apply flt_le_refl; try assumption; reflexivity.
                 --- apply flt_add_mode_le; [right; reflexivity | exact Hx2 | exact Hy2 | exact Hadd_nan |].
                     destruct (flt_is_nan prec emax (flt_add prec emax Hprec Hmax mode_UP e1 e2)) eqn:E; [| reflexivity].
                     apply flt_add_is_nan_iff in E; try assumption.
                     destruct E as [[-> ->] | [-> ->]]; unfold e1_ni, e2_pi, e1_pi, e2_ni in Hhi_inf;
                       rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi_inf;
                       simpl in Hhi_inf; rewrite ?orb_true_r in Hhi_inf; discriminate.
Qed.

Definition sub_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  add_outward prec emax Hprec Hmax v1 (neg prec emax v2).

Theorem sub_outward_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (sub_outward prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2.
  apply add_outward_wf; [exact H1 | apply neg_wf; assumption].
Qed.

Theorem sub_outward_sound : forall prec emax Hprec Hmax m (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (sub_outward prec emax Hprec Hmax v1 v2) (flt_sub prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m v1 v2 H1 H2 x y Hx Hy.
  rewrite flt_sub_eq_add_neg.
  apply add_outward_sound; [exact H1 | apply neg_wf; assumption | exact Hx | apply neg_sound; assumption].
Qed.

Lemma combine_quadrants_sound_mode : forall prec emax
  (f : mode -> flt prec emax -> flt prec emax -> flt prec emax)
  op_pp (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  (forall m y, flt_is_nan prec emax (f m (flt_nan prec emax) y) = true) ->
  (forall m x, flt_is_nan prec emax (f m x (flt_nan prec emax)) = true) ->
  (forall m x y, f m (flt_neg prec emax x) y = flt_neg prec emax (f (opp_mode m) x y)) ->
  (forall m x y, f m x (flt_neg prec emax y) = flt_neg prec emax (f (opp_mode m) x y)) ->
  (forall a b c d,
     flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
     flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
     wf (op_pp a b c d)) ->
  (forall m a b c d x y,
     flt_le (flt_pos_zero prec emax) a -> flt_le a x -> flt_le x b ->
     flt_le (flt_pos_zero prec emax) c -> flt_le c y -> flt_le y d ->
     gamma (op_pp a b c d) (f m x y)) ->
  wf v1 -> wf v2 ->
  forall m x y, gamma v1 x -> gamma v2 y ->
  gamma (combine_quadrants prec emax op_pp v1 v2) (f m x y).
Proof.
  intros prec emax f op_pp [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax
    Hnan_l Hnan_r Hneg_l Hneg_r Hop_wf Hop_sound Hwf1 Hwf2 m x y Hx Hy;
    unfold combine_quadrants.
  - apply flt_is_nan_iff in Hx. subst x. apply Hnan_l.
  - apply flt_is_nan_iff in Hx. subst x. apply Hnan_l.
  - apply flt_is_nan_iff in Hy. subst y. apply Hnan_r.
  - pose proof (split_sign_bounds_wf prec emax lo1 hi1 Hprec Hmax Hwf1) as Hw1.
    pose proof (split_sign_bounds_wf prec emax lo2 hi2 Hprec Hmax Hwf2) as Hw2.
    destruct (split_sign_bounds prec emax lo1 hi1) as [neg1 pos1] eqn:Es1.
    destruct (split_sign_bounds prec emax lo2 hi2) as [neg2 pos2] eqn:Es2.
    destruct Hw1 as [Hn1 Hp1], Hw2 as [Hn2 Hp2].
    assert (Hneg_pos : forall a b,
      flt_le a b -> flt_le b (flt_neg_zero prec emax) ->
      flt_le (flt_pos_zero prec emax) (flt_neg prec emax b) /\
      flt_le (flt_neg prec emax b) (flt_neg prec emax a)).
    { intros a b Hab Hbz. split.
      - change (flt_pos_zero prec emax) with (flt_neg prec emax (flt_neg_zero prec emax)).
        apply flt_neg_antitone; assumption.
      - apply flt_neg_antitone; assumption. }
    set (q_pp := match pos1, pos2 with Some (a, b), Some (c, d) => Some (op_pp a b c d) | _, _ => None end).
    set (q_nn := match neg1, neg2 with Some (a, b), Some (c, d) =>
                   Some (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)) | _, _ => None end).
    set (q_np := match neg1, pos2 with Some (a, b), Some (c, d) =>
                   Some (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)) | _, _ => None end).
    set (q_pn := match pos1, neg2 with Some (a, b), Some (c, d) =>
                   Some (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))) | _, _ => None end).
    assert (Hq_pp : forall v, q_pp = Some v -> wf v).
    { intros v Heq. unfold q_pp in Heq. destruct pos1 as [[a b]|]; destruct pos2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hp1 a b eq_refl), (Hp2 c d eq_refl). apply Hop_wf; assumption. }
    assert (Hq_nn : forall v, q_nn = Some v -> wf v).
    { intros v Heq. unfold q_nn in Heq. destruct neg1 as [[a b]|]; destruct neg2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hn1 a b eq_refl) as [H1a H1b], (Hn2 c d eq_refl) as [H2a H2b].
      destruct (Hneg_pos a b H1a H1b), (Hneg_pos c d H2a H2b). apply Hop_wf; assumption. }
    assert (Hq_np : forall v, q_np = Some v -> wf v).
    { intros v Heq. unfold q_np in Heq. destruct neg1 as [[a b]|]; destruct pos2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hn1 a b eq_refl) as [H1a H1b], (Hp2 c d eq_refl).
      destruct (Hneg_pos a b H1a H1b). apply neg_wf; [exact Hprec | exact Hmax | apply Hop_wf; assumption]. }
    assert (Hq_pn : forall v, q_pn = Some v -> wf v).
    { intros v Heq. unfold q_pn in Heq. destruct pos1 as [[a b]|]; destruct neg2 as [[c d]|]; try discriminate.
      inversion Heq; subst. destruct (Hp1 a b eq_refl), (Hn2 c d eq_refl) as [H2a H2b].
      destruct (Hneg_pos c d H2a H2b). apply neg_wf; [exact Hprec | exact Hmax | apply Hop_wf; assumption]. }
    assert (H12 : forall v, join_opt prec emax q_pp q_nn = Some v -> wf v)
      by (intros; eapply join_opt_wf; [exact Hprec | exact Hmax | exact Hq_pp | exact Hq_nn | eassumption]).
    assert (H34 : forall v, join_opt prec emax q_np q_pn = Some v -> wf v)
      by (intros; eapply join_opt_wf; [exact Hprec | exact Hmax | exact Hq_np | exact Hq_pn | eassumption]).
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    { unfold gamma in Hx. rewrite Hnx in Hx. subst n1.
      apply flt_is_nan_iff in Hnx. subst x.
      destruct (join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn));
        [simpl; apply add_nan_sound; right; apply Hnan_l | apply Hnan_l]. }
    destruct (flt_is_nan prec emax y) eqn:Hny.
    { unfold gamma in Hy. rewrite Hny in Hy. subst n2.
      apply flt_is_nan_iff in Hny. subst y.
      rewrite orb_true_r.
      destruct (join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn));
        [apply add_nan_sound; right; apply Hnan_r | apply Hnan_r]. }
    unfold gamma in Hx, Hy. rewrite Hnx in Hx. rewrite Hny in Hy.
    destruct Hx as [Hx1 Hx2], Hy as [Hy1 Hy2].
    pose proof (split_sign_bounds_cover prec emax lo1 hi1 x Hprec Hmax Hx1 Hx2) as Hc1.
    pose proof (split_sign_bounds_cover prec emax lo2 hi2 y Hprec Hmax Hy1 Hy2) as Hc2.
    rewrite Es1 in Hc1. rewrite Es2 in Hc2.
    assert (Hjoined : exists r,
      join_opt prec emax (join_opt prec emax q_pp q_nn) (join_opt prec emax q_np q_pn) = Some r /\
      gamma r (f m x y)).
    { destruct Hc1 as [[a [b [Hn1' [Hax Hxb]]]] | [a [b [Hp1' [Hax Hxb]]]]];
      destruct Hc2 as [[c [d [Hn2' [Hcy Hyd]]]] | [c [d [Hp2' [Hcy Hyd]]]]].
      - destruct (Hn1 a b Hn1') as [Hab Hbz], (Hn2 c d Hn2') as [Hcd Hdz].
        destruct (Hneg_pos a b Hab Hbz) as [Hnb_pos _], (Hneg_pos c d Hcd Hdz) as [Hnd_pos _].
        assert (Hq : q_nn = Some (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)))
          by (unfold q_nn; rewrite Hn1', Hn2'; reflexivity).
        assert (Hg : gamma (op_pp (flt_neg prec emax b) (flt_neg prec emax a) (flt_neg prec emax d) (flt_neg prec emax c)) (f m x y)).
        { replace (f m x y) with (f m (flt_neg prec emax x) (flt_neg prec emax y))
            by (rewrite Hneg_l, Hneg_r, opp_mode_invol, flt_neg_invol; reflexivity).
          apply Hop_sound; try assumption; apply flt_neg_antitone; assumption. }
        destruct (join_opt_sound_r prec emax q_pp q_nn _ _ Hprec Hmax Hq_pp Hq_nn Hq Hg) as [r1 [Hr1 Hgr1]].
        eapply join_opt_sound_l; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr1 | exact Hgr1].
      - destruct (Hn1 a b Hn1') as [Hab Hbz], (Hp2 c d Hp2') as [Hc_pos _].
        destruct (Hneg_pos a b Hab Hbz) as [Hnb_pos Hnb_na].
        assert (Hq : q_np = Some (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)))
          by (unfold q_np; rewrite Hn1', Hp2'; reflexivity).
        assert (Hg : gamma (neg prec emax (op_pp (flt_neg prec emax b) (flt_neg prec emax a) c d)) (f m x y)).
        { replace (f m x y) with (flt_neg prec emax (f (opp_mode m) (flt_neg prec emax x) y))
            by (rewrite Hneg_l, opp_mode_invol, flt_neg_invol; reflexivity).
          apply neg_sound; [exact Hprec | exact Hmax | apply Hop_wf; try assumption; eapply flt_le_trans; eassumption |].
          apply Hop_sound; try assumption; apply flt_neg_antitone; assumption. }
        destruct (join_opt_sound_l prec emax q_np q_pn _ _ Hprec Hmax Hq_np Hq_pn Hq Hg) as [r2 [Hr2 Hgr2]].
        eapply join_opt_sound_r; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr2 | exact Hgr2].
      - destruct (Hp1 a b Hp1') as [Ha_pos _], (Hn2 c d Hn2') as [Hcd Hdz].
        destruct (Hneg_pos c d Hcd Hdz) as [Hnd_pos Hnd_nc].
        assert (Hq : q_pn = Some (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))))
          by (unfold q_pn; rewrite Hp1', Hn2'; reflexivity).
        assert (Hg : gamma (neg prec emax (op_pp a b (flt_neg prec emax d) (flt_neg prec emax c))) (f m x y)).
        { replace (f m x y) with (flt_neg prec emax (f (opp_mode m) x (flt_neg prec emax y)))
            by (rewrite Hneg_r, opp_mode_invol, flt_neg_invol; reflexivity).
          apply neg_sound; [exact Hprec | exact Hmax | apply Hop_wf; try assumption; eapply flt_le_trans; eassumption |].
          apply Hop_sound; try assumption; apply flt_neg_antitone; assumption. }
        destruct (join_opt_sound_r prec emax q_np q_pn _ _ Hprec Hmax Hq_np Hq_pn Hq Hg) as [r2 [Hr2 Hgr2]].
        eapply join_opt_sound_r; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr2 | exact Hgr2].
      - destruct (Hp1 a b Hp1') as [Ha_pos _], (Hp2 c d Hp2') as [Hc_pos _].
        assert (Hq : q_pp = Some (op_pp a b c d)) by (unfold q_pp; rewrite Hp1', Hp2'; reflexivity).
        assert (Hg : gamma (op_pp a b c d) (f m x y)) by (apply Hop_sound; assumption).
        destruct (join_opt_sound_l prec emax q_pp q_nn _ _ Hprec Hmax Hq_pp Hq_nn Hq Hg) as [r1 [Hr1 Hgr1]].
        eapply join_opt_sound_l; [exact Hprec | exact Hmax | exact H12 | exact H34 | exact Hr1 | exact Hgr1]. }
    destruct Hjoined as [r [Hr Hgr]].
    rewrite Hr. destruct (n1 || n2); [apply add_nan_sound; left; exact Hgr | exact Hgr].
Qed.

Definition mul_pp_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (a b c d : flt prec emax) : fval prec emax :=
  let a_z := flt_eqb prec emax a (flt_pos_zero prec emax) in
  let b_z := flt_eqb prec emax b (flt_pos_zero prec emax) in
  let a_i := flt_eqb prec emax a (flt_pos_inf prec emax) in
  let b_i := flt_eqb prec emax b (flt_pos_inf prec emax) in
  let c_z := flt_eqb prec emax c (flt_pos_zero prec emax) in
  let d_z := flt_eqb prec emax d (flt_pos_zero prec emax) in
  let c_i := flt_eqb prec emax c (flt_pos_inf prec emax) in
  let d_i := flt_eqb prec emax d (flt_pos_inf prec emax) in
  if (b_z && c_i) || (a_i && d_z) then FNaN
  else
    let hn := (a_z && d_i) || (b_i && c_z) in
    let lo :=
      if b_z || d_z then flt_pos_zero prec emax
      else if a_i || c_i then flt_pos_inf prec emax
      else flt_mul prec emax Hprec Hmax mode_DN a c
    in
    let hi :=
      if b_z || d_z then flt_pos_zero prec emax
      else if a_i || c_i then flt_pos_inf prec emax
      else flt_mul prec emax Hprec Hmax mode_UP b d
    in
    FItv lo hi hn.

Lemma mul_pp_outward_wf : forall prec emax Hprec Hmax (a b c d : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
  wf (mul_pp_outward prec emax Hprec Hmax a b c d).
Proof.
  intros prec emax Hprec Hmax a b c d Hpa Hab Hpc Hcd.
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hab]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcd]).
  unfold mul_pp_outward, wf.
  destruct (flt_eqb prec emax b (flt_pos_zero prec emax)) eqn:Ebz;
  destruct (flt_eqb prec emax d (flt_pos_zero prec emax)) eqn:Edz;
  destruct (flt_eqb prec emax a (flt_pos_inf prec emax)) eqn:Eai;
  destruct (flt_eqb prec emax c (flt_pos_inf prec emax)) eqn:Eci;
    simpl; try (apply flt_le_refl; try assumption; reflexivity); try exact I.
  apply flt_mul_pos_mode_le; [left; reflexivity | exact Hpa | exact Hab | exact Hpc | exact Hcd | |].
  - destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_DN a c)) eqn:E; [| reflexivity].
    apply flt_mul_pos_is_nan_iff in E; try assumption.
    destruct E as [[-> ->] | [-> ->]];
      rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
  - destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_UP b d)) eqn:E; [| reflexivity].
    apply flt_mul_pos_is_nan_iff in E; try assumption.
    destruct E as [[-> ->] | [-> ->]];
      rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
Qed.

Lemma mul_pp_outward_sound : forall prec emax Hprec Hmax m (a b c d x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a x -> flt_le x b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c y -> flt_le y d ->
  gamma (mul_pp_outward prec emax Hprec Hmax a b c d) (flt_mul prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m a b c d x y Hpa Hax Hxb Hpc Hcy Hyd.
  assert (Hpx : flt_le (flt_pos_zero prec emax) x) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hax]).
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx | exact Hxb]).
  assert (Hpy : flt_le (flt_pos_zero prec emax) y) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcy]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy | exact Hyd]).
  pose proof Hpx as [_ [Hnx _]]. pose proof Hpy as [_ [Hny _]].
  pose proof Hpb as [_ [Hnb _]]. pose proof Hpd as [_ [Hnd _]].
  pose proof Hpa as [_ [Hna _]]. pose proof Hpc as [_ [Hnc _]].
  unfold mul_pp_outward.
  set (a_z := flt_eqb prec emax a (flt_pos_zero prec emax)).
  set (b_z := flt_eqb prec emax b (flt_pos_zero prec emax)).
  set (a_i := flt_eqb prec emax a (flt_pos_inf prec emax)).
  set (b_i := flt_eqb prec emax b (flt_pos_inf prec emax)).
  set (c_z := flt_eqb prec emax c (flt_pos_zero prec emax)).
  set (d_z := flt_eqb prec emax d (flt_pos_zero prec emax)).
  set (c_i := flt_eqb prec emax c (flt_pos_inf prec emax)).
  set (d_i := flt_eqb prec emax d (flt_pos_inf prec emax)).
  destruct ((b_z && c_i) || (a_i && d_z)) eqn:Hall.
  - rewrite orb_true_iff, !andb_true_iff in Hall.
    destruct Hall as [[Hbz Hci] | [Hai Hdz]].
    + apply flt_eqb_eq in Hbz; try assumption. apply flt_eqb_eq in Hci; try assumption. subst b c.
      assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]).
      subst x y. reflexivity.
    + apply flt_eqb_eq in Hai; try assumption. apply flt_eqb_eq in Hdz; try assumption. subst a d.
      assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]).
      assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      subst x y. reflexivity.
  - unfold gamma.
    destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax m x y)) eqn:Hmn.
    + apply flt_mul_pos_is_nan_iff in Hmn; try assumption.
      destruct Hmn as [[-> ->] | [-> ->]].
      * assert (a = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        assert (d = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hyd]).
        unfold a_z, d_i. subst a d.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl). reflexivity.
      * assert (b = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hxb]).
        assert (c = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        unfold b_i, c_z. subst b c.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl), orb_true_r. reflexivity.
    + destruct (b_z || d_z) eqn:Hz.
      * rewrite orb_true_iff in Hz. destruct Hz as [Hbz | Hdz].
        -- apply flt_eqb_eq in Hbz; try assumption. subst b.
           assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst x.
           assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
           destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
             split; apply flt_le_refl; try assumption; reflexivity.
        -- apply flt_eqb_eq in Hdz; try assumption. subst d.
           assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst y.
           assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
           destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
             split; apply flt_le_refl; try assumption; reflexivity.
      * destruct (a_i || c_i) eqn:Hi.
        -- rewrite orb_true_iff in Hi. destruct Hi as [Hai | Hci].
           ++ apply flt_eqb_eq in Hai; try assumption. subst a.
              assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]). subst x.
              assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
              destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
                split; apply flt_le_refl; try assumption; reflexivity.
           ++ apply flt_eqb_eq in Hci; try assumption. subst c.
              assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]). subst y.
              assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
              destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_mul Bmult flt_is_nan] in *; try discriminate;
                split; apply flt_le_refl; try assumption; reflexivity.
        -- rewrite orb_false_iff in Hz, Hi. destruct Hz as [Hbz Hdz], Hi as [Hai Hci].
           split.
           ++ apply flt_mul_pos_mode_le; [left; reflexivity | exact Hpa | exact Hax | exact Hpc | exact Hcy | | exact Hmn].
              destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_DN a c)) eqn:E; [| reflexivity].
              apply flt_mul_pos_is_nan_iff in E; try assumption.
              destruct E as [[-> ->] | [-> ->]]; unfold a_i, c_i in *;
                rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
           ++ apply flt_mul_pos_mode_le; [right; reflexivity | exact Hpx | exact Hxb | exact Hpy | exact Hyd | exact Hmn |].
              destruct (flt_is_nan prec emax (flt_mul prec emax Hprec Hmax mode_UP b d)) eqn:E; [| reflexivity].
              apply flt_mul_pos_is_nan_iff in E; try assumption.
              destruct E as [[-> ->] | [-> ->]]; unfold b_z, d_z in *;
                rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in *; discriminate.
Qed.

Definition mul_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  combine_quadrants prec emax (mul_pp_outward prec emax Hprec Hmax) v1 v2.

Theorem mul_outward_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (mul_outward prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2.
  apply combine_quadrants_wf; [exact Hprec | exact Hmax | apply mul_pp_outward_wf | exact H1 | exact H2].
Qed.

Theorem mul_outward_sound : forall prec emax Hprec Hmax m (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (mul_outward prec emax Hprec Hmax v1 v2) (flt_mul prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m v1 v2 H1 H2 x y Hx Hy.
  apply combine_quadrants_sound_mode with (f := flt_mul prec emax Hprec Hmax);
    [exact Hprec | exact Hmax
    | intros; reflexivity
    | intros m0 z; destruct z; reflexivity
    | apply flt_mul_neg_l_mode
    | apply flt_mul_neg_r_mode
    | apply mul_pp_outward_wf
    | apply mul_pp_outward_sound
    | exact H1 | exact H2 | exact Hx | exact Hy].
Qed.

Definition div_pp_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (a b c d : flt prec emax) : fval prec emax :=
  let a_z := flt_eqb prec emax a (flt_pos_zero prec emax) in
  let b_z := flt_eqb prec emax b (flt_pos_zero prec emax) in
  let a_i := flt_eqb prec emax a (flt_pos_inf prec emax) in
  let b_i := flt_eqb prec emax b (flt_pos_inf prec emax) in
  let c_z := flt_eqb prec emax c (flt_pos_zero prec emax) in
  let d_z := flt_eqb prec emax d (flt_pos_zero prec emax) in
  let c_i := flt_eqb prec emax c (flt_pos_inf prec emax) in
  let d_i := flt_eqb prec emax d (flt_pos_inf prec emax) in
  if (b_z && d_z) || (a_i && c_i) then FNaN
  else
    let hn := (a_z && c_z) || (b_i && d_i) in
    let lo :=
      if (a_z && d_z) || (a_i && d_i) then flt_pos_inf prec emax
      else flt_div prec emax Hprec Hmax mode_DN a d
    in
    let hi :=
      if (b_z && c_z) || (b_i && c_i) then flt_pos_zero prec emax
      else flt_div prec emax Hprec Hmax mode_UP b c
    in
    FItv lo hi hn.

Lemma div_pp_outward_wf : forall prec emax Hprec Hmax (a b c d : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c d ->
  wf (div_pp_outward prec emax Hprec Hmax a b c d).
Proof.
  intros prec emax Hprec Hmax a b c d Hpa Hab Hpc Hcd.
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hab]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcd]).
  pose proof Hpa as [_ [Hna _]]. pose proof Hpb as [_ [Hnb _]].
  pose proof Hpc as [_ [Hnc _]]. pose proof Hpd as [_ [Hnd _]].
  assert (Hsb : flt_sign prec emax b = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsc : flt_sign prec emax c = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsa : flt_sign prec emax a = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsd : flt_sign prec emax d = false) by (apply flt_sign_ge_pos_zero; assumption).
  unfold div_pp_outward, wf.
  set (a_z := flt_eqb prec emax a (flt_pos_zero prec emax)).
  set (b_z := flt_eqb prec emax b (flt_pos_zero prec emax)).
  set (a_i := flt_eqb prec emax a (flt_pos_inf prec emax)).
  set (b_i := flt_eqb prec emax b (flt_pos_inf prec emax)).
  set (c_z := flt_eqb prec emax c (flt_pos_zero prec emax)).
  set (d_z := flt_eqb prec emax d (flt_pos_zero prec emax)).
  set (c_i := flt_eqb prec emax c (flt_pos_inf prec emax)).
  set (d_i := flt_eqb prec emax d (flt_pos_inf prec emax)).
  destruct ((b_z && d_z) || (a_i && c_i)) eqn:Hall; [exact I |].
  rewrite orb_false_iff, !andb_false_iff in Hall.
  destruct Hall as [Hnot_zz Hnot_ii].
  destruct ((a_z && d_z) || (a_i && d_i)) eqn:Hlo;
  destruct ((b_z && c_z) || (b_i && c_i)) eqn:Hhi.
  - exfalso. rewrite orb_true_iff, !andb_true_iff in Hlo, Hhi.
    destruct Hlo as [[Haz Hdz] | [Hai Hdi]]; destruct Hhi as [[Hbz Hcz] | [Hbi Hci]].
    + destruct Hnot_zz; congruence.
    + apply flt_eqb_eq in Hdz; try assumption. apply flt_eqb_eq in Hci; try assumption. subst d c.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_pos_zero prec emax) Hprec Hmax eq_refl) Hcd) as Heq.
      unfold flt_pos_inf, flt_pos_zero, flt_inf, flt_zero in Heq. discriminate.
    + apply flt_eqb_eq in Hai; try assumption. apply flt_eqb_eq in Hbz; try assumption. subst a b.
      pose proof (flt_le_antisym prec emax _ _ Hprec Hmax (flt_le_pos_inf prec emax (flt_pos_zero prec emax) Hprec Hmax eq_refl) Hab) as Heq.
      unfold flt_pos_inf, flt_pos_zero, flt_inf, flt_zero in Heq. discriminate.
    + destruct Hnot_ii; congruence.
  - rewrite orb_true_iff, !andb_true_iff in Hlo.
    destruct Hlo as [[Haz Hdz] | [Hai Hdi]].
    + apply flt_eqb_eq in Hdz; try assumption. subst d.
      assert (Hc_eq : c = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst c.
      assert (Hb_nz : b <> flt_pos_zero prec emax).
      { intro Heq. subst b.
        destruct Hnot_zz as [H | H]; unfold b_z, d_z in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct b as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Hb_nz; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in Hai; try assumption. subst a.
      assert (Hb_eq : b = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hab]). subst b.
      assert (Hc_ni : c <> flt_pos_inf prec emax).
      { intro Heq. subst c.
        destruct Hnot_ii as [H | H]; unfold a_i, c_i in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct c as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Hc_ni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - rewrite orb_true_iff, !andb_true_iff in Hhi.
    destruct Hhi as [[Hbz Hcz] | [Hbi Hci]].
    + apply flt_eqb_eq in Hbz; try assumption. subst b.
      assert (Ha_eq : a = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst a.
      assert (Hd_nz : d <> flt_pos_zero prec emax).
      { intro Heq. subst d.
        destruct Hnot_zz as [H | H]; unfold b_z, d_z in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct d as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Hd_nz; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
    + apply flt_eqb_eq in Hci; try assumption. subst c.
      assert (Hd_eq : d = flt_pos_inf prec emax)
        by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcd]). subst d.
      assert (Ha_ni : a <> flt_pos_inf prec emax).
      { intro Heq. subst a.
        destruct Hnot_ii as [H | H]; unfold a_i, c_i in H;
          rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in H; discriminate. }
      destruct a as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv] in *; try discriminate;
        try (exfalso; apply Ha_ni; reflexivity);
        apply flt_le_refl; try assumption; reflexivity.
  - apply flt_div_pos_mode_le; [left; reflexivity | exact Hpa | exact Hab | exact Hpc | exact Hcd | |].
    + destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_DN a d)) eqn:E; [| reflexivity].
      apply flt_div_pos_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold a_z, d_z, a_i, d_i in Hlo;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo;
        simpl in Hlo; rewrite ?orb_true_r in Hlo; discriminate.
    + destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_UP b c)) eqn:E; [| reflexivity].
      apply flt_div_pos_is_nan_iff in E; try assumption.
      destruct E as [[-> ->] | [-> ->]]; unfold b_z, c_z, b_i, c_i in Hhi;
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi;
        simpl in Hhi; rewrite ?orb_true_r in Hhi; discriminate.
Qed.

Lemma div_pp_outward_sound : forall prec emax Hprec Hmax m (a b c d x y : flt prec emax),
  flt_le (flt_pos_zero prec emax) a -> flt_le a x -> flt_le x b ->
  flt_le (flt_pos_zero prec emax) c -> flt_le c y -> flt_le y d ->
  gamma (div_pp_outward prec emax Hprec Hmax a b c d) (flt_div prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m a b c d x y Hpa Hax Hxb Hpc Hcy Hyd.
  assert (Hpx : flt_le (flt_pos_zero prec emax) x) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpa | exact Hax]).
  assert (Hpb : flt_le (flt_pos_zero prec emax) b) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpx | exact Hxb]).
  assert (Hpy : flt_le (flt_pos_zero prec emax) y) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpc | exact Hcy]).
  assert (Hpd : flt_le (flt_pos_zero prec emax) d) by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hpy | exact Hyd]).
  pose proof Hpx as [_ [Hnx _]]. pose proof Hpy as [_ [Hny _]].
  pose proof Hpb as [_ [Hnb _]]. pose proof Hpd as [_ [Hnd _]].
  pose proof Hpa as [_ [Hna _]]. pose proof Hpc as [_ [Hnc _]].
  assert (Hsx : flt_sign prec emax x = false) by (apply flt_sign_ge_pos_zero; assumption).
  assert (Hsy : flt_sign prec emax y = false) by (apply flt_sign_ge_pos_zero; assumption).
  unfold div_pp_outward.
  set (a_z := flt_eqb prec emax a (flt_pos_zero prec emax)).
  set (b_z := flt_eqb prec emax b (flt_pos_zero prec emax)).
  set (a_i := flt_eqb prec emax a (flt_pos_inf prec emax)).
  set (b_i := flt_eqb prec emax b (flt_pos_inf prec emax)).
  set (c_z := flt_eqb prec emax c (flt_pos_zero prec emax)).
  set (d_z := flt_eqb prec emax d (flt_pos_zero prec emax)).
  set (c_i := flt_eqb prec emax c (flt_pos_inf prec emax)).
  set (d_i := flt_eqb prec emax d (flt_pos_inf prec emax)).
  destruct ((b_z && d_z) || (a_i && c_i)) eqn:Hall.
  - rewrite orb_true_iff, !andb_true_iff in Hall.
    destruct Hall as [[Hbz Hdz] | [Hai Hci]].
    + apply flt_eqb_eq in Hbz; try assumption. apply flt_eqb_eq in Hdz; try assumption. subst b d.
      assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
      subst x y. reflexivity.
    + apply flt_eqb_eq in Hai; try assumption. apply flt_eqb_eq in Hci; try assumption. subst a c.
      assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]).
      assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]).
      subst x y. reflexivity.
  - unfold gamma.
    destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax m x y)) eqn:Hdn.
    + apply flt_div_pos_is_nan_iff in Hdn; try assumption.
      destruct Hdn as [[-> ->] | [-> ->]].
      * assert (a = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        assert (c = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption).
        unfold a_z, c_z. subst a c.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl). reflexivity.
      * assert (b = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hxb]).
        assert (d = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hyd]).
        unfold b_i, d_i. subst b d.
        rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl), orb_true_r. reflexivity.
    + split.
      * destruct ((a_z && d_z) || (a_i && d_i)) eqn:Hlo.
        -- rewrite orb_true_iff, !andb_true_iff in Hlo.
           destruct Hlo as [[Haz Hdz] | [Hai Hdi]].
           ++ apply flt_eqb_eq in Hdz; try assumption. subst d.
              assert (y = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst y.
              destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
           ++ apply flt_eqb_eq in Hai; try assumption. subst a.
              assert (x = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hax]). subst x.
              destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
        -- apply flt_div_pos_mode_le; [left; reflexivity | exact Hpa | exact Hax | exact Hpy | exact Hyd | | exact Hdn].
           destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_DN a d)) eqn:E; [| reflexivity].
           apply flt_div_pos_is_nan_iff in E; try assumption.
           destruct E as [[-> ->] | [-> ->]]; unfold a_z, d_z, a_i, d_i in Hlo;
             rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo;
             simpl in Hlo; rewrite ?orb_true_r in Hlo; discriminate.
      * destruct ((b_z && c_z) || (b_i && c_i)) eqn:Hhi.
        -- rewrite orb_true_iff, !andb_true_iff in Hhi.
           destruct Hhi as [[Hbz Hcz] | [Hbi Hci]].
           ++ apply flt_eqb_eq in Hbz; try assumption. subst b.
              assert (x = flt_pos_zero prec emax) by (apply flt_le_antisym; assumption). subst x.
              destruct y as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
           ++ apply flt_eqb_eq in Hci; try assumption. subst c.
              assert (y = flt_pos_inf prec emax) by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hcy]). subst y.
              destruct x as [[] | [] | | []]; cbn [flt_sign Bsign flt_div Bdiv flt_is_nan] in *; try discriminate;
                apply flt_le_refl; try assumption; reflexivity.
        -- apply flt_div_pos_mode_le; [right; reflexivity | exact Hpx | exact Hxb | exact Hpc | exact Hcy | exact Hdn |].
           destruct (flt_is_nan prec emax (flt_div prec emax Hprec Hmax mode_UP b c)) eqn:E; [| reflexivity].
           apply flt_div_pos_is_nan_iff in E; try assumption.
           destruct E as [[-> ->] | [-> ->]]; unfold b_z, c_z, b_i, c_i in Hhi;
             rewrite !(proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi;
             simpl in Hhi; rewrite ?orb_true_r in Hhi; discriminate.
Qed.

Definition div_outward (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v1 v2 : fval prec emax) : fval prec emax :=
  combine_quadrants prec emax (div_pp_outward prec emax Hprec Hmax) v1 v2.

Theorem div_outward_wf : forall prec emax Hprec Hmax (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (div_outward prec emax Hprec Hmax v1 v2).
Proof.
  intros prec emax Hprec Hmax v1 v2 H1 H2.
  apply combine_quadrants_wf; [exact Hprec | exact Hmax | apply div_pp_outward_wf | exact H1 | exact H2].
Qed.

Theorem div_outward_sound : forall prec emax Hprec Hmax m (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x y, gamma v1 x -> gamma v2 y ->
  gamma (div_outward prec emax Hprec Hmax v1 v2) (flt_div prec emax Hprec Hmax m x y).
Proof.
  intros prec emax Hprec Hmax m v1 v2 H1 H2 x y Hx Hy.
  apply combine_quadrants_sound_mode with (f := flt_div prec emax Hprec Hmax);
    [exact Hprec | exact Hmax
    | intros; reflexivity
    | intros m0 z; destruct z; reflexivity
    | apply flt_div_neg_l_mode
    | apply flt_div_neg_r_mode
    | apply div_pp_outward_wf
    | apply div_pp_outward_sound
    | exact H1 | exact H2 | exact Hx | exact Hy].
Qed.
