From Stdlib Require Import ZArith Lia Bool List.
From FvalVerified Require Import FvalSpec.

Open Scope Z_scope.

(** Inclusion check. *)

Definition is_included (prec emax : Z) (v1 v2 : fval prec emax) : bool :=
  match v1, v2 with
  | FNaN, FNaN => true
  | FNaN, FItv _ _ n2 => n2
  | FItv _ _ _, FNaN => false
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      flt_leb prec emax lo2 lo1 &&
      flt_leb prec emax hi1 hi2 &&
      (negb n1 || n2)
  end.

Theorem is_included_sound : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  is_included prec emax v1 v2 = true ->
  forall x, gamma v1 x -> gamma v2 x.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax Hwf1 Hwf2 Hinc x Hx;
    unfold is_included, gamma in *; try discriminate.
  - exact Hx.
  - destruct (flt_is_nan prec emax x); [exact Hinc | discriminate].
  - destruct Hwf1 as [Hlo1 [Hhi1 _]]. destruct Hwf2 as [Hlo2 [Hhi2 _]].
    rewrite !andb_true_iff, !flt_leb_le in Hinc by assumption.
    destruct Hinc as [[Hlo Hhi] Hn].
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + subst n1. simpl in Hn. exact Hn.
    + destruct Hx as [Hx1 Hx2]. split; eapply flt_le_trans; eassumption.
Qed.

Theorem is_included_complete : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  (forall x, gamma v1 x -> gamma v2 x) ->
  is_included prec emax v1 v2 = true.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax Hwf1 Hwf2 Hsub;
    unfold is_included in *.
  - reflexivity.
  - specialize (Hsub (flt_nan prec emax) eq_refl). exact Hsub.
  - destruct Hwf1 as [Hlo1 [Hhi1 Hc1]].
    specialize (Hsub lo1). unfold gamma in Hsub. rewrite Hlo1 in Hsub.
    assert (H1 : flt_le lo1 lo1 /\ flt_le lo1 hi1).
    { split; [apply flt_le_refl; assumption | repeat split; assumption]. }
    specialize (Hsub H1). congruence.
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    rewrite !andb_true_iff, !flt_leb_le by assumption.
    split; [split |].
    + specialize (Hsub lo1). unfold gamma in Hsub. rewrite Hlo1 in Hsub.
      assert (H1 : flt_le lo1 lo1 /\ flt_le lo1 hi1) by (split; [apply flt_le_refl; assumption | exact Hwf1]).
      destruct (Hsub H1); assumption.
    + specialize (Hsub hi1). unfold gamma in Hsub. rewrite Hhi1 in Hsub.
      assert (H1 : flt_le lo1 hi1 /\ flt_le hi1 hi1) by (split; [exact Hwf1 | apply flt_le_refl; assumption]).
      destruct (Hsub H1); assumption.
    + destruct n1; [| reflexivity].
      specialize (Hsub (flt_nan prec emax) eq_refl).
      unfold gamma in Hsub. simpl in Hsub. rewrite Hsub. reflexivity.
Qed.

(** Join (least upper bound). *)

Definition join (prec emax : Z) (v1 v2 : fval prec emax) : fval prec emax :=
  match v1, v2 with
  | FNaN, FNaN => FNaN
  | FNaN, FItv lo hi _ => FItv lo hi true
  | FItv lo hi _, FNaN => FItv lo hi true
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      FItv (flt_min prec emax lo1 lo2) (flt_max prec emax hi1 hi2) (n1 || n2)
  end.

Theorem join_wf : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 -> wf (join prec emax v1 v2).
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax Hwf1 Hwf2;
    unfold join, wf in *; try exact I; try assumption.
  pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
  eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_min_le_l; assumption |].
  eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hwf1 | apply flt_max_ge_l; assumption].
Qed.

Theorem join_sound : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  forall x, (gamma v1 x \/ gamma v2 x) -> gamma (join prec emax v1 v2) x.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax Hwf1 Hwf2 x [H1 | H2];
    unfold join, gamma in *; try assumption.
  - rewrite H1. reflexivity.
  - destruct (flt_is_nan prec emax x); [reflexivity | exact H2].
  - destruct (flt_is_nan prec emax x); [reflexivity | exact H1].
  - rewrite H2. reflexivity.
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + subst n1. reflexivity.
    + destruct H1 as [Ha Hb]. split.
      * eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_min_le_l; assumption | exact Ha].
      * eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hb | apply flt_max_ge_l; assumption].
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + subst n2. apply orb_true_r.
    + destruct H2 as [Ha Hb]. split.
      * eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_min_le_r; assumption | exact Ha].
      * eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hb | apply flt_max_ge_r; assumption].
Qed.

Lemma join_sound_l : forall prec emax (v1 v2 : fval prec emax) x,
  1 < prec -> prec < emax -> wf v1 -> wf v2 ->
  gamma v1 x -> gamma (join prec emax v1 v2) x.
Proof.
  intros prec emax v1 v2 x Hprec Hmax H1 H2 Hx.
  apply join_sound; [exact Hprec | exact Hmax | exact H1 | exact H2 | left; exact Hx].
Qed.

Lemma join_sound_r : forall prec emax (v1 v2 : fval prec emax) x,
  1 < prec -> prec < emax -> wf v1 -> wf v2 ->
  gamma v2 x -> gamma (join prec emax v1 v2) x.
Proof.
  intros prec emax v1 v2 x Hprec Hmax H1 H2 Hx.
  apply join_sound; [exact Hprec | exact Hmax | exact H1 | exact H2 | right; exact Hx].
Qed.

(** Narrow / Meet (exact greatest lower bound). *)

Definition narrow (prec emax : Z) (v1 v2 : fval prec emax) : or_bottom (fval prec emax) :=
  match v1, v2 with
  | FNaN, FNaN => Value FNaN
  | FNaN, FItv _ _ n2 => if n2 then Value FNaN else Bottom
  | FItv _ _ n1, FNaN => if n1 then Value FNaN else Bottom
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      let lo := flt_max prec emax lo1 lo2 in
      let hi := flt_min prec emax hi1 hi2 in
      let hn := n1 && n2 in
      if flt_leb prec emax lo hi then Value (FItv lo hi hn)
      else if hn then Value FNaN
      else Bottom
  end.

Theorem narrow_wf : forall prec emax (v1 v2 v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  narrow prec emax v1 v2 = Value v -> wf v.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] v Hprec Hmax Hwf1 Hwf2 Heq;
    unfold narrow in Heq.
  - inversion Heq; exact I.
  - destruct n2; [inversion Heq; exact I | discriminate].
  - destruct n1; [inversion Heq; exact I | discriminate].
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    destruct (flt_leb prec emax (flt_max prec emax lo1 lo2) (flt_min prec emax hi1 hi2)) eqn:Hle.
    + inversion Heq; subst; clear Heq.
      apply flt_leb_le; try assumption.
      * apply flt_max_is_nan; assumption.
      * apply flt_min_is_nan; assumption.
    + destruct (n1 && n2); [inversion Heq; exact I | discriminate].
Qed.

Theorem narrow_sound : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  forall x, gamma v1 x -> gamma v2 x ->
  exists v, narrow prec emax v1 v2 = Value v /\ gamma v x.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax Hwf1 Hwf2 x H1 H2;
    unfold narrow, gamma in *.
  - exists FNaN. split; [reflexivity | exact H1].
  - rewrite H1 in H2. subst n2. exists FNaN. split; [reflexivity | exact H1].
  - rewrite H2 in H1. subst n1. exists FNaN. split; [reflexivity | exact H2].
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + subst n1 n2. simpl.
      destruct (flt_leb prec emax (flt_max prec emax lo1 lo2) (flt_min prec emax hi1 hi2)).
      * eexists; split; [reflexivity | reflexivity].
      * exists FNaN; split; reflexivity.
    + destruct H1 as [Ha1 Hb1], H2 as [Ha2 Hb2].
      assert (Hlo_x : flt_le (flt_max prec emax lo1 lo2) x) by (apply flt_max_le; assumption).
      assert (Hx_hi : flt_le x (flt_min prec emax hi1 hi2)) by (apply flt_le_min; assumption).
      assert (Hlo_hi : flt_le (flt_max prec emax lo1 lo2) (flt_min prec emax hi1 hi2))
        by (eapply flt_le_trans; eassumption).
      assert (Hleb : flt_leb prec emax (flt_max prec emax lo1 lo2) (flt_min prec emax hi1 hi2) = true).
      { apply flt_leb_le; try assumption; [apply flt_max_is_nan | apply flt_min_is_nan]; assumption. }
      rewrite Hleb.
      eexists; split; [reflexivity |].
      split; assumption.
Qed.

Theorem narrow_complete : forall prec emax (v1 v2 v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v1 -> wf v2 ->
  narrow prec emax v1 v2 = Value v ->
  forall x, gamma v x -> gamma v1 x /\ gamma v2 x.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] v Hprec Hmax Hwf1 Hwf2 Heq x Hx;
    unfold narrow in Heq.
  - inversion Heq; subst. split; exact Hx.
  - destruct n2; [| discriminate]. inversion Heq; subst.
    unfold gamma in *. rewrite Hx. split; reflexivity.
  - destruct n1; [| discriminate]. inversion Heq; subst.
    unfold gamma in *. rewrite Hx. split; reflexivity.
  - pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    destruct (flt_leb prec emax (flt_max prec emax lo1 lo2) (flt_min prec emax hi1 hi2)) eqn:Hle.
    + inversion Heq; subst; clear Heq.
      unfold gamma in *.
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * rewrite andb_true_iff in Hx. exact Hx.
      * destruct Hx as [Hlo Hhi]. split; split.
        -- apply flt_le_trans with (y := flt_max prec emax lo1 lo2); [exact Hprec | exact Hmax | apply flt_max_ge_l; assumption | exact Hlo].
        -- apply flt_le_trans with (y := flt_min prec emax hi1 hi2); [exact Hprec | exact Hmax | exact Hhi | apply flt_min_le_l; assumption].
        -- apply flt_le_trans with (y := flt_max prec emax lo1 lo2); [exact Hprec | exact Hmax | apply flt_max_ge_r; assumption | exact Hlo].
        -- apply flt_le_trans with (y := flt_min prec emax hi1 hi2); [exact Hprec | exact Hmax | exact Hhi | apply flt_min_le_r; assumption].
    + destruct (n1 && n2) eqn:Hn; [| discriminate].
      inversion Heq; subst; clear Heq.
      rewrite andb_true_iff in Hn. destruct Hn as [-> ->].
      unfold gamma in *. rewrite Hx. split; reflexivity.
Qed.

(** Widening with threshold hints toward +-max_fin / +-inf. *)

Fixpoint nearest_le_flt_acc (prec emax : Z) (target : flt prec emax)
  (best : option (flt prec emax)) (hs : list (flt prec emax))
  : option (flt prec emax) :=
  match hs with
  | nil => best
  | cons h tl =>
      if negb (flt_is_nan prec emax h) && flt_leb prec emax h target then
        let best' :=
          match best with
          | None => Some h
          | Some b => Some (flt_max prec emax b h)
          end
        in nearest_le_flt_acc prec emax target best' tl
      else nearest_le_flt_acc prec emax target best tl
  end.

Definition nearest_le_flt (prec emax : Z) (target : flt prec emax)
  (hs : list (flt prec emax)) : option (flt prec emax) :=
  nearest_le_flt_acc prec emax target None hs.

Fixpoint nearest_ge_flt_acc (prec emax : Z) (target : flt prec emax)
  (best : option (flt prec emax)) (hs : list (flt prec emax))
  : option (flt prec emax) :=
  match hs with
  | nil => best
  | cons h tl =>
      if negb (flt_is_nan prec emax h) && flt_leb prec emax target h then
        let best' :=
          match best with
          | None => Some h
          | Some b => Some (flt_min prec emax b h)
          end
        in nearest_ge_flt_acc prec emax target best' tl
      else nearest_ge_flt_acc prec emax target best tl
  end.

Definition nearest_ge_flt (prec emax : Z) (target : flt prec emax)
  (hs : list (flt prec emax)) : option (flt prec emax) :=
  nearest_ge_flt_acc prec emax target None hs.

Lemma nearest_le_flt_acc_spec : forall prec emax hs target best v,
  1 < prec -> prec < emax ->
  flt_is_nan prec emax target = false ->
  (match best with None => Logic.True | Some b => flt_le b target end) ->
  nearest_le_flt_acc prec emax target best hs = Some v ->
  flt_le v target.
Proof.
  intros prec emax hs. induction hs as [| h tl IH]; intros target best v Hprec Hmax Ht Hbest Heq; simpl in Heq.
  - subst. exact Hbest.
  - destruct (flt_is_nan prec emax h) eqn:Hh; simpl in Heq.
    + eapply IH; eassumption.
    + destruct (flt_leb prec emax h target) eqn:Hle.
      * apply flt_leb_le in Hle; try assumption.
        eapply IH; [exact Hprec | exact Hmax | exact Ht | | exact Heq].
        destruct best as [b|]; [apply flt_max_le; assumption | exact Hle].
      * eapply IH; eassumption.
Qed.

Lemma nearest_le_flt_spec : forall prec emax target hs v,
  1 < prec -> prec < emax ->
  flt_is_nan prec emax target = false ->
  nearest_le_flt prec emax target hs = Some v ->
  flt_le v target.
Proof.
  intros prec emax target hs v Hprec Hmax Ht Heq.
  eapply nearest_le_flt_acc_spec with (best := None); try assumption; [exact I | exact Heq].
Qed.

Lemma nearest_ge_flt_acc_spec : forall prec emax hs target best v,
  1 < prec -> prec < emax ->
  flt_is_nan prec emax target = false ->
  (match best with None => Logic.True | Some b => flt_le target b end) ->
  nearest_ge_flt_acc prec emax target best hs = Some v ->
  flt_le target v.
Proof.
  intros prec emax hs. induction hs as [| h tl IH]; intros target best v Hprec Hmax Ht Hbest Heq; simpl in Heq.
  - subst. exact Hbest.
  - destruct (flt_is_nan prec emax h) eqn:Hh; simpl in Heq.
    + eapply IH; eassumption.
    + destruct (flt_leb prec emax target h) eqn:Hle.
      * apply flt_leb_le in Hle; try assumption.
        eapply IH; [exact Hprec | exact Hmax | exact Ht | | exact Heq].
        destruct best as [b|]; [apply flt_le_min; assumption | exact Hle].
      * eapply IH; eassumption.
Qed.

Lemma nearest_ge_flt_spec : forall prec emax target hs v,
  1 < prec -> prec < emax ->
  flt_is_nan prec emax target = false ->
  nearest_ge_flt prec emax target hs = Some v ->
  flt_le target v.
Proof.
  intros prec emax target hs v Hprec Hmax Ht Heq.
  eapply nearest_ge_flt_acc_spec with (best := None); try assumption; [exact I | exact Heq].
Qed.

Definition widen_down_bound (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (hints : list (flt prec emax)) (b : flt prec emax) : flt prec emax :=
  if flt_eqb prec emax b (flt_neg_inf prec emax) then flt_neg_inf prec emax
  else
    match nearest_le_flt prec emax b hints with
    | Some h => h
    | None =>
        let mf := flt_min_fin prec emax Hprec Hmax in
        if flt_ltb prec emax mf b then mf else flt_neg_inf prec emax
    end.

Definition widen_up_bound (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (hints : list (flt prec emax)) (e : flt prec emax) : flt prec emax :=
  if flt_eqb prec emax e (flt_pos_inf prec emax) then flt_pos_inf prec emax
  else
    match nearest_ge_flt prec emax e hints with
    | Some h => h
    | None =>
        let mf := flt_max_fin prec emax Hprec Hmax in
        if flt_ltb prec emax e mf then mf else flt_pos_inf prec emax
    end.

Definition widen (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (hints : list (flt prec emax)) (v1 v2 : fval prec emax) : fval prec emax :=
  match v1, v2 with
  | FNaN, FNaN => FNaN
  | FNaN, FItv lo2 hi2 _ => FItv lo2 hi2 true
  | FItv lo1 hi1 _, FNaN => FItv lo1 hi1 true
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      let lo_base := flt_min prec emax lo1 lo2 in
      let hi_base := flt_max prec emax hi1 hi2 in
      let lo :=
        if flt_eqb prec emax lo1 lo_base then lo_base
        else widen_down_bound prec emax Hprec Hmax hints lo_base
      in
      let hi :=
        if flt_eqb prec emax hi1 hi_base then hi_base
        else widen_up_bound prec emax Hprec Hmax hints hi_base
      in
      FItv lo hi (n1 || n2)
  end.

Lemma widen_down_bound_le : forall prec emax Hprec Hmax hints (b : flt prec emax),
  flt_is_nan prec emax b = false ->
  flt_le (widen_down_bound prec emax Hprec Hmax hints b) b.
Proof.
  intros prec emax Hprec Hmax hints b Hb.
  unfold widen_down_bound.
  destruct (flt_eqb prec emax b (flt_neg_inf prec emax)).
  - apply flt_neg_inf_le; assumption.
  - destruct (nearest_le_flt prec emax b hints) as [h|] eqn:Hn.
    + apply nearest_le_flt_spec with (hs := hints); assumption.
    + destruct (flt_ltb prec emax (flt_min_fin prec emax Hprec Hmax) b) eqn:Hlt.
      * apply flt_lt_le_weak; [exact Hprec | exact Hmax |].
        apply flt_ltb_lt; try assumption; reflexivity.
      * apply flt_neg_inf_le; assumption.
Qed.

Lemma widen_up_bound_ge : forall prec emax Hprec Hmax hints (e : flt prec emax),
  flt_is_nan prec emax e = false ->
  flt_le e (widen_up_bound prec emax Hprec Hmax hints e).
Proof.
  intros prec emax Hprec Hmax hints e He.
  unfold widen_up_bound.
  destruct (flt_eqb prec emax e (flt_pos_inf prec emax)).
  - apply flt_le_pos_inf; assumption.
  - destruct (nearest_ge_flt prec emax e hints) as [h|] eqn:Hn.
    + apply nearest_ge_flt_spec with (hs := hints); assumption.
    + destruct (flt_ltb prec emax e (flt_max_fin prec emax Hprec Hmax)) eqn:Hlt.
      * apply flt_lt_le_weak; [exact Hprec | exact Hmax |].
        apply flt_ltb_lt; try assumption; reflexivity.
      * apply flt_le_pos_inf; assumption.
Qed.

Theorem widen_wf : forall prec emax Hprec Hmax hints (v1 v2 : fval prec emax),
  wf v1 -> wf v2 -> wf (widen prec emax Hprec Hmax hints v1 v2).
Proof.
  intros prec emax Hprec Hmax hints [| lo1 hi1 n1] [| lo2 hi2 n2] Hwf1 Hwf2;
    unfold widen, wf in *; try exact I; try assumption.
  pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
  set (lo_base := flt_min prec emax lo1 lo2).
  set (hi_base := flt_max prec emax hi1 hi2).
  assert (Hlo_nn : flt_is_nan prec emax lo_base = false) by (apply flt_min_is_nan; assumption).
  assert (Hhi_nn : flt_is_nan prec emax hi_base = false) by (apply flt_max_is_nan; assumption).
  assert (Hbase : flt_le lo_base hi_base).
  { eapply flt_le_trans; [exact Hprec | exact Hmax | apply flt_min_le_l; assumption |].
    eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hwf1 | apply flt_max_ge_l; assumption]. }
  assert (Hlo_le : flt_le (if flt_eqb prec emax lo1 lo_base then lo_base
                           else widen_down_bound prec emax Hprec Hmax hints lo_base) lo_base).
  { destruct (flt_eqb prec emax lo1 lo_base);
      [apply flt_le_refl; assumption | apply widen_down_bound_le; exact Hlo_nn]. }
  assert (Hhi_ge : flt_le hi_base (if flt_eqb prec emax hi1 hi_base then hi_base
                                   else widen_up_bound prec emax Hprec Hmax hints hi_base)).
  { destruct (flt_eqb prec emax hi1 hi_base);
      [apply flt_le_refl; assumption | apply widen_up_bound_ge; exact Hhi_nn]. }
  eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hlo_le |].
  eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hbase | exact Hhi_ge].
Qed.

Theorem widen_sound : forall prec emax Hprec Hmax hints (v1 v2 : fval prec emax),
  wf v1 -> wf v2 ->
  forall x, (gamma v1 x \/ gamma v2 x) -> gamma (widen prec emax Hprec Hmax hints v1 v2) x.
Proof.
  intros prec emax Hprec Hmax hints [| lo1 hi1 n1] [| lo2 hi2 n2] Hwf1 Hwf2 x Hx.
  - destruct Hx; exact H.
  - unfold widen, gamma in *. destruct Hx as [H1 | H2].
    + rewrite H1. reflexivity.
    + destruct (flt_is_nan prec emax x); [reflexivity | exact H2].
  - unfold widen, gamma in *. destruct Hx as [H1 | H2].
    + destruct (flt_is_nan prec emax x); [reflexivity | exact H1].
    + rewrite H2. reflexivity.
  - pose proof (join_sound prec emax (FItv lo1 hi1 n1) (FItv lo2 hi2 n2) Hprec Hmax Hwf1 Hwf2 x Hx) as Hj.
    pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    unfold join, widen, gamma in *.
    set (lo_base := flt_min prec emax lo1 lo2) in *.
    set (hi_base := flt_max prec emax hi1 hi2) in *.
    assert (Hlo_nn : flt_is_nan prec emax lo_base = false) by (apply flt_min_is_nan; assumption).
    assert (Hhi_nn : flt_is_nan prec emax hi_base = false) by (apply flt_max_is_nan; assumption).
    destruct (flt_is_nan prec emax x) eqn:Hnx; [exact Hj |].
    destruct Hj as [Hj1 Hj2]. split.
    + destruct (flt_eqb prec emax lo1 lo_base); [exact Hj1 |].
      eapply flt_le_trans; [exact Hprec | exact Hmax | apply widen_down_bound_le; exact Hlo_nn | exact Hj1].
    + destruct (flt_eqb prec emax hi1 hi_base); [exact Hj2 |].
      eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hj2 | apply widen_up_bound_ge; exact Hhi_nn].
Qed.
