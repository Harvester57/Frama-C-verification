From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalCast.

Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Additional interval predicates (all purely discrete, axiom-free)  *)
(** ========================================================================= *)

(** [is_singleton] matches Frama-C [Float_interval.is_singleton]:
    returns [true] on pure [FNaN] (single-NaN abstract semantics) and on
    non-NaN intervals with equal endpoints under total order (distinguishing
    [-0.0] and [+0.0]). *)
Definition is_singleton (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => true
  | FItv lo hi has_nan => flt_eqb prec emax lo hi && negb has_nan
  end.

Theorem is_singleton_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  is_singleton prec emax v = true <->
  (exists x, forall y, gamma v y <-> y = x).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold is_singleton.
  - split.
    + intros _. exists (flt_nan prec emax). intro y.
      unfold gamma. apply flt_is_nan_iff.
    + intros _. reflexivity.
  - pose proof Hwf as [Hlo [Hhi _]].
    rewrite andb_true_iff, flt_eqb_eq, negb_true_iff by assumption.
    split.
    + intros [Heq Hn]. subst hi hn.
      exists lo. intro y. unfold gamma.
      destruct (flt_is_nan prec emax y) eqn:Hy.
      * split; [discriminate | intros ->; congruence].
      * split.
        -- intros [H1 H2]. apply flt_le_antisym; assumption.
        -- intros ->. split; apply flt_le_refl; assumption.
    + intros [x Hx].
      assert (Hlo_g : gamma (FItv lo hi hn) lo).
      { unfold gamma. rewrite Hlo. split; [apply flt_le_refl; assumption | exact Hwf]. }
      assert (Hhi_g : gamma (FItv lo hi hn) hi).
      { unfold gamma. rewrite Hhi. split; [exact Hwf | apply flt_le_refl; assumption]. }
      apply Hx in Hlo_g. apply Hx in Hhi_g.
      split; [congruence |].
      destruct hn; [| reflexivity].
      assert (Hnan_g : gamma (FItv lo hi true) (flt_nan prec emax)) by reflexivity.
      apply Hx in Hnan_g.
      rewrite <- Hnan_g in Hlo_g. rewrite Hlo_g in Hlo. discriminate.
Qed.

(** [has_greater_min_bound] and [has_smaller_max_bound] match Frama-C
    [Float_interval.has_greater_min_bound] and [has_smaller_max_bound]
    (float_interval.ml:480-492): pure total-order comparison returning
    [comparison] (extracted to OCaml [int]: [Eq => 0], [Lt => -1], [Gt => 1]).
    [FNaN] is treated as strictly tighter than any non-NaN interval. *)
Definition has_greater_min_bound (prec emax : Z) (v1 v2 : fval prec emax) : comparison :=
  match v1, v2 with
  | FItv m1 _ _, FItv m2 _ _ => flt_total_compare prec emax m1 m2
  | FNaN, FItv _ _ _ => Datatypes.Gt
  | FItv _ _ _, FNaN => Datatypes.Lt
  | FNaN, FNaN => Datatypes.Eq
  end.

Definition has_smaller_max_bound (prec emax : Z) (v1 v2 : fval prec emax) : comparison :=
  match v1, v2 with
  | FItv _ m1 _, FItv _ m2 _ => flt_total_compare prec emax m2 m1
  | FNaN, FItv _ _ _ => Datatypes.Gt
  | FItv _ _ _, FNaN => Datatypes.Lt
  | FNaN, FNaN => Datatypes.Eq
  end.

Theorem has_greater_min_bound_spec : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax -> wf v1 -> wf v2 ->
  match v1, v2 with
  | FItv m1 _ _, FItv m2 _ _ =>
      (has_greater_min_bound prec emax v1 v2 = Datatypes.Gt <-> flt_lt m2 m1) /\
      (has_greater_min_bound prec emax v1 v2 = Datatypes.Eq <-> m1 = m2) /\
      (has_greater_min_bound prec emax v1 v2 = Datatypes.Lt <-> flt_lt m1 m2)
  | FNaN, FItv _ _ _ => has_greater_min_bound prec emax v1 v2 = Datatypes.Gt
  | FItv _ _ _, FNaN => has_greater_min_bound prec emax v1 v2 = Datatypes.Lt
  | FNaN, FNaN => has_greater_min_bound prec emax v1 v2 = Datatypes.Eq
  end.
Proof.
  intros prec emax [| m1 e1 n1] [| m2 e2 n2] Hprec Hmax Hwf1 Hwf2;
    unfold has_greater_min_bound; try reflexivity.
  destruct Hwf1 as [Hm1 _]. destruct Hwf2 as [Hm2 _].
  rewrite flt_total_compare_rank by assumption.
  rewrite !flt_lt_rank_iff by assumption.
  split; [split | split; [split | split]]; intro H.
  - repeat split; try assumption. apply Z.compare_gt_iff in H. lia.
  - destruct H as [_ [_ H]]. apply Z.compare_gt_iff. lia.
  - apply Z.compare_eq_iff in H. apply flt_rank_inj; assumption.
  - subst m2. apply Z.compare_eq_iff. reflexivity.
  - repeat split; assumption.
  - destruct H as [_ [_ H]]. exact H.
Qed.

Theorem has_greater_min_bound_antisym : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax -> wf v1 -> wf v2 ->
  has_greater_min_bound prec emax v2 v1 = CompOpp (has_greater_min_bound prec emax v1 v2).
Proof.
  intros prec emax [| m1 e1 n1] [| m2 e2 n2] Hprec Hmax Hwf1 Hwf2;
    unfold has_greater_min_bound; try reflexivity.
  destruct Hwf1 as [Hm1 _]. destruct Hwf2 as [Hm2 _].
  rewrite !flt_total_compare_rank by assumption.
  rewrite Z.compare_antisym. reflexivity.
Qed.

Theorem has_smaller_max_bound_spec : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax -> wf v1 -> wf v2 ->
  match v1, v2 with
  | FItv _ m1 _, FItv _ m2 _ =>
      (has_smaller_max_bound prec emax v1 v2 = Datatypes.Gt <-> flt_lt m1 m2) /\
      (has_smaller_max_bound prec emax v1 v2 = Datatypes.Eq <-> m1 = m2) /\
      (has_smaller_max_bound prec emax v1 v2 = Datatypes.Lt <-> flt_lt m2 m1)
  | FNaN, FItv _ _ _ => has_smaller_max_bound prec emax v1 v2 = Datatypes.Gt
  | FItv _ _ _, FNaN => has_smaller_max_bound prec emax v1 v2 = Datatypes.Lt
  | FNaN, FNaN => has_smaller_max_bound prec emax v1 v2 = Datatypes.Eq
  end.
Proof.
  intros prec emax [| b1 m1 n1] [| b2 m2 n2] Hprec Hmax Hwf1 Hwf2;
    unfold has_smaller_max_bound; try reflexivity.
  destruct Hwf1 as [_ [Hm1 _]]. destruct Hwf2 as [_ [Hm2 _]].
  rewrite flt_total_compare_rank by assumption.
  rewrite !flt_lt_rank_iff by assumption.
  split; [split | split; [split | split]]; intro H.
  - repeat split; try assumption. apply Z.compare_gt_iff in H. lia.
  - destruct H as [_ [_ H]]. apply Z.compare_gt_iff. lia.
  - apply Z.compare_eq_iff in H. symmetry. apply flt_rank_inj; assumption.
  - subst m2. apply Z.compare_eq_iff. reflexivity.
  - repeat split; assumption.
  - destruct H as [_ [_ H]]. exact H.
Qed.

Theorem has_smaller_max_bound_antisym : forall prec emax (v1 v2 : fval prec emax),
  1 < prec -> prec < emax -> wf v1 -> wf v2 ->
  has_smaller_max_bound prec emax v2 v1 = CompOpp (has_smaller_max_bound prec emax v1 v2).
Proof.
  intros prec emax [| b1 m1 n1] [| b2 m2 n2] Hprec Hmax Hwf1 Hwf2;
    unfold has_smaller_max_bound; try reflexivity.
  destruct Hwf1 as [_ [Hm1 _]]. destruct Hwf2 as [_ [Hm2 _]].
  rewrite !flt_total_compare_rank by assumption.
  rewrite Z.compare_antisym. reflexivity.
Qed.

(** ========================================================================= *)
(** Part 2: Frama-C-exact [flt_next_frama] / [flt_prev_frama] (discrete!)     *)
(**   Matches [Fval.F.next_float] / [Fval.F.prev_float] (fval.ml:99-132):     *)
(**   infinities are left unchanged, and both -0.0 and +0.0 step directly     *)
(**   to +MIN_SUB (for next) and -MIN_SUB (for prev).                         *)
(** ========================================================================= *)

Definition flt_next_frama (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  if flt_is_inf prec emax x then x
  else flt_next_ieee prec emax Hprec Hmax x.

Definition flt_prev_frama (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (x : flt prec emax) : flt prec emax :=
  if flt_is_inf prec emax x then x
  else flt_prev_ieee prec emax Hprec Hmax x.

Theorem flt_next_frama_pos_inf : forall prec emax Hprec Hmax,
  flt_next_frama prec emax Hprec Hmax (flt_pos_inf prec emax) = flt_pos_inf prec emax.
Proof. intros. reflexivity. Qed.

Theorem flt_next_frama_neg_inf : forall prec emax Hprec Hmax,
  flt_next_frama prec emax Hprec Hmax (flt_neg_inf prec emax) = flt_neg_inf prec emax.
Proof. intros. reflexivity. Qed.

Theorem flt_prev_frama_pos_inf : forall prec emax Hprec Hmax,
  flt_prev_frama prec emax Hprec Hmax (flt_pos_inf prec emax) = flt_pos_inf prec emax.
Proof. intros. reflexivity. Qed.

Theorem flt_prev_frama_neg_inf : forall prec emax Hprec Hmax,
  flt_prev_frama prec emax Hprec Hmax (flt_neg_inf prec emax) = flt_neg_inf prec emax.
Proof. intros. reflexivity. Qed.

Theorem flt_next_frama_neg_zero : forall prec emax Hprec Hmax,
  flt_next_frama prec emax Hprec Hmax (flt_neg_zero prec emax) =
  flt_min_sub prec emax Hprec Hmax.
Proof.
  intros prec emax Hprec Hmax.
  unfold flt_next_frama, flt_next_ieee.
  cbn [flt_is_inf flt_neg_zero flt_zero].
  rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl).
  apply flt_next_pos_zero.
Qed.

Theorem flt_next_frama_pos_zero : forall prec emax Hprec Hmax,
  flt_next_frama prec emax Hprec Hmax (flt_pos_zero prec emax) =
  flt_min_sub prec emax Hprec Hmax.
Proof.
  intros prec emax Hprec Hmax.
  unfold flt_next_frama, flt_next_ieee.
  cbn [flt_is_inf flt_pos_zero flt_neg_zero flt_zero flt_eqb flt_total_compare].
  apply flt_next_pos_zero.
Qed.

Theorem flt_prev_frama_pos_zero : forall prec emax Hprec Hmax,
  flt_prev_frama prec emax Hprec Hmax (flt_pos_zero prec emax) =
  flt_neg prec emax (flt_min_sub prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax.
  unfold flt_prev_frama, flt_prev_ieee.
  cbn [flt_is_inf flt_pos_zero flt_zero].
  rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl).
  rewrite flt_prev_eq_neg_next_neg.
  cbn [flt_neg flt_neg_zero flt_zero Bopp].
  change (@B754_zero prec emax false) with (flt_pos_zero prec emax).
  rewrite flt_next_pos_zero. reflexivity.
Qed.

Theorem flt_prev_frama_neg_zero : forall prec emax Hprec Hmax,
  flt_prev_frama prec emax Hprec Hmax (flt_neg_zero prec emax) =
  flt_neg prec emax (flt_min_sub prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax.
  unfold flt_prev_frama, flt_prev_ieee.
  cbn [flt_is_inf flt_neg_zero flt_pos_zero flt_zero flt_eqb flt_total_compare].
  rewrite flt_prev_eq_neg_next_neg.
  cbn [flt_neg flt_neg_zero flt_zero Bopp].
  change (@B754_zero prec emax false) with (flt_pos_zero prec emax).
  rewrite flt_next_pos_zero. reflexivity.
Qed.

Theorem flt_next_frama_finite_gt : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_lt x (flt_next_frama prec emax Hprec Hmax x) /\
  flt_ieee_compare prec emax x (flt_next_frama prec emax Hprec Hmax x) = Some Datatypes.Lt.
Proof.
  intros prec emax Hprec Hmax x Hfin.
  pose proof (proj1 (flt_is_finite_spec prec emax x) Hfin) as [Hnx Hni].
  unfold flt_next_frama. rewrite Hni.
  unfold flt_next_ieee.
  destruct (flt_eqb prec emax x (flt_neg_zero prec emax)) eqn:Ez.
  - apply flt_eqb_eq in Ez; try assumption. subst x.
    rewrite flt_next_pos_zero.
    split.
    + apply flt_lt_rank_iff; try assumption.
      cbn [flt_neg_zero flt_zero flt_min_sub flt_is_nan flt_rank].
      unfold mag_rank. repeat split; try reflexivity; lia.
    + reflexivity.
  - assert (Hne_pi : x <> flt_pos_inf prec emax) by (intros ->; discriminate).
    pose proof (flt_next_gt prec emax Hprec Hmax x Hnx Hne_pi) as Hlt.
    split; [exact Hlt |].
    pose proof (flt_next_rank prec emax Hprec Hmax x Hnx) as [Hnnx Hnr].
    rewrite flt_ieee_compare_non_nan by assumption.
    destruct (flt_is_nan prec emax x) eqn:Hnx2; [discriminate |].
    assert (Hnot_zpair : ~ (x = flt_neg_zero prec emax /\
                            flt_next prec emax Hprec Hmax x = flt_pos_zero prec emax)).
    { intros [Hx0 _]. subst x.
      rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Ez. discriminate. }
    destruct x as [[] | [] | | s m e Hb]; cbn [flt_is_finite is_finite] in Hfin; try discriminate.
    + (* +0.0 *)
      change (@B754_zero prec emax false) with (flt_pos_zero prec emax).
      rewrite flt_next_pos_zero. reflexivity.
    + (* finite nonzero *)
      destruct Hlt as [_ [_ Hcmp]].
      destruct (flt_next prec emax Hprec Hmax (@B754_finite prec emax s m e Hb))
        as [sn | sn | | sn mn en Hbn]; simpl in *; try discriminate; congruence.
Qed.

Theorem flt_next_frama_adjacent : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_nan prec emax y = false ->
  flt_ieee_compare prec emax x y = Some Datatypes.Lt ->
  flt_le (flt_next_frama prec emax Hprec Hmax x) y.
Proof.
  intros prec emax Hprec Hmax x y Hfin Hy Hlt.
  pose proof (proj1 (flt_is_finite_spec prec emax x) Hfin) as [Hnx Hni].
  unfold flt_next_frama. rewrite Hni.
  apply flt_next_ieee_adjacent; assumption.
Qed.

Theorem flt_prev_frama_finite_lt : forall prec emax Hprec Hmax (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_lt (flt_prev_frama prec emax Hprec Hmax x) x /\
  flt_ieee_compare prec emax (flt_prev_frama prec emax Hprec Hmax x) x = Some Datatypes.Lt.
Proof.
  intros prec emax Hprec Hmax x Hfin.
  pose proof (proj1 (flt_is_finite_spec prec emax x) Hfin) as [Hnx Hni].
  unfold flt_prev_frama. rewrite Hni.
  unfold flt_prev_ieee.
  destruct (flt_eqb prec emax x (flt_pos_zero prec emax)) eqn:Ez.
  - apply flt_eqb_eq in Ez; try assumption. subst x.
    rewrite flt_prev_eq_neg_next_neg.
    cbn [flt_neg flt_neg_zero flt_zero Bopp].
    change (@B754_zero prec emax false) with (flt_pos_zero prec emax).
    rewrite flt_next_pos_zero.
    split.
    + apply flt_lt_rank_iff; try assumption.
      cbn [flt_neg flt_min_sub flt_pos_zero flt_zero flt_is_nan flt_rank Bopp negb].
      unfold mag_rank. repeat split; try reflexivity; lia.
    + reflexivity.
  - assert (Hne_ni : x <> flt_neg_inf prec emax) by (intros ->; discriminate).
    pose proof (flt_prev_lt prec emax Hprec Hmax x Hnx Hne_ni) as Hlt.
    split; [exact Hlt |].
    pose proof (flt_prev_rank prec emax Hprec Hmax x Hnx) as [Hnpx Hpr].
    rewrite flt_ieee_compare_non_nan by assumption.
    destruct x as [[] | [] | | s m e Hb]; cbn [flt_is_finite is_finite] in Hfin; try discriminate.
    + (* -0.0 *)
      change (@B754_zero prec emax true) with (flt_neg_zero prec emax).
      rewrite flt_prev_eq_neg_next_neg.
      cbn [flt_neg flt_neg_zero flt_zero Bopp].
      change (@B754_zero prec emax false) with (flt_pos_zero prec emax).
      rewrite flt_next_pos_zero. reflexivity.
    + (* finite nonzero *)
      destruct Hlt as [_ [_ Hcmp]].
      destruct (flt_prev prec emax Hprec Hmax (@B754_finite prec emax s m e Hb))
        as [sn | sn | | sn mn en Hbn]; simpl in *; try discriminate; congruence.
Qed.

Theorem flt_prev_frama_adjacent : forall prec emax Hprec Hmax (x y : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_nan prec emax y = false ->
  flt_ieee_compare prec emax y x = Some Datatypes.Lt ->
  flt_le y (flt_prev_frama prec emax Hprec Hmax x).
Proof.
  intros prec emax Hprec Hmax x y Hfin Hy Hlt.
  pose proof (proj1 (flt_is_finite_spec prec emax x) Hfin) as [Hnx Hni].
  unfold flt_prev_frama. rewrite Hni.
  apply flt_prev_ieee_adjacent; assumption.
Qed.

(** ========================================================================= *)
(** Part 3: Verified [widen_hints] with binary64 -> binary32 DN/UP rounding   *)
(**   Fixes Trap #10: Frama-C passes binary64 hints ([Datatype.Float.Set.t])  *)
(**   into [widen Single]. Selecting in binary64 and rounding DN (lower) /    *)
(**   UP (upper) to [Single] guarantees binary32 representability & soundness *)
(**   with zero intermediate list allocation.                                 *)
(** ========================================================================= *)

Definition widen_down_bound_d2s (hints : list (flt (prec_of Double) (emax_of Double)))
  (b : flt (prec_of Single) (emax_of Single)) : flt (prec_of Single) (emax_of Single) :=
  if flt_eqb (prec_of Single) (emax_of Single) b (flt_neg_inf (prec_of Single) (emax_of Single))
  then flt_neg_inf (prec_of Single) (emax_of Single)
  else
    let b_d := flt_conv (prec_of Single) (emax_of Single)
                 (prec_of Double) (emax_of Double)
                 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE b in
    match nearest_le_flt (prec_of Double) (emax_of Double) b_d hints with
    | Some h =>
        flt_conv (prec_of Double) (emax_of Double)
          (prec_of Single) (emax_of Single)
          (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_DN h
    | None =>
        let mf := flt_min_fin (prec_of Single) (emax_of Single)
                    (prec_of_gt_1 Single) (prec_of_lt_emax Single) in
        if flt_ltb (prec_of Single) (emax_of Single) mf b then mf
        else flt_neg_inf (prec_of Single) (emax_of Single)
    end.

Definition widen_up_bound_d2s (hints : list (flt (prec_of Double) (emax_of Double)))
  (e : flt (prec_of Single) (emax_of Single)) : flt (prec_of Single) (emax_of Single) :=
  if flt_eqb (prec_of Single) (emax_of Single) e (flt_pos_inf (prec_of Single) (emax_of Single))
  then flt_pos_inf (prec_of Single) (emax_of Single)
  else
    let e_d := flt_conv (prec_of Single) (emax_of Single)
                 (prec_of Double) (emax_of Double)
                 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE e in
    match nearest_ge_flt (prec_of Double) (emax_of Double) e_d hints with
    | Some h =>
        flt_conv (prec_of Double) (emax_of Double)
          (prec_of Single) (emax_of Single)
          (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_UP h
    | None =>
        let mf := flt_max_fin (prec_of Single) (emax_of Single)
                    (prec_of_gt_1 Single) (prec_of_lt_emax Single) in
        if flt_ltb (prec_of Single) (emax_of Single) e mf then mf
        else flt_pos_inf (prec_of Single) (emax_of Single)
    end.

Definition widen_hints_single (hints : list (flt (prec_of Double) (emax_of Double)))
  (v1 v2 : fval (prec_of Single) (emax_of Single)) : fval (prec_of Single) (emax_of Single) :=
  match v1, v2 with
  | FNaN, FNaN => FNaN
  | FNaN, FItv lo2 hi2 _ => FItv lo2 hi2 true
  | FItv lo1 hi1 _, FNaN => FItv lo1 hi1 true
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      let lo_base := flt_min (prec_of Single) (emax_of Single) lo1 lo2 in
      let hi_base := flt_max (prec_of Single) (emax_of Single) hi1 hi2 in
      let lo :=
        if flt_eqb (prec_of Single) (emax_of Single) lo1 lo_base then lo_base
        else widen_down_bound_d2s hints lo_base
      in
      let hi :=
        if flt_eqb (prec_of Single) (emax_of Single) hi1 hi_base then hi_base
        else widen_up_bound_d2s hints hi_base
      in
      FItv lo hi (n1 || n2)
  end.

Definition widen_hints (p : fprec)
  (hints : list (flt (prec_of Double) (emax_of Double)))
  (v1 v2 : fval (prec_of p) (emax_of p)) : fval (prec_of p) (emax_of p) :=
  match p as q
    return fval (prec_of q) (emax_of q) -> fval (prec_of q) (emax_of q) ->
           fval (prec_of q) (emax_of q)
  with
  | Single => widen_hints_single hints
  | Double | Long_Double | Real =>
      FvalLattice.widen (prec_of Double) (emax_of Double)
        (prec_of_gt_1 Double) (prec_of_lt_emax Double) hints
  end v1 v2.

Lemma widen_down_bound_d2s_le : forall hints b,
  flt_is_nan (prec_of Single) (emax_of Single) b = false ->
  flt_le (widen_down_bound_d2s hints b) b.
Proof.
  intros hints b Hb.
  unfold widen_down_bound_d2s.
  destruct (flt_eqb (prec_of Single) (emax_of Single) b
                    (flt_neg_inf (prec_of Single) (emax_of Single))).
  - apply flt_neg_inf_le; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hb].
  - set (b_d := flt_conv (prec_of Single) (emax_of Single)
                  (prec_of Double) (emax_of Double)
                  (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE b).
    assert (Hb_d : flt_is_nan (prec_of Double) (emax_of Double) b_d = false).
    { unfold b_d. rewrite flt_conv_is_nan. exact Hb. }
    destruct (nearest_le_flt (prec_of Double) (emax_of Double) b_d hints) as [h|] eqn:Hn.
    + pose proof (nearest_le_flt_spec (prec_of Double) (emax_of Double) b_d hints h
                    (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hb_d Hn) as Hle.
      assert (Hrt : flt_conv (prec_of Double) (emax_of Double)
                      (prec_of Single) (emax_of Single)
                      (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_DN b_d = b).
      { unfold b_d. apply flt_conv_roundtrip; unfold prec_of, emax_of; lia. }
      rewrite <- Hrt.
      apply flt_conv_mono; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hle].
    + destruct (flt_ltb (prec_of Single) (emax_of Single)
                  (flt_min_fin (prec_of Single) (emax_of Single)
                     (prec_of_gt_1 Single) (prec_of_lt_emax Single)) b) eqn:Hlt.
      * apply flt_lt_le_weak; [apply prec_of_gt_1 | apply prec_of_lt_emax |].
        apply flt_ltb_lt; [apply prec_of_gt_1 | apply prec_of_lt_emax | reflexivity | exact Hb | exact Hlt].
      * apply flt_neg_inf_le; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hb].
Qed.

Lemma widen_up_bound_d2s_ge : forall hints e,
  flt_is_nan (prec_of Single) (emax_of Single) e = false ->
  flt_le e (widen_up_bound_d2s hints e).
Proof.
  intros hints e He.
  unfold widen_up_bound_d2s.
  destruct (flt_eqb (prec_of Single) (emax_of Single) e
                    (flt_pos_inf (prec_of Single) (emax_of Single))).
  - apply flt_le_pos_inf; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact He].
  - set (e_d := flt_conv (prec_of Single) (emax_of Single)
                  (prec_of Double) (emax_of Double)
                  (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE e).
    assert (He_d : flt_is_nan (prec_of Double) (emax_of Double) e_d = false).
    { unfold e_d. rewrite flt_conv_is_nan. exact He. }
    destruct (nearest_ge_flt (prec_of Double) (emax_of Double) e_d hints) as [h|] eqn:Hn.
    + pose proof (nearest_ge_flt_spec (prec_of Double) (emax_of Double) e_d hints h
                    (prec_of_gt_1 Double) (prec_of_lt_emax Double) He_d Hn) as Hle.
      assert (Hrt : flt_conv (prec_of Double) (emax_of Double)
                      (prec_of Single) (emax_of Single)
                      (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_UP e_d = e).
      { unfold e_d. apply flt_conv_roundtrip; unfold prec_of, emax_of; lia. }
      rewrite <- Hrt.
      apply flt_conv_mono; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hle].
    + destruct (flt_ltb (prec_of Single) (emax_of Single) e
                  (flt_max_fin (prec_of Single) (emax_of Single)
                     (prec_of_gt_1 Single) (prec_of_lt_emax Single))) eqn:Hlt.
      * apply flt_lt_le_weak; [apply prec_of_gt_1 | apply prec_of_lt_emax |].
        apply flt_ltb_lt; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact He | reflexivity | exact Hlt].
      * apply flt_le_pos_inf; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact He].
Qed.

Theorem widen_hints_single_wf : forall hints v1 v2,
  wf v1 -> wf v2 -> wf (widen_hints_single hints v1 v2).
Proof.
  intros hints [| lo1 hi1 n1] [| lo2 hi2 n2] Hwf1 Hwf2;
    unfold widen_hints_single, wf in *; try exact I; try assumption.
  pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
  set (lo_base := flt_min (prec_of Single) (emax_of Single) lo1 lo2).
  set (hi_base := flt_max (prec_of Single) (emax_of Single) hi1 hi2).
  assert (Hlo_nn : flt_is_nan (prec_of Single) (emax_of Single) lo_base = false)
    by (apply flt_min_is_nan; assumption).
  assert (Hhi_nn : flt_is_nan (prec_of Single) (emax_of Single) hi_base = false)
    by (apply flt_max_is_nan; assumption).
  assert (Hbase : flt_le lo_base hi_base).
  { eapply flt_le_trans; [apply prec_of_gt_1 | apply prec_of_lt_emax |
      apply flt_min_le_l; try apply prec_of_gt_1; try apply prec_of_lt_emax; assumption |].
    eapply flt_le_trans; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf1 |
      apply flt_max_ge_l; try apply prec_of_gt_1; try apply prec_of_lt_emax; assumption]. }
  assert (Hlo_le : flt_le (if flt_eqb (prec_of Single) (emax_of Single) lo1 lo_base then lo_base
                           else widen_down_bound_d2s hints lo_base) lo_base).
  { destruct (flt_eqb (prec_of Single) (emax_of Single) lo1 lo_base);
      [apply flt_le_refl; try apply prec_of_gt_1; try apply prec_of_lt_emax; exact Hlo_nn
      | apply widen_down_bound_d2s_le; exact Hlo_nn]. }
  assert (Hhi_ge : flt_le hi_base (if flt_eqb (prec_of Single) (emax_of Single) hi1 hi_base then hi_base
                                   else widen_up_bound_d2s hints hi_base)).
  { destruct (flt_eqb (prec_of Single) (emax_of Single) hi1 hi_base);
      [apply flt_le_refl; try apply prec_of_gt_1; try apply prec_of_lt_emax; exact Hhi_nn
      | apply widen_up_bound_d2s_ge; exact Hhi_nn]. }
  eapply flt_le_trans; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hlo_le |].
  eapply flt_le_trans; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hbase | exact Hhi_ge].
Qed.

Theorem widen_hints_single_sound : forall hints v1 v2 x,
  wf v1 -> wf v2 ->
  (gamma v1 x \/ gamma v2 x) ->
  gamma (widen_hints_single hints v1 v2) x.
Proof.
  intros hints [| lo1 hi1 n1] [| lo2 hi2 n2] x Hwf1 Hwf2 Hx.
  - destruct Hx; exact H.
  - unfold widen_hints_single, gamma in *. destruct Hx as [H1 | H2].
    + rewrite H1. reflexivity.
    + destruct (flt_is_nan (prec_of Single) (emax_of Single) x); [reflexivity | exact H2].
  - unfold widen_hints_single, gamma in *. destruct Hx as [H1 | H2].
    + destruct (flt_is_nan (prec_of Single) (emax_of Single) x); [reflexivity | exact H1].
    + rewrite H2. reflexivity.
  - pose proof (join_sound (prec_of Single) (emax_of Single)
                  (FItv lo1 hi1 n1) (FItv lo2 hi2 n2)
                  (prec_of_gt_1 Single) (prec_of_lt_emax Single) Hwf1 Hwf2 x Hx) as Hj.
    pose proof Hwf1 as [Hlo1 [Hhi1 _]]. pose proof Hwf2 as [Hlo2 [Hhi2 _]].
    unfold join, widen_hints_single, gamma in *.
    set (lo_base := flt_min (prec_of Single) (emax_of Single) lo1 lo2) in *.
    set (hi_base := flt_max (prec_of Single) (emax_of Single) hi1 hi2) in *.
    assert (Hlo_nn : flt_is_nan (prec_of Single) (emax_of Single) lo_base = false)
      by (apply flt_min_is_nan; assumption).
    assert (Hhi_nn : flt_is_nan (prec_of Single) (emax_of Single) hi_base = false)
      by (apply flt_max_is_nan; assumption).
    destruct (flt_is_nan (prec_of Single) (emax_of Single) x) eqn:Hnx; [exact Hj |].
    destruct Hj as [Hj1 Hj2]. split.
    + destruct (flt_eqb (prec_of Single) (emax_of Single) lo1 lo_base); [exact Hj1 |].
      eapply flt_le_trans; [apply prec_of_gt_1 | apply prec_of_lt_emax |
        apply widen_down_bound_d2s_le; exact Hlo_nn | exact Hj1].
    + destruct (flt_eqb (prec_of Single) (emax_of Single) hi1 hi_base); [exact Hj2 |].
      eapply flt_le_trans; [apply prec_of_gt_1 | apply prec_of_lt_emax |
        exact Hj2 | apply widen_up_bound_d2s_ge; exact Hhi_nn].
Qed.

Theorem widen_hints_wf : forall p hints v1 v2,
  wf v1 -> wf v2 -> wf (widen_hints p hints v1 v2).
Proof.
  intros [] hints v1 v2 H1 H2; simpl;
    [apply widen_hints_single_wf | apply widen_wf | apply widen_wf | apply widen_wf];
    assumption.
Qed.

Theorem widen_hints_sound : forall p hints v1 v2 x,
  wf v1 -> wf v2 ->
  (gamma v1 x \/ gamma v2 x) ->
  gamma (widen_hints p hints v1 v2) x.
Proof.
  intros [] hints v1 v2 x H1 H2 Hx; simpl;
    [apply widen_hints_single_sound | apply widen_sound | apply widen_sound | apply widen_sound];
    assumption.
Qed.

Theorem widen_hints_included : forall p hints v1 v2,
  wf v1 -> wf v2 ->
  is_included (prec_of p) (emax_of p) v1 (widen_hints p hints v1 v2) = true /\
  is_included (prec_of p) (emax_of p) v2 (widen_hints p hints v1 v2) = true.
Proof.
  intros p hints v1 v2 H1 H2.
  pose proof (widen_hints_wf p hints v1 v2 H1 H2) as Hw.
  split; apply is_included_complete;
    try apply prec_of_gt_1; try apply prec_of_lt_emax; try assumption;
    intros x Hx; apply widen_hints_sound; [exact H1 | exact H2 | left; exact Hx
                                         | exact H1 | exact H2 | right; exact Hx].
Qed.

(** ========================================================================= *)
(** Part 4: Verified [fval_subdivide] (100% purely discrete, axiom-free!)     *)
(**   Matches Frama-C [Float_interval.subdivide] (float_interval.ml:1194-1227)*)
(**   with overflow-free midpoint computation [b + (e - b)/2] / [e + (b-e)/2] *)
(**   and verified discrete guard ensuring exact covering, disjointness, wf,  *)
(**   strict progress, and [None <-> is_singleton].                           *)
(** ========================================================================= *)

Definition subdiv_avg_candidate (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (b e : flt prec emax) : flt prec emax :=
  let sb := flt_sign prec emax b in
  let se := flt_sign prec emax e in
  if sb && negb se then
    flt_neg_zero prec emax
  else
    let two := flt_of_Z prec emax Hprec Hmax mode_NE 2 in
    if sb && se then
      (* Both negative: e +_DN ((b -_DN e) /_DN 2) avoids overflow *)
      let diff := flt_sub prec emax Hprec Hmax mode_DN b e in
      let half := flt_div prec emax Hprec Hmax mode_DN diff two in
      flt_add prec emax Hprec Hmax mode_DN e half
    else
      (* Both non-negative: b +_DN ((e -_DN b) /_DN 2) avoids overflow *)
      let diff := flt_sub prec emax Hprec Hmax mode_DN e b in
      let half := flt_div prec emax Hprec Hmax mode_DN diff two in
      flt_add prec emax Hprec Hmax mode_DN b half.

Definition fval_subdivide (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (v : fval prec emax) : option (fval prec emax * fval prec emax) :=
  match v with
  | FNaN => None
  | FItv b e true => Some (FItv b e false, FNaN)
  | FItv b e false =>
      if flt_eqb prec emax b e then None
      else if flt_eqb prec emax b (flt_neg_inf prec emax) then
        Some (FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false,
              FItv (flt_min_fin prec emax Hprec Hmax) e false)
      else if flt_eqb prec emax e (flt_pos_inf prec emax) then
        Some (FItv b (flt_max_fin prec emax Hprec Hmax) false,
              FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) false)
      else
        let nb := flt_next prec emax Hprec Hmax b in
        if flt_eqb prec emax nb e then
          Some (FItv b b false, FItv e e false)
        else
          let m0 := subdiv_avg_candidate prec emax Hprec Hmax b e in
          let mid :=
            if negb (flt_is_nan prec emax m0) &&
               flt_leb prec emax b m0 &&
               flt_ltb prec emax m0 e
            then m0 else b
          in
          let smid := flt_next prec emax Hprec Hmax mid in
          Some (FItv b mid false, FItv smid e false)
  end.

Lemma subdiv_split_properties : forall prec emax Hprec Hmax
  (b e mid : flt prec emax),
  flt_le b mid ->
  flt_lt mid e ->
  let smid := flt_next prec emax Hprec Hmax mid in
  wf (FItv b mid false) /\
  wf (FItv smid e false) /\
  (forall x, gamma (FItv b e false) x <->
             gamma (FItv b mid false) x \/ gamma (FItv smid e false) x) /\
  (forall x, ~ (gamma (FItv b mid false) x /\ gamma (FItv smid e false) x)) /\
  (exists x1, gamma (FItv b mid false) x1 /\ ~ gamma (FItv smid e false) x1) /\
  (exists x2, gamma (FItv smid e false) x2 /\ ~ gamma (FItv b mid false) x2).
Proof.
  intros prec emax Hprec Hmax b e mid Hb_mid Hmid_e smid.
  pose proof Hb_mid as [Hnb [Hnmid _]].
  pose proof Hmid_e as [_ [Hne _]].
  assert (Hmid_ne_pi : mid <> flt_pos_inf prec emax).
  { intros ->.
    apply flt_lt_rank_iff in Hmid_e; try assumption.
    pose proof (flt_rank_bounds prec emax e Hprec Hmax Hne) as [_ Hhi].
    cbn [flt_pos_inf flt_inf flt_rank] in Hmid_e. lia. }
  assert (Hmid_lt_smid : flt_lt mid smid)
    by (unfold smid; apply flt_next_gt; assumption).
  assert (Hsmid_le_e : flt_le smid e)
    by (unfold smid; apply flt_next_adjacent; exact Hmid_e).
  assert (Hnsmid : flt_is_nan prec emax smid = false)
    by (destruct Hsmid_le_e as [H _]; exact H).
  assert (Hb_le_e : flt_le b e).
  { eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hb_mid |
      apply flt_lt_le_weak; assumption]. }
  split; [exact Hb_mid | split; [exact Hsmid_le_e | split; [intro x; split | split; [intro x | split]]]].
  - (* gamma (FItv b e false) x -> gamma i1 x \/ gamma i2 x *)
    intro Hx. unfold gamma in *.
    destruct (flt_is_nan prec emax x) eqn:Hnx; [discriminate |].
    destruct Hx as [Hbx Hxe].
    destruct (flt_leb prec emax x mid) eqn:Hxm.
    + left. split; [exact Hbx | apply flt_leb_le; assumption].
    + right. split; [| exact Hxe].
      apply flt_next_adjacent; try assumption.
      apply flt_lt_rank_iff; try assumption.
      repeat split; try assumption.
      destruct (Z_lt_ge_dec (flt_rank prec emax mid) (flt_rank prec emax x)) as [Hlt | Hge];
        [exact Hlt |].
      exfalso.
      assert (Hle' : flt_le x mid)
        by (apply flt_le_rank_iff; try assumption; repeat split; try assumption; lia).
      apply flt_leb_le in Hle'; try assumption. congruence.
  - (* gamma i1 x \/ gamma i2 x -> gamma (FItv b e false) x *)
    intros [H1 | H2]; unfold gamma in *;
      destruct (flt_is_nan prec emax x) eqn:Hnx; try discriminate.
    + destruct H1 as [Hbx Hxm]. split; [exact Hbx |].
      eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hxm |
        apply flt_lt_le_weak; assumption].
    + destruct H2 as [Hsmx Hxe]. split; [| exact Hxe].
      eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hb_mid |].
      eapply flt_le_trans; [exact Hprec | exact Hmax |
        apply flt_lt_le_weak; [exact Hprec | exact Hmax | exact Hmid_lt_smid] | exact Hsmx].
  - (* Disjoint *)
    intros [H1 H2]. unfold gamma in *.
    destruct (flt_is_nan prec emax x) eqn:Hnx; [discriminate |].
    destruct H1 as [_ Hxm]. destruct H2 as [Hsmx _].
    assert (Hsm_m : flt_le smid mid)
      by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hsmx | exact Hxm]).
    apply flt_le_rank_iff in Hsm_m; try assumption.
    apply flt_lt_rank_iff in Hmid_lt_smid; try assumption. lia.
  - (* Progress 1: witness b in i1 \ i2 *)
    exists b. unfold gamma. rewrite Hnb.
    split; [split; [apply flt_le_refl; assumption | exact Hb_mid] |].
    intros [Hsm_b _].
    assert (Hsm_m : flt_le smid mid)
      by (eapply flt_le_trans; [exact Hprec | exact Hmax | exact Hsm_b | exact Hb_mid]).
    apply flt_le_rank_iff in Hsm_m; try assumption.
    apply flt_lt_rank_iff in Hmid_lt_smid; try assumption. lia.
  - (* Progress 2: witness e in i2 \ i1 *)
    exists e. unfold gamma. rewrite Hne.
    split; [split; [exact Hsmid_le_e | apply flt_le_refl; assumption] |].
    intros [_ He_m].
    apply flt_le_rank_iff in He_m; try assumption.
    apply flt_lt_rank_iff in Hmid_e; try assumption. lia.
Qed.

Lemma fval_subdivide_full : forall prec emax Hprec Hmax (v v1 v2 : fval prec emax),
  wf v ->
  fval_subdivide prec emax Hprec Hmax v = Some (v1, v2) ->
  wf v1 /\ wf v2 /\
  (forall x, gamma v x <-> (gamma v1 x \/ gamma v2 x)) /\
  (forall x, ~ (gamma v1 x /\ gamma v2 x)) /\
  (exists x1, gamma v1 x1 /\ ~ gamma v2 x1) /\
  (exists x2, gamma v2 x2 /\ ~ gamma v1 x2).
Proof.
  intros prec emax Hprec Hmax [| b e [|]] v1 v2 Hwf Hsub;
    unfold fval_subdivide in Hsub; try discriminate.
  - (* FItv b e true -> (FItv b e false, FNaN) *)
    inversion Hsub; subst v1 v2; clear Hsub.
    pose proof Hwf as [Hnb [Hne _]].
    split; [exact Hwf | split; [exact I | split; [intro x; split | split; [intro x | split]]]].
    + intro Hx. unfold gamma in *.
      destruct (flt_is_nan prec emax x) eqn:Hnx; [right; reflexivity | left; exact Hx].
    + intros [H1 | H2]; unfold gamma in *;
        destruct (flt_is_nan prec emax x) eqn:Hnx; try reflexivity; try discriminate; exact H1.
    + intros [H1 H2]. unfold gamma in *. rewrite H2 in H1. discriminate.
    + exists b. unfold gamma. rewrite Hnb.
      split; [split; [apply flt_le_refl; assumption | exact Hwf] | discriminate].
    + exists (flt_nan prec emax). unfold gamma. simpl.
      split; [reflexivity | discriminate].
  - (* FItv b e false *)
    pose proof Hwf as [Hnb [Hne _]].
    destruct (flt_eqb prec emax b e) eqn:Hbe; [discriminate |].
    assert (Hb_lt_e : flt_lt b e).
    { apply flt_lt_rank_iff; try assumption.
      apply flt_le_rank_iff in Hwf; try assumption.
      destruct Hwf as [_ [_ Hr]].
      repeat split; try assumption.
      destruct (Z.eq_dec (flt_rank prec emax b) (flt_rank prec emax e)) as [Heq | Hneq]; [| lia].
      exfalso. apply flt_rank_inj in Heq; try assumption. subst e.
      rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hbe. discriminate. }
    destruct (flt_eqb prec emax b (flt_neg_inf prec emax)) eqn:Hb_ni.
    + apply flt_eqb_eq in Hb_ni; try assumption. subst b.
      inversion Hsub; subst v1 v2; clear Hsub.
      rewrite <- (flt_next_neg_inf prec emax Hprec Hmax).
      apply subdiv_split_properties; [apply flt_le_refl; try assumption; reflexivity | exact Hb_lt_e].
    + destruct (flt_eqb prec emax e (flt_pos_inf prec emax)) eqn:He_pi.
      * apply flt_eqb_eq in He_pi; try assumption. subst e.
        inversion Hsub; subst v1 v2; clear Hsub.
        assert (Hb_le_mf : flt_le b (flt_max_fin prec emax Hprec Hmax)).
        { rewrite <- (flt_prev_pos_inf prec emax Hprec Hmax).
          apply flt_prev_adjacent; exact Hb_lt_e. }
        assert (Hmf_lt_pi : flt_lt (flt_max_fin prec emax Hprec Hmax) (flt_pos_inf prec emax)).
        { rewrite <- (flt_next_max_fin prec emax Hprec Hmax).
          apply flt_next_gt; [reflexivity |].
          intro Heq. pose proof (f_equal (flt_rank prec emax) Heq) as Hr.
          rewrite flt_max_fin_rank in Hr. cbn [flt_pos_inf flt_inf flt_rank] in Hr. lia. }
        pose proof (subdiv_split_properties prec emax Hprec Hmax b (flt_pos_inf prec emax)
                      (flt_max_fin prec emax Hprec Hmax) Hb_le_mf Hmf_lt_pi) as Hres.
        rewrite flt_next_max_fin in Hres. exact Hres.
      * destruct (flt_eqb prec emax (flt_next prec emax Hprec Hmax b) e) eqn:Hadj.
        -- apply flt_eqb_eq in Hadj; try assumption.
           inversion Hsub; subst v1 v2; clear Hsub.
           pose proof (subdiv_split_properties prec emax Hprec Hmax b e b
                         (flt_le_refl prec emax b Hprec Hmax Hnb) Hb_lt_e) as Hres.
           rewrite Hadj in Hres. exact Hres.
        -- inversion Hsub; subst v1 v2; clear Hsub.
           set (m0 := subdiv_avg_candidate prec emax Hprec Hmax b e).
           destruct (negb (flt_is_nan prec emax m0) &&
                     flt_leb prec emax b m0 &&
                     flt_ltb prec emax m0 e) eqn:Hguard.
           ++ rewrite !andb_true_iff, negb_true_iff in Hguard.
              destruct Hguard as [[Hnm0 Hbm0] Hm0e].
              apply flt_leb_le in Hbm0; try assumption.
              apply flt_ltb_lt in Hm0e; try assumption.
              apply subdiv_split_properties; assumption.
           ++ apply subdiv_split_properties; [apply flt_le_refl; assumption | exact Hb_lt_e].
Qed.

Theorem fval_subdivide_wf : forall prec emax Hprec Hmax (v v1 v2 : fval prec emax),
  wf v ->
  fval_subdivide prec emax Hprec Hmax v = Some (v1, v2) ->
  wf v1 /\ wf v2.
Proof.
  intros prec emax Hprec Hmax v v1 v2 Hwf Hsub.
  destruct (fval_subdivide_full prec emax Hprec Hmax v v1 v2 Hwf Hsub) as [H1 [H2 _]].
  split; assumption.
Qed.

Theorem fval_subdivide_sound : forall prec emax Hprec Hmax (v v1 v2 : fval prec emax),
  wf v ->
  fval_subdivide prec emax Hprec Hmax v = Some (v1, v2) ->
  forall x, gamma v x <-> (gamma v1 x \/ gamma v2 x).
Proof.
  intros prec emax Hprec Hmax v v1 v2 Hwf Hsub.
  destruct (fval_subdivide_full prec emax Hprec Hmax v v1 v2 Hwf Hsub) as [_ [_ [Hcov _]]].
  exact Hcov.
Qed.

Theorem fval_subdivide_disjoint : forall prec emax Hprec Hmax (v v1 v2 : fval prec emax),
  wf v ->
  fval_subdivide prec emax Hprec Hmax v = Some (v1, v2) ->
  forall x, ~ (gamma v1 x /\ gamma v2 x).
Proof.
  intros prec emax Hprec Hmax v v1 v2 Hwf Hsub.
  destruct (fval_subdivide_full prec emax Hprec Hmax v v1 v2 Hwf Hsub) as [_ [_ [_ [Hdisj _]]]].
  exact Hdisj.
Qed.

Theorem fval_subdivide_progress : forall prec emax Hprec Hmax (v v1 v2 : fval prec emax),
  wf v ->
  fval_subdivide prec emax Hprec Hmax v = Some (v1, v2) ->
  (exists x1, gamma v1 x1 /\ ~ gamma v2 x1) /\
  (exists x2, gamma v2 x2 /\ ~ gamma v1 x2).
Proof.
  intros prec emax Hprec Hmax v v1 v2 Hwf Hsub.
  destruct (fval_subdivide_full prec emax Hprec Hmax v v1 v2 Hwf Hsub) as [_ [_ [_ [_ Hprog]]]].
  exact Hprog.
Qed.

Theorem fval_subdivide_none_iff : forall prec emax Hprec Hmax (v : fval prec emax),
  wf v ->
  (fval_subdivide prec emax Hprec Hmax v = None <-> is_singleton prec emax v = true).
Proof.
  intros prec emax Hprec Hmax [| b e [|]] Hwf; unfold fval_subdivide, is_singleton.
  - split; intro; reflexivity.
  - rewrite andb_false_r. split; discriminate.
  - rewrite andb_true_r.
    destruct (flt_eqb prec emax b e); [split; intro; reflexivity |].
    destruct (flt_eqb prec emax b (flt_neg_inf prec emax)); [split; discriminate |].
    destruct (flt_eqb prec emax e (flt_pos_inf prec emax)); [split; discriminate |].
    destruct (flt_eqb prec emax (flt_next prec emax Hprec Hmax b) e); split; discriminate.
Qed.
