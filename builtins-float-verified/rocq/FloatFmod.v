From Stdlib Require Import ZArith Reals Lra Lia Bool List.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes PowParity FloatBuiltins FloatPow.
Import ListNotations.

Open Scope Z_scope.

(** * fmod ([fmod], [positive_fmod], [is_fmod_continuous],
      float_interval.ml:931-987).

    Upstream takes [abs y], splits [x] by sign, negates the negative part,
    and computes [positive_fmod] on each part: exact on singletons, [x]
    itself when [x < y], the remainders of the bounds when
    [is_fmod_continuous] holds (the rounded-toward-zero quotients of the
    corners have the same floor, at most 2^(prec-2)), and
    [[+0, min x (prev y)]] otherwise.  The verified transformer mirrors it.
    Its soundness uses C99 facts on the libm [fmod] only (exactness,
    7.12.10.1 and F.10.7.1); that [is_fmod_continuous] implies a constant
    real quotient is proved here, against Flocq's semantics of division
    rounded toward zero and of [floor]. *)

(** ------------------------------------------------------------------------- *)
(** Real semantics of [flt_floor] and of division rounded toward zero.        *)
(** ------------------------------------------------------------------------- *)

Lemma bpow_neg_inv : forall e, (e < 0)%Z ->
  bpow radix2 e = (/ IZR (Z.pow 2 (- e)))%R.
Proof.
  intros e He. rewrite <- zpower_radix2_eq by lia. rewrite IZR_Zpower by lia.
  rewrite <- bpow_opp. f_equal. lia.
Qed.

Lemma flt_floor_val : forall prec emax Hp Hm (x : flt prec emax),
  flt_is_finite prec emax x = true ->
  flt_is_finite prec emax (flt_floor prec emax Hp Hm x) = true /\
  B2R (flt_floor prec emax Hp Hm x) = IZR (Zfloor (B2R x)).
Proof.
  intros prec emax Hp Hm x Hf.
  destruct x as [s | s | | s m e H]; try discriminate.
  - split; [reflexivity |]. cbn [flt_floor flt_round_integral flt_zero B2R].
    rewrite (Zfloor_IZR 0). reflexivity.
  - unfold flt_floor, flt_round_integral.
    destruct (Z.leb_spec 0 e) as [He | He].
    + split; [reflexivity |].
      rewrite B2R_finite_val, <- (IZR_Zpower radix2 e He), <- mult_IZR, Zfloor_IZR. reflexivity.
    + pose proof (flt_round_integral_small_bound prec emax IRM_Floor s m e Hp Hm H He) as Hb.
      cbv zeta in Hb.
      set (d := Z.pow 2 (- e)) in *.
      assert (Hd : 0 < d) by (apply zpow2_pos; lia).
      assert (V : B2R (B754_finite s m e H) = (IZR (cond_Zopp s (Z.pos m)) / IZR d)%R)
        by (rewrite B2R_finite_val, bpow_neg_inv by lia; reflexivity).
      assert (Fl : Zfloor (B2R (B754_finite s m e H)) = cond_Zopp s (Z.pos m) / d)
        by (rewrite V; apply Zfloor_div; lia).
      set (q := round_int_mag IRM_Floor s (Z.pos m / d) (Z.pos m mod d) d) in *.
      assert (Q : cond_Zopp s q = cond_Zopp s (Z.pos m) / d).
      { unfold q, round_int_mag. destruct s; cbn [cond_Zopp].
        - destruct (Z.eqb_spec (Z.pos m mod d) 0) as [R | R].
          + rewrite Z.div_opp_l_z by lia. reflexivity.
          + rewrite Z.div_opp_l_nz by lia. lia.
        - reflexivity. }
      rewrite Fl, <- Q.
      destruct (Z_le_gt_dec 1 q) as [Hq | Hq].
      * destruct (flt_of_small_nonneg_Z_B2R prec emax Hp Hm s q (conj Hq (proj2 Hb))) as [Vq [Fq _]].
        split; assumption.
      * assert (q = 0) by lia.
        unfold flt_of_small_nonneg_Z. destruct (Z_le_gt_dec 1 q); [lia |].
        split; [reflexivity |]. rewrite H0. destruct s; reflexivity.
Qed.

Lemma B2R_nonneg_of_sign : forall prec emax (x : flt prec emax),
  flt_is_finite prec emax x = true -> flt_sign prec emax x = false -> (0 <= B2R x)%R.
Proof.
  intros prec emax x F S. destruct (Rle_lt_dec 0 (B2R x)) as [H | H]; [exact H |].
  rewrite (B2R_sign_neg prec emax x F H) in S. discriminate.
Qed.

(** Division rounded toward zero of a non-negative finite by a positive
    finite: the rounded quotient, or the largest finite on overflow. *)
Lemma flt_div_ZR_nonneg : forall prec emax Hp Hm (u v : flt prec emax),
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  flt_sign prec emax u = false -> flt_sign prec emax v = false -> (0 < B2R v)%R ->
  let d := flt_div prec emax Hp Hm mode_ZR u v in
  flt_is_finite prec emax d = true /\
  (B2R d = Generic_fmt.round radix2 (SpecFloat.fexp prec emax) Ztrunc (B2R u / B2R v) \/
   B2R d = IZR ((Z.pow 2 prec - 1) * Z.pow 2 (emax - prec))).
Proof.
  intros prec emax Hp Hm u v Fu Fv Su Sv Pv d.
  pose proof (Bdiv_correct prec emax (prec_gt_0_of_gt_1 prec Hp) (prec_lt_emax_of_lt prec emax Hm)
                mode_ZR u v ltac:(lra)) as C.
  fold (flt_div prec emax Hp Hm mode_ZR u v) in C. fold d in C.
  destruct (Rlt_bool _ _).
  - destruct C as [Vd [Fd _]]. split; [unfold flt_is_finite in Fu |- *; rewrite Fd; exact Fu | left; exact Vd].
  - unfold flt_sign in Su, Sv. rewrite Su, Sv in C. cbn [xorb] in C.
    unfold binary_overflow, overflow_to_inf in C.
    destruct d as [sd | sd | | sd md ed Hd]; cbn [B2SF] in C; try discriminate.
    injection C as E1 E2 E3. subst sd ed.
    split; [reflexivity | right].
    pose proof (pow2_split prec Hp) as [Hh H2].
    assert (Hpos : 0 < Z.pow 2 prec - 1) by lia.
    rewrite B2R_finite_val, E2. cbn [cond_Zopp].
    rewrite <- zpower_radix2_eq by lia.
    rewrite Z2Pos.id by (rewrite zpower_radix2_eq by lia; lia).
    rewrite <- (IZR_Zpower radix2 (emax - prec)) by lia. rewrite <- mult_IZR.
    rewrite !zpower_radix2_eq by lia. reflexivity.
Qed.

(** If the floor of the rounded-toward-zero quotient is at most
    2^(prec-2), it is the floor of the real quotient. *)
Theorem floor_div_ZR : forall prec emax Hp Hm (u v f : flt prec emax),
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  flt_sign prec emax u = false -> flt_sign prec emax v = false -> (0 < B2R v)%R ->
  f = flt_floor prec emax Hp Hm (flt_div prec emax Hp Hm mode_ZR u v) ->
  (B2R f <= IZR (Z.pow 2 (prec - 2)))%R ->
  flt_is_finite prec emax f = true /\ 0 <= Zfloor (B2R u / B2R v) <= Z.pow 2 (prec - 2) /\
  B2R f = IZR (Zfloor (B2R u / B2R v)).
Proof.
  intros prec emax Hp Hm u v f Fu Fv Su Sv Pv Ef Hle.
  pose proof (valid_exp_fexp prec emax Hp Hm) as VE.
  assert (Hu : (0 <= B2R u)%R) by (apply B2R_nonneg_of_sign; assumption).
  set (t := (B2R u / B2R v)%R).
  assert (Ht : (0 <= t)%R) by (unfold t, Rdiv; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
  destruct (flt_div_ZR_nonneg prec emax Hp Hm u v Fu Fv Su Sv Pv) as [Fd Vd].
  set (d := flt_div prec emax Hp Hm mode_ZR u v) in *.
  destruct (flt_floor_val prec emax Hp Hm d Fd) as [Ff Vf]. rewrite <- Ef in Ff, Vf.
  pose proof (pow2_split prec Hp) as [Hh H2].
  assert (Hq : 0 <= Z.pow 2 (prec - 2)) by (apply Z.pow_nonneg; lia).
  assert (Hq2 : Z.pow 2 (prec - 1) = 2 * Z.pow 2 (prec - 2))
    by (replace (prec - 1) with (Z.succ (prec - 2)) by lia; apply Z.pow_succ_r; lia).
  rewrite Vf in Hle. apply le_IZR in Hle.
  destruct Vd as [Vd | Vd].
  - fold t in Vd. rewrite round_ZR_DN in Vd by exact Ht.
    destruct (round_DN_pt radix2 (SpecFloat.fexp prec emax) t) as [_ [Hdn _]].
    rewrite <- Vd in Hdn.
    assert (L1 : Zfloor (B2R d) <= Zfloor t) by (apply Zfloor_le; exact Hdn).
    assert (L0 : 0 <= Zfloor (B2R d)).
    { rewrite <- (Zfloor_IZR 0). apply Zfloor_le. rewrite Vd.
      apply (round_ge_generic radix2 (SpecFloat.fexp prec emax) Zfloor 0 t); [apply generic_format_0 | exact Ht]. }
    assert (L2 : Zfloor t <= Zfloor (B2R d)).
    { destruct (Z_le_gt_dec (Zfloor t) (Zfloor (B2R d))) as [G | G]; [exact G |].
      exfalso.
      assert (Fm : generic_format radix2 (SpecFloat.fexp prec emax) (IZR (Zfloor (B2R d) + 1)))
        by (apply generic_format_small_int; [exact Hp | exact Hm | lia]).
      assert (Le : (IZR (Zfloor (B2R d) + 1) <= t)%R).
      { apply Rle_trans with (IZR (Zfloor t)); [apply IZR_le; lia | apply Zfloor_lb]. }
      pose proof (round_ge_generic radix2 (SpecFloat.fexp prec emax) Zfloor _ _ Fm Le) as R.
      rewrite <- Vd in R. pose proof (Zfloor_ub (B2R d)) as U. rewrite plus_IZR in R. lra. }
    assert (E : Zfloor t = Zfloor (B2R d)) by lia.
    split; [exact Ff |]. rewrite E. split; [lia | exact Vf].
  - exfalso. rewrite Vd, Zfloor_IZR in Hle.
    assert (Hk : 2 <= Z.pow 2 (emax - prec)).
    { replace 2 with (Z.pow 2 1) by reflexivity. apply Z.pow_le_mono_r; lia. }
    assert (Hp1 : 1 <= Z.pow 2 prec - 1) by lia.
    nia.
Qed.

(** The floor of [x / y] is constant on a box whose corner quotients have
    the same floor. *)
Lemma floor_div_box : forall (b1 e1 b2 e2 x y : R) n,
  (0 <= b1)%R -> (b1 <= x)%R -> (x <= e1)%R -> (0 < b2)%R -> (b2 <= y)%R -> (y <= e2)%R ->
  Zfloor (b1 / e2) = n -> Zfloor (e1 / b2) = n -> Zfloor (x / y) = n.
Proof.
  intros b1 e1 b2 e2 x y n H0 H1 H2 H3 H4 H5 E1 E2.
  assert (L : (b1 / e2 <= x / y)%R).
  { unfold Rdiv. apply Rmult_le_compat; try lra.
    - apply Rlt_le, Rinv_0_lt_compat. lra.
    - apply Rinv_le_contravar; lra. }
  assert (U : (x / y <= e1 / b2)%R).
  { unfold Rdiv. apply Rmult_le_compat; try lra.
    - apply Rlt_le, Rinv_0_lt_compat. lra.
    - apply Rinv_le_contravar; lra. }
  apply Zfloor_le in L. apply Zfloor_le in U. lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** Upstream transformer.                                                      *)
(** ------------------------------------------------------------------------- *)

(** [max_i] of [is_fmod_continuous]: [Cst.max_precise_integer / 4] =
    2^(prec-2) (2^51, 2^22). *)
Definition fmod_max_i (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  flt_of_Z prec emax Hprec Hmax mode_NE (Z.pow 2 (prec - 2)).

(** [is_fmod_continuous] (float_interval.ml:939-946), on non-negative
    intervals. *)
Definition fmod_continuous (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (b1 e1 b2 e2 : flt prec emax) : bool :=
  let f1 := flt_floor prec emax Hprec Hmax (flt_div prec emax Hprec Hmax mode_ZR b1 e2) in
  let f2 := flt_floor prec emax Hprec Hmax (flt_div prec emax Hprec Hmax mode_ZR e1 b2) in
  flt_is_finite prec emax e1 && flt_ltb prec emax (flt_pos_zero prec emax) b2 &&
  flt_eqb prec emax f1 f2 && flt_leb prec emax f1 (fmod_max_i prec emax Hprec Hmax).

(** [positive_fmod] (float_interval.ml:951-965), parameterized by
    [exact = F.is_exact prec].  When [exact = false] ([Long_Double] / [Real]),
    [is_fmod_continuous] returns [false] and [F.prev_float prec e2] is [e2]. *)
Definition positive_fmod_gen (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (exact : bool) (fm : bin_fn prec emax) (b1 e1 b2 e2 : flt prec emax)
  : flt prec emax * flt prec emax :=
  if flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2 then (fm b1 b2, fm b1 b2)
  else if flt_lt_ieee prec emax e1 b2 then (b1, e1)
  else if exact && fmod_continuous prec emax Hprec Hmax b1 e1 b2 e2 then (fm b1 e2, fm e1 b2)
  else (flt_pos_zero prec emax,
        flt_min prec emax e1 (if exact then flt_prev prec emax Hprec Hmax e2 else e2)).

Definition positive_fmod (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fm : bin_fn prec emax) (b1 e1 b2 e2 : flt prec emax) : flt prec emax * flt prec emax :=
  positive_fmod_gen prec emax Hprec Hmax true fm b1 e1 b2 e2.

Definition fmod_part_gen (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (exact : bool) (fm : bin_fn prec emax) (n : bool) (b e b2 e2 : flt prec emax) : fval prec emax :=
  let '(lo, hi) := positive_fmod_gen prec emax Hprec Hmax exact fm b e b2 e2 in
  mk_itv prec emax n lo hi.

Definition fmod_part (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fm : bin_fn prec emax) (n : bool) (b e b2 e2 : flt prec emax) : fval prec emax :=
  fmod_part_gen prec emax Hprec Hmax true fm n b e b2 e2.

(** [fmod] (float_interval.ml:967-987), parameterized by [exact]. *)
Definition fmod_gen (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (exact : bool) (fm : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  match x, FvalArith.abs prec emax y with
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      if (flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1)
         || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2) then FNaN
      else
        let n := n1 || n2
                 || (flt_eqb prec emax e1 (flt_pos_inf prec emax) || flt_eqb prec emax b1 (flt_neg_inf prec emax))
                 || (flt_leb prec emax b2 (flt_pos_zero prec emax) && flt_leb prec emax (flt_neg_zero prec emax) e2) in
        let '(neg, pos) := split_by_sign prec emax b1 e1 in
        let neg_r := match neg with
                     | Some (b, e) => Some (FvalArith.neg prec emax
                                       (fmod_part_gen prec emax Hprec Hmax exact fm n
                                         (flt_neg prec emax e) (flt_neg prec emax b) b2 e2))
                     | None => None
                     end in
        let pos_r := match pos with
                     | Some (b, e) => Some (fmod_part_gen prec emax Hprec Hmax exact fm n b e b2 e2)
                     | None => None
                     end in
        match join_opt prec emax neg_r pos_r with Some v => v | None => FvalSpec.top prec emax end
  | _, _ => FNaN
  end.

Definition fmod (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fm : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  fmod_gen prec emax Hprec Hmax true fm x y.

(** C99 facts on the libm [fmod] (7.12.10.1, F.10.7.1). *)
Definition fmod_nan_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, (flt_is_nan prec emax a = true \/ flt_is_nan prec emax c = true \/
               flt_is_inf prec emax a = true \/ is_zero_flt prec emax c = true) ->
  flt_is_nan prec emax (fm a c) = true.

Definition fmod_abs_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, fm a (flt_abs prec emax c) = fm a c.

Definition fmod_bound_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, flt_is_finite prec emax a = true -> flt_is_nan prec emax c = false ->
  is_zero_flt prec emax c = false ->
  (flt_sign prec emax a = false ->
     flt_le (flt_pos_zero prec emax) (fm a c) /\ flt_le (fm a c) (flt_abs prec emax a) /\
     flt_lt (fm a c) (flt_abs prec emax c)) /\
  (flt_sign prec emax a = true ->
     flt_le (flt_neg prec emax (flt_abs prec emax a)) (fm a c) /\ flt_le (fm a c) (flt_neg_zero prec emax) /\
     flt_lt (flt_neg prec emax (flt_abs prec emax c)) (fm a c)).

(** fmod(-x, y) = -fmod(x, y). *)
Definition fmod_neg_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, fm (flt_neg prec emax a) c = flt_neg prec emax (fm a c).

(** fmod(x, y) = x for finite x and |x| < |y| (y infinite included). *)
Definition fmod_small_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, flt_is_finite prec emax a = true -> flt_is_nan prec emax c = false ->
  flt_lt (flt_abs prec emax a) (flt_abs prec emax c) -> fm a c = a.

(** fmod is exact: x - trunc(x / y) * y, with the sign of x on zero. *)
Definition fmod_exact_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, flt_is_finite prec emax a = true -> flt_is_finite prec emax c = true -> B2R c <> 0%R ->
  flt_is_finite prec emax (fm a c) = true /\
  B2R (fm a c) = (B2R a - IZR (Ztrunc (B2R a / B2R c)) * B2R c)%R /\
  (B2R (fm a c) = 0%R -> flt_sign prec emax (fm a c) = flt_sign prec emax a).

(** ------------------------------------------------------------------------- *)
(** Soundness.                                                                 *)
(** ------------------------------------------------------------------------- *)

Lemma abs_not_nan : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = false -> flt_is_nan prec emax (flt_abs prec emax x) = false.
Proof. intros. rewrite flt_abs_is_nan. assumption. Qed.

Lemma abs_of_nonneg : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> flt_le (flt_pos_zero prec emax) x -> flt_abs prec emax x = x.
Proof.
  intros prec emax x Hp Hm H. apply (flt_le_ranks prec emax _ _ Hp Hm) in H as [_ [N R]].
  apply flt_rank_inj; [exact Hp | exact Hm |]. rewrite rank_abs by assumption.
  rewrite rank_pos_zero in R. destruct (Z.leb_spec (flt_rank prec emax x) 0); lia.
Qed.

Lemma sign_of_nonneg : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> flt_le (flt_pos_zero prec emax) x -> flt_sign prec emax x = false.
Proof.
  intros prec emax x Hp Hm H. apply (flt_le_ranks prec emax _ _ Hp Hm) in H as [_ [N R]].
  rewrite rank_sign by assumption. rewrite rank_pos_zero in R. apply Z.leb_gt. lia.
Qed.

Lemma B2R_le_of_le : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax -> flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  flt_le u v -> (B2R u <= B2R v)%R.
Proof. intros. apply flt_le_B2R; assumption. Qed.

(** Order of non-negative finite results: by value, both zeros being +0. *)
Lemma le_of_val_nonneg : forall prec emax (u v : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_finite prec emax u = true -> flt_is_finite prec emax v = true ->
  flt_sign prec emax v = false -> (B2R u <= B2R v)%R -> flt_le u v.
Proof.
  intros prec emax u v Hp Hm Fu Fv Sv H.
  apply B2R_le_flt_le; try assumption. intros _ _. exact Sv.
Qed.

Lemma sign_of_val : forall prec emax (z a : flt prec emax),
  flt_is_finite prec emax z = true -> flt_sign prec emax a = false -> (0 <= B2R z)%R ->
  (B2R z = 0%R -> flt_sign prec emax z = flt_sign prec emax a) -> flt_sign prec emax z = false.
Proof.
  intros prec emax z a Fz Sa H0 Hz. destruct (Req_dec (B2R z) 0) as [E | E].
  - rewrite (Hz E). exact Sa.
  - apply B2R_sign_pos; [exact Fz | lra].
Qed.

Lemma div_by_pos_inf : forall prec emax Hp Hm m (u : flt prec emax),
  flt_is_finite prec emax u = true -> flt_sign prec emax u = false ->
  flt_div prec emax Hp Hm m u (flt_pos_inf prec emax) = flt_pos_zero prec emax.
Proof.
  intros prec emax Hp Hm m u F S.
  destruct u as [s | s | | s mu eu Hu]; try discriminate; unfold flt_sign in S; cbn in S; subst s; reflexivity.
Qed.

Lemma finite_rank_bounds : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> flt_is_finite prec emax x = true ->
  - (flt_max_mag prec emax + 1) < flt_rank prec emax x < flt_max_mag prec emax + 2.
Proof.
  intros prec emax x Hp Hm F. apply flt_is_finite_spec in F as [N I].
  rewrite rank_is_inf in I by assumption. apply orb_false_iff in I as [I1 I2].
  apply Z.eqb_neq in I1. apply Z.eqb_neq in I2.
  pose proof (flt_rank_bounds prec emax x Hp Hm N). lia.
Qed.

Lemma fmod_max_i_val : forall prec emax Hp Hm,
  B2R (fmod_max_i prec emax Hp Hm) = IZR (Z.pow 2 (prec - 2)) /\
  flt_is_finite prec emax (fmod_max_i prec emax Hp Hm) = true.
Proof.
  intros. unfold fmod_max_i. apply flt_of_Z_exact.
  assert (0 <= Z.pow 2 (prec - 2)) by (apply Z.pow_nonneg; lia).
  assert (Z.pow 2 (prec - 2) <= Z.pow 2 prec) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Theorem positive_fmod_gen_sound : forall prec emax Hp Hm exact (fm : bin_fn prec emax) n b1 e1 b2 e2 x y,
  fmod_nan_spec fm -> fmod_bound_spec fm -> fmod_small_spec fm -> fmod_exact_spec fm ->
  flt_le (flt_pos_zero prec emax) b1 -> flt_le b1 x -> flt_le x e1 ->
  flt_le (flt_pos_zero prec emax) b2 -> flt_le b2 y -> flt_le y e2 ->
  (flt_is_inf prec emax x = true -> n = true) -> (is_zero_flt prec emax y = true -> n = true) ->
  gamma (fmod_part_gen prec emax Hp Hm exact fm n b1 e1 b2 e2) (fm x y).
Proof.
  intros prec emax Hp Hm exact fm n b1 e1 b2 e2 x y FN FB FS FE H0b Hbx Hxe H0c Hcy Hye Ninf Nzero.
  unfold fmod_part_gen.
  assert (Hb0x : flt_le (flt_pos_zero prec emax) x) by exact (flt_le_trans prec emax _ _ _ Hp Hm H0b Hbx).
  assert (Hc0y : flt_le (flt_pos_zero prec emax) y) by exact (flt_le_trans prec emax _ _ _ Hp Hm H0c Hcy).
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hbx) as [Nb1 [Nx _]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hxe) as [_ [Ne1 _]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hcy) as [Nb2 [Ny _]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hye) as [_ [Ne2 _]].
  destruct (flt_is_inf prec emax x || is_zero_flt prec emax y) eqn:Bad.
  { assert (Hr : flt_is_nan prec emax (fm x y) = true).
    { apply FN. apply orb_true_iff in Bad. destruct Bad as [B | B]; [right; right; left | right; right; right]; exact B. }
    assert (Hn : n = true) by (apply orb_true_iff in Bad; destruct Bad; auto).
    destruct (positive_fmod_gen prec emax Hp Hm exact fm b1 e1 b2 e2) as [lo hi].
    apply mk_itv_sound; [exact Hp | exact Hm |]. rewrite Hr. exact Hn. }
  apply orb_false_iff in Bad as [Ix Zy].
  assert (Fx : flt_is_finite prec emax x = true) by (apply flt_is_finite_spec; split; assumption).
  assert (Sx : flt_sign prec emax x = false) by (apply sign_of_nonneg; assumption).
  assert (Ax : flt_abs prec emax x = x) by (apply abs_of_nonneg; assumption).
  assert (Ay : flt_abs prec emax y = y) by (apply abs_of_nonneg; assumption).
  destruct (FB x y Fx Ny Zy) as [[Bl [Bu Blt]] _]; [exact Sx |].
  rewrite Ax in Bu. rewrite Ay in Blt.
  assert (Fin : forall lo hi, flt_le lo (fm x y) -> flt_le (fm x y) hi -> gamma (mk_itv prec emax n lo hi) (fm x y)).
  { intros lo hi L U. apply mk_itv_sound; [exact Hp | exact Hm |].
    rewrite (flt_le_nan_r _ _ _ _ L). split; assumption. }
  unfold positive_fmod_gen.
  destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2) eqn:S.
  { apply andb_true_iff in S as [S1 S2].
    apply (flt_eqb_eq prec emax _ _ Hp Hm) in S1. apply (flt_eqb_eq prec emax _ _ Hp Hm) in S2. subst e1 e2.
    assert (x = b1) by (apply flt_le_antisym; assumption). assert (y = b2) by (apply flt_le_antisym; assumption).
    subst x y. cbv beta iota zeta; apply Fin; apply flt_le_refl; try assumption; exact (flt_le_nan_r _ _ _ _ Bl). }
  destruct (flt_lt_ieee prec emax e1 b2) eqn:L.
  { assert (Lt : flt_lt x y).
    { unfold flt_lt_ieee in L. apply andb_true_iff in L as [L _].
      rewrite flt_ltb_rank in L by assumption. apply Z.ltb_lt in L.
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Hxe) as [_ [_ R1]].
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Hcy) as [_ [_ R2]].
      apply (flt_lt_rank prec emax _ _ Hp Hm). repeat split; try assumption; lia. }
    assert (E : fm x y = x) by exact (FS x y Fx Ny ltac:(rewrite Ax, Ay; exact Lt)).
    cbv beta iota zeta; apply Fin; rewrite E; assumption. }
  destruct exact; cbn [andb].
  2: { cbv beta iota zeta; apply Fin; [exact Bl |].
       apply flt_le_min; [exact Hp | exact Hm | eapply flt_le_trans; eassumption |].
       apply flt_lt_le_weak; [exact Hp | exact Hm |].
       eapply flt_lt_le_trans; [exact Hp | exact Hm | exact Blt | exact Hye]. }
  destruct (fmod_continuous prec emax Hp Hm b1 e1 b2 e2) eqn:C.
  2: { cbv beta iota zeta; apply Fin; [exact Bl |]. apply flt_le_min; [exact Hp | exact Hm | eapply flt_le_trans; eassumption |].
       apply flt_prev_adjacent. eapply flt_lt_le_trans; [exact Hp | exact Hm | exact Blt | exact Hye]. }
  (* Continuous branch. *)
  unfold fmod_continuous in C. cbv zeta in C.
  apply andb_true_iff in C as [C Cle]. apply andb_true_iff in C as [C Ceq].
  apply andb_true_iff in C as [Fe1 Cb2].
  set (f1 := flt_floor prec emax Hp Hm (flt_div prec emax Hp Hm mode_ZR b1 e2)) in *.
  set (f2 := flt_floor prec emax Hp Hm (flt_div prec emax Hp Hm mode_ZR e1 b2)) in *.
  apply (flt_eqb_eq prec emax _ _ Hp Hm) in Ceq.
  assert (Ib2 : flt_is_inf prec emax b2 = false).
  { destruct (flt_is_inf prec emax b2) eqn:I; [| reflexivity]. exfalso.
    apply flt_is_inf_iff in I. destruct I as [E | E]; rewrite E in *.
    - pose proof (flt_le_ranks prec emax _ _ Hp Hm H0c) as [_ [_ R]].
      rewrite rank_pos_zero, rank_neg_inf in R. pose proof (flt_max_mag_ge_1 prec emax Hp Hm). lia.
    - assert (T : flt_lt_ieee prec emax e1 (flt_pos_inf prec emax) = true).
      { unfold flt_lt_ieee. change (is_zero_flt prec emax (flt_pos_inf prec emax)) with false.
        rewrite andb_false_r. cbn [negb]. rewrite andb_true_r.
        rewrite flt_ltb_rank, rank_pos_inf by assumption. apply Z.ltb_lt.
        pose proof (finite_rank_bounds prec emax e1 Hp Hm Fe1). lia. }
      congruence. }
  assert (Fb2 : flt_is_finite prec emax b2 = true) by (apply flt_is_finite_spec; split; assumption).
  assert (Sb2 : flt_sign prec emax b2 = false) by (apply sign_of_nonneg; assumption).
  assert (Sb1 : flt_sign prec emax b1 = false) by (apply sign_of_nonneg; assumption).
  assert (Se1 : flt_sign prec emax e1 = false) by (apply sign_of_nonneg; [exact Hp | exact Hm | exact (flt_le_trans prec emax _ _ _ Hp Hm Hb0x Hxe)]).
  assert (Fb1 : flt_is_finite prec emax b1 = true).
  { apply flt_is_finite_spec. split; [exact Nb1 |].
    destruct (flt_is_inf prec emax b1) eqn:I; [| reflexivity]. exfalso.
    apply flt_is_inf_iff in I. destruct I as [E | E]; rewrite E in *.
    - pose proof (flt_le_ranks prec emax _ _ Hp Hm H0b) as [_ [_ R]].
      rewrite rank_pos_zero, rank_neg_inf in R. pose proof (flt_max_mag_ge_1 prec emax Hp Hm). lia.
    - apply (pos_inf_le_eq prec emax x Hp Hm) in Hbx. rewrite Hbx in Ix. discriminate. }
  assert (Pb2 : (0 < B2R b2)%R).
  { pose proof (B2R_nonneg_of_sign prec emax b2 Fb2 Sb2) as P. destruct (Req_dec (B2R b2) 0) as [E | E]; [| lra].
    exfalso. apply (B2R_zero_iff prec emax b2 Fb2) in E.
    rewrite flt_ltb_rank, rank_pos_zero in Cb2 by assumption. apply Z.ltb_lt in Cb2.
    destruct E as [E | E]; rewrite E in Cb2; cbn in Cb2; lia. }
  destruct (fmod_max_i_val prec emax Hp Hm) as [Vmi Fmi].
  (* Floor of e1 / b2. *)
  pose proof (flt_div_ZR_nonneg prec emax Hp Hm e1 b2 Fe1 Fb2 Se1 Sb2 Pb2) as [Fd2 _].
  destruct (flt_floor_val prec emax Hp Hm _ Fd2) as [Ff2' _]. fold f2 in Ff2'.
  assert (Le2 : (B2R f2 <= IZR (Z.pow 2 (prec - 2)))%R).
  { rewrite <- Vmi. apply flt_le_B2R; [exact Hp | exact Hm | exact Ff2' | exact Fmi |].
    rewrite <- Ceq. apply (flt_leb_true prec emax _ _ Hp Hm);
      [rewrite Ceq; apply finite_not_nan; exact Ff2' | apply finite_not_nan; exact Fmi | exact Cle]. }
  destruct (floor_div_ZR prec emax Hp Hm e1 b2 f2 Fe1 Fb2 Se1 Sb2 Pb2 eq_refl Le2) as [Ff2 [Rq2 Vf2]].
  set (q := Zfloor (B2R e1 / B2R b2)) in *.
  (* Values of x, b1, e1. *)
  pose proof (flt_le_B2R prec emax b1 x Hp Hm Fb1 Fx Hbx) as Rbx.
  pose proof (flt_le_B2R prec emax x e1 Hp Hm Fx Fe1 Hxe) as Rxe.
  pose proof (B2R_nonneg_of_sign prec emax b1 Fb1 Sb1) as Rb1.
  destruct (FE e1 b2 Fe1 Fb2 ltac:(lra)) as [Fhi [Vhi Zhi]].
  rewrite Ztrunc_floor in Vhi by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
  fold q in Vhi.
  assert (Shi : flt_sign prec emax (fm e1 b2) = false).
  { apply (sign_of_val prec emax _ e1 Fhi Se1); [| exact Zhi].
    rewrite Vhi. pose proof (Zfloor_lb (B2R e1 / B2R b2)) as LB. fold q in LB.
    apply Rmult_le_compat_r with (r := B2R b2) in LB; [| lra].
    unfold Rdiv in LB. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in LB by lra. lra. }
  destruct (flt_is_inf prec emax e2) eqn:Ie2.
  - (* e2 = +inf: the common floor is 0 *)
    apply flt_is_inf_iff in Ie2. destruct Ie2 as [E2 | E2].
    { exfalso. pose proof (flt_le_ranks prec emax _ _ Hp Hm (flt_le_trans prec emax _ _ _ Hp Hm H0c Hcy)) as [_ [_ R]].
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Hye) as [_ [_ R2]]. rewrite E2, rank_neg_inf, rank_pos_zero in *.
      pose proof (flt_max_mag_ge_1 prec emax Hp Hm). lia. }
    assert (Q0 : q = 0).
    { assert (V0 : B2R f1 = 0%R) by (unfold f1; rewrite E2, div_by_pos_inf by assumption; reflexivity).
      rewrite Ceq, Vf2 in V0. apply eq_IZR in V0. exact V0. }
    rewrite Q0 in Vhi. rewrite Rmult_0_l, Rminus_0_r in Vhi.
    assert (Lo : fm b1 e2 = b1).
    { rewrite E2. apply FS; [exact Fb1 | reflexivity |].
      rewrite abs_of_nonneg by assumption.
      apply (flt_lt_rank prec emax _ _ Hp Hm). change (flt_abs prec emax (flt_pos_inf prec emax)) with (flt_pos_inf prec emax).
      repeat split; try assumption; try reflexivity. rewrite rank_pos_inf.
      apply flt_is_finite_spec in Fb1 as [_ Ib1]. rewrite rank_is_inf in Ib1 by assumption.
      apply orb_false_iff in Ib1 as [_ Ib1]. apply Z.eqb_neq in Ib1.
      pose proof (flt_rank_bounds prec emax b1 Hp Hm Nb1). lia. }
    assert (Mid : B2R (fm x y) = B2R x /\ flt_is_finite prec emax (fm x y) = true /\
                  (B2R (fm x y) = 0%R -> flt_sign prec emax (fm x y) = false)).
    { destruct (flt_is_inf prec emax y) eqn:Iy.
      - assert (Ey : y = flt_pos_inf prec emax).
        { apply flt_is_inf_iff in Iy. destruct Iy as [E | E]; [| exact E]. exfalso.
          pose proof (flt_le_ranks prec emax _ _ Hp Hm Hc0y) as [_ [_ R]]. rewrite E, rank_neg_inf, rank_pos_zero in R.
          pose proof (flt_max_mag_ge_1 prec emax Hp Hm). lia. }
        rewrite (FS x y Fx Ny); [repeat split; [exact Fx | intros _; exact Sx] |].
        rewrite Ax, Ay, Ey. apply (flt_lt_rank prec emax _ _ Hp Hm). repeat split; try assumption; try reflexivity.
        rewrite rank_pos_inf. apply flt_is_finite_spec in Fx as [_ Ix']. rewrite rank_is_inf in Ix' by assumption.
        apply orb_false_iff in Ix' as [_ Ix']. apply Z.eqb_neq in Ix'.
        pose proof (flt_rank_bounds prec emax x Hp Hm Nx). lia.
      - assert (Fy : flt_is_finite prec emax y = true) by (apply flt_is_finite_spec; split; assumption).
        pose proof (flt_le_B2R prec emax b2 y Hp Hm Fb2 Fy Hcy) as Rby.
        destruct (FE x y Fx Fy ltac:(lra)) as [Fr [Vr Zr]].
        assert (Qx : Zfloor (B2R x / B2R y) = 0).
        { assert (A : (0 <= B2R x / B2R y)%R) by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
          assert (B : (B2R x / B2R y <= B2R e1 / B2R b2)%R).
          { unfold Rdiv. apply Rmult_le_compat; try lra; [apply Rlt_le, Rinv_0_lt_compat; lra | apply Rinv_le_contravar; lra]. }
          apply Zfloor_le in A. apply Zfloor_le in B. rewrite (Zfloor_IZR 0) in A. fold q in B. lia. }
        rewrite Ztrunc_floor, Qx in Vr by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
        rewrite Rmult_0_l, Rminus_0_r in Vr. repeat split; [exact Vr | exact Fr |]. intro Z. rewrite (Zr Z). exact Sx. }
    destruct Mid as [Vr [Fr Zr]].
    assert (Sr : flt_sign prec emax (fm x y) = false) by (apply (sign_of_val prec emax _ x Fr Sx); [lra | intro Z; rewrite (Zr Z), Sx; reflexivity]).
    cbv beta iota zeta; apply Fin.
    + rewrite Lo. apply le_of_val_nonneg; try assumption. lra.
    + apply le_of_val_nonneg; try assumption. lra.
  - (* e2 finite *)
    assert (Fe2 : flt_is_finite prec emax e2 = true) by (apply flt_is_finite_spec; split; assumption).
    assert (Se2 : flt_sign prec emax e2 = false)
      by (apply sign_of_nonneg; [exact Hp | exact Hm | exact (flt_le_trans prec emax _ _ _ Hp Hm Hc0y Hye)]).
    assert (Fy : flt_is_finite prec emax y = true)
      by (apply flt_is_finite_spec; split; [exact Ny | exact (finite_between prec emax b2 e2 y Hp Hm Ib2 Ie2 Hcy Hye)]).
    pose proof (flt_le_B2R prec emax b2 y Hp Hm Fb2 Fy Hcy) as Rby.
    pose proof (flt_le_B2R prec emax y e2 Hp Hm Fy Fe2 Hye) as Rye.
    assert (Le1 : (B2R f1 <= IZR (Z.pow 2 (prec - 2)))%R) by (rewrite Ceq; exact Le2).
    destruct (floor_div_ZR prec emax Hp Hm b1 e2 f1 Fb1 Fe2 Sb1 Se2 ltac:(lra) eq_refl Le1) as [_ [_ Vf1]].
    assert (Q1 : Zfloor (B2R b1 / B2R e2) = q) by (rewrite Ceq, Vf2 in Vf1; apply eq_IZR in Vf1; symmetry; exact Vf1).
    assert (Qx : Zfloor (B2R x / B2R y) = q)
      by (apply (floor_div_box (B2R b1) (B2R e1) (B2R b2) (B2R e2)); try assumption; lra || reflexivity).
    destruct (FE x y Fx Fy ltac:(lra)) as [Fr [Vr Zr]].
    destruct (FE b1 e2 Fb1 Fe2 ltac:(lra)) as [Flo [Vlo Zlo]].
    rewrite Ztrunc_floor, Qx in Vr by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
    rewrite Ztrunc_floor, Q1 in Vlo by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; lra]).
    assert (Hq : (0 <= IZR q)%R) by (apply IZR_le; lia).
    assert (Rr : (0 <= B2R (fm x y))%R).
    { rewrite Vr. pose proof (Zfloor_lb (B2R x / B2R y)) as LB. rewrite Qx in LB.
      apply Rmult_le_compat_r with (r := B2R y) in LB; [| lra].
      unfold Rdiv in LB. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in LB by lra. lra. }
    assert (Sr : flt_sign prec emax (fm x y) = false)
      by (apply (sign_of_val prec emax _ x Fr Sx Rr); exact Zr).
    cbv beta iota zeta; apply Fin.
    + apply le_of_val_nonneg; try assumption. rewrite Vr, Vlo.
      assert (IZR q * B2R y <= IZR q * B2R e2)%R by (apply Rmult_le_compat_l; lra). lra.
    + apply le_of_val_nonneg; try assumption. rewrite Vr, Vhi.
      assert (IZR q * B2R b2 <= IZR q * B2R y)%R by (apply Rmult_le_compat_l; lra). lra.
Qed.

Theorem positive_fmod_sound : forall prec emax Hp Hm (fm : bin_fn prec emax) n b1 e1 b2 e2 x y,
  fmod_nan_spec fm -> fmod_bound_spec fm -> fmod_small_spec fm -> fmod_exact_spec fm ->
  flt_le (flt_pos_zero prec emax) b1 -> flt_le b1 x -> flt_le x e1 ->
  flt_le (flt_pos_zero prec emax) b2 -> flt_le b2 y -> flt_le y e2 ->
  (flt_is_inf prec emax x = true -> n = true) -> (is_zero_flt prec emax y = true -> n = true) ->
  gamma (fmod_part prec emax Hp Hm fm n b1 e1 b2 e2) (fm x y).
Proof.
  intros. apply positive_fmod_gen_sound; assumption.
Qed.

Lemma fmod_part_gen_wf : forall prec emax Hp Hm exact (fm : bin_fn prec emax) n b e b2 e2,
  wf (fmod_part_gen prec emax Hp Hm exact fm n b e b2 e2).
Proof.
  intros. unfold fmod_part_gen. destruct (positive_fmod_gen prec emax Hp Hm exact fm b e b2 e2).
  apply mk_itv_wf; assumption.
Qed.

Lemma fmod_part_wf : forall prec emax Hp Hm (fm : bin_fn prec emax) n b e b2 e2,
  wf (fmod_part prec emax Hp Hm fm n b e b2 e2).
Proof.
  intros. apply fmod_part_gen_wf.
Qed.

Lemma abs_lo_nonneg : forall prec emax (v : fval prec emax) b2 e2 n2,
  1 < prec -> prec < emax -> wf v ->
  FvalArith.abs prec emax v = FItv b2 e2 n2 -> flt_le (flt_pos_zero prec emax) b2.
Proof.
  intros prec emax [| lo hi hn] b2 e2 n2 Hp Hm Hw E; [discriminate |].
  unfold wf in Hw. pose proof (flt_le_ranks prec emax _ _ Hp Hm Hw) as [Nl [Nh _]].
  unfold FvalArith.abs in E.
  destruct (flt_sign prec emax hi) eqn:Sh.
  - injection E as <- _ _. apply le_of_rank; try assumption; try reflexivity.
    + rewrite flt_abs_is_nan. exact Nh.
    + rewrite rank_abs, rank_pos_zero by assumption. destruct (Z.leb_spec (flt_rank prec emax hi) 0); lia.
  - destruct (flt_sign prec emax lo) eqn:Sl; cbn [negb] in E.
    + injection E as <- _ _. apply flt_le_refl; [exact Hp | exact Hm | reflexivity].
    + injection E as <- _ _. apply le_of_rank; try assumption; try reflexivity.
      rewrite rank_sign in Sl by assumption. apply Z.leb_gt in Sl. rewrite rank_pos_zero. lia.
Qed.

Lemma neg_keeps_nan : forall prec emax (v : fval prec emax) z,
  flt_is_nan prec emax z = true -> gamma v z -> gamma (FvalArith.neg prec emax v) z.
Proof. intros prec emax [| lo hi hn] z Hz H; unfold gamma in *; rewrite Hz in *; exact H. Qed.

Lemma join_opt_gamma_l : forall prec emax (u : fval prec emax) o z,
  1 < prec -> prec < emax -> wf u -> owf o -> gamma u z ->
  gamma (match join_opt prec emax (Some u) o with Some w => w | None => FvalSpec.top prec emax end) z.
Proof.
  intros prec emax u [v |] z Hp Hm Wu Wo G; cbn [join_opt]; [| exact G].
  apply join_sound_l; assumption.
Qed.

Lemma join_opt_gamma_r : forall prec emax o (v : fval prec emax) z,
  1 < prec -> prec < emax -> owf o -> wf v -> gamma v z ->
  gamma (match join_opt prec emax o (Some v) with Some w => w | None => FvalSpec.top prec emax end) z.
Proof.
  intros prec emax [u |] v z Hp Hm Wo Wv G; cbn [join_opt]; [| exact G].
  apply join_sound_r; assumption.
Qed.

Theorem fmod_gen_wf : forall prec emax Hp Hm exact (fm : bin_fn prec emax) x y,
  wf (fmod_gen prec emax Hp Hm exact fm x y).
Proof.
  intros prec emax Hp Hm exact fm x y. unfold fmod_gen.
  destruct x as [| b1 e1 n1]; [exact I |].
  destruct (FvalArith.abs prec emax y) as [| b2 e2 n2]; [exact I |].
  destruct (_ || _); [exact I |]. cbv zeta.
  destruct (split_by_sign prec emax b1 e1) as [[[nb ne] |] [[pb pe] |]]; cbn [join_opt].
  - apply join_wf; [exact Hp | exact Hm | apply neg_wf; [exact Hp | exact Hm | apply fmod_part_gen_wf] | apply fmod_part_gen_wf].
  - apply neg_wf; [exact Hp | exact Hm | apply fmod_part_gen_wf].
  - apply fmod_part_gen_wf.
  - apply top_wf; assumption.
Qed.

Theorem fmod_wf : forall prec emax Hp Hm (fm : bin_fn prec emax) x y,
  wf (fmod prec emax Hp Hm fm x y).
Proof.
  intros. apply fmod_gen_wf.
Qed.

Theorem fmod_gen_sound : forall prec emax Hp Hm exact (fm : bin_fn prec emax) x y a c0,
  fmod_nan_spec fm -> fmod_abs_spec fm -> fmod_bound_spec fm ->
  fmod_neg_spec fm -> fmod_small_spec fm -> fmod_exact_spec fm ->
  wf x -> wf y -> gamma x a -> gamma y c0 ->
  gamma (fmod_gen prec emax Hp Hm exact fm x y) (fm a c0).
Proof.
  intros prec emax Hp Hm exact fm x y a c0 FN FA FB FNg FS FE Hwx Hwy Ha Hc0.
  rewrite <- (FA a c0).
  set (c := flt_abs prec emax c0).
  assert (Hc : gamma (FvalArith.abs prec emax y) c) by (apply abs_sound; assumption).
  pose proof (abs_lo_nonneg prec emax y) as Hlo.
  unfold fmod_gen.
  destruct x as [| b1 e1 n1]; [apply FN; left; exact Ha |].
  destruct (FvalArith.abs prec emax y) as [| b2 e2 n2] eqn:Hay; [apply FN; right; left; exact Hc |].
  specialize (Hlo b2 e2 n2 Hp Hm Hwy eq_refl).
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Hwx) as [Nb1 [Ne1 Rbe]].
  destruct ((flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1)
            || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2)) eqn:Chk.
  { apply FN. apply orb_true_iff in Chk. destruct Chk as [H | H]; apply andb_true_iff in H as [E I].
    - destruct (flt_is_nan prec emax a) eqn:Na; [left; reflexivity |]. right; right; left.
      apply (flt_eqb_eq prec emax _ _ Hp Hm) in E. subst e1.
      unfold gamma in Ha. rewrite Na in Ha. destruct Ha as [L U].
      rewrite (flt_le_antisym prec emax _ _ Hp Hm U L). exact I.
    - destruct (flt_is_nan prec emax c) eqn:Nc; [right; left; reflexivity |]. right; right; right.
      apply (flt_eqb_eq prec emax _ _ Hp Hm) in E. subst e2.
      unfold gamma in Hc. rewrite Nc in Hc. destruct Hc as [L U].
      rewrite (flt_le_antisym prec emax _ _ Hp Hm U L). exact I. }
  cbv zeta.
  set (n := n1 || n2
            || (flt_eqb prec emax e1 (flt_pos_inf prec emax) || flt_eqb prec emax b1 (flt_neg_inf prec emax))
            || (flt_leb prec emax b2 (flt_pos_zero prec emax) && flt_leb prec emax (flt_neg_zero prec emax) e2)).
  (* The flag covers every NaN result. *)
  assert (Nflag : flt_is_nan prec emax (fm a c) = true -> n = true).
  { intro R. unfold n.
    destruct (flt_is_nan prec emax a) eqn:Na.
    { unfold gamma in Ha. rewrite Na in Ha. rewrite Ha. reflexivity. }
    destruct (flt_is_nan prec emax c) eqn:Nc.
    { unfold gamma in Hc. rewrite Nc in Hc. rewrite Hc, orb_true_r. reflexivity. }
    unfold gamma in Ha, Hc. rewrite Na in Ha. rewrite Nc in Hc. destruct Ha as [La Ua]. destruct Hc as [Lc Uc].
    destruct (flt_is_inf prec emax a) eqn:Ia.
    { apply flt_is_inf_iff in Ia. destruct Ia as [E | E]; rewrite E in La, Ua.
      - apply (le_neg_inf_eq prec emax b1 Hp Hm) in La. rewrite La.
        replace (flt_eqb prec emax (flt_neg_inf prec emax) (flt_neg_inf prec emax)) with true by reflexivity.
        rewrite !orb_true_r. reflexivity.
      - apply (pos_inf_le_eq prec emax e1 Hp Hm) in Ua. rewrite Ua.
        replace (flt_eqb prec emax (flt_pos_inf prec emax) (flt_pos_inf prec emax)) with true by reflexivity.
        cbn [orb]. rewrite !orb_true_r. reflexivity. }
    destruct (is_zero_flt prec emax c) eqn:Zc.
    { rewrite rank_is_zero in Zc by assumption.
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Lc) as [_ [_ R1]].
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Uc) as [_ [_ R2]].
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Hlo) as [_ [Nb2 _]].
      pose proof (flt_le_ranks prec emax _ _ Hp Hm Uc) as [_ [Ne2 _]].
      rewrite (flt_leb_rank prec emax b2), (flt_leb_rank prec emax _ e2) by assumption.
      rewrite rank_pos_zero, rank_neg_zero.
      apply orb_true_iff in Zc. destruct Zc as [Z | Z]; apply Z.eqb_eq in Z;
        replace (flt_rank prec emax b2 <=? 1) with true by (symmetry; apply Z.leb_le; lia);
        replace (0 <=? flt_rank prec emax e2) with true by (symmetry; apply Z.leb_le; lia);
        rewrite !orb_true_r; reflexivity. }
    exfalso. assert (Fa : flt_is_finite prec emax a = true) by (apply flt_is_finite_spec; split; assumption).
    destruct (flt_sign prec emax a) eqn:Sa.
    - destruct (FB a c Fa Nc Zc) as [_ [L _]]; [exact Sa |]. rewrite (flt_le_nan_r _ _ _ _ L) in R. discriminate.
    - destruct (FB a c Fa Nc Zc) as [[L _] _]; [exact Sa |]. rewrite (flt_le_nan_r _ _ _ _ L) in R. discriminate. }
  assert (Wn : forall b e, owf (Some (FvalArith.neg prec emax (fmod_part_gen prec emax Hp Hm exact fm n b e b2 e2))))
    by (intros; apply neg_wf; [exact Hp | exact Hm | apply fmod_part_gen_wf]).
  assert (Wp : forall b e, owf (Some (fmod_part_gen prec emax Hp Hm exact fm n b e b2 e2))) by (intros; apply fmod_part_gen_wf).
  (* Soundness of each part for a non-NaN base of the right sign. *)
  assert (PosP : forall a' pb pe, (flt_is_nan prec emax (fm a' c) = true -> n = true) ->
                   flt_le (flt_pos_zero prec emax) pb -> flt_le pb a' -> flt_le a' pe ->
                   gamma (fmod_part_gen prec emax Hp Hm exact fm n pb pe b2 e2) (fm a' c)).
  { intros a' pb pe Nf H0 H1 H2.
    destruct (flt_is_nan prec emax c) eqn:Nc.
    { assert (R : flt_is_nan prec emax (fm a' c) = true) by (apply FN; right; left; exact Nc).
      unfold fmod_part_gen. destruct (positive_fmod_gen prec emax Hp Hm exact fm pb pe b2 e2).
      apply mk_itv_sound; [exact Hp | exact Hm |]. rewrite R. apply Nf. exact R. }
    unfold gamma in Hc. rewrite Nc in Hc. destruct Hc as [Lc Uc].
    apply positive_fmod_gen_sound; try assumption.
    - intro I. apply Nf. apply FN. right; right; left. exact I.
    - intro Z. apply Nf. apply FN. right; right; right. exact Z. }
  assert (NegP : forall nb ne, flt_le nb a -> flt_le a ne -> flt_le ne (flt_neg_zero prec emax) ->
                   gamma (FvalArith.neg prec emax (fmod_part_gen prec emax Hp Hm exact fm n
                            (flt_neg prec emax ne) (flt_neg prec emax nb) b2 e2)) (fm a c)).
  { intros nb ne H1 H2 H3.
    rewrite <- (flt_neg_invol prec emax (fm a c)), <- FNg.
    apply neg_sound; [exact Hp | exact Hm | apply fmod_part_gen_wf |].
    apply PosP.
    - intro R. apply Nflag. rewrite FNg, flt_neg_is_nan in R. exact R.
    - replace (flt_pos_zero prec emax) with (flt_neg prec emax (flt_neg_zero prec emax)) by reflexivity.
      apply flt_neg_antitone; assumption.
    - apply flt_neg_antitone; assumption.
    - apply flt_neg_antitone; assumption. }
  destruct (flt_is_nan prec emax a) eqn:Na.
  { (* NaN base: every part carries the flag. *)
    assert (R : flt_is_nan prec emax (fm a c) = true) by (apply FN; left; exact Na).
    assert (P : forall b e, gamma (fmod_part_gen prec emax Hp Hm exact fm n b e b2 e2) (fm a c)).
    { intros b e. unfold fmod_part_gen. destruct (positive_fmod_gen prec emax Hp Hm exact fm b e b2 e2).
      apply mk_itv_sound; [exact Hp | exact Hm |]. rewrite R. apply Nflag. exact R. }
    destruct (split_by_sign prec emax b1 e1) as [[[nb ne] |] [[pb pe] |]].
    - apply join_opt_gamma_l; try assumption; [apply Wn | apply Wp | apply neg_keeps_nan; [exact R | apply P]].
    - apply join_opt_gamma_l; try assumption; [apply Wn | exact I | apply neg_keeps_nan; [exact R | apply P]].
    - apply join_opt_gamma_r; try assumption; [exact I | apply Wp | apply P].
    - apply top_gamma; assumption. }
  unfold gamma in Ha. rewrite Na in Ha. destruct Ha as [La Ua].
  unfold split_by_sign.
  rewrite (flt_leb_rank prec emax e1), (flt_leb_rank prec emax _ b1) by assumption.
  rewrite rank_neg_zero, rank_pos_zero.
  pose proof (flt_le_ranks prec emax _ _ Hp Hm La) as [_ [_ Ra1]].
  pose proof (flt_le_ranks prec emax _ _ Hp Hm Ua) as [_ [_ Ra2]].
  assert (LE : forall u v, flt_is_nan prec emax u = false -> flt_is_nan prec emax v = false ->
                 flt_rank prec emax u <= flt_rank prec emax v -> flt_le u v)
    by (intros; apply le_of_rank; assumption).
  destruct (Z.leb_spec (flt_rank prec emax e1) 0) as [S1 | S1].
  { apply join_opt_gamma_l; try assumption; [apply Wn | exact I |].
    apply NegP; [exact La | exact Ua | apply LE; try assumption; try reflexivity; rewrite rank_neg_zero; lia]. }
  destruct (Z.leb_spec 1 (flt_rank prec emax b1)) as [S2 | S2].
  { apply join_opt_gamma_r; try assumption; [exact I | apply Wp |].
    apply PosP; [exact Nflag | apply LE; try assumption; try reflexivity; rewrite rank_pos_zero; lia | exact La | exact Ua]. }
  destruct (Z_le_gt_dec (flt_rank prec emax a) 0) as [An | Ap].
  - apply join_opt_gamma_l; try assumption; [apply Wn | apply Wp |].
    apply NegP; [exact La | apply LE; try assumption; try reflexivity; rewrite rank_neg_zero; lia |
                 apply flt_le_refl; [exact Hp | exact Hm | reflexivity]].
  - apply join_opt_gamma_r; try assumption; [apply Wn | apply Wp |].
    apply PosP; [exact Nflag | apply flt_le_refl; [exact Hp | exact Hm | reflexivity] |
                 apply LE; try assumption; try reflexivity; rewrite rank_pos_zero; lia | exact Ua].
Qed.

Theorem fmod_sound : forall prec emax Hp Hm (fm : bin_fn prec emax) x y a c0,
  fmod_nan_spec fm -> fmod_abs_spec fm -> fmod_bound_spec fm ->
  fmod_neg_spec fm -> fmod_small_spec fm -> fmod_exact_spec fm ->
  wf x -> wf y -> gamma x a -> gamma y c0 ->
  gamma (fmod prec emax Hp Hm fm x y) (fm a c0).
Proof.
  intros. apply fmod_gen_sound; assumption.
Qed.
