From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool.
From Flocq Require Import Core.Core Sterbenz Mult_error.
From NumerorsVerified Require Import NumScalar FieldInterval.

(** * Rounding-error semantics of [IEEE754.Make] (Eva 34.0~beta).

    [plugins/eva/src/values/non_integer_arithmetic/IEEE754.ml].  The binary32
    ([Single], [Float32]) and binary64 ([Double], [Float64]) formats, Flocq's
    [FLT] round to nearest even, and the three decisions of the error
    semantics, in their verified form:

    - [elementary_abs] (IEEE754.ml:176-238, [elementary]): the interval of
      the rounding error of one correctly rounded operation, computed over
      the rationals from the bounds of the real result on the float operands.
      Fixed: the normal / subnormal thresholds use the smallest normal
      number (#108), and a zero bound gives the zero error instead of
      calling [Rational.log2] on 0 (#130).
    - [linear_exact] (IEEE754.ml:381-394, [is_linear_exact]): the interval
      Sterbenz condition, decided on the float intervals (#109).  The
      [master] variant [linear_exact_master] (zero endpoint shortcut, #139)
      is modelled for the refutation.
    - [pow2_of] (IEEE754.ml:280-283, [is_power_of_two]): power-of-two scaling
      is exact only when the result stays normal (#131).

    The real-number definitions ([rnd], [is_float]) are proof-only. *)

Open Scope R_scope.

Inductive fmt : Type := F32 | F64.

Definition prec_of (f : fmt) : Z := match f with F32 => 24%Z | F64 => 53%Z end.
Definition emax_of (f : fmt) : Z := match f with F32 => 128%Z | F64 => 1024%Z end.
Definition emin_of (f : fmt) : Z := (3 - emax_of f - prec_of f)%Z.
Definition fexp (f : fmt) : Z -> Z := FLT_exp (emin_of f) (prec_of f).
Definition rnd (f : fmt) (x : R) : R :=
  round radix2 (fexp f) (Znearest (fun z => negb (Z.even z))) x.
Definition is_float (f : fmt) (x : R) : Prop := generic_format radix2 (fexp f) x.

Lemma prec_pos : forall f, Prec_gt_0 (prec_of f).
Proof. intros []; unfold Prec_gt_0; simpl; lia. Qed.

Lemma valid_fexp : forall f, Valid_exp (fexp f).
Proof. intros f. unfold fexp. apply FLT_exp_valid. apply prec_pos. Qed.

Lemma monotone_fexp : forall f, Monotone_exp (fexp f).
Proof. intros f. unfold fexp. apply FLT_exp_monotone. Qed.

Global Existing Instance prec_pos.
Global Existing Instance valid_fexp.
Global Existing Instance monotone_fexp.

(** Computable constants (rationals). *)
Definition ulp_one_q (f : fmt) : Q := pow2q (- prec_of f).
Definition delta_q (f : fmt) : Q := pow2q (emin_of f).
Definition smallest_normal_q (f : fmt) : Q := pow2q (emin_of f + prec_of f - 1).
Definition max_float_q (f : fmt) : Q :=
  qsub (pow2q (emax_of f)) (pow2q (emax_of f - prec_of f)).

(** ------------------------------------------------------------------------- *)
(** Elementary rounding error.                                                *)
(** ------------------------------------------------------------------------- *)

Definition elem_bound (f : fmt) (l u : Q) : Q :=
  let eps := if qle (smallest_normal_q f) u
             then qmul (pow2q (qlog2_floor u)) (ulp_one_q f) else 0%Q in
  let del := if qlt l (smallest_normal_q f) then delta_q f else 0%Q in
  qmax eps del.

Definition elementary_abs (f : fmt) (a : itv) : itv :=
  match abs_bounds a with
  | None => top
  | Some (l, u) =>
      if qlt (max_float_q f) u then top
      else if qle u 0 then zero
      else let e := elem_bound f l u in mk_itv (Some (qneg e)) (Some e)
  end.

Lemma rnd_0 : forall f, rnd f 0 = 0.
Proof. intros f. unfold rnd. apply round_0. apply valid_rnd_N. Qed.

Lemma rnd_generic : forall f x, is_float f x -> rnd f x = x.
Proof. intros f x H. unfold rnd. apply round_generic; [apply valid_rnd_N | exact H]. Qed.

Lemma rnd_is_float : forall f x, is_float f (rnd f x).
Proof. intros f x. unfold is_float, rnd. apply generic_format_round; [apply valid_fexp | apply valid_rnd_N]. Qed.

Lemma Q2R_pow2q : forall e, Q2R (pow2q e) = bpow radix2 e.
Proof. exact pow2q_R. Qed.

Lemma elem_bound_nonneg : forall f l u, 0 <= Q2R (elem_bound f l u).
Proof.
  intros f l u. unfold elem_bound. rewrite qmax_R. eapply Rle_trans; [| apply Rmax_r].
  destruct (qlt l _); [unfold delta_q; rewrite Q2R_pow2q; apply bpow_ge_0 | rewrite RMicromega.Q2R_0; lra].
Qed.

Lemma mag_of_qlog2 : forall u, 0 < Q2R u -> mag radix2 (Q2R u) = (qlog2_floor u + 1)%Z :> Z.
Proof.
  intros u H. apply mag_unique_pos. replace (qlog2_floor u + 1 - 1)%Z with (qlog2_floor u) by lia.
  apply qlog2_floor_spec. exact H.
Qed.

Theorem elem_bound_sound : forall f x l u,
  0 <= Q2R l -> Q2R l <= Rabs x <= Q2R u -> 0 < Q2R u ->
  Rabs (rnd f x - x) <= Q2R (elem_bound f l u).
Proof.
  intros f x l u Hl [Hlx Hxu] Hu.
  destruct (Req_dec x 0) as [Hx0 | Hx0].
  { subst x. rewrite rnd_0, Rminus_0_r, Rabs_R0. apply elem_bound_nonneg. }
  assert (Hprec : Prec_gt_0 (prec_of f)) by apply prec_pos.
  eapply Rle_trans; [apply (error_le_half_ulp radix2 (fexp f)) |].
  set (sn := bpow radix2 (emin_of f + prec_of f - 1)).
  assert (Esn : Q2R (smallest_normal_q f) = sn) by (unfold smallest_normal_q; apply Q2R_pow2q).
  assert (Hpe : (0 < prec_of f)%Z) by (destruct f; simpl; lia).
  unfold elem_bound. rewrite qmax_R.
  destruct (Rle_or_lt sn (Rabs x)) as [Hn | Hs].
  - (* normal *)
    assert (Hmag : (emin_of f + prec_of f <= mag radix2 x)%Z).
    { apply mag_ge_bpow. exact Hn. }
    rewrite ulp_neq_0 by exact Hx0. unfold cexp, fexp, FLT_exp. rewrite Z.max_l by lia.
    assert (Hmu : (mag radix2 x <= mag radix2 (Q2R u))%Z).
    { apply mag_le_abs; [exact Hx0 |]. rewrite (Rabs_pos_eq (Q2R u)) by lra. exact Hxu. }
    rewrite (mag_of_qlog2 u Hu) in Hmu.
    destruct (qle (smallest_normal_q f) u) eqn:E.
    2:{ apply qle_false in E. rewrite Esn in E. lra. }
    eapply Rle_trans; [| apply Rmax_l]. rewrite qmul_R, Q2R_pow2q. unfold ulp_one_q. rewrite Q2R_pow2q.
    rewrite <- bpow_plus. replace (/ 2) with (bpow radix2 (-1)) by (simpl; lra).
    rewrite <- bpow_plus. apply bpow_le. lia.
  - (* subnormal *)
    assert (Hsmall : Rabs x < bpow radix2 (emin_of f + prec_of f)).
    { eapply Rlt_le_trans; [exact Hs |]. apply bpow_le. lia. }
    unfold fexp. rewrite (ulp_FLT_small radix2 (emin_of f) (prec_of f) x Hsmall).
    destruct (qlt l (smallest_normal_q f)) eqn:E.
    2:{ apply qlt_false in E. rewrite Esn in E. lra. }
    eapply Rle_trans; [| apply Rmax_r]. unfold delta_q. rewrite Q2R_pow2q.
    pose proof (bpow_gt_0 radix2 (emin_of f)). lra.
Qed.

Theorem elementary_abs_sound : forall f a x, gamma a x ->
  gamma (elementary_abs f a) (rnd f x - x).
Proof.
  intros f a x Ha. unfold elementary_abs.
  destruct (abs_bounds a) as [[l u] |] eqn:E; [| apply top_sound].
  destruct (abs_bounds_sound a x l u E Ha) as [Hl [Hlx Hxu]].
  destruct (qlt (max_float_q f) u); [apply top_sound |].
  destruct (qle u 0) eqn:Z.
  - apply qle_spec in Z. rewrite RMicromega.Q2R_0 in Z.
    assert (x = 0) by (destruct (Req_dec x 0) as [Z0 | Z0]; [exact Z0 | pose proof (Rabs_pos_lt x Z0); lra]).
    subst x. rewrite rnd_0, Rminus_0_r. split; simpl; rewrite RMicromega.Q2R_0; lra.
  - apply qle_false in Z. rewrite RMicromega.Q2R_0 in Z.
    pose proof (elem_bound_sound f x l u Hl (conj Hlx Hxu) Z) as B.
    apply Rabs_le_inv in B. split; simpl; rewrite ?qneg_R; lra.
Qed.

(** ------------------------------------------------------------------------- *)
(** Sterbenz exactness on float bounds.                                       *)
(** ------------------------------------------------------------------------- *)

Definition linear_exact (l r : itv) : bool :=
  match lo l, hi l, lo r, hi r with
  | Some a, Some b, Some c, Some d =>
      (qle (qdiv d 2) a && qle b (qmul c 2)) ||
      (qle (qdiv b 2) c && qle d (qmul a 2)) ||
      (qeq a 0 && qeq b 0) || (qeq c 0 && qeq d 0)
  | _, _, _, _ => false
  end.

Lemma Q2R_2 : Q2R 2%Q = 2.
Proof. unfold Q2R. simpl. lra. Qed.

Theorem linear_exact_sound : forall f l r x y,
  is_float f x -> is_float f y -> gamma l x -> gamma r y ->
  linear_exact l r = true -> rnd f (x - y) = x - y.
Proof.
  intros f [[a|] [b|]] [[c|] [d|]] x y Hx Hy [A1 A2] [B1 B2] H;
    unfold linear_exact in H; simpl in *; try discriminate.
  apply rnd_generic. unfold is_float in *.
  repeat (apply orb_true_iff in H; destruct H as [H | H]);
    apply andb_true_iff in H; destruct H as [H1 H2].
  - apply qle_spec in H1. apply qle_spec in H2.
    rewrite qdiv_R in H1 by (rewrite Q2R_2; lra). rewrite qmul_R in H2. rewrite Q2R_2 in H1, H2.
    apply (sterbenz radix2 (fexp f) x y Hx Hy). lra.
  - apply qle_spec in H1. apply qle_spec in H2.
    rewrite qdiv_R in H1 by (rewrite Q2R_2; lra). rewrite qmul_R in H2. rewrite Q2R_2 in H1, H2.
    replace (x - y) with (- (y - x)) by ring. apply generic_format_opp.
    apply (sterbenz radix2 (fexp f) y x Hy Hx). lra.
  - apply qeq_spec in H1. apply qeq_spec in H2. rewrite RMicromega.Q2R_0 in H1, H2.
    replace (x - y) with (- y) by (assert (x = 0) by lra; subst; ring).
    apply generic_format_opp. exact Hy.
  - apply qeq_spec in H1. apply qeq_spec in H2. rewrite RMicromega.Q2R_0 in H1, H2.
    replace (x - y) with x by (assert (y = 0) by lra; subst; ring). exact Hx.
Qed.

(** [master] (438c6df4): [sterbenz_lemma l.upper r.lower && sterbenz_lemma
    l.lower r.upper], where a zero argument makes [sterbenz_lemma] true. *)
Definition sterbenz_pair (x y : Q) : bool :=
  if qeq x 0 || qeq y 0 then true
  else if (qlt x 0 && qlt 0 y) || (qlt 0 x && qlt y 0) then false
  else
    let x' := qabs x in let y' := qabs y in
    let big := qmax x' y' in let small := qmin x' y' in
    qle big (qmul small 2).

Definition linear_exact_master (l r : itv) : bool :=
  match lo l, hi l, lo r, hi r with
  | Some a, Some b, Some c, Some d => sterbenz_pair b c && sterbenz_pair a d
  | _, _, _, _ => false
  end.

(** ------------------------------------------------------------------------- *)
(** Power-of-two scaling.                                                     *)
(** ------------------------------------------------------------------------- *)

(** [Some k] when the interval is the singleton [2^k] or [-2^k]. *)
Definition pow2_of (a : itv) : option Z :=
  match lo a, hi a with
  | Some x, Some y =>
      if qeq x y && negb (qeq x 0) then
        let k := qlog2_floor (qabs x) in
        if qeq (pow2q k) (qabs x) then Some k else None
      else None
  | _, _ => None
  end.

Lemma pow2_of_spec : forall a k y, pow2_of a = Some k -> gamma a y ->
  y = bpow radix2 k \/ y = - bpow radix2 k.
Proof.
  intros [[x|] [z|]] k y E [H1 H2]; unfold pow2_of in E; simpl in *; try discriminate.
  destruct (qeq x z && negb (qeq x 0)) eqn:C; [| discriminate].
  apply andb_true_iff in C. destruct C as [C1 _]. apply qeq_spec in C1.
  destruct (qeq (pow2q (qlog2_floor (qabs x))) (qabs x)) eqn:P; [| discriminate].
  inversion E; subst k. apply qeq_spec in P. rewrite Q2R_pow2q, qabs_R in P.
  assert (y = Q2R x) by lra. subst y.
  unfold Rabs in P. destruct Rcase_abs; [right | left]; lra.
Qed.

Theorem pow2_scaling_exact : forall f x k,
  is_float f x -> (x = 0 \/ Q2R (smallest_normal_q f) <= Rabs (x * bpow radix2 k)) ->
  is_float f (x * bpow radix2 k).
Proof.
  intros f x k Hx [Z | H].
  - subst x. rewrite Rmult_0_l. apply generic_format_0.
  - destruct (Req_dec x 0) as [Z | Z]; [subst x; rewrite Rmult_0_l; apply generic_format_0 |].
    unfold is_float, fexp in *. apply (mult_bpow_exact_FLT radix2 (emin_of f) (prec_of f)); [exact Hx |].
    unfold smallest_normal_q in H. rewrite Q2R_pow2q in H.
    assert (Hm : (emin_of f + prec_of f <= mag radix2 (x * bpow radix2 k))%Z)
      by (apply mag_ge_bpow; replace (emin_of f + prec_of f - 1)%Z with (emin_of f + prec_of f - 1)%Z by lia; exact H).
    rewrite mag_mult_bpow in Hm by exact Z. lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** Formats.                                                                  *)
(** ------------------------------------------------------------------------- *)

Theorem int_is_float : forall f n, (Z.abs n < 2 ^ prec_of f)%Z -> is_float f (IZR n).
Proof.
  intros f n H. unfold is_float, fexp.
  apply generic_format_FLT. exists (Float radix2 n 0).
  - unfold F2R. simpl. ring.
  - simpl. eapply Z.lt_le_trans; [exact H |]. destruct f; vm_compute; intro X; discriminate X.
  - simpl. destruct f; unfold emin_of, emax_of, prec_of; lia.
Qed.

Theorem float32_is_float64 : forall x, is_float F32 x -> is_float F64 x.
Proof.
  intros x H. unfold is_float, fexp in *.
  apply generic_format_FLT. apply FLT_format_generic in H; [| apply prec_pos].
  destruct H as [[m e] E Hm He]. exists (Float radix2 m e); [exact E | |].
  - simpl in *. eapply Z.lt_le_trans; [exact Hm |]. vm_compute. intro X; discriminate X.
  - simpl in *. unfold emin_of, emax_of, prec_of in *. lia.
Qed.
