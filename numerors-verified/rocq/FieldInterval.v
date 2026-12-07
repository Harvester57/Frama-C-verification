From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool.
From Flocq Require Import Core.Core.
From NumerorsVerified Require Import NumScalar.

(** * [Field_interval.Make (Rational)] (Eva 34.0~beta).

    [plugins/eva/src/values/non_integer_arithmetic/field_interval.ml]: the
    interval abstraction used by Numerors for the real values, the absolute
    errors and the relative errors.  A bound is a rational or an infinity
    ([None]); the concretisation is a set of real numbers.  Upstream
    computes the bounds with Zarith extended rationals, where [0 * inf] and
    [inf - inf] are undefined: [between] turns any undefined bound into
    [top], so the upstream result is always a superset of the result below
    on bounded intervals (checked by the differential suite).  The verified
    multiplication returns [top] on unbounded operands of mixed signs.

    [sqrt] takes its bounds from [qsqrt_lo] / [qsqrt_hi], one refinement step
    with the precision the upstream loop of [Rational.sqrt] stops at
    ([10^-32]); the upstream loop does not terminate on [+inf]
    (bug_sqrt_infinite_bound_hang, NegativeWitnesses). *)

Open Scope R_scope.

Record itv : Type := mk_itv { lo : option Q; hi : option Q }.

Definition lo_ok (l : option Q) (x : R) : Prop :=
  match l with None => True | Some a => Q2R a <= x end.
Definition hi_ok (h : option Q) (x : R) : Prop :=
  match h with None => True | Some b => x <= Q2R b end.
Definition gamma (i : itv) (x : R) : Prop := lo_ok (lo i) x /\ hi_ok (hi i) x.

(** ------------------------------------------------------------------------- *)
(** Constructors and lattice.                                                 *)
(** ------------------------------------------------------------------------- *)

Definition singleton (q : Q) : itv := mk_itv (Some q) (Some q).
Definition zero : itv := singleton 0%Q.
Definition one : itv := singleton 1%Q.
Definition top : itv := mk_itv None None.

Definition lo_min (a b : option Q) : option Q :=
  match a, b with Some x, Some y => Some (qmin x y) | _, _ => None end.
Definition hi_max (a b : option Q) : option Q :=
  match a, b with Some x, Some y => Some (qmax x y) | _, _ => None end.
Definition lo_max (a b : option Q) : option Q :=
  match a, b with
  | Some x, Some y => Some (qmax x y)
  | Some x, None => Some x
  | None, y => y
  end.
Definition hi_min (a b : option Q) : option Q :=
  match a, b with
  | Some x, Some y => Some (qmin x y)
  | Some x, None => Some x
  | None, y => y
  end.

(** [lo_le a b]: the lower bound [a] is below [b]. *)
Definition lo_le (a b : option Q) : bool :=
  match a, b with None, _ => true | Some _, None => false | Some x, Some y => qle x y end.
Definition hi_le (a b : option Q) : bool :=
  match a, b with _, None => true | None, Some _ => false | Some x, Some y => qle x y end.

Definition join (a b : itv) : itv := mk_itv (lo_min (lo a) (lo b)) (hi_max (hi a) (hi b)).
Definition is_included (a b : itv) : bool := lo_le (lo b) (lo a) && hi_le (hi a) (hi b).

Definition nonempty (l h : option Q) : bool :=
  match l, h with Some x, Some y => qle x y | _, _ => true end.

Definition narrow (a b : itv) : option itv :=
  let l := lo_max (lo a) (lo b) in
  let h := hi_min (hi a) (hi b) in
  if nonempty l h then Some (mk_itv l h) else None.

Definition is_top (a : itv) : bool :=
  match lo a, hi a with None, None => true | _, _ => false end.

(** ------------------------------------------------------------------------- *)
(** Arithmetic.                                                               *)
(** ------------------------------------------------------------------------- *)

Definition lift2 (f : Q -> Q -> Q) (a b : option Q) : option Q :=
  match a, b with Some x, Some y => Some (f x y) | _, _ => None end.

Definition neg (a : itv) : itv := mk_itv (option_map qneg (hi a)) (option_map qneg (lo a)).
Definition add (a b : itv) : itv := mk_itv (lift2 qadd (lo a) (lo b)) (lift2 qadd (hi a) (hi b)).
Definition sub (a b : itv) : itv := mk_itv (lift2 qsub (lo a) (hi b)) (lift2 qsub (hi a) (lo b)).

Definition nonneg (a : itv) : bool :=
  match lo a with Some l => qle 0 l | None => false end.

Definition mul (a b : itv) : itv :=
  match lo a, hi a, lo b, hi b with
  | Some l1, Some h1, Some l2, Some h2 =>
      let p1 := qmul l1 l2 in let p2 := qmul l1 h2 in
      let p3 := qmul h1 l2 in let p4 := qmul h1 h2 in
      mk_itv (Some (qmin (qmin p1 p2) (qmin p3 p4))) (Some (qmax (qmax p1 p2) (qmax p3 p4)))
  | _, _, _, _ =>
      if nonneg a && nonneg b
      then mk_itv (lift2 qmul (lo a) (lo b)) (lift2 qmul (hi a) (hi b))
      else top
  end.

(** [1 / b] when [b] excludes zero. *)
Definition inv (b : itv) : itv :=
  match lo b, hi b with
  | Some l, h =>
      if qlt 0 l then
        mk_itv (match h with Some h' => Some (qdiv 1 h') | None => Some 0%Q end) (Some (qdiv 1 l))
      else
        match h with
        | Some h' => if qlt h' 0 then mk_itv (Some (qdiv 1 h')) (Some (qdiv 1 l)) else top
        | None => top
        end
  | None, Some h' =>
      if qlt h' 0 then mk_itv (Some (qdiv 1 h')) (Some 0%Q) else top
  | None, None => top
  end.

Definition excludes_zero (b : itv) : bool :=
  match lo b, hi b with
  | Some l, _ => qlt 0 l || (match hi b with Some h => qlt h 0 | None => false end)
  | None, Some h => qlt h 0
  | None, None => false
  end.

Definition div (a b : itv) : itv := if excludes_zero b then mul a (inv b) else top.

(** Square root bounds: one bisection with the upstream target precision. *)
Definition sqrt_scale : Z := (10 ^ 32)%Z.
Definition qsqrt_pair (q : Q) : Q * Q :=
  let n := (Qnum q * Zpos (Qden q) * sqrt_scale * sqrt_scale)%Z in
  let d := Z.to_pos (Zpos (Qden q) * sqrt_scale)%Z in
  let '(l, h) := isqrt n in (Qmake l d, Qmake h d).
Definition qsqrt_lo (q : Q) : Q := if qle q 0 then 0%Q else fst (qsqrt_pair q).
Definition qsqrt_hi (q : Q) : Q := if qle q 0 then 0%Q else snd (qsqrt_pair q).

Definition sqrt_itv (a : itv) : itv :=
  match lo a with
  | Some l => if qle 0 l then mk_itv (Some (qsqrt_lo l)) (option_map qsqrt_hi (hi a)) else top
  | None => top
  end.

(** ------------------------------------------------------------------------- *)
(** Backward comparisons ([backward_left_less_than] / [_greater_than]).        *)
(** ------------------------------------------------------------------------- *)

Definition backward_le (left right : itv) : option itv :=
  let h := hi_min (hi left) (hi right) in
  if nonempty (lo left) h then Some (mk_itv (lo left) h) else None.

Definition backward_ge (left right : itv) : option itv :=
  let l := lo_max (lo left) (lo right) in
  if nonempty l (hi left) then Some (mk_itv l (hi left)) else None.

(** Bounds of the absolute values ([abs_exact_bounds]); [None] if unbounded. *)
Definition abs_bounds (a : itv) : option (Q * Q) :=
  match lo a, hi a with
  | Some l, Some h =>
      let m := qmax (qabs l) (qabs h) in
      if qle l 0 && qle 0 h then Some (0%Q, m) else Some (qmin (qabs l) (qabs h), m)
  | _, _ => None
  end.

(** ------------------------------------------------------------------------- *)
(** Soundness.                                                                *)
(** ------------------------------------------------------------------------- *)

Ltac qR := repeat (rewrite ?qadd_R, ?qsub_R, ?qmul_R, ?qneg_R, ?qmin_R, ?qmax_R, ?qabs_R).

Theorem singleton_sound : forall q, gamma (singleton q) (Q2R q).
Proof. intros q. split; simpl; lra. Qed.

Theorem top_sound : forall x, gamma top x.
Proof. intros x. split; exact I. Qed.

Theorem join_sound_l : forall a b x, gamma a x -> gamma (join a b) x.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x [H1 H2]; split; simpl in *; qR; auto;
    try (eapply Rle_trans; [apply Rmin_l | exact H1]);
    try (eapply Rle_trans; [exact H2 | apply Rmax_l]).
Qed.

Theorem join_sound_r : forall a b x, gamma b x -> gamma (join a b) x.
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x [H1 H2]; split; simpl in *; qR; auto;
    try (eapply Rle_trans; [apply Rmin_r | exact H1]);
    try (eapply Rle_trans; [exact H2 | apply Rmax_r]).
Qed.

Theorem is_included_sound : forall a b x, is_included a b = true -> gamma a x -> gamma b x.
Proof.
  intros a b x Hi [H1 H2]. unfold is_included in Hi.
  apply andb_true_iff in Hi. destruct Hi as [A B]. split.
  - destruct a as [[l1|] h1], b as [[l2|] h2]; simpl in *; auto; try discriminate.
    apply qle_spec in A. lra.
  - destruct a as [l1 [h1|]], b as [l2 [h2|]]; simpl in *; auto; try discriminate.
    apply qle_spec in B. lra.
Qed.

Lemma lo_max_ok : forall a b x, lo_ok a x -> lo_ok b x -> lo_ok (lo_max a b) x.
Proof. intros [a|] [b|] x Ha Hb; simpl in *; qR; auto. apply Rmax_lub; assumption. Qed.

Lemma hi_min_ok : forall a b x, hi_ok a x -> hi_ok b x -> hi_ok (hi_min a b) x.
Proof. intros [a|] [b|] x Ha Hb; simpl in *; qR; auto. apply Rmin_glb; assumption. Qed.

Lemma nonempty_sound : forall l h x, lo_ok l x -> hi_ok h x -> nonempty l h = true.
Proof.
  intros [l|] [h|] x Hl Hh; simpl in *; auto. apply qle_spec. lra.
Qed.

Theorem narrow_sound : forall a b x, gamma a x -> gamma b x ->
  exists c, narrow a b = Some c /\ gamma c x.
Proof.
  intros a b x [A1 A2] [B1 B2]. unfold narrow.
  pose proof (lo_max_ok _ _ _ A1 B1) as L. pose proof (hi_min_ok _ _ _ A2 B2) as H.
  rewrite (nonempty_sound _ _ _ L H). eexists. split; [reflexivity | split; assumption].
Qed.

Theorem narrow_bottom_sound : forall a b x, narrow a b = None -> gamma a x -> gamma b x -> False.
Proof.
  intros a b x E Ha Hb. destruct (narrow_sound a b x Ha Hb) as [c [E' _]]. congruence.
Qed.

Theorem neg_sound : forall a x, gamma a x -> gamma (neg a) (- x).
Proof.
  intros [[l|] [h|]] x [H1 H2]; split; simpl in *; qR; auto; lra.
Qed.

Theorem add_sound : forall a b x y, gamma a x -> gamma b y -> gamma (add a b) (x + y).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x y [A1 A2] [B1 B2]; split; simpl in *; qR; auto; lra.
Qed.

Theorem sub_sound : forall a b x y, gamma a x -> gamma b y -> gamma (sub a b) (x - y).
Proof.
  intros [[l1|] [h1|]] [[l2|] [h2|]] x y [A1 A2] [B1 B2]; split; simpl in *; qR; auto; lra.
Qed.

Lemma lin_bounds : forall u t v s, u <= t <= v ->
  Rmin (u * s) (v * s) <= t * s <= Rmax (u * s) (v * s).
Proof.
  intros u t v s [H1 H2]. destruct (Rle_or_lt 0 s) as [P | P].
  - split; [eapply Rle_trans; [apply Rmin_l | nra] | eapply Rle_trans; [| apply Rmax_r]; nra].
  - split; [eapply Rle_trans; [apply Rmin_r | nra] | eapply Rle_trans; [| apply Rmax_l]; nra].
Qed.

Lemma Rmin_mono : forall a b c d, c <= a -> d <= b -> Rmin c d <= Rmin a b.
Proof. intros. unfold Rmin. repeat destruct Rle_dec; lra. Qed.

Lemma Rmax_mono : forall a b c d, a <= c -> b <= d -> Rmax a b <= Rmax c d.
Proof. intros. unfold Rmax. repeat destruct Rle_dec; lra. Qed.

Lemma mul_corners : forall a b c d x y, a <= x <= b -> c <= y <= d ->
  Rmin (Rmin (a * c) (a * d)) (Rmin (b * c) (b * d)) <= x * y <=
  Rmax (Rmax (a * c) (a * d)) (Rmax (b * c) (b * d)).
Proof.
  intros a b c d x y Hx Hy.
  pose proof (lin_bounds a x b y Hx) as [X1 X2].
  pose proof (lin_bounds c y d a Hy) as [A1 A2].
  pose proof (lin_bounds c y d b Hy) as [B1 B2].
  rewrite !(Rmult_comm _ a) in A1, A2. rewrite !(Rmult_comm _ b) in B1, B2.
  split.
  - eapply Rle_trans; [| exact X1]. apply Rmin_mono; assumption.
  - eapply Rle_trans; [exact X2 |]. apply Rmax_mono; assumption.
Qed.

Lemma mul_nonneg_case : forall a b x y, gamma a x -> gamma b y -> nonneg a && nonneg b = true ->
  gamma (mk_itv (lift2 qmul (lo a) (lo b)) (lift2 qmul (hi a) (hi b))) (x * y).
Proof.
  intros [[l1|] h1] [[l2|] h2] x y [A1 A2] [B1 B2] N; unfold nonneg in N;
    apply andb_true_iff in N; destruct N as [N1 N2]; simpl in *; try discriminate.
  apply qle_spec in N1. apply qle_spec in N2. rewrite RMicromega.Q2R_0 in N1, N2.
  split; simpl.
  - qR. nra.
  - destruct h1 as [h1|], h2 as [h2|]; simpl in *; auto. qR. nra.
Qed.

Theorem mul_sound : forall a b x y, gamma a x -> gamma b y -> gamma (mul a b) (x * y).
Proof.
  intros a b x y Ha Hb. unfold mul.
  destruct a as [[l1|] [h1|]], b as [[l2|] [h2|]];
    try (destruct (nonneg _ && nonneg _) eqn:N;
         [exact (mul_nonneg_case _ _ x y Ha Hb N) | apply top_sound]).
  destruct Ha as [A1 A2], Hb as [B1 B2]. simpl in *.
  pose proof (mul_corners _ _ _ _ x y (conj A1 A2) (conj B1 B2)) as [M1 M2].
  split; simpl; qR; assumption.
Qed.

Theorem excludes_zero_sound : forall b y, excludes_zero b = true -> gamma b y -> y <> 0.
Proof.
  intros [[l|] [h|]] y E [B1 B2]; unfold excludes_zero in E; simpl in *.
  - apply orb_true_iff in E. destruct E as [E | E]; apply qlt_spec in E;
      rewrite RMicromega.Q2R_0 in E; lra.
  - apply orb_true_iff in E. destruct E as [E | E]; [| discriminate E].
    apply qlt_spec in E. rewrite RMicromega.Q2R_0 in E. lra.
  - apply qlt_spec in E. rewrite RMicromega.Q2R_0 in E. lra.
  - discriminate E.
Qed.

Lemma Q2R_1 : Q2R 1%Q = 1.
Proof. unfold Q2R. simpl. lra. Qed.

Theorem inv_sound : forall b y, excludes_zero b = true -> gamma b y -> gamma (inv b) (/ y).
Proof.
  intros b y E H. pose proof (excludes_zero_sound b y E H) as Y.
  destruct b as [[l|] [h|]]; destruct H as [B1 B2]; unfold inv; simpl in *.
  - destruct (qlt 0 l) eqn:L.
    + apply qlt_spec in L. rewrite RMicromega.Q2R_0 in L.
      assert (Hh : Q2R h <> 0) by lra. assert (Hl : Q2R l <> 0) by lra.
      split; simpl; rewrite qdiv_R by assumption; rewrite Q2R_1;
        unfold Rdiv; rewrite Rmult_1_l; apply Rinv_le_contravar; lra.
    + destruct (qlt h 0) eqn:H'; [| apply top_sound].
      apply qlt_spec in H'. rewrite RMicromega.Q2R_0 in H'.
      assert (Hh : Q2R h <> 0) by lra. assert (Hl : Q2R l <> 0) by lra.
      split; simpl; rewrite qdiv_R by assumption; rewrite Q2R_1; unfold Rdiv; rewrite Rmult_1_l.
      * assert (0 < - y) by lra. assert (0 < - Q2R h) by lra.
        apply Ropp_le_cancel. rewrite <- !Rinv_opp. apply Rinv_le_contravar; lra.
      * assert (0 < - y) by lra. assert (0 < - Q2R l) by lra.
        apply Ropp_le_cancel. rewrite <- !Rinv_opp. apply Rinv_le_contravar; lra.
  - destruct (qlt 0 l) eqn:L; [| apply top_sound].
    apply qlt_spec in L. rewrite RMicromega.Q2R_0 in L.
    assert (Hl : Q2R l <> 0) by lra.
    split; simpl.
    + rewrite RMicromega.Q2R_0. left. apply Rinv_0_lt_compat. lra.
    + rewrite qdiv_R by assumption. rewrite Q2R_1. unfold Rdiv. rewrite Rmult_1_l.
      apply Rinv_le_contravar; lra.
  - destruct (qlt h 0) eqn:H'; [| apply top_sound].
    apply qlt_spec in H'. rewrite RMicromega.Q2R_0 in H'.
    assert (Hh : Q2R h <> 0) by lra.
    split; simpl.
    + rewrite qdiv_R by assumption. rewrite Q2R_1. unfold Rdiv. rewrite Rmult_1_l.
      assert (0 < - y) by lra. assert (0 < - Q2R h) by lra.
      apply Ropp_le_cancel. rewrite <- !Rinv_opp. apply Rinv_le_contravar; lra.
    + rewrite RMicromega.Q2R_0. left. apply Rinv_lt_0_compat. lra.
  - apply top_sound.
Qed.

Theorem div_sound : forall a b x y, gamma a x -> gamma b y -> gamma (div a b) (x / y).
Proof.
  intros a b x y Ha Hb. unfold div. destruct (excludes_zero b) eqn:E; [| apply top_sound].
  apply mul_sound; [exact Ha | apply inv_sound; assumption].
Qed.

(** Square root bounds. *)
Lemma qsqrt_pair_spec : forall q, 0 < Q2R q ->
  0 <= Q2R (fst (qsqrt_pair q)) /\ 0 < Q2R (snd (qsqrt_pair q)) /\
  Q2R (fst (qsqrt_pair q)) * Q2R (fst (qsqrt_pair q)) <= Q2R q <
  Q2R (snd (qsqrt_pair q)) * Q2R (snd (qsqrt_pair q)).
Proof.
  intros [n d] Hq. rewrite Q2R_make in Hq.
  assert (Hd : 0 < IZR (Zpos d)) by (apply IZR_lt; lia).
  assert (Hn : (0 < n)%Z).
  { apply lt_IZR. apply (Rmult_lt_reg_r (/ IZR (Zpos d))); [apply Rinv_0_lt_compat; lra |].
    rewrite Rmult_0_l. exact Hq. }
  unfold qsqrt_pair. simpl Qnum. simpl Qden.
  assert (HS : (0 < sqrt_scale)%Z) by (unfold sqrt_scale; lia).
  set (N := (n * Zpos d * sqrt_scale * sqrt_scale)%Z).
  assert (HN : (0 <= N)%Z) by (unfold N; nia).
  pose proof (isqrt_spec N HN) as Hs.
  destruct (isqrt N) as [l h]. destruct Hs as [L0 [L1 [L2 L3]]]. cbn [fst snd].
  rewrite !Q2R_make, Z2Pos.id by nia.
  set (DS := IZR (Zpos d * sqrt_scale)).
  assert (PDS : 0 < DS) by (apply IZR_lt; nia).
  assert (EN : IZR N = IZR n / IZR (Zpos d) * (DS * DS)).
  { unfold N, DS. rewrite !mult_IZR. field. lra. }
  apply IZR_lt in L3.
  apply IZR_le in L0. apply IZR_le in L1. apply IZR_lt in L2. rewrite !mult_IZR in L1, L2.
  rewrite EN in L1, L2.
  assert (Sq : forall z, z / DS * (z / DS) = z * z / (DS * DS)) by (intros; field; lra).
  split; [apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra] |].
  split; [apply Rdiv_lt_0_compat; lra |].
  rewrite !Sq. split.
  - apply (Rmult_le_reg_r (DS * DS)); [nra |]. unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l by nra.
    rewrite Rmult_1_r. exact L1.
  - apply (Rmult_lt_reg_r (DS * DS)); [nra |]. unfold Rdiv at 2. rewrite Rmult_assoc, Rinv_l by nra.
    rewrite Rmult_1_r. exact L2.
Qed.

Theorem qsqrt_bounds_sound : forall q, 0 <= Q2R q ->
  Q2R (qsqrt_lo q) <= sqrt (Q2R q) <= Q2R (qsqrt_hi q).
Proof.
  intros q Hq. unfold qsqrt_lo, qsqrt_hi. destruct (qle q 0) eqn:E.
  - apply qle_spec in E. rewrite RMicromega.Q2R_0 in *.
    replace (Q2R q) with 0 by lra. rewrite sqrt_0. lra.
  - apply qle_false in E. rewrite RMicromega.Q2R_0 in E.
    destruct (qsqrt_pair_spec q E) as [P0 [Hb [P1 P2]]].
    set (a := Q2R (fst (qsqrt_pair q))) in *. set (b := Q2R (snd (qsqrt_pair q))) in *.
    split.
    + rewrite <- (sqrt_square a) by exact P0. apply sqrt_le_1_alt. exact P1.
    + rewrite <- (sqrt_square b) by lra. left. apply sqrt_lt_1_alt. split; lra.
Qed.

Theorem sqrt_sound : forall a x, gamma a x -> 0 <= x -> gamma (sqrt_itv a) (sqrt x).
Proof.
  intros [[l|] h] x [H1 H2] Hx; unfold sqrt_itv; simpl in *; [| apply top_sound].
  destruct (qle 0 l) eqn:E; [| apply top_sound].
  apply qle_spec in E. rewrite RMicromega.Q2R_0 in E.
  split; simpl.
  - destruct (qsqrt_bounds_sound l E) as [S1 _]. eapply Rle_trans; [exact S1 |].
    apply sqrt_le_1_alt. exact H1.
  - destruct h as [h|]; simpl in *; [| exact I].
    assert (Eh : 0 <= Q2R h) by lra.
    destruct (qsqrt_bounds_sound h Eh) as [_ S2]. eapply Rle_trans; [| exact S2].
    apply sqrt_le_1_alt. exact H2.
Qed.

Theorem backward_le_sound : forall left right x y, gamma left x -> gamma right y -> x <= y ->
  exists r, backward_le left right = Some r /\ gamma r x.
Proof.
  intros [l1 h1] [l2 h2] x y [A1 A2] [B1 B2] Hxy. unfold backward_le. simpl in *.
  assert (H : hi_ok (hi_min h1 h2) x).
  { apply hi_min_ok; [exact A2 |]. destruct h2; simpl in *; [lra | exact I]. }
  rewrite (nonempty_sound _ _ _ A1 H). eexists. split; [reflexivity | split; assumption].
Qed.

Theorem backward_ge_sound : forall left right x y, gamma left x -> gamma right y -> y <= x ->
  exists r, backward_ge left right = Some r /\ gamma r x.
Proof.
  intros [l1 h1] [l2 h2] x y [A1 A2] [B1 B2] Hxy. unfold backward_ge. simpl in *.
  assert (L : lo_ok (lo_max l1 l2) x).
  { apply lo_max_ok; [exact A1 |]. destruct l2; simpl in *; [lra | exact I]. }
  rewrite (nonempty_sound _ _ _ L A2). eexists. split; [reflexivity | split; assumption].
Qed.

Theorem abs_bounds_sound : forall a x l u, abs_bounds a = Some (l, u) -> gamma a x ->
  0 <= Q2R l /\ Q2R l <= Rabs x <= Q2R u.
Proof.
  intros [[l1|] [h1|]] x l u E [A1 A2]; unfold abs_bounds in E; simpl in *; try discriminate.
  destruct (qle l1 0 && qle 0 h1) eqn:Z; inversion E; subst; clear E; qR.
  - apply andb_true_iff in Z. destruct Z as [Z1 Z2]. apply qle_spec in Z1. apply qle_spec in Z2.
    rewrite RMicromega.Q2R_0 in *. split; [lra |]. split; [apply Rabs_pos |].
    unfold Rmax, Rabs. repeat destruct Rle_dec; repeat destruct Rcase_abs; lra.
  - apply andb_false_iff in Z. destruct Z as [Z | Z]; apply qle_false in Z;
      rewrite RMicromega.Q2R_0 in Z;
      repeat split; unfold Rmin, Rmax, Rabs; repeat destruct Rle_dec; repeat destruct Rcase_abs; lra.
Qed.
