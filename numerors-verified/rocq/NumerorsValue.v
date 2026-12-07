From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool List.
From Flocq Require Import Core.Core.
From IvalVerified Require IvalSpec.
From NumerorsVerified Require Import NumScalar FieldInterval ErrorModel.
Import ListNotations.

(** * The Numerors value: reduced product of the real value, the absolute
    error and the relative error ([IEEE754.Make] and [Value.Make], Eva
    34.0~beta).

    A concrete state of a floating-point variable is the pair [(x, f)] of its
    real value [x] (the result of the computation with real arithmetic) and
    of its floating-point value [f].  The representation [{exact; absolute;
    relative; format}] abstracts [(x, f)] when [x] is in [exact], [f - x] in
    [absolute], [(f - x) / x] in [relative] (for [x <> 0]) and [f] is a float
    of [format].  [VFalse] is the integer 0 of a false condition, [VTop]
    every pair.

    Verified design choices (each sound, each checked against upstream by the
    differential suite):
    - [make] deduces the relative error from the absolute one
      ([absolute / exact] when [exact] excludes 0), the [relative] reduction
      of the upstream reduced product, instead of propagating it separately;
    - the exactness shortcuts read the float intervals ([approx = exact +
      absolute]) and take scaling by a power of two as exact only in the
      normal range;
    - [sqrt] propagates the absolute error as [(f - x) / (sqrt f + sqrt x)];
    - the backward comparisons reduce the float interval and then the real
      value through [x = f - (f - x)], never the real values directly;
    - constants and the binary64 to binary32 cast add the elementary error
      of the format (no double rounding, no real-value rounding). *)

Open Scope R_scope.

Record repr : Type := mk_repr { exact : itv; absolute : itv; relative : itv; format : fmt }.

Inductive value : Type := VTop | VFalse | VRepr (r : repr).

Definition approx (r : repr) : itv := add (exact r) (absolute r).

Definition gamma_repr (p : repr) (x f : R) : Prop :=
  gamma (exact p) x /\ gamma (absolute p) (f - x) /\
  (x <> 0 -> gamma (relative p) ((f - x) / x)) /\ is_float (format p) f.

Definition gamma_value (v : value) (x f : R) : Prop :=
  match v with VTop => True | VFalse => x = 0 /\ f = 0 | VRepr p => gamma_repr p x f end.

Lemma gamma_zero : gamma zero 0.
Proof. split; simpl; rewrite RMicromega.Q2R_0; lra. Qed.

Definition fmt_eqb (a b : fmt) : bool :=
  match a, b with F32, F32 | F64, F64 => true | _, _ => false end.

Lemma fmt_eqb_spec : forall a b, fmt_eqb a b = true -> a = b.
Proof. intros [] [] H; simpl in H; congruence. Qed.

Definition relative_of (ex ab : itv) : itv := if excludes_zero ex then div ab ex else top.

Definition make (ex ab : itv) (fm : fmt) : value :=
  if is_top ex then VTop else VRepr (mk_repr ex ab (relative_of ex ab) fm).

Lemma make_sound : forall ex ab fm x f,
  gamma ex x -> gamma ab (f - x) -> is_float fm f -> gamma_value (make ex ab fm) x f.
Proof.
  intros ex ab fm x f Hx Ha Hf. unfold make. destruct (is_top ex); [exact I |].
  unfold gamma_value, gamma_repr. simpl.
  split; [exact Hx |]. split; [exact Ha |]. split; [| exact Hf].
  intros Hx0. unfold relative_of. destruct (excludes_zero ex) eqn:E; [| apply top_sound].
  apply div_sound; assumption.
Qed.

Lemma approx_sound : forall p x f, gamma_repr p x f -> gamma (approx p) f.
Proof.
  intros p x f [Hx [Ha _]]. unfold approx. replace f with (x + (f - x)) by ring.
  apply add_sound; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** Forward arithmetic.                                                       *)
(** ------------------------------------------------------------------------- *)

Definition add_v (v1 v2 : value) : value :=
  match v1, v2 with
  | VRepr a, VRepr b =>
      if fmt_eqb (format a) (format b) then
        let prop := add (absolute a) (absolute b) in
        let ab := if linear_exact (approx a) (neg (approx b)) then prop
                  else add prop (elementary_abs (format a) (add (approx a) (approx b))) in
        make (add (exact a) (exact b)) ab (format a)
      else VTop
  | _, _ => VTop
  end.

Definition sub_v (v1 v2 : value) : value :=
  match v1, v2 with
  | VRepr a, VRepr b =>
      if fmt_eqb (format a) (format b) then
        let prop := sub (absolute a) (absolute b) in
        let ab := if linear_exact (approx a) (approx b) then prop
                  else add prop (elementary_abs (format a) (sub (approx a) (approx b))) in
        make (sub (exact a) (exact b)) ab (format a)
      else VTop
  | _, _ => VTop
  end.

(** Power-of-two scaling is exact when the result magnitude stays normal. *)
Definition normal_range (fm : fmt) (ap : itv) : bool :=
  match abs_bounds ap with
  | Some (l, _) => qle (smallest_normal_q fm) l
  | None => false
  end.

Definition mul_v (v1 v2 : value) : value :=
  match v1, v2 with
  | VRepr a, VRepr b =>
      if fmt_eqb (format a) (format b) then
        let prop := add (add (mul (exact a) (absolute b)) (mul (exact b) (absolute a)))
                        (mul (absolute a) (absolute b)) in
        let ap := mul (approx a) (approx b) in
        let scaling := match pow2_of (approx a), pow2_of (approx b) with
                       | None, None => false | _, _ => normal_range (format a) ap end in
        let ab := if scaling then prop else add prop (elementary_abs (format a) ap) in
        make (mul (exact a) (exact b)) ab (format a)
      else VTop
  | _, _ => VTop
  end.

Definition div_v (v1 v2 : value) : value :=
  match v1, v2 with
  | VRepr a, VRepr b =>
      if fmt_eqb (format a) (format b) && excludes_zero (exact b) && excludes_zero (approx b) then
        let prop := div (sub (absolute a) (div (mul (exact a) (absolute b)) (exact b))) (approx b) in
        let ap := div (approx a) (approx b) in
        let scaling := match pow2_of (approx b) with
                       | None => false | Some _ => normal_range (format a) ap end in
        let ab := if scaling then prop else add prop (elementary_abs (format a) ap) in
        make (div (exact a) (exact b)) ab (format a)
      else VTop
  | _, _ => VTop
  end.

Definition neg_v (v : value) : value :=
  match v with
  | VRepr a => make (neg (exact a)) (neg (absolute a)) (format a)
  | _ => VTop
  end.

Definition sqrt_v (v : value) : value :=
  match v with
  | VRepr a =>
      match lo (exact a) with
      | Some l =>
          if qlt 0 l && nonneg (approx a) then
            let ex := sqrt_itv (exact a) in
            let ap := sqrt_itv (approx a) in
            let prop := div (absolute a) (add ap ex) in
            make ex (add prop (elementary_abs (format a) ap)) (format a)
          else VTop
      | None => VTop
      end
  | _ => VTop
  end.

(** ------------------------------------------------------------------------- *)
(** Soundness of the forward arithmetic.                                      *)
(** ------------------------------------------------------------------------- *)

Definition fmt_ok (fm : fmt) (v : value) : Prop :=
  match v with VRepr p => format p = fm | _ => True end.

Ltac open_repr H := destruct H as [?Hx [?Ha [?Hr ?Hf]]].

Theorem add_v_sound : forall fm v1 v2 x1 f1 x2 f2,
  fmt_ok fm v1 -> fmt_ok fm v2 -> is_float fm f1 -> is_float fm f2 ->
  gamma_value v1 x1 f1 -> gamma_value v2 x2 f2 ->
  gamma_value (add_v v1 v2) (x1 + x2) (rnd fm (f1 + f2)).
Proof.
  intros fm [| | a] [| | b] x1 f1 x2 f2 F1 F2 Hf1 Hf2 H1 H2; simpl; try exact I.
  simpl in F1, F2. subst fm.
  destruct (fmt_eqb (format a) (format b)) eqn:E; [| exact I].
  pose proof (approx_sound a x1 f1 H1) as A1. pose proof (approx_sound b x2 f2 H2) as A2.
  open_repr H1. open_repr H2.

  apply make_sound; [apply add_sound; assumption | | apply rnd_is_float].
  replace (rnd (format a) (f1 + f2) - (x1 + x2))
    with ((f1 - x1) + (f2 - x2) + (rnd (format a) (f1 + f2) - (f1 + f2))) by ring.
  destruct (linear_exact (approx a) (neg (approx b))) eqn:L.
  - replace (f1 + f2) with (f1 - (- f2)) by ring.
    rewrite (linear_exact_sound (format a) (approx a) (neg (approx b)) f1 (- f2)); try assumption.
    + rewrite Rminus_diag, Rplus_0_r. apply add_sound; assumption.
    + apply generic_format_opp. exact Hf2.
    + apply neg_sound. exact A2.
  - apply add_sound; [apply add_sound; assumption |].
    apply elementary_abs_sound. apply add_sound; assumption.
Qed.

Theorem sub_v_sound : forall fm v1 v2 x1 f1 x2 f2,
  fmt_ok fm v1 -> fmt_ok fm v2 -> is_float fm f1 -> is_float fm f2 ->
  gamma_value v1 x1 f1 -> gamma_value v2 x2 f2 ->
  gamma_value (sub_v v1 v2) (x1 - x2) (rnd fm (f1 - f2)).
Proof.
  intros fm [| | a] [| | b] x1 f1 x2 f2 F1 F2 Hf1 Hf2 H1 H2; simpl; try exact I.
  simpl in F1, F2. subst fm.
  destruct (fmt_eqb (format a) (format b)) eqn:E; [| exact I].
  pose proof (approx_sound a x1 f1 H1) as A1. pose proof (approx_sound b x2 f2 H2) as A2.
  open_repr H1. open_repr H2.
  apply make_sound; [apply sub_sound; assumption | | apply rnd_is_float].
  replace (rnd (format a) (f1 - f2) - (x1 - x2))
    with ((f1 - x1) - (f2 - x2) + (rnd (format a) (f1 - f2) - (f1 - f2))) by ring.
  destruct (linear_exact (approx a) (approx b)) eqn:L.
  - rewrite (linear_exact_sound (format a) (approx a) (approx b) f1 f2); try assumption.
    rewrite Rminus_diag, Rplus_0_r. apply sub_sound; assumption.
  - apply add_sound; [apply sub_sound; assumption |].
    apply elementary_abs_sound. apply sub_sound; assumption.
Qed.

Lemma normal_range_sound : forall fm ap z, normal_range fm ap = true -> gamma ap z ->
  Q2R (smallest_normal_q fm) <= Rabs z.
Proof.
  intros fm ap z N H. unfold normal_range in N.
  destruct (abs_bounds ap) as [[l u] |] eqn:E; [| discriminate].
  apply qle_spec in N. destruct (abs_bounds_sound ap z l u E H) as [_ [L _]]. lra.
Qed.

Lemma scaling_exact : forall fm f1 f2 k ap,
  is_float fm f1 -> (f2 = bpow radix2 k \/ f2 = - bpow radix2 k) ->
  gamma ap (f1 * f2) -> normal_range fm ap = true -> rnd fm (f1 * f2) = f1 * f2.
Proof.
  intros fm f1 f2 k ap Hf1 Hk Hap N. apply rnd_generic.
  pose proof (normal_range_sound fm ap _ N Hap) as Hn.
  destruct Hk as [Hk | Hk]; subst f2.
  - apply pow2_scaling_exact; [exact Hf1 | right; exact Hn].
  - replace (f1 * - bpow radix2 k) with (- (f1 * bpow radix2 k)) by ring.
    apply generic_format_opp. apply pow2_scaling_exact; [exact Hf1 | right].
    replace (f1 * - bpow radix2 k) with (- (f1 * bpow radix2 k)) in Hn by ring.
    rewrite Rabs_Ropp in Hn. exact Hn.
Qed.

Theorem mul_v_sound : forall fm v1 v2 x1 f1 x2 f2,
  fmt_ok fm v1 -> fmt_ok fm v2 -> is_float fm f1 -> is_float fm f2 ->
  gamma_value v1 x1 f1 -> gamma_value v2 x2 f2 ->
  gamma_value (mul_v v1 v2) (x1 * x2) (rnd fm (f1 * f2)).
Proof.
  intros fm [| | a] [| | b] x1 f1 x2 f2 F1 F2 Hf1 Hf2 H1 H2; simpl; try exact I.
  simpl in F1, F2. subst fm.
  destruct (fmt_eqb (format a) (format b)) eqn:E; [| exact I].
  pose proof (approx_sound a x1 f1 H1) as A1. pose proof (approx_sound b x2 f2 H2) as A2.
  open_repr H1. open_repr H2.
  assert (Ap : gamma (mul (approx a) (approx b)) (f1 * f2)) by (apply mul_sound; assumption).
  apply make_sound; [apply mul_sound; assumption | | apply rnd_is_float].
  replace (rnd (format a) (f1 * f2) - x1 * x2)
    with (x1 * (f2 - x2) + x2 * (f1 - x1) + (f1 - x1) * (f2 - x2) +
          (rnd (format a) (f1 * f2) - f1 * f2)) by ring.
  assert (P : gamma (add (add (mul (exact a) (absolute b)) (mul (exact b) (absolute a)))
                         (mul (absolute a) (absolute b)))
                    (x1 * (f2 - x2) + x2 * (f1 - x1) + (f1 - x1) * (f2 - x2))).
  { repeat apply add_sound; apply mul_sound; assumption. }
  destruct (match pow2_of (approx a), pow2_of (approx b) with
            | None, None => false | _, _ => normal_range (format a) (mul (approx a) (approx b)) end)
    eqn:S.
  - assert (Ex : rnd (format a) (f1 * f2) = f1 * f2).
    { destruct (pow2_of (approx a)) as [k |] eqn:Pa.
      - cbn in S. rewrite Rmult_comm.
        apply (scaling_exact (format a) f2 f1 k (mul (approx a) (approx b))).
        + exact Hf2.
        + apply (pow2_of_spec (approx a)); [exact Pa | exact A1].
        + rewrite Rmult_comm. exact Ap.
        + exact S.
      - destruct (pow2_of (approx b)) as [k |] eqn:Pb; [| discriminate S]. cbn in S.
        apply (scaling_exact (format a) f1 f2 k (mul (approx a) (approx b))).
        + exact Hf1.
        + apply (pow2_of_spec (approx b)); [exact Pb | exact A2].
        + exact Ap.
        + exact S. }
    rewrite Ex, Rminus_diag, Rplus_0_r. exact P.
  - apply add_sound; [exact P |]. apply elementary_abs_sound. exact Ap.
Qed.

Theorem div_v_sound : forall fm v1 v2 x1 f1 x2 f2,
  fmt_ok fm v1 -> fmt_ok fm v2 -> is_float fm f1 -> is_float fm f2 ->
  gamma_value v1 x1 f1 -> gamma_value v2 x2 f2 ->
  gamma_value (div_v v1 v2) (x1 / x2) (rnd fm (f1 / f2)).
Proof.
  intros fm [| | a] [| | b] x1 f1 x2 f2 F1 F2 Hf1 Hf2 H1 H2; simpl; try exact I.
  simpl in F1, F2. subst fm.
  destruct (fmt_eqb (format a) (format b) && excludes_zero (exact b) && excludes_zero (approx b))
    eqn:E; [| exact I].
  apply andb_true_iff in E. destruct E as [E Z2]. apply andb_true_iff in E. destruct E as [E Z1].
  pose proof (approx_sound a x1 f1 H1) as A1. pose proof (approx_sound b x2 f2 H2) as A2.
  open_repr H1. open_repr H2.
  pose proof (excludes_zero_sound _ _ Z1 Hx0) as X2.
  pose proof (excludes_zero_sound _ _ Z2 A2) as G2.
  assert (Ap : gamma (div (approx a) (approx b)) (f1 / f2)) by (apply div_sound; assumption).
  apply make_sound; [apply div_sound; assumption | | apply rnd_is_float].
  replace (rnd (format a) (f1 / f2) - x1 / x2)
    with (((f1 - x1) - x1 * (f2 - x2) / x2) / f2 + (rnd (format a) (f1 / f2) - f1 / f2))
    by (field; split; assumption).
  assert (P : gamma (div (sub (absolute a) (div (mul (exact a) (absolute b)) (exact b))) (approx b))
                    (((f1 - x1) - x1 * (f2 - x2) / x2) / f2)).
  { apply div_sound; [| exact A2]. apply sub_sound; [assumption |].
    apply div_sound; [apply mul_sound |]; assumption. }
  destruct (match pow2_of (approx b) with
            | None => false | Some _ => normal_range (format a) (div (approx a) (approx b)) end) eqn:S.
  - destruct (pow2_of (approx b)) as [k |] eqn:Pb; [| discriminate].
    assert (Ex : rnd (format a) (f1 / f2) = f1 / f2).
    { pose proof (bpow_gt_0 radix2 k) as Bk.
      destruct (pow2_of_spec (approx b) k f2 Pb A2) as [K | K].
      - assert (Eq : f1 / f2 = f1 * bpow radix2 (- k)) by (rewrite K, bpow_opp; field; lra).
        rewrite Eq.
        apply (scaling_exact (format a) f1 (bpow radix2 (- k)) (- k) (div (approx a) (approx b)));
          [exact Hf1 | left; reflexivity | rewrite <- Eq; exact Ap | exact S].
      - assert (Eq : f1 / f2 = f1 * - bpow radix2 (- k)) by (rewrite K, bpow_opp; field; lra).
        rewrite Eq.
        apply (scaling_exact (format a) f1 (- bpow radix2 (- k)) (- k) (div (approx a) (approx b)));
          [exact Hf1 | right; reflexivity | rewrite <- Eq; exact Ap | exact S]. }
    rewrite Ex, Rminus_diag, Rplus_0_r. exact P.
  - apply add_sound; [exact P |]. apply elementary_abs_sound. exact Ap.
Qed.

Theorem neg_v_sound : forall v x f, gamma_value v x f -> gamma_value (neg_v v) (- x) (- f).
Proof.
  intros [| | a] x f H; simpl; try exact I.
  open_repr H. apply make_sound.
  - apply neg_sound. exact Hx.
  - replace (- f - - x) with (- (f - x)) by ring. apply neg_sound. exact Ha.
  - apply generic_format_opp. exact Hf.
Qed.

Lemma sqrt_diff : forall x f, 0 < x -> 0 <= f ->
  sqrt f - sqrt x = (f - x) / (sqrt f + sqrt x).
Proof.
  intros x f Hx Hf. pose proof (sqrt_lt_R0 x Hx) as Sx. pose proof (sqrt_pos f) as Sf.
  apply (Rmult_eq_reg_r (sqrt f + sqrt x)); [| lra].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  replace ((sqrt f - sqrt x) * (sqrt f + sqrt x)) with (sqrt f * sqrt f - sqrt x * sqrt x) by ring.
  rewrite !sqrt_sqrt by lra. reflexivity.
Qed.

Theorem sqrt_v_sound : forall v x f, gamma_value v x f ->
  gamma_value (sqrt_v v) (sqrt x) (rnd (match v with VRepr a => format a | _ => F64 end) (sqrt f)).
Proof.
  intros [| | a] x f H; simpl; try exact I.
  destruct (lo (exact a)) as [l |] eqn:L; [| exact I].
  destruct (qlt 0 l && nonneg (approx a)) eqn:C; [| exact I].
  apply andb_true_iff in C. destruct C as [C1 C2].
  pose proof (approx_sound a x f H) as A. open_repr H.
  assert (Px : 0 < x).
  { destruct Hx as [Hl _]. rewrite L in Hl. simpl in Hl.
    apply qlt_spec in C1. rewrite RMicromega.Q2R_0 in C1. lra. }
  assert (Pf : 0 <= f).
  { unfold nonneg in C2. destruct (lo (approx a)) as [m |] eqn:M; [| discriminate].
    destruct A as [Am _]. rewrite M in Am. simpl in Am.
    apply qle_spec in C2. rewrite RMicromega.Q2R_0 in C2. lra. }
  assert (Sx : gamma (sqrt_itv (exact a)) (sqrt x)) by (apply sqrt_sound; [exact Hx | lra]).
  assert (Sf : gamma (sqrt_itv (approx a)) (sqrt f)) by (apply sqrt_sound; [exact A | exact Pf]).
  apply make_sound; [exact Sx | | apply rnd_is_float].
  replace (rnd (format a) (sqrt f) - sqrt x)
    with ((f - x) / (sqrt f + sqrt x) + (rnd (format a) (sqrt f) - sqrt f))
    by (rewrite <- sqrt_diff by assumption; ring).
  apply add_sound.
  - apply div_sound; [exact Ha | apply add_sound; assumption].
  - apply elementary_abs_sound. exact Sf.
Qed.
