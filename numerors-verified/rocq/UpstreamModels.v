From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool.
From Flocq Require Import Core.Core.
From IvalVerified Require IvalSpec.
From NumerorsVerified Require Import NumScalar FieldInterval ErrorModel NumerorsValue NumerorsTransfer.

(** * Faithful models of the upstream (34.0~beta and master 438c6df4)
    decisions refuted in NegativeWitnesses.

    Each model reads the same inputs as the upstream function and makes the
    same decision; only the parts each refutation needs are modelled.  The
    Zarith special values ([Q.inf] = 1/0, [Q.undef] = 0/0) are modelled with
    [zq] for [Rational.sqrt]. *)

Open Scope R_scope.

(** ------------------------------------------------------------------------- *)
(** IEEE754.ml [elementary] with [Rational.log2] (rational.ml, raises          *)
(** [Invalid_argument] on a non-positive argument): [None] is the crash.      *)
(** ------------------------------------------------------------------------- *)

Definition rlog2_upstream (q : Q) : option Z := if qle q 0 then None else Some (qlog2_floor q).

Definition elementary_upstream (f : fmt) (a : itv) : option itv :=
  match abs_bounds a with
  | None => Some top
  | Some (l, u) =>
      if qlt (max_float_q f) u then Some top
      else match rlog2_upstream u with
           | None => None
           | Some k =>
               let e := qmax (qmul (pow2q k) (ulp_one_q f)) 0 in
               Some (mk_itv (Some (qneg e)) (Some e))
           end
  end.

(** [is_power_of_two] (IEEE754.ml:280-283), applied to the real values. *)
Definition is_power_of_two_upstream (a : itv) : bool :=
  match lo a, hi a with
  | Some x, Some y =>
      qeq x y && (qeq x 0 || qeq (pow2q (qlog2_floor (qabs x))) (qabs x))
  | _, _ => false
  end.

(** [( * )] skips the elementary error when either real operand is a power
    of two (IEEE754.ml:444-450); [( / )] when the real divisor is. *)
Definition mul_exact_upstream (exact_l exact_r : itv) : bool :=
  is_power_of_two_upstream exact_l || is_power_of_two_upstream exact_r.

(** ------------------------------------------------------------------------- *)
(** [backward_binop] (IEEE754.ml:651-671): reduction of the real values.      *)
(** ------------------------------------------------------------------------- *)

(** [l > r] (or [l >= r]) is false: reduce [l.exact <= r.exact]. *)
Definition backward_gt_false_upstream (a b : repr) : option (itv * itv) :=
  match backward_le (exact a) (exact b), backward_ge (exact b) (exact a) with
  | Some l, Some r => Some (l, r)
  | _, _ => None
  end.

(** [l != r] is false: narrow the whole representations. *)
Definition backward_ne_false_upstream (a b : repr) : option itv :=
  match narrow (exact a) (exact b), narrow (absolute a) (absolute b) with
  | Some e, Some _ => Some e
  | _, _ => None
  end.

(** ------------------------------------------------------------------------- *)
(** [Reduce_Cast] (domain.ml:127-140) and [of_scalars] (value.ml:19-26).      *)
(** ------------------------------------------------------------------------- *)

Definition int_cast_upstream (fm : fmt) (iv : IvalSpec.itv) : value :=
  VRepr (mk_repr (mk_itv (qopt (IvalSpec.min iv)) (qopt (IvalSpec.max iv))) zero zero fm).

(** [Frama_C_double_interval] (value.ml:41-42): join of the arguments, with
    the errors set to zero. *)
Definition double_interval_upstream (a b : repr) : value :=
  VRepr (mk_repr (join (exact a) (exact b)) zero zero F64).

(** ------------------------------------------------------------------------- *)
(** [Rational.represents] (rational.ml): [Q.to_float] (binary64) first.       *)
(** ------------------------------------------------------------------------- *)

Definition represents_upstream (fm : fmt) (q : R) : R :=
  match fm with F32 => rnd F32 (rnd F64 q) | F64 => rnd F64 q end.

(** The binary64 to binary32 cast of a singleton (IEEE754.ml:637-640) calls
    [represents ~exact:(exact.lower) ~in_format:Single]: its absolute error
    depends on the real value only. *)
Definition cast_singleton_upstream_abs (exact_value : R) : R :=
  represents_upstream F32 exact_value - exact_value.

(** ------------------------------------------------------------------------- *)
(** [sqrt] absolute propagation when the absolute error is not deduced from  *)
(** the relative one (IEEE754.ml:349-351), on exact real arithmetic.          *)
(** ------------------------------------------------------------------------- *)

Definition sqrt_prop_upstream (x a : R) : R := x * (sqrt (1 + a / x) - 1).

(** ------------------------------------------------------------------------- *)
(** [Rational.sqrt] (rational.ml) on Zarith rationals with [den = 0].        *)
(** ------------------------------------------------------------------------- *)

Record zq : Type := mk_zq { znum : Z; zden : Z }.

Definition zq_undef (q : zq) : bool := Z.eqb (znum q) 0 && Z.eqb (zden q) 0.

(** [Q.make n d] with [d = 0]: [inf], [minus_inf] or [undef] by the sign. *)
Definition zq_make (n d : Z) : zq := if Z.eqb d 0 then mk_zq (Z.sgn n) 0 else mk_zq n d.

(** [Q.sub]: undefined as soon as an argument is; [inf - inf] undefined. *)
Definition zq_sub (a b : zq) : zq :=
  if zq_undef a || zq_undef b then mk_zq 0 0
  else if Z.eqb (zden a) 0 && Z.eqb (zden b) 0 then
    (if Z.eqb (znum a) (znum b) then mk_zq 0 0 else a)
  else if Z.eqb (zden a) 0 then a
  else if Z.eqb (zden b) 0 then mk_zq (- znum b) 0
  else mk_zq (znum a * zden b - znum b * zden a) (zden a * zden b).

(** [Q.leq]: false on an undefined argument (Zarith semantics, checked
    in the container: [Q.leq undef 1 = false]). *)
Definition zq_leq (a b : zq) : bool :=
  if zq_undef a || zq_undef b then false
  else if Z.eqb (zden a) 0 then Z.ltb (znum a) 0 || (Z.eqb (zden b) 0 && Z.ltb 0 (znum b))
  else if Z.eqb (zden b) 0 then Z.ltb 0 (znum b)
  else Z.leb (znum a * zden b) (znum b * zden a).

(** [acceptable_delta = 1 / 10^32]. *)
Definition acceptable_delta : zq := mk_zq 1 (10 ^ 32).

(** [approx_starting_at_scaling], with [fuel] bounding the iterations
    ([None] = no answer within [fuel] iterations). *)
Fixpoint rsqrt_upstream (fuel : nat) (num den scaling : Z) : option (zq * zq) :=
  match fuel with
  | O => None
  | S k =>
      let lower := Z.sqrt (num * den * scaling * scaling) in
      let upper := lower + 1 in
      let denominator := den * scaling in
      let l := zq_make lower denominator in
      let u := zq_make upper denominator in
      if zq_leq (zq_sub u l) acceptable_delta then Some (l, u)
      else rsqrt_upstream k num den (scaling * scaling)
  end%Z.

(** ------------------------------------------------------------------------- *)
(** Helpers: a value with an odd mantissa below the canonical exponent is not *)
(** a float.                                                                  *)
(** ------------------------------------------------------------------------- *)

Lemma not_float_odd : forall f k e c x,
  Z.odd k = true -> (e < c)%Z ->
  cexp radix2 (fexp f) x = c -> x = IZR k * bpow radix2 e -> ~ is_float f x.
Proof.
  intros f k e c x Hk Hec Hc Hx Hf.
  pose proof (scaled_mantissa_generic radix2 (fexp f) x Hf) as Hs.
  unfold scaled_mantissa in Hs. rewrite Hc, Hx in Hs.
  set (n := Ztrunc _) in Hs.
  assert (Hk' : IZR k = IZR n * bpow radix2 (c - e)).
  { rewrite <- Hs. rewrite !Rmult_assoc, <- !bpow_plus.
    replace (e + (- c + (c - e)))%Z with 0%Z by lia. simpl. ring. }
  destruct (c - e)%Z as [| p | p] eqn:Hd; [lia | | lia].
  rewrite <- (IZR_Zpower radix2 (Zpos p)) in Hk' by lia.
  rewrite <- mult_IZR in Hk'. apply eq_IZR in Hk'.
  change (Zpower radix2 (Zpos p)) with (Z.pow 2 (Zpos p)) in Hk'.
  rewrite Hk', Z.odd_mul, Z.odd_pow in Hk by lia.
  rewrite andb_false_r in Hk. discriminate.
Qed.

Lemma rnd_moves_non_float : forall f x, ~ is_float f x -> rnd f x <> x.
Proof. intros f x H E. apply H. rewrite <- E. apply rnd_is_float. Qed.

Lemma mag_of_bounds : forall x e,
  bpow radix2 (e - 1) <= x < bpow radix2 e -> mag radix2 x = e :> Z.
Proof. intros x e H. apply mag_unique_pos. exact H. Qed.

Lemma bpow_as_scaled : forall k e, (0 <= k)%Z ->
  bpow radix2 (k + e) = IZR (Zpower radix2 k) * bpow radix2 e.
Proof. intros k e H. rewrite bpow_plus, IZR_Zpower by exact H. reflexivity. Qed.

Lemma scaled_le : forall a b e, (a <= b)%Z -> IZR a * bpow radix2 e <= IZR b * bpow radix2 e.
Proof. intros a b e H. apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; exact H]. Qed.

Lemma scaled_lt : forall a b e, (a < b)%Z -> IZR a * bpow radix2 e < IZR b * bpow radix2 e.
Proof. intros a b e H. apply Rmult_lt_compat_r; [apply bpow_gt_0 | apply IZR_lt; exact H]. Qed.

Lemma float_of_scaled : forall f m e, (Z.abs m < Zpower radix2 (prec_of f))%Z -> (emin_of f <= e)%Z ->
  is_float f (IZR m * bpow radix2 e).
Proof.
  intros f m e Hm He. unfold is_float, fexp. apply generic_format_FLT.
  exists (Float radix2 m e); [reflexivity | exact Hm | exact He].
Qed.
