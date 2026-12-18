From Stdlib Require Import ZArith Lia List Bool.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast FvalExt FvalBits.

Open Scope Z_scope.

(** Unified extraction API matching the 54-operation [FVAL_CORE] OCaml
    signature over all 4 Frama-C float precisions:
    [fprec = Single | Double | Long_Double | Real] (defined in [FvalFloat]). *)

Definition default_prec : Z := prec_of Double.
Definition default_emax : Z := emax_of Double.

(** ========================================================================= *)
(** Lattice & predicate operations (22 operations)                            *)
(** ========================================================================= *)

Definition nan : fval default_prec default_emax :=
  FvalSpec.nan default_prec default_emax.

Definition pos_infinity (p : fprec) : fval (prec_of p) (emax_of p) :=
  FvalSpec.pos_infinity (prec_of p) (emax_of p).

Definition neg_infinity (p : fprec) : fval (prec_of p) (emax_of p) :=
  FvalSpec.neg_infinity (prec_of p) (emax_of p).

Definition singleton (p : fprec) (x : flt (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalSpec.singleton (prec_of p) (emax_of p) x.

Definition inject (p : fprec) (has_nan : bool)
  (lo hi : flt (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  FvalSpec.inject (prec_of p) (emax_of p) has_nan lo hi.

Definition top (p : fprec) : fval (prec_of p) (emax_of p) :=
  FvalSpec.top (prec_of p) (emax_of p).

Definition top_finite (p : fprec) : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalSpec.top_finite (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p)
  else
    FItv (flt_neg_inf (prec_of p) (emax_of p)) (flt_pos_inf (prec_of p) (emax_of p)) false.

Definition is_included (v1 v2 : fval default_prec default_emax) : bool :=
  FvalLattice.is_included default_prec default_emax v1 v2.

Definition join (v1 v2 : fval default_prec default_emax)
  : fval default_prec default_emax :=
  FvalLattice.join default_prec default_emax v1 v2.

Definition narrow (v1 v2 : fval default_prec default_emax)
  : or_bottom (fval default_prec default_emax) :=
  FvalLattice.narrow default_prec default_emax v1 v2.

Definition widen (p : fprec) (hints : list (flt (prec_of p) (emax_of p)))
  (v1 v2 : fval (prec_of p) (emax_of p)) : fval (prec_of p) (emax_of p) :=
  FvalLattice.widen (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) hints v1 v2.

Definition is_finite (v : fval default_prec default_emax) : truth :=
  FvalSpec.is_finite default_prec default_emax v.

Definition is_infinite (v : fval default_prec default_emax) : truth :=
  FvalSpec.is_infinite default_prec default_emax v.

Definition is_not_nan (v : fval default_prec default_emax) : truth :=
  FvalSpec.is_not_nan default_prec default_emax v.

Definition is_negative (v : fval default_prec default_emax) : truth :=
  FvalSpec.is_negative default_prec default_emax v.

Definition contains_a_zero (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_a_zero default_prec default_emax v.

Definition contains_pos_zero (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_pos_zero default_prec default_emax v.

Definition contains_neg_zero (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_neg_zero default_prec default_emax v.

Definition contains_non_zero (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_non_zero default_prec default_emax v.

Definition contains_pos_infinity (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_pos_infinity default_prec default_emax v.

Definition contains_neg_infinity (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_neg_infinity default_prec default_emax v.

Definition contains_nan (v : fval default_prec default_emax) : bool :=
  FvalSpec.contains_nan default_prec default_emax v.

(** ========================================================================= *)
(** Forward arithmetic & unary operations (11 operations)                     *)
(** ========================================================================= *)

Definition neg (v : fval default_prec default_emax)
  : fval default_prec default_emax :=
  FvalArith.neg default_prec default_emax v.

Definition abs (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.abs (prec_of p) (emax_of p) v.

Definition add (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalArith.add (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2
  else
    FvalArith.add_outward (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition sub (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalArith.sub (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2
  else
    FvalArith.sub_outward (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition mul (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalArith.mul (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2
  else
    FvalArith.mul_outward (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition div (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalArith.div (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2
  else
    FvalArith.div_outward (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition sqrt (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalArith.sqrt (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v
  else
    FvalArith.sqrt_outward (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition floor (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.floor (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition ceil (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.ceil (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition trunc (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.trunc (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition round (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.round (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

(** ========================================================================= *)
(** Comparison & backward operations (8 operations)                           *)
(** ========================================================================= *)

Definition forward_comp (op : relation)
  (v1 v2 : fval default_prec default_emax) : truth :=
  FvalBackward.forward_comp default_prec default_emax op v1 v2.

Definition backward_comp_left_true (op : relation) (p : fprec)
  (v1 v2 : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalBackward.backward_comp_left_true
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) op v1 v2
  else
    FvalBackward.backward_comp_left_true_inexact (prec_of p) (emax_of p) op v1 v2.

Definition backward_comp_left_false (op : relation) (p : fprec)
  (v1 v2 : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalBackward.backward_comp_left_false
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) op v1 v2
  else
    FvalBackward.backward_comp_left_false_inexact (prec_of p) (emax_of p) op v1 v2.

Definition backward_is_finite (p : fprec) (positive : bool)
  (v : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalBackward.backward_is_finite
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) positive v
  else
    FvalBackward.backward_is_finite_inexact (prec_of p) (emax_of p) positive v.

Definition backward_is_infinite (p : fprec) (positive : bool)
  (v : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalBackward.backward_is_infinite
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) positive v
  else
    FvalBackward.backward_is_infinite_inexact (prec_of p) (emax_of p) positive v.

Definition backward_is_nan (positive : bool)
  (v : fval default_prec default_emax)
  : or_bottom (fval default_prec default_emax) :=
  @FvalBackward.backward_is_nan default_prec default_emax positive v.

Definition backward_add (p : fprec)
  (left right result : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p) * fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalBackward.backward_add
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) left right result
  else
    FvalBackward.backward_add_inexact
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) left right result.

Definition backward_sub (p : fprec)
  (left right result : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p) * fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalBackward.backward_sub
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) left right result
  else
    FvalBackward.backward_sub_inexact
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) left right result.

(** ========================================================================= *)
(** Cast operations (4 operations)                                            *)
(** ========================================================================= *)

Definition forward_cast (src dst : fprec)
  (v : fval (prec_of src) (emax_of src))
  : fval (prec_of dst) (emax_of dst) :=
  match src as s, dst as d
    return fval (prec_of s) (emax_of s) -> fval (prec_of d) (emax_of d)
  with
  | Single, Single => @forward_cast_id 24 128
  | Single, Double | Single, Long_Double | Single, Real => forward_cast_s2d
  | Double, Single | Long_Double, Single | Real, Single => forward_cast_d2s
  | Double, Double | Double, Long_Double | Double, Real
  | Long_Double, Double | Long_Double, Long_Double | Long_Double, Real
  | Real, Double | Real, Long_Double | Real, Real => @forward_cast_id 53 1024
  end v.

Definition backward_cast (src dst : fprec)
  (v : fval (prec_of dst) (emax_of dst))
  : or_bottom (fval (prec_of src) (emax_of src)) :=
  match src as s, dst as d
    return fval (prec_of d) (emax_of d) -> or_bottom (fval (prec_of s) (emax_of s))
  with
  | Single, Single => @backward_cast_id 24 128
  | Single, Double | Single, Long_Double | Single, Real => backward_cast_s2d
  | Double, Single => backward_cast_d2s
  | Long_Double, Single | Real, Single => backward_cast_inexact_s
  | Long_Double, Double | Real, Double => backward_cast_inexact_d
  | Double, Double | Double, Long_Double | Double, Real
  | Long_Double, Long_Double | Long_Double, Real
  | Real, Long_Double | Real, Real => @backward_cast_id 53 1024
  end v.

Definition cast_int_to_float (p : fprec) (lo_opt hi_opt : option Z)
  : fval (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalCast.cast_int_to_float
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) lo_opt hi_opt
  else
    FvalCast.cast_int_to_float_outward
      (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) lo_opt hi_opt.

Definition cast_float_to_int (p : fprec) (signed : bool) (size : Z)
  (v : fval (prec_of p) (emax_of p)) : or_bottom (Z * Z) :=
  FvalCast.cast_float_to_int (prec_of p) (emax_of p) signed size v.

(** ========================================================================= *)
(** Top-level dispatch soundness theorems for forward_cast and backward_cast  *)
(** ========================================================================= *)

Definition flt_cast_prec (src dst : fprec)
  (x : flt (prec_of src) (emax_of src)) : flt (prec_of dst) (emax_of dst) :=
  match src as s, dst as d
    return flt (prec_of s) (emax_of s) -> flt (prec_of d) (emax_of d)
  with
  | Single, Single => fun y => y
  | Single, Double | Single, Long_Double | Single, Real =>
      flt_conv 24 128 53 1024
        (FvalFloat.prec_of_gt_1 FvalFloat.Double) (FvalFloat.prec_of_lt_emax FvalFloat.Double) mode_NE
  | Double, Single | Long_Double, Single | Real, Single =>
      flt_conv 53 1024 24 128
        (FvalFloat.prec_of_gt_1 FvalFloat.Single) (FvalFloat.prec_of_lt_emax FvalFloat.Single) mode_NE
  | Double, Double | Double, Long_Double | Double, Real
  | Long_Double, Double | Long_Double, Long_Double | Long_Double, Real
  | Real, Double | Real, Long_Double | Real, Real => fun y => y
  end x.

Theorem forward_cast_wf : forall src dst v,
  wf v -> wf (forward_cast src dst v).
Proof.
  intros [] [] v Hwf; simpl;
    try exact (forward_cast_id_wf _ _ v Hwf);
    try exact (forward_cast_s2d_wf v Hwf);
    exact (forward_cast_d2s_wf v Hwf).
Qed.

Theorem forward_cast_sound : forall src dst v x,
  gamma v x -> gamma (forward_cast src dst v) (flt_cast_prec src dst x).
Proof.
  intros [] [] v x Hx; simpl;
    try exact (forward_cast_id_sound _ _ v x Hx);
    try exact (forward_cast_s2d_sound v x Hx);
    exact (forward_cast_d2s_sound v x Hx).
Qed.

Theorem backward_cast_wf : forall src dst v v',
  wf v -> backward_cast src dst v = Value v' -> wf v'.
Proof.
  intros [] [] v v' Hwf Heq; simpl in Heq;
    try exact (backward_cast_id_wf _ _ v v' Hwf Heq);
    try exact (backward_cast_s2d_wf v v' Hwf Heq);
    try exact (backward_cast_d2s_wf v v' Hwf Heq);
    try exact (backward_cast_inexact_s_wf v v' Hwf Heq);
    exact (backward_cast_inexact_d_wf v v' Hwf Heq).
Qed.

Theorem backward_cast_sound : forall src dst v x,
  wf v -> gamma v (flt_cast_prec src dst x) ->
  exists v', backward_cast src dst v = Value v' /\ gamma v' x.
Proof.
  intros [] [] v x Hwf Hx; simpl in *;
    try exact (backward_cast_id_sound _ _ v x Hx);
    try exact (backward_cast_s2d_sound v x Hwf Hx);
    try exact (backward_cast_d2s_sound v x Hwf Hx);
    try exact (backward_cast_inexact_s_sound v x Hwf Hx);
    exact (backward_cast_inexact_d_sound v x Hwf Hx).
Qed.

(** ========================================================================= *)
(** Wave 1 Track 2 closure operations (9 additional operations -> 54 total)   *)
(** ========================================================================= *)

Definition is_singleton (v : fval default_prec default_emax) : bool :=
  FvalExt.is_singleton default_prec default_emax v.

Definition has_greater_min_bound
  (v1 v2 : fval default_prec default_emax) : comparison :=
  FvalExt.has_greater_min_bound default_prec default_emax v1 v2.

Definition has_smaller_max_bound
  (v1 v2 : fval default_prec default_emax) : comparison :=
  FvalExt.has_smaller_max_bound default_prec default_emax v1 v2.

Definition next_float_frama (p : fprec)
  (x : flt (prec_of p) (emax_of p)) : flt (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalExt.flt_next_frama (prec_of p) (emax_of p)
      (prec_of_gt_1 p) (prec_of_lt_emax p) x
  else x.

Definition prev_float_frama (p : fprec)
  (x : flt (prec_of p) (emax_of p)) : flt (prec_of p) (emax_of p) :=
  if is_exact_prec p then
    FvalExt.flt_prev_frama (prec_of p) (emax_of p)
      (prec_of_gt_1 p) (prec_of_lt_emax p) x
  else x.

Definition widen_hints (p : fprec)
  (hints : list (flt (prec_of Double) (emax_of Double)))
  (v1 v2 : fval (prec_of p) (emax_of p)) : fval (prec_of p) (emax_of p) :=
  match p as q
    return fval (prec_of q) (emax_of q) -> fval (prec_of q) (emax_of q) ->
           fval (prec_of q) (emax_of q)
  with
  | Single => FvalExt.widen_hints_single hints
  | Double | Long_Double | Real =>
      FvalLattice.widen 53 1024 (prec_of_gt_1 Double) (prec_of_lt_emax Double) hints
  end v1 v2.

Definition subdivide (p : fprec) (v : fval (prec_of p) (emax_of p))
  : option (fval (prec_of p) (emax_of p) * fval (prec_of p) (emax_of p)) :=
  if is_exact_prec p then
    FvalExt.fval_subdivide (prec_of p) (emax_of p)
      (prec_of_gt_1 p) (prec_of_lt_emax p) v
  else None.

Definition bits_of_float32_list
  (v : fval (prec_of Single) (emax_of Single)) : list (Z * Z) :=
  FvalBits.bits_of_float32_list v.

Definition bits_of_float64_list
  (v : fval (prec_of Double) (emax_of Double)) : list (Z * Z) :=
  FvalBits.bits_of_float64_list v.

(** ========================================================================= *)
(** Direct specification theorems for exported FvalApi wrappers               *)
(** ========================================================================= *)

Theorem api_top_finite_wf : forall p, wf (top_finite p).
Proof.
  intros []; unfold top_finite, is_exact_prec.
  - apply FvalSpec.top_finite_wf.
  - apply FvalSpec.top_finite_wf.
  - apply flt_neg_inf_le; [apply prec_of_gt_1 | apply prec_of_lt_emax | reflexivity].
  - apply flt_neg_inf_le; [apply prec_of_gt_1 | apply prec_of_lt_emax | reflexivity].
Qed.

Theorem api_top_finite_sound : forall p x,
  flt_is_finite (prec_of p) (emax_of p) x = true ->
  gamma (top_finite p) x.
Proof.
  intros [] x Hfin; unfold top_finite, is_exact_prec.
  - apply FvalSpec.top_finite_sound. exact Hfin.
  - apply FvalSpec.top_finite_sound. exact Hfin.
  - pose proof (proj1 (flt_is_finite_spec _ _ x) Hfin) as [Hnx _].
    unfold gamma. rewrite Hnx.
    split; [apply flt_neg_inf_le | apply flt_le_pos_inf];
      try apply prec_of_gt_1; try apply prec_of_lt_emax; exact Hnx.
  - pose proof (proj1 (flt_is_finite_spec _ _ x) Hfin) as [Hnx _].
    unfold gamma. rewrite Hnx.
    split; [apply flt_neg_inf_le | apply flt_le_pos_inf];
      try apply prec_of_gt_1; try apply prec_of_lt_emax; exact Hnx.
Qed.

Theorem api_inject_bottom_spec : forall p has_nan
  (lo hi : flt (prec_of p) (emax_of p)),
  inject p has_nan lo hi = Bottom <->
  (flt_is_nan (prec_of p) (emax_of p) lo = true \/
   flt_is_nan (prec_of p) (emax_of p) hi = true \/
   flt_lt hi lo).
Proof.
  intros p has_nan lo hi. unfold inject.
  exact (FvalSpec.inject_bottom_spec (prec_of p) (emax_of p) has_nan lo hi
           (prec_of_gt_1 p) (prec_of_lt_emax p)).
Qed.

Theorem api_inject_sound : forall p has_nan
  (lo hi : flt (prec_of p) (emax_of p)) v x,
  inject p has_nan lo hi = Value v ->
  (gamma v x <->
   ((flt_is_nan (prec_of p) (emax_of p) x = true /\ has_nan = true) \/
    (flt_is_nan (prec_of p) (emax_of p) x = false /\ flt_le lo x /\ flt_le x hi))).
Proof.
  intros p has_nan lo hi v x Hv. unfold inject in Hv.
  exact (FvalSpec.inject_sound (prec_of p) (emax_of p) has_nan lo hi v x
           (prec_of_gt_1 p) (prec_of_lt_emax p) Hv).
Qed.

Theorem api_is_included_iff : forall v1 v2,
  wf v1 -> wf v2 ->
  (is_included v1 v2 = true <-> forall x, gamma v1 x -> gamma v2 x).
Proof.
  intros v1 v2 H1 H2. unfold is_included. split.
  - exact (FvalLattice.is_included_sound default_prec default_emax v1 v2
             (prec_of_gt_1 Double) (prec_of_lt_emax Double) H1 H2).
  - exact (FvalLattice.is_included_complete default_prec default_emax v1 v2
             (prec_of_gt_1 Double) (prec_of_lt_emax Double) H1 H2).
Qed.

Theorem api_join_sound : forall v1 v2 x,
  wf v1 -> wf v2 ->
  (gamma v1 x \/ gamma v2 x) ->
  gamma (join v1 v2) x.
Proof.
  intros v1 v2 x H1 H2 Hx. unfold join.
  exact (FvalLattice.join_sound default_prec default_emax v1 v2
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) H1 H2 x Hx).
Qed.

Theorem api_narrow_sound : forall v1 v2 x,
  wf v1 -> wf v2 ->
  gamma v1 x -> gamma v2 x ->
  exists v, narrow v1 v2 = Value v /\ gamma v x.
Proof.
  intros v1 v2 x H1 H2 Hx1 Hx2. unfold narrow.
  exact (FvalLattice.narrow_sound default_prec default_emax v1 v2
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) H1 H2 x Hx1 Hx2).
Qed.

Theorem api_contains_a_zero_sound : forall v,
  wf v ->
  (contains_a_zero v = true <->
   (gamma v (flt_neg_zero default_prec default_emax) \/
    gamma v (flt_pos_zero default_prec default_emax))).
Proof.
  intros v Hwf. unfold contains_a_zero.
  exact (FvalSpec.contains_a_zero_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_contains_pos_zero_sound : forall v,
  wf v ->
  (contains_pos_zero v = true <->
   gamma v (flt_pos_zero default_prec default_emax)).
Proof.
  intros v Hwf. unfold contains_pos_zero.
  exact (FvalSpec.contains_pos_zero_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_contains_neg_zero_sound : forall v,
  wf v ->
  (contains_neg_zero v = true <->
   gamma v (flt_neg_zero default_prec default_emax)).
Proof.
  intros v Hwf. unfold contains_neg_zero.
  exact (FvalSpec.contains_neg_zero_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_contains_non_zero_sound : forall v,
  wf v ->
  (contains_non_zero v = true <->
   (exists x, gamma v x /\
     x <> flt_neg_zero default_prec default_emax /\
     x <> flt_pos_zero default_prec default_emax)).
Proof.
  intros v Hwf. unfold contains_non_zero.
  exact (FvalSpec.contains_non_zero_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_contains_pos_infinity_sound : forall v,
  wf v ->
  (contains_pos_infinity v = true <->
   gamma v (flt_pos_inf default_prec default_emax)).
Proof.
  intros v Hwf. unfold contains_pos_infinity.
  exact (FvalSpec.contains_pos_infinity_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_contains_neg_infinity_sound : forall v,
  wf v ->
  (contains_neg_infinity v = true <->
   gamma v (flt_neg_inf default_prec default_emax)).
Proof.
  intros v Hwf. unfold contains_neg_infinity.
  exact (FvalSpec.contains_neg_infinity_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_contains_nan_sound : forall v,
  contains_nan v = true <->
  gamma v (flt_nan default_prec default_emax).
Proof.
  intros v. unfold contains_nan.
  exact (FvalSpec.contains_nan_sound default_prec default_emax v).
Qed.

Theorem api_add_sound : forall p v1 v2 x y,
  wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y ->
  gamma (add p v1 v2)
    (flt_add (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x y).
Proof.
  intros [] v1 v2 x y H1 H2 Hx Hy; unfold add, is_exact_prec;
    [apply FvalArith.add_sound | apply FvalArith.add_sound
    | apply FvalArith.add_outward_sound | apply FvalArith.add_outward_sound];
    assumption.
Qed.

Theorem api_sub_sound : forall p v1 v2 x y,
  wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y ->
  gamma (sub p v1 v2)
    (flt_sub (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x y).
Proof.
  intros [] v1 v2 x y H1 H2 Hx Hy; unfold sub, is_exact_prec;
    [apply FvalArith.sub_sound | apply FvalArith.sub_sound
    | apply FvalArith.sub_outward_sound | apply FvalArith.sub_outward_sound];
    assumption.
Qed.

Theorem api_mul_sound : forall p v1 v2 x y,
  wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y ->
  gamma (mul p v1 v2)
    (flt_mul (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x y).
Proof.
  intros [] v1 v2 x y H1 H2 Hx Hy; unfold mul, is_exact_prec;
    [apply FvalArith.mul_sound | apply FvalArith.mul_sound
    | apply FvalArith.mul_outward_sound | apply FvalArith.mul_outward_sound];
    assumption.
Qed.

Theorem api_div_sound : forall p v1 v2 x y,
  wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y ->
  gamma (div p v1 v2)
    (flt_div (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x y).
Proof.
  intros [] v1 v2 x y H1 H2 Hx Hy; unfold div, is_exact_prec;
    [apply FvalArith.div_sound | apply FvalArith.div_sound
    | apply FvalArith.div_outward_sound | apply FvalArith.div_outward_sound];
    assumption.
Qed.

Theorem api_sqrt_sound : forall p v x,
  wf v -> gamma v x ->
  gamma (sqrt p v)
    (flt_sqrt (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x).
Proof.
  intros [] v x Hwf Hx; unfold sqrt, is_exact_prec;
    [apply FvalArith.sqrt_sound | apply FvalArith.sqrt_sound
    | apply FvalArith.sqrt_outward_sound | apply FvalArith.sqrt_outward_sound];
    assumption.
Qed.

Theorem api_floor_sound : forall p v x,
  wf v -> gamma v x ->
  gamma (floor p v)
    (flt_floor (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) x).
Proof.
  intros p v x Hwf Hx. unfold floor.
  exact (FvalArith.floor_sound (prec_of p) (emax_of p)
           (prec_of_gt_1 p) (prec_of_lt_emax p) v Hwf x Hx).
Qed.

Theorem api_ceil_sound : forall p v x,
  wf v -> gamma v x ->
  gamma (ceil p v)
    (flt_ceil (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) x).
Proof.
  intros p v x Hwf Hx. unfold ceil.
  exact (FvalArith.ceil_sound (prec_of p) (emax_of p)
           (prec_of_gt_1 p) (prec_of_lt_emax p) v Hwf x Hx).
Qed.

Theorem api_trunc_sound : forall p v x,
  wf v -> gamma v x ->
  gamma (trunc p v)
    (flt_trunc (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) x).
Proof.
  intros p v x Hwf Hx. unfold trunc.
  exact (FvalArith.trunc_sound (prec_of p) (emax_of p)
           (prec_of_gt_1 p) (prec_of_lt_emax p) v Hwf x Hx).
Qed.

Theorem api_round_sound : forall p v x,
  wf v -> gamma v x ->
  gamma (round p v)
    (flt_round (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) x).
Proof.
  intros p v x Hwf Hx. unfold round.
  exact (FvalArith.round_sound (prec_of p) (emax_of p)
           (prec_of_gt_1 p) (prec_of_lt_emax p) v Hwf x Hx).
Qed.

Theorem api_backward_comp_left_true_sound : forall op p v1 v2 x y,
  wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y ->
  flt_rel_eval (prec_of p) (emax_of p) op x y = true ->
  exists v', backward_comp_left_true op p v1 v2 = Value v' /\ gamma v' x.
Proof.
  intros op [] v1 v2 x y H1 H2 Hx Hy Hr; unfold backward_comp_left_true, is_exact_prec;
    [eapply FvalBackward.backward_comp_left_true_sound | eapply FvalBackward.backward_comp_left_true_sound
    | eapply FvalBackward.backward_comp_left_true_inexact_sound | eapply FvalBackward.backward_comp_left_true_inexact_sound];
    try apply prec_of_gt_1; try apply prec_of_lt_emax; eassumption.
Qed.

Theorem api_backward_comp_left_false_sound : forall op p v1 v2 x y,
  wf v1 -> wf v2 -> gamma v1 x -> gamma v2 y ->
  flt_rel_eval (prec_of p) (emax_of p) op x y = false ->
  exists v', backward_comp_left_false op p v1 v2 = Value v' /\ gamma v' x.
Proof.
  intros op [] v1 v2 x y H1 H2 Hx Hy Hr; unfold backward_comp_left_false, is_exact_prec;
    [eapply FvalBackward.backward_comp_left_false_sound | eapply FvalBackward.backward_comp_left_false_sound
    | eapply FvalBackward.backward_comp_left_false_inexact_sound | eapply FvalBackward.backward_comp_left_false_inexact_sound];
    try apply prec_of_gt_1; try apply prec_of_lt_emax; eassumption.
Qed.

Theorem api_backward_is_finite_sound : forall p positive v x,
  wf v -> gamma v x ->
  flt_is_finite (prec_of p) (emax_of p) x = positive ->
  exists v', backward_is_finite p positive v = Value v' /\ gamma v' x.
Proof.
  intros [] positive v x Hwf Hx Hfin; unfold backward_is_finite, is_exact_prec;
    [apply FvalBackward.backward_is_finite_sound | apply FvalBackward.backward_is_finite_sound
    | apply FvalBackward.backward_is_finite_inexact_sound | apply FvalBackward.backward_is_finite_inexact_sound];
    try apply prec_of_gt_1; try apply prec_of_lt_emax; assumption.
Qed.

Theorem api_backward_is_infinite_sound : forall p positive v x,
  wf v -> gamma v x ->
  flt_is_inf (prec_of p) (emax_of p) x = positive ->
  exists v', backward_is_infinite p positive v = Value v' /\ gamma v' x.
Proof.
  intros [] positive v x Hwf Hx Hinf; unfold backward_is_infinite, is_exact_prec;
    [apply FvalBackward.backward_is_infinite_sound | apply FvalBackward.backward_is_infinite_sound
    | apply FvalBackward.backward_is_infinite_inexact_sound | apply FvalBackward.backward_is_infinite_inexact_sound];
    try apply prec_of_gt_1; try apply prec_of_lt_emax; assumption.
Qed.

Theorem api_backward_is_nan_sound : forall positive v x,
  gamma v x ->
  flt_is_nan default_prec default_emax x = positive ->
  exists v', backward_is_nan positive v = Value v' /\ gamma v' x.
Proof.
  intros positive v x Hx Hnan. unfold backward_is_nan.
  exact (FvalBackward.backward_is_nan_sound default_prec default_emax
           positive v x Hx Hnan).
Qed.

Theorem api_backward_add_sound : forall p left right result x y,
  wf left -> wf right -> wf result ->
  gamma left x -> gamma right y ->
  gamma result (flt_add (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x y) ->
  exists l' r', backward_add p left right result = Value (l', r') /\ gamma l' x /\ gamma r' y.
Proof.
  intros [] l r res x y Hl Hr Hres Hx Hy Hz; unfold backward_add, is_exact_prec;
    [apply FvalBackward.backward_add_sound | apply FvalBackward.backward_add_sound
    | apply FvalBackward.backward_add_inexact_sound | apply FvalBackward.backward_add_inexact_sound];
    assumption.
Qed.

Theorem api_backward_sub_sound : forall p left right result x y,
  wf left -> wf right -> wf result ->
  gamma left x -> gamma right y ->
  gamma result (flt_sub (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x y) ->
  exists l' r', backward_sub p left right result = Value (l', r') /\ gamma l' x /\ gamma r' y.
Proof.
  intros [] l r res x y Hl Hr Hres Hx Hy Hz; unfold backward_sub, is_exact_prec;
    [apply FvalBackward.backward_sub_sound | apply FvalBackward.backward_sub_sound
    | apply FvalBackward.backward_sub_inexact_sound | apply FvalBackward.backward_sub_inexact_sound];
    assumption.
Qed.

Theorem api_cast_int_to_float_sound : forall p lo_opt hi_opt z,
  (match lo_opt with None => Logic.True | Some lo => lo <= z end) ->
  (match hi_opt with None => Logic.True | Some hi => z <= hi end) ->
  gamma (cast_int_to_float p lo_opt hi_opt)
        (flt_of_Z (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE z).
Proof.
  intros [] lo_opt hi_opt z Hlo Hhi; unfold cast_int_to_float, is_exact_prec;
    [apply FvalCast.cast_int_to_float_sound | apply FvalCast.cast_int_to_float_sound
    | apply FvalCast.cast_int_to_float_outward_sound | apply FvalCast.cast_int_to_float_outward_sound];
    assumption.
Qed.

Theorem api_is_singleton_sound : forall v,
  wf v ->
  (is_singleton v = true <-> exists x, forall y, gamma v y <-> y = x).
Proof.
  intros v Hwf. unfold is_singleton.
  exact (FvalExt.is_singleton_sound default_prec default_emax v
           (prec_of_gt_1 Double) (prec_of_lt_emax Double) Hwf).
Qed.

Theorem api_next_float_frama_finite_gt : forall p x,
  is_exact_prec p = true ->
  flt_is_finite (prec_of p) (emax_of p) x = true ->
  flt_lt x (next_float_frama p x) /\
  flt_ieee_compare (prec_of p) (emax_of p) x (next_float_frama p x) = Some Datatypes.Lt.
Proof.
  intros p x Hex Hfin. unfold next_float_frama. rewrite Hex.
  exact (FvalExt.flt_next_frama_finite_gt (prec_of p) (emax_of p)
           (prec_of_gt_1 p) (prec_of_lt_emax p) x Hfin).
Qed.

Theorem api_prev_float_frama_finite_lt : forall p x,
  is_exact_prec p = true ->
  flt_is_finite (prec_of p) (emax_of p) x = true ->
  flt_lt (prev_float_frama p x) x /\
  flt_ieee_compare (prec_of p) (emax_of p) (prev_float_frama p x) x = Some Datatypes.Lt.
Proof.
  intros p x Hex Hfin. unfold prev_float_frama. rewrite Hex.
  exact (FvalExt.flt_prev_frama_finite_lt (prec_of p) (emax_of p)
           (prec_of_gt_1 p) (prec_of_lt_emax p) x Hfin).
Qed.

Theorem api_next_float_frama_inexact_id : forall p x,
  is_exact_prec p = false -> next_float_frama p x = x.
Proof.
  intros p x Hin. unfold next_float_frama. rewrite Hin. reflexivity.
Qed.

Theorem api_prev_float_frama_inexact_id : forall p x,
  is_exact_prec p = false -> prev_float_frama p x = x.
Proof.
  intros p x Hin. unfold prev_float_frama. rewrite Hin. reflexivity.
Qed.

Theorem api_widen_hints_sound : forall p hints v1 v2 x,
  wf v1 -> wf v2 ->
  (gamma v1 x \/ gamma v2 x) ->
  gamma (widen_hints p hints v1 v2) x.
Proof.
  intros [] hints v1 v2 x H1 H2 Hx; simpl;
    [apply FvalExt.widen_hints_single_sound | apply FvalLattice.widen_sound
    | apply FvalLattice.widen_sound | apply FvalLattice.widen_sound];
    assumption.
Qed.

Theorem api_subdivide_inexact_sound : forall p v,
  is_exact_prec p = false -> subdivide p v = None.
Proof.
  intros p v Hin. unfold subdivide. rewrite Hin. reflexivity.
Qed.
