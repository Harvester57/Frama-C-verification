From Stdlib Require Import ZArith List Bool.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast FvalExt FvalBits.

Open Scope Z_scope.

(** Unified extraction API matching the extended 54-operation [FVAL_CORE] OCaml
    signature over [fprec = Single | Double].
    All precision-indexed operations dispatch uniformly through [prec_of] and
    [emax_of] without dependent type casts, ensuring zero [Obj.magic] in
    extracted OCaml.

    Explicit scope boundary: [Single] (IEEE-754 binary32) and [Double]
    (IEEE-754 binary64) are covered exhaustively across all operations
    (including all 4 [Single]/[Double] pairs in [forward_cast] and
    [backward_cast]). Frama-C's [Long_Double] (platform-dependent x87/quad)
    and [Real] (unbounded mathematical reals) precisions are outside the
    IEEE-754 binary32/binary64 scope and intentionally fall back to native
    Frama-C at the OCaml adapter boundary. *)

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
  FvalSpec.top_finite (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p).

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
  FvalArith.add (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition sub (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.sub (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition mul (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.mul (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition div (p : fprec) (v1 v2 : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.div (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v1 v2.

Definition sqrt (p : fprec) (v : fval (prec_of p) (emax_of p))
  : fval (prec_of p) (emax_of p) :=
  FvalArith.sqrt (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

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
  FvalBackward.backward_comp_left_true
    (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) op v1 v2.

Definition backward_comp_left_false (op : relation) (p : fprec)
  (v1 v2 : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  FvalBackward.backward_comp_left_false
    (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) op v1 v2.

Definition backward_is_finite (p : fprec) (positive : bool)
  (v : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  FvalBackward.backward_is_finite
    (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) positive v.

Definition backward_is_infinite (p : fprec) (positive : bool)
  (v : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p)) :=
  FvalBackward.backward_is_infinite
    (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) positive v.

Definition backward_is_nan (positive : bool)
  (v : fval default_prec default_emax)
  : or_bottom (fval default_prec default_emax) :=
  @FvalBackward.backward_is_nan default_prec default_emax positive v.

Definition backward_add (p : fprec)
  (left right result : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p) * fval (prec_of p) (emax_of p)) :=
  FvalBackward.backward_add
    (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) left right result.

Definition backward_sub (p : fprec)
  (left right result : fval (prec_of p) (emax_of p))
  : or_bottom (fval (prec_of p) (emax_of p) * fval (prec_of p) (emax_of p)) :=
  FvalBackward.backward_sub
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
  | Single, Single => @forward_cast_id (prec_of Single) (emax_of Single)
  | Single, Double => forward_cast_s2d
  | Double, Single => forward_cast_d2s
  | Double, Double => @forward_cast_id (prec_of Double) (emax_of Double)
  end v.

Definition backward_cast (src dst : fprec)
  (v : fval (prec_of dst) (emax_of dst))
  : or_bottom (fval (prec_of src) (emax_of src)) :=
  match src as s, dst as d
    return fval (prec_of d) (emax_of d) -> or_bottom (fval (prec_of s) (emax_of s))
  with
  | Single, Single => @backward_cast_id (prec_of Single) (emax_of Single)
  | Single, Double => backward_cast_s2d
  | Double, Single => backward_cast_d2s
  | Double, Double => @backward_cast_id (prec_of Double) (emax_of Double)
  end v.

Definition cast_int_to_float (p : fprec) (lo_opt hi_opt : option Z)
  : fval (prec_of p) (emax_of p) :=
  FvalCast.cast_int_to_float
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
  | Single, Double =>
      flt_conv (prec_of Single) (emax_of Single) (prec_of Double) (emax_of Double)
        (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE
  | Double, Single =>
      flt_conv (prec_of Double) (emax_of Double) (prec_of Single) (emax_of Single)
        (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE
  | Double, Double => fun y => y
  end x.

Theorem forward_cast_wf : forall src dst v,
  wf v -> wf (forward_cast src dst v).
Proof.
  intros [] [] v Hwf; simpl.
  - exact (forward_cast_id_wf _ _ v Hwf).
  - exact (forward_cast_s2d_wf v Hwf).
  - exact (forward_cast_d2s_wf v Hwf).
  - exact (forward_cast_id_wf _ _ v Hwf).
Qed.

Theorem forward_cast_sound : forall src dst v x,
  gamma v x -> gamma (forward_cast src dst v) (flt_cast_prec src dst x).
Proof.
  intros [] [] v x Hx; simpl.
  - exact (forward_cast_id_sound _ _ v x Hx).
  - exact (forward_cast_s2d_sound v x Hx).
  - exact (forward_cast_d2s_sound v x Hx).
  - exact (forward_cast_id_sound _ _ v x Hx).
Qed.

Theorem backward_cast_wf : forall src dst v v',
  wf v -> backward_cast src dst v = Value v' -> wf v'.
Proof.
  intros [] [] v v' Hwf Heq; simpl in Heq.
  - exact (backward_cast_id_wf _ _ v v' Hwf Heq).
  - exact (backward_cast_s2d_wf v v' Hwf Heq).
  - exact (backward_cast_d2s_wf v v' Hwf Heq).
  - exact (backward_cast_id_wf _ _ v v' Hwf Heq).
Qed.

Theorem backward_cast_sound : forall src dst v x,
  wf v -> gamma v (flt_cast_prec src dst x) ->
  exists v', backward_cast src dst v = Value v' /\ gamma v' x.
Proof.
  intros [] [] v x Hwf Hx; simpl in *.
  - exact (backward_cast_id_sound _ _ v x Hx).
  - exact (backward_cast_s2d_sound v x Hwf Hx).
  - exact (backward_cast_d2s_sound v x Hwf Hx).
  - exact (backward_cast_id_sound _ _ v x Hx).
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
  FvalExt.flt_next_frama (prec_of p) (emax_of p)
    (prec_of_gt_1 p) (prec_of_lt_emax p) x.

Definition prev_float_frama (p : fprec)
  (x : flt (prec_of p) (emax_of p)) : flt (prec_of p) (emax_of p) :=
  FvalExt.flt_prev_frama (prec_of p) (emax_of p)
    (prec_of_gt_1 p) (prec_of_lt_emax p) x.

Definition widen_hints (p : fprec)
  (hints : list (flt (prec_of Double) (emax_of Double)))
  (v1 v2 : fval (prec_of p) (emax_of p)) : fval (prec_of p) (emax_of p) :=
  FvalExt.widen_hints p hints v1 v2.

Definition subdivide (p : fprec) (v : fval (prec_of p) (emax_of p))
  : option (fval (prec_of p) (emax_of p) * fval (prec_of p) (emax_of p)) :=
  FvalExt.fval_subdivide (prec_of p) (emax_of p)
    (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition bits_of_float32_list
  (v : fval (prec_of Single) (emax_of Single)) : list (Z * Z) :=
  FvalBits.bits_of_float32_list v.

Definition bits_of_float64_list
  (v : fval (prec_of Double) (emax_of Double)) : list (Z * Z) :=
  FvalBits.bits_of_float64_list v.
