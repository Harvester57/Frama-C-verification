(** Formal bridge anchoring [Fval_core] abstract transfer functions directly to
    CompCert 3.17 [lib/Floats.v] C99 IEEE-754 floating-point semantics across
    both [Float] (IEEE-754 binary64, [Binary.binary_float 53 1024]) and
    [Float32] (IEEE-754 binary32, [Binary.binary_float 24 128]).

    All 46 top-level soundness theorems connect payload-bearing CompCert values
    via [gamma_cc64 v x := gamma v (Binary.B2BSN 53 1024 x)] and
    [gamma_cc32 v x := gamma v (Binary.B2BSN 24 128 x)]:
    - 12 forward arithmetic theorems ([neg], [abs], [add], [sub], [mul], [div]
      for [Float] and [Float32])
    - 6 comparison theorems ([forward_comp], [backward_comp_left_true],
      [backward_comp_left_false] across all 6 CompCert [cc_comparison] operators)
    - 4 backward arithmetic theorems ([backward_add], [backward_sub])
    - 8 precision-conversion theorems ([Float.of_single], [Float.to_single],
      [Float32.of_double], [Float32.to_double] for [forward_cast] and [backward_cast])
    - 16 C99 §6.3.1.4 integer conversion theorems ([of_int], [of_intu], [of_long],
      [of_longu], [to_int], [to_intu], [to_long], [to_longu] with exact [to_* = Some n]
      undefined-behavior guards). *)

From Stdlib Require Import ZArith Lia Bool.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary.
From FvalVerified Require Import
  FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast FvalApi
  CompCertFloatsSpec.

Open Scope Z_scope.

(** Concrete interpretations of [fval] at CompCert payload-bearing floats. *)

Definition gamma_cc64 (v : fval (prec_of Double) (emax_of Double)) (x : float) : Prop :=
  gamma v (Binary.B2BSN (prec_of Double) (emax_of Double) x).

Definition gamma_cc32 (v : fval (prec_of Single) (emax_of Single)) (x : float32) : Prop :=
  gamma v (Binary.B2BSN (prec_of Single) (emax_of Single) x).

(** ========================================================================= *)
(** Part 1: Forward arithmetic bridge (12 theorems: Float + Float32)          *)
(** ========================================================================= *)

Theorem compcert_float_neg_sound : forall v (x : float),
  wf v -> gamma_cc64 v x ->
  gamma_cc64 (FvalApi.neg v) (Float.neg x).
Proof.
  intros v x Hwf Hx.
  unfold gamma_cc64 in *.
  rewrite Float_neg_B2BSN.
  apply FvalArith.neg_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float_abs_sound : forall v (x : float),
  wf v -> gamma_cc64 v x ->
  gamma_cc64 (FvalApi.abs Double v) (Float.abs x).
Proof.
  intros v x Hwf Hx.
  unfold gamma_cc64 in *.
  rewrite Float_abs_B2BSN.
  apply FvalArith.abs_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float_add_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.add Double v1 v2) (Float.add x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc64 in *.
  rewrite Float_add_B2BSN.
  apply FvalArith.add_sound; assumption.
Qed.

Theorem compcert_float_sub_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.sub Double v1 v2) (Float.sub x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc64 in *.
  rewrite Float_sub_B2BSN.
  apply FvalArith.sub_sound; assumption.
Qed.

Theorem compcert_float_mul_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.mul Double v1 v2) (Float.mul x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc64 in *.
  rewrite Float_mul_B2BSN.
  apply FvalArith.mul_sound; assumption.
Qed.

Theorem compcert_float_div_sound : forall v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  gamma_cc64 (FvalApi.div Double v1 v2) (Float.div x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc64 in *.
  rewrite Float_div_B2BSN.
  apply FvalArith.div_sound; assumption.
Qed.

Theorem compcert_float32_neg_sound : forall v (x : float32),
  wf v -> gamma_cc32 v x ->
  gamma_cc32 (FvalArith.neg (prec_of Single) (emax_of Single) v) (Float32.neg x).
Proof.
  intros v x Hwf Hx.
  unfold gamma_cc32 in *.
  rewrite Float32_neg_B2BSN.
  apply FvalArith.neg_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float32_abs_sound : forall v (x : float32),
  wf v -> gamma_cc32 v x ->
  gamma_cc32 (FvalApi.abs Single v) (Float32.abs x).
Proof.
  intros v x Hwf Hx.
  unfold gamma_cc32 in *.
  rewrite Float32_abs_B2BSN.
  apply FvalArith.abs_sound; [apply prec_of_gt_1 | apply prec_of_lt_emax | exact Hwf | exact Hx].
Qed.

Theorem compcert_float32_add_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.add Single v1 v2) (Float32.add x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc32 in *.
  rewrite Float32_add_B2BSN.
  apply FvalArith.add_sound; assumption.
Qed.

Theorem compcert_float32_sub_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.sub Single v1 v2) (Float32.sub x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc32 in *.
  rewrite Float32_sub_B2BSN.
  apply FvalArith.sub_sound; assumption.
Qed.

Theorem compcert_float32_mul_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.mul Single v1 v2) (Float32.mul x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc32 in *.
  rewrite Float32_mul_B2BSN.
  apply FvalArith.mul_sound; assumption.
Qed.

Theorem compcert_float32_div_sound : forall v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  gamma_cc32 (FvalApi.div Single v1 v2) (Float32.div x y).
Proof.
  intros v1 v2 x y H1 H2 Hx Hy.
  unfold gamma_cc32 in *.
  rewrite Float32_div_B2BSN.
  apply FvalArith.div_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 2: Forward & backward comparison bridge (6 theorems, all 6 ops)      *)
(** ========================================================================= *)

Theorem compcert_float_forward_comp_sound : forall c v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  (FvalApi.forward_comp (cc_to_rel c) v1 v2 = True -> Float.cmp c x y = true) /\
  (FvalApi.forward_comp (cc_to_rel c) v1 v2 = False -> Float.cmp c x y = false).
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy.
  pose proof (FvalBackward.forward_comp_sound (prec_of Double) (emax_of Double)
                (cc_to_rel c) v1 v2 (prec_of_gt_1 Double) (prec_of_lt_emax Double) H1 H2) as Hs.
  unfold FvalApi.forward_comp, default_prec, default_emax.
  rewrite Float_cmp_B2BSN.
  destruct (FvalBackward.forward_comp (prec_of Double) (emax_of Double) (cc_to_rel c) v1 v2).
  - split; [intros _; apply Hs; assumption | discriminate].
  - split; [discriminate | intros _; apply Hs; assumption].
  - split; discriminate.
Qed.

Theorem compcert_float_backward_comp_left_true_sound : forall c v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  Float.cmp c x y = true ->
  exists v1', FvalApi.backward_comp_left_true (cc_to_rel c) Double v1 v2 = Value v1' /\
              gamma_cc64 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_true_sound with
    (y := Binary.B2BSN (prec_of Double) (emax_of Double) y); assumption.
Qed.

Theorem compcert_float_backward_comp_left_false_sound : forall c v1 v2 (x y : float),
  wf v1 -> wf v2 -> gamma_cc64 v1 x -> gamma_cc64 v2 y ->
  Float.cmp c x y = false ->
  exists v1', FvalApi.backward_comp_left_false (cc_to_rel c) Double v1 v2 = Value v1' /\
              gamma_cc64 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_false_sound with
    (y := Binary.B2BSN (prec_of Double) (emax_of Double) y); assumption.
Qed.

Theorem compcert_float32_forward_comp_sound : forall c v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  (FvalBackward.forward_comp (prec_of Single) (emax_of Single) (cc_to_rel c) v1 v2 = True ->
   Float32.cmp c x y = true) /\
  (FvalBackward.forward_comp (prec_of Single) (emax_of Single) (cc_to_rel c) v1 v2 = False ->
   Float32.cmp c x y = false).
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy.
  pose proof (FvalBackward.forward_comp_sound (prec_of Single) (emax_of Single)
                (cc_to_rel c) v1 v2 (prec_of_gt_1 Single) (prec_of_lt_emax Single) H1 H2) as Hs.
  rewrite Float32_cmp_B2BSN.
  destruct (FvalBackward.forward_comp (prec_of Single) (emax_of Single) (cc_to_rel c) v1 v2).
  - split; [intros _; apply Hs; assumption | discriminate].
  - split; [discriminate | intros _; apply Hs; assumption].
  - split; discriminate.
Qed.

Theorem compcert_float32_backward_comp_left_true_sound : forall c v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  Float32.cmp c x y = true ->
  exists v1', FvalApi.backward_comp_left_true (cc_to_rel c) Single v1 v2 = Value v1' /\
              gamma_cc32 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float32_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_true_sound with
    (y := Binary.B2BSN (prec_of Single) (emax_of Single) y); assumption.
Qed.

Theorem compcert_float32_backward_comp_left_false_sound : forall c v1 v2 (x y : float32),
  wf v1 -> wf v2 -> gamma_cc32 v1 x -> gamma_cc32 v2 y ->
  Float32.cmp c x y = false ->
  exists v1', FvalApi.backward_comp_left_false (cc_to_rel c) Single v1 v2 = Value v1' /\
              gamma_cc32 v1' x.
Proof.
  intros c v1 v2 x y H1 H2 Hx Hy Hcmp.
  rewrite Float32_cmp_B2BSN in Hcmp.
  apply FvalBackward.backward_comp_left_false_sound with
    (y := Binary.B2BSN (prec_of Single) (emax_of Single) y); assumption.
Qed.

(** ========================================================================= *)
(** Part 3: Backward addition & subtraction bridge (4 theorems)               *)
(** ========================================================================= *)

Theorem compcert_float_backward_add_sound : forall left right result (x y : float),
  wf left -> wf right -> wf result ->
  gamma_cc64 left x -> gamma_cc64 right y ->
  gamma_cc64 result (Float.add x y) ->
  exists l' r',
    FvalApi.backward_add Double left right result = Value (l', r') /\
    gamma_cc64 l' x /\ gamma_cc64 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc64 in *.
  rewrite Float_add_B2BSN in Hz.
  apply FvalBackward.backward_add_sound; assumption.
Qed.

Theorem compcert_float_backward_sub_sound : forall left right result (x y : float),
  wf left -> wf right -> wf result ->
  gamma_cc64 left x -> gamma_cc64 right y ->
  gamma_cc64 result (Float.sub x y) ->
  exists l' r',
    FvalApi.backward_sub Double left right result = Value (l', r') /\
    gamma_cc64 l' x /\ gamma_cc64 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc64 in *.
  rewrite Float_sub_B2BSN in Hz.
  apply FvalBackward.backward_sub_sound; assumption.
Qed.

Theorem compcert_float32_backward_add_sound : forall left right result (x y : float32),
  wf left -> wf right -> wf result ->
  gamma_cc32 left x -> gamma_cc32 right y ->
  gamma_cc32 result (Float32.add x y) ->
  exists l' r',
    FvalApi.backward_add Single left right result = Value (l', r') /\
    gamma_cc32 l' x /\ gamma_cc32 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc32 in *.
  rewrite Float32_add_B2BSN in Hz.
  apply FvalBackward.backward_add_sound; assumption.
Qed.

Theorem compcert_float32_backward_sub_sound : forall left right result (x y : float32),
  wf left -> wf right -> wf result ->
  gamma_cc32 left x -> gamma_cc32 right y ->
  gamma_cc32 result (Float32.sub x y) ->
  exists l' r',
    FvalApi.backward_sub Single left right result = Value (l', r') /\
    gamma_cc32 l' x /\ gamma_cc32 r' y.
Proof.
  intros left right result x y Hwl Hwr Hwres Hx Hy Hz.
  unfold gamma_cc32 in *.
  rewrite Float32_sub_B2BSN in Hz.
  apply FvalBackward.backward_sub_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 4: Float <-> Float32 conversion bridge (8 theorems: forward+backward)*)
(** ========================================================================= *)

Theorem compcert_float_of_single_forward_sound : forall v (x : float32),
  gamma_cc32 v x ->
  gamma_cc64 (FvalApi.forward_cast Single Double v) (Float.of_single x).
Proof.
  intros v x Hx.
  unfold gamma_cc64, gamma_cc32 in *.
  rewrite Float_of_single_B2BSN.
  apply (FvalApi.forward_cast_sound Single Double v
           (Binary.B2BSN (prec_of Single) (emax_of Single) x) Hx).
Qed.

Theorem compcert_float_of_single_backward_sound : forall v (x : float32),
  wf v ->
  gamma_cc64 v (Float.of_single x) ->
  exists v', FvalApi.backward_cast Single Double v = Value v' /\ gamma_cc32 v' x.
Proof.
  intros v x Hwf Hx.
  unfold gamma_cc64, gamma_cc32 in *.
  rewrite Float_of_single_B2BSN in Hx.
  apply (FvalApi.backward_cast_sound Single Double v
           (Binary.B2BSN (prec_of Single) (emax_of Single) x) Hwf Hx).
Qed.

Theorem compcert_float_to_single_forward_sound : forall v (x : float),
  gamma_cc64 v x ->
  gamma_cc32 (FvalApi.forward_cast Double Single v) (Float.to_single x).
Proof.
  intros v x Hx.
  unfold gamma_cc64, gamma_cc32 in *.
  rewrite Float_to_single_B2BSN.
  apply (FvalApi.forward_cast_sound Double Single v
           (Binary.B2BSN (prec_of Double) (emax_of Double) x) Hx).
Qed.

Theorem compcert_float_to_single_backward_sound : forall v (x : float),
  wf v ->
  gamma_cc32 v (Float.to_single x) ->
  exists v', FvalApi.backward_cast Double Single v = Value v' /\ gamma_cc64 v' x.
Proof.
  intros v x Hwf Hx.
  unfold gamma_cc64, gamma_cc32 in *.
  rewrite Float_to_single_B2BSN in Hx.
  apply (FvalApi.backward_cast_sound Double Single v
           (Binary.B2BSN (prec_of Double) (emax_of Double) x) Hwf Hx).
Qed.

Theorem compcert_float32_of_double_forward_sound : forall v (x : float),
  gamma_cc64 v x ->
  gamma_cc32 (FvalApi.forward_cast Double Single v) (Float32.of_double x).
Proof.
  intros v x Hx.
  apply compcert_float_to_single_forward_sound. exact Hx.
Qed.

Theorem compcert_float32_of_double_backward_sound : forall v (x : float),
  wf v ->
  gamma_cc32 v (Float32.of_double x) ->
  exists v', FvalApi.backward_cast Double Single v = Value v' /\ gamma_cc64 v' x.
Proof.
  intros v x Hwf Hx.
  apply compcert_float_to_single_backward_sound; assumption.
Qed.

Theorem compcert_float32_to_double_forward_sound : forall v (x : float32),
  gamma_cc32 v x ->
  gamma_cc64 (FvalApi.forward_cast Single Double v) (Float32.to_double x).
Proof.
  intros v x Hx.
  apply compcert_float_of_single_forward_sound. exact Hx.
Qed.

Theorem compcert_float32_to_double_backward_sound : forall v (x : float32),
  wf v ->
  gamma_cc64 v (Float32.to_double x) ->
  exists v', FvalApi.backward_cast Single Double v = Value v' /\ gamma_cc32 v' x.
Proof.
  intros v x Hwf Hx.
  apply compcert_float_of_single_backward_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 5: C99 §6.3.1.4 Integer <-> Float conversion bridge (16 theorems)    *)
(** ========================================================================= *)

(** 5a. Integer-to-Float (64-bit, RNE via [BofZ]). *)

Theorem compcert_float_of_int_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.signed n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_int n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc64.
  rewrite Float_of_int_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_of_intu_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.unsigned n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_intu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc64.
  rewrite Float_of_intu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_of_long_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.signed n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_long n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc64.
  rewrite Float_of_long_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float_of_longu_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.unsigned n <= hi end) ->
  gamma_cc64 (FvalApi.cast_int_to_float Double lo_opt hi_opt) (Float.of_longu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc64.
  rewrite Float_of_longu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

(** 5b. Float-to-Integer (64-bit, exact C99 §6.3.1.4 [to_* = Some n] guard). *)

Theorem compcert_float_to_int_sound : forall v (x : float) (n : Int.int),
  wf v -> gamma_cc64 v x ->
  Float.to_int x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double true 32 v = Value (lo, hi) /\
    lo <= Int.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_int_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

Theorem compcert_float_to_intu_sound : forall v (x : float) (n : Int.int),
  wf v -> gamma_cc64 v x ->
  Float.to_intu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double false 32 v = Value (lo, hi) /\
    lo <= Int.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_intu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

Theorem compcert_float_to_long_sound : forall v (x : float) (n : Int64.int),
  wf v -> gamma_cc64 v x ->
  Float.to_long x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double true 64 v = Value (lo, hi) /\
    lo <= Int64.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_long_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

Theorem compcert_float_to_longu_sound : forall v (x : float) (n : Int64.int),
  wf v -> gamma_cc64 v x ->
  Float.to_longu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Double false 64 v = Value (lo, hi) /\
    lo <= Int64.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float_to_longu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Double) (emax_of Double) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

(** 5c. Integer-to-Float32 (32-bit, RNE via [BofZ]). *)

Theorem compcert_float32_of_int_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.signed n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_int n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc32.
  rewrite Float32_of_int_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_of_intu_sound : forall lo_opt hi_opt (n : Int.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int.unsigned n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_intu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc32.
  rewrite Float32_of_intu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_of_long_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.signed n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.signed n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_long n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc32.
  rewrite Float32_of_long_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

Theorem compcert_float32_of_longu_sound : forall lo_opt hi_opt (n : Int64.int),
  (match lo_opt with None => Logic.True | Some lo => lo <= Int64.unsigned n end) ->
  (match hi_opt with None => Logic.True | Some hi => Int64.unsigned n <= hi end) ->
  gamma_cc32 (FvalApi.cast_int_to_float Single lo_opt hi_opt) (Float32.of_longu n).
Proof.
  intros lo_opt hi_opt n Hlo Hhi.
  unfold gamma_cc32.
  rewrite Float32_of_longu_B2BSN.
  apply FvalCast.cast_int_to_float_sound; assumption.
Qed.

(** 5d. Float32-to-Integer (32-bit, exact C99 §6.3.1.4 [to_* = Some n] guard). *)

Theorem compcert_float32_to_int_sound : forall v (x : float32) (n : Int.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_int x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single true 32 v = Value (lo, hi) /\
    lo <= Int.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_int_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

Theorem compcert_float32_to_intu_sound : forall v (x : float32) (n : Int.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_intu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single false 32 v = Value (lo, hi) /\
    lo <= Int.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_intu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

Theorem compcert_float32_to_long_sound : forall v (x : float32) (n : Int64.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_long x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single true 64 v = Value (lo, hi) /\
    lo <= Int64.signed n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_long_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.

Theorem compcert_float32_to_longu_sound : forall v (x : float32) (n : Int64.int),
  wf v -> gamma_cc32 v x ->
  Float32.to_longu x = Some n ->
  exists lo hi,
    FvalApi.cast_float_to_int Single false 64 v = Value (lo, hi) /\
    lo <= Int64.unsigned n <= hi.
Proof.
  intros v x n Hwf Hx Hto.
  destruct (Float32_to_longu_spec x n Hto) as [Htr Hrng].
  apply FvalCast.cast_float_to_int_sound with
    (x := Binary.B2BSN (prec_of Single) (emax_of Single) x);
    try assumption;
    try (apply prec_of_gt_1);
    try (apply prec_of_lt_emax);
    lia.
Qed.
