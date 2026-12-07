From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool.
From Flocq Require Import Core.Core IEEE754.Binary.
From compcert.lib Require Import Integers Floats IEEE754_extra.
From IvalVerified Require IvalSpec.
From NumerorsVerified Require Import NumScalar FieldInterval ErrorModel NumerorsValue NumerorsTransfer.

(** * Bridge to upstream CompCert 3.18 ([compcert.lib.Floats]).

    The C semantics of a binary64 ([double]) operation is CompCert's
    [Float.add] / [sub] / [mul] / [div] / [sqrt] ([Binary.Bplus ... mode_NE]
    on [binary_float 53 1024]), of a binary32 ([float]) operation [Float32.*],
    of [(float) d] [Float.to_single] ([Bconv]), of [(double) n] for a
    [long long] [Float.of_long] ([BofZ]).  Each is the Flocq rounding [rnd]
    of [ErrorModel] on the real result when it does not overflow (Flocq's
    [B*_correct] theorems, read directly from coq-flocq 4.2.2 and
    coq-compcert 3.18: no mirror).  The Numerors transfer functions are then
    sound for the CompCert operations: [(x, B2R a)] abstracted by the
    operands gives [(x op y, B2R (Float.op a b))] abstracted by the result. *)

Open Scope R_scope.

Local Transparent
  Float.sqrt Float.add Float.sub Float.mul Float.div Float.to_single Float.of_long
  Float32.add Float32.mul.

Definition b64 (x : float) : R := B2R 53 1024 x.
Definition b32 (x : float32) : R := B2R 24 128 x.

Lemma b64_is_float : forall x, is_float F64 (b64 x).
Proof. intros x. apply (generic_format_B2R 53 1024 x). Qed.

Lemma b32_is_float : forall x, is_float F32 (b32 x).
Proof. intros x. apply (generic_format_B2R 24 128 x). Qed.

(** No overflow: the rounded result is below [2^emax]. *)
Definition no_overflow (f : fmt) (r : R) : Prop := Rabs (rnd f r) < bpow radix2 (emax_of f).

Theorem compcert_add_rounded : forall x y,
  is_finite 53 1024 x = true -> is_finite 53 1024 y = true -> no_overflow F64 (b64 x + b64 y) ->
  b64 (Float.add x y) = rnd F64 (b64 x + b64 y).
Proof.
  intros x y Hx Hy Ho. unfold Float.add, b64.
  match goal with |- context [Bplus _ _ ?p ?q] => pose proof (Bplus_correct 53 1024 p q Float.binop_nan BinarySingleNaN.mode_NE x y Hx Hy) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_sub_rounded : forall x y,
  is_finite 53 1024 x = true -> is_finite 53 1024 y = true -> no_overflow F64 (b64 x - b64 y) ->
  b64 (Float.sub x y) = rnd F64 (b64 x - b64 y).
Proof.
  intros x y Hx Hy Ho. unfold Float.sub, b64.
  match goal with |- context [Bminus _ _ ?p ?q] => pose proof (Bminus_correct 53 1024 p q Float.binop_nan BinarySingleNaN.mode_NE x y Hx Hy) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_mul_rounded : forall x y, no_overflow F64 (b64 x * b64 y) ->
  b64 (Float.mul x y) = rnd F64 (b64 x * b64 y).
Proof.
  intros x y Ho. unfold Float.mul, b64.
  match goal with |- context [Bmult _ _ ?p ?q] => pose proof (Bmult_correct 53 1024 p q Float.binop_nan BinarySingleNaN.mode_NE x y) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_div_rounded : forall x y, b64 y <> 0 -> no_overflow F64 (b64 x / b64 y) ->
  b64 (Float.div x y) = rnd F64 (b64 x / b64 y).
Proof.
  intros x y Hy Ho. unfold Float.div, b64.
  match goal with |- context [Bdiv _ _ ?p ?q] => pose proof (Bdiv_correct 53 1024 p q Float.binop_nan BinarySingleNaN.mode_NE x y Hy) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_sqrt_rounded : forall x, b64 (Float.sqrt x) = rnd F64 (sqrt (b64 x)).
Proof.
  intros x. unfold Float.sqrt, b64.
  match goal with |- context [Bsqrt _ _ ?p ?q] => destruct (Bsqrt_correct 53 1024 p q Float.unop_nan BinarySingleNaN.mode_NE x) as [H _] end.
  rewrite H. reflexivity.
Qed.

Theorem compcert_add32_rounded : forall x y,
  is_finite 24 128 x = true -> is_finite 24 128 y = true -> no_overflow F32 (b32 x + b32 y) ->
  b32 (Float32.add x y) = rnd F32 (b32 x + b32 y).
Proof.
  intros x y Hx Hy Ho. unfold Float32.add, b32.
  match goal with |- context [Bplus _ _ ?p ?q] => pose proof (Bplus_correct 24 128 p q Float32.binop_nan BinarySingleNaN.mode_NE x y Hx Hy) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_mul32_rounded : forall x y, no_overflow F32 (b32 x * b32 y) ->
  b32 (Float32.mul x y) = rnd F32 (b32 x * b32 y).
Proof.
  intros x y Ho. unfold Float32.mul, b32.
  match goal with |- context [Bmult _ _ ?p ?q] => pose proof (Bmult_correct 24 128 p q Float32.binop_nan BinarySingleNaN.mode_NE x y) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_to_single_rounded : forall x,
  is_finite 53 1024 x = true -> no_overflow F32 (b64 x) ->
  b32 (Float.to_single x) = rnd F32 (b64 x).
Proof.
  intros x Hx Ho. unfold Float.to_single, b32, b64.
  match goal with |- context [Bconv _ _ _ _ ?p1 ?p2] => pose proof (Bconv_correct 53 1024 24 128 p1 p2
                Float.to_single_nan BinarySingleNaN.mode_NE x Hx) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

Theorem compcert_of_long_rounded : forall n, no_overflow F64 (IZR (Int64.signed n)) ->
  b64 (Float.of_long n) = rnd F64 (IZR (Int64.signed n)).
Proof.
  intros n Ho. unfold Float.of_long, b64.
  match goal with |- context [BofZ _ _ ?p ?q] => pose proof (BofZ_correct 53 1024 p q (Int64.signed n)) as H end.
  rewrite Rlt_bool_true in H by exact Ho. destruct H as [H _]. rewrite H. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** End-to-end soundness of the Numerors transfer functions on CompCert.      *)
(** ------------------------------------------------------------------------- *)

Theorem compcert_numerors_add_sound : forall v1 v2 r1 r2 x y,
  fmt_ok F64 v1 -> fmt_ok F64 v2 ->
  is_finite 53 1024 x = true -> is_finite 53 1024 y = true -> no_overflow F64 (b64 x + b64 y) ->
  gamma_value v1 r1 (b64 x) -> gamma_value v2 r2 (b64 y) ->
  gamma_value (add_v v1 v2) (r1 + r2) (b64 (Float.add x y)).
Proof.
  intros v1 v2 r1 r2 x y F1 F2 Hx Hy Ho H1 H2. rewrite compcert_add_rounded by assumption.
  apply add_v_sound; try assumption; apply b64_is_float.
Qed.

Theorem compcert_numerors_sub_sound : forall v1 v2 r1 r2 x y,
  fmt_ok F64 v1 -> fmt_ok F64 v2 ->
  is_finite 53 1024 x = true -> is_finite 53 1024 y = true -> no_overflow F64 (b64 x - b64 y) ->
  gamma_value v1 r1 (b64 x) -> gamma_value v2 r2 (b64 y) ->
  gamma_value (sub_v v1 v2) (r1 - r2) (b64 (Float.sub x y)).
Proof.
  intros v1 v2 r1 r2 x y F1 F2 Hx Hy Ho H1 H2. rewrite compcert_sub_rounded by assumption.
  apply sub_v_sound; try assumption; apply b64_is_float.
Qed.

Theorem compcert_numerors_mul_sound : forall v1 v2 r1 r2 x y,
  fmt_ok F64 v1 -> fmt_ok F64 v2 -> no_overflow F64 (b64 x * b64 y) ->
  gamma_value v1 r1 (b64 x) -> gamma_value v2 r2 (b64 y) ->
  gamma_value (mul_v v1 v2) (r1 * r2) (b64 (Float.mul x y)).
Proof.
  intros v1 v2 r1 r2 x y F1 F2 Ho H1 H2. rewrite compcert_mul_rounded by assumption.
  apply mul_v_sound; try assumption; apply b64_is_float.
Qed.

Theorem compcert_numerors_div_sound : forall v1 v2 r1 r2 x y,
  fmt_ok F64 v1 -> fmt_ok F64 v2 -> b64 y <> 0 -> no_overflow F64 (b64 x / b64 y) ->
  gamma_value v1 r1 (b64 x) -> gamma_value v2 r2 (b64 y) ->
  gamma_value (div_v v1 v2) (r1 / r2) (b64 (Float.div x y)).
Proof.
  intros v1 v2 r1 r2 x y F1 F2 Hy Ho H1 H2. rewrite compcert_div_rounded by assumption.
  apply div_v_sound; try assumption; apply b64_is_float.
Qed.

Theorem compcert_numerors_sqrt_sound : forall v r x,
  fmt_ok F64 v -> gamma_value v r (b64 x) ->
  gamma_value (sqrt_v v) (sqrt r) (b64 (Float.sqrt x)).
Proof.
  intros v r x F H. rewrite compcert_sqrt_rounded.
  destruct v as [| | a]; [exact I | exact I |]. simpl in F. rewrite <- F.
  exact (sqrt_v_sound (VRepr a) r (b64 x) H).
Qed.

Theorem compcert_numerors_add32_sound : forall v1 v2 r1 r2 x y,
  fmt_ok F32 v1 -> fmt_ok F32 v2 ->
  is_finite 24 128 x = true -> is_finite 24 128 y = true -> no_overflow F32 (b32 x + b32 y) ->
  gamma_value v1 r1 (b32 x) -> gamma_value v2 r2 (b32 y) ->
  gamma_value (add_v v1 v2) (r1 + r2) (b32 (Float32.add x y)).
Proof.
  intros v1 v2 r1 r2 x y F1 F2 Hx Hy Ho H1 H2. rewrite compcert_add32_rounded by assumption.
  apply add_v_sound; try assumption; apply b32_is_float.
Qed.

Theorem compcert_numerors_to_single_sound : forall v r x,
  fmt_ok F64 v -> is_finite 53 1024 x = true -> no_overflow F32 (b64 x) ->
  gamma_value v r (b64 x) ->
  gamma_value (cast_v F32 v) r (b32 (Float.to_single x)).
Proof.
  intros v r x F Hx Ho H. rewrite compcert_to_single_rounded by assumption.
  apply (cast_v_sound F64 F32 v r (b64 x)); [exact F | apply b64_is_float | exact H].
Qed.

(** [Reduce_Cast] on a C [long long] abstracted by an [IvalVerified] interval. *)
Theorem compcert_numerors_of_long_sound : forall iv n,
  IvalSpec.gamma iv (Int64.signed n) -> no_overflow F64 (IZR (Int64.signed n)) ->
  gamma_value (int_cast_v F64 iv) (IZR (Int64.signed n)) (b64 (Float.of_long n)).
Proof.
  intros iv n H Ho. rewrite compcert_of_long_rounded by exact Ho. apply int_cast_v_sound. exact H.
Qed.
