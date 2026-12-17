From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Import Integers Floats.
From compcert.common Require Import Values.
From FvalVerified Require Import FvalFloat FvalSpec FvalArith FvalCompCertBridge.
From CvalueVerified Require Import CvalTypes.
From BuiltinsFloatVerified Require Import
  FloatBuiltinTypes FloatBuiltins FloatBuiltinWrapper SplitMiscBuiltins BuiltinsFloatApi.
Import ListNotations.

Open Scope Z_scope.

(** * Bridge to upstream CompCert 3.18 ([compcert.lib.Floats],
    [compcert.lib.Integers], [compcert.common.Values]).

    The C semantics of [fabs] and [sqrt] is CompCert's [Float.abs] /
    [Float.sqrt] (binary64) and [Float32.abs] / [Float32.sqrt] (binary32),
    linked to the Flocq [BinarySingleNaN] floats of FvalVerified through
    [Binary.B2BSN] (FvalCompCertBridge, read-only).  A C value is a CompCert
    [Values.val]; the builtin wrapper is proved sound end to end against it. *)

(** CompCert value seen as a concrete Cvalue scalar. *)
Definition conc_of_val (v : val) : option cval_conc :=
  match v with
  | Vfloat f => Some (CCFloat64 (Binary.B2BSN 53 1024 f))
  | Vsingle f => Some (CCFloat32 (Binary.B2BSN 24 128 f))
  | Vint i => Some (CCInt (Int.signed i))
  | Vlong l => Some (CCInt (Int64.signed l))
  | _ => None
  end.

Definition gamma_val (cv : cval) (v : val) : Prop :=
  match conc_of_val v with Some c => gamma_cval cv c | None => Logic.False end.

(** ------------------------------------------------------------------------- *)
(** fabs / sqrt transformers against CompCert floats.                          *)
(** ------------------------------------------------------------------------- *)

Theorem compcert_fabs64_sound : forall (v : fv Double) (x : float),
  wf v -> gamma_cc64 v x -> gamma_cc64 (api_fabs Double v) (Float.abs x).
Proof.
  intros v x Hw Hx. unfold gamma_cc64 in *. rewrite Float_abs_B2BSN.
  apply FvalArith.abs_sound; [apply (prec_of_gt_1 Double) | apply (prec_of_lt_emax Double) | exact Hw | exact Hx].
Qed.

Theorem compcert_fabs32_sound : forall (v : fv Single) (x : float32),
  wf v -> gamma_cc32 v x -> gamma_cc32 (api_fabs Single v) (Float32.abs x).
Proof.
  intros v x Hw Hx. unfold gamma_cc32 in *. rewrite Float32_abs_B2BSN.
  apply FvalArith.abs_sound; [apply (prec_of_gt_1 Single) | apply (prec_of_lt_emax Single) | exact Hw | exact Hx].
Qed.

Theorem compcert_sqrt64_sound : forall (v : fv Double) (x : float),
  wf v -> gamma_cc64 v x -> gamma_cc64 (api_sqrt Double v) (Float.sqrt x).
Proof.
  intros v x Hw Hx. unfold gamma_cc64 in *. rewrite Float_sqrt_B2BSN.
  apply FvalArith.sqrt_sound; assumption.
Qed.

Theorem compcert_sqrt32_sound : forall (v : fv Single) (x : float32),
  wf v -> gamma_cc32 v x -> gamma_cc32 (api_sqrt Single v) (Float32.sqrt x).
Proof.
  intros v x Hw Hx. unfold gamma_cc32 in *. rewrite Float32_sqrt_B2BSN.
  apply FvalArith.sqrt_sound; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** End-to-end: [Frama_C_sqrt] / [Frama_C_fabs] (and the float variants)       *)
(** on a Cvalue argument abstracting the CompCert value [Vfloat x] produce a   *)
(** state whose return value abstracts [Vfloat (Float.sqrt x)].                *)
(** ------------------------------------------------------------------------- *)

Definition HpD : 1 < prec_of Double := prec_of_gt_1 Double.
Definition HmD : prec_of Double < emax_of Double := prec_of_lt_emax Double.
Definition HpS : 1 < prec_of Single := prec_of_gt_1 Single.
Definition HmS : prec_of Single < emax_of Single := prec_of_lt_emax Single.

Theorem compcert_builtin_sqrt_sound : forall m arg (x : float) sc,
  wf_cval sc arg -> gamma_val arg (Vfloat x) ->
  mode_allows 53 1024 m (Binary.B2BSN 53 1024 (Float.sqrt x)) = true ->
  exists out, In out (arity1 HpD HmD prj64 inj64 m (api_sqrt Double) arg)
              /\ gamma_val out (Vfloat (Float.sqrt x)).
Proof.
  intros m arg x sc Hwf Hx Hm. unfold gamma_val in *. simpl in *.
  rewrite Float_sqrt_B2BSN in *.
  apply (builtin_float64_arity1_sound (api_sqrt Double)
           (flt_sqrt 53 1024 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE) m arg _ sc);
    try assumption.
  - intros v y Hw Hy. apply FvalArith.sqrt_sound; assumption.
  - intros v Hw. apply FvalArith.sqrt_wf; assumption.
Qed.

Theorem compcert_builtin_sqrtf_sound : forall m arg (x : float32) sc,
  wf_cval sc arg -> gamma_val arg (Vsingle x) ->
  mode_allows 24 128 m (Binary.B2BSN 24 128 (Float32.sqrt x)) = true ->
  exists out, In out (arity1 HpS HmS prj32 inj32 m (api_sqrt Single) arg)
              /\ gamma_val out (Vsingle (Float32.sqrt x)).
Proof.
  intros m arg x sc Hwf Hx Hm. unfold gamma_val in *. simpl in *.
  rewrite Float32_sqrt_B2BSN in *.
  apply (builtin_float32_arity1_sound (api_sqrt Single)
           (flt_sqrt 24 128 (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE) m arg _ sc);
    try assumption.
  - intros v y Hw Hy. apply FvalArith.sqrt_sound; assumption.
  - intros v Hw. apply FvalArith.sqrt_wf; assumption.
Qed.

Theorem compcert_builtin_fabs_sound : forall m arg (x : float) sc,
  wf_cval sc arg -> gamma_val arg (Vfloat x) ->
  mode_allows 53 1024 m (Binary.B2BSN 53 1024 (Float.abs x)) = true ->
  exists out, In out (arity1 HpD HmD prj64 inj64 m (api_fabs Double) arg)
              /\ gamma_val out (Vfloat (Float.abs x)).
Proof.
  intros m arg x sc Hwf Hx Hm. unfold gamma_val in *. simpl in *.
  rewrite Float_abs_B2BSN in *.
  apply (builtin_float64_arity1_sound (api_fabs Double) (flt_abs 53 1024) m arg _ sc); try assumption.
  - intros v y Hw Hy. exact (FvalArith.abs_sound _ _ v ltac:(lia) ltac:(lia) Hw y Hy).
  - intros v Hw. exact (FvalArith.abs_wf _ _ v ltac:(lia) ltac:(lia) Hw).
Qed.

Theorem compcert_builtin_fabsf_sound : forall m arg (x : float32) sc,
  wf_cval sc arg -> gamma_val arg (Vsingle x) ->
  mode_allows 24 128 m (Binary.B2BSN 24 128 (Float32.abs x)) = true ->
  exists out, In out (arity1 HpS HmS prj32 inj32 m (api_fabs Single) arg)
              /\ gamma_val out (Vsingle (Float32.abs x)).
Proof.
  intros m arg x sc Hwf Hx Hm. unfold gamma_val in *. simpl in *.
  rewrite Float32_abs_B2BSN in *.
  apply (builtin_float32_arity1_sound (api_fabs Single) (flt_abs 24 128) m arg _ sc); try assumption.
  - intros v y Hw Hy. exact (FvalArith.abs_sound _ _ v ltac:(lia) ltac:(lia) Hw y Hy).
  - intros v Hw. exact (FvalArith.abs_wf _ _ v ltac:(lia) ltac:(lia) Hw).
Qed.

(** ------------------------------------------------------------------------- *)
(** The split crash is reachable from a C [long long] ([Int64]).               *)
(** ------------------------------------------------------------------------- *)

Theorem compcert_split_level_crash_reachable : forall s,
  exists n : int64, Int64.signed n = 2 ^ 62 /\ aux_split_upstream (Int64.signed n) s = SplitCrash.
Proof.
  intros s. exists (Int64.repr (2 ^ 62)).
  assert (H : Int64.signed (Int64.repr (2 ^ 62)) = 2 ^ 62).
  { apply Int64.signed_repr. unfold Int64.min_signed, Int64.max_signed. vm_compute. split; discriminate. }
  rewrite H. split; reflexivity.
Qed.

Theorem compcert_split_level_fixed_total : forall (n : int64) s c,
  gamma_sv s c -> exists l, aux_split (Int64.signed n) s = SplitStates l /\ exists p, In p l /\ gamma_sv p c.
Proof. intros n s c H. apply aux_split_total_sound. exact H. Qed.

(** ------------------------------------------------------------------------- *)
(** next_float / prev_float ([Fc_float.next_float], [prev_float]).             *)
(** ------------------------------------------------------------------------- *)

Theorem api_next_float_adjacent : forall (p : fprec) (x y : fl p),
  flt_lt x y -> flt_le (api_next_float p x) y.
Proof. intros p x y H. apply flt_next_adjacent. exact H. Qed.

Theorem api_prev_float_adjacent : forall (p : fprec) (x y : fl p),
  flt_lt y x -> flt_le y (api_prev_float p x).
Proof. intros p x y H. apply flt_prev_adjacent. exact H. Qed.
