From Stdlib Require Import ZArith List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalArith.
From CvalueVerified Require Import CvalTypes.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes FloatBuiltins FloatPow FloatFmod FloatBuiltinWrapper SplitMiscBuiltins.

Open Scope Z_scope.

(** * Extraction API ([BUILTINS_FLOAT_CORE]).

    Every operation dispatches on [fprec = Single | Double | Long_Double | Real]
    (from [FvalFloat]) through [prec_of], [emax_of], and [is_exact_prec], so the
    precision indices are erased and the extracted OCaml has no [Obj.magic].
    The libm functions are ordinary arguments: the OCaml caller passes the host
    [exp], [log], [pow], [fmod], ... of the matching precision. *)

Definition fl (p : fprec) : Type := flt (prec_of p) (emax_of p).
Definition fv (p : fprec) : Type := fval (prec_of p) (emax_of p).

(** Upper bound of pi used by upstream ([m_pi = 3.1415929794311523], the
    single-precision value above pi, float_interval.ml:228):
    13176796 * 2^-22, exact in both formats. *)
Definition pi_up (p : fprec) : fl p :=
  flt_div (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE
    (flt_of_Z (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE 13176796)
    (flt_of_Z (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE 4194304).

(** Bound of the window of the cos / sin evaluation ([cos_sin_security],
    float_interval.ml:1002): [m_pi /. 4.] rounded to single precision,
    13176796 * 2^-24, exact in both formats. *)
Definition cos_sin_sec (p : fprec) : fl p :=
  flt_div (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE
    (flt_of_Z (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE 13176796)
    (flt_of_Z (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE 16777216).

(** atan2 corner evaluation in binary64 / Long_Double / Real: upstream widens
    binary32 results by one ulp because atan2f is not monotone, and the verified
    transformer keeps the [-pi_up, pi_up] bound there instead. *)
Definition atan2_precise (p : fprec) : bool :=
  match p with Single => false | Double | Long_Double | Real => true end.

Definition api_exp (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  approx_un (prec_of p) (emax_of p) f v.

Definition api_atan (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  approx_un (prec_of p) (emax_of p) f v.

Definition api_log (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  log_aux (prec_of p) (emax_of p) f v.

Definition api_log10 (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  log_aux (prec_of p) (emax_of p) f v.

Definition api_asin (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  acos_asin (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) false f v.

Definition api_acos (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  acos_asin (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) true f v.

Definition api_cos (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  cos_sin (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) (cos_sin_sec p) f v.

Definition api_sin (p : fprec) (f : fl p -> fl p) (v : fv p) : fv p :=
  cos_sin (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) (cos_sin_sec p) f v.

Definition api_pow (p : fprec) (f : fl p -> fl p -> fl p) (x y : fv p) : fv p :=
  pow (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) f x y.

Definition api_pow_upstream (p : fprec) (f : fl p -> fl p -> fl p) (x y : fv p) : fv p :=
  pow_shape (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) f x y.

Definition api_fmod (p : fprec) (f : fl p -> fl p -> fl p) (x y : fv p) : fv p :=
  fmod_gen (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p)
    (is_exact_prec p) f x y.

Definition api_atan2 (p : fprec) (f : fl p -> fl p -> fl p) (x y : fv p) : fv p :=
  atan2 (prec_of p) (emax_of p) (pi_up p) (atan2_precise p) f x y.

Definition api_sqrt (p : fprec) (v : fv p) : fv p :=
  if is_exact_prec p then
    FvalArith.sqrt (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v
  else
    FvalArith.sqrt_outward (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition api_fabs (p : fprec) (v : fv p) : fv p :=
  fabs (prec_of p) (emax_of p) v.

Definition api_floor (p : fprec) (v : fv p) : fv p :=
  FvalArith.floor (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition api_ceil (p : fprec) (v : fv p) : fv p :=
  FvalArith.ceil (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition api_trunc (p : fprec) (v : fv p) : fv p :=
  FvalArith.trunc (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition api_round (p : fprec) (v : fv p) : fv p :=
  FvalArith.round (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) v.

Definition api_next_float (p : fprec) (x : fl p) : fl p :=
  flt_next (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) x.

Definition api_prev_float (p : fprec) (x : fl p) : fl p :=
  flt_prev (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) x.

Definition api_pi_up (p : fprec) : fl p := pi_up p.

(** Builtin wrapper ([builtins_float.ml]) on Cvalue arguments. *)

Definition api_remove_special (p : fprec) (m : special_float_mode) (v : fv p) : option (fv p) :=
  remove_special (prec_of_gt_1 p) (prec_of_lt_emax p) m v.

Definition api_builtin_arity1_double (m : special_float_mode)
  (F : fv Double -> fv Double) (arg : cval) : list cval :=
  arity1 (prec_of_gt_1 Double) (prec_of_lt_emax Double) prj64 inj64 m F arg.

Definition api_builtin_arity2_double (m : special_float_mode)
  (F : fv Double -> fv Double -> fv Double) (a1 a2 : cval) : list cval :=
  arity2 (prec_of_gt_1 Double) (prec_of_lt_emax Double) prj64 inj64 m F a1 a2.

Definition api_builtin_arity1_float (m : special_float_mode)
  (F : fv Single -> fv Single) (arg : cval) : list cval :=
  arity1 (prec_of_gt_1 Single) (prec_of_lt_emax Single) prj32 inj32 m F arg.

Definition api_builtin_arity2_float (m : special_float_mode)
  (F : fv Single -> fv Single -> fv Single) (a1 a2 : cval) : list cval :=
  arity2 (prec_of_gt_1 Single) (prec_of_lt_emax Single) prj32 inj32 m F a1 a2.

(** Split, watchpoint and miscellaneous builtins. *)

Definition api_split_v (card : Z) (s : split_val) : list split_val := split_v card s.
Definition api_aux_split (card : Z) (s : split_val) : split_outcome := aux_split card s.
Definition api_aux_split_upstream (card : Z) (s : split_val) : split_outcome := aux_split_upstream card s.
Definition api_add_watch (size count : option Z) (st : split_val) : watch_outcome split_val :=
  add_watch size count st.
Definition api_add_watch_upstream (size count : option Z) (st : split_val) : watch_outcome split_val :=
  add_watch_upstream size count st.
Definition api_abstract_min (l : list Z) : option Z := abstract_min l.
Definition api_abstract_max (l : list Z) : option Z := abstract_max l.

(** Contract-only builtins. *)

Definition api_interval_contract (mn mx : Z) : option (Z * Z) := interval_contract mn mx.
Definition api_float_interval_contract (p : fprec) (mn mx : fl p) : fcontract (prec_of p) (emax_of p) :=
  float_interval_contract (prec_of p) (emax_of p) mn mx.

(** The two constants are the upstream values (checked by computation). *)
Lemma pi_up_double_bits : flt_eqb (prec_of Double) (emax_of Double) (pi_up Double)
  (@B754_finite (prec_of Double) (emax_of Double) false 7074238485757952%positive (-51) eq_refl) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cos_sin_sec_double_bits : flt_eqb (prec_of Double) (emax_of Double) (cos_sin_sec Double)
  (@B754_finite (prec_of Double) (emax_of Double) false 7074238485757952%positive (-53) eq_refl) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cos_sin_sec_not_nan : forall p, flt_is_nan (prec_of p) (emax_of p) (cos_sin_sec p) = false.
Proof. intros []; vm_compute; reflexivity. Qed.

Theorem api_fmod_sound : forall p (fm : fl p -> fl p -> fl p) x y a c0,
  fmod_nan_spec fm -> fmod_abs_spec fm -> fmod_bound_spec fm ->
  fmod_neg_spec fm -> fmod_small_spec fm -> fmod_exact_spec fm ->
  wf x -> wf y -> gamma x a -> gamma y c0 ->
  gamma (api_fmod p fm x y) (fm a c0).
Proof.
  intros p fm x y a c0 FN FA FB FNg FS FE Hwx Hwy Ha Hc0.
  unfold api_fmod. apply fmod_gen_sound; assumption.
Qed.

Theorem api_sqrt_sound : forall p v x,
  wf v -> gamma v x ->
  gamma (api_sqrt p v)
    (flt_sqrt (prec_of p) (emax_of p) (prec_of_gt_1 p) (prec_of_lt_emax p) mode_NE x).
Proof.
  intros [] v x Hwf Hx; unfold api_sqrt, is_exact_prec;
    [apply FvalArith.sqrt_sound | apply FvalArith.sqrt_sound
    | apply FvalArith.sqrt_outward_sound | apply FvalArith.sqrt_outward_sound];
    assumption.
Qed.

(** Number of exported operations (single source of truth, checked by
    verify.sh against the extracted interface). *)
Definition api_exported_ops : Z := 35.
