(** * LogicEvalExtApi: the extracted interface of LogicEvalExt_core.

    Every [api_*] definition is an operation of the verified model or of
    the transcription of upstream it is compared with ([_upstream]).  The
    floating-point operations are on [double] ([FvalVerified] [Double]);
    reals are rationals. *)

From Stdlib Require Import ZArith QArith List Bool.
From IvalVerified Require IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From LogicEvalExtVerified Require Import
  ExtCommon FloatReal Lifetime EvalOpUnder Labels SpecExt.
Import ListNotations.
Open Scope Z_scope.

Definition dprec : Z := prec_of Double.
Definition demax : Z := emax_of Double.
Definition dfval : Type := fval dprec demax.

(** Floating-point classification and reduction *)
Definition api_is_finite (v : dfval) : status := a_is_finite dprec demax v.
Definition api_is_infinite (v : dfval) : status := a_is_infinite dprec demax v.
Definition api_is_nan (v : dfval) : status := a_is_nan dprec demax v.
Definition api_is_plus_infinity (v : dfval) : status := a_is_plus_infinity dprec demax v.
Definition api_is_minus_infinity (v : dfval) : status := a_is_minus_infinity dprec demax v.
Definition api_reduce_is_finite (positive : bool) (v : dfval) : or_bottom dfval :=
  reduce_is_finite dprec demax (prec_of_gt_1 Double) (prec_of_lt_emax Double) positive v.
Definition api_reduce_is_nan (positive : bool) (v : dfval) : or_bottom dfval :=
  reduce_is_nan dprec demax positive v.

(** Reals *)
Definition api_q (num den : Z) : Q := Qmake num (Z.to_pos den).
Definition api_r_range (lo hi : option Q) : ritv := RItv lo hi.
Definition api_r_mem (r : ritv) (q : Q) : bool :=
  match r with
  | RBot => false
  | RItv lo hi =>
      match lo with None => true | Some l => Qle_bool l q end &&
      match hi with None => true | Some h => Qle_bool q h end
  end.
Definition api_r_add (a b : ritv) : ritv := r_add a b.
Definition api_r_sub (a b : ritv) : ritv := r_sub a b.
Definition api_r_neg (a : ritv) : ritv := r_neg a.
Definition api_r_scale (c : Q) (a : ritv) : ritv := r_scale c a.
Definition api_r_divc (a : ritv) (c : Q) : ritv := r_divc a c.
Definition api_r_min (a b : ritv) : ritv := r_min a b.
Definition api_r_max (a b : ritv) : ritv := r_max a b.
Definition api_r_abs (a : ritv) : ritv := r_abs a.
Definition api_r_cmp (r : rrel) (a b : ritv) : status := r_cmp r a b.
Definition api_qmin (a b : Q) : Q := qmin a b.
Definition api_qmax (a b : Q) : Q := qmax a b.
Definition api_qabs (a : Q) : Q := qabs a.
Definition api_qle (a b : Q) : bool := Qle_bool a b.
Definition api_qeq (a b : Q) : bool := Qeq_bool a b.

(** [\max] / [\min] over an integer range *)
Definition api_ceval (e : rexpr) (i : Z) : option Q := FloatReal.ceval e i.
Definition api_aeval (lo hi : Z) (e : rexpr) : nval := FloatReal.aeval false lo hi e.
Definition api_extremum (lo hi : Z) (e : rexpr) : option nval := extremum_fixed lo hi e.
Definition api_extremum_upstream (lo hi : Z) (e : rexpr) : option nval := extremum_upstream lo hi e.
Definition api_cmax (e : rexpr) (lo hi : Z) : option Q := cmax e lo hi.

(** Lifetime *)
Definition api_itv_single (z : Z) : IvalSpec.itv := IvalSpec.inject_singleton z.
Definition api_itv_range (lo hi : option Z) : IvalSpec.itv := IvalSpec.inject_range lo hi.
Definition api_itv_mem (z : Z) (t : IvalSpec.itv) : bool := IvalSpec.mem z t.
Definition api_freeable (a : astate) (p : aptr) : status := freeable_fixed a p.
Definition api_freeable_upstream (a : astate) (p : aptr) : status := freeable_upstream a p.
Definition api_allocable (a : astate) (bs : list Z) : status := allocable_fixed a bs.
Definition api_fresh (old here : astate) (b : Z) : status := fresh_fixed old here b.
Definition api_initialized (bs : list abyte) : status := a_initialized bs.
Definition api_dangling (bs : list abyte) : status := a_dangling bs.
Definition api_reduce_initialized (bs : list abyte) : option (list abyte) := map_opt reduce_byte_init bs.
Definition api_reduce_dangling (bs : list abyte) : option (list abyte) := map_opt reduce_byte_dangling bs.
Definition api_apply_frees (a : astate) (bs : list Z) : astate := apply_frees a bs.

(** Under-approximation of a read *)
Definition api_under (om : offsetmap) (mn mx modu size : Z) : list Z := under_fixed om mn mx modu size.
Definition api_under_upstream (om : offsetmap) (mn mx modu size : Z) : list Z :=
  under_upstream om mn mx modu size.

(** Labels and loops *)
Definition api_aeval_at (a : aenv) (here : label) (t : term) : option IvalSpec.itv := Labels.aeval a here t.
Definition api_ceval_at (c : cenv) (here : label) (t : term) : option Z := Labels.ceval c here t.
Definition api_le_at (a : aenv) (t1 t2 : term) : status := eval_le_at a t1 t2.
Definition api_havoc (a : amem) (cells : list Z) : amem := havoc a cells.

(** Behaviors and specifications *)
Definition api_active_behaviors (assumes : list status) : list bool := active_behaviors assumes.
Definition api_behavior_clause (a p : status) : status := behavior_clause_status a p.
Definition api_per_behavior_upstream (a p : status) : status := per_behavior_status_upstream a p.
Definition api_for_behavior (a p : status) : status := for_behavior_annot a p.
Definition api_for_behavior_upstream (a p : status) : status := for_behavior_annot_upstream a p.
Definition api_use_spec_post (e : status) (assigns_verified : bool) : consolidated :=
  consolidate (use_spec_post e assigns_verified).
Definition api_use_spec_post_upstream (e : status) (assigns_verified : bool) : consolidated :=
  consolidate (use_spec_post_upstream e assigns_verified).
Definition api_check_from (under over stated : list Z) (deps : Z -> list Z) : status :=
  check_from under over stated deps.
Definition api_check_from_upstream (under over stated : list Z) (deps : Z -> list Z) : status :=
  check_from_upstream under over stated deps.
Definition api_result_after_from (t : rtype) (from_vals : list rval) : rval := result_after_from t from_vals.

(** Status connectives *)
Definition api_st_implies (a p : status) : status := st_implies a p.
Definition api_st_not (s : status) : status := st_not s.
