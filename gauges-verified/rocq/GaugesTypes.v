From Stdlib Require Import ZArith Lia Bool List.
From HptmapVerified Require Export HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From IvalVerified Require IvalSpec IvalLattice IvalArith.
From CvalueVerified Require CvalTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Frozen core types, concretization and primitive operations of Gauges_core *)
(** (Phase 0).  Mirrors module [G] of Frama-C 34.0~beta                       *)
(** [src/plugins/eva/domains/gauges/gauges_domain.ml].                        *)
(**                                                                           *)
(** This file holds definitions only (plus a handful of trivial lemmas).      *)
(** Soundness of the primitives is proved in [GaugesBounds.v]; the loop       *)
(** lifecycle and the lattice live in [GaugesLattice.v]; expression           *)
(** translation, assignment and backward reduction live in                    *)
(** [GaugesTransfer.v].  All constructors are non-dependent so that           *)
(** extraction yields no [Obj.magic] and no [assert false].                   *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Identifiers                                                            *)
(** ------------------------------------------------------------------------- *)

(** A loop is identified by the statement id of its head ([stmt.sid]). *)
Definition loop_id : Type := Z.

(** Bases are the bases of [CvalueVerified]: [0] is NULL, so a value based on
    [0] is a plain integer and any other base is the address of a variable. *)
Definition base_id : Type := CvalTypes.base_id.
Definition base_null : base_id := CvalTypes.base_null.

(** ------------------------------------------------------------------------- *)
(** 2. Canonical Patricia maps keyed by bases ([Hptmap.Make (Base)] upstream) *)
(** ------------------------------------------------------------------------- *)

(** Backed by [HptmapVerified] canonical big-endian Patricia trees ([ptree]).
    A missing key means "top" in [MV] and "coefficient zero" in [MC]. *)
Definition amap (A : Type) : Type := ptree A.

Definition am_empty {A : Type} : amap A := pt_empty.

Definition am_find {A : Type} (b : base_id) (m : amap A) : option A :=
  pt_find b m.

Definition am_remove_hc {A : Type} (intern : ptree A -> ptree A)
    (b : base_id) (m : amap A) : amap A :=
  pt_remove_hc intern b m.

Definition am_remove {A : Type} (b : base_id) (m : amap A) : amap A :=
  pt_remove b m.

Definition am_add_hc {A : Type} (intern : ptree A -> ptree A)
    (b : base_id) (v : A) (m : amap A) : amap A :=
  pt_add_hc intern b v m.

Definition am_add {A : Type} (b : base_id) (v : A) (m : amap A) : amap A :=
  pt_add b v m.

Definition am_mem {A : Type} (b : base_id) (m : amap A) : bool :=
  pt_mem b m.

Definition am_of_list_hc {A : Type} (intern : ptree A -> ptree A)
    (l : list (base_id * A)) : amap A :=
  pt_of_list_hc intern l.

Definition am_of_list {A : Type} (l : list (base_id * A)) : amap A :=
  pt_of_list l.

Definition am_to_list {A : Type} (m : amap A) : list (base_id * A) :=
  pt_to_list m.

Definition am_wf {A : Type} (P : A -> Prop) (m : amap A) : Prop :=
  wf_ptree m /\ forall b v, am_find b m = Some v -> P v.

(** ------------------------------------------------------------------------- *)
(** 3. Bounds ([G.Bounds]): an interval with optional infinite ends           *)
(** ------------------------------------------------------------------------- *)

(** [gb_lo = None] is minus infinity, [gb_hi = None] is plus infinity. *)
Record gbounds : Type := mk_gb {
  gb_lo : option Z;
  gb_hi : option Z
}.

Definition gamma_gb (b : gbounds) (z : Z) : Prop :=
  IvalSpec.bound_le (gb_lo b) z /\ IvalSpec.bound_ge (gb_hi b) z.

Definition wf_gb (b : gbounds) : Prop :=
  match gb_lo b, gb_hi b with
  | Some l, Some h => l <= h
  | _, _ => Logic.True
  end.

(** Bounds of a number of loop iterations: a finite, non-negative lower end. *)
Definition wf_nb (b : gbounds) : Prop :=
  wf_gb b /\
  match gb_lo b with
  | Some l => 0 <= l
  | None => Logic.False
  end.

Definition opt2 {A : Type} (f : A -> A -> A) (o1 o2 : option A) : option A :=
  match o1, o2 with
  | Some a, Some b => Some (f a b)
  | _, _ => None
  end.

Definition opt_z_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Definition gb_zero : gbounds := mk_gb (Some 0) (Some 0).

Definition gb_singleton (n : Z) : gbounds := mk_gb (Some n) (Some n).

Definition gb_inject_range (n1 n2 : Z) : gbounds :=
  mk_gb (Some (Z.min n1 n2)) (Some (Z.max n1 n2)).

Definition gb_enlarge (i : Z) (b : gbounds) : gbounds :=
  mk_gb (option_map (Z.min i) (gb_lo b)) (option_map (Z.max i) (gb_hi b)).

Definition gb_lift (fmin fmax : Z -> Z -> Z) (b1 b2 : gbounds) : gbounds :=
  mk_gb (opt2 fmin (gb_lo b1) (gb_lo b2)) (opt2 fmax (gb_hi b1) (gb_hi b2)).

Definition gb_equal (b1 b2 : gbounds) : bool :=
  opt_z_eqb (gb_lo b1) (gb_lo b2) && opt_z_eqb (gb_hi b1) (gb_hi b2).

Definition gb_is_included (b1 b2 : gbounds) : bool :=
  (match gb_lo b1, gb_lo b2 with
   | _, None => true
   | None, Some _ => false
   | Some x, Some y => Z.leb y x
   end)
  &&
  (match gb_hi b1, gb_hi b2 with
   | _, None => true
   | None, Some _ => false
   | Some x, Some y => Z.leb x y
   end).

(** [gb_delta i1 i2]: how much the ends of [i2] have moved from those of [i1],
    reordered ([Bounds.delta]). *)
Definition gb_delta (i1 i2 : gbounds) : gbounds :=
  let dmin := opt2 Z.sub (gb_lo i2) (gb_lo i1) in
  let dmax := opt2 Z.sub (gb_hi i2) (gb_hi i1) in
  mk_gb (opt2 Z.min dmin dmax) (opt2 Z.max dmin dmax).

Definition gb_join : gbounds -> gbounds -> gbounds := gb_lift Z.min Z.max.
Definition gb_add : gbounds -> gbounds -> gbounds := gb_lift Z.add Z.add.

(** [None] is bottom. *)
Definition gb_narrow (b1 b2 : gbounds) : option gbounds :=
  let lo :=
    match gb_lo b1, gb_lo b2 with
    | Some x, Some y => Some (Z.max x y)
    | None, o => o
    | o, None => o
    end in
  let hi :=
    match gb_hi b1, gb_hi b2 with
    | Some x, Some y => Some (Z.min x y)
    | None, o => o
    | o, None => o
    end in
  match lo, hi with
  | Some l, Some h => if Z.ltb h l then None else Some (mk_gb lo hi)
  | _, _ => Some (mk_gb lo hi)
  end.

Definition gb_succ (b : gbounds) : gbounds :=
  mk_gb (option_map Z.succ (gb_lo b)) (option_map Z.succ (gb_hi b)).

Definition gb_neg (b : gbounds) : gbounds :=
  mk_gb (option_map Z.opp (gb_hi b)) (option_map Z.opp (gb_lo b)).

Definition gb_mul_ct (k : Z) (b : gbounds) : gbounds :=
  if Z.leb k 0
  then mk_gb (option_map (Z.mul k) (gb_hi b)) (option_map (Z.mul k) (gb_lo b))
  else mk_gb (option_map (Z.mul k) (gb_lo b)) (option_map (Z.mul k) (gb_hi b)).

(** Product of an infinite end with a finite one: zero stays zero. *)
Definition gb_mul_inf (o : option Z) : option Z :=
  match o with
  | None => None
  | Some i => if Z.eqb i 0 then Some i else None
  end.

Definition gb_mul (b1 b2 : gbounds) : gbounds :=
  let mulmin :=
    match gb_lo b1 with
    | None => mk_gb (gb_mul_inf (gb_hi b2)) (gb_mul_inf (gb_lo b2))
    | Some m => gb_mul_ct m b2
    end in
  let mulmax :=
    match gb_hi b1 with
    | None => mk_gb (gb_mul_inf (gb_lo b2)) (gb_mul_inf (gb_hi b2))
    | Some m => gb_mul_ct m b2
    end in
  gb_join mulmin mulmax.

(** [Bounds.widen]: an unstable end goes to infinity, or to [threshold] for the
    upper end when one is given.  Does not assume [gb_is_included b1 b2]. *)
Definition gb_widen (threshold : option Z) (b1 b2 : gbounds) : gbounds :=
  let widen_unstable_min (o1 o2 : option Z) : option Z :=
    if opt_z_eqb o1 o2 then o1 else None in
  let widen_unstable_max (o1 o2 : option Z) : option Z :=
    match threshold with
    | None => widen_unstable_min o1 o2
    | Some n =>
        match o1, o2 with
        | Some i1, Some i2 =>
            if Z.eqb i1 i2 then o1
            else if Z.leb i1 n && Z.leb i2 n then Some n
            else None
        | _, _ => None
        end
    end in
  mk_gb (widen_unstable_min (gb_lo b1) (gb_lo b2))
        (widen_unstable_max (gb_hi b1) (gb_hi b2)).

Definition gb_to_itv (b : gbounds) : IvalSpec.itv :=
  IvalSpec.inject_range (gb_lo b) (gb_hi b).

Definition gb_from_itv (i : IvalSpec.itv) : gbounds :=
  mk_gb (IvalSpec.min i) (IvalSpec.max i).

Inductive gb_sign : Type :=
| GSContainsZero
| GSPositive (mn : Z) (mx : option Z)
| GSNegative (mn : option Z) (mx : Z).

Definition gb_classify_sign (b : gbounds) : gb_sign :=
  match gb_lo b, gb_hi b with
  | None, None => GSContainsZero
  | Some mn, Some mx =>
      if Z.gtb mn 0 then GSPositive mn (Some mx)
      else if Z.ltb mx 0 then GSNegative (Some mn) mx
      else GSContainsZero
  | Some mn, None =>
      if Z.gtb mn 0 then GSPositive mn None else GSContainsZero
  | None, Some mx =>
      if Z.ltb mx 0 then GSNegative None mx else GSContainsZero
  end.

(** [Z.ediv] of Zarith is [IvalSpec.ediv_eucl]. *)
Definition div_towards_minus_infty (x y : Z) : Z :=
  if Z.gtb y 0 then IvalSpec.ediv_eucl x y
  else IvalSpec.ediv_eucl (- x) (- y).

Definition div_towards_plus_infty (x y : Z) : Z :=
  if Z.ltb y 0 then IvalSpec.ediv_eucl x y
  else IvalSpec.ediv_eucl (- x) (- y).

(** [Bounds.backward_nb ~b ~r]: the numbers [n] of steps, each in [b], whose
    sum can land in [r].  Upstream never returns bottom here. *)
Definition gb_backward_nb (b r : gbounds) : gbounds :=
  let nb_max :=
    match gb_classify_sign b with
    | GSContainsZero => None
    | GSPositive minb _ =>
        match gb_hi r with
        | None => None
        | Some maxr =>
            if Z.gtb maxr 0 then Some (div_towards_minus_infty maxr minb)
            else Some 0
        end
    | GSNegative _ maxb =>
        match gb_lo r with
        | None => None
        | Some minr =>
            if Z.ltb minr 0 then Some (div_towards_minus_infty minr maxb)
            else Some 0
        end
    end in
  let nb_min :=
    match gb_classify_sign r with
    | GSContainsZero => Some 0
    | GSPositive minr _ =>
        match gb_hi b with
        | None => Some 0
        | Some maxb =>
            if Z.gtb maxb 0 then Some (div_towards_plus_infty minr maxb)
            else None
        end
    | GSNegative _ maxr =>
        match gb_lo b with
        | None => Some 0
        | Some minb =>
            if Z.ltb minb 0 then Some (div_towards_plus_infty maxr minb)
            else None
        end
    end in
  mk_gb nb_min nb_max.

(** ------------------------------------------------------------------------- *)
(** 4. Values ([Cvalue.V] restricted by invariant 2 of [MV])                  *)
(** ------------------------------------------------------------------------- *)

(** Upstream keeps in [MV] a [Cvalue.V.t] that is an integer or a pointer into
    a single base, with an integer offset.  We keep exactly that shape: one
    base and one non-empty integer congruence interval of [IvalVerified]. *)
Record gval : Type := mk_gv {
  gv_base : base_id;
  gv_itv : IvalSpec.itv
}.

Definition wf_gv (v : gval) : Prop := IvalSpec.wf (gv_itv v).

(** A concrete value: a base and an integer (byte) offset.  [(0, z)] is the
    integer [z]. *)
Definition gconc : Type := (base_id * Z)%type.

Definition gamma_gv (v : gval) (c : gconc) : Prop :=
  fst c = gv_base v /\ IvalSpec.gamma (gv_itv v) (snd c).

Definition gv_of_int (z : Z) : gval := mk_gv base_null (IvalSpec.inject_singleton z).

Definition gv_of_itv (i : IvalSpec.itv) : gval := mk_gv base_null i.

(** The same value as a [CvalueVerified] abstract value. *)
Definition gv_to_cval (v : gval) : CvalTypes.cval :=
  CvalTypes.CVMap [(gv_base v, CvalTypes.ITop (gv_itv v))].

(** [Cvalue.V.add_untyped ~factor:1]: defined when at most one side is a
    pointer.  [None] is upstream's [Untranslatable] (via [sanitize_v]). *)
Definition gv_add (v1 v2 : gval) : option gval :=
  if Z.eqb (gv_base v1) base_null
  then Some (mk_gv (gv_base v2) (IvalArith.add (gv_itv v1) (gv_itv v2)))
  else if Z.eqb (gv_base v2) base_null
  then Some (mk_gv (gv_base v1) (IvalArith.add (gv_itv v1) (gv_itv v2)))
  else None.

(** [on_cvalue_ival Ival.neg_int]: integers only. *)
Definition gv_neg (v : gval) : option gval :=
  if Z.eqb (gv_base v) base_null
  then Some (mk_gv base_null (IvalArith.neg (gv_itv v)))
  else None.

(** [on_cvalue_ival (Ival.mul (Ival.inject_singleton k))]: integers only. *)
Definition gv_scale (k : Z) (v : gval) : option gval :=
  if Z.eqb (gv_base v) base_null
  then Some (mk_gv base_null (IvalArith.scale k (gv_itv v)))
  else None.

(** Adding an integer range keeps the base. *)
Definition gv_shift (v : gval) (b : gbounds) : gval :=
  mk_gv (gv_base v) (IvalArith.add (gv_itv v) (gb_to_itv b)).

(** [Ival.project_int (Cvalue.V.project_ival v)]. *)
Definition gv_project_int (v : gval) : option Z :=
  if Z.eqb (gv_base v) base_null
  then match IvalSpec.min (gv_itv v), IvalSpec.max (gv_itv v) with
       | Some a, Some b => if Z.eqb a b then Some a else None
       | _, _ => None
       end
  else None.

Definition gc_add (c1 c2 : gconc) : gconc :=
  (if Z.eqb (fst c1) base_null then fst c2 else fst c1, snd c1 + snd c2).

Definition gc_neg (c : gconc) : gconc := (fst c, - snd c).

Definition gc_scale (k : Z) (c : gconc) : gconc := (fst c, k * snd c).

(** ------------------------------------------------------------------------- *)
(** 4b. Parametric hash-consing and O(1) fast-equality hooks                  *)
(** ------------------------------------------------------------------------- *)

Record gauges_hc_hooks : Type := mk_gauges_hc_hooks {
  gh_mv_intern : ptree gval -> ptree gval;
  gh_mv_fast_eq : ptree gval -> ptree gval -> bool;
  gh_gv_fast_eq : gval -> gval -> bool;
  gh_mc_intern : ptree gbounds -> ptree gbounds;
  gh_mc_fast_eq : ptree gbounds -> ptree gbounds -> bool;
  gh_gb_fast_eq : gbounds -> gbounds -> bool
}.

Definition wf_gauges_hc_hooks (h : gauges_hc_hooks) : Prop :=
  (forall t, gh_mv_intern h t = t) /\
  (forall a b, gh_mv_fast_eq h a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall a b, gh_gv_fast_eq h a b = true -> a = b) /\
  (forall t, gh_mc_intern h t = t) /\
  (forall a b, gh_mc_fast_eq h a b = true -> forall k, pt_find k a = pt_find k b) /\
  (forall a b, gh_gb_fast_eq h a b = true -> a = b).

Definition gauges_hc_hooks_default : gauges_hc_hooks :=
  mk_gauges_hc_hooks
    (fun x => x) (fun _ _ => false) (fun _ _ => false)
    (fun x => x) (fun _ _ => false) (fun _ _ => false).

Lemma wf_gauges_hc_hooks_default : wf_gauges_hc_hooks gauges_hc_hooks_default.
Proof.
  repeat split; try reflexivity; intros; discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. States                                                                 *)
(** ------------------------------------------------------------------------- *)

(** [PreciseIteration n]: exactly [n] iterations of the loop have elapsed and
    no slope is known yet.  [MultipleIterations nb coeffs]: the number of
    elapsed iterations lies in [nb], and during one iteration a base [b] moves
    by an amount in [coeffs b] (missing: zero). *)
Inductive iter_info : Type :=
| PreciseIteration (n : Z)
| MultipleIterations (nb : gbounds) (coeffs : amap gbounds).

(** The loops are listed innermost first. *)
Record gstate : Type := mk_gs {
  gs_mv : amap gval;
  gs_loops : list (loop_id * iter_info)
}.

Definition wf_iter_info (ii : iter_info) : Prop :=
  match ii with
  | PreciseIteration n => 0 <= n
  | MultipleIterations nb coeffs => wf_nb nb /\ am_wf wf_gb coeffs
  end.

Definition wf_gstate (s : gstate) : Prop :=
  am_wf wf_gv (gs_mv s) /\
  Forall (fun sl => wf_iter_info (snd sl)) (gs_loops s).

(** Coefficient of [b] for one loop, and the bounds of its counter. *)
Definition coeff_of (b : base_id) (ii : iter_info) : gbounds :=
  match ii with
  | PreciseIteration _ => gb_zero
  | MultipleIterations _ coeffs =>
      match am_find b coeffs with
      | Some c => c
      | None => gb_zero
      end
  end.

Definition nb_of (ii : iter_info) : gbounds :=
  match ii with
  | PreciseIteration n => gb_singleton n
  | MultipleIterations nb _ => nb
  end.

Definition coeffs_of (b : base_id) (l : list (loop_id * iter_info)) : list gbounds :=
  map (fun sl => coeff_of b (snd sl)) l.

(** ------------------------------------------------------------------------- *)
(** 6. Gauges ([G.Gauge]): a value plus one coefficient per loop              *)
(** ------------------------------------------------------------------------- *)

(** Coefficients are listed innermost loop first; a missing tail is zero. *)
Record gauge : Type := mk_gauge {
  g_ct : gval;
  g_coeffs : list gbounds
}.

Definition wf_gauge (g : gauge) : Prop :=
  wf_gv (g_ct g) /\ Forall wf_gb (g_coeffs g).

(** ------------------------------------------------------------------------- *)
(** 7. Concrete states and concretization                                     *)
(** ------------------------------------------------------------------------- *)

(** A concrete state: the value of every base, and one ghost counter per
    enclosing loop (innermost first) counting its elapsed iterations. *)
Record gcstate : Type := mk_gcs {
  gc_env : base_id -> gconc;
  gc_lams : list Z
}.

(** [in_scaled lam c d]: [d] is a possible total displacement after [lam]
    iterations when each iteration moves by an amount in [c].  It is NOT
    "[d = k * lam] for one [k] in [c]": increments 1 then 2 give 3 after two
    iterations.  With an infinite end the first clause still forces a zero
    displacement after zero iterations (this is [gb_mul_inf]). *)
Definition in_scaled (lam : Z) (c : gbounds) (d : Z) : Prop :=
  (lam = 0 -> d = 0) /\
  (match gb_lo c with Some m => lam * m <= d | None => Logic.True end) /\
  (match gb_hi c with Some m => d <= lam * m | None => Logic.True end).

Definition gamma_lam (ii : iter_info) (lam : Z) : Prop :=
  0 <= lam /\ gamma_gb (nb_of ii) lam.

Definition sum_list (l : list Z) : Z := fold_right Z.add 0 l.

(** One displacement per counter; a missing coefficient is zero. *)
Fixpoint disp_ok (cs : list gbounds) (lams ds : list Z) : Prop :=
  match lams, ds with
  | [], [] => Logic.True
  | lam :: lq, d :: dq => in_scaled lam (hd gb_zero cs) d /\ disp_ok (tl cs) lq dq
  | _, _ => Logic.False
  end.

Definition gamma_gauge (lams : list Z) (g : gauge) (c : gconc) : Prop :=
  exists c0 ds,
    gamma_gv (g_ct g) (fst c, c0) /\
    disp_ok (g_coeffs g) lams ds /\
    snd c = c0 + sum_list ds.

Definition gamma_loops (l : list (loop_id * iter_info)) (lams : list Z) : Prop :=
  Forall2 (fun sl lam => gamma_lam (snd sl) lam) l lams.

(** Relational concretization: every tracked base is its constant part plus
    one displacement per enclosing loop. *)
Definition gamma_gstate (s : gstate) (cs : gcstate) : Prop :=
  gamma_loops (gs_loops s) (gc_lams cs) /\
  forall b v,
    am_find b (gs_mv s) = Some v ->
    gamma_gauge (gc_lams cs) (mk_gauge v (coeffs_of b (gs_loops s))) (gc_env cs b).

Definition env_set (env : base_id -> gconc) (b : base_id) (c : gconc) : base_id -> gconc :=
  fun b' => if Z.eqb b' b then c else env b'.

(** ------------------------------------------------------------------------- *)
(** 8. Gauge operations ([G.Gauge])                                           *)
(** ------------------------------------------------------------------------- *)

(** [Gauge.map2]: assumes [f x 0 = x]; the longer tail is kept. *)
Fixpoint coeffs_map2 (f : gbounds -> gbounds -> gbounds) (l1 l2 : list gbounds) : list gbounds :=
  match l1, l2 with
  | [], l => l
  | l, [] => l
  | b1 :: q1, b2 :: q2 => f b1 b2 :: coeffs_map2 f q1 q2
  end.

Definition gauge_ct (v : gval) : gauge := mk_gauge v [].

Definition gauge_neg (g : gauge) : option gauge :=
  match gv_neg (g_ct g) with
  | Some v => Some (mk_gauge v (map gb_neg (g_coeffs g)))
  | None => None
  end.

Definition gauge_mul_ct (k : Z) (g : gauge) : option gauge :=
  match gv_scale k (g_ct g) with
  | Some v => Some (mk_gauge v (map (gb_mul_ct k) (g_coeffs g)))
  | None => None
  end.

(** Multiplication by a constant, or give up. *)
Definition gauge_mul (g1 g2 : gauge) : option gauge :=
  match g_coeffs g1 with
  | [] =>
      match gv_project_int (g_ct g1) with
      | Some k => gauge_mul_ct k g2
      | None => None
      end
  | _ :: _ =>
      match g_coeffs g2 with
      | [] =>
          match gv_project_int (g_ct g2) with
          | Some k => gauge_mul_ct k g1
          | None => None
          end
      | _ :: _ => None
      end
  end.

Definition gauge_add (g1 g2 : gauge) : option gauge :=
  match gv_add (g_ct g1) (g_ct g2) with
  | Some v => Some (mk_gauge v (coeffs_map2 gb_add (g_coeffs g1) (g_coeffs g2)))
  | None => None
  end.

Definition gauge_sub (g1 g2 : gauge) : option gauge :=
  match gauge_neg g2 with
  | Some n => gauge_add g1 n
  | None => None
  end.

(** ------------------------------------------------------------------------- *)
(** 9. State accessors                                                        *)
(** ------------------------------------------------------------------------- *)

Definition g_empty : gstate := mk_gs am_empty [].

(** [G.top]: forget every value and slope but keep the loop stack. *)
Definition g_top (s : gstate) : gstate :=
  mk_gs am_empty
    (map (fun sl =>
            match snd sl with
            | PreciseIteration _ => sl
            | MultipleIterations nb _ => (fst sl, MultipleIterations nb am_empty)
            end)
         (gs_loops s)).

(** [G.extract_gauge]: one coefficient per loop of the state.  Upstream's
    [gauge_from_state] truncates the list at the first loop whose map has no
    binding for [b]; the verified domain always uses the total version. *)
Definition g_extract_gauge (s : gstate) (b : base_id) : option gauge :=
  match am_find b (gs_mv s) with
  | Some v => Some (mk_gauge v (coeffs_of b (gs_loops s)))
  | None => None
  end.

(** Shift contributed by the loops: sum of [coeff * nb] ([G.eval_gauge]). *)
Fixpoint g_eval_shift (l : list (loop_id * iter_info)) (cs : list gbounds) : gbounds :=
  match l, cs with
  | _, [] => gb_zero
  | [], _ :: _ => gb_zero
  | (_, ii) :: q, c :: qc => gb_add (gb_mul c (nb_of ii)) (g_eval_shift q qc)
  end.

Definition g_eval_gauge (s : gstate) (g : gauge) : gval :=
  gv_shift (g_ct g) (g_eval_shift (gs_loops s) (g_coeffs g)).

(** [G.store_gauge]: bind [b] to the gauge.  Upstream asserts that the
    coefficient facing a [PreciseIteration] loop is zero; here a non-zero one
    makes the store fail ([None]). *)
Fixpoint g_store_coeffs_hc (h : gauges_hc_hooks) (b : base_id)
    (l : list (loop_id * iter_info)) (cs : list gbounds)
  : option (list (loop_id * iter_info)) :=
  match l with
  | [] => Some []
  | (s, ii) :: q =>
      let c := hd gb_zero cs in
      match g_store_coeffs_hc h b q (tl cs) with
      | None => None
      | Some q' =>
          match ii with
          | PreciseIteration _ =>
              if gb_equal c gb_zero then Some ((s, ii) :: q') else None
          | MultipleIterations nb coeffs =>
              Some ((s, MultipleIterations nb (am_add_hc (gh_mc_intern h) b c coeffs)) :: q')
          end
      end
  end.

Definition g_store_coeffs (b : base_id) (l : list (loop_id * iter_info)) (cs : list gbounds)
  : option (list (loop_id * iter_info)) :=
  g_store_coeffs_hc gauges_hc_hooks_default b l cs.

Definition g_store_gauge_hc (h : gauges_hc_hooks) (b : base_id) (g : gauge) (s : gstate)
  : option gstate :=
  match g_store_coeffs_hc h b (gs_loops s) (g_coeffs g) with
  | Some l => Some (mk_gs (am_add_hc (gh_mv_intern h) b (g_ct g) (gs_mv s)) l)
  | None => None
  end.

Definition g_store_gauge (b : base_id) (g : gauge) (s : gstate) : option gstate :=
  g_store_gauge_hc gauges_hc_hooks_default b g s.

(** [G.kill_base] (the [tracked_variable] test is the caller's business). *)
Definition g_kill_base_hc (h : gauges_hc_hooks) (b : base_id) (s : gstate) : gstate :=
  mk_gs (am_remove_hc (gh_mv_intern h) b (gs_mv s))
    (map (fun sl =>
            match snd sl with
            | PreciseIteration _ => sl
            | MultipleIterations nb coeffs =>
                (fst sl, MultipleIterations nb (am_remove_hc (gh_mc_intern h) b coeffs))
            end)
         (gs_loops s)).

Definition g_kill_base (b : base_id) (s : gstate) : gstate :=
  g_kill_base_hc gauges_hc_hooks_default b s.

(** Shape-based bulk removal over a Patricia set of bases (skips unchanged
    subtrees in O(1) via [pt_diff_with_shape_hc]). *)
Definition g_kill_pset_hc (h : gauges_hc_hooks) (ks : pset) (s : gstate) : gstate :=
  mk_gs (pt_diff_with_shape_hc (gh_mv_intern h) ks (gs_mv s))
    (map (fun sl =>
            match snd sl with
            | PreciseIteration _ => sl
            | MultipleIterations nb coeffs =>
                (fst sl, MultipleIterations nb
                   (pt_diff_with_shape_hc (gh_mc_intern h) ks coeffs))
            end)
         (gs_loops s)).

Definition g_kill_pset (ks : pset) (s : gstate) : gstate :=
  g_kill_pset_hc gauges_hc_hooks_default ks s.

(** ------------------------------------------------------------------------- *)
(** 10. Elementary facts shared by every proof file                           *)
(** ------------------------------------------------------------------------- *)

Lemma am_wf_ptree : forall (A : Type) (P : A -> Prop) (m : amap A),
  am_wf P m -> wf_ptree m.
Proof.
  intros A P m [H _]. exact H.
Qed.

Lemma am_wf_val : forall (A : Type) (P : A -> Prop) (m : amap A) b v,
  am_wf P m -> am_find b m = Some v -> P v.
Proof.
  intros A P m b v [_ H]. exact (H b v).
Qed.

Lemma am_find_empty : forall (A : Type) b, am_find b (@am_empty A) = None.
Proof.
  reflexivity.
Qed.

Lemma am_wf_empty : forall (A : Type) (P : A -> Prop), am_wf P am_empty.
Proof.
  intros A P. split; [constructor | intros b v H; discriminate H].
Qed.

Lemma am_find_add_hc_same : forall (A : Type) (intern : ptree A -> ptree A) b (v : A) m,
  (forall x, intern x = x) -> wf_ptree m ->
  am_find b (am_add_hc intern b v m) = Some v.
Proof.
  intros A intern b v m Hintern Hwf.
  unfold am_find, am_add_hc. rewrite pt_find_add_hc; try assumption.
  rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma am_find_add_hc_other : forall (A : Type) (intern : ptree A -> ptree A) b b' (v : A) m,
  (forall x, intern x = x) -> wf_ptree m ->
  b' <> b -> am_find b' (am_add_hc intern b v m) = am_find b' m.
Proof.
  intros A intern b b' v m Hintern Hwf Hne.
  unfold am_find, am_add_hc. rewrite pt_find_add_hc; try assumption.
  destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
Qed.

Lemma am_find_remove_hc_same : forall (A : Type) (intern : ptree A -> ptree A) b (m : amap A),
  (forall x, intern x = x) -> wf_ptree m ->
  am_find b (am_remove_hc intern b m) = None.
Proof.
  intros A intern b m Hintern Hwf.
  unfold am_find, am_remove_hc. rewrite pt_find_remove_hc; try assumption.
  rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma am_find_remove_hc_other : forall (A : Type) (intern : ptree A -> ptree A) b b' (m : amap A),
  (forall x, intern x = x) -> wf_ptree m ->
  b' <> b -> am_find b' (am_remove_hc intern b m) = am_find b' m.
Proof.
  intros A intern b b' m Hintern Hwf Hne.
  unfold am_find, am_remove_hc. rewrite pt_find_remove_hc; try assumption.
  destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
Qed.

Lemma am_find_add_same : forall (A : Type) b (v : A) m,
  wf_ptree m -> am_find b (am_add b v m) = Some v.
Proof.
  intros A b v m Hwf. apply am_find_add_hc_same; [auto | exact Hwf].
Qed.

Lemma am_find_add_other : forall (A : Type) b b' (v : A) m,
  wf_ptree m -> b' <> b -> am_find b' (am_add b v m) = am_find b' m.
Proof.
  intros A b b' v m Hwf Hne. apply am_find_add_hc_other; [auto | exact Hwf | exact Hne].
Qed.

Lemma am_find_remove_same : forall (A : Type) b (m : amap A),
  wf_ptree m -> am_find b (am_remove b m) = None.
Proof.
  intros A b m Hwf. apply am_find_remove_hc_same; [auto | exact Hwf].
Qed.

Lemma am_find_remove_other : forall (A : Type) b b' (m : amap A),
  wf_ptree m -> b' <> b -> am_find b' (am_remove b m) = am_find b' m.
Proof.
  intros A b b' m Hwf Hne. apply am_find_remove_hc_other; [auto | exact Hwf | exact Hne].
Qed.

Lemma am_add_hc_eq : forall (A : Type) (intern : ptree A -> ptree A) b (v : A) m,
  (forall x, intern x = x) -> wf_ptree m ->
  am_add_hc intern b v m = am_add b v m.
Proof.
  intros A intern b v m Hintern Hwf.
  apply wf_ptree_canonical.
  - apply wf_pt_add_hc; assumption.
  - apply wf_pt_add; assumption.
  - intro k. unfold am_add_hc, am_add.
    rewrite pt_find_add_hc, pt_find_add; try assumption. reflexivity.
Qed.

Lemma am_remove_hc_eq : forall (A : Type) (intern : ptree A -> ptree A) b (m : amap A),
  (forall x, intern x = x) -> wf_ptree m ->
  am_remove_hc intern b m = am_remove b m.
Proof.
  intros A intern b m Hintern Hwf.
  apply wf_ptree_canonical.
  - apply wf_pt_remove_hc; assumption.
  - apply wf_pt_remove; assumption.
  - intro k. unfold am_remove_hc, am_remove.
    rewrite pt_find_remove_hc, pt_find_remove; try assumption. reflexivity.
Qed.

Lemma pt_inter_with_shape_hc_spec : forall {A B : Type} (intern : ptree B -> ptree B)
    (shape : ptree A) (t : ptree B),
  (forall x, intern x = x) ->
  wf_ptree shape -> wf_ptree t ->
  wf_ptree (pt_inter_with_shape_hc intern shape t) /\
  forall k, pt_find k (pt_inter_with_shape_hc intern shape t) =
            match pt_find k shape with Some _ => pt_find k t | None => None end.
Proof.
  intros A B intern shape t Hintern Hs Ht. unfold pt_inter_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                             (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b)
                             shape t) /\
                 forall k, pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                             (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b)
                             shape t) =
                           merge_spec (fun _ _ => None) (fun _ _ => None) (fun _ _ b => Some b)
                             k (pt_find k shape) (pt_find k t)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |]. intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k shape), (pt_find k t); reflexivity.
Qed.

Lemma pt_diff_with_shape_hc_spec : forall {A B : Type} (intern : ptree B -> ptree B)
    (shape : ptree A) (t : ptree B),
  (forall x, intern x = x) ->
  wf_ptree shape -> wf_ptree t ->
  wf_ptree (pt_diff_with_shape_hc intern shape t) /\
  forall k, pt_find k (pt_diff_with_shape_hc intern shape t) =
            match pt_find k shape with Some _ => None | None => pt_find k t end.
Proof.
  intros A B intern shape t Hintern Hs Ht. unfold pt_diff_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                             (fun _ => Empty) (fun x => x) (fun _ _ _ => None)
                             shape t) /\
                 forall k, pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                             (fun _ => Empty) (fun x => x) (fun _ _ _ => None)
                             shape t) =
                           merge_spec (fun _ _ => None) (fun _ v => Some v) (fun _ _ _ => None)
                             k (pt_find k shape) (pt_find k t)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x Hx. split; [exact Hx |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hwf Hfind].
  split; [exact Hwf |]. intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k shape), (pt_find k t); reflexivity.
Qed.

Lemma g_store_coeffs_hc_eq : forall h b l cs,
  wf_gauges_hc_hooks h ->
  Forall (fun sl => wf_iter_info (snd sl)) l ->
  g_store_coeffs_hc h b l cs = g_store_coeffs b l cs.
Proof.
  intros h b l. induction l as [| [lid ii] q IH]; intros cs Hh Wl;
    unfold g_store_coeffs in *; cbn [g_store_coeffs_hc]; [reflexivity |].
  inversion Wl as [| ? ? Wii Wq]; subst.
  rewrite (IH (tl cs) Hh Wq).
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b q (tl cs)) as [q'|]; [| reflexivity].
  destruct ii as [n | nb coeffs]; [reflexivity |].
  cbn [snd wf_iter_info] in Wii. destruct Wii as [_ [Hwf _]].
  destruct Hh as [_ [_ [_ [Hmc _]]]].
  rewrite (am_add_hc_eq _ _ b (hd gb_zero cs) coeffs Hmc Hwf). reflexivity.
Qed.

Lemma g_store_gauge_hc_eq : forall h b g s,
  wf_gauges_hc_hooks h -> wf_gstate s ->
  g_store_gauge_hc h b g s = g_store_gauge b g s.
Proof.
  intros h b g s Hh [[Hmv _] Hloops].
  unfold g_store_gauge, g_store_gauge_hc.
  rewrite (g_store_coeffs_hc_eq h b (gs_loops s) (g_coeffs g) Hh Hloops).
  unfold g_store_coeffs.
  destruct (g_store_coeffs_hc gauges_hc_hooks_default b (gs_loops s) (g_coeffs g)) as [l|]; [| reflexivity].
  destruct Hh as [Hmv_i _].
  rewrite (am_add_hc_eq _ _ b (g_ct g) (gs_mv s) Hmv_i Hmv). reflexivity.
Qed.

Lemma g_kill_base_hc_eq : forall h b s,
  wf_gauges_hc_hooks h -> wf_gstate s ->
  g_kill_base_hc h b s = g_kill_base b s.
Proof.
  intros h b s Hh [[Hmv _] Hloops].
  destruct Hh as [Hmv_i [_ [_ [Hmc_i _]]]].
  unfold g_kill_base, g_kill_base_hc. f_equal.
  - apply am_remove_hc_eq; assumption.
  - apply map_ext_in. intros [lid [n | nb coeffs]] Hin; [reflexivity |].
    rewrite Forall_forall in Hloops. specialize (Hloops (lid, MultipleIterations nb coeffs) Hin).
    cbn [snd wf_iter_info] in Hloops. destruct Hloops as [_ [Hwf _]].
    cbn [fst snd]. f_equal. f_equal. apply am_remove_hc_eq; assumption.
Qed.

Lemma g_kill_pset_hc_eq : forall h ks s,
  wf_gauges_hc_hooks h -> wf_pset ks -> wf_gstate s ->
  g_kill_pset_hc h ks s = g_kill_pset ks s.
Proof.
  intros h ks s Hh Hks [[Hmv _] Hloops].
  destruct Hh as [Hmv_i [_ [_ [Hmc_i _]]]].
  unfold g_kill_pset, g_kill_pset_hc.
  cbn [gh_mv_intern gh_mc_intern gauges_hc_hooks_default]. f_equal.
  - apply wf_ptree_canonical.
    + exact (proj1 (pt_diff_with_shape_hc_spec _ ks (gs_mv s) Hmv_i Hks Hmv)).
    + exact (proj1 (pt_diff_with_shape_hc_spec (fun x => x) ks (gs_mv s) (fun _ => eq_refl) Hks Hmv)).
    + intro k.
      rewrite (proj2 (pt_diff_with_shape_hc_spec _ ks (gs_mv s) Hmv_i Hks Hmv) k).
      rewrite (proj2 (pt_diff_with_shape_hc_spec (fun x => x) ks (gs_mv s) (fun _ => eq_refl) Hks Hmv) k).
      reflexivity.
  - apply map_ext_in. intros [lid [n | nb coeffs]] Hin; [reflexivity |].
    rewrite Forall_forall in Hloops. specialize (Hloops (lid, MultipleIterations nb coeffs) Hin).
    cbn [snd wf_iter_info] in Hloops. destruct Hloops as [_ [Hwf _]].
    cbn [fst snd]. f_equal. f_equal.
    apply wf_ptree_canonical.
    + exact (proj1 (pt_diff_with_shape_hc_spec _ ks coeffs Hmc_i Hks Hwf)).
    + exact (proj1 (pt_diff_with_shape_hc_spec (fun x => x) ks coeffs (fun _ => eq_refl) Hks Hwf)).
    + intro k.
      rewrite (proj2 (pt_diff_with_shape_hc_spec _ ks coeffs Hmc_i Hks Hwf) k).
      rewrite (proj2 (pt_diff_with_shape_hc_spec (fun x => x) ks coeffs (fun _ => eq_refl) Hks Hwf) k).
      reflexivity.
Qed.

Lemma gamma_loops_length : forall l lams,
  gamma_loops l lams -> length l = length lams.
Proof.
  intros l lams H. induction H; simpl; congruence.
Qed.

Lemma g_empty_wf : wf_gstate g_empty.
Proof.
  split.
  - apply am_wf_empty.
  - constructor.
Qed.

Lemma g_empty_sound : forall env, gamma_gstate g_empty (mk_gcs env []).
Proof.
  intros env. split.
  - constructor.
  - intros b v H. discriminate H.
Qed.
