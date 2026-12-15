From Stdlib Require Import ZArith Bool List.
From IvalVerified Require IvalSpec.
From GaugesVerified Require Import GaugesTypes GaugesBounds GaugesTransfer GaugesCexp.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Unified OCaml-extraction-friendly [GAUGES_CORE] API module                *)
(** Re-exports the bounds, value, gauge, state-accessor and transfer          *)
(** operations with clean non-dependent types (zero dependent casts, zero     *)
(** [Obj.magic], zero [assert false] in extracted OCaml).                     *)
(** ========================================================================= *)

(** ========================================================================= *)
(** 1. Bounds ([G.Bounds])                                                    *)
(** ========================================================================= *)

Definition api_gb_make (lo hi : option Z) : gbounds := mk_gb lo hi.

Definition api_gb_lo (b : gbounds) : option Z := gb_lo b.

Definition api_gb_hi (b : gbounds) : option Z := gb_hi b.

Definition api_gb_zero : gbounds := gb_zero.

Definition api_gb_singleton (n : Z) : gbounds := gb_singleton n.

Definition api_gb_inject_range (n1 n2 : Z) : gbounds := gb_inject_range n1 n2.

Definition api_gb_enlarge (i : Z) (b : gbounds) : gbounds := gb_enlarge i b.

Definition api_gb_equal (b1 b2 : gbounds) : bool := gb_equal b1 b2.

Definition api_gb_is_included (b1 b2 : gbounds) : bool := gb_is_included b1 b2.

Definition api_gb_delta (b1 b2 : gbounds) : gbounds := gb_delta b1 b2.

Definition api_gb_join (b1 b2 : gbounds) : gbounds := gb_join b1 b2.

Definition api_gb_add (b1 b2 : gbounds) : gbounds := gb_add b1 b2.

Definition api_gb_narrow (b1 b2 : gbounds) : option gbounds := gb_narrow b1 b2.

Definition api_gb_succ (b : gbounds) : gbounds := gb_succ b.

Definition api_gb_neg (b : gbounds) : gbounds := gb_neg b.

Definition api_gb_mul_ct (k : Z) (b : gbounds) : gbounds := gb_mul_ct k b.

Definition api_gb_mul (b1 b2 : gbounds) : gbounds := gb_mul b1 b2.

Definition api_gb_widen (threshold : option Z) (b1 b2 : gbounds) : gbounds :=
  gb_widen threshold b1 b2.

Definition api_gb_to_itv (b : gbounds) : IvalSpec.itv := gb_to_itv b.

Definition api_gb_from_itv (i : IvalSpec.itv) : gbounds := gb_from_itv i.

Definition api_gb_classify_sign (b : gbounds) : gb_sign := gb_classify_sign b.

Definition api_div_towards_minus_infty (x y : Z) : Z := div_towards_minus_infty x y.

Definition api_div_towards_plus_infty (x y : Z) : Z := div_towards_plus_infty x y.

Definition api_gb_backward_nb (b r : gbounds) : gbounds := gb_backward_nb b r.

(** ========================================================================= *)
(** 2. Values (an integer, or a pointer into one base)                        *)
(** ========================================================================= *)

Definition api_gv_make (base : base_id) (i : IvalSpec.itv) : gval := mk_gv base i.

Definition api_gv_base (v : gval) : base_id := gv_base v.

Definition api_gv_itv (v : gval) : IvalSpec.itv := gv_itv v.

Definition api_gv_of_int (z : Z) : gval := gv_of_int z.

Definition api_gv_of_itv (i : IvalSpec.itv) : gval := gv_of_itv i.

Definition api_gv_add (v1 v2 : gval) : option gval := gv_add v1 v2.

Definition api_gv_neg (v : gval) : option gval := gv_neg v.

Definition api_gv_scale (k : Z) (v : gval) : option gval := gv_scale k v.

Definition api_gv_shift (v : gval) (b : gbounds) : gval := gv_shift v b.

Definition api_gv_project_int (v : gval) : option Z := gv_project_int v.

(** ========================================================================= *)
(** 3. Gauges ([G.Gauge])                                                     *)
(** ========================================================================= *)

Definition api_gauge_make (ct : gval) (coeffs : list gbounds) : gauge :=
  mk_gauge ct coeffs.

Definition api_gauge_ct_part (g : gauge) : gval := g_ct g.

Definition api_gauge_coeffs (g : gauge) : list gbounds := g_coeffs g.

Definition api_gauge_ct (v : gval) : gauge := gauge_ct v.

Definition api_gauge_neg (g : gauge) : option gauge := gauge_neg g.

Definition api_gauge_mul_ct (k : Z) (g : gauge) : option gauge := gauge_mul_ct k g.

Definition api_gauge_mul (g1 g2 : gauge) : option gauge := gauge_mul g1 g2.

Definition api_gauge_add (g1 g2 : gauge) : option gauge := gauge_add g1 g2.

Definition api_gauge_sub (g1 g2 : gauge) : option gauge := gauge_sub g1 g2.

(** ========================================================================= *)
(** 4. States and their accessors                                             *)
(** ========================================================================= *)

Definition api_iter_precise (n : Z) : iter_info := PreciseIteration n.

Definition api_iter_multiple (nb : gbounds) (coeffs : list (base_id * gbounds)) : iter_info :=
  MultipleIterations nb (am_of_list coeffs).

Definition api_state_make (mv : list (base_id * gval))
    (loops : list (loop_id * iter_info)) : gstate :=
  mk_gs (am_of_list mv) loops.

Definition api_state_values (s : gstate) : list (base_id * gval) := am_to_list (gs_mv s).

Definition api_state_loops (s : gstate) : list (loop_id * iter_info) := gs_loops s.

Definition api_empty : gstate := g_empty.

Definition api_top (s : gstate) : gstate := g_top s.

Definition api_find_value (s : gstate) (b : base_id) : option gval :=
  am_find b (gs_mv s).

Definition api_coeffs_of (s : gstate) (b : base_id) : list gbounds :=
  coeffs_of b (gs_loops s).

Definition api_extract_gauge (s : gstate) (b : base_id) : option gauge :=
  g_extract_gauge s b.

Definition api_eval_gauge (s : gstate) (g : gauge) : gval := g_eval_gauge s g.

Definition api_store_gauge (b : base_id) (g : gauge) (s : gstate) : option gstate :=
  g_store_gauge b g s.

Definition api_kill_base (b : base_id) (s : gstate) : gstate := g_kill_base b s.

(** ========================================================================= *)
(** 5. Transfer functions                                                     *)
(** ========================================================================= *)

Definition api_config_make (signed_overflow unsigned_overflow : bool) (ptr_bits : Z)
  : gconfig :=
  mk_gconfig signed_overflow unsigned_overflow ptr_bits.

Definition api_config_default : gconfig := gconfig_default.

Definition api_typ_int (bits : Z) (signed : bool) : gtyp := GTInt bits signed.

Definition api_typ_ptr : gtyp := GTPtr.

Definition api_typ_other : gtyp := GTOther.

Definition api_exp_leaf (ty : gtyp) (o : option gval) : gexp := GELeaf ty o.

Definition api_exp_var (ty : gtyp) (o : option gval) (b : base_id) : gexp := GEVar ty o b.

Definition api_exp_cast (ty : gtyp) (o : option gval) (e : gexp) : gexp := GECast ty o e.

Definition api_exp_neg (ty : gtyp) (o : option gval) (e : gexp) : gexp := GENeg ty o e.

Definition api_exp_bin (ty : gtyp) (o : option gval) (op : gbinop) (e1 e2 : gexp) : gexp :=
  GEBin ty o op e1 e2.

Definition api_fits_in_type (cfg : gconfig) (s : gstate) (is_cast : bool) (ty : gtyp)
    (g : gauge) : option gauge :=
  g_fits_in_type cfg s is_cast ty g.

Definition api_fits_in_type_upstream (cfg : gconfig) (s : gstate) (is_cast : bool)
    (ty : gtyp) (g : gauge) : option gauge :=
  g_fits_in_type_upstream cfg s is_cast ty g.

Definition api_gauge_from_state_upstream (s : gstate) (b : base_id) : option gauge :=
  g_gauge_from_state_upstream s b.

Definition api_translate_exp (cfg : gconfig) (s : gstate) (e : gexp) : option gauge :=
  g_translate_exp cfg s e.

Definition api_translate_exp_upstream (cfg : gconfig) (s : gstate) (e : gexp)
  : option gauge :=
  g_translate_exp_upstream cfg s e.

Definition api_dest_var (b : base_id) : gdest := GDVar b.

Definition api_dest_bases (bs : list base_id) : gdest := GDBases bs.

Definition api_dest_top : gdest := GDTop.

Definition api_assign (cfg : gconfig) (s : gstate) (d : gdest) (e : gexp) : gstate :=
  g_assign cfg s d e.

Definition api_assign_upstream (cfg : gconfig) (s : gstate) (d : gdest) (e : gexp)
  : gstate :=
  g_assign_upstream cfg s d e.

Definition api_kill_list (bs : list base_id) (s : gstate) : gstate := g_kill_list bs s.

Definition api_eval_var (s : gstate) (b : base_id) : option gval := g_eval_var s b.

Definition api_backward_loop (s : gstate) (b : base_id) (v : gval) : gbackward :=
  g_backward_loop s b v.

Definition api_assume (s : gstate) (b : base_id) (v : gval) : option gstate :=
  g_assume s b v.

Definition api_bind_arg (b : base_id) (ov : option gval) (s : gstate) : gstate :=
  g_bind_arg b ov s.

Definition api_start_call (args : list (base_id * option gval)) : gstate :=
  g_start_call args.

(** ========================================================================= *)
(** 6. Top-level soundness wrappers                                           *)
(** ========================================================================= *)

Theorem api_empty_sound : forall env, gamma_gstate api_empty (mk_gcs env []).
Proof.
  intros env. apply g_empty_sound.
Qed.

Theorem api_translate_exp_sound : forall cfg s cs e g c,
  cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
  gamma_gstate s cs ->
  gexp_sem cfg (gc_env cs) e c ->
  api_translate_exp cfg s e = Some g ->
  wf_gauge g /\ gamma_gauge (gc_lams cs) g c.
Proof.
  intros cfg s cs e g c Hcfg Hwfs Hwfe Hg Hsem Ht. split.
  - exact (g_translate_exp_wf cfg s e g Hwfs Hwfe Ht).
  - exact (g_translate_exp_sound cfg s cs e g c Hcfg Hwfs Hwfe Hg Hsem Ht).
Qed.

Theorem api_assign_sound : forall cfg s cs d e env',
  cfg_wf cfg -> wf_gstate s -> gexp_wf e ->
  gamma_gstate s cs ->
  gdest_post cfg d e (gc_env cs) env' ->
  wf_gstate (api_assign cfg s d e) /\
  gamma_gstate (api_assign cfg s d e) (mk_gcs env' (gc_lams cs)).
Proof.
  intros cfg s cs d e env' Hcfg Hwfs Hwfe Hg Hpost. split.
  - exact (g_assign_wf cfg s d e Hwfs Hwfe).
  - exact (g_assign_sound cfg s cs d e env' Hcfg Hwfs Hwfe Hg Hpost).
Qed.

Theorem api_kill_list_sound : forall bs s cs env',
  wf_gstate s -> gamma_gstate s cs ->
  (forall x, ~ In x bs -> env' x = gc_env cs x) ->
  wf_gstate (api_kill_list bs s) /\
  gamma_gstate (api_kill_list bs s) (mk_gcs env' (gc_lams cs)).
Proof.
  intros bs s cs env' Hwfs Hg Henv. split.
  - exact (g_kill_list_wf bs s Hwfs).
  - exact (g_kill_list_sound bs s cs env' Hwfs Hg Henv).
Qed.

Theorem api_eval_var_sound : forall s cs b v,
  wf_gstate s -> gamma_gstate s cs ->
  api_eval_var s b = Some v ->
  wf_gv v /\ gamma_gv v (gc_env cs b).
Proof.
  intros s cs b v Hwfs Hg Hv. split.
  - exact (g_eval_var_wf s b v Hwfs Hv).
  - exact (g_eval_var_sound s cs b v Hwfs Hg Hv).
Qed.

Theorem api_backward_loop_sound : forall s cs b v,
  wf_gstate s -> wf_gv v -> NoDup (map fst (gs_loops s)) ->
  gamma_gstate s cs -> gamma_gv v (gc_env cs b) ->
  api_backward_loop s b v <> GBBottom /\
  (forall s', api_backward_loop s b v = GBReduced s' ->
              wf_gstate s' /\ gamma_gstate s' cs).
Proof.
  exact g_backward_loop_sound.
Qed.

Theorem api_assume_sound : forall s cs b v,
  wf_gstate s -> wf_gv v -> NoDup (map fst (gs_loops s)) ->
  gamma_gstate s cs -> gamma_gv v (gc_env cs b) ->
  exists s', api_assume s b v = Some s' /\ wf_gstate s' /\ gamma_gstate s' cs.
Proof.
  exact g_assume_sound.
Qed.

Theorem api_start_call_sound : forall args env,
  (forall b v, In (b, Some v) args -> wf_gv v /\ gamma_gv v (env b)) ->
  wf_gstate (api_start_call args) /\
  gamma_gstate (api_start_call args) (mk_gcs env []).
Proof.
  intros args env Hargs. split.
  - apply g_start_call_wf. intros b v Hin. exact (proj1 (Hargs b v Hin)).
  - exact (g_start_call_sound args env Hargs).
Qed.

(** ========================================================================= *)
(** 7. Lattice and loop lifecycle                                             *)
(** ========================================================================= *)

(** The wrappers of [GaugesLattice.v].  The [_upstream] variants are the
    faithful transcription of the source where it is not sound for the frozen
    concretization (kept for differential testing against live Frama-C); the
    unsuffixed ones are the verified versions. *)

From GaugesVerified Require Import GaugesLattice.

Definition api_enter_loop (l : loop_id) (s : gstate) : gstate := g_enter_loop l s.

Definition api_inc (s : gstate) : option gstate := g_inc s.

Definition api_leave_loop (l : loop_id) (s : gstate) : option gstate := g_leave_loop l s.

Definition api_join (s1 s2 : gstate) : option gstate := g_join s1 s2.

Definition api_join_upstream (s1 s2 : gstate) : option gstate := g_join_upstream s1 s2.

Definition api_is_included (s1 s2 : gstate) : bool := g_is_included s1 s2.

Definition api_widen (stmt : loop_id) (s1 s2 : gstate) : option gstate :=
  g_widen stmt s1 s2.

Definition api_widen_upstream (stmt : loop_id) (s1 s2 : gstate) : option gstate :=
  g_widen_upstream stmt s1 s2.

Definition api_narrow (s1 s2 : gstate) : gstate := g_narrow s1 s2.

Definition api_kill_bases (bs : list base_id) (s : gstate) : gstate := g_kill_bases bs s.

Theorem api_enter_loop_sound : forall l s env lams,
  wf_gstate s -> gamma_gstate s (mk_gcs env lams) ->
  wf_gstate (api_enter_loop l s) /\
  gamma_gstate (api_enter_loop l s) (mk_gcs env (0 :: lams)).
Proof.
  intros l s env lams Hwf Hg. split.
  - exact (g_enter_loop_wf l s Hwf).
  - exact (g_enter_loop_sound l s env lams Hg).
Qed.

Theorem api_inc_sound : forall s s' env lam lams,
  wf_gstate s -> api_inc s = Some s' ->
  gamma_gstate s (mk_gcs env (lam :: lams)) ->
  wf_gstate s' /\ gamma_gstate s' (mk_gcs env ((lam + 1) :: lams)).
Proof.
  intros s s' env lam lams Hwf Hi Hg. split.
  - exact (g_inc_wf s s' Hwf Hi).
  - exact (g_inc_sound s s' env lam lams Hwf Hi Hg).
Qed.

Theorem api_leave_loop_sound : forall l s s' env lam lams,
  wf_gstate s -> api_leave_loop l s = Some s' ->
  gamma_gstate s (mk_gcs env (lam :: lams)) ->
  wf_gstate s' /\ gamma_gstate s' (mk_gcs env lams).
Proof.
  intros l s s' env lam lams Hwf Hl Hg. split.
  - exact (g_leave_loop_wf l s s' Hwf Hl).
  - exact (g_leave_loop_sound l s s' env lam lams Hwf Hl Hg).
Qed.

Theorem api_join_sound : forall s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> api_join s1 s2 = Some s ->
  wf_gstate s /\
  (gamma_gstate s1 cs -> gamma_gstate s cs) /\
  (gamma_gstate s2 cs -> gamma_gstate s cs).
Proof.
  intros s1 s2 s cs Hw1 Hw2 Hj. split; [| split].
  - exact (g_join_wf s1 s2 s Hw1 Hw2 Hj).
  - exact (g_join_sound_l s1 s2 s cs Hw1 Hw2 Hj).
  - exact (g_join_sound_r s1 s2 s cs Hw1 Hw2 Hj).
Qed.

Theorem api_is_included_sound : forall s1 s2 cs,
  wf_gstate s1 -> wf_gstate s2 -> api_is_included s1 s2 = true ->
  gamma_gstate s1 cs -> gamma_gstate s2 cs.
Proof.
  exact g_is_included_sound.
Qed.

Theorem api_widen_sound : forall stmt s1 s2 s cs,
  wf_gstate s1 -> wf_gstate s2 -> api_widen stmt s1 s2 = Some s ->
  wf_gstate s /\
  (gamma_gstate s1 cs -> gamma_gstate s cs) /\
  (gamma_gstate s2 cs -> gamma_gstate s cs).
Proof.
  intros stmt s1 s2 s cs Hw1 Hw2 Hw. split; [| split].
  - exact (g_widen_wf stmt s1 s2 s Hw1 Hw2 Hw).
  - exact (g_widen_sound_l stmt s1 s2 s cs Hw1 Hw2 Hw).
  - exact (g_widen_sound_r stmt s1 s2 s cs Hw1 Hw2 Hw).
Qed.

Theorem api_narrow_sound : forall s1 s2 cs,
  wf_gstate s1 -> gamma_gstate s1 cs -> gamma_gstate s2 cs ->
  wf_gstate (api_narrow s1 s2) /\ gamma_gstate (api_narrow s1 s2) cs.
Proof.
  intros s1 s2 cs Hw G1 G2. split.
  - exact (g_narrow_wf s1 s2 Hw).
  - exact (g_narrow_sound s1 s2 cs G1 G2).
Qed.

Theorem api_kill_bases_sound : forall bs s env env' lams,
  wf_gstate s -> gamma_gstate s (mk_gcs env lams) ->
  (forall b, ~ In b bs -> env' b = env b) ->
  wf_gstate (api_kill_bases bs s) /\
  gamma_gstate (api_kill_bases bs s) (mk_gcs env' lams).
Proof.
  intros bs s env env' lams Hw Hg Henv. split.
  - exact (g_kill_bases_wf bs s Hw).
  - exact (g_kill_bases_sound bs s env env' lams Hw Hg Henv).
Qed.

(** The two upstream variants are not sound: the machine-checked
    counterexample of [GaugesLattice.v], restated on the API. *)
Theorem api_join_upstream_unsound :
  exists s1 s2 s cs,
    wf_gstate s1 /\ wf_gstate s2 /\
    api_join_upstream s1 s2 = Some s /\
    gamma_gstate s2 cs /\ ~ gamma_gstate s cs.
Proof.
  exact g_join_upstream_unsound.
Qed.

Theorem api_widen_upstream_unsound :
  exists stmt s1 s2 s cs,
    wf_gstate s1 /\ wf_gstate s2 /\
    api_widen_upstream stmt s1 s2 = Some s /\
    gamma_gstate s2 cs /\ ~ gamma_gstate s cs.
Proof.
  exact g_widen_upstream_unsound.
Qed.

(** ========================================================================= *)
(** 8. Checked loop-stack guards, absorbing-top state, and [gauge_cexp]       *)
(** ========================================================================= *)

Definition api_gauges_ext_top : gstate_ext := gauges_ext_top.
Definition api_gauges_ext_empty : gstate_ext := gauges_ext_empty.
Definition api_gauges_canon_state (s : gstate) : gstate := canon_gstate s.
Definition api_gauges_is_included_checked (s1 s2 : gstate_ext) : bool :=
  gauges_is_included_checked s1 s2.
Definition api_gauges_join_checked (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_join_checked s1 s2.
Definition api_gauges_widen_checked (stmt : loop_id) (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_widen_checked stmt s1 s2.
Definition api_gauges_narrow_checked (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_narrow_checked s1 s2.
Definition api_gauges_enter_loop_checked (lid : loop_id) (s : gstate_ext)
  : gstate_ext * bool :=
  gauges_enter_loop_checked lid s.
Definition api_gauges_leave_loop_checked (lid : loop_id) (s : gstate_ext) : gstate_ext :=
  gauges_leave_loop_checked lid s.
Definition api_gauges_inc_checked (s : gstate_ext) : gstate_ext :=
  gauges_inc_checked s.
Definition api_gauges_kill_bases_checked (bs : list base_id) (s : gstate_ext) : gstate_ext :=
  gauges_kill_bases_checked bs s.
Definition api_gauges_top_preserve_loops (s : gstate_ext) : gstate_ext :=
  gauges_top_preserve_loops s.
Definition api_gauges_eval_var_checked (s : gstate_ext) (b : base_id) : option gval :=
  gauges_eval_var_checked s b.
Definition api_gauges_assume_checked (s : gstate_ext) (b : base_id) (v : gval)
  : option gstate_ext :=
  gauges_assume_checked s b v.
Definition api_gauges_start_call_checked (args : list (base_id * option gval)) : gstate_ext :=
  gauges_start_call_checked args.
Definition api_gauges_gv_make_checked (is_weak : bool) (b : base_id) (i : IvalSpec.itv)
  : option gval :=
  gauges_gv_make_checked is_weak b i.
Definition api_gauges_translate_cexp (cfg : gconfig) (s : gstate) (ce : gauge_cexp)
  : option gauge :=
  gauges_translate_cexp cfg s ce.
Definition api_gauges_assign_cexp (cfg : gconfig) (s : gstate_ext) (d : gdest)
  (ce : gauge_cexp) : gstate_ext :=
  gauges_assign_cexp cfg s d ce.

Theorem api_gauges_enter_loop_checked_sound : forall lid s env lams,
  wf_gstate_ext s ->
  gamma_gstate_ext s (mk_gcs env lams) ->
  wf_gstate_ext (fst (api_gauges_enter_loop_checked lid s)) /\
  gamma_gstate_ext (fst (api_gauges_enter_loop_checked lid s)) (mk_gcs env (0 :: lams)).
Proof.
  intros lid s env lams Hwf Hg. split.
  - exact (gauges_enter_loop_checked_wf lid s Hwf).
  - exact (gauges_enter_loop_checked_sound lid s env lams Hg).
Qed.

Theorem api_gauges_leave_loop_checked_sound : forall lid s env lam lams,
  wf_gstate_ext s ->
  gamma_gstate_ext s (mk_gcs env (lam :: lams)) ->
  wf_gstate_ext (api_gauges_leave_loop_checked lid s) /\
  gamma_gstate_ext (api_gauges_leave_loop_checked lid s) (mk_gcs env lams).
Proof.
  intros lid s env lam lams Hwf Hg. split.
  - exact (gauges_leave_loop_checked_wf lid s Hwf).
  - exact (gauges_leave_loop_checked_sound lid s env lam lams Hwf Hg).
Qed.

Theorem api_gauges_translate_cexp_sound : forall cfg s cs ce g c,
  cfg_wf cfg -> wf_gstate s -> gauge_cexp_wf ce ->
  gamma_gstate s cs ->
  gexp_sem cfg (gc_env cs) (lower_gauge_cexp ce) c ->
  api_gauges_translate_cexp cfg s ce = Some g ->
  wf_gauge g /\ gamma_gauge (gc_lams cs) g c.
Proof.
  exact gauges_translate_cexp_sound.
Qed.

Theorem api_gauges_assign_cexp_sound : forall cfg s cs d ce env',
  cfg_wf cfg -> wf_gstate_ext s -> gauge_cexp_wf ce ->
  gamma_gstate_ext s cs ->
  gdest_post cfg d (lower_gauge_cexp ce) (gc_env cs) env' ->
  wf_gstate_ext (api_gauges_assign_cexp cfg s d ce) /\
  gamma_gstate_ext (api_gauges_assign_cexp cfg s d ce) (mk_gcs env' (gc_lams cs)).
Proof.
  exact gauges_assign_cexp_sound.
Qed.

(** ========================================================================= *)
(** 9. HptmapVerified hash-consing hooks & checked [_hc] entry points         *)
(** ========================================================================= *)

Definition api_mk_gauges_hc_hooks
    (mv_intern : ptree gval -> ptree gval)
    (mv_fast_eq : ptree gval -> ptree gval -> bool)
    (gv_fast_eq : gval -> gval -> bool)
    (mc_intern : ptree gbounds -> ptree gbounds)
    (mc_fast_eq : ptree gbounds -> ptree gbounds -> bool)
    (gb_fast_eq : gbounds -> gbounds -> bool)
  : gauges_hc_hooks :=
  mk_gauges_hc_hooks mv_intern mv_fast_eq gv_fast_eq mc_intern mc_fast_eq gb_fast_eq.

Definition api_gv_eqb (v1 v2 : gval) : bool := gv_eqb v1 v2.

Definition api_mc_cardinal (mc : amap gbounds) : nat := pt_cardinal mc.

Definition api_mc_to_list (mc : amap gbounds) : list (base_id * gbounds) := am_to_list mc.

Definition api_ps_empty : pset := ps_empty.

Definition api_ps_of_list_hc (intern : pset -> pset) (ks : list base_id) : pset :=
  ps_of_list_hc intern ks.

Definition api_gauges_is_included_checked_hc (h : gauges_hc_hooks)
    (s1 s2 : gstate_ext) : bool :=
  gauges_is_included_checked_hc h s1 s2.

Definition api_gauges_join_checked_hc (h : gauges_hc_hooks)
    (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_join_checked_hc h s1 s2.

Definition api_gauges_widen_checked_hc (h : gauges_hc_hooks) (stmt : loop_id)
    (s1 s2 : gstate_ext) : gstate_ext :=
  gauges_widen_checked_hc h stmt s1 s2.

Definition api_gauges_inc_checked_hc (h : gauges_hc_hooks) (s : gstate_ext) : gstate_ext :=
  gauges_inc_checked_hc h s.

Definition api_gauges_leave_loop_checked_hc (h : gauges_hc_hooks) (lid : loop_id)
    (s : gstate_ext) : gstate_ext :=
  gauges_leave_loop_checked_hc h lid s.

Definition api_gauges_kill_bases_checked_hc (h : gauges_hc_hooks) (bs : list base_id)
    (s : gstate_ext) : gstate_ext :=
  gauges_kill_bases_checked_hc h bs s.

Definition api_gauges_kill_pset_checked_hc (h : gauges_hc_hooks) (ks : pset)
    (s : gstate_ext) : gstate_ext :=
  gauges_kill_pset_checked_hc h ks s.

Definition api_gauges_start_call_checked_hc (h : gauges_hc_hooks)
    (args : list (base_id * option gval)) : gstate_ext :=
  gauges_start_call_checked_hc h args.

Definition api_gauges_assign_cexp_hc (h : gauges_hc_hooks) (cfg : gconfig)
    (s : gstate_ext) (d : gdest) (ce : gauge_cexp) : gstate_ext :=
  gauges_assign_cexp_hc h cfg s d ce.

Theorem api_gauges_is_included_checked_hc_sound : forall h s1 s2 cs,
  wf_gauges_hc_hooks h -> wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  api_gauges_is_included_checked_hc h s1 s2 = true ->
  gamma_gstate_ext s1 cs ->
  gamma_gstate_ext s2 cs.
Proof.
  intros h s1 s2 cs Hh H1 H2 Hinc Hg.
  unfold api_gauges_is_included_checked_hc in Hinc.
  rewrite (gauges_is_included_checked_hc_eq h s1 s2 Hh H1 H2) in Hinc.
  exact (gauges_is_included_checked_sound s1 s2 cs H1 H2 Hinc Hg).
Qed.

Theorem api_gauges_join_checked_hc_sound : forall h s1 s2 cs,
  wf_gauges_hc_hooks h -> wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (api_gauges_join_checked_hc h s1 s2) cs.
Proof.
  intros h s1 s2 cs Hh H1 H2 Hg.
  unfold api_gauges_join_checked_hc.
  rewrite (gauges_join_checked_hc_eq h s1 s2 Hh H1 H2).
  exact (gauges_join_checked_sound s1 s2 cs H1 H2 Hg).
Qed.

Theorem api_gauges_widen_checked_hc_sound : forall h stmt s1 s2 cs,
  wf_gauges_hc_hooks h -> wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (api_gauges_widen_checked_hc h stmt s1 s2) cs.
Proof.
  intros h stmt s1 s2 cs Hh H1 H2 Hg.
  unfold api_gauges_widen_checked_hc.
  rewrite (gauges_widen_checked_hc_eq h stmt s1 s2 Hh H1 H2).
  exact (gauges_widen_checked_sound stmt s1 s2 cs H1 H2 Hg).
Qed.

Theorem api_gauges_inc_checked_hc_sound : forall h s env lam lams,
  wf_gauges_hc_hooks h -> wf_gstate_ext s ->
  gamma_gstate_ext s (mk_gcs env (lam :: lams)) ->
  wf_gstate_ext (api_gauges_inc_checked_hc h s) /\
  gamma_gstate_ext (api_gauges_inc_checked_hc h s) (mk_gcs env ((lam + 1) :: lams)).
Proof.
  intros h s env lam lams Hh Hwf Hg.
  unfold api_gauges_inc_checked_hc.
  rewrite (gauges_inc_checked_hc_eq h s Hh Hwf). split.
  - exact (gauges_inc_checked_wf s Hwf).
  - exact (gauges_inc_checked_sound s env lam lams Hwf Hg).
Qed.

Theorem api_gauges_leave_loop_checked_hc_sound : forall h lid s env lam lams,
  wf_gauges_hc_hooks h -> wf_gstate_ext s ->
  gamma_gstate_ext s (mk_gcs env (lam :: lams)) ->
  wf_gstate_ext (api_gauges_leave_loop_checked_hc h lid s) /\
  gamma_gstate_ext (api_gauges_leave_loop_checked_hc h lid s) (mk_gcs env lams).
Proof.
  intros h lid s env lam lams Hh Hwf Hg.
  unfold api_gauges_leave_loop_checked_hc.
  rewrite (gauges_leave_loop_checked_hc_eq h lid s Hh Hwf). split.
  - exact (gauges_leave_loop_checked_wf lid s Hwf).
  - exact (gauges_leave_loop_checked_sound lid s env lam lams Hwf Hg).
Qed.

Theorem api_gauges_kill_pset_checked_hc_sound : forall h ks s cs env',
  wf_gauges_hc_hooks h -> wf_pset ks -> wf_gstate_ext s ->
  gamma_gstate_ext s cs ->
  (forall b', ps_mem b' ks = false -> env' b' = gc_env cs b') ->
  wf_gstate_ext (api_gauges_kill_pset_checked_hc h ks s) /\
  gamma_gstate_ext (api_gauges_kill_pset_checked_hc h ks s) (mk_gcs env' (gc_lams cs)).
Proof.
  exact gauges_kill_pset_checked_hc_sound.
Qed.

Theorem api_gauges_assign_cexp_hc_sound : forall h cfg s cs d ce env',
  wf_gauges_hc_hooks h ->
  cfg_wf cfg -> wf_gstate_ext s -> gauge_cexp_wf ce ->
  gamma_gstate_ext s cs ->
  gdest_post cfg d (lower_gauge_cexp ce) (gc_env cs) env' ->
  wf_gstate_ext (api_gauges_assign_cexp_hc h cfg s d ce) /\
  gamma_gstate_ext (api_gauges_assign_cexp_hc h cfg s d ce) (mk_gcs env' (gc_lams cs)).
Proof.
  intros h cfg s cs d ce env' Hh Hcfg Hwf Hce Hg Hpost.
  unfold api_gauges_assign_cexp_hc.
  rewrite (gauges_assign_cexp_hc_eq h cfg s d ce Hh Hwf).
  exact (gauges_assign_cexp_sound cfg s cs d ce env' Hcfg Hwf Hce Hg Hpost).
Qed.

(** ========================================================================= *)
(** 10. Frama-C-facing compositions of the checked entry points               *)
(** ========================================================================= *)

(** Join and widening that first apply the caller's equality test: when
    [eq s1 s2] holds the two states are the same and the result is [s1]. *)
Definition api_gauges_join_checked_hc_fast (h : gauges_hc_hooks)
    (eq : gstate_ext -> gstate_ext -> bool) (s1 s2 : gstate_ext) : gstate_ext :=
  if eq s1 s2 then s1 else gauges_join_checked_hc h s1 s2.

Definition api_gauges_widen_checked_hc_fast (h : gauges_hc_hooks)
    (eq : gstate_ext -> gstate_ext -> bool) (stmt : loop_id)
    (s1 s2 : gstate_ext) : gstate_ext :=
  if eq s1 s2 then s1 else gauges_widen_checked_hc h stmt s1 s2.

(** Assume a list of facts in order; [None] is bottom. *)
Fixpoint gauges_assume_list (s : gstate_ext) (facts : list (base_id * gval))
  : option gstate_ext :=
  match facts with
  | [] => Some s
  | (b, v) :: tl =>
      match gauges_assume_checked s b v with
      | None => None
      | Some s' => gauges_assume_list s' tl
      end
  end.

Definition api_gauges_assume_list (s : gstate_ext) (facts : list (base_id * gval))
  : option gstate_ext :=
  gauges_assume_list s facts.

(** Assume the facts of the valuation, then assign [ce] to [d]. *)
Definition api_gauges_assign_cexp_after_assume_hc (h : gauges_hc_hooks) (cfg : gconfig)
    (s : gstate_ext) (facts : list (base_id * gval)) (d : gdest) (ce : gauge_cexp)
  : option gstate_ext :=
  match gauges_assume_list s facts with
  | None => None
  | Some s' => Some (gauges_assign_cexp_hc h cfg s' d ce)
  end.

(** Value of a location that may not be a tracked variable: [None] when it is
    not one, or when the state holds nothing for it. *)
Definition api_gauges_eval_opt_var (s : gstate_ext) (ob : option base_id) : option gval :=
  match ob with
  | None => None
  | Some b => gauges_eval_var_checked s b
  end.

Theorem api_gauges_join_checked_hc_fast_sound : forall h eq s1 s2 cs,
  wf_gauges_hc_hooks h -> (forall a b, eq a b = true -> a = b) ->
  wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (api_gauges_join_checked_hc_fast h eq s1 s2) cs.
Proof.
  intros h eq s1 s2 cs Hh Heq H1 H2 Hg. unfold api_gauges_join_checked_hc_fast.
  destruct (eq s1 s2) eqn:E.
  - apply Heq in E. subst s2. destruct Hg as [Hg | Hg]; exact Hg.
  - exact (api_gauges_join_checked_hc_sound h s1 s2 cs Hh H1 H2 Hg).
Qed.

Theorem api_gauges_widen_checked_hc_fast_sound : forall h eq stmt s1 s2 cs,
  wf_gauges_hc_hooks h -> (forall a b, eq a b = true -> a = b) ->
  wf_gstate_ext s1 -> wf_gstate_ext s2 ->
  (gamma_gstate_ext s1 cs \/ gamma_gstate_ext s2 cs) ->
  gamma_gstate_ext (api_gauges_widen_checked_hc_fast h eq stmt s1 s2) cs.
Proof.
  intros h eq stmt s1 s2 cs Hh Heq H1 H2 Hg. unfold api_gauges_widen_checked_hc_fast.
  destruct (eq s1 s2) eqn:E.
  - apply Heq in E. subst s2. destruct Hg as [Hg | Hg]; exact Hg.
  - exact (api_gauges_widen_checked_hc_sound h stmt s1 s2 cs Hh H1 H2 Hg).
Qed.

Theorem api_gauges_assume_list_sound : forall facts s cs,
  wf_gstate_ext s -> gamma_gstate_ext s cs ->
  (forall b v, In (b, v) facts -> wf_gv v /\ gamma_gv v (gc_env cs b)) ->
  exists s', api_gauges_assume_list s facts = Some s' /\
             wf_gstate_ext s' /\ gamma_gstate_ext s' cs.
Proof.
  unfold api_gauges_assume_list.
  induction facts as [| [b v] tl IH]; intros s cs Hwf Hg Hf; simpl.
  - exists s. split; [reflexivity | split; assumption].
  - destruct (Hf b v (or_introl eq_refl)) as [Hwv Hgv].
    destruct (gauges_assume_checked_sound s cs b v Hwf Hwv Hg Hgv) as [s1 [E [Hwf1 Hg1]]].
    rewrite E. apply IH; [exact Hwf1 | exact Hg1 |].
    intros b' v' Hin. apply Hf. right. exact Hin.
Qed.

Theorem api_gauges_assign_cexp_after_assume_hc_sound : forall h cfg s cs facts d ce env',
  wf_gauges_hc_hooks h -> cfg_wf cfg -> wf_gstate_ext s -> gauge_cexp_wf ce ->
  gamma_gstate_ext s cs ->
  (forall b v, In (b, v) facts -> wf_gv v /\ gamma_gv v (gc_env cs b)) ->
  gdest_post cfg d (lower_gauge_cexp ce) (gc_env cs) env' ->
  exists s', api_gauges_assign_cexp_after_assume_hc h cfg s facts d ce = Some s' /\
    wf_gstate_ext s' /\ gamma_gstate_ext s' (mk_gcs env' (gc_lams cs)).
Proof.
  intros h cfg s cs facts d ce env' Hh Hcfg Hwf Hce Hg Hf Hpost.
  destruct (api_gauges_assume_list_sound facts s cs Hwf Hg Hf) as [s1 [E [Hwf1 Hg1]]].
  unfold api_gauges_assume_list in E.
  unfold api_gauges_assign_cexp_after_assume_hc. rewrite E.
  eexists. split; [reflexivity |].
  exact (api_gauges_assign_cexp_hc_sound h cfg s1 cs d ce env' Hh Hcfg Hwf1 Hce Hg1 Hpost).
Qed.

Theorem api_gauges_eval_opt_var_sound : forall s cs ob v,
  wf_gstate_ext s -> gamma_gstate_ext s cs ->
  api_gauges_eval_opt_var s ob = Some v ->
  exists b, ob = Some b /\ wf_gv v /\ gamma_gv v (gc_env cs b).
Proof.
  intros s cs [b|] v Hwf Hg Hv; [| discriminate].
  exists b. split; [reflexivity |].
  destruct s as [| gs]; [discriminate |].
  destruct Hwf as [Hwfg _].
  exact (api_eval_var_sound gs cs b v Hwfg Hg Hv).
Qed.
