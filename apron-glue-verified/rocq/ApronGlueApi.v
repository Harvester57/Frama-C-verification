(** * ApronGlueApi: flat OCaml-extraction-friendly API surface for [ApronGlue_core].

    Exposes verified integer-range/wrapping helpers, C-to-Apron expression and
    constraint lowering, interval truncation and Cvalue/Interval reduction,
    environment-reconciled [BoxManager] Apron domain transfers, and
    [Locations_product] / [Context_product] operations for OCaml extraction
    into [extracted/apron_glue_core_rocq.{ml,mli}]. *)

From Stdlib Require Import ZArith Bool List.
From IvalVerified Require IvalSpec IvalLattice.
From ApronGlueVerified Require Import
  ApronTypes ApronTranslate ApronDomain ApronBoxManager LocationsContextProduct.

Import ListNotations.
Open Scope Z_scope.

(** 1. Ranges, wrapping, and overflow configuration *)
Definition api_apron_mk_range (bits : Z) (signed is_bool : bool) : int_range :=
  mk_int_range bits signed is_bool.

Definition api_apron_mk_cfg (warn_signed warn_unsigned : bool) : overflow_cfg :=
  mk_overflow_cfg warn_signed warn_unsigned.

Definition api_apron_default_cfg : overflow_cfg := default_overflow_cfg.

Definition api_apron_range_inf (r : int_range) : Z := range_inf r.
Definition api_apron_range_sup (r : int_range) : Z := range_sup r.
Definition api_apron_range_size (r : int_range) : Z := range_size r.
Definition api_apron_range_inclusion (r1 r2 : int_range) : bool := range_inclusion r1 r2.
Definition api_apron_c99_wrap (r : int_range) (v : Z) : Z := c99_wrap r v.

(** 2. Translation, reduction, coercion, constraint lowering, truncation, Cvalue reducer *)
Definition api_apron_reduce
    (vr : var_ranges_t) (eval_fn : eval_fn_t) (te : apron_texpr) (r : int_range) : apron_texpr :=
  reduce_fixed vr eval_fn te r.

Definition api_apron_coerce
    (cfg : overflow_cfg) (cast : bool) (vr : var_ranges_t)
    (eval_fn : eval_fn_t) (r : int_range) (te : apron_texpr) : apron_texpr :=
  coerce_fixed cfg cast vr eval_fn r te.

Definition api_apron_translate_expr
    (cfg : overflow_cfg) (vr : var_ranges_t) (eval_fn : eval_fn_t)
    (oracle_fn : oracle_fn_t) (e : c_exp) : option apron_texpr :=
  translate_expr_fixed cfg vr eval_fn oracle_fn e.

Definition api_apron_constraint_expr
    (cfg : overflow_cfg) (vr : var_ranges_t) (eval_fn : eval_fn_t)
    (oracle_fn : oracle_fn_t) (e : c_exp) (positive : bool) : option apron_tcons :=
  constraint_expr_fixed cfg vr eval_fn oracle_fn e positive.

Definition api_apron_truncate_interval
    (cfg : overflow_cfg) (r : int_range) (iv : apron_itv) : apron_itv :=
  truncate_interval_fixed cfg r iv.

Definition api_apron_ival_to_aitv (o : IvalSpec.or_bottom IvalSpec.itv) : apron_itv :=
  ival_to_apron_itv_fixed o.

Definition api_apron_aitv_to_ival (iv : apron_itv) : IvalSpec.or_bottom IvalSpec.itv :=
  apron_itv_to_ival_fixed iv.

Definition api_apron_reduce_itv
    (cval_itv : IvalSpec.itv) (apron_opt : option IvalSpec.itv)
    : IvalSpec.or_bottom (IvalSpec.itv * IvalSpec.itv) :=
  reduce_apron_itv_fixed cval_itv apron_opt.

(** 3. BoxManager Apron domain glue operations *)
Definition api_apron_box_top (e : env_t) : box_state := box_top e.
Definition api_apron_box_bottom (e : env_t) : box_state := box_bottom e.
Definition api_apron_box_env (s : box_state) : env_t := box_env s.
Definition api_apron_box_is_bottom (s : box_state) : bool := box_is_bottom s.
Definition api_apron_box_bound (s : box_state) (te : apron_texpr) : apron_itv :=
  box_bound_texpr s te.
Definition api_apron_box_compare (s1 s2 : box_state) : comparison := box_compare s1 s2.

Definition api_apron_is_included (s1 s2 : box_state) : bool :=
  apron_is_included_fixed box_manager s1 s2.

Definition api_apron_join (s1 s2 : box_state) : box_state :=
  apron_join_fixed box_manager s1 s2.

Definition api_apron_widen (s1 s2 : box_state) : box_state :=
  apron_widen_fixed box_manager s1 s2.

Definition api_apron_narrow (s1 s2 : box_state) : IvalSpec.or_bottom box_state :=
  apron_narrow_fixed box_manager s1 s2.

Definition api_apron_enter_scope (vars : list var_id) (s : box_state) : box_state :=
  apron_enter_scope_fixed box_manager vars s.

Definition api_apron_leave_scope (vars : list var_id) (s : box_state) : box_state :=
  apron_leave_scope_fixed box_manager vars s.

Definition api_apron_kill_location (lb : loc_bases) (s : box_state) : box_state :=
  apron_kill_location box_manager lb s.

Definition api_apron_logic_assign (lb : loc_bases) (s : box_state) : box_state :=
  apron_logic_assign box_manager lb s.

Definition api_apron_update
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (reduced : list (c_exp * apron_itv)) (s : box_state) : IvalSpec.or_bottom box_state :=
  apron_update_fixed box_manager cfg vr oracle_fn reduced s.

Definition api_apron_assign
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (lv : c_lval) (lb : loc_bases) (rhs : c_exp) (s : box_state)
    : IvalSpec.or_bottom box_state :=
  apron_assign_fixed box_manager cfg vr oracle_fn lv lb rhs s.

Definition api_apron_assume
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (cond : c_exp) (positive : bool) (s : box_state)
    : IvalSpec.or_bottom box_state :=
  apron_assume_fixed box_manager cfg vr oracle_fn cond positive s.

Definition api_apron_start_call
    (cfg : overflow_cfg) (vr : var_ranges_t) (oracle_fn : oracle_fn_t)
    (args : list call_arg) (s : box_state) : IvalSpec.or_bottom box_state :=
  apron_start_call_fixed box_manager cfg vr oracle_fn args s.

Definition api_apron_finalize_call
    (leaving_formals : list var_id) (post : box_state) : IvalSpec.or_bottom box_state :=
  apron_finalize_call_fixed box_manager leaving_formals post.

Definition api_apron_memexec_overwrite
    (bases : list var_id) (on_s by_s : box_state) : box_state :=
  apron_memexec_overwrite box_manager bases on_s by_s.

(** 4. Context_product and Locations_product executable API *)
Definition api_ctx_prod_top : simple_ctx * simple_ctx :=
  ctx_prod_top simple_ctx_abs simple_ctx_abs.

Definition api_ctx_prod_narrow (p1 p2 : simple_ctx * simple_ctx)
    : IvalSpec.or_bottom (simple_ctx * simple_ctx) :=
  ctx_prod_narrow simple_ctx_abs simple_ctx_abs p1 p2.

Definition api_loc_prod_size_checked (p : simple_loc * simple_loc)
    : IvalSpec.or_bottom z_or_top :=
  loc_prod_size_checked simple_loc_abs simple_loc_abs p.

Definition api_loc_prod_is_volatile (p : simple_loc * simple_loc) : bool :=
  loc_prod_is_volatile simple_loc_abs simple_loc_abs p.

Definition api_loc_prod_assume_no_overlap (partial : bool)
    (p1 p2 : simple_loc * simple_loc)
    : eva_truth ((simple_loc * simple_loc) * (simple_loc * simple_loc)) :=
  loc_prod_assume_no_overlap simple_loc_abs simple_loc_abs partial p1 p2.

Definition api_loc_prod_assume_valid_loc (fw bf : bool)
    (p : simple_loc * simple_loc) : eva_truth (simple_loc * simple_loc) :=
  loc_prod_assume_valid_loc simple_loc_abs simple_loc_abs fw bf p.

Definition api_loc_prod_to_value (p : simple_loc * simple_loc)
    : IvalSpec.or_bottom IvalSpec.itv :=
  loc_prod_to_value (mk_val_abs IvalSpec.itv IvalLattice.narrow)
                    simple_loc_abs simple_loc_abs p.
