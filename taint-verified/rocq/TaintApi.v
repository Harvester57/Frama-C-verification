(** * TaintApi: OCaml-extraction API of [Taint_core].

    Re-exports every operation of [TaintZone], [TaintTypes], [TaintState],
    [TaintDomain], [TaintEngineHooks], and [TaintCexp] (plus faithful
    [_upstream] models for Part E differential testing) under the frozen name
    [api_<op>].  All types are non-dependent, so OCaml extraction yields plain
    OCaml with zero [Obj.magic] and zero [assert false]. *)

From Stdlib Require Import ZArith List Bool.
From HptmapVerified Require Import HptTree HptTreeOps HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LmapBitwise.
From TaintVerified Require Import TaintTypes.
From TaintVerified Require TaintState TaintDomain TaintEngineHooks TaintCexp.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Taint lattice (5 operations)                                              *)
(** ========================================================================= *)

Definition api_taint_leb (t1 t2 : taint_kind) : bool := taint_leb t1 t2.
Definition api_taint_eqb (t1 t2 : taint_kind) : bool := taint_eqb t1 t2.
Definition api_taint_join (t1 t2 : taint_kind) : taint_kind := taint_join t1 t2.
Definition api_taint_meet (t1 t2 : taint_kind) : taint_kind := taint_meet t1 t2.
Definition api_taint_lat_ops : lat_ops taint_kind := taint_lat_ops.

(** ========================================================================= *)
(** Bit-granular taint maps over LmapBitwise (11 operations)                  *)
(** ========================================================================= *)

Definition api_tlmb_empty : taint_lmb := tlmb_empty.
Definition api_tlmb_top : taint_lmb := tlmb_top.
Definition api_tlmb_bottom : taint_lmb := tlmb_bottom.
Definition api_tlmb_find (env : model_env) (m : taint_lmb) (z : tzone) : taint_kind :=
  tlmb_find env m z.
Definition api_tlmb_add_binding (env : model_env) (exact : bool)
  (m : taint_lmb) (z : tzone) (t : taint_kind) : taint_lmb :=
  tlmb_add_binding env exact m z t.
Definition api_tlmb_add_binding_loc (env : model_env) (exact : bool)
  (m : taint_lmb) (loc : location) (t : taint_kind) : taint_lmb :=
  tlmb_add_binding_loc env exact m loc t.
Definition api_tlmb_join (env : model_env) (m1 m2 : taint_lmb) : taint_lmb :=
  tlmb_join env m1 m2.
Definition api_tlmb_is_included (env : model_env) (m1 m2 : taint_lmb) : bool :=
  tlmb_is_included env m1 m2.
Definition api_tlmb_remove_base (b : base_id) (m : taint_lmb) : taint_lmb :=
  tlmb_remove_base b m.
Definition api_tlmb_filter_base (fb : base_id -> bool) (m : taint_lmb) : taint_lmb :=
  tlmb_filter_base fb m.
Definition api_ts_to_lmb (env : model_env) (st : single_taint_state) : taint_lmb :=
  ts_to_lmb env st.

(** ========================================================================= *)
(** Patricia zone and statement-set constructors/queries (17 operations)      *)
(** ========================================================================= *)

Definition api_z_bottom : tzone := tz_bottom.
Definition api_z_top : tzone := tz_top.
Definition api_z_inject (b : base_id) (s : int_intervals) : tzone :=
  tz_inject b s.
Definition api_z_add (b : base_id) (s : int_intervals) (z : tzone) : tzone :=
  tz_add b s z.
Definition api_z_join (z1 z2 : tzone) : tzone := tz_join z1 z2.
Definition api_z_diff (z1 z2 : tzone) : tzone := tz_diff z1 z2.
Definition api_z_narrow (z1 z2 : tzone) : tzone := tz_narrow z1 z2.
Definition api_z_is_included (z1 z2 : tzone) : bool := tz_is_included z1 z2.
Definition api_z_intersects (z1 z2 : tzone) : bool := tz_intersects z1 z2.
Definition api_z_of_bases (env : model_env) (l : list base_id) : tzone :=
  tz_of_bases env l.
Definition api_zone_memb (z : tzone) (b : base_id) (p : Z) : bool :=
  tzone_memb z b p.
Definition api_ss_empty : stmt_set := ss_empty.
Definition api_ss_add (id : stmt_id) (s : stmt_set) : stmt_set := ss_add id s.
Definition api_ss_union (s1 s2 : stmt_set) : stmt_set := ss_union s1 s2.
Definition api_ss_inter (s1 s2 : stmt_set) : stmt_set := ss_inter s1 s2.
Definition api_ss_included (s1 s2 : stmt_set) : bool := ss_included s1 s2.
Definition api_ss_mem (id : stmt_id) (s : stmt_set) : bool := ss_mem id s.

(** ========================================================================= *)
(** Single-taint state operations (13 operations)                             *)
(** ========================================================================= *)

Definition api_ts_empty : single_taint_state := ts_empty.
Definition api_ts_top : single_taint_state := TaintState.ts_top.
Definition api_ts_join (t1 t2 : single_taint_state) : single_taint_state :=
  TaintState.ts_join t1 t2.
Definition api_ts_widen (t1 t2 : single_taint_state) : single_taint_state :=
  TaintState.ts_widen t1 t2.
Definition api_ts_narrow (t1 t2 : single_taint_state) : single_taint_state :=
  TaintState.ts_narrow t1 t2.
Definition api_ts_is_included (t1 t2 : single_taint_state) : bool :=
  TaintState.ts_is_included t1 t2.
Definition api_ts_intersects (t : single_taint_state) (z : tzone) : bool :=
  TaintState.ts_intersects t z.
Definition api_ts_is_in_tainted_scope (st : single_taint_state) : bool :=
  ts_is_in_tainted_scope st.
Definition api_ts_bit_taint (st : single_taint_state) (b : base_id) (p : Z) : taint_kind :=
  ts_bit_taint st b p.
Definition api_ts_write (dt ct is_s : bool) (lv_z : tzone) (st : single_taint_state)
  : single_taint_state :=
  TaintState.ts_write dt ct is_s lv_z st.
Definition api_ts_remove_bases (bases : list base_id) (st : single_taint_state)
  : single_taint_state :=
  TaintState.ts_remove_bases bases st.
Definition api_ts_filter_memexec (bases : list base_id) (st : single_taint_state)
  : single_taint_state :=
  TaintState.ts_filter_memexec bases st.
Definition api_ts_reuse_memexec (bases : list base_id) (cur_in prev_out : single_taint_state)
  : single_taint_state :=
  TaintState.ts_reuse_memexec bases cur_in prev_out.

(** ========================================================================= *)
(** Multi-taint state operations (12 operations)                              *)
(** ========================================================================= *)

Definition api_mt_empty : multi_taint_state := TaintState.mt_empty.
Definition api_mt_top : multi_taint_state := TaintState.mt_top.
Definition api_mt_join (st1 st2 : multi_taint_state) : multi_taint_state :=
  TaintState.mt_join st1 st2.
Definition api_mt_widen (st1 st2 : multi_taint_state) : multi_taint_state :=
  TaintState.mt_widen st1 st2.
Definition api_mt_narrow (st1 st2 : multi_taint_state) : multi_taint_state :=
  TaintState.mt_narrow st1 st2.
Definition api_mt_is_included (st1 st2 : multi_taint_state) : bool :=
  TaintState.mt_is_included st1 st2.
Definition api_mt_is_tainted (names : list taint_ns) (st : multi_taint_state) (z : tzone)
  : taint_kind :=
  TaintState.mt_is_tainted names st z.
Definition api_mt_taint_names_by_kind (st : multi_taint_state) (z : tzone)
  : or_top taint_names_by_kind :=
  TaintState.mt_taint_names_by_kind st z.
Definition api_mt_remove_bases (bases : list base_id) (st : multi_taint_state)
  : multi_taint_state :=
  TaintState.mt_remove_bases bases st.
Definition api_mt_relate (bases : list base_id) (st : multi_taint_state) : base_set :=
  TaintState.mt_relate bases st.
Definition api_mt_filter (bases : list base_id) (st : multi_taint_state)
  : multi_taint_state :=
  TaintState.mt_filter bases st.
Definition api_mt_reuse (bases : list base_id) (cur_in prev_out : multi_taint_state)
  : multi_taint_state :=
  TaintState.mt_reuse bases cur_in prev_out.

(** ========================================================================= *)
(** Transfer functions (28 operations)                                        *)
(** ========================================================================= *)

Definition api_ts_eval_deps (st : single_taint_state) (d : TaintDomain.deps)
  : TaintDomain.eval_taint :=
  TaintDomain.ts_eval_deps st d.
Definition api_et_kind (et : TaintDomain.eval_taint) : taint_kind :=
  TaintDomain.et_kind et.
Definition api_ts_filter_assumes (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_filter_assumes postdom cur_stmt st.
Definition api_ts_assume (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_assume postdom cur_stmt exp_zone st.
Definition api_ts_assign_aux (lv : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_assign_aux lv exp_deps st.
Definition api_ts_assign (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (lv : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_assign postdom cur_stmt lv exp_deps st.
Definition api_ts_assign_loc (env : model_env) (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (loc : location) (lv_ind : tzone) (exp_deps : TaintDomain.deps)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_assign_loc env postdom cur_stmt loc lv_ind exp_deps st.
Definition api_ts_start_call (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (args : list (tzone * TaintDomain.deps))
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_start_call postdom call_stmt callee_zone args st.
Definition api_ts_finalize_call (pre post : single_taint_state) : single_taint_state :=
  TaintDomain.ts_finalize_call pre post.
Definition api_ts_rename_bases (subst : list (base_id * base_id))
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_rename_bases subst st.
Definition api_ts_start_recursive_call (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (callee_zone : tzone)
  (subst : list (base_id * base_id)) (args : list (tzone * TaintDomain.deps))
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_start_recursive_call postdom call_stmt callee_zone subst args st.
Definition api_ts_finalize_recursive_call (subst : list (base_id * base_id))
  (withdrawal : list base_id) (pre post : single_taint_state) : single_taint_state :=
  TaintDomain.ts_finalize_recursive_call subst withdrawal pre post.
Definition api_mt_assign (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (lv : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_assign postdom cur_stmt lv exp_deps st.
Definition api_mt_assume (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_assume postdom cur_stmt exp_zone st.
Definition api_mt_start_call (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (args : list (tzone * TaintDomain.deps))
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_start_call postdom call_stmt callee_zone args st.
Definition api_mt_finalize_call (pre post : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_finalize_call pre post.
Definition api_mt_start_recursive_call (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (callee_zone : tzone)
  (subst : list (base_id * base_id)) (args : list (tzone * TaintDomain.deps))
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_start_recursive_call postdom call_stmt callee_zone subst args st.
Definition api_mt_finalize_recursive_call (subst : list (base_id * base_id))
  (withdrawal : list base_id) (pre post : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_finalize_recursive_call subst withdrawal pre post.
Definition api_mt_enter_scope (secure_flow : bool) (private_zones : list tzone)
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_enter_scope secure_flow private_zones st.
Definition api_mt_leave_scope (is_recursive : bool) (vars : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_leave_scope is_recursive vars st.
Definition api_ts_acsl_taint (kind : TaintDomain.acsl_taint_kind) (over_z : tzone)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_acsl_taint kind over_z st.
Definition api_ts_acsl_untaint (kind : TaintDomain.acsl_taint_kind) (under_z : tzone)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_acsl_untaint kind under_z st.
Definition api_mt_acsl_taint (namespaces : list taint_ns)
  (kind : TaintDomain.acsl_taint_kind) (over_z : tzone)
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_acsl_taint namespaces kind over_z st.
Definition api_mt_acsl_untaint (namespaces : list taint_ns)
  (kind : TaintDomain.acsl_taint_kind) (under_z : tzone)
  (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_acsl_untaint namespaces kind under_z st.
Definition api_ts_logic_assign (from_zones : list tzone) (lhs_indirect dst_zone : tzone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st.
Definition api_mt_logic_assign (from_zones : list tzone) (lhs_indirect dst_zone : tzone)
  (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st.
Definition api_ts_auto_taint_buf (env : model_env) (buf_base : base_id)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_auto_taint_buf env buf_base st.
Definition api_mt_auto_taint_buf (env : model_env) (ns : taint_ns)
  (buf_bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  TaintDomain.mt_auto_taint_buf env ns buf_bases st.

(** ========================================================================= *)
(** Faithful upstream models for Part E differential testing (6 operations)   *)
(** ========================================================================= *)

Definition api_mt_leave_scope_upstream (vars : list base_id) (st : multi_taint_state)
  : multi_taint_state :=
  TaintDomain.mt_leave_scope_upstream vars st.
Definition api_ts_filter_upstream (bases : list base_id) (st : single_taint_state)
  : single_taint_state :=
  TaintDomain.ts_filter_upstream bases st.
Definition api_ts_is_included_upstream (t1 t2 : single_taint_state) : bool :=
  TaintDomain.ts_is_included_upstream t1 t2.
Definition api_ts_start_call_upstream (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (args : list (tzone * TaintDomain.deps))
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_start_call_upstream postdom call_stmt args st.
Definition api_ts_logic_assign_upstream (from_zones : list tzone) (dst_zone : tzone)
  (pre_st cur_st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_logic_assign_upstream from_zones dst_zone pre_st cur_st.
Definition api_ts_auto_taint_buf_upstream (buf_base : base_id)
  (st : single_taint_state) : single_taint_state :=
  TaintDomain.ts_auto_taint_buf_upstream buf_base st.

(** ========================================================================= *)
(** Eva engine drop-in hooks for #34 and #48 (8 operations)                   *)
(** ========================================================================= *)

Definition api_memexec_extend_bases (c_bases logic_written : list base_id) : list base_id :=
  TaintEngineHooks.memexec_extend_bases c_bases logic_written.
Definition api_ss_scope_closes_at (postdom : stmt_id -> stmt_id -> bool) (cur : stmt_id)
  (assumes : stmt_set) : bool :=
  TaintEngineHooks.ss_scope_closes_at postdom cur assumes.
Definition api_ts_scope_closes_at (postdom : stmt_id -> stmt_id -> bool) (cur : stmt_id)
  (st : single_taint_state) : bool :=
  TaintEngineHooks.ts_scope_closes_at postdom cur st.
Definition api_mt_scope_closes_at (postdom : stmt_id -> stmt_id -> bool) (cur : stmt_id)
  (st : multi_taint_state) : bool :=
  TaintEngineHooks.mt_scope_closes_at postdom cur st.
Definition api_partitions_must_merge (postdom : stmt_id -> stmt_id -> bool) (cur : stmt_id)
  (partitions : list (list stmt_id)) : bool :=
  TaintEngineHooks.partitions_must_merge postdom cur partitions.
Definition api_ts_merge_partitions (partitions : list single_taint_state) : single_taint_state :=
  TaintEngineHooks.ts_merge_partitions partitions.
Definition api_ts_partition_merge_assign (postdom : stmt_id -> stmt_id -> bool) (cur : stmt_id)
  (lv : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (partitions : list single_taint_state) : single_taint_state :=
  TaintEngineHooks.ts_partition_merge_assign postdom cur lv exp_deps partitions.
Definition api_ts_slevel_postdom_fixed (postdom : stmt_id -> stmt_id -> bool) (post_stmt : stmt_id)
  (lv_f lv_t : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (st_f st_t : single_taint_state) : single_taint_state :=
  TaintDomain.ts_slevel_postdom_fixed postdom post_stmt lv_f lv_t exp_deps st_f st_t.

(** ========================================================================= *)
(** Stage D Hptmap_core [_hc] & TaintCexp operations (40 operations)          *)
(** ========================================================================= *)

Definition api_mk_taint_hc_hooks
  (intern_tz : ptree int_intervals -> ptree int_intervals)
  (feq_tz : ptree int_intervals -> ptree int_intervals -> bool)
  (veq_itv : int_intervals -> int_intervals -> bool)
  (intern_ss : stmt_set -> stmt_set)
  (feq_ss : stmt_set -> stmt_set -> bool)
  (intern_mt : ptree single_taint_state -> ptree single_taint_state)
  (feq_mt : ptree single_taint_state -> ptree single_taint_state -> bool)
  (veq_ts : single_taint_state -> single_taint_state -> bool)
  : taint_hc_hooks :=
  mk_taint_hc_hooks intern_tz feq_tz veq_itv intern_ss feq_ss intern_mt feq_mt veq_ts.

Definition api_tzone_of_map_hc (h : taint_hc_hooks)
  (entries : list (base_id * int_intervals)) : tzone :=
  TaintCexp.tzone_of_map_hc (thc_intern_tz h) entries.
Definition api_tz_add_hc (h : taint_hc_hooks) (b : base_id) (s : int_intervals)
  (z : tzone) : tzone :=
  tz_add_hc (thc_intern_tz h) b s z.
Definition api_tz_join_hc (h : taint_hc_hooks) (z1 z2 : tzone) : tzone :=
  tz_join_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) z1 z2.
Definition api_tz_narrow_hc (h : taint_hc_hooks) (z1 z2 : tzone) : tzone :=
  tz_narrow_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) z1 z2.
Definition api_tz_diff_hc (h : taint_hc_hooks) (z1 z2 : tzone) : tzone :=
  tz_diff_hc (thc_intern_tz h) (thc_fast_eq_tz h) (thc_val_eq_itv h) z1 z2.
Definition api_tz_is_included_hc (h : taint_hc_hooks) (z1 z2 : tzone) : bool :=
  tz_is_included_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) z1 z2.
Definition api_tz_intersects_hc (h : taint_hc_hooks) (z1 z2 : tzone) : bool :=
  tz_intersects_hc (thc_fast_eq_tz h) (thc_val_eq_itv h) z1 z2.
Definition api_tz_to_list (z : tzone) : option (list (base_id * int_intervals)) :=
  match z with
  | TZTop _ _ => None
  | TZMap m => Some (pt_to_list m)
  end.
Definition api_ss_elements (s : stmt_set) : list stmt_id := ss_elements s.
Definition api_mt_all_assumes (st : multi_taint_state) : list (list stmt_id) :=
  TaintCexp.mt_all_assumes st.
Definition api_mt_bindings (st : multi_taint_state)
  : option (list (taint_ns * single_taint_state)) :=
  TaintCexp.mt_bindings st.
Definition api_mt_find_ns (ns : taint_ns) (st : multi_taint_state) : single_taint_state :=
  TaintCexp.mt_find_ns ns st.

Definition api_mt_join_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state)
  : multi_taint_state :=
  TaintState.mt_join_hc h st1 st2.
Definition api_mt_widen_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state)
  : multi_taint_state :=
  TaintState.mt_widen_hc h st1 st2.
Definition api_mt_narrow_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state)
  : multi_taint_state :=
  TaintState.mt_narrow_hc h st1 st2.
Definition api_mt_is_included_hc (h : taint_hc_hooks) (st1 st2 : multi_taint_state) : bool :=
  TaintState.mt_is_included_hc h st1 st2.
Definition api_mt_is_tainted_hc (h : taint_hc_hooks) (names : list taint_ns)
  (st : multi_taint_state) (z : tzone) : taint_kind :=
  TaintState.mt_is_tainted_hc h names st z.
Definition api_mt_remove_bases_hc (h : taint_hc_hooks) (bases : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  TaintState.mt_remove_bases_hc h bases st.
Definition api_mt_filter_hc (h : taint_hc_hooks) (bases : list base_id)
  (st : multi_taint_state) : multi_taint_state :=
  TaintState.mt_filter_hc h bases st.
Definition api_mt_reuse_hc (h : taint_hc_hooks) (bases : list base_id)
  (cur_in prev_out : multi_taint_state) : multi_taint_state :=
  TaintState.mt_reuse_hc h bases cur_in prev_out.

Definition api_mt_assign_hc (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (lv : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_assign_hc h postdom cur_stmt lv exp_deps st.
Definition api_mt_assume_hc (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (cur_stmt : stmt_id) (exp_zone : tzone) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_assume_hc h postdom cur_stmt exp_zone st.
Definition api_mt_start_call_hc (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (call_stmt : stmt_id) (callee_zone : tzone) (args : list (tzone * TaintDomain.deps))
  (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_start_call_hc h postdom call_stmt callee_zone args st.
Definition api_mt_finalize_call_hc (h : taint_hc_hooks)
  (pre post : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_finalize_call_hc h pre post.
Definition api_mt_start_recursive_call_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (call_stmt : stmt_id)
  (callee_zone : tzone) (subst : list (base_id * base_id))
  (args : list (tzone * TaintDomain.deps)) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_start_recursive_call_hc h postdom call_stmt callee_zone subst args st.
Definition api_mt_finalize_recursive_call_hc (h : taint_hc_hooks)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_finalize_recursive_call_hc h subst withdrawal pre post.
Definition api_mt_enter_scope_hc (h : taint_hc_hooks) (secure_flow : bool)
  (private_zones : list tzone) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_enter_scope_hc h secure_flow private_zones st.
Definition api_mt_leave_scope_hc (h : taint_hc_hooks) (is_recursive : bool)
  (vars : list base_id) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_leave_scope_hc h is_recursive vars st.
Definition api_mt_acsl_taint_hc (h : taint_hc_hooks) (namespaces : list taint_ns)
  (kind : TaintDomain.acsl_taint_kind) (over_z : tzone)
  (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_acsl_taint_hc h namespaces kind over_z st.
Definition api_mt_acsl_untaint_hc (h : taint_hc_hooks) (namespaces : list taint_ns)
  (kind : TaintDomain.acsl_taint_kind) (under_z : tzone)
  (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_acsl_untaint_hc h namespaces kind under_z st.
Definition api_mt_logic_assign_hc (h : taint_hc_hooks) (from_zones : list tzone)
  (lhs_indirect dst_zone : tzone) (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_logic_assign_hc h from_zones lhs_indirect dst_zone pre_st cur_st.
Definition api_mt_auto_taint_buf_hc (h : taint_hc_hooks) (env : model_env)
  (ns : taint_ns) (buf_bases : list base_id) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_auto_taint_buf_hc h env ns buf_bases st.

Definition api_mt_assign_interference_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (pub_z : tzone) (lv : TaintDomain.lval_info) (exp_deps : TaintDomain.deps)
  (st : multi_taint_state) : bool * bool :=
  TaintCexp.mt_assign_interference_hc h postdom cur_stmt pub_z lv exp_deps st.
Definition api_mt_assume_interference_hc (h : taint_hc_hooks)
  (postdom : stmt_id -> stmt_id -> bool) (cur_stmt : stmt_id)
  (exp_zone : tzone) (st : multi_taint_state) : bool :=
  TaintCexp.mt_assume_interference_hc h postdom cur_stmt exp_zone st.
Definition api_mt_logic_assign_deps_hc (h : taint_hc_hooks)
  (items : list TaintCexp.logic_dep_item) (lhs_indirect_opt : option tzone)
  (dst_zone : tzone) (pre_st cur_st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_logic_assign_deps_hc h items lhs_indirect_opt dst_zone pre_st cur_st.
Definition api_join_auto_target (t1 t2 : TaintCexp.auto_target) : TaintCexp.auto_target :=
  TaintCexp.join_auto_target t1 t2.
Definition api_mt_apply_auto_taint_hc (h : taint_hc_hooks) (env : model_env)
  (ns : taint_ns) (tgt : TaintCexp.auto_target) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.mt_apply_auto_taint_hc h env ns tgt st.
Definition api_eval_taint_pred_hc (h : taint_hc_hooks) (st : multi_taint_state)
  (p : TaintCexp.taint_pred) : TaintCexp.taint_truth :=
  TaintCexp.eval_taint_pred_hc h st p.
Definition api_reduce_taint_pred_hc (h : taint_hc_hooks) (pos : bool)
  (p : TaintCexp.taint_pred) (st : multi_taint_state) : multi_taint_state :=
  TaintCexp.reduce_taint_pred_hc h pos p st.

(** Single source of truth for the number of exported operations
    (5 + 11 + 17 + 13 + 12 + 28 + 6 + 8 + 40 + 3 = 143; the last 3, the
    Frama-C-facing compositions, are defined at the end of this file). *)
Definition api_exported_ops : Z := 143.

(** ========================================================================= *)
(** API-level soundness re-exports                                            *)
(** ========================================================================= *)

Theorem api_ts_join_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  gamma_single_rel env t1 m1 m2 cd ->
  gamma_single_rel env (api_ts_join t1 t2) m1 m2 cd.
Proof. exact TaintState.ts_join_sound_l. Qed.

Theorem api_ts_is_included_sound : forall Val env t1 t2 (m1 m2 : base_id -> Z -> Val) cd,
  wf_single t1 -> wf_single t2 ->
  api_ts_is_included t1 t2 = true ->
  gamma_single_rel env t1 m1 m2 cd ->
  gamma_single_rel env t2 m1 m2 cd.
Proof. exact TaintState.ts_is_included_sound. Qed.

Theorem api_mt_is_tainted_sound : forall Val env names ns st z (m1 m2 : base_id -> Z -> Val) cd b p,
  wf_multi st -> wf_tzone z ->
  (names = [] \/ In ns names) ->
  gamma_multi_rel env ns st m1 m2 cd ->
  0 <= b -> LmapBitwise.in_range env b p ->
  gamma_tzone z b p ->
  api_mt_is_tainted names st z = Untainted ->
  m1 b p = m2 b p.
Proof. exact TaintState.mt_is_tainted_sound. Qed.

Theorem api_ts_assume_sound : forall Val env postdom cur_stmt exp_zone st
  (m1 m2 : base_id -> Z -> Val) cd cd',
  wf_single st -> wf_tzone exp_zone ->
  gamma_single_rel env st m1 m2 cd ->
  (cd' = true ->
     (exists b p, 0 <= b /\ LmapBitwise.in_range env b p /\ gamma_tzone exp_zone b p /\ m1 b p <> m2 b p) \/
     ts_tainted_call st = true \/
     (exists s, ss_mem s (ts_assumes st) = true /\ postdom cur_stmt s = false)) ->
  gamma_single_rel env (api_ts_assume postdom cur_stmt exp_zone st) m1 m2 cd'.
Proof. exact TaintDomain.ts_assume_sound. Qed.

Theorem api_ts_start_call_callee_taint_sound : forall Val env postdom call_stmt callee_zone args st
  (m1 m2 : base_id -> Z -> Val) cd b p,
  wf_single st -> wf_tzone callee_zone ->
  gamma_single_rel env st m1 m2 cd ->
  0 <= b -> LmapBitwise.in_range env b p ->
  gamma_tzone callee_zone b p ->
  m1 b p <> m2 b p ->
  ts_tainted_call (api_ts_start_call postdom call_stmt callee_zone args st) = true.
Proof. exact TaintDomain.ts_start_call_callee_taint_sound. Qed.

Theorem api_ts_logic_assign_sound : forall Val env from_zones lhs_indirect dst_zone pre_st cur_st
  (m1_pre m2_pre m1 m2 m1' m2' : base_id -> Z -> Val) cd_pre cd,
  wf_single pre_st -> wf_single cur_st ->
  Forall wf_tzone from_zones -> wf_tzone lhs_indirect -> wf_tzone dst_zone ->
  gamma_single_rel env pre_st m1_pre m2_pre cd_pre ->
  gamma_single_rel env cur_st m1 m2 cd ->
  (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_tzone dst_zone b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> LmapBitwise.in_range env b' p' ->
          gamma_tzone lhs_indirect b' p' -> m1_pre b' p' = m2_pre b' p') ->
       (forall z b' p', In z from_zones -> 0 <= b' -> LmapBitwise.in_range env b' p' ->
          gamma_tzone z b' p' -> m1_pre b' p' = m2_pre b' p') ->
       m1' b p = m2' b p))) ->
  gamma_single_rel env (api_ts_logic_assign from_zones lhs_indirect dst_zone pre_st cur_st) m1' m2' cd.
Proof. exact TaintDomain.ts_logic_assign_sound. Qed.

Theorem api_mt_leave_scope_recursive_sound : forall Val env ns vars st
  (m1 m2 : base_id -> Z -> Val) cd,
  gamma_multi_rel env ns st m1 m2 cd ->
  gamma_multi_rel env ns (api_mt_leave_scope true vars st) m1 m2 cd.
Proof. exact TaintDomain.mt_leave_scope_recursive_sound. Qed.

Theorem api_ts_auto_taint_buf_covers : forall env buf_base st p sz,
  wf_single st -> 0 <= buf_base ->
  size_from_validity (bi_validity (env buf_base)) = Value sz ->
  0 <= p < sz ->
  gamma_tzone (ts_data (api_ts_auto_taint_buf env buf_base st)) buf_base p.
Proof. exact TaintDomain.ts_auto_taint_buf_covers. Qed.

Theorem api_mt_start_recursive_call_sound :
  forall Val env ns postdom call_stmt callee_zone subst args st
    (m1 m2 m1_ren m2_ren m1' m2' : base_id -> Z -> Val) cd cd',
    wf_multi st ->
    wf_tzone callee_zone ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun a => wf_tzone (fst a) /\ TaintDomain.wf_deps (snd a)) args ->
    gamma_multi_rel env ns st m1 m2 cd ->
    (forall src dst p, In (src, dst) subst -> LmapBitwise.in_range env dst p ->
       LmapBitwise.in_range env src p /\ m1_ren dst p = m1 src p /\ m2_ren dst p = m2 src p) ->
    (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
       In b (map fst subst) -> ~ In b (map snd subst) -> m1_ren b p = m2_ren b p) ->
    (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
       ~ In b (map fst subst) -> ~ In b (map snd subst) ->
       m1_ren b p = m1 b p /\ m2_ren b p = m2 b p) ->
    (match st with
     | MTTop => True
     | MTMap m =>
         cd' = true ->
         ts_tainted_call (mt_find_or_empty ns m) = true \/
         (exists s, ss_mem s (ts_assumes (mt_find_or_empty ns m)) = true /\ postdom call_stmt s = false) \/
         (exists b p, 0 <= b /\ LmapBitwise.in_range env b p /\ gamma_tzone callee_zone b p /\ m1 b p <> m2 b p)
     end) ->
    (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
       ((forall fz d, In (fz, d) args -> ~ gamma_tzone fz b p) /\
        m1' b p = m1_ren b p /\ m2' b p = m2_ren b p) \/
       (exists fz d,
          In (fz, d) args /\
          gamma_tzone fz b p /\
          (forall fz' d', In (fz', d') args -> gamma_tzone fz' b p -> d' = d) /\
          (cd' = false ->
           (forall b' p', 0 <= b' -> LmapBitwise.in_range env b' p' ->
              (gamma_tzone (TaintDomain.deps_data d) b' p' \/
               gamma_tzone (TaintDomain.deps_indirect d) b' p') ->
              m1 b' p' = m2 b' p') ->
           m1' b p = m2' b p))) ->
    gamma_multi_rel env ns (api_mt_start_recursive_call postdom call_stmt callee_zone subst args st)
      m1' m2' cd'.
Proof. exact TaintDomain.mt_start_recursive_call_sound. Qed.

Theorem api_mt_finalize_recursive_call_sound :
  forall Val env ns subst withdrawal pre post
    (m1_pre m2_pre m1_post m2_post m1_final m2_final : base_id -> Z -> Val) cd_pre cd_final,
    wf_multi pre -> wf_multi post ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    gamma_multi_rel env ns pre m1_pre m2_pre cd_pre ->
    gamma_multi_rel env ns post m1_post m2_post false ->
    (match pre with
     | MTTop => True
     | MTMap m_pre => cd_final = true -> ts_is_in_tainted_scope (mt_find_or_empty ns m_pre) = true
     end) ->
    (forall w p, 0 <= w -> LmapBitwise.in_range env w p -> In w withdrawal ->
       m1_final w p = m1_pre w p /\ m2_final w p = m2_pre w p) ->
    (forall c o p, In (c, o) subst -> ~ In o withdrawal -> LmapBitwise.in_range env o p ->
       LmapBitwise.in_range env c p /\ m1_final o p = m1_post c p /\ m2_final o p = m2_post c p) ->
    (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
       In b (map fst subst) -> ~ In b (map snd subst) -> ~ In b withdrawal ->
       m1_final b p = m2_final b p) ->
    (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
       ~ In b (map fst subst) -> ~ In b (map snd subst) -> ~ In b withdrawal ->
       m1_final b p = m1_post b p /\ m2_final b p = m2_post b p) ->
    gamma_multi_rel env ns (api_mt_finalize_recursive_call subst withdrawal pre post)
      m1_final m2_final cd_final.
Proof. exact TaintDomain.mt_finalize_recursive_call_sound. Qed.

Theorem api_mt_auto_taint_buf_covers : forall env ns buf_bases m b p sz,
  wf_multi (MTMap m) ->
  0 <= ns ->
  In b buf_bases ->
  0 <= b ->
  size_from_validity (bi_validity (env b)) = Value sz ->
  0 <= p < sz ->
  match api_mt_auto_taint_buf env ns buf_bases (MTMap m) with
  | MTTop => True
  | MTMap m' => gamma_tzone (ts_data (mt_find_or_empty ns m')) b p
  end.
Proof. exact TaintDomain.mt_auto_taint_buf_covers. Qed.

Theorem api_mt_reuse_extended_sound : forall Val env ns c_out logic_written cur_in prev_out
  (m1_in m2_in m1_out m2_out : base_id -> Z -> Val) cd,
  wf_multi cur_in -> wf_multi prev_out ->
  gamma_multi_rel env ns cur_in m1_in m2_in cd ->
  gamma_multi_rel env ns prev_out m1_out m2_out false ->
  (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
     ~ In b c_out -> ~ In b logic_written ->
     m1_out b p = m1_in b p /\ m2_out b p = m2_in b p) ->
  gamma_multi_rel env ns
    (api_mt_reuse (api_memexec_extend_bases c_out logic_written) cur_in prev_out)
    m1_out m2_out cd.
Proof. exact TaintEngineHooks.mt_reuse_extended_sound. Qed.

Theorem api_memexec_extend_bases_spec : forall c_bases logic_written b,
  In b (api_memexec_extend_bases c_bases logic_written) <->
  In b c_bases \/ In b logic_written.
Proof. exact TaintEngineHooks.memexec_extend_bases_spec. Qed.

Theorem api_ts_filter_memexec_extended_key_agree : forall c_in logic_written cur_in prev_in b p,
  wf_single cur_in -> wf_single prev_in ->
  api_ts_filter_memexec (api_memexec_extend_bases c_in logic_written) cur_in =
  api_ts_filter_memexec (api_memexec_extend_bases c_in logic_written) prev_in ->
  (In b c_in \/ In b logic_written) ->
  (gamma_tzone (ts_data cur_in) b p <-> gamma_tzone (ts_data prev_in) b p) /\
  (gamma_tzone (ts_control cur_in) b p <-> gamma_tzone (ts_control prev_in) b p).
Proof. exact TaintEngineHooks.ts_filter_memexec_extended_key_agree. Qed.

Theorem api_ts_reuse_extended_key_preserves_partial_taint :
  forall c_in c_out logic_written cur_in prev_in prev_out b p,
  wf_single cur_in -> wf_single prev_in -> wf_single prev_out ->
  api_ts_filter_memexec (api_memexec_extend_bases c_in logic_written) cur_in =
  api_ts_filter_memexec (api_memexec_extend_bases c_in logic_written) prev_in ->
  In b logic_written ->
  (gamma_tzone (ts_data prev_in) b p -> gamma_tzone (ts_data prev_out) b p) ->
  (gamma_tzone (ts_control prev_in) b p -> gamma_tzone (ts_control prev_out) b p) ->
  (gamma_tzone (ts_data cur_in) b p ->
   gamma_tzone (ts_data (api_ts_reuse_memexec (api_memexec_extend_bases c_out logic_written) cur_in prev_out)) b p) /\
  (gamma_tzone (ts_control cur_in) b p ->
   gamma_tzone (ts_control (api_ts_reuse_memexec (api_memexec_extend_bases c_out logic_written) cur_in prev_out)) b p).
Proof. exact TaintEngineHooks.ts_reuse_extended_key_preserves_partial_taint. Qed.

Theorem api_mt_reuse_extended_key_sound :
  forall Val env ns c_in c_out logic_written cur_in prev_in prev_out
    (m1_in m2_in m1_out m2_out : base_id -> Z -> Val) cd,
  wf_multi cur_in -> wf_multi prev_in -> wf_multi prev_out ->
  api_mt_filter (api_memexec_extend_bases c_in logic_written) cur_in =
  api_mt_filter (api_memexec_extend_bases c_in logic_written) prev_in ->
  gamma_multi_rel env ns cur_in m1_in m2_in cd ->
  (TaintEngineHooks.gamma_multi_rel_on env ns (api_memexec_extend_bases c_in logic_written) prev_in m1_in m2_in cd ->
   gamma_multi_rel env ns prev_out m1_out m2_out false) ->
  (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
     ~ In b c_out -> ~ In b logic_written ->
     m1_out b p = m1_in b p /\ m2_out b p = m2_in b p) ->
  gamma_multi_rel env ns
    (api_mt_reuse (api_memexec_extend_bases c_out logic_written) cur_in prev_out)
    m1_out m2_out cd.
Proof. exact TaintEngineHooks.mt_reuse_extended_key_sound. Qed.

Theorem api_memexec_unextended_key_partial_array_unsound :
  let env : model_env := fun b =>
    if b =? 1 then mk_base_info BKGlobal (VKnown 0 63) false
    else mk_base_info BKGlobal VInvalid false in
  let prev_in := api_ts_empty in
  let prev_out := mk_single_taint (api_z_inject 1 (IItvList [(32, 63)])) api_z_bottom api_ss_empty false in
  let cur_in := mk_single_taint (api_z_inject 1 (IItvList [(0, 31)])) api_z_bottom api_ss_empty false in
  let reused := api_ts_reuse_memexec (api_memexec_extend_bases [] [1]) cur_in prev_out in
  let m1 : base_id -> Z -> Z := fun _ _ => 0 in
  let m2 : base_id -> Z -> Z := fun b p => if (b =? 1) && (p =? 0) then 1 else 0 in
  api_ts_filter_memexec [] cur_in = api_ts_filter_memexec [] prev_in /\
  api_zone_memb (ts_data reused) 1 0 = false /\
  ~ gamma_single_rel env reused m1 m2 false /\
  api_ts_filter_memexec (api_memexec_extend_bases [] [1]) cur_in <>
  api_ts_filter_memexec (api_memexec_extend_bases [] [1]) prev_in.
Proof. exact TaintEngineHooks.memexec_unextended_key_partial_array_unsound. Qed.

Theorem api_partitions_must_merge_conservative_true : forall postdom cur partitions p s,
  In p partitions -> In s p -> postdom cur s = true ->
  api_partitions_must_merge postdom cur partitions = true.
Proof. exact TaintEngineHooks.partitions_must_merge_conservative_true. Qed.

Theorem api_partitions_must_merge_if_scope_closed : forall postdom cur sts st,
  In st sts -> wf_single st ->
  ts_is_in_tainted_scope st = true ->
  ts_is_in_tainted_scope (api_ts_filter_assumes postdom cur st) = false ->
  api_partitions_must_merge postdom cur (map (fun t => ss_elements (ts_assumes t)) sts) = true.
Proof. exact TaintEngineHooks.partitions_must_merge_if_scope_closed. Qed.

Theorem api_ts_partition_merge_assign_sound : forall Val env postdom cur lv exp_deps sts
  (m1 m2 m1' m2' : base_id -> Z -> Val) cd,
  Forall wf_single sts -> TaintDomain.wf_lval_info lv -> TaintDomain.wf_deps exp_deps ->
  TaintDomain.lv_is_singleton lv = false ->
  gamma_single_rel env (api_ts_merge_partitions sts) m1 m2 cd ->
  (cd = true ->
   ts_tainted_call (api_ts_merge_partitions sts) = true \/
   exists s, ss_mem s (ts_assumes (api_ts_merge_partitions sts)) = true /\ postdom cur s = false) ->
  (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
     (m1' b p = m1 b p /\ m2' b p = m2 b p) \/
     (gamma_tzone (TaintDomain.lv_data lv) b p /\
      (cd = false ->
       (forall b' p', 0 <= b' -> LmapBitwise.in_range env b' p' ->
          (gamma_tzone (TaintDomain.lv_indirect lv) b' p' \/
           gamma_tzone (TaintDomain.deps_data exp_deps) b' p' \/
           gamma_tzone (TaintDomain.deps_indirect exp_deps) b' p') ->
          m1 b' p' = m2 b' p') ->
       m1' b p = m2' b p))) ->
  gamma_single_rel env (api_ts_partition_merge_assign postdom cur lv exp_deps sts) m1' m2' cd.
Proof. exact TaintEngineHooks.ts_partition_merge_assign_sound. Qed.

Theorem api_mt_join_hc_eq : forall h st1 st2,
  wf_taint_hc_hooks h -> wf_multi st1 -> wf_multi st2 ->
  api_mt_join_hc h st1 st2 = api_mt_join st1 st2.
Proof. exact TaintState.mt_join_hc_eq. Qed.

Theorem api_mt_is_included_hc_eq : forall h st1 st2,
  wf_taint_hc_hooks h -> wf_multi st1 -> wf_multi st2 ->
  api_mt_is_included_hc h st1 st2 = api_mt_is_included st1 st2.
Proof. exact TaintState.mt_is_included_hc_eq. Qed.

Theorem api_reduce_taint_pred_hc_wf : forall h p pos st,
  wf_taint_hc_hooks h -> TaintCexp.wf_taint_pred p -> wf_multi st ->
  wf_multi (api_reduce_taint_pred_hc h pos p st).
Proof. exact TaintCexp.reduce_taint_pred_hc_wf. Qed.

(** ========================================================================= *)
(** Frama-C-facing compositions (3 operations)                                *)
(** ========================================================================= *)

(** The assignment, assumption and logic-assign transfers of the Eva adapter,
    which takes its case as an option: [None] (no statement, or a logic assign
    that is not an [assigns] clause) returns the state it is given, [Some] runs
    the hash-consed transfer on the arguments it holds. They call the transfers
    of [TaintCexp] directly, not their aliases [api_mt_assign_hc],
    [api_mt_assume_hc] and [api_mt_logic_assign_deps_hc], so that Extract.v
    does not extract those aliases into the module Frama-C links. *)
Definition api_mt_assign_hc_opt (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (o : option (stmt_id * TaintDomain.lval_info * TaintDomain.deps))
  (st : multi_taint_state) : multi_taint_state :=
  match o with
  | None => st
  | Some (cur_stmt, lv, exp_deps) => TaintCexp.mt_assign_hc h postdom cur_stmt lv exp_deps st
  end.

Definition api_mt_assume_hc_opt (h : taint_hc_hooks) (postdom : stmt_id -> stmt_id -> bool)
  (o : option (stmt_id * tzone)) (st : multi_taint_state) : multi_taint_state :=
  match o with
  | None => st
  | Some (cur_stmt, exp_zone) => TaintCexp.mt_assume_hc h postdom cur_stmt exp_zone st
  end.

Definition api_mt_logic_assign_deps_hc_opt (h : taint_hc_hooks)
  (o : option (list TaintCexp.logic_dep_item * option tzone * tzone * multi_taint_state))
  (st : multi_taint_state) : multi_taint_state :=
  match o with
  | None => st
  | Some (items, lhs_indirect_opt, dst_zone, pre_st) =>
      TaintCexp.mt_logic_assign_deps_hc h items lhs_indirect_opt dst_zone pre_st st
  end.

Theorem api_mt_assign_hc_opt_none : forall h postdom st,
  api_mt_assign_hc_opt h postdom None st = st.
Proof. reflexivity. Qed.

Theorem api_mt_assign_hc_opt_some : forall h postdom cur_stmt lv exp_deps st,
  api_mt_assign_hc_opt h postdom (Some (cur_stmt, lv, exp_deps)) st =
  api_mt_assign_hc h postdom cur_stmt lv exp_deps st.
Proof. reflexivity. Qed.

(** [TaintCexp.mt_assign_hc_eq] for each case: under well-formed hooks, state
    and arguments, the result is that of the transfer without hash-consing,
    and the state itself when there is no case. *)
Theorem api_mt_assign_hc_opt_eq : forall h postdom o st,
  wf_taint_hc_hooks h -> wf_multi st ->
  (match o with
   | None => True
   | Some (_, lv, exp_deps) => TaintDomain.wf_lval_info lv /\ TaintDomain.wf_deps exp_deps
   end) ->
  api_mt_assign_hc_opt h postdom o st =
  match o with
  | None => st
  | Some (cur_stmt, lv, exp_deps) => api_mt_assign postdom cur_stmt lv exp_deps st
  end.
Proof.
  intros h postdom [[[cur_stmt lv] exp_deps] |] st Hh Hst Ho; [| reflexivity].
  destruct Ho as [Hlv Hd].
  exact (TaintCexp.mt_assign_hc_eq h postdom cur_stmt lv exp_deps st Hh Hst Hlv Hd).
Qed.

Theorem api_mt_assume_hc_opt_none : forall h postdom st,
  api_mt_assume_hc_opt h postdom None st = st.
Proof. reflexivity. Qed.

Theorem api_mt_assume_hc_opt_some : forall h postdom cur_stmt exp_zone st,
  api_mt_assume_hc_opt h postdom (Some (cur_stmt, exp_zone)) st =
  api_mt_assume_hc h postdom cur_stmt exp_zone st.
Proof. reflexivity. Qed.

(** [TaintCexp.mt_assume_hc_eq] for each case. *)
Theorem api_mt_assume_hc_opt_eq : forall h postdom o st,
  wf_taint_hc_hooks h -> wf_multi st ->
  (match o with None => True | Some (_, exp_zone) => wf_tzone exp_zone end) ->
  api_mt_assume_hc_opt h postdom o st =
  match o with
  | None => st
  | Some (cur_stmt, exp_zone) => api_mt_assume postdom cur_stmt exp_zone st
  end.
Proof.
  intros h postdom [[cur_stmt exp_zone] |] st Hh Hst Ho; [| reflexivity].
  exact (TaintCexp.mt_assume_hc_eq h postdom cur_stmt exp_zone st Hh Hst Ho).
Qed.

Theorem api_mt_logic_assign_deps_hc_opt_none : forall h st,
  api_mt_logic_assign_deps_hc_opt h None st = st.
Proof. reflexivity. Qed.

Theorem api_mt_logic_assign_deps_hc_opt_some : forall h items lhs_indirect_opt dst_zone pre_st st,
  api_mt_logic_assign_deps_hc_opt h (Some (items, lhs_indirect_opt, dst_zone, pre_st)) st =
  api_mt_logic_assign_deps_hc h items lhs_indirect_opt dst_zone pre_st st.
Proof. reflexivity. Qed.

(** [TaintCexp.mt_logic_assign_deps_hc_wf] for each case: a well-formed state
    stays well-formed, whether a logic assign runs or not. *)
Theorem api_mt_logic_assign_deps_hc_opt_wf : forall h o st,
  wf_taint_hc_hooks h -> wf_multi st ->
  (match o with
   | None => True
   | Some (items, lhs_indirect_opt, dst_zone, pre_st) =>
       wf_multi pre_st /\
       (match lhs_indirect_opt with Some z => wf_tzone z | None => True end) /\
       wf_tzone dst_zone /\
       Forall (fun it => match it with
                         | TaintCexp.LDAddress => True
                         | TaintCexp.LDDirect z | TaintCexp.LDIndirect z => wf_tzone z
                         end) items
   end) ->
  wf_multi (api_mt_logic_assign_deps_hc_opt h o st).
Proof.
  intros h [[[[items lhs_indirect_opt] dst_zone] pre_st] |] st Hh Hst Ho; [| exact Hst].
  destruct Ho as (Hpre & Hlhs & Hdst & Hitems).
  exact (TaintCexp.mt_logic_assign_deps_hc_wf h items lhs_indirect_opt dst_zone pre_st st
           Hh Hpre Hst Hlhs Hdst Hitems).
Qed.
