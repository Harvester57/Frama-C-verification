(** * EqApi: Non-dependent OCaml-extraction API for Equality_core.

    Re-exports all operations of [EqTypes], [EqPartition], and [EqDomain]
    (including the Patricia-backed [HptmapVerified] [*_hc] / [*_fast] entry
    points and the 4 faithful [_upstream] models of live Frama-C 34.0~beta bugs)
    under clean non-dependent [api_*] entry points, together with their
    top-level [api_*_sound] theorems (all [Closed under the global context]). *)

From Stdlib Require Import ZArith List Bool.
From HptmapVerified Require Import HptTree.
From ModelVerified Require Import ModelTypes MemoryZone.
From EqualityVerified Require Import EqTypes EqPartition EqDomain EqCexp.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Scalar types, expressions, hooks, and dependency maps          *)
(** ========================================================================= *)

Definition api_ty_int (bits : Z) (signed : bool) : scalar_ty := TyInt bits signed.
Definition api_ty_float (is_double : bool) : scalar_ty := TyFloat is_double.
Definition api_ty_ptr : scalar_ty := TyPtr.

Definition api_econst_int (v bits : Z) (signed : bool) : sym_expr :=
  EConstInt v bits signed.
Definition api_econst_float (bits64 : Z) (is_double : bool) : sym_expr :=
  EConstFloat bits64 is_double.
Definition api_elvar (vid : Z) (ty : scalar_ty) (vol : bool) : sym_expr :=
  ELVar vid ty vol.
Definition api_elmem (ptr : sym_expr) (ty : scalar_ty) (vol : bool) : sym_expr :=
  ELMem ptr ty vol.
Definition api_eaddrof (lv : sym_expr) : sym_expr := EAddrOf lv.
Definition api_eunop (op : unop) (e : sym_expr) (ty : scalar_ty) : sym_expr :=
  EUnOp op e ty.
Definition api_ebinop (op : binop) (e1 e2 : sym_expr) (ty : scalar_ty) : sym_expr :=
  EBinOp op e1 e2 ty.
Definition api_ecast (ty : scalar_ty) (e : sym_expr) : sym_expr := ECast ty e.

Definition api_is_lval (e : sym_expr) : bool := is_lval e.
Definition api_expr_ty (e : sym_expr) : scalar_ty := expr_ty e.
Definition api_expr_height (e : sym_expr) : nat := expr_height e.
Definition api_expr_is_volatile (e : sym_expr) : bool := expr_is_volatile e.

Definition api_scalar_ty_cmp (t1 t2 : scalar_ty) : comparison := scalar_ty_cmp t1 t2.
Definition api_scalar_ty_eqb (t1 t2 : scalar_ty) : bool := scalar_ty_eqb t1 t2.
Definition api_sym_expr_cmp (e1 e2 : sym_expr) : comparison := sym_expr_cmp e1 e2.
Definition api_sym_expr_eqb (e1 e2 : sym_expr) : bool := sym_expr_eqb e1 e2.
Definition api_sym_expr_hash (e : sym_expr) : Z := sym_expr_hash e.
Definition api_zone_eqb (z1 z2 : zone) : bool := zone_eqb z1 z2.

Definition api_ieee_neg_zero (is_double : bool) : Z := ieee_neg_zero is_double.
Definition api_ieee_is_nan (bits64 : Z) (is_double : bool) : bool :=
  ieee_is_nan bits64 is_double.
Definition api_ieee_is_zero (bits64 : Z) (is_double : bool) : bool :=
  ieee_is_zero bits64 is_double.
Definition api_cval_c99_eq (v1 v2 : cval) : option bool := cval_c99_eq v1 v2.

Definition api_eq_hc_default : eq_hc_hooks := eq_hc_default.
Definition api_mk_eq_hc_hooks
  (intern_eqs : eq_set -> eq_set)
  (fast_eq_eqs : eq_set -> eq_set -> bool)
  (val_eq_eqs : eq_bucket -> eq_bucket -> bool)
  (intern_dep : dep_map -> dep_map)
  (fast_eq_dep : dep_map -> dep_map -> bool)
  (val_eq_dep : dep_bucket -> dep_bucket -> bool)
  (intern_rev : rev_map -> rev_map)
  (fast_eq_rev : rev_map -> rev_map -> bool)
  (val_eq_rev : list sym_expr -> list sym_expr -> bool)
  (intern_zone : zone -> zone)
  (fast_eq_zone : zone -> zone -> bool) : eq_hc_hooks :=
  mk_eq_hc_hooks
    intern_eqs fast_eq_eqs val_eq_eqs
    intern_dep fast_eq_dep val_eq_dep
    intern_rev fast_eq_rev val_eq_rev
    intern_zone fast_eq_zone.

Definition api_dep_empty : dep_map := dep_empty.
(** The bindings in increasing [sym_expr_cmp] key order. *)
Definition api_dep_bindings (dm : dep_map) : list (sym_expr * zone) := dep_bindings dm.
Definition api_dep_find (e : sym_expr) (dm : dep_map) : option zone := dep_find e dm.
Definition api_dep_add (e : sym_expr) (z : zone) (dm : dep_map) : dep_map := dep_add e z dm.
Definition api_dep_add_hc (intern : dep_map -> dep_map) (e : sym_expr) (z : zone)
  (dm : dep_map) : dep_map := dep_add_hc intern e z dm.
Definition api_dep_remove (e : sym_expr) (dm : dep_map) : dep_map := dep_remove e dm.
Definition api_dep_remove_hc (intern : dep_map -> dep_map) (e : sym_expr)
  (dm : dep_map) : dep_map := dep_remove_hc intern e dm.
Definition api_dep_join (dm1 dm2 : dep_map) : dep_map := dep_join dm1 dm2.
Definition api_dep_join_hc (h : eq_hc_hooks) (dm1 dm2 : dep_map) : dep_map :=
  dep_join_hc h dm1 dm2.
Definition api_expr_deps (dm : dep_map) (e : sym_expr) : zone := expr_deps dm e.

(** ========================================================================= *)
(** Section 2: Equivalence classes ([Equality])                               *)
(** ========================================================================= *)

Definition api_eq_pair (e1 e2 : sym_expr) : trivial eq_class := eq_pair e1 e2.
Definition api_eq_mem (e : sym_expr) (c : eq_class) : bool := eq_mem e c.
Definition api_eq_add (e : sym_expr) (c : eq_class) : eq_class := eq_add e c.
Definition api_eq_remove (e : sym_expr) (c : eq_class) : trivial eq_class := eq_remove e c.
Definition api_eq_union (c1 c2 : eq_class) : eq_class := eq_union c1 c2.
Definition api_eq_inter (c1 c2 : eq_class) : trivial eq_class := eq_inter c1 c2.
Definition api_eq_intersects (c1 c2 : eq_class) : bool := eq_intersects c1 c2.
Definition api_eq_subset (c1 c2 : eq_class) : bool := eq_subset c1 c2.
Definition api_eq_equal (c1 c2 : eq_class) : bool := eq_equal c1 c2.
Definition api_eq_filter (p : sym_expr -> bool) (c : eq_class) : trivial eq_class :=
  eq_filter p c.
Definition api_eq_choose (c : eq_class) : option sym_expr := eq_choose c.
Definition api_eq_cardinal (c : eq_class) : nat := eq_cardinal c.

(** ========================================================================= *)
(** Section 3: Partitions ([Equality.Set])                                    *)
(** ========================================================================= *)

Definition api_eqs_empty : eq_set := eqs_empty.
Definition api_eqs_is_empty (s : eq_set) : bool := eqs_is_empty s.
Definition api_eqs_find (e : sym_expr) (s : eq_set) : option eq_class := eqs_find e s.
Definition api_eqs_contains (e : sym_expr) (s : eq_set) : bool := eqs_contains e s.
Definition api_eqs_mem (target : eq_class) (s : eq_set) : bool := eqs_mem target s.
Definition api_eqs_classes (s : eq_set) : list eq_class := eqs_classes s.
Definition api_eqs_unite (e1 e2 : sym_expr) (s : eq_set) : eq_set := eqs_unite e1 e2 s.
Definition api_eqs_unite_hc (h : eq_hc_hooks) (e1 e2 : sym_expr) (s : eq_set) : eq_set :=
  eqs_unite_hc h e1 e2 s.
Definition api_eqs_union (s1 s2 : eq_set) : eq_set := eqs_union s1 s2.
Definition api_eqs_union_hc (h : eq_hc_hooks) (s1 s2 : eq_set) : eq_set :=
  eqs_union_hc h s1 s2.
Definition api_eqs_inter (s1 s2 : eq_set) : eq_set := eqs_inter s1 s2.
Definition api_eqs_inter_hc (h : eq_hc_hooks) (s1 s2 : eq_set) : eq_set :=
  eqs_inter_hc h s1 s2.
Definition api_eqs_subset (s1 s2 : eq_set) : bool := eqs_subset s1 s2.
Definition api_eqs_subset_fast (fast_eq : eq_set -> eq_set -> bool)
  (val_eq : eq_bucket -> eq_bucket -> bool) (s1 s2 : eq_set) : bool :=
  eqs_subset_fast fast_eq val_eq s1 s2.
Definition api_eqs_equal (s1 s2 : eq_set) : bool := eqs_equal s1 s2.
Definition api_eqs_equal_fast (fast_eq : eq_set -> eq_set -> bool)
  (val_eq : eq_bucket -> eq_bucket -> bool) (s1 s2 : eq_set) : bool :=
  eqs_equal_fast fast_eq val_eq s1 s2.
Definition api_eqs_remove_expr (e : sym_expr) (s : eq_set) : eq_set := eqs_remove_expr e s.
Definition api_eqs_remove_expr_hc (h : eq_hc_hooks) (e : sym_expr) (s : eq_set) : eq_set :=
  eqs_remove_expr_hc h e s.
Definition api_eqs_filter_exprs (p : sym_expr -> bool) (s : eq_set) : eq_set :=
  eqs_filter_exprs p s.
Definition api_eqs_filter_exprs_hc (h : eq_hc_hooks) (p : sym_expr -> bool) (s : eq_set)
  : eq_set :=
  eqs_filter_exprs_hc h p s.
Definition api_eqs_kill_zone (dm : dep_map) (z : zone) (s : eq_set) : eq_set :=
  eqs_kill_zone dm z s.
Definition api_eqs_kill_zone_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone) (s : eq_set)
  : eq_set :=
  eqs_kill_zone_hc h dm z s.
Definition api_rev_empty : eq_rev_index := rev_empty.
Definition api_rev_build (eqs : eq_set) (dm : dep_map) : eq_rev_index :=
  rev_build eqs dm.
Definition api_rev_build_hc (h : eq_hc_hooks) (eqs : eq_set) (dm : dep_map) : eq_rev_index :=
  rev_build_hc h eqs dm.
Definition api_eqs_kill_zone_indexed (dm : dep_map) (z : zone) (s : eq_set) (rev : eq_rev_index)
  : eq_set * eq_rev_index :=
  eqs_kill_zone_indexed dm z s rev.
Definition api_eqs_kill_zone_indexed_hc (h : eq_hc_hooks) (dm : dep_map) (z : zone)
  (s : eq_set) (rev : eq_rev_index) : eq_set * eq_rev_index :=
  eqs_kill_zone_indexed_hc h dm z s rev.
Definition api_eqs_cardinal (s : eq_set) : nat := eqs_cardinal s.
Definition api_eqs_choose (s : eq_domain_state) : option eq_class := eqs_choose s.

(** ========================================================================= *)
(** Section 4: Equality abstract domain ([Equality_domain])                   *)
(** ========================================================================= *)

Definition api_state_make (eqs : eq_set) (deps : dep_map) (modified : zone)
  : eq_domain_state :=
  state_make eqs deps modified.
Definition api_state_eqs (s : eq_domain_state) : eq_set := eds_eqs s.
Definition api_state_deps (s : eq_domain_state) : dep_map := eds_deps s.
Definition api_state_modified (s : eq_domain_state) : zone := eds_modified s.
Definition api_state_rev (s : eq_domain_state) : eq_rev_index := eds_rev s.

Definition api_eqd_empty : eq_domain_state := eqd_empty.
Definition api_eqd_top : eq_domain_state := eqd_top.
Definition api_eqd_prune_empty_deps (s : eq_domain_state) : eq_domain_state :=
  eqd_prune_empty_deps s.
Definition api_eqd_add_dep (lv : sym_expr) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_add_dep lv z s.
Definition api_eqd_add_dep_hc (h : eq_hc_hooks) (lv : sym_expr) (z : zone)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_add_dep_hc h lv z s.

Definition api_eqd_is_included (s1 s2 : eq_domain_state) : bool := eqd_is_included s1 s2.
Definition api_eqd_is_included_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : bool :=
  eqd_is_included_hc h s1 s2.
Definition api_eqd_join (s1 s2 : eq_domain_state) : eq_domain_state := eqd_join s1 s2.
Definition api_eqd_join_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_join_hc h s1 s2.
Definition api_eqd_widen (s1 s2 : eq_domain_state) : eq_domain_state := eqd_widen s1 s2.
Definition api_eqd_widen_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_widen_hc h s1 s2.
Definition api_eqd_narrow (s1 s2 : eq_domain_state) : eq_domain_state := eqd_narrow s1 s2.
Definition api_eqd_narrow_hc (h : eq_hc_hooks) (s1 s2 : eq_domain_state) : eq_domain_state :=
  eqd_narrow_hc h s1 s2.
Definition api_eqd_concat (pre post : eq_domain_state) : eq_domain_state := eqd_concat pre post.
Definition api_eqd_concat_hc (h : eq_hc_hooks) (pre post : eq_domain_state)
  : eq_domain_state :=
  eqd_concat_hc h pre post.

Definition api_eqd_kill_zone (kt : kill_type) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_kill_zone kt z s.
Definition api_eqd_kill_zone_hc (h : eq_hc_hooks) (kt : kill_type) (z : zone)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_kill_zone_hc h kt z s.
Definition api_eqd_assign (lv e : sym_expr) (write_zone : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_assign lv e write_zone s.
Definition api_eqd_assign_hc (h : eq_hc_hooks) (lv e : sym_expr) (write_zone : zone)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_assign_hc h lv e write_zone s.
Definition api_eqd_assume_eq (e1 e2 : sym_expr) (no_signed_zero_conflict : bool)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_assume_eq e1 e2 no_signed_zero_conflict s.
Definition api_eqd_assume_eq_hc (h : eq_hc_hooks) (e1 e2 : sym_expr)
  (no_signed_zero_conflict : bool) (s : eq_domain_state) : eq_domain_state :=
  eqd_assume_eq_hc h e1 e2 no_signed_zero_conflict s.
Definition api_eqd_find_equivalents (e : sym_expr) (s : eq_domain_state)
  : list sym_expr :=
  eqd_find_equivalents e s.
Definition api_eqd_substitute (e : sym_expr) (s : eq_domain_state) : sym_expr :=
  eqd_substitute e s.

Definition api_eqd_enter_scope (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_enter_scope z s.
Definition api_eqd_enter_scope_hc (h : eq_hc_hooks) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_enter_scope_hc h z s.
Definition api_eqd_leave_scope (z : zone) (s : eq_domain_state) : eq_domain_state :=
  eqd_leave_scope z s.
Definition api_eqd_leave_scope_hc (h : eq_hc_hooks) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_leave_scope_hc h z s.
Definition api_eqd_start_call (mode : call_init_mode)
  (formals : list (sym_expr * sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_start_call mode formals s.
Definition api_eqd_start_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (formals : list (sym_expr * sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_start_call_hc h mode formals s.
Definition api_eqd_finalize_call (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_call mode pre post.
Definition api_eqd_finalize_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_call_hc h mode pre post.
Definition api_eqd_start_recursive_call (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_start_recursive_call mode subst withdrawal s.
Definition api_eqd_start_recursive_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (s : eq_domain_state) : eq_domain_state :=
  eqd_start_recursive_call_hc h mode subst withdrawal s.
Definition api_eqd_finalize_recursive_call (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_recursive_call mode subst withdrawal pre post.
Definition api_eqd_finalize_recursive_call_hc (h : eq_hc_hooks) (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_recursive_call_hc h mode subst withdrawal pre post.
Definition api_eqd_relate (s : eq_domain_state) : base_set :=
  eqd_relate s.

(** ========================================================================= *)
(** Section 4b: Verified C-expression encoding (#21, #117) & sentinels        *)
(** ========================================================================= *)

Definition api_eq_sentinel (b : base_id) : zone := eq_sentinel b.
Definition api_eq_zone_of_vars (vars : list (base_id * zone)) : zone :=
  eq_zone_of_vars vars.
Definition api_eq_encode_cexp (e : eq_cexp)
  : option (sym_expr * list (sym_expr * zone)) :=
  eq_encode_cexp e.
Definition api_eq_encode_clval (lv : eq_clval)
  : option (sym_expr * list (sym_expr * zone)) :=
  eq_encode_clval lv.
Definition api_eq_register_deps (ds : list (sym_expr * zone)) (s : eq_domain_state)
  : eq_domain_state :=
  eq_register_deps ds s.
Definition api_eq_register_deps_hc (h : eq_hc_hooks) (ds : list (sym_expr * zone))
  (s : eq_domain_state) : eq_domain_state :=
  eq_register_deps_hc h ds s.

(** ========================================================================= *)
(** Section 5: Upstream Frama-C 34.0~beta buggy models (Bugs 1-4 + GH #181)   *)
(** ========================================================================= *)

Definition api_eqd_kill_zone_upstream (kt : kill_type) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_kill_zone_upstream kt z s.
Definition api_eqd_leave_scope_upstream (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  eqd_leave_scope_upstream z s.
Definition api_eqd_finalize_call_upstream (mode : call_init_mode)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_call_upstream mode pre post.
Definition api_eqd_finalize_recursive_call_upstream (mode : call_init_mode)
  (subst : list (base_id * base_id)) (withdrawal : list base_id)
  (pre post : eq_domain_state) : eq_domain_state :=
  eqd_finalize_recursive_call_upstream mode subst withdrawal pre post.
Definition api_eqs_union_upstream (s1 s2 : eq_set) : eq_set :=
  eqs_union_upstream s1 s2.
Definition api_eqs_choose_upstream (s : eq_domain_state) : option eq_class :=
  eqs_choose_upstream s.

(** ========================================================================= *)
(** Section 6: Top-level soundness theorems                                   *)
(** ========================================================================= *)

Theorem api_eq_pair_sound : forall e1 e2 c st,
  api_eq_pair e1 e2 = NonTrivial c ->
  eval_sym_expr st e1 = eval_sym_expr st e2 ->
  gamma_eq_class c st.
Proof. exact eq_pair_sound. Qed.

Theorem api_eq_add_sound : forall e c st,
  strictly_sorted_exprs c ->
  gamma_eq_class c st ->
  (exists e0, In e0 c /\ eval_sym_expr st e = eval_sym_expr st e0) ->
  gamma_eq_class (api_eq_add e c) st.
Proof. exact eq_add_sound. Qed.

Theorem api_eq_remove_sound : forall e c c' st,
  strictly_sorted_exprs c ->
  api_eq_remove e c = NonTrivial c' ->
  gamma_eq_class c st ->
  gamma_eq_class c' st.
Proof. exact eq_remove_sound. Qed.

Theorem api_eq_union_sound : forall c1 c2 st,
  gamma_eq_class c1 st ->
  gamma_eq_class c2 st ->
  (exists e0, In e0 c1 /\ In e0 c2) ->
  gamma_eq_class (api_eq_union c1 c2) st.
Proof. exact eq_union_sound. Qed.

Theorem api_eq_inter_sound_l : forall c1 c2 c st,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  api_eq_inter c1 c2 = NonTrivial c ->
  gamma_eq_class c1 st ->
  gamma_eq_class c st.
Proof. exact eq_inter_sound_l. Qed.

Theorem api_eq_inter_sound_r : forall c1 c2 c st,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  api_eq_inter c1 c2 = NonTrivial c ->
  gamma_eq_class c2 st ->
  gamma_eq_class c st.
Proof. exact eq_inter_sound_r. Qed.

Theorem api_eq_subset_sound : forall c1 c2 st,
  strictly_sorted_exprs c1 ->
  strictly_sorted_exprs c2 ->
  api_eq_subset c1 c2 = true ->
  gamma_eq_class c2 st ->
  gamma_eq_class c1 st.
Proof. exact eq_subset_sound. Qed.

Theorem api_eq_filter_sound : forall p c c' st,
  api_eq_filter p c = NonTrivial c' ->
  gamma_eq_class c st ->
  gamma_eq_class c' st.
Proof. exact eq_filter_sound. Qed.

Theorem api_eqs_empty_sound : forall st,
  gamma_eq_set api_eqs_empty st.
Proof. exact eqs_empty_sound. Qed.

Theorem api_eqs_subset_sound : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  api_eqs_subset s1 s2 = true ->
  gamma_eq_set s2 st ->
  gamma_eq_set s1 st.
Proof. exact eqs_subset_sound. Qed.

Theorem api_eqs_subset_fast_sound : forall fast_eq val_eq s1 s2 st,
  (forall t1 t2, fast_eq t1 t2 = true -> forall k, pt_find k t1 = pt_find k t2) ->
  (forall v1 v2, val_eq v1 v2 = true -> v1 = v2) ->
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  api_eqs_subset_fast fast_eq val_eq s1 s2 = true ->
  gamma_eq_set s2 st ->
  gamma_eq_set s1 st.
Proof. exact eqs_subset_fast_sound. Qed.

Theorem api_eqs_unite_sound : forall e1 e2 s st,
  wf_eq_set s ->
  eval_sym_expr st e1 = eval_sym_expr st e2 ->
  gamma_eq_set s st ->
  gamma_eq_set (api_eqs_unite e1 e2 s) st.
Proof. exact eqs_unite_sound. Qed.

Theorem api_eqs_union_sound : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set s2 st ->
  gamma_eq_set (api_eqs_union s1 s2) st.
Proof. exact eqs_union_sound. Qed.

Theorem api_eqs_inter_sound_l : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s1 st ->
  gamma_eq_set (api_eqs_inter s1 s2) st.
Proof. exact eqs_inter_sound_l. Qed.

Theorem api_eqs_inter_sound_r : forall s1 s2 st,
  wf_eq_set s1 ->
  wf_eq_set s2 ->
  gamma_eq_set s2 st ->
  gamma_eq_set (api_eqs_inter s1 s2) st.
Proof. exact eqs_inter_sound_r. Qed.

Theorem api_eqs_remove_expr_sound : forall e s st,
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (api_eqs_remove_expr e s) st.
Proof. exact eqs_remove_expr_sound. Qed.

Theorem api_eqs_filter_exprs_sound : forall p s st,
  wf_eq_set s ->
  gamma_eq_set s st ->
  gamma_eq_set (api_eqs_filter_exprs p s) st.
Proof. exact eqs_filter_exprs_sound. Qed.

Theorem api_eqs_kill_zone_sound : forall dm zw st1 st2 s,
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (api_eqs_kill_zone dm zw s) st2.
Proof. exact eqs_kill_zone_sound. Qed.

Theorem api_eqs_kill_zone_indexed_eq : forall dm z s rev,
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone z ->
  wf_rev_index s dm rev ->
  fst (api_eqs_kill_zone_indexed dm z s rev) = api_eqs_kill_zone dm z s.
Proof. exact eqs_kill_zone_indexed_eq. Qed.

Theorem api_eqs_kill_zone_indexed_hc_eq : forall h dm z s rev,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone z ->
  wf_rev_index s dm rev ->
  fst (api_eqs_kill_zone_indexed_hc h dm z s rev) = api_eqs_kill_zone_hc h dm z s.
Proof. exact eqs_kill_zone_indexed_hc_eq. Qed.

Theorem api_eqs_kill_zone_indexed_sound : forall dm zw st1 st2 s rev,
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  wf_rev_index s dm rev ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (fst (api_eqs_kill_zone_indexed dm zw s rev)) st2.
Proof. exact eqs_kill_zone_indexed_sound. Qed.

Theorem api_eqs_kill_zone_indexed_hc_sound : forall h dm zw st1 st2 s rev,
  wf_hc_hooks h ->
  wf_eq_set s ->
  wf_dep_map dm ->
  wf_zone zw ->
  wf_rev_index s dm rev ->
  dep_map_sound dm st1 ->
  cstate_agree_outside zw st1 st2 ->
  gamma_eq_set s st1 ->
  gamma_eq_set (fst (api_eqs_kill_zone_indexed_hc h dm zw s rev)) st2.
Proof. exact eqs_kill_zone_indexed_hc_sound. Qed.

Theorem api_eqs_choose_sound : forall s c st,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  api_eqs_choose s = Some c ->
  gamma_eq_class c st.
Proof. exact eqs_choose_sound. Qed.

Theorem api_eqd_empty_sound : forall st,
  dep_map_sound (eds_deps api_eqd_empty) st ->
  gamma_eq_domain api_eqd_empty st.
Proof. exact eqd_empty_sound. Qed.

Theorem api_eqd_top_sound : forall st,
  dep_map_sound (eds_deps api_eqd_top) st ->
  gamma_eq_domain api_eqd_top st.
Proof. exact eqd_top_sound. Qed.

(** Premise-free forms of the two statements above. *)
Theorem api_eqd_empty_sound_total : forall st,
  gamma_eq_domain api_eqd_empty st.
Proof. exact gamma_eq_domain_empty_total. Qed.

Theorem api_eqd_top_sound_total : forall st,
  gamma_eq_domain api_eqd_top st.
Proof. exact gamma_eq_domain_top_total. Qed.

Theorem api_eqd_prune_empty_deps_sound : forall s st,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  gamma_eq_domain (api_eqd_prune_empty_deps s) st.
Proof. exact eqd_prune_empty_deps_sound. Qed.

Theorem api_eqd_add_dep_hc_sound : forall h lv z s st,
  wf_hc_hooks h ->
  gamma_eq_set (eds_eqs s) st ->
  dep_map_sound (eds_deps (api_eqd_add_dep_hc h lv z s)) st ->
  gamma_eq_domain (api_eqd_add_dep_hc h lv z s) st.
Proof. exact eqd_add_dep_hc_sound. Qed.

Theorem api_eqd_is_included_sound : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  api_eqd_is_included s1 s2 = true ->
  gamma_eq_domain s1 st ->
  dep_map_sound (eds_deps s2) st ->
  gamma_eq_domain s2 st.
Proof. exact eqd_is_included_sound. Qed.

Theorem api_eqd_is_included_hc_sound : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  api_eqd_is_included_hc h s1 s2 = true ->
  gamma_eq_domain s1 st ->
  dep_map_sound (eds_deps s2) st ->
  gamma_eq_domain s2 st.
Proof. exact eqd_is_included_hc_sound. Qed.

Theorem api_eqd_join_sound_l : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (api_eqd_join s1 s2) st.
Proof. exact eqd_join_sound_l. Qed.

Theorem api_eqd_join_sound_r : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_join s1 s2) st.
Proof. exact eqd_join_sound_r. Qed.

Theorem api_eqd_join_hc_sound_l : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (api_eqd_join_hc h s1 s2) st.
Proof. exact eqd_join_hc_sound_l. Qed.

Theorem api_eqd_join_hc_sound_r : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_join_hc h s1 s2) st.
Proof. exact eqd_join_hc_sound_r. Qed.

Theorem api_eqd_widen_sound_l : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (api_eqd_widen s1 s2) st.
Proof. exact eqd_widen_sound_l. Qed.

Theorem api_eqd_widen_sound_r : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_widen s1 s2) st.
Proof. exact eqd_widen_sound_r. Qed.

Theorem api_eqd_narrow_sound : forall s1 s2 st,
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_narrow s1 s2) st.
Proof. exact eqd_narrow_sound. Qed.

Theorem api_eqd_narrow_hc_sound : forall h s1 s2 st,
  wf_hc_hooks h ->
  wf_eq_domain_state s1 ->
  wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_narrow_hc h s1 s2) st.
Proof. exact eqd_narrow_hc_sound. Qed.

Theorem api_eqd_concat_sound : forall pre post st_pre st_post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (api_eqd_concat pre post) st_post.
Proof. exact eqd_concat_sound. Qed.

Theorem api_eqd_concat_hc_sound : forall h pre post st_pre st_post,
  wf_hc_hooks h ->
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (api_eqd_concat_hc h pre post) st_post.
Proof. exact eqd_concat_hc_sound. Qed.

Theorem api_eqd_kill_zone_sound : forall kt z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_kill_zone kt z s) st2.
Proof. exact eqd_kill_zone_sound. Qed.

Theorem api_eqd_kill_zone_hc_sound : forall h kt z s st1 st2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_kill_zone_hc h kt z s) st2.
Proof. exact eqd_kill_zone_hc_sound. Qed.

Theorem api_eqd_assign_sound : forall lv e wz s st1 st2,
  wf_eq_domain_state s ->
  wf_zone wz ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside wz st1 st2 ->
  (is_lval lv = true ->
   expr_is_volatile lv = false ->
   expr_is_volatile e = false ->
   scalar_ty_eqb (expr_ty lv) (expr_ty e) = true ->
   zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz ->
   eval_sym_expr st2 lv = eval_sym_expr st1 e) ->
  gamma_eq_domain (api_eqd_assign lv e wz s) st2.
Proof. exact eqd_assign_sound. Qed.

Theorem api_eqd_assign_hc_sound : forall h lv e wz s st1 st2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  wf_zone wz ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside wz st1 st2 ->
  (is_lval lv = true ->
   expr_is_volatile lv = false ->
   expr_is_volatile e = false ->
   scalar_ty_eqb (expr_ty lv) (expr_ty e) = true ->
   zones_disjoint (lval_indirect_deps (eds_deps s) lv) wz ->
   eval_sym_expr st2 lv = eval_sym_expr st1 e) ->
  gamma_eq_domain (api_eqd_assign_hc h lv e wz s) st2.
Proof. exact eqd_assign_hc_sound. Qed.

Theorem api_eqd_assume_eq_sound : forall e1 e2 nsz s st v1 v2,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  eval_sym_expr st e1 = Some v1 ->
  eval_sym_expr st e2 = Some v2 ->
  cval_has_ty v1 (expr_ty e1) ->
  cval_has_ty v2 (expr_ty e2) ->
  cval_c99_eq v1 v2 = Some true ->
  (nsz = true ->
   match v1, v2 with
   | CVFloat a d1, CVFloat b d2 =>
       ~ (ieee_is_zero a d1 = true /\ ieee_is_zero b d2 = true /\ a <> b)
   | _, _ => True
   end) ->
  gamma_eq_domain (api_eqd_assume_eq e1 e2 nsz s) st.
Proof. exact eqd_assume_eq_sound. Qed.

Theorem api_eqd_assume_eq_hc_sound : forall h e1 e2 nsz s st v1 v2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  eval_sym_expr st e1 = Some v1 ->
  eval_sym_expr st e2 = Some v2 ->
  cval_has_ty v1 (expr_ty e1) ->
  cval_has_ty v2 (expr_ty e2) ->
  cval_c99_eq v1 v2 = Some true ->
  (nsz = true ->
   match v1, v2 with
   | CVFloat a d1, CVFloat b d2 =>
       ~ (ieee_is_zero a d1 = true /\ ieee_is_zero b d2 = true /\ a <> b)
   | _, _ => True
   end) ->
  gamma_eq_domain (api_eqd_assume_eq_hc h e1 e2 nsz s) st.
Proof. exact eqd_assume_eq_hc_sound. Qed.

Theorem api_eqd_find_equivalents_sound : forall e s st e',
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  In e' (api_eqd_find_equivalents e s) ->
  e' <> e /\ eval_sym_expr st e' = eval_sym_expr st e.
Proof. exact eqd_find_equivalents_sound. Qed.

Theorem api_eqd_substitute_sound : forall e s st,
  wf_eq_domain_state s ->
  gamma_eq_domain s st ->
  eval_sym_expr st (api_eqd_substitute e s) = eval_sym_expr st e.
Proof. exact eqd_substitute_sound. Qed.

Theorem api_eqd_enter_scope_sound : forall z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_enter_scope z s) st2.
Proof. exact eqd_enter_scope_sound. Qed.

Theorem api_eqd_leave_scope_sound : forall z s st1 st2,
  wf_eq_domain_state s ->
  wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_leave_scope z s) st2.
Proof. exact eqd_leave_scope_sound. Qed.

Theorem api_eqd_start_call_sound : forall mode formals s st1 st2,
  wf_eq_domain_state s ->
  gamma_eq_domain s st1 ->
  exec_bind_formals (eds_deps s) formals st1 st2 ->
  gamma_eq_domain (api_eqd_start_call mode formals s)
    (match mode with CallISEmpty => st1 | _ => st2 end).
Proof. exact eqd_start_call_sound. Qed.

Theorem api_eqd_start_call_hc_sound : forall h mode formals s st1 st2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  gamma_eq_domain s st1 ->
  exec_bind_formals (eds_deps s) formals st1 st2 ->
  gamma_eq_domain (api_eqd_start_call_hc h mode formals s)
    (match mode with CallISEmpty => st1 | _ => st2 end).
Proof. exact eqd_start_call_hc_sound. Qed.

Theorem api_eqd_finalize_call_sound : forall mode pre post st_pre st_post,
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (api_eqd_finalize_call mode pre post) st_post.
Proof. exact eqd_finalize_call_sound. Qed.

Theorem api_eqd_finalize_call_hc_sound : forall h mode pre post st_pre st_post,
  wf_hc_hooks h ->
  wf_eq_domain_state pre ->
  wf_eq_domain_state post ->
  gamma_eq_domain pre st_pre ->
  gamma_eq_domain post st_post ->
  cstate_agree_outside (eds_modified post) st_pre st_post ->
  gamma_eq_domain (api_eqd_finalize_call_hc h mode pre post) st_post.
Proof. exact eqd_finalize_call_hc_sound. Qed.

Theorem api_eqd_start_recursive_call_sound : forall mode subst withdrawal s st_pre st_callee,
  wf_eq_domain_state s ->
  gamma_eq_domain s st_pre ->
  dep_map_sound (eds_deps s) st_callee ->
  Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
  Forall (fun w => 0 <= w) withdrawal ->
  (forall b p,
     ~ In b (map fst subst) ->
     ~ In b (map snd subst) ->
     ~ In b withdrawal ->
     st_pre b p = st_callee b p) ->
  gamma_eq_domain (api_eqd_start_recursive_call mode subst withdrawal s) st_callee.
Proof. exact eqd_start_recursive_call_sound. Qed.

Theorem api_eqd_start_recursive_call_hc_sound :
  forall h mode subst withdrawal s st_pre st_callee,
    wf_hc_hooks h ->
    wf_eq_domain_state s ->
    gamma_eq_domain s st_pre ->
    dep_map_sound (eds_deps s) st_callee ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun w => 0 <= w) withdrawal ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_pre b p = st_callee b p) ->
    gamma_eq_domain (api_eqd_start_recursive_call_hc h mode subst withdrawal s) st_callee.
Proof. exact eqd_start_recursive_call_hc_sound. Qed.

Theorem api_eqd_finalize_recursive_call_sound :
  forall mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final,
    wf_eq_domain_state pre ->
    wf_eq_domain_state post ->
    gamma_eq_domain pre st_pre ->
    gamma_eq_domain post st_callee_out ->
    dep_map_sound (eds_deps post) st_final ->
    cstate_agree_outside (eds_modified post) st_callee_in st_callee_out ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun w => 0 <= w) withdrawal ->
    (forall c o p, In (c, o) subst -> st_callee_in c p = st_pre o p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_callee_in b p = st_pre b p) ->
    (forall c o p, In (c, o) subst -> st_final o p = st_callee_out c p) ->
    (forall w p, In w withdrawal -> ~ In w (map snd subst) -> st_final w p = st_pre w p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_final b p = st_callee_out b p) ->
    gamma_eq_domain (api_eqd_finalize_recursive_call mode subst withdrawal pre post) st_final.
Proof. exact eqd_finalize_recursive_call_sound. Qed.

Theorem api_eqd_finalize_recursive_call_hc_sound :
  forall h mode subst withdrawal pre post st_pre st_callee_in st_callee_out st_final,
    wf_hc_hooks h ->
    wf_eq_domain_state pre ->
    wf_eq_domain_state post ->
    gamma_eq_domain pre st_pre ->
    gamma_eq_domain post st_callee_out ->
    dep_map_sound (eds_deps post) st_final ->
    cstate_agree_outside (eds_modified post) st_callee_in st_callee_out ->
    Forall (fun p => 0 <= fst p /\ 0 <= snd p) subst ->
    Forall (fun w => 0 <= w) withdrawal ->
    (forall c o p, In (c, o) subst -> st_callee_in c p = st_pre o p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_callee_in b p = st_pre b p) ->
    (forall c o p, In (c, o) subst -> st_final o p = st_callee_out c p) ->
    (forall w p, In w withdrawal -> ~ In w (map snd subst) -> st_final w p = st_pre w p) ->
    (forall b p,
       ~ In b (map fst subst) ->
       ~ In b (map snd subst) ->
       ~ In b withdrawal ->
       st_final b p = st_callee_out b p) ->
    gamma_eq_domain (api_eqd_finalize_recursive_call_hc h mode subst withdrawal pre post) st_final.
Proof. exact eqd_finalize_recursive_call_hc_sound. Qed.

Theorem api_eqd_relate_sound : forall s c e b p,
  wf_eq_domain_state s ->
  eqs_find e (eds_eqs s) = Some c ->
  gamma_zone (expr_deps (eds_deps s) e) b p ->
  bs_mem b (api_eqd_relate s).
Proof. exact eqd_relate_sound. Qed.

Theorem api_eq_encode_cexp_sound : forall st e1 e2 k1 k2 d1 d2,
  cstate_ptr_typed st ->
  api_eq_encode_cexp e1 = Some (k1, d1) ->
  api_eq_encode_cexp e2 = Some (k2, d2) ->
  k1 = k2 ->
  eval_eq_cexp st e1 = eval_eq_cexp st e2.
Proof. exact eq_encode_cexp_sound. Qed.

Theorem api_eq_encode_float_signed_zero_distinct :
  forall k_pos d_pos k_neg d_neg,
    (api_eq_encode_cexp (ECConstF64 0) = Some (k_pos, d_pos) ->
     api_eq_encode_cexp (ECConstF64 (ieee_neg_zero true)) = Some (k_neg, d_neg) ->
     k_pos <> k_neg) /\
    (api_eq_encode_cexp (ECConstF32 0) = Some (k_pos, d_pos) ->
     api_eq_encode_cexp (ECConstF32 (ieee_neg_zero false)) = Some (k_neg, d_neg) ->
     k_pos <> k_neg).
Proof. exact eq_encode_float_signed_zero_distinct. Qed.

Theorem api_eq_encode_cexp_deps_complete : forall e k ds,
  api_eq_encode_cexp e = Some (k, ds) ->
  forall sub, In sub (lval_subexprs k) -> exists z, In (sub, z) ds.
Proof. exact eq_encode_cexp_deps_complete. Qed.

(** ========================================================================= *)
(** Frama-C-facing compositions                                               *)
(** ========================================================================= *)

(** Join, widening and narrowing that first apply the caller's state equality
    test. The right-hand join and widening statements ask that the test imply
    equality. *)
Definition api_eqd_join_fast_hc (h : eq_hc_hooks)
    (eq : eq_domain_state -> eq_domain_state -> bool) (s1 s2 : eq_domain_state)
  : eq_domain_state :=
  if eq s1 s2 then s1 else eqd_join_hc h s1 s2.

Definition api_eqd_widen_fast_hc (h : eq_hc_hooks)
    (eq : eq_domain_state -> eq_domain_state -> bool) (s1 s2 : eq_domain_state)
  : eq_domain_state :=
  if eq s1 s2 then s1 else eqd_widen_hc h s1 s2.

Definition api_eqd_narrow_fast_hc (h : eq_hc_hooks)
    (eq : eq_domain_state -> eq_domain_state -> bool) (s1 s2 : eq_domain_state)
  : eq_domain_state :=
  if eq s1 s2 then s1 else eqd_narrow_hc h s1 s2.

(** A kill followed by the canonicalisation of empty partitions. *)
Definition api_eqd_kill_prune_hc (h : eq_hc_hooks) (kt : kill_type) (z : zone)
    (s : eq_domain_state) : eq_domain_state :=
  eqd_prune_empty_deps (eqd_kill_zone_hc h kt z s).

(** Scope entry and exit; a state whose partition is empty is returned as it is. *)
Definition api_eqd_enter_scope_fast_hc (h : eq_hc_hooks) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  if eqs_is_empty (eds_eqs s) then s else eqd_prune_empty_deps (eqd_enter_scope_hc h z s).

Definition api_eqd_leave_scope_fast_hc (h : eq_hc_hooks) (z : zone) (s : eq_domain_state)
  : eq_domain_state :=
  if eqs_is_empty (eds_eqs s) then s else eqd_prune_empty_deps (eqd_leave_scope_hc h z s).

(** An equality assumption: [Some (e1, e2, nsz, ds)] registers the dependencies
    [ds] of the two keys, then assumes [e1 = e2] under the signed-zero flag [nsz];
    [None], for a condition the caller does not encode, returns the state as it is. *)
Definition api_eqd_assume_eq_hc_opt (h : eq_hc_hooks)
    (o : option (sym_expr * sym_expr * bool * list (sym_expr * zone)))
    (s : eq_domain_state) : eq_domain_state :=
  match o with
  | None => s
  | Some (e1, e2, nsz, ds) => eqd_assume_eq_hc h e1 e2 nsz (eq_register_deps_hc h ds s)
  end.

Theorem api_eqd_join_fast_hc_sound_l : forall h eq s1 s2 st,
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (api_eqd_join_fast_hc h eq s1 s2) st.
Proof.
  intros h eq s1 s2 st Hh H1 H2 Hg. unfold api_eqd_join_fast_hc.
  destruct (eq s1 s2); [exact Hg | exact (eqd_join_hc_sound_l h s1 s2 st Hh H1 H2 Hg)].
Qed.

Theorem api_eqd_join_fast_hc_sound_r : forall h eq s1 s2 st,
  (forall a b, eq a b = true -> a = b) ->
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_join_fast_hc h eq s1 s2) st.
Proof.
  intros h eq s1 s2 st Heq Hh H1 H2 Hg. unfold api_eqd_join_fast_hc.
  destruct (eq s1 s2) eqn:E.
  - rewrite (Heq s1 s2 E). exact Hg.
  - exact (eqd_join_hc_sound_r h s1 s2 st Hh H1 H2 Hg).
Qed.

Theorem api_eqd_widen_fast_hc_sound_l : forall h eq s1 s2 st,
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st ->
  gamma_eq_domain (api_eqd_widen_fast_hc h eq s1 s2) st.
Proof.
  intros h eq s1 s2 st Hh H1 H2 Hg. unfold api_eqd_widen_fast_hc, eqd_widen_hc.
  destruct (eq s1 s2); [exact Hg | exact (eqd_join_hc_sound_l h s1 s2 st Hh H1 H2 Hg)].
Qed.

Theorem api_eqd_widen_fast_hc_sound_r : forall h eq s1 s2 st,
  (forall a b, eq a b = true -> a = b) ->
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_widen_fast_hc h eq s1 s2) st.
Proof.
  intros h eq s1 s2 st Heq Hh H1 H2 Hg. unfold api_eqd_widen_fast_hc, eqd_widen_hc.
  destruct (eq s1 s2) eqn:E.
  - rewrite (Heq s1 s2 E). exact Hg.
  - exact (eqd_join_hc_sound_r h s1 s2 st Hh H1 H2 Hg).
Qed.

Theorem api_eqd_narrow_fast_hc_sound : forall h eq s1 s2 st,
  wf_hc_hooks h -> wf_eq_domain_state s1 -> wf_eq_domain_state s2 ->
  gamma_eq_domain s1 st -> gamma_eq_domain s2 st ->
  gamma_eq_domain (api_eqd_narrow_fast_hc h eq s1 s2) st.
Proof.
  intros h eq s1 s2 st Hh H1 H2 Hg1 Hg2. unfold api_eqd_narrow_fast_hc.
  destruct (eq s1 s2); [exact Hg1 | exact (eqd_narrow_hc_sound h s1 s2 st Hh H1 H2 Hg1 Hg2)].
Qed.

Theorem api_eqd_kill_prune_hc_sound : forall h kt z s st1 st2,
  wf_hc_hooks h -> wf_eq_domain_state s -> wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_kill_prune_hc h kt z s) st2.
Proof.
  intros h kt z s st1 st2 Hh Hw Hz Hg Hd Ha. unfold api_eqd_kill_prune_hc.
  apply eqd_prune_empty_deps_sound.
  - apply eqd_kill_zone_hc_wf; assumption.
  - exact (eqd_kill_zone_hc_sound h kt z s st1 st2 Hh Hw Hz Hg Hd Ha).
Qed.

Theorem api_eqd_enter_scope_fast_hc_sound : forall h z s st1 st2,
  wf_hc_hooks h -> wf_eq_domain_state s -> wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_enter_scope_fast_hc h z s) st2.
Proof.
  intros h z s st1 st2 Hh Hw Hz Hg Hd Ha. unfold api_eqd_enter_scope_fast_hc.
  destruct (eqs_is_empty (eds_eqs s)) eqn:E.
  - apply eqs_is_empty_iff in E. split; [rewrite E; apply eqs_empty_sound | exact Hd].
  - exact (api_eqd_kill_prune_hc_sound h KDeleted z s st1 st2 Hh Hw Hz Hg Hd Ha).
Qed.

Theorem api_eqd_leave_scope_fast_hc_sound : forall h z s st1 st2,
  wf_hc_hooks h -> wf_eq_domain_state s -> wf_zone z ->
  gamma_eq_domain s st1 ->
  dep_map_sound (eds_deps s) st2 ->
  cstate_agree_outside z st1 st2 ->
  gamma_eq_domain (api_eqd_leave_scope_fast_hc h z s) st2.
Proof.
  intros h z s st1 st2 Hh Hw Hz Hg Hd Ha. unfold api_eqd_leave_scope_fast_hc.
  destruct (eqs_is_empty (eds_eqs s)) eqn:E.
  - apply eqs_is_empty_iff in E. split; [rewrite E; apply eqs_empty_sound | exact Hd].
  - exact (api_eqd_kill_prune_hc_sound h KDeleted z s st1 st2 Hh Hw Hz Hg Hd Ha).
Qed.

Theorem api_eqd_assume_eq_hc_opt_none : forall h s,
  api_eqd_assume_eq_hc_opt h None s = s.
Proof. reflexivity. Qed.

Theorem api_eqd_assume_eq_hc_opt_some : forall h e1 e2 nsz ds s,
  api_eqd_assume_eq_hc_opt h (Some (e1, e2, nsz, ds)) s =
  api_eqd_assume_eq_hc h e1 e2 nsz (api_eq_register_deps_hc h ds s).
Proof. reflexivity. Qed.

Theorem api_eqd_assume_eq_hc_opt_none_sound : forall h s st,
  gamma_eq_domain s st ->
  gamma_eq_domain (api_eqd_assume_eq_hc_opt h None s) st.
Proof. intros h s st Hg. exact Hg. Qed.

(** The premises of [api_eqd_add_dep_hc_sound] for the registered dependencies
    (the partition of [s] holds, the dependency map after registration is sound),
    then those of [api_eqd_assume_eq_hc_sound] for the two keys. *)
Theorem api_eqd_assume_eq_hc_opt_some_sound : forall h e1 e2 nsz ds s st v1 v2,
  wf_hc_hooks h ->
  wf_eq_domain_state s ->
  Forall (fun p => wf_zone (snd p)) ds ->
  gamma_eq_set (eds_eqs s) st ->
  dep_map_sound (eds_deps (api_eq_register_deps_hc h ds s)) st ->
  eval_sym_expr st e1 = Some v1 ->
  eval_sym_expr st e2 = Some v2 ->
  cval_has_ty v1 (expr_ty e1) ->
  cval_has_ty v2 (expr_ty e2) ->
  cval_c99_eq v1 v2 = Some true ->
  (nsz = true ->
   match v1, v2 with
   | CVFloat a d1, CVFloat b d2 =>
       ~ (ieee_is_zero a d1 = true /\ ieee_is_zero b d2 = true /\ a <> b)
   | _, _ => True
   end) ->
  gamma_eq_domain (api_eqd_assume_eq_hc_opt h (Some (e1, e2, nsz, ds)) s) st.
Proof.
  intros h e1 e2 nsz ds s st v1 v2 Hh Hw Hds Hge Hdm H1 H2 Ht1 Ht2 Hc Hz.
  assert (Heqs : forall l s', eds_eqs (eq_register_deps_hc h l s') = eds_eqs s').
  { intros l. unfold eq_register_deps_hc.
    induction l as [| [k z] tl IH]; intros s'; simpl; [reflexivity |].
    rewrite IH. unfold eqd_add_dep_hc. destruct (dep_find k (eds_deps s')); [| reflexivity].
    destruct (hc_fast_eq_zone h z0 (hc_intern_zone h z) || zone_eqb z0 (hc_intern_zone h z));
      reflexivity. }
  assert (Hg : gamma_eq_domain (eq_register_deps_hc h ds s) st).
  { split; [rewrite Heqs; exact Hge | exact Hdm]. }
  exact (eqd_assume_eq_hc_sound h e1 e2 nsz (eq_register_deps_hc h ds s) st v1 v2 Hh
           (eq_register_deps_hc_wf h ds s Hh Hw Hds) Hg H1 H2 Ht1 Ht2 Hc Hz).
Qed.
