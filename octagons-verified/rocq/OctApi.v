From Stdlib Require Import ZArith Bool List.
From HptmapVerified Require Import HptTree HptSet.
From IvalVerified Require Import IvalSpec.
From OctagonsVerified Require Import OctTypes OctDiamond OctLattice OctTransfer OctCexp.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Unified OCaml-extraction-friendly [OCTAGONS_CORE] API module              *)
(** Re-exports all scalar, diamond, lattice, invalidation, query, and         *)
(** transfer operations with clean non-dependent types (zero dependent casts, *)
(** zero [Obj.magic], zero [assert false] in extracted OCaml).                *)
(** ========================================================================= *)

(** ========================================================================= *)
(** 1. Canonical pairs & scalar [oct_val] operations                          *)
(** ========================================================================= *)

Definition api_make_pair (x y : var_id) : option (var_pair * bool) :=
  OctTypes.make_pair x y.

Definition api_ov_top (k : var_kind) : oct_val :=
  OctTypes.ov_top k.

Definition api_ov_is_top (v : oct_val) : bool :=
  OctTypes.ov_is_top v.

Definition api_ov_kind (v : oct_val) : var_kind :=
  OctTypes.ov_kind v.

Definition api_ov_singleton_int (z : Z) : oct_val :=
  OctDiamond.ov_singleton_int z.

Definition api_ov_range_int (mn mx : option Z) : oct_val :=
  OctDiamond.ov_range_int mn mx.

Definition api_ov_singleton_float (f : flt64) : oct_val :=
  OctDiamond.ov_singleton_float f.

Definition api_ov_is_included (v1 v2 : oct_val) : bool :=
  OctDiamond.ov_is_included v1 v2.

Definition api_ov_join (v1 v2 : oct_val) : oct_val :=
  OctDiamond.ov_join v1 v2.

Definition api_ov_narrow (v1 v2 : oct_val) : oct_result oct_val :=
  OctDiamond.ov_narrow v1 v2.

Definition api_ov_widen (hints : list Z) (v1 v2 : oct_val) : oct_val :=
  OctDiamond.ov_widen hints v1 v2.

Definition api_ov_neg (v : oct_val) : oct_val :=
  OctDiamond.ov_neg v.

Definition api_ov_add (v1 v2 : oct_val) : oct_val :=
  OctDiamond.ov_add v1 v2.

Definition api_ov_sub (v1 v2 : oct_val) : oct_val :=
  OctDiamond.ov_sub v1 v2.

Definition api_ov_apply (op : operation) (v1 v2 : oct_val) : oct_val :=
  OctDiamond.ov_apply op v1 v2.

(** ========================================================================= *)
(** 2. Diamond operations                                                     *)
(** ========================================================================= *)

Definition api_diamond_top (k : var_kind) : diamond :=
  OctDiamond.diamond_top k.

Definition api_diamond_is_top (d : diamond) : bool :=
  OctDiamond.diamond_is_top d.

Definition api_diamond_make (op : operation) (v : oct_val) : diamond :=
  OctDiamond.diamond_make op v.

Definition api_diamond_swap (sw : bool) (d : diamond) : diamond :=
  OctDiamond.diamond_swap sw d.

Definition api_diamond_neg (d : diamond) : diamond :=
  OctDiamond.diamond_neg d.

Definition api_diamond_is_included (d1 d2 : diamond) : bool :=
  OctDiamond.diamond_is_included d1 d2.

Definition api_diamond_join (d1 d2 : diamond) : diamond :=
  OctDiamond.diamond_join d1 d2.

Definition api_diamond_narrow (d1 d2 : diamond) : oct_result diamond :=
  OctDiamond.diamond_narrow d1 d2.

Definition api_diamond_widen (hints : list Z) (d1 d2 : diamond) : diamond :=
  OctDiamond.diamond_widen hints d1 d2.

Definition api_diamond_from_intervals (v1 v2 : oct_val) : diamond :=
  OctDiamond.diamond_from_intervals v1 v2.

Definition api_diamond_transitive (d_xy d_yz : diamond) : oct_result diamond :=
  OctDiamond.diamond_transitive d_xy d_yz.

(** ========================================================================= *)
(** 3. Octagon state constructors, queries, lattice, and invalidation         *)
(** ========================================================================= *)

Definition api_oct_top : oct_state :=
  OctLattice.oct_top.

Definition api_oct_is_top (st : oct_state) : bool :=
  OctLattice.oct_is_top st.

Definition api_oct_find (p : var_pair) (st : oct_state) : option diamond :=
  OctTypes.oct_find p st.

Definition api_itv_find (v : var_id) (st : oct_state) : option oct_val :=
  OctTypes.itv_find v st.

Definition api_rel_find (v : var_id) (st : oct_state) : list var_id :=
  OctTypes.rel_find v st.

Definition api_dep_find (v : var_id) (st : oct_state) : list zone_id :=
  OctTypes.dep_find v st.

Definition api_oct_related_diamonds (x : var_id) (st : oct_state) : list (var_id * diamond) :=
  OctLattice.oct_related_diamonds x st.

Definition api_oct_set_interval (v : var_id) (ov : oct_val) (st : oct_state) : oct_state :=
  OctLattice.oct_set_interval v ov st.

Definition api_oct_narrow_interval (v : var_id) (ov : oct_val) (st : oct_state)
  : oct_result oct_state :=
  OctLattice.oct_narrow_interval v ov st.

Definition api_oct_set_deps (v : var_id) (zs : list zone_id) (st : oct_state) : oct_state :=
  OctLattice.oct_set_deps v zs st.

Definition api_oct_add_diamond (saturate : bool) (x y : var_id) (d : diamond) (st : oct_state)
  : oct_result oct_state :=
  OctLattice.oct_add_diamond saturate x y d st.

Definition api_oct_add (saturate : bool) (x y : var_id) (op : operation) (v : oct_val)
  (st : oct_state) : oct_result oct_state :=
  OctLattice.oct_add saturate x y op v st.

Definition api_oct_is_included (st1 st2 : oct_state) : bool :=
  OctLattice.oct_is_included st1 st2.

Definition api_oct_join (infer_itvs : bool) (st1 st2 : oct_state) : oct_state :=
  OctLattice.oct_join infer_itvs st1 st2.

Definition api_oct_narrow (st1 st2 : oct_state) : oct_result oct_state :=
  OctLattice.oct_narrow st1 st2.

Definition api_oct_widen (infer_itvs : bool) (hints : list Z) (st1 st2 : oct_state) : oct_state :=
  OctLattice.oct_widen infer_itvs hints st1 st2.

Definition api_oct_forget_var (x : var_id) (st : oct_state) : oct_state :=
  OctLattice.oct_forget_var x st.

Definition api_oct_kill_zone (z : zone_id) (st : oct_state) : oct_state :=
  OctLattice.oct_kill_zone z st.

Definition api_oct_kill_zones (zs : list zone_id) (st : oct_state) : oct_state :=
  OctLattice.oct_kill_zones zs st.

(** ========================================================================= *)
(** 4. Forward evaluation, backward guards, and assignment transfer functions *)
(** ========================================================================= *)

Definition api_oct_eval_add (x y : var_id) (k : var_kind) (st : oct_state) : oct_val :=
  OctTransfer.oct_eval_add x y k st.

Definition api_oct_eval_sub (x y : var_id) (k : var_kind) (st : oct_state) : oct_val :=
  OctTransfer.oct_eval_sub x y k st.

Definition api_oct_eval_cmp (op : oct_rel_op) (x y : var_id) (k : var_kind) (st : oct_state)
  : oct_truth :=
  OctTransfer.oct_eval_cmp op x y k st.

Definition api_oct_infer_var_interval (x : var_id) (k : var_kind) (st : oct_state) : oct_val :=
  OctTransfer.oct_infer_var_interval x k st.

Definition api_oct_assume_rel (saturate : bool) (x y : var_id) (op_arith : operation)
  (cmp : oct_rel_op) (c : Z) (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assume_rel saturate x y op_arith cmp c st.

Definition api_oct_assume_cmp (saturate : bool) (x y : var_id) (cmp : oct_rel_op)
  (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assume_cmp saturate x y cmp st.

Definition api_oct_reduce_from_intervals (x : var_id) (k : var_kind) (st : oct_state)
  : oct_result oct_state :=
  OctTransfer.oct_reduce_from_intervals x k st.

Definition api_oct_assign_const (x : var_id) (c : oct_val) (st : oct_state) : oct_state :=
  OctTransfer.oct_assign_const x c st.

Definition api_oct_assign_copy_offset (saturate : bool) (x y : var_id) (neg_y : bool)
  (c : oct_val) (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assign_copy_offset saturate x y neg_y c st.

Definition api_oct_assign_self_shift (x : var_id) (neg_x : bool) (delta : oct_val)
  (st : oct_state) : oct_state :=
  OctTransfer.oct_assign_self_shift x neg_x delta st.

Definition api_oct_assign_unknown (x : var_id) (st : oct_state) : oct_state :=
  OctTransfer.oct_assign_unknown x st.

Definition api_oct_assign_int_checked (saturate : bool) (bits : Z) (signed : bool)
  (x y : var_id) (neg_y : bool) (c : Z) (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assign_int_checked saturate bits signed x y neg_y c st.

(** ========================================================================= *)
(** 4b. Verified C-expression rewriting, #9/#10/#32 guards & extended state   *)
(** ========================================================================= *)

Definition api_ov_scale_int (k : Z) (v : oct_val) : oct_val :=
  OctCexp.ov_scale_int k v.

Definition api_omz_bottom : oct_mzone :=
  OctCexp.omz_bottom.

Definition api_omz_top : oct_mzone :=
  OctCexp.omz_top.

Definition api_omz_join (z1 z2 : oct_mzone) : oct_mzone :=
  OctCexp.omz_join z1 z2.

Definition api_omz_narrow (z1 z2 : oct_mzone) : oct_mzone :=
  OctCexp.omz_narrow z1 z2.

Definition api_omz_intersects (z1 z2 : oct_mzone) : bool :=
  OctCexp.omz_intersects z1 z2.

Definition api_omz_is_included (z1 z2 : oct_mzone) : bool :=
  OctCexp.omz_is_included z1 z2.

Definition api_oct_ext_top : oct_ext_state :=
  OctCexp.oct_ext_top.

Definition api_oct_ext_empty : oct_ext_state :=
  OctCexp.oct_ext_empty.

Definition api_oct_ext_is_included (s1 s2 : oct_ext_state) : bool :=
  OctCexp.oct_ext_is_included s1 s2.

Definition api_oct_ext_join (infer_itvs : bool) (s1 s2 : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_join infer_itvs s1 s2.

Definition api_oct_ext_widen (infer_itvs : bool) (hints : list Z) (s1 s2 : oct_ext_state)
  : oct_ext_state :=
  OctCexp.oct_ext_widen infer_itvs hints s1 s2.

Definition api_oct_ext_narrow (s1 s2 : oct_ext_state) : oct_result oct_ext_state :=
  OctCexp.oct_ext_narrow s1 s2.

Definition api_oct_ext_remove_var (v : var_id) (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_remove_var v s.

Definition api_oct_ext_register_var (d : oct_vdep) (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_register_var d s.

Definition api_oct_ext_set_interval (infer_itvs : bool) (d : oct_vdep) (ov : oct_val)
  (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_set_interval infer_itvs d ov s.

Definition api_oct_ext_add_rel (saturate infer_itvs : bool)
  (dx dy : option oct_vdep) (x y : var_id) (op : operation) (v : oct_val)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  OctCexp.oct_ext_add_rel saturate infer_itvs dx dy x y op v s.

Definition api_oct_ext_kill_mzone (z : oct_mzone) (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_kill_mzone z s.

Definition api_oct_ext_kill_varinfos (base_ids : list zone_id) (z : oct_mzone)
  (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_kill_varinfos base_ids z s.

Definition api_oct_rewrite_exp (ce : oct_cexp) : list oct_lin :=
  OctCexp.oct_rewrite_exp ce.

Definition api_oct_rewrite_binop (op : operation) (e1 e2 : oct_cexp) : list oct_rewritten :=
  OctCexp.oct_rewrite_binop op e1 e2.

Definition api_oct_make_octagons (ce : oct_cexp) (ov : oct_val) : list oct_constraint :=
  OctCexp.oct_make_octagons ce ov.

Definition api_oct_eval_cexp (st : oct_state) (ce : oct_cexp) : option (oct_result oct_val) :=
  OctCexp.oct_eval_cexp st ce.

Definition api_oct_assign_cexp
  (saturate infer_itvs : bool)
  (lhs_var : var_id)
  (lhs_data lhs_indirect : oct_mzone)
  (lhs_val : option oct_val)
  (lhs_cexp rhs_cexp : oct_cexp)
  (rhs_var_deps : list oct_vdep)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  OctCexp.oct_assign_cexp saturate infer_itvs lhs_var lhs_data lhs_indirect
    lhs_val lhs_cexp rhs_cexp rhs_var_deps s.

Definition api_oct_finalize_recursive
  (intraprocedural : bool)
  (subst : list (oct_mzone * oct_mzone))
  (pre post : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_finalize_recursive intraprocedural subst pre post.

(** ========================================================================= *)
(** 4c. Hash-consing hooks, HptmapVerified queries, & parametric *_hc API     *)
(** ========================================================================= *)

Definition api_oct_hc_default : oct_hc_hooks :=
  OctTypes.oct_hc_default.

Definition api_mk_oct_hc_hooks
  (intern_row : oct_row -> oct_row)
  (fast_eq_row : oct_row -> oct_row -> bool)
  (val_eq_diam : diamond -> diamond -> bool)
  (intern_oct : oct_map -> oct_map)
  (fast_eq_oct : oct_map -> oct_map -> bool)
  (intern_itv : itv_map -> itv_map)
  (fast_eq_itv : itv_map -> itv_map -> bool)
  (val_eq_ov : oct_val -> oct_val -> bool)
  (intern_pset : pset -> pset)
  (fast_eq_pset : pset -> pset -> bool)
  (intern_pmap : ptree pset -> ptree pset)
  (fast_eq_pmap : ptree pset -> ptree pset -> bool)
  (intern_omz : omz_map -> omz_map)
  (fast_eq_omz : omz_map -> omz_map -> bool)
  (val_eq_br : bit_ranges -> bit_ranges -> bool)
  (intern_vdep : vdep_map -> vdep_map)
  (fast_eq_vdep : vdep_map -> vdep_map -> bool)
  (val_eq_vdep : oct_vdep -> oct_vdep -> bool) : oct_hc_hooks :=
  mk_oct_hc_hooks
    intern_row fast_eq_row val_eq_diam
    intern_oct fast_eq_oct
    intern_itv fast_eq_itv val_eq_ov
    intern_pset fast_eq_pset
    intern_pmap fast_eq_pmap
    intern_omz fast_eq_omz val_eq_br
    intern_vdep fast_eq_vdep val_eq_vdep.

Definition api_ov_eqb (v1 v2 : oct_val) : bool :=
  OctTypes.ov_eqb v1 v2.

Definition api_diamond_eqb (d1 d2 : diamond) : bool :=
  OctTypes.diamond_eqb d1 d2.

Definition api_bit_ranges_eqb (br1 br2 : bit_ranges) : bool :=
  OctTypes.bit_ranges_eqb br1 br2.

Definition api_omz_eqb_fast (feq : omz_map -> omz_map -> bool)
  (veq : bit_ranges -> bit_ranges -> bool) (z1 z2 : oct_mzone) : bool :=
  OctTypes.omz_eqb_fast feq veq z1 z2.

Definition api_vdep_eqb_fast (feq : omz_map -> omz_map -> bool)
  (veq : bit_ranges -> bit_ranges -> bool) (d1 d2 : oct_vdep) : bool :=
  OctTypes.vdep_eqb_fast feq veq d1 d2.

Definition api_oct_entries (st : oct_state) : list oct_entry :=
  OctTypes.oct_entries st.

Definition api_itv_entries (st : oct_state) : list itv_entry :=
  OctTypes.itv_entries st.

Definition api_ps_empty : pset :=
  HptSet.ps_empty.

Definition api_ps_add_hc (intern : pset -> pset) (k : Z) (s : pset) : pset :=
  HptSet.ps_add_hc intern k s.

Definition api_ps_of_list_hc (intern : pset -> pset) (l : list Z) : pset :=
  HptSet.ps_of_list_hc intern l.

Definition api_ps_elements (s : pset) : list Z :=
  HptSet.ps_elements s.

Definition api_omz_of_list_hc (hc : oct_hc_hooks) (l : list (zone_id * bit_ranges)) : oct_mzone :=
  OctCexp.omz_of_list_hc hc l.

Definition api_omz_of_list (l : list (zone_id * bit_ranges)) : oct_mzone :=
  OctCexp.omz_of_list l.

Definition api_omz_join_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : oct_mzone :=
  OctCexp.omz_join_hc hc z1 z2.

Definition api_omz_narrow_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : oct_mzone :=
  OctCexp.omz_narrow_hc hc z1 z2.

Definition api_omz_intersects_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : bool :=
  OctCexp.omz_intersects_hc hc z1 z2.

Definition api_omz_is_included_hc (hc : oct_hc_hooks) (z1 z2 : oct_mzone) : bool :=
  OctCexp.omz_is_included_hc hc z1 z2.

Definition api_oct_set_interval_hc (hc : oct_hc_hooks) (v : var_id) (ov : oct_val)
  (st : oct_state) : oct_state :=
  OctLattice.oct_set_interval_hc hc v ov st.

Definition api_oct_narrow_interval_hc (hc : oct_hc_hooks) (v : var_id) (ov : oct_val)
  (st : oct_state) : oct_result oct_state :=
  OctLattice.oct_narrow_interval_hc hc v ov st.

Definition api_oct_set_deps_hc (hc : oct_hc_hooks) (v : var_id) (zs : list zone_id)
  (st : oct_state) : oct_state :=
  OctLattice.oct_set_deps_hc hc v zs st.

Definition api_oct_add_diamond_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (d : diamond) (st : oct_state) : oct_result oct_state :=
  OctLattice.oct_add_diamond_hc hc saturate x y d st.

Definition api_oct_add_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (op : operation) (v : oct_val) (st : oct_state) : oct_result oct_state :=
  OctLattice.oct_add_hc hc saturate x y op v st.

Definition api_oct_is_included_hc (hc : oct_hc_hooks) (st1 st2 : oct_state) : bool :=
  OctLattice.oct_is_included_hc hc st1 st2.

Definition api_oct_join_hc (hc : oct_hc_hooks) (infer_itvs : bool)
  (st1 st2 : oct_state) : oct_state :=
  OctLattice.oct_join_hc hc infer_itvs st1 st2.

Definition api_oct_narrow_hc (hc : oct_hc_hooks) (st1 st2 : oct_state) : oct_result oct_state :=
  OctLattice.oct_narrow_hc hc st1 st2.

Definition api_oct_widen_hc (hc : oct_hc_hooks) (infer_itvs : bool) (hints : list Z)
  (st1 st2 : oct_state) : oct_state :=
  OctLattice.oct_widen_hc hc infer_itvs hints st1 st2.

Definition api_oct_forget_var_hc (hc : oct_hc_hooks) (x : var_id) (st : oct_state) : oct_state :=
  OctLattice.oct_forget_var_hc hc x st.

Definition api_oct_kill_zone_hc (hc : oct_hc_hooks) (z : zone_id) (st : oct_state) : oct_state :=
  OctLattice.oct_kill_zone_hc hc z st.

Definition api_oct_kill_zones_hc (hc : oct_hc_hooks) (zs : list zone_id) (st : oct_state)
  : oct_state :=
  OctLattice.oct_kill_zones_hc hc zs st.

Definition api_oct_assume_rel_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (op_arith : operation) (cmp : oct_rel_op) (c : Z) (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assume_rel_hc hc saturate x y op_arith cmp c st.

Definition api_oct_assume_cmp_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (cmp : oct_rel_op) (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assume_cmp_hc hc saturate x y cmp st.

Definition api_oct_reduce_from_intervals_hc (hc : oct_hc_hooks) (x : var_id) (k : var_kind)
  (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_reduce_from_intervals_hc hc x k st.

Definition api_oct_assign_const_hc (hc : oct_hc_hooks) (x : var_id) (c : oct_val)
  (st : oct_state) : oct_state :=
  OctTransfer.oct_assign_const_hc hc x c st.

Definition api_oct_assign_copy_offset_hc (hc : oct_hc_hooks) (saturate : bool) (x y : var_id)
  (neg_y : bool) (c : oct_val) (st : oct_state) : oct_result oct_state :=
  OctTransfer.oct_assign_copy_offset_hc hc saturate x y neg_y c st.

Definition api_oct_assign_self_shift_hc (hc : oct_hc_hooks) (x : var_id) (neg_x : bool)
  (delta : oct_val) (st : oct_state) : oct_state :=
  OctTransfer.oct_assign_self_shift_hc hc x neg_x delta st.

Definition api_oct_assign_unknown_hc (hc : oct_hc_hooks) (x : var_id) (st : oct_state) : oct_state :=
  OctTransfer.oct_assign_unknown_hc hc x st.

Definition api_oct_assign_int_checked_hc (hc : oct_hc_hooks) (saturate : bool) (bits : Z)
  (signed : bool) (x y : var_id) (neg_y : bool) (c : Z) (st : oct_state)
  : oct_result oct_state :=
  OctTransfer.oct_assign_int_checked_hc hc saturate bits signed x y neg_y c st.

Definition api_oct_ext_is_included_hc (hc : oct_hc_hooks) (s1 s2 : oct_ext_state) : bool :=
  OctCexp.oct_ext_is_included_hc hc s1 s2.

Definition api_oct_ext_join_hc (hc : oct_hc_hooks) (infer_itvs : bool)
  (s1 s2 : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_join_hc hc infer_itvs s1 s2.

Definition api_oct_ext_widen_hc (hc : oct_hc_hooks) (infer_itvs : bool) (hints : list Z)
  (s1 s2 : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_widen_hc hc infer_itvs hints s1 s2.

Definition api_oct_ext_narrow_hc (hc : oct_hc_hooks) (s1 s2 : oct_ext_state)
  : oct_result oct_ext_state :=
  OctCexp.oct_ext_narrow_hc hc s1 s2.

Definition api_oct_ext_remove_var_hc (hc : oct_hc_hooks) (v : var_id)
  (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_remove_var_hc hc v s.

Definition api_oct_ext_register_var_hc (hc : oct_hc_hooks) (d : oct_vdep)
  (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_register_var_hc hc d s.

Definition api_oct_ext_set_interval_hc (hc : oct_hc_hooks) (infer_itvs : bool)
  (d : oct_vdep) (ov : oct_val) (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_set_interval_hc hc infer_itvs d ov s.

Definition api_oct_ext_add_rel_hc (hc : oct_hc_hooks) (saturate infer_itvs : bool)
  (dx dy : option oct_vdep) (x y : var_id) (op : operation) (v : oct_val)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  OctCexp.oct_ext_add_rel_hc hc saturate infer_itvs dx dy x y op v s.

Definition api_oct_ext_kill_mzone_hc (hc : oct_hc_hooks) (z : oct_mzone)
  (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_kill_mzone_hc hc z s.

Definition api_oct_ext_kill_varinfos_hc (hc : oct_hc_hooks) (base_ids : list zone_id)
  (z : oct_mzone) (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_kill_varinfos_hc hc base_ids z s.

Definition api_oct_assign_cexp_hc
  (hc : oct_hc_hooks)
  (saturate infer_itvs : bool)
  (lhs_var : var_id)
  (lhs_data lhs_indirect : oct_mzone)
  (lhs_val : option oct_val)
  (lhs_cexp rhs_cexp : oct_cexp)
  (rhs_var_deps : list oct_vdep)
  (s : oct_ext_state) : oct_result oct_ext_state :=
  OctCexp.oct_assign_cexp_hc hc saturate infer_itvs lhs_var lhs_data lhs_indirect
    lhs_val lhs_cexp rhs_cexp rhs_var_deps s.

Definition api_oct_finalize_recursive_hc
  (hc : oct_hc_hooks)
  (intraprocedural : bool)
  (subst : list (oct_mzone * oct_mzone))
  (pre post : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_finalize_recursive_hc hc intraprocedural subst pre post.

Definition api_oct_ext_relate_bases_hc (hc : oct_hc_hooks) (base_set : pset)
  (s : oct_ext_state) : option pset :=
  OctCexp.oct_ext_relate_bases_hc hc base_set s.

Definition api_oct_ext_filter_bases_hc (hc : oct_hc_hooks) (base_set : pset)
  (s : oct_ext_state) : oct_ext_state :=
  OctCexp.oct_ext_filter_bases_hc hc base_set s.

Definition api_oct_ext_reuse_hc (hc : oct_hc_hooks) (saturate : bool)
  (current_input previous_output : oct_ext_state) : oct_ext_state * bool :=
  OctCexp.oct_ext_reuse_hc hc saturate current_input previous_output.

Definition api_vdeps_list_find (v : var_id) (ds : list oct_vdep) : option oct_vdep :=
  OctCexp.vdeps_list_find v ds.

(** ========================================================================= *)
(** 5. Top-level API discrete soundness re-export theorems (ZERO axioms)      *)
(** ========================================================================= *)

Theorem api_oct_eval_add_sound_discrete : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  exists t, api_oct_eval_add x y VKInt st = OVInt t /\ IvalSpec.gamma t (e x + e y).
Proof. exact oct_eval_add_sound_discrete. Qed.

Theorem api_oct_eval_sub_sound_discrete : forall x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  exists t, api_oct_eval_sub x y VKInt st = OVInt t /\ IvalSpec.gamma t (e x - e y).
Proof. exact oct_eval_sub_sound_discrete. Qed.

Theorem api_oct_eval_cmp_sound_discrete : forall op x y st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  (api_oct_eval_cmp op x y VKInt st = OTrue -> eval_rel_op_Z op (e x) (e y)) /\
  (api_oct_eval_cmp op x y VKInt st = OFalse -> ~ eval_rel_op_Z op (e x) (e y)).
Proof. exact oct_eval_cmp_sound_discrete. Qed.

Theorem api_oct_infer_var_interval_sound_discrete : forall x st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  exists t, api_oct_infer_var_interval x VKInt st = OVInt t /\ IvalSpec.gamma t (e x).
Proof. exact oct_infer_var_interval_sound_discrete. Qed.

Theorem api_oct_assume_rel_sound_discrete : forall saturate x y op_arith cmp c st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  eval_rel_op_Z cmp (match op_arith with OpAdd => e x + e y | OpSub => e x - e y end) c ->
  exists st', api_oct_assume_rel saturate x y op_arith cmp c st = OVal st' /\ gamma_oct_int st' e.
Proof. exact oct_assume_rel_sound_discrete. Qed.

Theorem api_oct_assume_cmp_sound_discrete : forall saturate x y cmp st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  eval_rel_op_Z cmp (e x) (e y) ->
  exists st', api_oct_assume_cmp saturate x y cmp st = OVal st' /\ gamma_oct_int st' e.
Proof. exact oct_assume_cmp_sound_discrete. Qed.

Theorem api_oct_reduce_from_intervals_sound_discrete : forall x st e,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  exists st', api_oct_reduce_from_intervals x VKInt st = OVal st' /\ gamma_oct_int st' e.
Proof. exact oct_reduce_from_intervals_sound_discrete. Qed.

Theorem api_oct_assign_const_sound_discrete : forall x t st e z,
  wf_oct st -> gamma_oct_int st e -> IvalSpec.gamma t z ->
  gamma_oct_int (api_oct_assign_const x (OVInt t) st) (env_update_Z e x z).
Proof. exact oct_assign_const_sound_discrete. Qed.

Theorem api_oct_assign_copy_offset_sound_discrete : forall saturate x y (neg_y : bool) tc st e cval,
  wf_oct st -> int_only_oct st -> IvalSpec.wf tc ->
  gamma_oct_int st e -> IvalSpec.gamma tc cval ->
  let x' := (if neg_y then - e y else e y) + cval in
  exists st',
    api_oct_assign_copy_offset saturate x y neg_y (OVInt tc) st = OVal st' /\
    gamma_oct_int st' (env_update_Z e x x').
Proof. exact oct_assign_copy_offset_sound_discrete. Qed.

Theorem api_oct_assign_self_shift_sound_discrete : forall x (neg_x : bool) td st e dval,
  wf_oct st -> int_only_oct st -> IvalSpec.wf td ->
  gamma_oct_int st e -> IvalSpec.gamma td dval ->
  let x' := (if neg_x then - e x else e x) - dval in
  gamma_oct_int (api_oct_assign_self_shift x neg_x (OVInt td) st) (env_update_Z e x x').
Proof. exact oct_assign_self_shift_sound_discrete. Qed.

Theorem api_oct_assign_unknown_sound_discrete : forall x st e z,
  wf_oct st -> gamma_oct_int st e ->
  gamma_oct_int (api_oct_assign_unknown x st) (env_update_Z e x z).
Proof. exact oct_assign_unknown_sound_discrete. Qed.

Theorem api_oct_assign_int_checked_sound_discrete : forall saturate bits signed x y (neg_y : bool) c st e,
  1 <= bits -> wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  let v_math := (if neg_y then - e y else e y) + c in
  let v_c99 := IvalSpec.z_cast bits signed v_math in
  exists st',
    api_oct_assign_int_checked saturate bits signed x y neg_y c st = OVal st' /\
    gamma_oct_int st' (env_update_Z e x v_c99).
Proof. exact oct_assign_int_checked_sound_discrete. Qed.

Theorem api_oct_rewrite_exp_sound : forall e ce z,
  oct_cexp_eval_int e ce z ->
  forall l, In l (api_oct_rewrite_exp ce) -> oct_lin_holds e z l.
Proof. exact oct_rewrite_exp_sound. Qed.

Theorem api_oct_make_octagons_sound : forall e ce z ov,
  oct_cexp_eval_int e ce z ->
  ov_int_contains ov z ->
  forall c, In c (api_oct_make_octagons ce ov) ->
    c.(oc_x) < c.(oc_y) /\
    ov_int_contains c.(oc_val)
      (match c.(oc_op) with
       | OpAdd => e c.(oc_x) + e c.(oc_y)
       | OpSub => e c.(oc_x) - e c.(oc_y)
       end).
Proof. exact oct_make_octagons_sound. Qed.

Theorem api_oct_eval_cexp_sound : forall st e ce z res,
  wf_oct st -> int_only_oct st -> gamma_oct_int st e ->
  oct_cexp_eval_int e ce z ->
  api_oct_eval_cexp st ce = Some res ->
  exists ov, res = OVal ov /\ ov_int_contains ov z.
Proof. exact oct_eval_cexp_sound. Qed.

Theorem api_oct_assign_cexp_self_indirect_sound :
  forall saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s e new_v,
  wf_oct s.(oes_core) ->
  gamma_oct_int s.(oes_core) e ->
  omz_intersects lhs_data lhs_indirect = true ->
  exists s',
    api_oct_assign_cexp saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s = OVal s' /\
    wf_oct s'.(oes_core) /\
    gamma_oct_int s'.(oes_core) (env_update_Z e lhs_var new_v) /\
    itv_find lhs_var s'.(oes_core) = None /\
    (forall p, (vp_fst p = lhs_var \/ vp_snd p = lhs_var) -> oct_find p s'.(oes_core) = None).
Proof. exact oct_assign_cexp_self_indirect_guard_sound. Qed.

Theorem api_oct_finalize_recursive_sound : forall subst pre post e,
  wf_oct pre.(oes_core) ->
  gamma_oct_int pre.(oes_core) e ->
  gamma_oct_int (api_oct_finalize_recursive true subst pre post).(oes_core) e.
Proof. exact oct_finalize_recursive_intra_sound. Qed.

Theorem api_oct_assign_cexp_hc_self_indirect_sound :
  forall hc saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s e new_v,
  wf_oct_hc_hooks hc ->
  wf_oct s.(oes_core) ->
  gamma_oct_int s.(oes_core) e ->
  omz_intersects_hc hc lhs_data lhs_indirect = true ->
  exists s',
    api_oct_assign_cexp_hc hc saturate infer_itvs lhs_var lhs_data lhs_indirect lhs_val lhs_cexp rhs_cexp rhs_deps s = OVal s' /\
    wf_oct s'.(oes_core) /\
    gamma_oct_int s'.(oes_core) (env_update_Z e lhs_var new_v) /\
    itv_find lhs_var s'.(oes_core) = None /\
    (forall p, (vp_fst p = lhs_var \/ vp_snd p = lhs_var) -> oct_find p s'.(oes_core) = None).
Proof. exact oct_assign_cexp_hc_self_indirect_guard_sound. Qed.

Theorem api_oct_finalize_recursive_hc_sound : forall hc subst pre post e,
  wf_oct_hc_hooks hc ->
  wf_oct pre.(oes_core) ->
  gamma_oct_int pre.(oes_core) e ->
  gamma_oct_int (api_oct_finalize_recursive_hc hc true subst pre post).(oes_core) e.
Proof. exact oct_finalize_recursive_hc_intra_sound. Qed.

(** ========================================================================= *)
(** Frama-C-facing compositions                                               *)
(** ========================================================================= *)

(** The top integer value and the zero offset coefficient, as constants. *)
Definition api_ov_top_int : oct_val := OctTypes.ov_top VKInt.
Definition api_ov_zero_int : oct_val := OctDiamond.ov_singleton_int 0.

Theorem api_ov_top_int_eq : api_ov_top_int = api_ov_top VKInt.
Proof. reflexivity. Qed.

Theorem api_ov_zero_int_eq : api_ov_zero_int = api_ov_singleton_int 0.
Proof. reflexivity. Qed.

(** Join, widening and narrowing that first apply the caller's state equality
    test. Their results are well formed when the inputs are. *)
Definition api_oct_ext_join_fast_hc (hc : oct_hc_hooks)
    (eq : oct_ext_state -> oct_ext_state -> bool) (infer_itvs : bool)
    (s1 s2 : oct_ext_state) : oct_ext_state :=
  if eq s1 s2 then s1 else OctCexp.oct_ext_join_hc hc infer_itvs s1 s2.

Definition api_oct_ext_widen_fast_hc (hc : oct_hc_hooks)
    (eq : oct_ext_state -> oct_ext_state -> bool) (infer_itvs : bool) (hints : list Z)
    (s1 s2 : oct_ext_state) : oct_ext_state :=
  if eq s1 s2 then s1 else OctCexp.oct_ext_widen_hc hc infer_itvs hints s1 s2.

Definition api_oct_ext_narrow_fast_hc (hc : oct_hc_hooks)
    (eq : oct_ext_state -> oct_ext_state -> bool)
    (s1 s2 : oct_ext_state) : oct_result oct_ext_state :=
  if eq s1 s2 then OVal s1 else OctCexp.oct_ext_narrow_hc hc s1 s2.

Theorem api_oct_ext_join_fast_hc_core_wf : forall hc eq infer_itvs s1 s2,
  wf_oct_hc_hooks hc -> wf_oct s1.(oes_core) -> wf_oct s2.(oes_core) ->
  wf_oct (api_oct_ext_join_fast_hc hc eq infer_itvs s1 s2).(oes_core).
Proof.
  intros hc eq infer_itvs s1 s2 Hhc H1 H2. unfold api_oct_ext_join_fast_hc.
  destruct (eq s1 s2); [exact H1 | apply oct_ext_join_hc_core_wf; assumption].
Qed.

Theorem api_oct_ext_widen_fast_hc_core_wf : forall hc eq infer_itvs hints s1 s2,
  wf_oct_hc_hooks hc -> wf_oct s1.(oes_core) -> wf_oct s2.(oes_core) ->
  wf_oct (api_oct_ext_widen_fast_hc hc eq infer_itvs hints s1 s2).(oes_core).
Proof.
  intros hc eq infer_itvs hints s1 s2 Hhc H1 H2. unfold api_oct_ext_widen_fast_hc.
  destruct (eq s1 s2); [exact H1 | apply oct_ext_widen_hc_core_wf; assumption].
Qed.

Theorem api_oct_ext_narrow_fast_hc_core_wf : forall hc eq s1 s2 s',
  wf_oct_hc_hooks hc -> wf_oct s1.(oes_core) -> wf_oct s2.(oes_core) ->
  api_oct_ext_narrow_fast_hc hc eq s1 s2 = OVal s' ->
  wf_oct s'.(oes_core).
Proof.
  intros hc eq s1 s2 s' Hhc H1 H2 Heq. unfold api_oct_ext_narrow_fast_hc in Heq.
  destruct (eq s1 s2).
  - inversion Heq; subst. exact H1.
  - exact (oct_ext_narrow_hc_core_wf hc s1 s2 s' Hhc H1 H2 Heq).
Qed.

(** Relation, filtering and memexec reuse under the
    [-eva-octagon-through-calls] setting: an intraprocedural analysis relates no
    base, keeps the state on filtering and reuses the previous output. *)
Definition api_oct_ext_relate_bases_cfg_hc (hc : oct_hc_hooks) (intra : bool)
    (base_set : pset) (s : oct_ext_state) : option pset :=
  if intra then Some api_ps_empty else OctCexp.oct_ext_relate_bases_hc hc base_set s.

Definition api_oct_ext_filter_bases_cfg_hc (hc : oct_hc_hooks) (intra : bool)
    (base_set : pset) (s : oct_ext_state) : oct_ext_state :=
  if intra then s else OctCexp.oct_ext_filter_bases_hc hc base_set s.

Definition api_oct_ext_reuse_cfg_hc (hc : oct_hc_hooks) (intra saturate : bool)
    (current_input previous_output : oct_ext_state) : oct_ext_state * bool :=
  if intra then (previous_output, false)
  else OctCexp.oct_ext_reuse_hc hc saturate current_input previous_output.

Theorem api_oct_ext_relate_bases_cfg_hc_intra : forall hc bs s,
  api_oct_ext_relate_bases_cfg_hc hc true bs s = Some api_ps_empty.
Proof. reflexivity. Qed.

Theorem api_oct_ext_filter_bases_cfg_hc_core_wf : forall hc intra bs s,
  wf_oct_hc_hooks hc -> wf_oct s.(oes_core) ->
  wf_oct (api_oct_ext_filter_bases_cfg_hc hc intra bs s).(oes_core).
Proof.
  intros hc intra bs s Hhc Hwf. unfold api_oct_ext_filter_bases_cfg_hc.
  destruct intra; [exact Hwf | apply oct_ext_filter_bases_hc_core_wf; assumption].
Qed.

Theorem api_oct_ext_reuse_cfg_hc_core_wf : forall hc intra saturate cur prev res cf,
  wf_oct_hc_hooks hc -> wf_oct cur.(oes_core) -> wf_oct prev.(oes_core) ->
  api_oct_ext_reuse_cfg_hc hc intra saturate cur prev = (res, cf) ->
  wf_oct res.(oes_core).
Proof.
  intros hc intra saturate cur prev res cf Hhc Hcur Hprev Heq.
  unfold api_oct_ext_reuse_cfg_hc in Heq. destruct intra.
  - inversion Heq; subst. exact Hprev.
  - exact (oct_ext_reuse_hc_core_wf hc saturate cur prev res cf Hhc Hcur Hprev Heq).
Qed.
