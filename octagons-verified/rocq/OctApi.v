From Stdlib Require Import ZArith Bool List.
From IvalVerified Require Import IvalSpec.
From OctagonsVerified Require Import OctTypes OctDiamond OctLattice OctTransfer.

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
