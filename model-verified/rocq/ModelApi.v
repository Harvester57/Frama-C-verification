(** * ModelApi: OCaml-extraction API of [Model_core].

    Re-exports every operation of [MemoryZone], [LocationsSpec],
    [LmapBitwise] (polymorphic, plus the boolean lattice instance) and
    [LmapModel] under the frozen name [api_<op>], with the same argument
    order as the underlying definition.  All types are non-dependent, so
    extraction yields plain OCaml with no [Obj.magic].

    [api_exported_ops] is the single source of truth for the number of
    exported operations.  The [api_*_sound] theorems re-export the key
    soundness results of every family, stated over the [api_*] names.

    The Phase 1 modules are only [Require]d (never [Import]ed) and always
    qualified: several helper names ([lo_join], [in_range], ...) exist in
    more than one of them or shadow [ModelTypes] projections. *)

From Stdlib Require Import ZArith List Bool.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset IntIntervalsExt
  VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LocationsExt LmapBitwise LmapBitwiseExt
  LmapModel LmapParam.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Memory_zone / Locations.Zone (23 operations)                              *)
(** ========================================================================= *)

Definition api_bs_union (s1 s2 : base_set) : base_set := MemoryZone.bs_union s1 s2.
Definition api_bs_inter (s1 s2 : base_set) : base_set := MemoryZone.bs_inter s1 s2.
Definition api_bs_included (s1 s2 : base_set) : bool := MemoryZone.bs_included s1 s2.
Definition api_bs_intersects (s1 s2 : base_set) : bool := MemoryZone.bs_intersects s1 s2.
Definition api_z_bottom : zone := MemoryZone.z_bottom.
Definition api_z_top : zone := MemoryZone.z_top.
Definition api_z_is_bottom (z : zone) : bool := MemoryZone.z_is_bottom z.
Definition api_z_is_top (z : zone) : bool := MemoryZone.z_is_top z.
Definition api_z_inject (b : base_id) (s : int_intervals) : zone := MemoryZone.z_inject b s.
Definition api_z_add (b : base_id) (s : int_intervals) (z : zone) : zone :=
  MemoryZone.z_add b s z.
Definition api_z_find (b : base_id) (z : zone) : int_intervals := MemoryZone.z_find b z.
Definition api_z_mem_base (b : base_id) (z : zone) : bool := MemoryZone.z_mem_base b z.
Definition api_z_get_bases (z : zone) : base_set := MemoryZone.z_get_bases z.
Definition api_z_of_bases (env : model_env) (l : list base_id) : zone :=
  MemoryZone.z_of_bases env l.
Definition api_z_is_included (z1 z2 : zone) : bool := MemoryZone.z_is_included z1 z2.
Definition api_z_join (z1 z2 : zone) : zone := MemoryZone.z_join z1 z2.
Definition api_z_narrow (z1 z2 : zone) : zone := MemoryZone.z_narrow z1 z2.
Definition api_z_diff (z1 z2 : zone) : zone := MemoryZone.z_diff z1 z2.
Definition api_z_intersects (z1 z2 : zone) : bool := MemoryZone.z_intersects z1 z2.
Definition api_valid_itvs (env : model_env) (b : base_id) : int_intervals :=
  MemoryZone.valid_itvs env b.
Definition api_z_valid_intersects (env : model_env) (z1 z2 : zone) : bool :=
  MemoryZone.z_valid_intersects env z1 z2.
Definition api_z_filter_base (f : base_id -> bool) (z : zone) : zone :=
  MemoryZone.z_filter_base f z.
Definition api_z_link (z1 z2 : zone) : zone := MemoryZone.z_link z1 z2.

(** ========================================================================= *)
(** Addresses.Bits / Locations (29 operations)                                *)
(** ========================================================================= *)

Definition api_ab_bottom : addr_bits := LocationsSpec.ab_bottom.
Definition api_ab_top : addr_bits := LocationsSpec.ab_top.
Definition api_ab_inject (b : base_id) (iv : ival_in) : addr_bits := LocationsSpec.ab_inject b iv.
Definition api_ab_add (b : base_id) (iv : ival_in) (a : addr_bits) : addr_bits :=
  LocationsSpec.ab_add b iv a.
Definition api_ab_filter_base (f : base_id -> bool) (a : addr_bits) : addr_bits :=
  LocationsSpec.ab_filter_base f a.
Definition api_ab_cardinal_zero_or_one (env : model_env) (a : addr_bits) : bool :=
  LocationsSpec.ab_cardinal_zero_or_one env a.
Definition api_ab_map_ival (f : ival_in -> ival_in) (a : addr_bits) : addr_bits :=
  LocationsSpec.ab_map_ival f a.
Definition api_ab_of_bytes (a : addr_bytes) : addr_bits := LocationsSpec.ab_of_bytes a.
Definition api_ab_to_bytes (a : addr_bits) : addr_bytes := LocationsSpec.ab_to_bytes a.
Definition api_ab_to_bytes_under (a : addr_bits) : addr_bytes :=
  LocationsSpec.ab_to_bytes_under a.
Definition api_ab_intersects (a1 a2 : addr_bits) : bool := LocationsSpec.ab_intersects a1 a2.
Definition api_offset_for_validity (bitfield : bool) (ak : access_kind) (n : Z)
  (val : base_validity) : ival_in :=
  LocationsSpec.offset_for_validity bitfield ak n val.
Definition api_valid_offset (env : model_env) (bitfield : bool) (ak : access_kind) (n : Z)
  (b : base_id) : ival_in :=
  LocationsSpec.valid_offset env bitfield ak n b.
Definition api_offset_is_in_validity (ak : access_kind) (n : Z) (val : base_validity)
  (iv : ival_in) : bool :=
  LocationsSpec.offset_is_in_validity ak n val iv.
Definition api_is_valid_offset (env : model_env) (ak : access_kind) (n : Z) (b : base_id)
  (iv : ival_in) : bool :=
  LocationsSpec.is_valid_offset env ak n b iv.
Definition api_loc_bottom : location := LocationsSpec.loc_bottom.
Definition api_loc_top : location := LocationsSpec.loc_top.
Definition api_loc_make (a : addr_bits) (s : size_or_top) : location := LocationsSpec.loc_make a s.
Definition api_loc_addr_bytes (l : location) : addr_bytes := LocationsSpec.loc_addr_bytes l.
Definition api_loc_is_valid (env : model_env) (ak : access_kind) (l : location) : bool :=
  LocationsSpec.loc_is_valid env ak l.
Definition api_loc_valid_part (env : model_env) (ak : access_kind) (bitfield : bool)
  (l : location) : location :=
  LocationsSpec.loc_valid_part env ak bitfield l.
Definition api_loc_cardinal_zero_or_one (env : model_env) (l : location) : bool :=
  LocationsSpec.loc_cardinal_zero_or_one env l.
Definition api_loc_valid_cardinal_zero_or_one (env : model_env) (for_writing : bool)
  (l : location) : bool :=
  LocationsSpec.loc_valid_cardinal_zero_or_one env for_writing l.
Definition api_loc_filter_base (f : base_id -> bool) (l : location) : location :=
  LocationsSpec.loc_filter_base f l.
Definition api_loc_overlaps (partial : bool) (l1 l2 : location) : bool :=
  LocationsSpec.loc_overlaps partial l1 l2.
Definition api_loc_enumerate_bits (l : location) : zone := LocationsSpec.loc_enumerate_bits l.
Definition api_loc_enumerate_bits_under (env : model_env) (l : location) : zone :=
  LocationsSpec.loc_enumerate_bits_under env l.
Definition api_loc_enumerate_valid_bits (env : model_env) (ak : access_kind) (l : location)
  : zone :=
  LocationsSpec.loc_enumerate_valid_bits env ak l.
Definition api_loc_enumerate_valid_bits_under (env : model_env) (ak : access_kind)
  (l : location) : zone :=
  LocationsSpec.loc_enumerate_valid_bits_under env ak l.

(** ========================================================================= *)
(** Lmap_bitwise (35 operations, polymorphic in the lattice [V])              *)
(** ========================================================================= *)

Definition api_bo_create {V : Type} (size : Z) (v : V) : bit_offsetmap V :=
  LmapBitwise.bo_create size v.
Definition api_bo_get {V : Type} (p : Z) (bo : bit_offsetmap V) : option V :=
  LmapBitwise.bo_get p bo.
Definition api_bo_map {V : Type} (g : V -> V) (bo : bit_offsetmap V) : bit_offsetmap V :=
  LmapBitwise.bo_map g bo.
Definition api_bo_add {V : Type} (ops : lat_ops V) (exact : bool) (lo hi : Z) (v : V)
  (bo : bit_offsetmap V) : bit_offsetmap V :=
  LmapBitwise.bo_add ops exact lo hi v bo.
Definition api_bo_find_itv {V : Type} (ops : lat_ops V) (lo hi : Z) (bo : bit_offsetmap V)
  : option V :=
  LmapBitwise.bo_find_itv ops lo hi bo.
Definition api_bo_join_all {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V) : option V :=
  LmapBitwise.bo_join_all ops bo.
Definition api_bo_find_iset {V : Type} (ops : lat_ops V) (s : int_intervals)
  (bo : bit_offsetmap V) : option V :=
  LmapBitwise.bo_find_iset ops s bo.
Definition api_bo_add_iset {V : Type} (ops : lat_ops V) (exact : bool)
  (val : base_validity) (s : int_intervals) (v : V) (bo : bit_offsetmap V)
  : or_bottom (bit_offsetmap V) :=
  LmapBitwise.bo_add_iset_valid ops exact val s v bo.
Definition api_bo_join {V : Type} (ops : lat_ops V) (bo1 bo2 : bit_offsetmap V)
  : bit_offsetmap V :=
  LmapBitwise.bo_join ops bo1 bo2.
Definition api_bo_is_included {V : Type} (ops : lat_ops V) (bo1 bo2 : bit_offsetmap V) : bool :=
  LmapBitwise.bo_is_included ops bo1 bo2.
Definition api_bo_is_default {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V) : bool :=
  LmapBitwise.bo_is_default ops bo.
Definition api_bo_canon {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V)
  : option (bit_offsetmap V) :=
  LmapBitwise.bo_canon ops bo.
Definition api_lmb_bottom {V : Type} : lmap_bitwise V := LmapBitwise.lmb_bottom.
Definition api_lmb_top {V : Type} : lmap_bitwise V := LmapBitwise.lmb_top.
Definition api_lmb_empty {V : Type} : lmap_bitwise V := LmapBitwise.lmb_empty.
Definition api_lmb_is_bottom {V : Type} (m : lmap_bitwise V) : bool :=
  LmapBitwise.lmb_is_bottom m.
Definition api_lmb_is_empty {V : Type} (m : lmap_bitwise V) : bool :=
  LmapBitwise.lmb_is_empty m.
Definition api_lmb_default_bo {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  : option (bit_offsetmap V) :=
  LmapBitwise.lmb_default_bo ops env b.
Definition api_lmb_find_bo {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  (mm : list (base_id * bit_offsetmap V)) : option (bit_offsetmap V) :=
  LmapBitwise.lmb_find_bo ops env b mm.
Definition api_lmb_get {V : Type} (ops : lat_ops V) (env : model_env)
  (mm : list (base_id * bit_offsetmap V)) (b : base_id) (p : Z) : option V :=
  LmapBitwise.lmb_get ops env mm b p.
Definition api_zone_memb (z : zone) (b : base_id) (p : Z) : bool :=
  LmapBitwise.zone_memb z b p.
Definition api_lmb_add_binding {V : Type} (ops : lat_ops V) (env : model_env) (exact : bool)
  (m : lmap_bitwise V) (z : zone) (v : V) : lmap_bitwise V :=
  LmapBitwise.lmb_add_binding ops env exact m z v.
Definition api_lmb_find {V : Type} (ops : lat_ops V) (env : model_env) (m : lmap_bitwise V)
  (z : zone) : option V :=
  LmapBitwise.lmb_find ops env m z.
Definition api_lmb_join {V : Type} (ops : lat_ops V) (env : model_env) (m1 m2 : lmap_bitwise V)
  : lmap_bitwise V :=
  LmapBitwise.lmb_join ops env m1 m2.
Definition api_lmb_is_included {V : Type} (ops : lat_ops V) (env : model_env)
  (m1 m2 : lmap_bitwise V) : bool :=
  LmapBitwise.lmb_is_included ops env m1 m2.
Definition api_lmb_add_base {V : Type} (b : base_id) (bo : bit_offsetmap V)
  (m : lmap_bitwise V) : lmap_bitwise V :=
  LmapBitwise.lmb_add_base b bo m.
Definition api_lmb_remove_base {V : Type} (b : base_id) (m : lmap_bitwise V) : lmap_bitwise V :=
  LmapBitwise.lmb_remove_base b m.
Definition api_lmb_filter_base {V : Type} (fb : base_id -> bool) (m : lmap_bitwise V)
  : lmap_bitwise V :=
  LmapBitwise.lmb_filter_base fb m.
Definition api_lmb_map {V : Type} (g : V -> V) (m : lmap_bitwise V) : lmap_bitwise V :=
  LmapBitwise.lmb_map g m.
Definition api_loc_memb (loc : location) (b : base_id) (p : Z) : bool :=
  LmapBitwise.loc_memb loc b p.
Definition api_loc_zone (loc : location) : zone := LmapBitwise.loc_zone loc.
Definition api_loc_is_single (loc : location) : bool := LmapBitwise.loc_is_single loc.
Definition api_lmb_loc_exact (env : model_env) (loc : location) : bool :=
  LmapBitwise.lmb_loc_exact env loc.
Definition api_lmb_add_binding_loc {V : Type} (ops : lat_ops V) (env : model_env)
  (exact : bool) (m : lmap_bitwise V) (loc : location) (v : V) : lmap_bitwise V :=
  LmapBitwise.lmb_add_binding_loc ops env exact m loc v.
Definition api_bool_lat_ops (default_is_bottom : bool) : lat_ops bool :=
  LmapBitwise.bool_lat_ops default_is_bottom.

(** ========================================================================= *)
(** Lmap / Cvalue.Model (29 operations)                                       *)
(** ========================================================================= *)

Definition api_model_plevel : Z := LmapModel.model_plevel.
Definition api_vou_make_initialized (v : v_or_uninit) : v_or_uninit :=
  LmapModel.vou_make_initialized v.
Definition api_m_bottom : model := LmapModel.m_bottom.
Definition api_m_top : model := LmapModel.m_top.
Definition api_m_empty : model := LmapModel.m_empty.
Definition api_m_is_reachable (st : model) : bool := LmapModel.m_is_reachable st.
Definition api_m_is_top (st : model) : bool := LmapModel.m_is_top st.
Definition api_m_is_empty (st : model) : bool := LmapModel.m_is_empty st.
Definition api_m_find_base (b : base_id) (st : model) : LmapModel.base_lookup :=
  LmapModel.m_find_base b st.
Definition api_m_find_base_or_default (env : model_env) (b : base_id) (st : model)
  : LmapModel.base_lookup :=
  LmapModel.m_find_base_or_default env b st.
Definition api_m_join (env : model_env) (st1 st2 : model) : model := LmapModel.m_join env st1 st2.
Definition api_m_widen (env : model_env) (st1 st2 : model) : model :=
  LmapModel.m_widen env st1 st2.
Definition api_m_is_included (env : model_env) (st1 st2 : model) : bool :=
  LmapModel.m_is_included env st1 st2.
Definition api_m_narrow (env : model_env) (le : bool) (st1 st2 : model) : model :=
  LmapModel.m_narrow env le st1 st2.
Definition api_m_merge (into t : model) : model := LmapModel.m_merge into t.
Definition api_m_add_base (b : base_id) (om : offsetmap) (st : model) : model :=
  LmapModel.m_add_base b om st.
Definition api_m_add_base_value (b : base_id) (size : Z) (v : v_or_uninit) (size_v : Z)
  (st : model) : model :=
  LmapModel.m_add_base_value b size v size_v st.
Definition api_m_remove_base (b : base_id) (st : model) : model := LmapModel.m_remove_base b st.
Definition api_m_filter_base (f : base_id -> bool) (st : model) : model :=
  LmapModel.m_filter_base f st.
Definition api_m_remove_variables (bs : list base_id) (st : model) : model :=
  LmapModel.m_remove_variables bs st.
Definition api_m_replace_base (env : model_env) (b_from b_to : base_id) (st : model) : model :=
  LmapModel.m_replace_base env b_from b_to st.
Definition api_m_find_indeterminate (env : model_env) (le cb : bool) (st : model)
  (loc : location) : v_or_uninit :=
  LmapModel.m_find_indeterminate env le cb st loc.
Definition api_m_find (env : model_env) (le cb : bool) (st : model) (loc : location)
  : v_or_uninit :=
  LmapModel.m_find env le cb st loc.
Definition api_m_add_indeterminate_binding (env : model_env) (le exact : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  LmapModel.m_add_indeterminate_binding env le exact st loc v.
Definition api_m_add_binding (env : model_env) (le exact : bool) (st : model) (loc : location)
  (v : v_or_uninit) : model :=
  LmapModel.m_add_binding env le exact st loc v.
Definition api_m_reduce_indeterminate_binding (env : model_env) (le : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  LmapModel.m_reduce_indeterminate_binding env le st loc v.
Definition api_m_reduce_previous_binding (env : model_env) (le : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  LmapModel.m_reduce_previous_binding env le st loc v.
Definition api_m_copy_offsetmap (env : model_env) (le : bool) (st : model) (src : addr_bits)
  (size : Z) : or_bottom offsetmap :=
  LmapModel.m_copy_offsetmap env le st src size.
Definition api_m_paste_offsetmap (env : model_env) (le exact : bool) (st : model)
  (from : offsetmap) (dst : addr_bits) (size : Z) : model :=
  LmapModel.m_paste_offsetmap env le exact st from dst size.

(** ========================================================================= *)
(** Wave 2: LocationsExt with IExtSet + dynamic plevel (12 operations)        *)
(** ========================================================================= *)

Definition api_addr_to_ext (a : addr_bits) : LocationsExt.addr_bits_ext :=
  LocationsExt.addr_to_ext a.
Definition api_loc_to_ext (l : location) : LocationsExt.location_ext :=
  LocationsExt.loc_to_ext l.
Definition api_loc_is_valid_ext (env : model_env) (ak : access_kind)
  (l : LocationsExt.location_ext) : bool :=
  LocationsExt.loc_is_valid_ext env ak l.
Definition api_loc_valid_part_ext (env : model_env) (ak : access_kind) (bitfield : bool)
  (l : LocationsExt.location_ext) : LocationsExt.location_ext :=
  LocationsExt.loc_valid_part_ext env ak bitfield l.
Definition api_loc_cardinal_zero_or_one_ext (env : model_env) (l : LocationsExt.location_ext)
  : bool :=
  LocationsExt.loc_cardinal_zero_or_one_ext env l.
Definition api_loc_valid_cardinal_zero_or_one_ext (env : model_env) (for_writing : bool)
  (l : LocationsExt.location_ext) : bool :=
  LocationsExt.loc_valid_cardinal_zero_or_one_ext env for_writing l.
Definition api_loc_filter_base_ext (f : base_id -> bool) (l : LocationsExt.location_ext)
  : LocationsExt.location_ext :=
  LocationsExt.loc_filter_base_ext f l.
Definition api_loc_overlaps_ext (partial : bool) (l1 l2 : LocationsExt.location_ext) : bool :=
  LocationsExt.loc_overlaps_ext partial l1 l2.
Definition api_loc_enumerate_bits_ext (plevel : Z) (l : LocationsExt.location_ext) : zone :=
  LocationsExt.loc_enumerate_bits_ext plevel l.
Definition api_loc_enumerate_bits_under_ext (plevel : Z) (env : model_env)
  (l : LocationsExt.location_ext) : zone :=
  LocationsExt.loc_enumerate_bits_under_ext plevel env l.
Definition api_loc_enumerate_valid_bits_ext (plevel : Z) (env : model_env) (ak : access_kind)
  (l : LocationsExt.location_ext) : zone :=
  LocationsExt.loc_enumerate_valid_bits_ext plevel env ak l.
Definition api_loc_enumerate_valid_bits_under_ext (plevel : Z) (env : model_env) (ak : access_kind)
  (l : LocationsExt.location_ext) : zone :=
  LocationsExt.loc_enumerate_valid_bits_under_ext plevel env ak l.

(** ========================================================================= *)
(** Wave 2: Parametric Lmap.Make_LOffset O(log N) combinators (22 operations) *)
(** ========================================================================= *)

Definition api_lm_is_top {M : Type} (st : LmapParam.lmap_state M) : bool :=
  LmapParam.lm_is_top st.
Definition api_lm_is_bottom {M : Type} (st : LmapParam.lmap_state M) : bool :=
  LmapParam.lm_is_bottom st.
Definition api_lm_is_reachable {M : Type} (st : LmapParam.lmap_state M) : bool :=
  LmapParam.lm_is_reachable st.
Definition api_lm_is_empty_map {M : Type} (m_is_empty : M -> bool)
  (st : LmapParam.lmap_state M) : bool :=
  LmapParam.lm_is_empty_map m_is_empty st.
Definition api_lm_join_top_bot {M : Type} (m_equal : M -> M -> bool) (m_join : M -> M -> M)
  (s1 s2 : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapParam.lm_join_top_bot m_equal m_join s1 s2.
Definition api_lm_is_included_top_bot {M : Type} (m_is_included : M -> M -> bool)
  (s1 s2 : LmapParam.lmap_state M) : bool :=
  LmapParam.lm_is_included_top_bot m_is_included s1 s2.
Definition api_lm_narrow_top_bot {M : Type} (m_equal : M -> M -> bool)
  (m_narrow : M -> M -> option M) (s1 s2 : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapParam.lm_narrow_top_bot m_equal m_narrow s1 s2.
Definition api_lm_widen_top_bot {M : Type} (m_widen : M -> M -> M)
  (s1 s2 : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapParam.lm_widen_top_bot m_widen s1 s2.
Definition api_lm_merge_top_bot {M : Type} (m_merge : M -> M -> M)
  (into t : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapParam.lm_merge_top_bot m_merge into t.
Definition api_lm_find_base_or_default {M OM : Type}
  (m_find_opt : M -> option OM) (default_om : or_bottom OM)
  (st : LmapParam.lmap_state M) : LmapParam.lm_lookup OM :=
  LmapParam.lm_find_base_or_default m_find_opt default_om st.
Definition api_lm_decide_join_base {V OM : Type}
  (dc : LmapParam.default_contents V) (om_join : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool) (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) : option OM :=
  LmapParam.lm_decide_join_base dc om_join om_is_same_value om_equal default_om o1 o2.
Definition api_lm_decide_is_included_base {V OM : Type}
  (dc : LmapParam.default_contents V) (om_is_included : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) : bool :=
  LmapParam.lm_decide_is_included_base dc om_is_included default_om o1 o2.
Definition api_lm_decide_narrow_base {V OM : Type}
  (dc : LmapParam.default_contents V) (om_narrow : OM -> OM -> option OM)
  (om_equal : OM -> OM -> bool) (default_om : OM) (o1 o2 : option OM)
  : LmapParam.lm_narrow_decision OM :=
  LmapParam.lm_decide_narrow_base dc om_narrow om_equal default_om o1 o2.
Definition api_lm_decide_widen_base {V OM : Type}
  (dc : LmapParam.default_contents V) (om_widen : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool) (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) : option OM :=
  LmapParam.lm_decide_widen_base dc om_widen om_is_same_value om_equal default_om o1 o2.
Definition api_lm_add_base_step {V OM : Type}
  (dc : LmapParam.default_contents V) (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool) (default_om : OM) (om : OM) : LmapParam.lm_update_action OM :=
  LmapParam.lm_add_base_step dc om_is_same_value om_equal default_om om.
Definition api_lm_remove_base_step {M : Type} (m_remove : M -> M)
  (st : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapParam.lm_remove_base_step m_remove st.
Definition api_lm_filter_base_step {M : Type} (m_filter : M -> M)
  (st : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapParam.lm_filter_base_step m_filter st.
Definition api_lm_find_step {V OM : Type}
  (v_join : V -> V -> V) (find_om : OM -> or_bottom V)
  (base_om : or_bottom OM) (acc : or_bottom V) : or_bottom V :=
  LmapParam.lm_find_step v_join find_om base_om acc.
Definition api_lm_copy_offsetmap_step {OM : Type}
  (om_join : OM -> OM -> OM) (copy_slice : OM -> or_bottom OM)
  (base_om : or_bottom OM) (acc : or_bottom OM) : or_bottom OM :=
  LmapParam.lm_copy_offsetmap_step om_join copy_slice base_om acc.
Definition api_lm_add_binding_step {OM : Type}
  (exact loc_card01 : bool) (om_equal : OM -> OM -> bool)
  (update_om : bool -> OM -> or_bottom OM) (base_om : or_bottom OM) (had_nb : bool)
  : bool * LmapParam.lm_update_action OM :=
  LmapParam.lm_add_binding_step exact loc_card01 om_equal update_om base_om had_nb.
Definition api_lm_paste_offsetmap_step {OM : Type}
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM) (base_om : or_bottom OM) (had_nb : bool)
  : bool * LmapParam.lm_update_action OM :=
  LmapParam.lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice base_om had_nb.
Definition api_lm_finalize_binding {M : Type} (had_nb : bool) (m : M) : LmapParam.lmap_state M :=
  LmapParam.lm_finalize_binding had_nb m.

(** ========================================================================= *)
(** Wave 2: Lmap_bitwise O(log N) combinators & Make_bitwise ops (16 ops)     *)
(** ========================================================================= *)

Definition api_bo_add_binding_ival {V : Type} (ops : lat_ops V) (plevel : Z) (exact : bool)
  (val : base_validity) (offsets : ival_in_ext) (size : size_or_top) (v : V)
  (bo : bit_offsetmap V) : or_bottom (bit_offsetmap V) :=
  LmapBitwiseExt.bo_add_binding_ival ops plevel exact val offsets size v bo.
Definition api_bo_is_single_interval {V : Type} (bo : bit_offsetmap V) : bool :=
  LmapBitwiseExt.bo_is_single_interval bo.
Definition api_bo_single_interval_value {V : Type} (bo : bit_offsetmap V) : option V :=
  LmapBitwiseExt.bo_single_interval_value bo.
Definition api_bo_is_same_value {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V) (v : V) : bool :=
  LmapBitwiseExt.bo_is_same_value ops bo v.
Definition api_lmb_join_base_step {V : Type} (ops : lat_ops V) (default_bo : bit_offsetmap V)
  (o1 o2 : option (bit_offsetmap V)) : option (bit_offsetmap V) :=
  LmapBitwiseExt.lmb_join_base_step ops default_bo o1 o2.
Definition api_lmb_is_included_base_step {V : Type} (ops : lat_ops V)
  (default_bo : bit_offsetmap V) (o1 o2 : option (bit_offsetmap V)) : bool :=
  LmapBitwiseExt.lmb_is_included_base_step ops default_bo o1 o2.
Definition api_lmb_add_binding_base_step {V : Type} (ops : lat_ops V) (exact : bool)
  (s : int_intervals) (v : V) (base_bo : option (bit_offsetmap V)) : option (bit_offsetmap V) :=
  LmapBitwiseExt.lmb_add_binding_base_step ops exact s v base_bo.
Definition api_lmb_find_base_step {V : Type} (ops : lat_ops V) (s : int_intervals)
  (base_bo : option (bit_offsetmap V)) (acc : option V) : option V :=
  LmapBitwiseExt.lmb_find_base_step ops s base_bo acc.
Definition api_lmb_top_bot_is_bottom {M : Type} (st : LmapParam.lmap_state M) : bool :=
  LmapBitwiseExt.lmb_top_bot_is_bottom st.
Definition api_lmb_top_bot_is_empty {M : Type} (m_is_empty : M -> bool)
  (st : LmapParam.lmap_state M) : bool :=
  LmapBitwiseExt.lmb_top_bot_is_empty m_is_empty st.
Definition api_lmb_top_bot_join {M : Type} (m_join : M -> M -> M)
  (s1 s2 : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapBitwiseExt.lmb_top_bot_join m_join s1 s2.
Definition api_lmb_top_bot_is_included {M : Type} (m_is_included : M -> M -> bool)
  (s1 s2 : LmapParam.lmap_state M) : bool :=
  LmapBitwiseExt.lmb_top_bot_is_included m_is_included s1 s2.
Definition api_lmb_top_bot_add_base {M : Type} (m_add_base : M -> M)
  (st : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapBitwiseExt.lmb_top_bot_add_base m_add_base st.
Definition api_lmb_top_bot_remove_base {M : Type} (m_remove_base : M -> M)
  (st : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapBitwiseExt.lmb_top_bot_remove_base m_remove_base st.
Definition api_lmb_top_bot_filter_base {M : Type} (m_filter_base : M -> M)
  (st : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapBitwiseExt.lmb_top_bot_filter_base m_filter_base st.
Definition api_lmb_top_bot_map {M : Type} (m_map : M -> M)
  (st : LmapParam.lmap_state M) : LmapParam.lmap_state M :=
  LmapBitwiseExt.lmb_top_bot_map m_map st.

(** Single source of truth for the number of exported operations:
    23 (zones) + 29 (addresses and locations) + 35 (Lmap_bitwise)
    + 29 (Lmap / Cvalue.Model) + 12 (LocationsExt) + 22 (LmapParam)
    + 16 (LmapBitwiseExt) = 166. *)
Definition api_exported_ops : Z := 166.

(** ========================================================================= *)
(** Soundness re-exports (stated over the [api_*] names)                      *)
(** ========================================================================= *)

(** Zones. *)

Theorem api_z_join_sound : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 -> gamma_zone z1 b p \/ gamma_zone z2 b p ->
  gamma_zone (api_z_join z1 z2) b p.
Proof. exact MemoryZone.z_join_sound. Qed.

Theorem api_z_is_included_sound : forall z1 z2,
  wf_zone z1 -> wf_zone z2 -> api_z_is_included z1 z2 = true ->
  forall b p, gamma_zone z1 b p -> gamma_zone z2 b p.
Proof. exact MemoryZone.z_is_included_sound. Qed.

Theorem api_z_valid_intersects_sound : forall env z1 z2,
  wf_zone z1 -> wf_zone z2 ->
  (exists b p, MemoryZone.valid_bit env b p /\ gamma_zone z1 b p /\ gamma_zone z2 b p) ->
  api_z_valid_intersects env z1 z2 = true.
Proof. exact MemoryZone.z_valid_intersects_sound. Qed.

(** Addresses and locations. *)

Theorem api_ab_of_bytes_sound : forall a b o,
  wf_addr a -> (gamma_addr a b o <-> gamma_addr (api_ab_of_bytes a) b (8 * o)).
Proof. exact LocationsSpec.ab_of_bytes_iff. Qed.

Theorem api_loc_is_valid_sound : forall env ak l n b o,
  wf_loc l -> api_loc_is_valid env ak l = true -> loc_size l = SValue n ->
  gamma_loc l b o -> LocationsSpec.surely_valid env ak n b o.
Proof. exact LocationsSpec.loc_is_valid_sound. Qed.

Theorem api_loc_valid_part_sound : forall env ak bf l b o,
  wf_loc l -> gamma_loc l b o ->
  LocationsSpec.possibly_valid env ak (LocationsSpec.proj_size (loc_size l)) b o ->
  (bf = false -> o mod 8 = 0) ->
  gamma_loc (api_loc_valid_part env ak bf l) b o.
Proof. exact LocationsSpec.loc_valid_part_sound. Qed.

Theorem api_loc_overlaps_sound : forall partial l1 l2 b o1 o2,
  wf_loc l1 -> wf_loc l2 -> gamma_loc l1 b o1 -> gamma_loc l2 b o2 ->
  (forall n1 n2, loc_size l1 = SValue n1 -> loc_size l2 = SValue n2 ->
     (exists k, o1 <= k < o1 + n1 /\ o2 <= k < o2 + n2) /\
     (partial = true -> o1 <> o2 \/ n1 <> n2)) ->
  api_loc_overlaps partial l1 l2 = true.
Proof. exact LocationsSpec.loc_overlaps_sound. Qed.

(** Lmap_bitwise. *)

Theorem api_lmb_find_sound : forall V (ops : lat_ops V) vle env m z f b p,
  lat_laws ops vle -> LmapBitwise.gamma_lmb ops vle env m f -> gamma_zone z b p -> 0 <= b ->
  LmapBitwise.in_range env b p ->
  exists x, api_lmb_find ops env m z = Some x /\ vle (f b p) x.
Proof. exact LmapBitwise.lmb_find_sound. Qed.

Theorem api_lmb_join_sound : forall V (ops : lat_ops V) vle env m1 m2 f,
  lat_laws ops vle -> LmapBitwise.wf_lmb ops env m1 -> LmapBitwise.wf_lmb ops env m2 ->
  (LmapBitwise.gamma_lmb ops vle env m1 f \/ LmapBitwise.gamma_lmb ops vle env m2 f) ->
  LmapBitwise.gamma_lmb ops vle env (api_lmb_join ops env m1 m2) f.
Proof.
  intros V ops vle env m1 m2 f Hl Hw1 Hw2 [H | H].
  - exact (LmapBitwise.lmb_join_sound_l V ops vle env m1 m2 f Hl Hw1 Hw2 H).
  - exact (LmapBitwise.lmb_join_sound_r V ops vle env m1 m2 f Hl Hw1 Hw2 H).
Qed.

Theorem api_lmb_add_binding_exact_sound : forall V (ops : lat_ops V) vle env m z v f f',
  lat_laws ops vle -> LmapBitwise.wf_lmb ops env m -> wf_zone z ->
  LmapBitwise.gamma_lmb ops vle env m f ->
  (forall b p, 0 <= b -> LmapBitwise.in_range env b p ->
     if api_zone_memb z b p then vle (f' b p) v else vle (f' b p) (f b p)) ->
  LmapBitwise.gamma_lmb ops vle env (api_lmb_add_binding ops env true m z v) f'.
Proof. exact LmapBitwise.lmb_add_binding_exact_sound. Qed.

Theorem api_bool_lat_laws : forall dib,
  lat_laws (api_bool_lat_ops dib) LmapBitwise.bool_vle.
Proof. exact LmapBitwise.bool_lat_laws. Qed.

(** Lmap / Cvalue.Model. *)

Theorem api_m_join_sound : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 ->
  (gamma_model env le st1 cs \/ gamma_model env le st2 cs) ->
  gamma_model env le (api_m_join env st1 st2) cs.
Proof.
  intros env le st1 st2 cs Hw1 Hw2 [H | H].
  - exact (LmapModel.m_join_sound_l env le st1 st2 cs Hw1 Hw2 H).
  - exact (LmapModel.m_join_sound_r env le st1 st2 cs Hw1 Hw2 H).
Qed.

Theorem api_m_is_included_sound : forall env le st1 st2 cs,
  wf_model env st1 -> wf_model env st2 -> api_m_is_included env st1 st2 = true ->
  gamma_model env le st1 cs -> gamma_model env le st2 cs.
Proof. exact LmapModel.m_is_included_sound. Qed.

Theorem api_m_find_sound : forall env le cb st loc cs b o n,
  wf_env env -> wf_model env st -> wf_loc loc ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  cword_all_bits n (cs_read cs b o) ->
  gamma_v le n (api_m_find env le cb st loc) (cs_read cs b o).
Proof. exact LmapModel.m_find_sound. Qed.

Theorem api_m_add_binding_sound : forall env le exact st loc v cs b o n cw,
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
  loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
  gamma_v le n v cw -> cword_all_bits n cw ->
  gamma_model env le (api_m_add_binding env le exact st loc v) (cs_write cs b o n cw).
Proof. exact LmapModel.m_add_binding_sound. Qed.

Theorem api_m_memcpy_sound : forall env le exact st src dst n cs bs os bd od,
  wf_env env -> wf_model env st -> wf_addr src -> wf_addr dst ->
  gamma_model env le st cs ->
  gamma_addr src bs os -> cs_live cs bs = true ->
  valid_access (env_validity env bs) os n ->
  gamma_addr dst bd od -> cs_live cs bd = true ->
  valid_access (env_validity env bd) od n ->
  exists om,
    api_m_copy_offsetmap env le st src n = Value om /\
    gamma_model env le (api_m_paste_offsetmap env le exact st om dst n)
      (cs_set_mem cs bd (mem_write_slice (cs_mem cs bd) od n (mem_read_slice (cs_mem cs bs) os))).
Proof. exact LmapModel.m_memcpy_sound. Qed.

(** ========================================================================= *)
(** Exported helpers: wf / soundness re-exports of their Phase 1 lemmas       *)
(** ========================================================================= *)

Theorem api_bs_union_wf : forall s1 s2, wf_bs s1 -> wf_bs s2 -> wf_bs (api_bs_union s1 s2).
Proof. exact MemoryZone.bs_union_wf. Qed.

Theorem api_bs_union_sound : forall s1 s2 b, wf_bs s1 -> wf_bs s2 ->
  (bs_mem b (api_bs_union s1 s2) <-> bs_mem b s1 \/ bs_mem b s2).
Proof. exact MemoryZone.bs_union_mem. Qed.

Theorem api_bs_inter_wf : forall s1 s2, wf_bs s1 -> wf_bs s2 -> wf_bs (api_bs_inter s1 s2).
Proof. exact MemoryZone.bs_inter_wf. Qed.

Theorem api_bs_inter_sound : forall s1 s2 b, wf_bs s1 -> wf_bs s2 ->
  bs_mem b s1 -> bs_mem b s2 -> bs_mem b (api_bs_inter s1 s2).
Proof. exact MemoryZone.bs_inter_mem. Qed.

Theorem api_bs_included_sound : forall s1 s2 b, wf_bs s1 ->
  api_bs_included s1 s2 = true -> bs_mem b s1 -> bs_mem b s2.
Proof. exact MemoryZone.bs_included_sound. Qed.

Theorem api_bs_intersects_sound : forall s1 s2 b,
  bs_mem b s1 -> bs_mem b s2 -> api_bs_intersects s1 s2 = true.
Proof. exact MemoryZone.bs_intersects_sound. Qed.

Theorem api_valid_itvs_wf : forall env b, wf_itvs (api_valid_itvs env b).
Proof. exact MemoryZone.valid_itvs_wf. Qed.

Theorem api_valid_itvs_sound : forall env b p,
  gamma_itvs (api_valid_itvs env b) p <-> MemoryZone.valid_bit env b p.
Proof. exact MemoryZone.valid_itvs_iff. Qed.

Theorem api_ab_map_ival_wf : forall f a,
  (forall iv, wf_ival_in iv -> wf_ival_in (f iv)) -> wf_addr a -> wf_addr (api_ab_map_ival f a).
Proof. exact LocationsSpec.ab_map_ival_wf. Qed.

Theorem api_offset_for_validity_wf : forall bf ak n val,
  wf_ival_in (api_offset_for_validity bf ak n val).
Proof. exact LocationsSpec.offset_for_validity_wf. Qed.

Theorem api_offset_for_validity_covers_surely : forall ak n val o,
  wf_validity val -> LocationsSpec.in_validity_surely ak n val o ->
  gamma_ival_in (api_offset_for_validity true ak n val) o.
Proof. exact LocationsSpec.in_validity_surely_ofv. Qed.

Theorem api_offset_is_in_validity_sound : forall ak n val iv o,
  api_offset_is_in_validity ak n val iv = true -> gamma_ival_in iv o ->
  LocationsSpec.in_validity_surely ak n val o.
Proof. exact LocationsSpec.offset_is_in_validity_spec. Qed.

Theorem api_is_valid_offset_sound : forall env ak n b iv o,
  api_is_valid_offset env ak n b iv = true -> gamma_ival_in iv o ->
  LocationsSpec.surely_valid env ak n b o.
Proof. exact LocationsSpec.is_valid_offset_spec. Qed.

Theorem api_bo_is_default_sound : forall V (ops : lat_ops V) vle bo p x,
  lat_laws ops vle -> api_bo_is_default ops bo = true -> api_bo_get p bo = Some x ->
  x = lo_default ops.
Proof. exact LmapBitwise.bo_is_default_get. Qed.

Theorem api_bo_canon_sound : forall V (ops : lat_ops V) bo bo',
  api_bo_canon ops bo = Some bo' -> bo' = bo.
Proof. exact LmapBitwise.bo_canon_some. Qed.

Theorem api_lmb_default_bo_wf : forall V (ops : lat_ops V) env b d,
  api_lmb_default_bo ops env b = Some d -> LmapBitwise.wf_bound env b d.
Proof. exact LmapBitwise.lmb_default_wf. Qed.

Theorem api_lmb_default_bo_sound : forall V (ops : lat_ops V) env b p,
  LmapBitwise.in_range env b p ->
  exists d, api_lmb_default_bo ops env b = Some d /\ api_bo_get p d = Some (lo_default ops).
Proof. exact LmapBitwise.lmb_default_in_range. Qed.

Theorem api_lmb_find_bo_wf : forall V (ops : lat_ops V) env mm b bo,
  LmapBitwise.wf_lmb ops env (LMBMap mm) -> api_lmb_find_bo ops env b mm = Some bo ->
  LmapBitwise.wf_bound env b bo.
Proof. exact LmapBitwise.lmb_find_bo_wf. Qed.

Theorem api_lmb_get_bound : forall V (ops : lat_ops V) env mm b bo p,
  am_find b mm = Some bo -> api_lmb_get ops env mm b p = api_bo_get p bo.
Proof. exact LmapBitwise.lmb_get_bound. Qed.

Theorem api_lmb_get_unbound : forall V (ops : lat_ops V) env mm b p,
  am_find b mm = None -> LmapBitwise.in_range env b p ->
  api_lmb_get ops env mm b p = Some (lo_default ops).
Proof. exact LmapBitwise.lmb_get_unbound. Qed.

Theorem api_lmb_get_cover : forall V (ops : lat_ops V) env mm b p,
  LmapBitwise.wf_lmb ops env (LMBMap mm) -> LmapBitwise.in_range env b p ->
  exists x, api_lmb_get ops env mm b p = Some x.
Proof. exact LmapBitwise.lmb_get_cover. Qed.

Theorem api_vou_make_initialized_spec : forall v,
  api_vou_make_initialized v = vou_remove_indeterminateness v.
Proof. exact LmapModel.vou_make_initialized_eq. Qed.

Theorem api_vou_make_initialized_wf : forall v,
  wf_vou v -> wf_vou (api_vou_make_initialized v).
Proof. exact LmapModel.vou_make_initialized_wf. Qed.

(** Wave 2 soundness re-exports. *)

Theorem api_loc_is_valid_ext_sound : forall env ak l n b o,
  LocationsExt.wf_loc_ext l -> api_loc_is_valid_ext env ak l = true ->
  LocationsExt.loc_ext_size l = SValue n -> LocationsExt.gamma_loc_ext l b o ->
  LocationsSpec.surely_valid env ak n b o.
Proof. exact LocationsExt.loc_is_valid_ext_sound. Qed.

Theorem api_loc_enumerate_bits_ext_sound : forall plevel l b o k,
  LocationsExt.wf_loc_ext l -> LocationsExt.gamma_loc_ext l b o ->
  (match LocationsExt.loc_ext_size l with SValue n => 0 <= k < n | STop => True end) ->
  gamma_zone (api_loc_enumerate_bits_ext plevel l) b (o + k).
Proof. exact LocationsExt.loc_enumerate_bits_ext_sound. Qed.

Theorem api_lm_paste_offsetmap_step_oob_bottom : forall OM
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM) (om_dst : OM),
  0 < size ->
  paste_slice (exact && loc_card01) om_dst = Bottom ->
  api_lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice (Value om_dst) false =
  (false, LmapParam.LMKeep).
Proof. exact LmapParam.lm_paste_offsetmap_step_oob_preserves_bottom. Qed.

Theorem api_bo_add_binding_ival_sound : forall V (ops : lat_ops V) vle plevel exact val offsets n v
  (bo : bit_offsetmap V) o,
  lat_laws ops vle ->
  wf_ival_in_ext offsets ->
  gamma_ival_in_ext offsets o ->
  valid_access val o n ->
  exists bo',
    api_bo_add_binding_ival ops plevel exact val offsets (SValue n) v bo = Value bo' /\
    forall p w, LmapBitwise.bo_get p bo = Some w ->
      exists y, LmapBitwise.bo_get p bo' = Some y /\
        (o <= p < o + n -> vle v y) /\
        (~ (o <= p < o + n) -> vle w y).
Proof. exact LmapBitwiseExt.bo_add_binding_ival_sound. Qed.

Theorem api_lmb_join_base_step_sound : forall V (ops : lat_ops V) vle size o1 o2 p x,
  lat_laws ops vle -> 0 <= size -> 0 <= p < size ->
  (match o1 with Some b1 => LmapBitwise.wf_bo size b1 | None => True end) ->
  (match o2 with Some b2 => LmapBitwise.wf_bo size b2 | None => True end) ->
  (LmapBitwiseExt.opt_bo_get ops size o1 p = Some x \/
   LmapBitwiseExt.opt_bo_get ops size o2 p = Some x) ->
  exists y,
    LmapBitwiseExt.opt_bo_get ops size
      (api_lmb_join_base_step ops (LmapBitwise.bo_create size (lo_default ops)) o1 o2) p = Some y /\
    vle x y.
Proof. exact LmapBitwiseExt.lmb_join_base_step_sound. Qed.

Theorem api_z_link_under : forall z1 z2 b p,
  wf_zone z1 -> wf_zone z2 ->
  gamma_zone (api_z_link z1 z2) b p ->
  gamma_zone z1 b p \/ gamma_zone z2 b p.
Proof. exact MemoryZone.z_link_under. Qed.

Theorem api_loc_valid_part_ext_sound : forall env ak bf l b o,
  LocationsExt.wf_loc_ext l -> LocationsExt.gamma_loc_ext l b o ->
  LocationsSpec.possibly_valid env ak (LocationsSpec.proj_size (LocationsExt.loc_ext_size l)) b o ->
  (bf = false -> o mod 8 = 0) ->
  LocationsExt.gamma_loc_ext (api_loc_valid_part_ext env ak bf l) b o.
Proof. exact LocationsExt.loc_valid_part_ext_sound. Qed.

Theorem api_loc_cardinal_zero_or_one_ext_sound : forall env l b1 o1 b2 o2,
  api_loc_cardinal_zero_or_one_ext env l = true ->
  LocationsExt.gamma_loc_ext l b1 o1 -> LocationsExt.gamma_loc_ext l b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof. exact LocationsExt.loc_cardinal_zero_or_one_ext_sound. Qed.

Theorem api_loc_valid_cardinal_zero_or_one_ext_sound : forall env for_writing l n b1 o1 b2 o2,
  LocationsExt.wf_loc_ext l -> api_loc_valid_cardinal_zero_or_one_ext env for_writing l = true ->
  LocationsExt.loc_ext_size l = SValue n ->
  LocationsExt.gamma_loc_ext l b1 o1 ->
  LocationsSpec.possibly_valid env (if for_writing then AKWrite else AKRead) n b1 o1 ->
  LocationsExt.gamma_loc_ext l b2 o2 ->
  LocationsSpec.possibly_valid env (if for_writing then AKWrite else AKRead) n b2 o2 ->
  b1 = b2 /\ o1 = o2 /\ bi_is_weak (env b1) = false.
Proof. exact LocationsExt.loc_valid_cardinal_zero_or_one_ext_sound. Qed.

Theorem api_loc_filter_base_ext_sound : forall f l b o,
  LocationsExt.wf_loc_ext l -> f b = true -> LocationsExt.gamma_loc_ext l b o ->
  LocationsExt.gamma_loc_ext (api_loc_filter_base_ext f l) b o.
Proof. exact LocationsExt.loc_filter_base_ext_sound. Qed.

Theorem api_loc_overlaps_ext_sound : forall partial l1 l2 b o1 o2,
  LocationsExt.wf_loc_ext l1 -> LocationsExt.wf_loc_ext l2 ->
  LocationsExt.gamma_loc_ext l1 b o1 -> LocationsExt.gamma_loc_ext l2 b o2 ->
  (forall n1 n2, LocationsExt.loc_ext_size l1 = SValue n1 ->
     LocationsExt.loc_ext_size l2 = SValue n2 ->
     (exists k, o1 <= k < o1 + n1 /\ o2 <= k < o2 + n2) /\
     (partial = true -> o1 <> o2 \/ n1 <> n2)) ->
  api_loc_overlaps_ext partial l1 l2 = true.
Proof. exact LocationsExt.loc_overlaps_ext_sound. Qed.

Theorem api_loc_enumerate_bits_under_ext_sound : forall plevel env l b p,
  LocationsExt.wf_loc_ext l ->
  gamma_zone (api_loc_enumerate_bits_under_ext plevel env l) b p ->
  exists n, LocationsExt.loc_ext_size l = SValue n /\ bi_is_weak (env b) = false /\
            exists o, LocationsExt.gamma_loc_ext l b o /\ o <= p < o + n.
Proof. exact LocationsExt.loc_enumerate_bits_under_ext_sound. Qed.

Theorem api_loc_enumerate_valid_bits_ext_sound : forall plevel env ak l b o k,
  LocationsExt.wf_loc_ext l -> LocationsExt.gamma_loc_ext l b o ->
  LocationsSpec.possibly_valid env ak (LocationsSpec.proj_size (LocationsExt.loc_ext_size l)) b o ->
  (match LocationsExt.loc_ext_size l with SValue n => 0 <= k < n | STop => True end) ->
  gamma_zone (api_loc_enumerate_valid_bits_ext plevel env ak l) b (o + k).
Proof. exact LocationsExt.loc_enumerate_valid_bits_ext_sound. Qed.

Theorem api_loc_enumerate_valid_bits_under_ext_sound : forall plevel env ak l b p,
  LocationsExt.wf_loc_ext l ->
  gamma_zone (api_loc_enumerate_valid_bits_under_ext plevel env ak l) b p ->
  exists n, LocationsExt.loc_ext_size l = SValue n /\ bi_is_weak (env b) = false /\
            exists o, LocationsExt.gamma_loc_ext l b o /\
                      LocationsSpec.possibly_valid env ak n b o /\ o <= p < o + n.
Proof. exact LocationsExt.loc_enumerate_valid_bits_under_ext_sound. Qed.

Theorem api_bo_create_get : forall V size (v : V) p,
  LmapBitwise.bo_get p (api_bo_create size v) =
  if (0 <=? p) && (p <? size) then Some v else None.
Proof. exact LmapBitwise.bo_get_create. Qed.

Theorem api_bo_map_get : forall V (g : V -> V) bo p,
  LmapBitwise.bo_get p (api_bo_map g bo) = option_map g (LmapBitwise.bo_get p bo).
Proof. exact LmapBitwise.bo_get_map. Qed.

Theorem api_bo_find_itv_sound : forall V (ops : lat_ops V) vle lo hi bo p x,
  lat_laws ops vle -> lo <= p <= hi -> LmapBitwise.bo_get p bo = Some x ->
  exists y, api_bo_find_itv ops lo hi bo = Some y /\ vle x y.
Proof. exact LmapBitwise.bo_find_itv_sound. Qed.

Theorem api_bo_find_iset_sound : forall V (ops : lat_ops V) vle s bo p x,
  lat_laws ops vle -> gamma_itvs s p -> LmapBitwise.bo_get p bo = Some x ->
  exists y, api_bo_find_iset ops s bo = Some y /\ vle x y.
Proof. exact LmapBitwise.bo_find_iset_sound. Qed.

Theorem api_bo_add_iset_sound : forall V (ops : lat_ops V) vle exact val s v bo p w,
  lat_laws ops vle -> wf_itvs s -> val <> VInvalid -> LmapBitwise.bo_get p bo = Some w ->
  exists bo',
    api_bo_add_iset ops exact val s v bo = Value bo' /\
    exists y, LmapBitwise.bo_get p bo' = Some y /\
      (gamma_itvs s p /\ LmapBitwise.valid_bit_val val p -> vle v y) /\
      (~ (gamma_itvs s p /\ LmapBitwise.valid_bit_val val p) -> y = w) /\
      (exact = false \/ is_weak_validity val = true -> vle w y).
Proof. exact LmapBitwise.bo_add_iset_valid_sound. Qed.

Theorem api_bo_join_sound : forall V (ops : lat_ops V) size bo1 bo2 p x y,
  LmapBitwise.wf_bo size bo2 ->
  LmapBitwise.bo_get p bo1 = Some x -> LmapBitwise.bo_get p bo2 = Some y ->
  LmapBitwise.bo_get p (api_bo_join ops bo1 bo2) = Some (lo_join ops x y).
Proof. exact LmapBitwise.bo_get_join. Qed.

Theorem api_bo_is_included_sound : forall V (ops : lat_ops V) vle bo1 bo2 p x y,
  lat_laws ops vle -> api_bo_is_included ops bo1 bo2 = true ->
  LmapBitwise.bo_get p bo1 = Some x -> LmapBitwise.bo_get p bo2 = Some y -> vle x y.
Proof. exact LmapBitwise.bo_is_included_sound. Qed.

Theorem api_bo_is_single_interval_iff : forall V (bo : bit_offsetmap V),
  api_bo_is_single_interval bo = true <-> exists v, api_bo_single_interval_value bo = Some v.
Proof. exact LmapBitwiseExt.bo_is_single_interval_iff. Qed.

Theorem api_bo_single_interval_value_sound : forall V size (bo : bit_offsetmap V) v,
  LmapBitwise.wf_bo size bo -> api_bo_single_interval_value bo = Some v ->
  0 < size /\ forall p, 0 <= p < size -> LmapBitwise.bo_get p bo = Some v.
Proof. exact LmapBitwiseExt.bo_single_interval_value_sound. Qed.

Theorem api_bo_is_same_value_sound : forall V (ops : lat_ops V) vle (bo : bit_offsetmap V) v p x,
  lat_laws ops vle -> api_bo_is_same_value ops bo v = true ->
  LmapBitwise.bo_get p bo = Some x -> x = v.
Proof. exact LmapBitwiseExt.bo_is_same_value_sound. Qed.

Theorem api_lmb_loc_exact_spec : forall env loc,
  api_lmb_loc_exact env loc = true <->
  exists b iv, loc_addr loc = ABMap [(b, iv)] /\
    LmapBitwise.loc_is_single loc = true /\ is_weak_validity (bi_validity (env b)) = false.
Proof. exact LmapBitwise.lmb_loc_exact_spec. Qed.

Theorem api_lmb_is_included_base_step_sound : forall V (ops : lat_ops V) vle size o1 o2 p x y,
  lat_laws ops vle -> 0 <= size -> 0 <= p < size ->
  api_lmb_is_included_base_step ops (LmapBitwise.bo_create size (lo_default ops)) o1 o2 = true ->
  LmapBitwiseExt.opt_bo_get ops size o1 p = Some x ->
  LmapBitwiseExt.opt_bo_get ops size o2 p = Some y ->
  vle x y.
Proof. exact LmapBitwiseExt.lmb_is_included_base_step_sound. Qed.

Theorem api_lmb_add_binding_base_step_sound : forall V (ops : lat_ops V) vle exact s v size bo p w,
  lat_laws ops vle -> LmapBitwise.wf_bo size bo -> 0 <= p < size ->
  LmapBitwise.bo_get p bo = Some w ->
  exists y,
    LmapBitwiseExt.opt_bo_get ops size (api_lmb_add_binding_base_step ops exact s v (Some bo)) p = Some y /\
    (LmapBitwise.itvs_memb s p = true -> vle v y) /\
    (LmapBitwise.itvs_memb s p = false -> y = w) /\
    (exact = false -> vle w y).
Proof. exact LmapBitwiseExt.lmb_add_binding_base_step_sound. Qed.

Theorem api_lmb_find_base_step_sound : forall V (ops : lat_ops V) vle s base_bo acc p x,
  lat_laws ops vle ->
  ((exists bo, base_bo = Some bo /\ gamma_itvs s p /\ LmapBitwise.bo_get p bo = Some x) \/
   acc = Some x) ->
  exists y, api_lmb_find_base_step ops s base_bo acc = Some y /\ vle x y.
Proof. exact LmapBitwiseExt.lmb_find_base_step_sound. Qed.

Theorem api_lmb_top_bot_is_bottom_spec : forall M (st : LmapParam.lmap_state M),
  api_lmb_top_bot_is_bottom st = true <-> st = LmapParam.LMBottom.
Proof. exact LmapBitwiseExt.lmb_top_bot_is_bottom_spec. Qed.

Theorem api_lmb_top_bot_is_empty_spec : forall M (m_is_empty : M -> bool) (st : LmapParam.lmap_state M),
  api_lmb_top_bot_is_empty m_is_empty st = true <->
  exists m, st = LmapParam.LMMap m /\ m_is_empty m = true.
Proof. exact LmapBitwiseExt.lmb_top_bot_is_empty_spec. Qed.

Theorem api_lmb_top_bot_join_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_join : M -> M -> M) s1 s2 s,
  (forall m1 m2 x, gamma_m m1 x \/ gamma_m m2 x -> gamma_m (m_join m1 m2) x) ->
  (LmapParam.gamma_lmap_state gamma_m s1 s \/ LmapParam.gamma_lmap_state gamma_m s2 s) ->
  LmapParam.gamma_lmap_state gamma_m (api_lmb_top_bot_join m_join s1 s2) s.
Proof. exact LmapBitwiseExt.lmb_top_bot_join_sound. Qed.

Theorem api_lmb_top_bot_is_included_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_is_included : M -> M -> bool) s1 s2 s,
  (forall m1 m2, m_is_included m1 m2 = true -> forall x, gamma_m m1 x -> gamma_m m2 x) ->
  api_lmb_top_bot_is_included m_is_included s1 s2 = true ->
  LmapParam.gamma_lmap_state gamma_m s1 s ->
  LmapParam.gamma_lmap_state gamma_m s2 s.
Proof. exact LmapBitwiseExt.lmb_top_bot_is_included_sound. Qed.

Theorem api_lmb_top_bot_add_base_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_add_base : M -> M) (f_conc : S -> S) (st : LmapParam.lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_add_base m) (f_conc x)) ->
  LmapParam.gamma_lmap_state gamma_m st s ->
  LmapParam.gamma_lmap_state gamma_m (api_lmb_top_bot_add_base m_add_base st) (f_conc s).
Proof. exact LmapBitwiseExt.lmb_top_bot_add_base_sound. Qed.

Theorem api_lmb_top_bot_remove_base_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_remove_base : M -> M) (f_conc : S -> S) (st : LmapParam.lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_remove_base m) (f_conc x)) ->
  LmapParam.gamma_lmap_state gamma_m st s ->
  LmapParam.gamma_lmap_state gamma_m (api_lmb_top_bot_remove_base m_remove_base st) (f_conc s).
Proof. exact LmapBitwiseExt.lmb_top_bot_remove_base_sound. Qed.

Theorem api_lmb_top_bot_filter_base_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_filter_base : M -> M) (f_conc : S -> S) (st : LmapParam.lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_filter_base m) (f_conc x)) ->
  LmapParam.gamma_lmap_state gamma_m st s ->
  LmapParam.gamma_lmap_state gamma_m (api_lmb_top_bot_filter_base m_filter_base st) (f_conc s).
Proof. exact LmapBitwiseExt.lmb_top_bot_filter_base_sound. Qed.

Theorem api_lmb_top_bot_map_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_map : M -> M) (f_conc : S -> S) (st : LmapParam.lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_map m) (f_conc x)) ->
  LmapParam.gamma_lmap_state gamma_m st s ->
  LmapParam.gamma_lmap_state gamma_m (api_lmb_top_bot_map m_map st) (f_conc s).
Proof. exact LmapBitwiseExt.lmb_top_bot_map_sound. Qed.

Theorem api_lm_is_top_spec : forall M (st : LmapParam.lmap_state M),
  api_lm_is_top st = true <-> st = LmapParam.LMTop.
Proof. exact LmapParam.lm_is_top_spec. Qed.

Theorem api_lm_is_reachable_spec : forall M (st : LmapParam.lmap_state M),
  api_lm_is_reachable st = true <-> st <> LmapParam.LMBottom.
Proof. exact LmapParam.lm_is_reachable_spec. Qed.

Theorem api_lm_is_empty_map_spec : forall M (m_is_empty : M -> bool) (st : LmapParam.lmap_state M),
  api_lm_is_empty_map m_is_empty st = true <->
  exists m, st = LmapParam.LMMap m /\ m_is_empty m = true.
Proof. exact LmapParam.lm_is_empty_map_spec. Qed.

Theorem api_lm_join_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_equal : M -> M -> bool) (m_join : M -> M -> M) s1 s2 s,
  (forall m1 m2, m_equal m1 m2 = true -> forall x, gamma_m m2 x -> gamma_m m1 x) ->
  (forall m1 m2 x, gamma_m m1 x \/ gamma_m m2 x -> gamma_m (m_join m1 m2) x) ->
  (LmapParam.gamma_lmap_state gamma_m s1 s \/ LmapParam.gamma_lmap_state gamma_m s2 s) ->
  LmapParam.gamma_lmap_state gamma_m (api_lm_join_top_bot m_equal m_join s1 s2) s.
Proof. exact LmapParam.lm_join_top_bot_sound. Qed.

Theorem api_lm_is_included_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_is_included : M -> M -> bool) s1 s2 s,
  (forall m1 m2, m_is_included m1 m2 = true -> forall x, gamma_m m1 x -> gamma_m m2 x) ->
  api_lm_is_included_top_bot m_is_included s1 s2 = true ->
  LmapParam.gamma_lmap_state gamma_m s1 s ->
  LmapParam.gamma_lmap_state gamma_m s2 s.
Proof. exact LmapParam.lm_is_included_top_bot_sound. Qed.

Theorem api_lm_narrow_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_equal : M -> M -> bool) (m_narrow : M -> M -> option M) s1 s2 s,
  (forall m1 m2 x, gamma_m m1 x -> gamma_m m2 x ->
     exists m, m_narrow m1 m2 = Some m /\ gamma_m m x) ->
  LmapParam.gamma_lmap_state gamma_m s1 s ->
  LmapParam.gamma_lmap_state gamma_m s2 s ->
  LmapParam.gamma_lmap_state gamma_m (api_lm_narrow_top_bot m_equal m_narrow s1 s2) s.
Proof. exact LmapParam.lm_narrow_top_bot_sound. Qed.

Theorem api_lm_widen_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_widen : M -> M -> M) s1 s2 s,
  (forall m1 m2 x, gamma_m m1 x \/ gamma_m m2 x -> gamma_m (m_widen m1 m2) x) ->
  (LmapParam.gamma_lmap_state gamma_m s1 s \/ LmapParam.gamma_lmap_state gamma_m s2 s) ->
  LmapParam.gamma_lmap_state gamma_m (api_lm_widen_top_bot m_widen s1 s2) s.
Proof. exact LmapParam.lm_widen_top_bot_sound. Qed.

Theorem api_lm_merge_top_bot_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_merge : M -> M -> M) into t s1 s2 s,
  (forall m1 m2, gamma_m m1 s1 -> gamma_m m2 s2 -> gamma_m (m_merge m1 m2) s) ->
  LmapParam.gamma_lmap_state gamma_m into s1 ->
  LmapParam.gamma_lmap_state gamma_m t s2 ->
  LmapParam.gamma_lmap_state gamma_m (api_lm_merge_top_bot m_merge into t) s.
Proof. exact LmapParam.lm_merge_top_bot_sound. Qed.

Theorem api_lm_find_base_or_default_sound : forall M OM B (gamma_m : M -> B -> Prop)
  (gamma_om : OM -> B -> Prop) (m_find_opt : M -> option OM) (default_om : or_bottom OM) st b,
  (forall m x, gamma_m m x ->
     match m_find_opt m with
     | Some om => gamma_om om x
     | None => match default_om with Bottom => False | Value d => gamma_om d x end
     end) ->
  LmapParam.gamma_lmap_state gamma_m st b ->
  match api_lm_find_base_or_default m_find_opt default_om st with
  | LmapParam.LMLBottom => False
  | LmapParam.LMLTop => True
  | LmapParam.LMLValue om => gamma_om om b
  end.
Proof. exact LmapParam.lm_find_base_or_default_sound. Qed.

Theorem api_lm_decide_join_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : LmapParam.default_contents V)
  (om_join : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y \/ gamma_om b y -> gamma_om (om_join a b) y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | LmapParam.DCBottom => forall y, ~ gamma_om default_om y
   | LmapParam.DCTop topv =>
       (forall y, gamma_om default_om y) /\
       (forall r, om_is_same_value r topv = true -> forall y, gamma_om r y -> gamma_om default_om y)
   | LmapParam.DCConstant cv =>
       forall r, om_is_same_value r cv = true -> forall y, gamma_om r y -> gamma_om default_om y
   | LmapParam.DCOther => True
   end) ->
  (gamma_om (LmapParam.opt_om_val default_om o1) x \/
   gamma_om (LmapParam.opt_om_val default_om o2) x) ->
  gamma_om (LmapParam.opt_om_val default_om
    (api_lm_decide_join_base dc om_join om_is_same_value om_equal default_om o1 o2)) x.
Proof. exact LmapParam.lm_decide_join_base_sound. Qed.

Theorem api_lm_decide_is_included_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : LmapParam.default_contents V)
  (om_is_included : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b, om_is_included a b = true -> forall y, gamma_om a y -> gamma_om b y) ->
  (match dc with
   | LmapParam.DCBottom => forall y, ~ gamma_om default_om y
   | LmapParam.DCTop _ => forall y, gamma_om default_om y
   | LmapParam.DCConstant _ | LmapParam.DCOther => True
   end) ->
  api_lm_decide_is_included_base dc om_is_included default_om o1 o2 = true ->
  gamma_om (LmapParam.opt_om_val default_om o1) x ->
  gamma_om (LmapParam.opt_om_val default_om o2) x.
Proof. exact LmapParam.lm_decide_is_included_base_sound. Qed.

Theorem api_lm_decide_narrow_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : LmapParam.default_contents V)
  (om_narrow : OM -> OM -> option OM)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y -> gamma_om b y ->
     exists r, om_narrow a b = Some r /\ gamma_om r y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | LmapParam.DCBottom => forall y, ~ gamma_om default_om y
   | LmapParam.DCTop _ => forall y, gamma_om default_om y
   | LmapParam.DCConstant _ | LmapParam.DCOther => True
   end) ->
  gamma_om (LmapParam.opt_om_val default_om o1) x ->
  gamma_om (LmapParam.opt_om_val default_om o2) x ->
  match api_lm_decide_narrow_base dc om_narrow om_equal default_om o1 o2 with
  | LmapParam.LMNBottom => False
  | LmapParam.LMNNone => gamma_om default_om x
  | LmapParam.LMNSome r => gamma_om r x
  end.
Proof. exact LmapParam.lm_decide_narrow_base_sound. Qed.

Theorem api_lm_decide_widen_base_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : LmapParam.default_contents V)
  (om_widen : OM -> OM -> OM)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (o1 o2 : option OM) (x : B),
  (forall a b y, gamma_om a y \/ gamma_om b y -> gamma_om (om_widen a b) y) ->
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | LmapParam.DCBottom => forall y, ~ gamma_om default_om y
   | LmapParam.DCTop topv =>
       (forall y, gamma_om default_om y) /\
       (forall r, om_is_same_value r topv = true -> forall y, gamma_om r y -> gamma_om default_om y)
   | LmapParam.DCConstant cv =>
       forall r, om_is_same_value r cv = true -> forall y, gamma_om r y -> gamma_om default_om y
   | LmapParam.DCOther => True
   end) ->
  (gamma_om (LmapParam.opt_om_val default_om o1) x \/
   gamma_om (LmapParam.opt_om_val default_om o2) x) ->
  gamma_om (LmapParam.opt_om_val default_om
    (api_lm_decide_widen_base dc om_widen om_is_same_value om_equal default_om o1 o2)) x.
Proof. exact LmapParam.lm_decide_widen_base_sound. Qed.

Theorem api_lm_add_base_step_sound : forall V OM B (gamma_om : OM -> B -> Prop)
  (dc : LmapParam.default_contents V)
  (om_is_same_value : OM -> V -> bool)
  (om_equal : OM -> OM -> bool)
  (default_om : OM) (om : OM) (x : B),
  (forall a b y, om_equal a b = true -> gamma_om a y -> gamma_om b y) ->
  (match dc with
   | LmapParam.DCTop v | LmapParam.DCConstant v =>
       forall r, om_is_same_value r v = true -> forall y, gamma_om r y -> gamma_om default_om y
   | LmapParam.DCBottom | LmapParam.DCOther => True
   end) ->
  gamma_om om x ->
  match api_lm_add_base_step dc om_is_same_value om_equal default_om om with
  | LmapParam.LMKeep => gamma_om om x
  | LmapParam.LMSet r => gamma_om r x
  | LmapParam.LMRemove => gamma_om default_om x
  end.
Proof. exact LmapParam.lm_add_base_step_sound. Qed.

Theorem api_lm_remove_base_step_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_remove : M -> M) (f_conc : S -> S) (st : LmapParam.lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_remove m) (f_conc x)) ->
  LmapParam.gamma_lmap_state gamma_m st s ->
  LmapParam.gamma_lmap_state gamma_m (api_lm_remove_base_step m_remove st) (f_conc s).
Proof. exact LmapParam.lm_remove_base_step_sound. Qed.

Theorem api_lm_filter_base_step_sound : forall M S (gamma_m : M -> S -> Prop)
  (m_filter : M -> M) (f_conc : S -> S) (st : LmapParam.lmap_state M) (s : S),
  (forall m x, gamma_m m x -> gamma_m (m_filter m) (f_conc x)) ->
  LmapParam.gamma_lmap_state gamma_m st s ->
  LmapParam.gamma_lmap_state gamma_m (api_lm_filter_base_step m_filter st) (f_conc s).
Proof. exact LmapParam.lm_filter_base_step_sound. Qed.

Theorem api_lm_find_step_sound : forall V OM W B (gamma_v : V -> W -> Prop) (gamma_om : OM -> B -> Prop)
  (v_join : V -> V -> V) (find_om : OM -> or_bottom V)
  (base_om : or_bottom OM) (acc : or_bottom V) (b : B) (w : W),
  (forall v1 v2 x, gamma_v v1 x \/ gamma_v v2 x -> gamma_v (v_join v1 v2) x) ->
  (forall om, gamma_om om b ->
     exists v, find_om om = Value v /\ gamma_v v w) ->
  ((exists om, base_om = Value om /\ gamma_om om b) \/
   (exists v, acc = Value v /\ gamma_v v w)) ->
  exists v, api_lm_find_step v_join find_om base_om acc = Value v /\ gamma_v v w.
Proof. exact LmapParam.lm_find_step_sound. Qed.

Theorem api_lm_copy_offsetmap_step_sound : forall OM B (gamma_om : OM -> B -> Prop)
  (om_join : OM -> OM -> OM) (copy_slice : OM -> or_bottom OM)
  (base_om : or_bottom OM) (acc : or_bottom OM) (b_src b_slice : B),
  (forall o1 o2 x, gamma_om o1 x \/ gamma_om o2 x -> gamma_om (om_join o1 o2) x) ->
  (forall om, gamma_om om b_src ->
     exists s, copy_slice om = Value s /\ gamma_om s b_slice) ->
  ((exists om, base_om = Value om /\ gamma_om om b_src) \/
   (exists s, acc = Value s /\ gamma_om s b_slice)) ->
  exists s, api_lm_copy_offsetmap_step om_join copy_slice base_om acc = Value s /\ gamma_om s b_slice.
Proof. exact LmapParam.lm_copy_offsetmap_step_sound. Qed.

Theorem api_lm_add_binding_step_sound : forall OM B (gamma_om : OM -> B -> Prop)
  (exact loc_card01 : bool) (om_equal : OM -> OM -> bool)
  (update_om : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM) (had_nb : bool) (om : OM) (b_new : B),
  (forall o1 o2 y, om_equal o1 o2 = true -> gamma_om o2 y -> gamma_om o1 y) ->
  base_om = Value om ->
  (exists om', update_om (exact && loc_card01) om = Value om' /\ gamma_om om' b_new) ->
  exists act,
    api_lm_add_binding_step exact loc_card01 om_equal update_om base_om had_nb = (true, act) /\
    match act with
    | LmapParam.LMKeep => gamma_om om b_new
    | LmapParam.LMSet om' => gamma_om om' b_new
    | LmapParam.LMRemove => False
    end.
Proof. exact LmapParam.lm_add_binding_step_sound. Qed.

Theorem api_lm_paste_offsetmap_step_sound : forall OM B (gamma_om : OM -> B -> Prop)
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM) (had_nb : bool) (om_dst : OM) (b_new : B),
  (forall o1 o2 y, om_equal o1 o2 = true -> gamma_om o2 y -> gamma_om o1 y) ->
  0 < size ->
  base_om = Value om_dst ->
  (exists om_new, paste_slice (exact && loc_card01) om_dst = Value om_new /\ gamma_om om_new b_new) ->
  exists act,
    api_lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice base_om had_nb = (true, act) /\
    match act with
    | LmapParam.LMKeep => gamma_om om_dst b_new
    | LmapParam.LMSet om_new => gamma_om om_new b_new
    | LmapParam.LMRemove => False
    end.
Proof. exact LmapParam.lm_paste_offsetmap_step_sound. Qed.

Theorem api_lm_paste_offsetmap_step_size_nonpos : forall OM
  (exact loc_card01 : bool) (size : Z) (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM) (base_om : or_bottom OM) (had_nb : bool),
  size <= 0 ->
  api_lm_paste_offsetmap_step exact loc_card01 size om_equal paste_slice base_om had_nb =
  (true, LmapParam.LMKeep).
Proof. exact LmapParam.lm_paste_offsetmap_step_size_nonpos. Qed.

Theorem api_lm_finalize_binding_spec : forall M (had_nb : bool) (m : M),
  api_lm_finalize_binding had_nb m = if had_nb then LmapParam.LMMap m else LmapParam.LMBottom.
Proof. exact LmapParam.lm_finalize_binding_spec. Qed.
