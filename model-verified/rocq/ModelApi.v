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
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LmapBitwise LmapModel.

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
Definition api_bo_add_iset {V : Type} (ops : lat_ops V) (exact : bool) (s : int_intervals)
  (v : V) (bo : bit_offsetmap V) : bit_offsetmap V :=
  LmapBitwise.bo_add_iset ops exact s v bo.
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

(** Single source of truth for the number of exported operations:
    23 (zones) + 29 (addresses and locations) + 35 (Lmap_bitwise)
    + 29 (Lmap / Cvalue.Model). *)
Definition api_exported_ops : Z := 116.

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
