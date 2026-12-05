From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.

Open Scope Z_scope.

(** Unified OCaml-extraction-friendly API module re-exporting all 66
    OFFSETMAP_CORE operations across Int_Intervals, Tr_offset,
    V_Or_Uninitialized, and Offsetmap with clean non-dependent types
    (producing zero Obj.magic and zero assert false in extracted OCaml). *)

(** ========================================================================= *)
(** Int_Intervals operations (15 operations)                                  *)
(** ========================================================================= *)

Definition api_itv_bottom : int_intervals := IntIntervals.itv_bottom.
Definition api_itv_top : int_intervals := IntIntervals.itv_top.
Definition api_itv_is_top (s : int_intervals) : bool := IntIntervals.itv_is_top s.
Definition api_itv_is_bottom (s : int_intervals) : bool := IntIntervals.itv_is_bottom s.
Definition api_itv_mem (p : Z) (s : int_intervals) : bool := IntIntervals.itv_mem p s.
Definition api_itv_inject_bounds (lo hi : Z) : int_intervals := IntIntervals.itv_inject_bounds lo hi.
Definition api_itv_inject_list (l : list (Z * Z)) : int_intervals := IntIntervals.itv_inject_list l.
Definition api_itv_is_included (s1 s2 : int_intervals) : bool := IntIntervals.itv_is_included s1 s2.
Definition api_itv_intersects (s1 s2 : int_intervals) : bool := IntIntervals.itv_intersects s1 s2.
Definition api_itv_join (s1 s2 : int_intervals) : int_intervals := IntIntervals.itv_join s1 s2.
Definition api_itv_narrow (s1 s2 : int_intervals) : int_intervals := IntIntervals.itv_narrow s1 s2.
Definition api_itv_diff (s1 s2 : int_intervals) : int_intervals := IntIntervals.itv_diff s1 s2.
Definition api_itv_project_singleton (s : int_intervals) : option (Z * Z) :=
  IntIntervals.itv_project_singleton s.
Definition api_itv_from_ival_size (iv : ival_in) (size : Z) : int_intervals :=
  IntIntervals.itv_from_ival_size iv size.
Definition api_itv_from_ival_size_under (iv : ival_in) (size : Z) : int_intervals :=
  IntIntervals.itv_from_ival_size_under iv size.

(** ========================================================================= *)
(** Tr_offset operations (3 operations)                                       *)
(** ========================================================================= *)

Definition api_is_weak_validity (val : base_validity) : bool :=
  TrOffset.is_weak_validity val.
Definition api_size_from_validity (val : base_validity) : or_bottom Z :=
  TrOffset.size_from_validity val.
Definition api_trim_by_validity (iv : ival_in) (size : Z) (val : base_validity) : tr_offset :=
  TrOffset.trim_by_validity iv size val.

(** ========================================================================= *)
(** V_Or_Uninitialized operations (23 operations)                             *)
(** ========================================================================= *)

Definition api_vou_bottom : v_or_uninit := VOrUninit.vou_bottom.
Definition api_vou_uninitialized : v_or_uninit := VOrUninit.vou_uninitialized.
Definition api_vou_zero : v_or_uninit := VOrUninit.vou_zero.
Definition api_vou_top : v_or_uninit := VOrUninit.vou_top.
Definition api_vou_singleton (z : Z) : v_or_uninit := VOrUninit.vou_singleton z.
Definition api_vou_of_ival (iv : ival_in) : v_or_uninit := VOrUninit.vou_of_ival iv.
Definition api_vou_is_bottom (v : v_or_uninit) : bool := VOrUninit.vou_is_bottom v.
Definition api_vou_is_isotropic (v : v_or_uninit) : bool := VOrUninit.vou_is_isotropic v.
Definition api_vou_topify (v : v_or_uninit) : v_or_uninit := VOrUninit.vou_topify v.
Definition api_vou_anisotropic_cast (size : Z) (v : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_anisotropic_cast size v.
Definition api_vou_extract_bits (le : bool) (start stop size : Z) (v : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_extract_bits le start stop size v.
Definition api_vou_shift_bits (sh : Z) (v : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_shift_bits sh v.
Definition api_vou_merge_distinct_bits (conflate_bottom : bool) (v1 v2 : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_merge_distinct_bits conflate_bottom v1 v2.
Definition api_vou_merge_neutral_element : v_or_uninit := VOrUninit.vou_merge_neutral_element.
Definition api_vou_is_included (v1 v2 : v_or_uninit) : bool := VOrUninit.vou_is_included v1 v2.
Definition api_vou_join (v1 v2 : v_or_uninit) : v_or_uninit := VOrUninit.vou_join v1 v2.
Definition api_vou_narrow (v1 v2 : v_or_uninit) : v_or_uninit := VOrUninit.vou_narrow v1 v2.
Definition api_vou_narrow_reinterpret (le : bool) (w : Z) (v1 v2 : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_narrow_reinterpret le w v1 v2.
Definition api_vou_widen (v1 v2 : v_or_uninit) : v_or_uninit := VOrUninit.vou_widen v1 v2.
Definition api_vou_cardinal_zero_or_one (v : v_or_uninit) : bool :=
  VOrUninit.vou_cardinal_zero_or_one v.
Definition api_vou_reduce_by_initializedness (init : bool) (v : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_reduce_by_initializedness init v.
Definition api_vou_reduce_by_danglingness (esc : bool) (v : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_reduce_by_danglingness esc v.
Definition api_vou_remove_indeterminateness (v : v_or_uninit) : v_or_uninit :=
  VOrUninit.vou_remove_indeterminateness v.

(** ========================================================================= *)
(** Offsetmap operations (25 operations)                                      *)
(** ========================================================================= *)

Definition api_om_empty : offsetmap := OffsetmapSpec.om_empty.
Definition api_om_create (size : Z) (v : v_or_uninit) (size_v : Z) : offsetmap :=
  OffsetmapSpec.om_create size v size_v.
Definition api_om_create_isotropic (size : Z) (v : v_or_uninit) : offsetmap :=
  OffsetmapSpec.om_create_isotropic size v.
Definition api_om_size (m : offsetmap) : Z := OffsetmapSpec.om_size m.
Definition api_om_bounds (m : offsetmap) : option (Z * Z) := OffsetmapSpec.om_bounds m.
Definition api_om_is_single_interval (m : offsetmap) : bool :=
  OffsetmapSpec.om_is_single_interval m.
Definition api_om_single_interval_value (m : offsetmap) : option v_or_uninit :=
  OffsetmapSpec.om_single_interval_value m.
Definition api_om_is_same_value (m : offsetmap) (v : v_or_uninit) : bool :=
  OffsetmapSpec.om_is_same_value m v.
Definition api_om_cardinal_zero_or_one (m : offsetmap) : bool :=
  OffsetmapSpec.om_cardinal_zero_or_one m.

Definition api_om_is_included (m1 m2 : offsetmap) : bool :=
  OffsetmapLattice.om_is_included m1 m2.
Definition api_om_join (m1 m2 : offsetmap) : offsetmap :=
  OffsetmapLattice.om_join m1 m2.
Definition api_om_narrow (m1 m2 : offsetmap) : or_bottom offsetmap :=
  OffsetmapLattice.om_narrow m1 m2.
Definition api_om_narrow_reinterpret (le : bool) (m1 m2 : offsetmap) : or_bottom offsetmap :=
  OffsetmapLattice.om_narrow_reinterpret le m1 m2.
Definition api_om_widen (m1 m2 : offsetmap) : offsetmap :=
  OffsetmapLattice.om_widen m1 m2.
Definition api_om_map_on_values (f : v_or_uninit -> v_or_uninit) (m : offsetmap) : offsetmap :=
  OffsetmapLattice.om_map_on_values f m.

Definition api_om_find (le conflate_bottom : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (m : offsetmap) : v_or_uninit :=
  OffsetmapRead.om_find le conflate_bottom validity offsets size m.
Definition api_om_find_single (le conflate_bottom : bool) (offset size : Z) (m : offsetmap) : v_or_uninit :=
  OffsetmapRead.om_find_single le conflate_bottom offset size m.
Definition api_om_find_imprecise (iv : int_intervals) (m : offsetmap) : v_or_uninit :=
  OffsetmapRead.om_find_imprecise iv m.
Definition api_om_find_imprecise_everywhere (m : offsetmap) : v_or_uninit :=
  OffsetmapRead.om_find_imprecise_everywhere m.

Definition api_om_add (exact : bool) (lo hi rem modu : Z) (v : v_or_uninit) (m : offsetmap) : offsetmap :=
  OffsetmapWrite.om_add exact lo hi rem modu v m.
Definition api_om_update (le exact : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (v : v_or_uninit) (plevel : Z) (m : offsetmap)
  : or_bottom offsetmap :=
  OffsetmapWrite.om_update le exact validity offsets size v plevel m.
Definition api_om_update_under (le exact : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (v : v_or_uninit) (plevel : Z) (m : offsetmap)
  : or_bottom offsetmap :=
  OffsetmapWrite.om_update_under le exact validity offsets size v plevel m.
Definition api_om_update_imprecise_everywhere (validity : base_validity)
  (v : v_or_uninit) (m : offsetmap) : or_bottom offsetmap :=
  OffsetmapWrite.om_update_imprecise_everywhere validity v m.

Definition api_om_copy_slice (start stop : Z) (m : offsetmap) : or_bottom offsetmap :=
  OffsetmapSlice.om_copy_slice start stop m.
Definition api_om_paste_slice (validity : base_validity) (exact : bool)
  (src : offsetmap) (size : Z) (offsets : ival_in) (dst : offsetmap)
  : or_bottom offsetmap :=
  OffsetmapSlice.om_paste_slice validity exact src size offsets dst.

(** ========================================================================= *)
(** Top-level API soundness re-export theorems                                *)
(** ========================================================================= *)

Theorem api_om_find_sound : forall le (cb : bool) validity offsets size m M o,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_offsetmap le m M ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size m ->
  if cb then gamma_v_conflated le size (api_om_find le true validity offsets size m) (mem_read_slice M o)
  else gamma_v le size (api_om_find le false validity offsets size m) (mem_read_slice M o).
Proof. exact om_find_sound. Qed.

Theorem api_om_update_sound : forall le exact validity offsets size v plevel m M o cw,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_offsetmap le m M ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size m ->
  gamma_v le size v cw ->
  exists m',
    api_om_update le exact validity offsets size v plevel m = Value m' /\
    gamma_offsetmap le m' (mem_write_slice M o size cw).
Proof. exact om_update_sound. Qed.

Theorem api_om_copy_paste_sound : forall le validity exact src start stop size offsets dst M_src M_dst o,
  wf_offsetmap src -> wf_offsetmap dst -> wf_ival_in offsets -> wf_validity validity ->
  0 <= start -> start <= stop -> stop < om_size src ->
  size = stop - start + 1 ->
  gamma_offsetmap le src M_src -> gamma_offsetmap le dst M_dst ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size dst ->
  exists sub m',
    api_om_copy_slice start stop src = Value sub /\
    api_om_paste_slice validity exact sub size offsets dst = Value m' /\
    gamma_offsetmap le m' (mem_write_slice M_dst o size (mem_read_slice M_src start)).
Proof.
  intros le validity exact src start stop size offsets dst M_src M_dst o
    Hws Hwd Hwiv Hwval Hs Hss Hstop Hsz Hgs Hgd Hgo Hva Ho Hbound.
  destruct (om_copy_slice_sound le start stop src M_src Hws Hs Hss Hstop Hgs) as [sub [Hcopy Hgsub]].
  destruct (om_copy_slice_wf start stop src sub Hws Hcopy) as [Hwsub Hszsub].
  replace (stop <? start) with false in Hszsub by (symmetry; apply Z.ltb_ge; exact Hss).
  destruct (om_paste_slice_sound le validity exact sub size offsets dst (fun p => M_src (p + start)) M_dst o
              Hwsub Hwd Hwiv Hwval (ltac:(lia)) Hgsub Hgd Hgo Hva Ho Hbound) as [m' [Hpaste Hgm']].
  exists sub, m'. repeat split; [exact Hcopy | exact Hpaste |].
  unfold gamma_offsetmap in *. rewrite Forall_forall in *.
  intros sl Hin. specialize (Hgm' sl Hin).
  eapply gamma_slice_ext; [| exact Hgm'].
  intros p _. unfold mem_write_slice, mem_read_slice.
  destruct ((o <=? p) && (p <? o + size)); [f_equal; lia | reflexivity].
Qed.
