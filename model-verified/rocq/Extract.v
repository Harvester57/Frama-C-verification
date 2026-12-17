From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From ModelVerified Require Import
  ModelTypes MemoryZone LocationsSpec LocationsExt LmapBitwise LmapBitwiseExt
  LmapModel LmapParam ModelApi.
From ModelVerified Require ModelCompCertBridge.
From ModelVerified Require NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level [Theorem] of every model-verified file.      *)
(** All of them MUST print "Closed under the global context", except the 7    *)
(** [Mem.load] corollaries of ModelCompCertBridge (4 Stdlib.Reals axioms).    *)
(** ========================================================================= *)

(* ModelTypes.v (0 theorems) *)

(* MemoryZone.v (46 theorems) *)
Print Assumptions MemoryZone.z_bottom_wf.
Print Assumptions MemoryZone.z_top_wf.
Print Assumptions MemoryZone.z_bottom_empty.
Print Assumptions MemoryZone.z_top_full.
Print Assumptions MemoryZone.z_is_bottom_sound.
Print Assumptions MemoryZone.z_is_bottom_complete.
Print Assumptions MemoryZone.z_is_top_sound.
Print Assumptions MemoryZone.z_inject_wf.
Print Assumptions MemoryZone.z_inject_iff.
Print Assumptions MemoryZone.z_add_wf.
Print Assumptions MemoryZone.z_add_map_iff.
Print Assumptions MemoryZone.z_add_sound.
Print Assumptions MemoryZone.z_find_wf.
Print Assumptions MemoryZone.z_find_sound.
Print Assumptions MemoryZone.z_find_map_iff.
Print Assumptions MemoryZone.z_mem_base_map_iff.
Print Assumptions MemoryZone.z_mem_base_top_iff.
Print Assumptions MemoryZone.z_mem_base_sound.
Print Assumptions MemoryZone.z_get_bases_wf.
Print Assumptions MemoryZone.z_get_bases_sound.
Print Assumptions MemoryZone.z_of_bases_wf.
Print Assumptions MemoryZone.z_of_bases_iff.
Print Assumptions MemoryZone.z_of_bases_covering.
Print Assumptions MemoryZone.z_of_bases_covering_unknown.
Print Assumptions MemoryZone.z_of_bases_precise.
Print Assumptions MemoryZone.z_is_included_sound.
Print Assumptions MemoryZone.z_is_included_refl.
Print Assumptions MemoryZone.z_join_wf.
Print Assumptions MemoryZone.z_join_sound.
Print Assumptions MemoryZone.z_join_included_l.
Print Assumptions MemoryZone.z_narrow_wf.
Print Assumptions MemoryZone.z_narrow_sound.
Print Assumptions MemoryZone.z_diff_wf.
Print Assumptions MemoryZone.z_diff_sound.
Print Assumptions MemoryZone.z_diff_reduce.
Print Assumptions MemoryZone.z_intersects_sound.
Print Assumptions MemoryZone.z_intersects_map_iff.
Print Assumptions MemoryZone.z_valid_intersects_sound.
Print Assumptions MemoryZone.z_valid_intersects_intersects.
Print Assumptions MemoryZone.z_filter_base_wf.
Print Assumptions MemoryZone.z_filter_base_fin_iff.
Print Assumptions MemoryZone.z_filter_base_map_iff.
Print Assumptions MemoryZone.z_filter_base_sound.
Print Assumptions MemoryZone.z_filter_base_reduce.
Print Assumptions MemoryZone.z_link_wf.
Print Assumptions MemoryZone.z_link_under.

(* LocationsSpec.v (51 theorems) *)
Print Assumptions LocationsSpec.ab_bottom_wf.
Print Assumptions LocationsSpec.ab_top_wf.
Print Assumptions LocationsSpec.ab_bottom_empty.
Print Assumptions LocationsSpec.ab_top_full.
Print Assumptions LocationsSpec.ab_inject_wf.
Print Assumptions LocationsSpec.ab_inject_iff.
Print Assumptions LocationsSpec.ab_add_wf.
Print Assumptions LocationsSpec.ab_add_keep.
Print Assumptions LocationsSpec.ab_add_new.
Print Assumptions LocationsSpec.ab_filter_base_wf.
Print Assumptions LocationsSpec.ab_filter_base_exact.
Print Assumptions LocationsSpec.ab_filter_base_sound.
Print Assumptions LocationsSpec.ab_filter_base_reduce.
Print Assumptions LocationsSpec.ab_cardinal_zero_or_one_sound.
Print Assumptions LocationsSpec.ab_of_bytes_wf.
Print Assumptions LocationsSpec.ab_of_bytes_iff.
Print Assumptions LocationsSpec.ab_of_bytes_map_exact.
Print Assumptions LocationsSpec.ab_to_bytes_wf.
Print Assumptions LocationsSpec.ab_to_bytes_sound.
Print Assumptions LocationsSpec.ab_to_bytes_under_wf.
Print Assumptions LocationsSpec.ab_to_bytes_under_sound.
Print Assumptions LocationsSpec.ab_intersects_sound.
Print Assumptions LocationsSpec.valid_offset_wf.
Print Assumptions LocationsSpec.possibly_valid_bitfield.
Print Assumptions LocationsSpec.valid_access_possibly_valid.
Print Assumptions LocationsSpec.surely_valid_possibly.
Print Assumptions LocationsSpec.loc_bottom_wf.
Print Assumptions LocationsSpec.loc_top_wf.
Print Assumptions LocationsSpec.loc_make_wf.
Print Assumptions LocationsSpec.loc_bottom_empty.
Print Assumptions LocationsSpec.loc_top_full.
Print Assumptions LocationsSpec.loc_addr_bytes_wf.
Print Assumptions LocationsSpec.loc_addr_bytes_sound.
Print Assumptions LocationsSpec.loc_is_valid_sound.
Print Assumptions LocationsSpec.loc_valid_part_wf.
Print Assumptions LocationsSpec.loc_valid_part_reduce.
Print Assumptions LocationsSpec.loc_valid_part_sound.
Print Assumptions LocationsSpec.loc_cardinal_zero_or_one_sound.
Print Assumptions LocationsSpec.loc_valid_cardinal_zero_or_one_sound.
Print Assumptions LocationsSpec.loc_filter_base_wf.
Print Assumptions LocationsSpec.loc_filter_base_sound.
Print Assumptions LocationsSpec.loc_filter_base_reduce.
Print Assumptions LocationsSpec.loc_overlaps_sound.
Print Assumptions LocationsSpec.loc_enumerate_bits_wf.
Print Assumptions LocationsSpec.loc_enumerate_bits_sound.
Print Assumptions LocationsSpec.loc_enumerate_bits_under_wf.
Print Assumptions LocationsSpec.loc_enumerate_bits_under_sound.
Print Assumptions LocationsSpec.loc_enumerate_valid_bits_wf.
Print Assumptions LocationsSpec.loc_enumerate_valid_bits_sound.
Print Assumptions LocationsSpec.loc_enumerate_valid_bits_under_wf.
Print Assumptions LocationsSpec.loc_enumerate_valid_bits_under_sound.
Print Assumptions LocationsSpec.proj_size_top_zero.

(* LocationsExt.v (24 theorems) *)
Print Assumptions LocationsExt.addr_to_ext_wf.
Print Assumptions LocationsExt.addr_to_ext_gamma.
Print Assumptions LocationsExt.loc_to_ext_wf.
Print Assumptions LocationsExt.loc_to_ext_gamma.
Print Assumptions LocationsExt.loc_is_valid_ext_sound.
Print Assumptions LocationsExt.loc_valid_part_ext_wf.
Print Assumptions LocationsExt.loc_valid_part_ext_reduce.
Print Assumptions LocationsExt.loc_valid_part_ext_sound.
Print Assumptions LocationsExt.loc_cardinal_zero_or_one_ext_sound.
Print Assumptions LocationsExt.loc_valid_cardinal_zero_or_one_ext_sound.
Print Assumptions LocationsExt.loc_filter_base_ext_wf.
Print Assumptions LocationsExt.loc_filter_base_ext_sound.
Print Assumptions LocationsExt.loc_filter_base_ext_reduce.
Print Assumptions LocationsExt.loc_overlaps_ext_sound.
Print Assumptions LocationsExt.loc_enumerate_bits_ext_wf.
Print Assumptions LocationsExt.loc_enumerate_bits_ext_sound.
Print Assumptions LocationsExt.loc_enumerate_bits_under_ext_wf.
Print Assumptions LocationsExt.loc_enumerate_bits_under_ext_sound.
Print Assumptions LocationsExt.loc_enumerate_valid_bits_ext_wf.
Print Assumptions LocationsExt.loc_enumerate_valid_bits_ext_sound.
Print Assumptions LocationsExt.loc_enumerate_valid_bits_under_ext_wf.
Print Assumptions LocationsExt.loc_enumerate_valid_bits_under_ext_sound.
Print Assumptions LocationsExt.loc_enumerate_bits_ext_set_exact.
Print Assumptions LocationsExt.loc_enumerate_bits_ext_nonperiodic_precision.

(* LmapBitwise.v (65 theorems) *)
Print Assumptions LmapBitwise.bo_create_wf.
Print Assumptions LmapBitwise.bo_get_create.
Print Assumptions LmapBitwise.bo_get_map.
Print Assumptions LmapBitwise.bo_map_wf.
Print Assumptions LmapBitwise.bo_get_add.
Print Assumptions LmapBitwise.bo_add_wf.
Print Assumptions LmapBitwise.bo_find_itv_sound.
Print Assumptions LmapBitwise.bo_join_all_sound.
Print Assumptions LmapBitwise.bo_find_iset_sound.
Print Assumptions LmapBitwise.itvs_memb_spec.
Print Assumptions LmapBitwise.bo_add_iset_wf.
Print Assumptions LmapBitwise.bo_get_add_iset.
Print Assumptions LmapBitwise.bo_add_iset_valid_invalid.
Print Assumptions LmapBitwise.bo_add_iset_valid_wf.
Print Assumptions LmapBitwise.bo_add_iset_valid_sound.
Print Assumptions LmapBitwise.bo_join_wf.
Print Assumptions LmapBitwise.bo_get_join.
Print Assumptions LmapBitwise.bo_is_included_sound.
Print Assumptions LmapBitwise.bo_is_included_refl.
Print Assumptions LmapBitwise.lmb_bottom_wf.
Print Assumptions LmapBitwise.lmb_top_wf.
Print Assumptions LmapBitwise.lmb_empty_wf.
Print Assumptions LmapBitwise.gamma_lmb_bottom.
Print Assumptions LmapBitwise.gamma_lmb_top.
Print Assumptions LmapBitwise.gamma_lmb_empty.
Print Assumptions LmapBitwise.lmb_is_bottom_spec.
Print Assumptions LmapBitwise.lmb_is_empty_spec.
Print Assumptions LmapBitwise.zone_memb_spec.
Print Assumptions LmapBitwise.lmb_add_binding_wf.
Print Assumptions LmapBitwise.lmb_add_binding_weak_sound.
Print Assumptions LmapBitwise.lmb_add_binding_exact_sound.
Print Assumptions LmapBitwise.lmb_find_sound.
Print Assumptions LmapBitwise.lmb_find_top_state.
Print Assumptions LmapBitwise.lmb_find_top_zone.
Print Assumptions LmapBitwise.lmb_find_bottom.
Print Assumptions LmapBitwise.lmb_join_wf.
Print Assumptions LmapBitwise.lmb_join_sound_l.
Print Assumptions LmapBitwise.lmb_join_sound_r.
Print Assumptions LmapBitwise.lmb_is_included_sound.
Print Assumptions LmapBitwise.lmb_is_included_refl.
Print Assumptions LmapBitwise.lmb_add_base_wf.
Print Assumptions LmapBitwise.lmb_add_base_sound.
Print Assumptions LmapBitwise.lmb_remove_base_wf.
Print Assumptions LmapBitwise.lmb_remove_base_sound.
Print Assumptions LmapBitwise.lmb_filter_base_wf.
Print Assumptions LmapBitwise.lmb_filter_base_sound.
Print Assumptions LmapBitwise.lmb_map_wf.
Print Assumptions LmapBitwise.lmb_map_sound.
Print Assumptions LmapBitwise.lmb_map_sound_frame.
Print Assumptions LmapBitwise.loc_memb_spec.
Print Assumptions LmapBitwise.loc_zone_wf.
Print Assumptions LmapBitwise.lmb_add_binding_loc_wf.
Print Assumptions LmapBitwise.lmb_add_binding_loc_weak_sound.
Print Assumptions LmapBitwise.lmb_add_binding_loc_exact_sound.
Print Assumptions LmapBitwise.lmb_add_binding_loc_not_exact.
Print Assumptions LmapBitwise.lmb_add_binding_loc_not_single.
Print Assumptions LmapBitwise.lmb_loc_exact_spec.
Print Assumptions LmapBitwise.bool_lat_laws.
Print Assumptions LmapBitwise.bool_incl_refl.
Print Assumptions LmapBitwise.bool_lmb_join_sound_l.
Print Assumptions LmapBitwise.bool_lmb_join_sound_r.
Print Assumptions LmapBitwise.bool_lmb_is_included_sound.
Print Assumptions LmapBitwise.bool_lmb_is_included_refl.
Print Assumptions LmapBitwise.bool_lmb_find_sound.
Print Assumptions LmapBitwise.bool_lmb_add_binding_weak_sound.
Print Assumptions LmapBitwise.bool_lmb_add_binding_exact_sound.
Print Assumptions LmapBitwise.bool_lmb_add_binding_loc_weak_sound.
Print Assumptions LmapBitwise.bool_lmb_add_binding_loc_exact_sound.
Print Assumptions LmapBitwise.bool_lmb_map_sound.

(* LmapBitwiseExt.v (16 theorems) *)
Print Assumptions LmapBitwiseExt.bo_is_single_interval_iff.
Print Assumptions LmapBitwiseExt.bo_single_interval_value_sound.
Print Assumptions LmapBitwiseExt.bo_is_same_value_sound.
Print Assumptions LmapBitwiseExt.bo_is_same_value_default_eq.
Print Assumptions LmapBitwiseExt.bo_is_same_value_create.
Print Assumptions LmapBitwiseExt.bo_add_binding_ival_wf.
Print Assumptions LmapBitwiseExt.bo_add_binding_ival_sound.
Print Assumptions LmapBitwiseExt.bo_add_binding_ival_top_size_sound.
Print Assumptions LmapBitwiseExt.lmb_join_base_step_wf.
Print Assumptions LmapBitwiseExt.lmb_join_base_step_sound.
Print Assumptions LmapBitwiseExt.lmb_join_base_step_canonical_default_not_bottom.
Print Assumptions LmapBitwiseExt.lmb_is_included_base_step_sound.
Print Assumptions LmapBitwiseExt.lmb_add_binding_base_step_sound.
Print Assumptions LmapBitwiseExt.lmb_find_base_step_sound.
Print Assumptions LmapBitwiseExt.lmb_top_bot_join_sound.
Print Assumptions LmapBitwiseExt.lmb_top_bot_is_included_sound.
Print Assumptions LmapBitwiseExt.lmb_top_bot_is_bottom_spec.
Print Assumptions LmapBitwiseExt.lmb_top_bot_is_empty_spec.
Print Assumptions LmapBitwiseExt.lmb_top_bot_add_base_sound.
Print Assumptions LmapBitwiseExt.lmb_top_bot_remove_base_sound.
Print Assumptions LmapBitwiseExt.lmb_top_bot_filter_base_sound.
Print Assumptions LmapBitwiseExt.lmb_top_bot_map_sound.

(* LmapModel.v (67 theorems) *)
Print Assumptions LmapModel.gamma_model_ext.
Print Assumptions LmapModel.m_find_base_wf.
Print Assumptions LmapModel.m_find_base_or_default_wf.
Print Assumptions LmapModel.m_find_base_or_default_sound.
Print Assumptions LmapModel.m_find_base_sound.
Print Assumptions LmapModel.m_bottom_wf.
Print Assumptions LmapModel.m_top_wf.
Print Assumptions LmapModel.m_empty_wf.
Print Assumptions LmapModel.m_bottom_empty.
Print Assumptions LmapModel.m_top_sound.
Print Assumptions LmapModel.m_empty_gamma.
Print Assumptions LmapModel.m_is_reachable_sound.
Print Assumptions LmapModel.m_is_top_spec.
Print Assumptions LmapModel.m_is_empty_spec.
Print Assumptions LmapModel.m_join_wf.
Print Assumptions LmapModel.m_join_sound_l.
Print Assumptions LmapModel.m_join_sound_r.
Print Assumptions LmapModel.m_widen_wf.
Print Assumptions LmapModel.m_widen_sound_l.
Print Assumptions LmapModel.m_widen_sound_r.
Print Assumptions LmapModel.m_is_included_sound.
Print Assumptions LmapModel.m_is_included_refl.
Print Assumptions LmapModel.m_narrow_wf.
Print Assumptions LmapModel.m_narrow_sound.
Print Assumptions LmapModel.m_narrow_bottom_base_dead.
Print Assumptions LmapModel.m_narrow_allocated_dropped.
Print Assumptions LmapModel.m_narrow_static_bottom.
Print Assumptions LmapModel.m_merge_wf.
Print Assumptions LmapModel.m_merge_sound_frame.
Print Assumptions LmapModel.m_merge_sound.
Print Assumptions LmapModel.m_add_base_wf.
Print Assumptions LmapModel.m_add_base_sound.
Print Assumptions LmapModel.m_add_base_value_wf.
Print Assumptions LmapModel.m_add_base_value_sound.
Print Assumptions LmapModel.m_remove_base_wf.
Print Assumptions LmapModel.m_remove_base_sound.
Print Assumptions LmapModel.m_filter_base_wf.
Print Assumptions LmapModel.m_filter_base_sound.
Print Assumptions LmapModel.m_remove_variables_wf.
Print Assumptions LmapModel.m_remove_variables_sound.
Print Assumptions LmapModel.m_replace_base_wf.
Print Assumptions LmapModel.m_replace_base_sound.
Print Assumptions LmapModel.m_find_indeterminate_wf.
Print Assumptions LmapModel.m_find_wf.
Print Assumptions LmapModel.m_find_indeterminate_sound.
Print Assumptions LmapModel.m_find_indeterminate_sound_false.
Print Assumptions LmapModel.m_find_indeterminate_sound_conflated.
Print Assumptions LmapModel.m_find_indeterminate_sound_top_size.
Print Assumptions LmapModel.m_find_sound.
Print Assumptions LmapModel.m_add_indeterminate_binding_wf.
Print Assumptions LmapModel.m_add_binding_wf.
Print Assumptions LmapModel.m_add_indeterminate_binding_bottom.
Print Assumptions LmapModel.m_add_indeterminate_binding_zero_size.
Print Assumptions LmapModel.m_add_indeterminate_binding_sound.
Print Assumptions LmapModel.m_add_indeterminate_binding_sound_top_size.
Print Assumptions LmapModel.m_add_binding_sound.
Print Assumptions LmapModel.m_add_binding_exact_two_bases_keeps_other.
Print Assumptions LmapModel.m_reduce_indeterminate_binding_wf.
Print Assumptions LmapModel.m_reduce_previous_binding_wf.
Print Assumptions LmapModel.m_reduce_indeterminate_binding_sound.
Print Assumptions LmapModel.m_reduce_previous_binding_sound.
Print Assumptions LmapModel.m_reduce_indeterminate_binding_strong.
Print Assumptions LmapModel.m_copy_offsetmap_wf.
Print Assumptions LmapModel.m_copy_offsetmap_sound.
Print Assumptions LmapModel.m_paste_offsetmap_wf.
Print Assumptions LmapModel.m_paste_offsetmap_sound.
Print Assumptions LmapModel.m_memcpy_sound.

(* LmapParam.v (23 theorems) *)
Print Assumptions LmapParam.lm_is_top_spec.
Print Assumptions LmapParam.lm_is_bottom_spec.
Print Assumptions LmapParam.lm_is_reachable_spec.
Print Assumptions LmapParam.lm_is_empty_map_spec.
Print Assumptions LmapParam.lm_join_top_bot_sound.
Print Assumptions LmapParam.lm_is_included_top_bot_sound.
Print Assumptions LmapParam.lm_narrow_top_bot_sound.
Print Assumptions LmapParam.lm_widen_top_bot_sound.
Print Assumptions LmapParam.lm_merge_top_bot_sound.
Print Assumptions LmapParam.lm_find_base_or_default_sound.
Print Assumptions LmapParam.lm_decide_combine_base_sound.
Print Assumptions LmapParam.lm_decide_join_base_sound.
Print Assumptions LmapParam.lm_decide_widen_base_sound.
Print Assumptions LmapParam.lm_decide_is_included_base_sound.
Print Assumptions LmapParam.lm_decide_narrow_base_sound.
Print Assumptions LmapParam.lm_add_base_step_sound.
Print Assumptions LmapParam.lm_find_step_sound.
Print Assumptions LmapParam.lm_copy_offsetmap_step_sound.
Print Assumptions LmapParam.lm_add_binding_step_sound.
Print Assumptions LmapParam.lm_paste_offsetmap_step_sound.
Print Assumptions LmapParam.lm_paste_offsetmap_step_oob_preserves_bottom.
Print Assumptions LmapParam.lm_paste_offsetmap_step_size_nonpos.
Print Assumptions LmapParam.lm_finalize_binding_spec.
Print Assumptions LmapParam.lm_remove_base_step_sound.
Print Assumptions LmapParam.lm_filter_base_step_sound.
Print Assumptions LmapParam.model_lmap_state_join_compat.
Print Assumptions LmapParam.model_lmap_state_merge_compat.

(* ModelApi.v (39 theorems) *)
Print Assumptions ModelApi.api_z_join_sound.
Print Assumptions ModelApi.api_z_is_included_sound.
Print Assumptions ModelApi.api_z_valid_intersects_sound.
Print Assumptions ModelApi.api_ab_of_bytes_sound.
Print Assumptions ModelApi.api_loc_is_valid_sound.
Print Assumptions ModelApi.api_loc_valid_part_sound.
Print Assumptions ModelApi.api_loc_overlaps_sound.
Print Assumptions ModelApi.api_lmb_find_sound.
Print Assumptions ModelApi.api_lmb_join_sound.
Print Assumptions ModelApi.api_lmb_add_binding_exact_sound.
Print Assumptions ModelApi.api_bool_lat_laws.
Print Assumptions ModelApi.api_m_join_sound.
Print Assumptions ModelApi.api_m_is_included_sound.
Print Assumptions ModelApi.api_m_find_sound.
Print Assumptions ModelApi.api_m_add_binding_sound.
Print Assumptions ModelApi.api_m_memcpy_sound.
Print Assumptions ModelApi.api_bs_union_wf.
Print Assumptions ModelApi.api_bs_union_sound.
Print Assumptions ModelApi.api_bs_inter_wf.
Print Assumptions ModelApi.api_bs_inter_sound.
Print Assumptions ModelApi.api_bs_included_sound.
Print Assumptions ModelApi.api_bs_intersects_sound.
Print Assumptions ModelApi.api_valid_itvs_wf.
Print Assumptions ModelApi.api_valid_itvs_sound.
Print Assumptions ModelApi.api_ab_map_ival_wf.
Print Assumptions ModelApi.api_offset_for_validity_wf.
Print Assumptions ModelApi.api_offset_for_validity_covers_surely.
Print Assumptions ModelApi.api_offset_is_in_validity_sound.
Print Assumptions ModelApi.api_is_valid_offset_sound.
Print Assumptions ModelApi.api_bo_is_default_sound.
Print Assumptions ModelApi.api_bo_canon_sound.
Print Assumptions ModelApi.api_lmb_default_bo_wf.
Print Assumptions ModelApi.api_lmb_default_bo_sound.
Print Assumptions ModelApi.api_lmb_find_bo_wf.
Print Assumptions ModelApi.api_lmb_get_bound.
Print Assumptions ModelApi.api_lmb_get_unbound.
Print Assumptions ModelApi.api_lmb_get_cover.
Print Assumptions ModelApi.api_vou_make_initialized_spec.
Print Assumptions ModelApi.api_vou_make_initialized_wf.
Print Assumptions ModelApi.api_loc_is_valid_ext_sound.
Print Assumptions ModelApi.api_loc_enumerate_bits_ext_sound.
Print Assumptions ModelApi.api_lm_paste_offsetmap_step_oob_bottom.
Print Assumptions ModelApi.api_bo_add_binding_ival_sound.
Print Assumptions ModelApi.api_lmb_join_base_step_sound.
Print Assumptions ModelApi.api_z_link_under.
Print Assumptions ModelApi.api_loc_valid_part_ext_sound.
Print Assumptions ModelApi.api_loc_cardinal_zero_or_one_ext_sound.
Print Assumptions ModelApi.api_loc_valid_cardinal_zero_or_one_ext_sound.
Print Assumptions ModelApi.api_loc_filter_base_ext_sound.
Print Assumptions ModelApi.api_loc_overlaps_ext_sound.
Print Assumptions ModelApi.api_loc_enumerate_bits_under_ext_sound.
Print Assumptions ModelApi.api_loc_enumerate_valid_bits_ext_sound.
Print Assumptions ModelApi.api_loc_enumerate_valid_bits_under_ext_sound.
Print Assumptions ModelApi.api_bo_create_get.
Print Assumptions ModelApi.api_bo_map_get.
Print Assumptions ModelApi.api_bo_find_itv_sound.
Print Assumptions ModelApi.api_bo_find_iset_sound.
Print Assumptions ModelApi.api_bo_add_iset_sound.
Print Assumptions ModelApi.api_bo_join_sound.
Print Assumptions ModelApi.api_bo_is_included_sound.
Print Assumptions ModelApi.api_bo_is_single_interval_iff.
Print Assumptions ModelApi.api_bo_single_interval_value_sound.
Print Assumptions ModelApi.api_bo_is_same_value_sound.
Print Assumptions ModelApi.api_lmb_loc_exact_spec.
Print Assumptions ModelApi.api_lmb_is_included_base_step_sound.
Print Assumptions ModelApi.api_lmb_add_binding_base_step_sound.
Print Assumptions ModelApi.api_lmb_find_base_step_sound.
Print Assumptions ModelApi.api_lmb_top_bot_is_bottom_spec.
Print Assumptions ModelApi.api_lmb_top_bot_is_empty_spec.
Print Assumptions ModelApi.api_lmb_top_bot_join_sound.
Print Assumptions ModelApi.api_lmb_top_bot_is_included_sound.
Print Assumptions ModelApi.api_lmb_top_bot_add_base_sound.
Print Assumptions ModelApi.api_lmb_top_bot_remove_base_sound.
Print Assumptions ModelApi.api_lmb_top_bot_filter_base_sound.
Print Assumptions ModelApi.api_lmb_top_bot_map_sound.
Print Assumptions ModelApi.api_lm_is_top_spec.
Print Assumptions ModelApi.api_lm_is_reachable_spec.
Print Assumptions ModelApi.api_lm_is_empty_map_spec.
Print Assumptions ModelApi.api_lm_join_top_bot_sound.
Print Assumptions ModelApi.api_lm_is_included_top_bot_sound.
Print Assumptions ModelApi.api_lm_narrow_top_bot_sound.
Print Assumptions ModelApi.api_lm_widen_top_bot_sound.
Print Assumptions ModelApi.api_lm_merge_top_bot_sound.
Print Assumptions ModelApi.api_lm_find_base_or_default_sound.
Print Assumptions ModelApi.api_lm_decide_join_base_sound.
Print Assumptions ModelApi.api_lm_decide_is_included_base_sound.
Print Assumptions ModelApi.api_lm_decide_narrow_base_sound.
Print Assumptions ModelApi.api_lm_decide_widen_base_sound.
Print Assumptions ModelApi.api_lm_add_base_step_sound.
Print Assumptions ModelApi.api_lm_remove_base_step_sound.
Print Assumptions ModelApi.api_lm_filter_base_step_sound.
Print Assumptions ModelApi.api_lm_find_step_sound.
Print Assumptions ModelApi.api_lm_copy_offsetmap_step_sound.
Print Assumptions ModelApi.api_lm_add_binding_step_sound.
Print Assumptions ModelApi.api_lm_paste_offsetmap_step_sound.
Print Assumptions ModelApi.api_lm_paste_offsetmap_step_size_nonpos.
Print Assumptions ModelApi.api_lm_finalize_binding_spec.

(* ModelCompCertBridge.v (28 theorems against upstream CompCert 3.18; the 7
   Mem.load corollaries compcert_load_*_m_find_sound may depend solely on the
   4 standard Stdlib.Reals axioms pulled in by Memdata.decode_val's float
   branches, all 21 others MUST be closed) *)
Print Assumptions ModelCompCertBridge.compcert_alloc_m_add_base_sound.
Print Assumptions ModelCompCertBridge.compcert_alloc_m_add_base_wf.
Print Assumptions ModelCompCertBridge.compcert_alloc_match_env.
Print Assumptions ModelCompCertBridge.compcert_free_m_remove_base_sound.
Print Assumptions ModelCompCertBridge.compcert_storebytes_m_add_binding_endian_sound.
Print Assumptions ModelCompCertBridge.compcert_store_m_add_binding_sound.
Print Assumptions ModelCompCertBridge.compcert_store_int64_m_add_binding_sound.
Print Assumptions ModelCompCertBridge.compcert_store_single_base_sound.
Print Assumptions ModelCompCertBridge.compcert_store_two_bases_other_unchanged.
Print Assumptions ModelCompCertBridge.compcert_loadbytes_m_find_endian_sound.
Print Assumptions ModelCompCertBridge.compcert_loadbytes_undef_flag_sound.
Print Assumptions ModelCompCertBridge.compcert_loadbytes_fragment_flag_sound.
Print Assumptions ModelCompCertBridge.compcert_load_int32_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_load_int64_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_load_int8unsigned_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_load_int8signed_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_load_int16unsigned_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_load_int16signed_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_load_bool_m_find_sound.
Print Assumptions ModelCompCertBridge.compcert_memcpy_m_copy_paste_endian_sound.
Print Assumptions ModelCompCertBridge.compcert_memcpy_intra_block_sound.
Print Assumptions ModelCompCertBridge.compcert_range_perm_possibly_valid.
Print Assumptions ModelCompCertBridge.compcert_valid_access_possibly_valid.
Print Assumptions ModelCompCertBridge.compcert_range_perm_loc_valid_part.
Print Assumptions ModelCompCertBridge.compcert_loc_is_valid_range_perm.
Print Assumptions ModelCompCertBridge.compcert_loc_is_valid_valid_access.
Print Assumptions ModelCompCertBridge.compcert_byte_overlap_loc_overlaps.
Print Assumptions ModelCompCertBridge.compcert_shared_byte_z_valid_intersects.
Print Assumptions ModelCompCertBridge.compcert_range_perm_loc_valid_part_ext.
Print Assumptions ModelCompCertBridge.compcert_loc_is_valid_ext_range_perm.
Print Assumptions ModelCompCertBridge.compcert_loc_is_valid_ext_valid_access.
Print Assumptions ModelCompCertBridge.compcert_byte_overlap_loc_overlaps_ext.
Print Assumptions ModelCompCertBridge.compcert_range_perm_loc_enumerate_valid_bits_ext.
Print Assumptions ModelCompCertBridge.compcert_storebytes_bo_add_binding_ival_sound.
Print Assumptions ModelCompCertBridge.compcert_lmap_param_join_sound.

(* NegativeWitnesses.v (31 theorems: refutations of Frama-C 34.0~beta defects
   and the matching fixed-specification theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_memory_zone_of_bases_extra_bit.
Print Assumptions NegativeWitnesses.fixed_memory_zone_of_bases_extra_bit_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_memory_zone_of_bases_extra_bit_witness.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_add_binding_exact_multibase.
Print Assumptions NegativeWitnesses.fixed_lmap_add_binding_exact_multibase_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_lmap_add_binding_exact_multibase_witness.
Print Assumptions NegativeWitnesses.refute_buggy_locations_overlaps_partial_prefix.
Print Assumptions NegativeWitnesses.fixed_locations_overlaps_partial_prefix_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_locations_overlaps_partial_prefix_witness.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_bitwise_bottom_top_zone_find.
Print Assumptions NegativeWitnesses.fixed_lmap_bitwise_bottom_top_zone_find_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_bitwise_bottom_top_zone_add.
Print Assumptions NegativeWitnesses.fixed_lmap_bitwise_bottom_top_zone_add_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_paste_all_invalid_unchanged.
Print Assumptions NegativeWitnesses.fixed_lmap_paste_all_invalid_unchanged_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_lmap_paste_all_invalid_unchanged_agrees_with_add_binding.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_merge_into_top.
Print Assumptions NegativeWitnesses.fixed_lmap_merge_into_top_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_lmap_merge_into_top_witness.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_paste_size0_garbled_dst.
Print Assumptions NegativeWitnesses.fixed_lmap_paste_size0_garbled_dst_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_bitwise_is_included_fast_path.
Print Assumptions NegativeWitnesses.fixed_lmap_bitwise_is_included_fast_path_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_lmap_bitwise_is_included_fast_path_witness.
Print Assumptions NegativeWitnesses.fixed_lmap_bitwise_add_binding_loc_exact_imprecise_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_bitwise_add_binding_loc_exact_imprecise.
Print Assumptions NegativeWitnesses.refute_buggy_base_offset_for_validity_bitfield_false.
Print Assumptions NegativeWitnesses.fixed_base_offset_for_validity_bitfield_false_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_base_offset_for_validity_bitfield_false_witness.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_write_empty_base.
Print Assumptions NegativeWitnesses.fixed_lmap_write_empty_base_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_lmap_paste_offsetmap_oob_non_bottom.
Print Assumptions NegativeWitnesses.fixed_lmap_paste_offsetmap_oob_non_bottom_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_lmap_paste_offsetmap_oob_bottom.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
(** (identical to offsetmap-verified/rocq/Extract.v)                          *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim.

Extract Inductive positive => "Zarith_shim.z"
  [ "Zarith_shim.z_2p1"
    "Zarith_shim.z_2p"
    "Zarith_shim.z_one" ]
  "Zarith_shim.z_pos_case".

Extract Inductive Z => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" "Zarith_shim.z_opp" ]
  "Zarith_shim.z_case".

Extract Inductive N => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" ]
  "Zarith_shim.z_n_case".

Extract Inductive nat => "int"
  [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n = 0 then fO () else fS (n - 1))".

Extract Inductive comparison => "int"
  [ "0" "(-1)" "1" ]
  "(fun fEq fLt fGt c -> if c = 0 then fEq () else if c < 0 then fLt () else fGt ())".

Extract Inlined Constant Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Z.abs => "Zarith_shim.z_abs".
Extract Inlined Constant Z.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Z.pred => "Zarith_shim.z_pred".
Extract Inlined Constant Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Z.geb => "Zarith_shim.z_geb".
Extract Inlined Constant Z.gtb => "Zarith_shim.z_gtb".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo => "Zarith_shim.z_fmod".
Extract Inlined Constant Z.quot => "Zarith_shim.z_quot".
Extract Inlined Constant Z.rem => "Zarith_shim.z_rem".
Extract Inlined Constant Z.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant Z.lcm => "Zarith_shim.z_lcm".
Extract Inlined Constant Z.pow => "Zarith_shim.z_pow".
Extract Inlined Constant Z.land => "Zarith_shim.z_land".
Extract Inlined Constant Z.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Z.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Z.lnot => "Zarith_shim.z_lnot".
Extract Inlined Constant Z.log2 => "Zarith_shim.z_log2".
Extract Inlined Constant Z.shiftr => "Zarith_shim.z_shiftr".
Extract Inlined Constant Z.shiftl => "Zarith_shim.z_shiftl".

(* Prune unreachable Stdlib Z/Pos/N internal helpers pulled in by Rocq's
   dependency collector before custom-constant inlining. *)
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2_up => "(fun a -> Zarith_shim.z_shiftr (Zarith_shim.z_succ a) Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Nsucc_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Ndouble => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".

(** Frama-C-facing extraction: ONLY the 57 operations called by the verified
    Frama-C fork (base.ml, cvalue.ml, locations.ml, offsetmap.ml, lmap.ml,
    lmap_bitwise.ml). The full 167-operation differential harness surface is
    extracted by ExtractDiff.v into model_diff_rocq.ml under identical
    directives. *)
Extraction "model_core_rocq.ml"
  (* Base validity (1 op: base.ml) *)
  ModelApi.api_offset_for_validity
  (* Cvalue default offsetmap (1 op: cvalue.ml) *)
  ModelTypes.default_offsetmap
  (* Offsetmap.Make_bitwise core ops (7 ops: offsetmap.ml, lmap_bitwise.ml) *)
  ModelApi.api_bo_create
  ModelApi.api_bo_map
  ModelApi.api_bo_find_itv
  ModelApi.api_bo_find_iset
  ModelApi.api_bo_add_iset
  ModelApi.api_bo_join
  ModelApi.api_bo_is_included
  (* Lmap_bitwise location exactness (1 op: lmap_bitwise.ml) *)
  ModelApi.api_lmb_loc_exact
  (* Wave 2 LocationsExt (10 ops: locations.ml) *)
  ModelApi.api_loc_is_valid_ext
  ModelApi.api_loc_valid_part_ext
  ModelApi.api_loc_cardinal_zero_or_one_ext
  ModelApi.api_loc_valid_cardinal_zero_or_one_ext
  ModelApi.api_loc_filter_base_ext
  ModelApi.api_loc_overlaps_ext
  ModelApi.api_loc_enumerate_bits_ext
  ModelApi.api_loc_enumerate_bits_under_ext
  ModelApi.api_loc_enumerate_valid_bits_ext
  ModelApi.api_loc_enumerate_valid_bits_under_ext
  (* Wave 2 Parametric Lmap.Make_LOffset (21 ops: lmap.ml) *)
  ModelApi.api_lm_is_top
  ModelApi.api_lm_is_reachable
  ModelApi.api_lm_is_empty_map
  ModelApi.api_lm_join_top_bot
  ModelApi.api_lm_is_included_top_bot
  ModelApi.api_lm_narrow_top_bot
  ModelApi.api_lm_widen_top_bot
  ModelApi.api_lm_merge_top_bot
  ModelApi.api_lm_find_base_or_default
  ModelApi.api_lm_decide_join_base
  ModelApi.api_lm_decide_is_included_base
  ModelApi.api_lm_decide_narrow_base
  ModelApi.api_lm_decide_widen_base
  ModelApi.api_lm_add_base_step
  ModelApi.api_lm_remove_base_step
  ModelApi.api_lm_filter_base_step
  ModelApi.api_lm_find_step
  ModelApi.api_lm_copy_offsetmap_step
  ModelApi.api_lm_add_binding_step
  ModelApi.api_lm_paste_offsetmap_step
  ModelApi.api_lm_finalize_binding
  (* Wave 2 Lmap_bitwise & Offsetmap.Make_bitwise (16 ops: offsetmap.ml, lmap_bitwise.ml) *)
  ModelApi.api_bo_add_binding_ival
  ModelApi.api_bo_is_single_interval
  ModelApi.api_bo_single_interval_value
  ModelApi.api_bo_is_same_value
  ModelApi.api_lmb_join_base_step
  ModelApi.api_lmb_is_included_base_step
  ModelApi.api_lmb_add_binding_base_step
  ModelApi.api_lmb_find_base_step
  ModelApi.api_lmb_top_bot_is_bottom
  ModelApi.api_lmb_top_bot_is_empty
  ModelApi.api_lmb_top_bot_join
  ModelApi.api_lmb_top_bot_is_included
  ModelApi.api_lmb_top_bot_add_base
  ModelApi.api_lmb_top_bot_remove_base
  ModelApi.api_lmb_top_bot_filter_base
  ModelApi.api_lmb_top_bot_map.
