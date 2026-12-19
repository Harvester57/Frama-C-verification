From Stdlib Require Import ZArith Bool List.
From HptmapVerified Require Export
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice HptSet NegativeWitnesses.
Open Scope Z_scope.

(** * Public API Surface for [Hptmap_core] Extraction

    Re-exports every verified Patricia map ([pt_*]), hash-consing hook
    ([*_hc]), set specialization ([ps_*]), prefix utility, and negative-witness
    upstream reference model for clean OCaml extraction. *)

Definition api_encode_key := encode_key.
Definition api_decode_key := decode_key.

(* Core map operations *)
Definition api_pt_empty := @pt_empty.
Definition api_pt_is_empty := @pt_is_empty.
Definition api_pt_singleton := @pt_singleton.
Definition api_pt_singleton_hc := @pt_singleton_hc.
Definition api_pt_is_singleton := @pt_is_singleton.
Definition api_pt_find := @pt_find.
Definition api_pt_mem := @pt_mem.
Definition api_pt_add := @pt_add.
Definition api_pt_add_hc := @pt_add_hc.
Definition api_pt_remove := @pt_remove.
Definition api_pt_remove_hc := @pt_remove_hc.
Definition api_pt_replace := @pt_replace.
Definition api_pt_replace_hc := @pt_replace_hc.
Definition api_pt_min_binding := @pt_min_binding.
Definition api_pt_max_binding := @pt_max_binding.
Definition api_pt_filter := @pt_filter.
Definition api_pt_filter_hc := @pt_filter_hc.
Definition api_pt_filter_map := @pt_filter_map.
Definition api_pt_filter_map_hc := @pt_filter_map_hc.
Definition api_pt_map := @pt_map.
Definition api_pt_map_hc := @pt_map_hc.
Definition api_pt_mapi := @pt_mapi.
Definition api_pt_mapi_hc := @pt_mapi_hc.
Definition api_pt_fold := @pt_fold.
Definition api_pt_fold_rev := @pt_fold_rev.
Definition api_pt_cardinal := @pt_cardinal.
Definition api_pt_to_list := @pt_to_list.
Definition api_pt_of_list := @pt_of_list.
Definition api_pt_of_list_hc := @pt_of_list_hc.

(* Binary, shape, lattice, and predicate combinators *)
Definition api_pt_generic_merge := @pt_generic_merge.
Definition api_pt_generic_merge_hc := @pt_generic_merge_hc.
Definition api_pt_merge := @pt_merge.
Definition api_pt_merge_hc := @pt_merge_hc.
Definition api_pt_join := @pt_join.
Definition api_pt_join_hc := @pt_join_hc.
Definition api_pt_generic_join := @pt_generic_join.
Definition api_pt_generic_join_hc := @pt_generic_join_hc.
Definition api_pt_inter := @pt_inter.
Definition api_pt_inter_hc := @pt_inter_hc.
Definition api_pt_diff := @pt_diff.
Definition api_pt_diff_hc := @pt_diff_hc.
Definition api_pt_inter_with_shape := @pt_inter_with_shape.
Definition api_pt_inter_with_shape_hc := @pt_inter_with_shape_hc.
Definition api_pt_diff_with_shape := @pt_diff_with_shape.
Definition api_pt_diff_with_shape_hc := @pt_diff_with_shape_hc.
Definition api_pt_partition_with_shape := @pt_partition_with_shape.
Definition api_pt_partition_with_shape_hc := @pt_partition_with_shape_hc.
Definition api_pt_widen := @pt_widen.
Definition api_pt_widen_hc := @pt_widen_hc.
Definition api_pt_replace_key := @pt_replace_key.
Definition api_pt_replace_key_hc := @pt_replace_key_hc.
Definition api_pt_binary_predicate := @pt_binary_predicate.
Definition api_pt_is_included := @pt_is_included.
Definition api_pt_equal := @pt_equal.
Definition api_pt_compare := @pt_compare.
Definition api_pt_intersects := @pt_intersects.
Definition api_pt_comp_prefixes := @pt_comp_prefixes.
Definition api_pt_prefix_match := pt_prefix_match.
Definition api_pt_may_hold := @pt_may_hold.
Definition api_pt_find_prefix := @pt_find_prefix.
Definition api_pt_prefix_to_list := @pt_prefix_to_list.

(* Set specialization (Hptset) *)
Definition api_ps_empty := ps_empty.
Definition api_ps_is_empty := ps_is_empty.
Definition api_ps_singleton := ps_singleton.
Definition api_ps_singleton_hc := ps_singleton_hc.
Definition api_ps_is_singleton := ps_is_singleton.
Definition api_ps_mem := ps_mem.
Definition api_ps_add := ps_add.
Definition api_ps_add_hc := ps_add_hc.
Definition api_ps_remove := ps_remove.
Definition api_ps_remove_hc := ps_remove_hc.
Definition api_ps_union := ps_union.
Definition api_ps_union_hc := ps_union_hc.
Definition api_ps_inter := ps_inter.
Definition api_ps_inter_hc := ps_inter_hc.
Definition api_ps_diff := ps_diff.
Definition api_ps_diff_hc := ps_diff_hc.
Definition api_ps_subset := ps_subset.
Definition api_ps_intersects := ps_intersects.
Definition api_ps_equal := ps_equal.
Definition api_ps_compare := ps_compare.
Definition api_ps_cardinal := ps_cardinal.
Definition api_ps_min_elt := ps_min_elt.
Definition api_ps_max_elt := ps_max_elt.
Definition api_ps_filter := ps_filter.
Definition api_ps_filter_hc := ps_filter_hc.
Definition api_ps_fold := @ps_fold.
Definition api_ps_fold_rev := @ps_fold_rev.
Definition api_ps_elements := ps_elements.
Definition api_ps_of_list := ps_of_list.
Definition api_ps_of_list_hc := ps_of_list_hc.

(* Upstream buggy models for NegativeWitnesses differential cross-check *)
Definition api_pt_replace_buggy := @pt_replace_buggy.
Definition api_pt_replace_key_buggy := pt_replace_key_buggy.
Definition api_pt_initial_values_buggy := @pt_initial_values_buggy.
Definition api_pt_pretty_prefix_match_buggy := pt_pretty_prefix_match_buggy.
