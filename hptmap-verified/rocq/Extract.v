From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From HptmapVerified Require
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice HptSet
  NegativeWitnesses HptmapApi.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem across all HptmapVerified modules. *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions HptTree.wf_ne_canonical.
Print Assumptions HptTree.wf_ptree_canonical.
Print Assumptions HptTree.wf_pt_add_hc.
Print Assumptions HptTree.wf_pt_add.
Print Assumptions HptTree.pt_find_add_hc.
Print Assumptions HptTree.pt_find_add.
Print Assumptions HptTree.wf_pt_remove_hc.
Print Assumptions HptTree.wf_pt_remove.
Print Assumptions HptTree.pt_find_remove_hc.
Print Assumptions HptTree.pt_find_remove.
Print Assumptions HptTree.wf_pt_replace_hc.
Print Assumptions HptTree.wf_pt_replace.
Print Assumptions HptTree.pt_find_replace_hc.
Print Assumptions HptTree.pt_find_replace.
Print Assumptions HptTreeOps.wf_pt_filter_map.
Print Assumptions HptTreeOps.pt_find_filter_map.
Print Assumptions HptTreeOps.wf_pt_filter.
Print Assumptions HptTreeOps.pt_find_filter.
Print Assumptions HptTreeOps.wf_pt_mapi_hc.
Print Assumptions HptTreeOps.wf_pt_mapi.
Print Assumptions HptTreeOps.wf_pt_map.
Print Assumptions HptTreeOps.pt_find_mapi_hc.
Print Assumptions HptTreeOps.pt_find_mapi.
Print Assumptions HptTreeOps.pt_find_map.
Print Assumptions HptTreeOps.pt_find_empty.
Print Assumptions HptTreeOps.pt_find_singleton.
Print Assumptions HptTreeOps.wf_pt_empty.
Print Assumptions HptTreeOps.wf_pt_singleton.
Print Assumptions HptTreeOps.pt_mem_iff.
Print Assumptions HptTreeOps.pt_is_empty_iff.
Print Assumptions HptTreeOps.pt_is_singleton_iff.
Print Assumptions HptTreeOps.pt_cardinal_length.
Print Assumptions HptTreeOps.pt_fold_to_list.
Print Assumptions HptTreeOps.pt_to_list_In_iff.
Print Assumptions HptTreeOps.pt_to_list_sorted.
Print Assumptions HptTreeOps.pt_min_binding_spec.
Print Assumptions HptTreeOps.pt_max_binding_spec.
Print Assumptions HptTreeOps.wf_pt_of_list_hc.
Print Assumptions HptTreeOps.wf_pt_of_list.
Print Assumptions HptTreeOps.pt_find_of_list_hc.
Print Assumptions HptTreeOps.pt_find_of_list.
Print Assumptions HptCombine.pt_generic_merge_hc_spec.
Print Assumptions HptCombine.pt_merge_hc_spec.
Print Assumptions HptCombine.pt_join_hc_spec.
Print Assumptions HptCombine.wf_pt_join.
Print Assumptions HptCombine.pt_find_join.
Print Assumptions HptCombine.pt_inter_hc_spec.
Print Assumptions HptCombine.wf_pt_inter.
Print Assumptions HptCombine.pt_find_inter.
Print Assumptions HptCombine.pt_diff_hc_spec.
Print Assumptions HptCombine.wf_pt_diff.
Print Assumptions HptCombine.pt_find_diff.
Print Assumptions HptCombine.pt_inter_with_shape_spec.
Print Assumptions HptCombine.pt_diff_with_shape_spec.
Print Assumptions HptPredicates.pt_widen_hc_spec.
Print Assumptions HptPredicates.wf_pt_replace_key_hc.
Print Assumptions HptPredicates.wf_pt_replace_key.
Print Assumptions HptPredicates.pt_binary_predicate_spec.
Print Assumptions HptPredicates.pt_is_included_iff.
Print Assumptions HptPredicates.pt_equal_iff.
Print Assumptions HptPredicates.pt_intersects_iff.
Print Assumptions HptLattice.pt_is_included_refl.
Print Assumptions HptLattice.pt_is_included_antisym.
Print Assumptions HptLattice.pt_is_included_trans.
Print Assumptions HptLattice.pt_is_included_empty.
Print Assumptions HptLattice.pt_join_comm.
Print Assumptions HptLattice.pt_join_assoc.
Print Assumptions HptLattice.pt_join_idem.
Print Assumptions HptLattice.pt_join_empty_l.
Print Assumptions HptLattice.pt_join_empty_r.
Print Assumptions HptLattice.pt_join_upper_l.
Print Assumptions HptLattice.pt_join_upper_r.
Print Assumptions HptLattice.pt_join_lub.
Print Assumptions HptLattice.pt_inter_comm.
Print Assumptions HptLattice.pt_inter_assoc.
Print Assumptions HptLattice.pt_inter_idem.
Print Assumptions HptLattice.pt_inter_lower_l.
Print Assumptions HptLattice.pt_inter_lower_r.
Print Assumptions HptLattice.pt_inter_glb.
Print Assumptions HptLattice.pt_widen_upper_l.
Print Assumptions HptLattice.pt_widen_upper_r.
Print Assumptions HptLattice.pt_diff_self_empty.
Print Assumptions HptLattice.pt_diff_disjoint.
Print Assumptions HptLattice.pt_diff_included.
Print Assumptions HptLattice.pt_compare_eq_iff.
Print Assumptions HptLattice.pt_compare_antisym.
Print Assumptions HptLattice.pt_compare_trans.
Print Assumptions HptSet.wf_pset_canonical.
Print Assumptions HptSet.wf_ps_empty.
Print Assumptions HptSet.wf_ps_singleton.
Print Assumptions HptSet.wf_ps_add.
Print Assumptions HptSet.wf_ps_remove.
Print Assumptions HptSet.wf_ps_filter.
Print Assumptions HptSet.wf_ps_of_list.
Print Assumptions HptSet.ps_mem_empty.
Print Assumptions HptSet.ps_mem_singleton.
Print Assumptions HptSet.ps_mem_add.
Print Assumptions HptSet.ps_mem_remove.
Print Assumptions HptSet.ps_mem_filter.
Print Assumptions HptSet.wf_ps_union.
Print Assumptions HptSet.ps_mem_union.
Print Assumptions HptSet.wf_ps_inter.
Print Assumptions HptSet.ps_mem_inter.
Print Assumptions HptSet.wf_ps_diff.
Print Assumptions HptSet.ps_mem_diff.
Print Assumptions HptSet.ps_subset_iff.
Print Assumptions HptSet.ps_intersects_iff.
Print Assumptions HptSet.ps_equal_iff.
Print Assumptions HptSet.ps_elements_In_iff.
Print Assumptions HptSet.ps_union_comm.
Print Assumptions HptSet.ps_union_assoc.
Print Assumptions HptSet.ps_union_idem.
Print Assumptions HptSet.ps_inter_comm.
Print Assumptions HptSet.ps_inter_assoc.
Print Assumptions HptSet.ps_inter_idem.
Print Assumptions HptSet.ps_subset_refl.
Print Assumptions HptSet.ps_subset_antisym.
Print Assumptions HptSet.ps_subset_trans.
Print Assumptions NegativeWitnesses.refute_buggy_hptmap_replace.
Print Assumptions NegativeWitnesses.fixed_hptmap_replace_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_hptmap_replace_values.
Print Assumptions NegativeWitnesses.refute_buggy_hptmap_replace_key.
Print Assumptions NegativeWitnesses.fixed_hptmap_replace_key_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_hptmap_replace_key_values.
Print Assumptions NegativeWitnesses.refute_buggy_hptmap_initial_values.
Print Assumptions NegativeWitnesses.fixed_hptmap_of_list_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_hptmap_initial_values_values.
Print Assumptions NegativeWitnesses.refute_buggy_hptmap_pretty_prefix.
Print Assumptions NegativeWitnesses.fixed_hptmap_prefix_match_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_hptmap_pretty_prefix_values.
(* AUDIT_END *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Int32 Int64.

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
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo => "Zarith_shim.z_fmod".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quot => "Zarith_shim.z_quot".
Extract Inlined Constant Z.rem => "Zarith_shim.z_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant Z.lcm => "Zarith_shim.z_lcm".
Extract Inlined Constant Z.pow => "Zarith_shim.z_pow".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.land => "Zarith_shim.z_land".
Extract Inlined Constant Z.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Z.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Z.lnot => "Zarith_shim.z_lnot".
Extract Inlined Constant Z.log2 => "Zarith_shim.z_log2".
Extract Inlined Constant Z.shiftr => "Zarith_shim.z_shiftr".
Extract Inlined Constant Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".

Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".

Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2_up => "(fun a -> Zarith_shim.z_shiftr (Zarith_shim.z_succ a) Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Nsucc_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.Ndouble => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.lxor => "Zarith_shim.z_lxor".

Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.land => "Zarith_shim.z_land".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.NatDef.N.pos_div_eucl => "Zarith_shim.z_fdiv_rem".

Extract Inlined Constant Corelib.BinNums.IntDef.Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.opp => "Zarith_shim.z_opp".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.mul => "Zarith_shim.z_mul".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.max => "Zarith_shim.z_max".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.min => "Zarith_shim.z_min".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(* HPTMAP_CORE: verified Patricia map & set operations + negative-witness models. *)
Extraction "hptmap_core_rocq.ml"
  HptKeyBits.encode_key
  HptKeyBits.decode_key
  HptTree.pt_empty
  HptTree.pt_is_empty
  HptTree.pt_singleton
  HptTree.pt_singleton_hc
  HptTree.pt_is_singleton
  HptTree.pt_find
  HptTree.pt_mem
  HptTree.pt_add
  HptTree.pt_add_hc
  HptTree.pt_remove
  HptTree.pt_remove_hc
  HptTree.pt_replace
  HptTree.pt_replace_hc
  HptTreeOps.pt_min_binding
  HptTreeOps.pt_max_binding
  HptTreeOps.pt_filter
  HptTreeOps.pt_filter_hc
  HptTreeOps.pt_filter_map
  HptTreeOps.pt_filter_map_hc
  HptTreeOps.pt_map
  HptTreeOps.pt_map_hc
  HptTreeOps.pt_mapi
  HptTreeOps.pt_mapi_hc
  HptTreeOps.pt_fold
  HptTreeOps.pt_fold_rev
  HptTreeOps.pt_cardinal
  HptTreeOps.pt_to_list
  HptTreeOps.pt_of_list
  HptTreeOps.pt_of_list_hc
  HptCombine.pt_generic_merge
  HptCombine.pt_generic_merge_hc
  HptCombine.pt_merge
  HptCombine.pt_merge_hc
  HptCombine.pt_join
  HptCombine.pt_join_hc
  HptCombine.pt_generic_join
  HptCombine.pt_generic_join_hc
  HptCombine.pt_inter
  HptCombine.pt_inter_hc
  HptCombine.pt_diff
  HptCombine.pt_diff_hc
  HptCombine.pt_inter_with_shape
  HptCombine.pt_inter_with_shape_hc
  HptCombine.pt_diff_with_shape
  HptCombine.pt_diff_with_shape_hc
  HptCombine.pt_partition_with_shape
  HptCombine.pt_partition_with_shape_hc
  HptPredicates.pt_widen
  HptPredicates.pt_widen_hc
  HptPredicates.pt_replace_key
  HptPredicates.pt_replace_key_hc
  HptPredicates.pt_binary_predicate
  HptPredicates.pt_is_included
  HptPredicates.pt_equal
  HptPredicates.pt_compare
  HptPredicates.pt_intersects
  HptSet.ps_empty
  HptSet.ps_is_empty
  HptSet.ps_singleton
  HptSet.ps_singleton_hc
  HptSet.ps_is_singleton
  HptSet.ps_mem
  HptSet.ps_add
  HptSet.ps_add_hc
  HptSet.ps_remove
  HptSet.ps_remove_hc
  HptSet.ps_union
  HptSet.ps_union_hc
  HptSet.ps_inter
  HptSet.ps_inter_hc
  HptSet.ps_diff
  HptSet.ps_diff_hc
  HptSet.ps_subset
  HptSet.ps_intersects
  HptSet.ps_equal
  HptSet.ps_compare
  HptSet.ps_cardinal
  HptSet.ps_min_elt
  HptSet.ps_max_elt
  HptSet.ps_filter
  HptSet.ps_filter_hc
  HptSet.ps_fold
  HptSet.ps_fold_rev
  HptSet.ps_elements
  HptSet.ps_of_list
  HptSet.ps_of_list_hc
  NegativeWitnesses.pt_comp_prefixes
  NegativeWitnesses.pt_prefix_match
  NegativeWitnesses.pt_replace_buggy
  NegativeWitnesses.pt_replace_key_buggy
  NegativeWitnesses.pt_initial_values_buggy
  NegativeWitnesses.pt_pretty_prefix_match_buggy.
