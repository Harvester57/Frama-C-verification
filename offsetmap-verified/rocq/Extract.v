From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit VOrUninitFlags IntIntervalsExt
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice OffsetmapApi
  OffsetmapParam OffsetmapParamOps OffsetmapParamInst
  NegativeWitnesses OffsetmapCompCertBridge.

(** Axiom audit: all 155 core + negative-witness theorems and all 19 discrete
    CompCert Mem.alloc/store/loadbytes/storebytes/Undef/Fragment theorems MUST
    print "Closed under the global context" (0 axioms). The 7 Mem.load
    corollaries may depend solely on the 4 standard Stdlib.Reals axioms pulled
    in by upstream CompCert 3.18 Memdata.decode_val's float branches. *)

(* IntIntervals.v (23 theorems) *)
Print Assumptions IntIntervals.itv_bottom_wf.
Print Assumptions IntIntervals.itv_top_wf.
Print Assumptions IntIntervals.itv_is_top_iff.
Print Assumptions IntIntervals.itv_is_bottom_iff.
Print Assumptions IntIntervals.itv_mem_iff.
Print Assumptions IntIntervals.itv_inject_bounds_wf.
Print Assumptions IntIntervals.itv_inject_bounds_iff.
Print Assumptions IntIntervals.itv_inject_list_wf.
Print Assumptions IntIntervals.itv_inject_list_iff.
Print Assumptions IntIntervals.itv_is_included_iff.
Print Assumptions IntIntervals.itv_intersects_iff.
Print Assumptions IntIntervals.itv_join_wf.
Print Assumptions IntIntervals.itv_join_iff.
Print Assumptions IntIntervals.itv_narrow_wf.
Print Assumptions IntIntervals.itv_narrow_iff.
Print Assumptions IntIntervals.itv_diff_wf.
Print Assumptions IntIntervals.itv_diff_sound.
Print Assumptions IntIntervals.itv_diff_finite_iff.
Print Assumptions IntIntervals.itv_project_singleton_spec.
Print Assumptions IntIntervals.itv_from_ival_size_wf.
Print Assumptions IntIntervals.itv_from_ival_size_under_wf.
Print Assumptions IntIntervals.itv_from_ival_size_sound.
Print Assumptions IntIntervals.itv_from_ival_size_under_sound.

(* TrOffset.v (9 theorems) *)
Print Assumptions TrOffset.size_from_validity_nonneg.
Print Assumptions TrOffset.size_from_validity_bounds.
Print Assumptions TrOffset.trim_by_validity_invalid.
Print Assumptions TrOffset.trim_by_validity_empty.
Print Assumptions TrOffset.trim_by_validity_bot.
Print Assumptions TrOffset.trim_by_validity_wf.
Print Assumptions TrOffset.trim_by_validity_sound.
Print Assumptions TrOffset.trim_by_validity_bounds_preserved.
Print Assumptions TrOffset.trim_by_validity_non_overlap_complete.

(* VOrUninit.v (48 theorems) *)
Print Assumptions VOrUninit.vou_bottom_wf.
Print Assumptions VOrUninit.vou_uninitialized_wf.
Print Assumptions VOrUninit.vou_zero_wf.
Print Assumptions VOrUninit.vou_top_wf.
Print Assumptions VOrUninit.vou_singleton_wf.
Print Assumptions VOrUninit.vou_of_ival_wf.
Print Assumptions VOrUninit.vou_is_bottom_empty.
Print Assumptions VOrUninit.vou_is_bottom_empty_conflated.
Print Assumptions VOrUninit.vou_topify_wf.
Print Assumptions VOrUninit.vou_topify_isotropic.
Print Assumptions VOrUninit.vou_topify_sound.
Print Assumptions VOrUninit.vou_anisotropic_cast_wf.
Print Assumptions VOrUninit.vou_anisotropic_cast_sound.
Print Assumptions VOrUninit.vou_extract_bits_wf.
Print Assumptions VOrUninit.vou_extract_bits_sound.
Print Assumptions VOrUninit.vou_shift_bits_wf.
Print Assumptions VOrUninit.vou_merge_distinct_bits_wf.
Print Assumptions VOrUninit.vou_merge_distinct_bits_false_sound.
Print Assumptions VOrUninit.vou_merge_distinct_bits_true_sound.
Print Assumptions VOrUninit.vou_is_included_sound_bit.
Print Assumptions VOrUninit.vou_is_included_sound.
Print Assumptions VOrUninit.vou_is_included_sound_conflated.
Print Assumptions VOrUninit.vou_is_included_refl.
Print Assumptions VOrUninit.vou_join_wf.
Print Assumptions VOrUninit.vou_join_incl_l.
Print Assumptions VOrUninit.vou_join_incl_r.
Print Assumptions VOrUninit.vou_join_sound_l.
Print Assumptions VOrUninit.vou_join_sound_r.
Print Assumptions VOrUninit.vou_join_sound_conflated_l.
Print Assumptions VOrUninit.vou_join_sound_conflated_r.
Print Assumptions VOrUninit.vou_narrow_wf.
Print Assumptions VOrUninit.vou_narrow_sound_val.
Print Assumptions VOrUninit.vou_narrow_sound_isotropic.
Print Assumptions VOrUninit.vou_narrow_reinterpret_wf.
Print Assumptions VOrUninit.vou_narrow_reinterpret_sound.
Print Assumptions VOrUninit.vou_widen_wf.
Print Assumptions VOrUninit.vou_join_incl_widen.
Print Assumptions VOrUninit.vou_widen_sound_l.
Print Assumptions VOrUninit.vou_widen_sound_r.
Print Assumptions VOrUninit.vou_cardinal_zero_or_one_spec.
Print Assumptions VOrUninit.vou_reduce_by_initializedness_wf.
Print Assumptions VOrUninit.vou_reduce_by_initializedness_true_sound.
Print Assumptions VOrUninit.vou_reduce_by_initializedness_false_sound.
Print Assumptions VOrUninit.vou_reduce_by_danglingness_wf.
Print Assumptions VOrUninit.vou_reduce_by_danglingness_false_sound.
Print Assumptions VOrUninit.vou_reduce_by_danglingness_true_sound.
Print Assumptions VOrUninit.vou_remove_indeterminateness_wf.
Print Assumptions VOrUninit.vou_remove_indeterminateness_sound.

(* OffsetmapSpec.v (13 theorems) *)
Print Assumptions OffsetmapSpec.om_empty_wf.
Print Assumptions OffsetmapSpec.om_empty_sound.
Print Assumptions OffsetmapSpec.om_create_wf.
Print Assumptions OffsetmapSpec.om_create_size.
Print Assumptions OffsetmapSpec.om_create_sound.
Print Assumptions OffsetmapSpec.om_create_single_word_sound.
Print Assumptions OffsetmapSpec.om_create_isotropic_wf.
Print Assumptions OffsetmapSpec.om_create_isotropic_sound.
Print Assumptions OffsetmapSpec.om_bounds_spec.
Print Assumptions OffsetmapSpec.om_is_single_interval_spec.
Print Assumptions OffsetmapSpec.om_single_interval_value_spec.
Print Assumptions OffsetmapSpec.om_is_same_value_spec.
Print Assumptions OffsetmapSpec.om_cardinal_zero_or_one_spec.

(* OffsetmapLattice.v (20 theorems) *)
Print Assumptions OffsetmapLattice.om_is_included_sound.
Print Assumptions OffsetmapLattice.om_is_included_refl.
Print Assumptions OffsetmapLattice.om_join_wf.
Print Assumptions OffsetmapLattice.om_join_size.
Print Assumptions OffsetmapLattice.om_join_sound_l.
Print Assumptions OffsetmapLattice.om_join_sound_r.
Print Assumptions OffsetmapLattice.om_widen_wf.
Print Assumptions OffsetmapLattice.om_widen_size.
Print Assumptions OffsetmapLattice.om_join_incl_widen.
Print Assumptions OffsetmapLattice.om_widen_sound_l.
Print Assumptions OffsetmapLattice.om_widen_sound_r.
Print Assumptions OffsetmapLattice.om_narrow_wf.
Print Assumptions OffsetmapLattice.om_narrow_size.
Print Assumptions OffsetmapLattice.om_narrow_sound_isotropic.
Print Assumptions OffsetmapLattice.om_narrow_reinterpret_wf.
Print Assumptions OffsetmapLattice.om_narrow_reinterpret_size.
Print Assumptions OffsetmapLattice.om_narrow_reinterpret_sound.
Print Assumptions OffsetmapLattice.om_map_on_values_wf.
Print Assumptions OffsetmapLattice.om_map_on_values_size.
Print Assumptions OffsetmapLattice.om_map_on_values_sound.

(* OffsetmapRead.v (10 theorems) *)
Print Assumptions OffsetmapRead.om_find_imprecise_everywhere_wf.
Print Assumptions OffsetmapRead.om_find_imprecise_everywhere_isotropic.
Print Assumptions OffsetmapRead.om_find_imprecise_everywhere_sound.
Print Assumptions OffsetmapRead.om_find_imprecise_wf.
Print Assumptions OffsetmapRead.om_find_imprecise_isotropic.
Print Assumptions OffsetmapRead.om_find_imprecise_sound.
Print Assumptions OffsetmapRead.om_find_single_wf.
Print Assumptions OffsetmapRead.om_find_single_sound.
Print Assumptions OffsetmapRead.om_find_wf.
Print Assumptions OffsetmapRead.om_find_sound.

(* OffsetmapWrite.v (14 theorems) *)
Print Assumptions OffsetmapWrite.om_add_wf.
Print Assumptions OffsetmapWrite.om_add_size.
Print Assumptions OffsetmapWrite.om_add_exact_write_sound.
Print Assumptions OffsetmapWrite.om_add_weak_unchanged.
Print Assumptions OffsetmapWrite.om_add_weak_aligned_write_sound.
Print Assumptions OffsetmapWrite.om_add_weak_isotropic_write_sound.
Print Assumptions OffsetmapWrite.om_update_wf.
Print Assumptions OffsetmapWrite.om_update_sound.
Print Assumptions OffsetmapWrite.om_update_weak_unchanged.
Print Assumptions OffsetmapWrite.om_update_under_wf.
Print Assumptions OffsetmapWrite.om_update_under_overlap_unchanged.
Print Assumptions OffsetmapWrite.om_update_under_sound_exact.
Print Assumptions OffsetmapWrite.om_update_imprecise_everywhere_wf.
Print Assumptions OffsetmapWrite.om_update_imprecise_everywhere_sound.

(* OffsetmapSlice.v (6 theorems) *)
Print Assumptions OffsetmapSlice.om_copy_slice_wf.
Print Assumptions OffsetmapSlice.om_copy_slice_sound.
Print Assumptions OffsetmapSlice.om_paste_slice_bottom.
Print Assumptions OffsetmapSlice.om_paste_slice_invalid.
Print Assumptions OffsetmapSlice.om_paste_slice_wf.
Print Assumptions OffsetmapSlice.om_paste_slice_sound.

(* OffsetmapApi.v (3 theorems) *)
Print Assumptions OffsetmapApi.api_om_find_sound.
Print Assumptions OffsetmapApi.api_om_update_sound.
Print Assumptions OffsetmapApi.api_om_copy_paste_sound.

(* NegativeWitnesses.v (9 theorems covering all 4 live Frama-C 34.0~beta bugs) *)
Print Assumptions NegativeWitnesses.refute_buggy_paste_slice_bottom.
Print Assumptions NegativeWitnesses.refute_buggy_paste_slice_invalid_zero.
Print Assumptions NegativeWitnesses.fixed_paste_slice_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_update_under_overlap.
Print Assumptions NegativeWitnesses.fixed_update_under_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_v_or_uninit_widen.
Print Assumptions NegativeWitnesses.fixed_v_or_uninit_widen_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_update_itv_isotropic.
Print Assumptions NegativeWitnesses.fixed_update_itv_isotropic_satisfies_spec.

(* OffsetmapCompCertBridge.v (26 theorems directly against upstream CompCert 3.18) *)
Print Assumptions OffsetmapCompCertBridge.compcert_empty_contents_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_alloc_block_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_storebytes_endian_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_mem_store_int_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_mem_store_int64_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_mem_store_other_block_sound.
Print Assumptions OffsetmapCompCertBridge.c99_store_bool_sound.
Print Assumptions OffsetmapCompCertBridge.c99_store_int8_sound.
Print Assumptions OffsetmapCompCertBridge.c99_store_int16_sound.
Print Assumptions OffsetmapCompCertBridge.c99_store_int32_sound.
Print Assumptions OffsetmapCompCertBridge.c99_store_int64_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_loadbytes_endian_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_mem_loadbytes_decode_int_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_bool_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_int8unsigned_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_int8signed_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_int16unsigned_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_int16signed_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_int32_sound.
Print Assumptions OffsetmapCompCertBridge.c99_load_int64_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_memcpy_endian_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_mem_memcpy_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_undef_loadbytes_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_fragment_loadbytes_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_undef_preserved_memcpy_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_undef_preserved_join_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_vou_flags_undef_fragment_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_param_find_slice_fold_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_param_merge_join_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_param_widen_node_step_sound.
Print Assumptions OffsetmapCompCertBridge.compcert_param_weak_update_storebytes_sound.

(* VOrUninitFlags.v (25 theorems) *)
Print Assumptions VOrUninitFlags.vou_flags_make_accessors.
Print Assumptions VOrUninitFlags.vou_flags_is_included_refl.
Print Assumptions VOrUninitFlags.vou_flags_is_included_trans.
Print Assumptions VOrUninitFlags.vou_flags_is_included_antisym.
Print Assumptions VOrUninitFlags.vou_flags_is_included_iff.
Print Assumptions VOrUninitFlags.vou_flags_join_lub.
Print Assumptions VOrUninitFlags.vou_flags_join_sound.
Print Assumptions VOrUninitFlags.vou_flags_narrow_glb.
Print Assumptions VOrUninitFlags.vou_flags_narrow_sound.
Print Assumptions VOrUninitFlags.vou_flags_link_eq_join.
Print Assumptions VOrUninitFlags.vou_flags_meet_eq_narrow.
Print Assumptions VOrUninitFlags.vou_flags_widen_overapprox_join.
Print Assumptions VOrUninitFlags.vou_flags_widen_sound.
Print Assumptions VOrUninitFlags.vou_flags_merge_distinct_bits_sound.
Print Assumptions VOrUninitFlags.vou_flags_reduce_by_initializedness_sound.
Print Assumptions VOrUninitFlags.vou_flags_reduce_by_danglingness_sound.
Print Assumptions VOrUninitFlags.vou_flags_remove_indeterminateness_sound.
Print Assumptions VOrUninitFlags.vou_flags_unspecify_escaping_locals_sound.
Print Assumptions VOrUninitFlags.vou_flags_proj_is_bottom.
Print Assumptions VOrUninitFlags.vou_flags_proj_cardinal_zero_or_one.
Print Assumptions VOrUninitFlags.vou_flags_proj_is_included.
Print Assumptions VOrUninitFlags.vou_flags_proj_join.
Print Assumptions VOrUninitFlags.vou_flags_proj_narrow.
Print Assumptions VOrUninitFlags.vou_flags_proj_widen.
Print Assumptions VOrUninitFlags.vou_flags_proj_reduce_by_initializedness.
Print Assumptions VOrUninitFlags.vou_flags_proj_reduce_by_danglingness.
Print Assumptions VOrUninitFlags.vou_flags_proj_remove_indeterminateness.
Print Assumptions VOrUninitFlags.vou_flags_proj_extract_bits.
Print Assumptions VOrUninitFlags.vou_flags_proj_shift_bits.
Print Assumptions VOrUninitFlags.vou_flags_proj_merge_distinct_bits.
Print Assumptions VOrUninitFlags.vou_flags_proj_anisotropic_cast.

(* IntIntervalsExt.v (19 theorems) *)
Print Assumptions IntIntervalsExt.itv_inject_itv_wf.
Print Assumptions IntIntervalsExt.itv_inject_itv_iff.
Print Assumptions IntIntervalsExt.itv_link_wf.
Print Assumptions IntIntervalsExt.itv_link_iff.
Print Assumptions IntIntervalsExt.itv_meet_wf.
Print Assumptions IntIntervalsExt.itv_meet_iff.
Print Assumptions IntIntervalsExt.itv_from_ival_size_ext_wf.
Print Assumptions IntIntervalsExt.itv_from_ival_size_under_ext_wf.
Print Assumptions IntIntervalsExt.itv_from_ival_size_ext_sound.
Print Assumptions IntIntervalsExt.itv_from_ival_size_under_ext_sound.
Print Assumptions IntIntervalsExt.itv_from_ival_size_ext_set_exact.
Print Assumptions IntIntervalsExt.itv_from_ival_size_ext_under_incl_over.
Print Assumptions IntIntervalsExt.trim_by_validity_ext_compat.
Print Assumptions IntIntervalsExt.trim_by_validity_ext_wf.
Print Assumptions IntIntervalsExt.trim_by_validity_ext_sound.
Print Assumptions IntIntervalsExt.trim_by_validity_ext_bounds_preserved.
Print Assumptions IntIntervalsExt.trim_by_validity_ext_non_overlap_complete.
Print Assumptions IntIntervalsExt.om_trim_by_validity_ext_sound.
Print Assumptions IntIntervalsExt.om_trim_by_validity_ext_imprecise_align.

(* OffsetmapParam.v (16 theorems) *)
Print Assumptions OffsetmapParam.om_realign_bound.
Print Assumptions OffsetmapParam.om_realign_abs_invariant.
Print Assumptions OffsetmapParam.om_realign_bit_pos.
Print Assumptions OffsetmapParam.om_realign_trans.
Print Assumptions OffsetmapParam.om_realign_self.
Print Assumptions OffsetmapParam.om_is_above_zero_l.
Print Assumptions OffsetmapParam.om_is_above_zero_r.
Print Assumptions OffsetmapParam.om_is_above_adjacent_antisym.
Print Assumptions OffsetmapParam.om_copy_node_params_spec.
Print Assumptions OffsetmapParam.om_subspan_params_spec.
Print Assumptions OffsetmapParam.om_are_mergeable_nodes_sound.
Print Assumptions OffsetmapParam.om_is_included_node_step_refl.
Print Assumptions OffsetmapParam.om_is_included_node_step_trans_same_span.
Print Assumptions OffsetmapParam.om_is_included_node_step_sound.
Print Assumptions OffsetmapParam.om_extract_and_stitch_sound.
Print Assumptions OffsetmapParam.om_find_slice_fold_sound.

(* OffsetmapParamOps.v (14 theorems) *)
Print Assumptions OffsetmapParamOps.om_merge_node_upper_sound.
Print Assumptions OffsetmapParamOps.om_merge_node_join_sound.
Print Assumptions OffsetmapParamOps.om_widen_node_step_sound.
Print Assumptions OffsetmapParamOps.om_merge_node_narrow_reinterpret_sound.
Print Assumptions OffsetmapParamOps.om_merge_node_narrow_generic_sound.
Print Assumptions OffsetmapParamOps.om_weak_update_node_step_preserves_old.
Print Assumptions OffsetmapParamOps.om_weak_update_node_step_covers_write.
Print Assumptions OffsetmapParamOps.om_update_under_approx_overlap.
Print Assumptions OffsetmapParamOps.om_update_under_approx_exact_iff.
Print Assumptions OffsetmapParamOps.om_update_under_approx_false_exact.
Print Assumptions OffsetmapParamOps.om_copy_slice_plan_sound.
Print Assumptions OffsetmapParamOps.om_paste_slice_plan_bottom_safe.
Print Assumptions OffsetmapParamOps.om_paste_slice_plan_invalid_bottom.
Print Assumptions OffsetmapParamOps.om_paste_slice_plan_sound.

(* OffsetmapParamInst.v (3 theorems) *)
Print Assumptions OffsetmapParamInst.vou_v_sem_canon_laws.
Print Assumptions OffsetmapParamInst.refute_buggy_straddling_weak_isotropic_shortcut.
Print Assumptions OffsetmapParamInst.fixed_weak_update_node_step_straddling_sound.

(** Native OCaml + Zarith extraction directives. *)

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
Extract Inlined Constant Z.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.gcdn => "(fun _ a b -> Zarith_shim.z_gcd a b)".
Extract Inlined Constant BinPos.Pos.size => "(fun _ -> Zarith_shim.z_zero)".
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.iter => "(fun _ x _ -> x)".
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.NatDef.N.pos_div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".

Extraction "offsetmap_core_rocq.ml"
  (* Int_Intervals: 15 operations *)
  IntIntervals.itv_bottom
  IntIntervals.itv_top
  IntIntervals.itv_is_top
  IntIntervals.itv_is_bottom
  IntIntervals.itv_mem
  IntIntervals.itv_inject_bounds
  IntIntervals.itv_inject_list
  IntIntervals.itv_is_included
  IntIntervals.itv_intersects
  IntIntervals.itv_join
  IntIntervals.itv_narrow
  IntIntervals.itv_diff
  IntIntervals.itv_project_singleton
  IntIntervals.itv_from_ival_size
  IntIntervals.itv_from_ival_size_under
  (* Tr_offset: 3 operations *)
  TrOffset.is_weak_validity
  TrOffset.size_from_validity
  TrOffset.trim_by_validity
  (* V_Or_Uninitialized: 23 operations *)
  VOrUninit.vou_bottom
  VOrUninit.vou_uninitialized
  VOrUninit.vou_zero
  VOrUninit.vou_top
  VOrUninit.vou_singleton
  VOrUninit.vou_of_ival
  VOrUninit.vou_is_bottom
  VOrUninit.vou_is_isotropic
  VOrUninit.vou_topify
  VOrUninit.vou_anisotropic_cast
  VOrUninit.vou_extract_bits
  VOrUninit.vou_shift_bits
  VOrUninit.vou_merge_distinct_bits
  VOrUninit.vou_merge_neutral_element
  VOrUninit.vou_is_included
  VOrUninit.vou_join
  VOrUninit.vou_narrow
  VOrUninit.vou_narrow_reinterpret
  VOrUninit.vou_widen
  VOrUninit.vou_cardinal_zero_or_one
  VOrUninit.vou_reduce_by_initializedness
  VOrUninit.vou_reduce_by_danglingness
  VOrUninit.vou_remove_indeterminateness
  (* Offsetmap: 25 operations *)
  OffsetmapSpec.om_empty
  OffsetmapSpec.om_create
  OffsetmapSpec.om_create_isotropic
  OffsetmapSpec.om_size
  OffsetmapSpec.om_bounds
  OffsetmapSpec.om_is_single_interval
  OffsetmapSpec.om_single_interval_value
  OffsetmapSpec.om_is_same_value
  OffsetmapSpec.om_cardinal_zero_or_one
  OffsetmapLattice.om_is_included
  OffsetmapLattice.om_join
  OffsetmapLattice.om_narrow
  OffsetmapLattice.om_narrow_reinterpret
  OffsetmapLattice.om_widen
  OffsetmapLattice.om_map_on_values
  OffsetmapRead.om_find
  OffsetmapRead.om_find_single
  OffsetmapRead.om_find_imprecise
  OffsetmapRead.om_find_imprecise_everywhere
  OffsetmapWrite.om_add
  OffsetmapWrite.om_update
  OffsetmapWrite.om_update_under
  OffsetmapWrite.om_update_imprecise_everywhere
  OffsetmapSlice.om_copy_slice
  OffsetmapSlice.om_paste_slice
  (* V_Or_Uninitialized flag-only API: 23 operations *)
  VOrUninitFlags.vou_flags_make
  VOrUninitFlags.vou_flags_bottom
  VOrUninitFlags.vou_flags_uninitialized
  VOrUninitFlags.vou_flags_top
  VOrUninitFlags.vou_flags_is_initialized
  VOrUninitFlags.vou_flags_is_noesc
  VOrUninitFlags.vou_flags_is_indeterminate
  VOrUninitFlags.vou_flags_is_bottom
  VOrUninitFlags.vou_flags_cardinal_zero_or_one
  VOrUninitFlags.vou_flags_is_included
  VOrUninitFlags.vou_flags_join
  VOrUninitFlags.vou_flags_narrow
  VOrUninitFlags.vou_flags_link
  VOrUninitFlags.vou_flags_meet
  VOrUninitFlags.vou_flags_widen
  VOrUninitFlags.vou_flags_reduce_by_initializedness
  VOrUninitFlags.vou_flags_reduce_by_danglingness
  VOrUninitFlags.vou_flags_remove_indeterminateness
  VOrUninitFlags.vou_flags_extract_bits
  VOrUninitFlags.vou_flags_shift_bits
  VOrUninitFlags.vou_flags_merge_distinct_bits
  VOrUninitFlags.vou_flags_anisotropic_cast
  VOrUninitFlags.vou_flags_unspecify_escaping_locals
  (* Int_Intervals & Tr_offset extended API: 8 operations *)
  IntIntervalsExt.ival_in_to_ext
  IntIntervalsExt.itv_inject_itv
  IntIntervalsExt.itv_link
  IntIntervalsExt.itv_meet
  IntIntervalsExt.itv_from_ival_size_ext
  IntIntervalsExt.itv_from_ival_size_under_ext
  IntIntervalsExt.trim_by_validity_ext
  IntIntervalsExt.om_trim_by_validity_ext
  (* Parametric Option B Offsetmap.Make slice/node algebra: 20 operations *)
  OffsetmapParam.om_extract_bits_bounds
  OffsetmapParam.om_merge_bits_offset
  OffsetmapParam.om_realign
  OffsetmapParam.om_is_above
  OffsetmapParam.om_normalize_rem_modu
  OffsetmapParam.om_copy_node_params
  OffsetmapParam.om_subspan_params
  OffsetmapParam.om_are_mergeable_nodes
  OffsetmapParam.om_is_included_node_step
  OffsetmapParam.om_extract_and_stitch_step
  OffsetmapParam.om_extract_and_stitch
  OffsetmapParam.om_find_slice_fold
  OffsetmapParamOps.om_merge_node_generic
  OffsetmapParamOps.om_merge_node_decision
  OffsetmapParamOps.om_widen_node_step
  OffsetmapParamOps.om_weak_update_node_step
  OffsetmapParamOps.om_tr_offset_approximates
  OffsetmapParamOps.om_update_under_approx
  OffsetmapParamOps.om_copy_slice_plan
  OffsetmapParamOps.om_paste_slice_plan.
