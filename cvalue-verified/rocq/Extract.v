From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec FvalBits.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice CvalPointerArith
  CvalForwardBackward CvalApi CvalCompCertBridge CvalOffsetmapBridge
  IntValExt IntValBitwise IvalExt CvalExt CvalApiExt
  NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level theorem across IntSet, IvalUnified,          *)
(** CvalSpec, CvalLattice, CvalPointerArith, CvalForwardBackward, CvalApi,    *)
(** CvalCompCertBridge, CvalOffsetmapBridge, and NegativeWitnesses.           *)
(** Discrete theorems MUST print "Closed under the global context".           *)
(** Flocq-backed float theorems may only use the 4 standard Stdlib.Reals      *)
(** axioms.                                                                   *)
(** ========================================================================= *)

(* IntSet (35 theorems - all discrete) *)
Print Assumptions IntSet.is_empty_wf.
Print Assumptions IntSet.is_empty_sound.
Print Assumptions IntSet.is_singleton_wf.
Print Assumptions IntSet.is_singleton_sound.
Print Assumptions IntSet.is_insert_sorted.
Print Assumptions IntSet.is_insert_wf.
Print Assumptions IntSet.is_insert_sound.
Print Assumptions IntSet.is_of_list_sorted.
Print Assumptions IntSet.is_of_list_sound.
Print Assumptions IntSet.is_of_list_wf.
Print Assumptions IntSet.is_mem_iff.
Print Assumptions IntSet.is_subset_iff.
Print Assumptions IntSet.is_union_sorted.
Print Assumptions IntSet.is_union_sound.
Print Assumptions IntSet.is_inter_sorted.
Print Assumptions IntSet.is_inter_wf.
Print Assumptions IntSet.is_inter_sound.
Print Assumptions IntSet.is_intersects_iff.
Print Assumptions IntSet.is_filter_wf.
Print Assumptions IntSet.is_filter_sound.
Print Assumptions IntSet.is_map_sorted.
Print Assumptions IntSet.is_map_sound.
Print Assumptions IntSet.is_map2_sorted.
Print Assumptions IntSet.is_map2_sound.
Print Assumptions IntSet.is_eqb_eq.
Print Assumptions IntSet.is_contains_non_zero_iff.
Print Assumptions IntSet.is_min_spec.
Print Assumptions IntSet.is_max_spec.
Print Assumptions IntSet.is_to_itv_wf.
Print Assumptions IntSet.is_to_itv_sound.
Print Assumptions IntSet.is_of_itv_opt_wf.
Print Assumptions IntSet.is_of_itv_opt_sound.
Print Assumptions IntSet.is_promote_or_set_wf.
Print Assumptions IntSet.is_promote_or_set_sound.
Print Assumptions IntSet.is_promote_or_set_sound_cscalar.

(* IvalUnified (92 theorems: 88 discrete, 4 Flocq-backed int<->float rounding) *)
Print Assumptions IvalUnified.iv_bottom_wf.
Print Assumptions IvalUnified.iv_bottom_sound.
Print Assumptions IvalUnified.iv_zero_wf.
Print Assumptions IvalUnified.iv_zero_sound_int.
Print Assumptions IvalUnified.iv_one_wf.
Print Assumptions IvalUnified.iv_one_sound_int.
Print Assumptions IvalUnified.iv_top_wf.
Print Assumptions IvalUnified.iv_top_sound_int.
Print Assumptions IvalUnified.iv_inject_singleton_wf.
Print Assumptions IvalUnified.iv_inject_singleton_sound.
Print Assumptions IvalUnified.iv_inject_set_wf.
Print Assumptions IvalUnified.iv_inject_set_sound.
Print Assumptions IvalUnified.iv_inject_range_wf.
Print Assumptions IvalUnified.iv_inject_range_sound.
Print Assumptions IvalUnified.iv_inject_interval_wf.
Print Assumptions IvalUnified.iv_inject_interval_sound.
Print Assumptions IvalUnified.iv_inject_float32_wf.
Print Assumptions IvalUnified.iv_inject_float64_wf.
Print Assumptions IvalUnified.iv_is_bottom_spec.
Print Assumptions IvalUnified.iv_is_zero_sound.
Print Assumptions IvalUnified.iv_contains_zero_sound_int.
Print Assumptions IvalUnified.iv_contains_non_zero_sound_int.
Print Assumptions IvalUnified.iv_cardinal_zero_or_one_sound_int.
Print Assumptions IvalUnified.iv_project_small_set_sound.
Print Assumptions IvalUnified.iv_is_included_sound.
Print Assumptions IvalUnified.iv_join_wf.
Print Assumptions IvalUnified.iv_join_sound.
Print Assumptions IvalUnified.iv_narrow_wf.
Print Assumptions IvalUnified.iv_narrow_sound.
Print Assumptions IvalUnified.iv_widen_wf.
Print Assumptions IvalUnified.iv_widen_sound.
Print Assumptions IvalUnified.iv_add_int_wf.
Print Assumptions IvalUnified.iv_add_int_sound.
Print Assumptions IvalUnified.iv_sub_int_wf.
Print Assumptions IvalUnified.iv_sub_int_sound.
Print Assumptions IvalUnified.iv_mul_wf.
Print Assumptions IvalUnified.iv_mul_sound.
Print Assumptions IvalUnified.iv_div_wf.
Print Assumptions IvalUnified.iv_div_sound.
Print Assumptions IvalUnified.iv_c_rem_wf.
Print Assumptions IvalUnified.iv_c_rem_sound.
Print Assumptions IvalUnified.iv_cast_int_to_int_wf.
Print Assumptions IvalUnified.iv_cast_int_to_int_sound.
Print Assumptions IvalUnified.iv_bitwise_and_wf.
Print Assumptions IvalUnified.iv_bitwise_and_sound.
Print Assumptions IvalUnified.iv_bitwise_or_wf.
Print Assumptions IvalUnified.iv_bitwise_or_sound.
Print Assumptions IvalUnified.iv_bitwise_xor_wf.
Print Assumptions IvalUnified.iv_bitwise_xor_sound.
Print Assumptions IvalUnified.iv_bitwise_not_wf.
Print Assumptions IvalUnified.iv_bitwise_not_signed_sound.
Print Assumptions IvalUnified.iv_bitwise_not_unsigned_sound.
Print Assumptions IvalUnified.iv_shift_left_wf.
Print Assumptions IvalUnified.iv_shift_left_sound.
Print Assumptions IvalUnified.iv_shift_right_wf.
Print Assumptions IvalUnified.iv_shift_right_sound.
Print Assumptions IvalUnified.iv_forward_comp_int_sound.
Print Assumptions IvalUnified.iv_backward_comp_int_left_wf.
Print Assumptions IvalUnified.iv_backward_comp_int_left_sound.
Print Assumptions IvalUnified.iv_backward_mult_int_left_wf.
Print Assumptions IvalUnified.iv_backward_mult_int_left_sound.
Print Assumptions IvalUnified.flt32_of_to_bits.
Print Assumptions IvalUnified.flt64_of_to_bits.
Print Assumptions IvalUnified.flt32_to_of_bits_non_nan.
Print Assumptions IvalUnified.flt64_to_of_bits_non_nan.
Print Assumptions IvalUnified.flt32_of_bits_is_nan_iff.
Print Assumptions IvalUnified.flt64_of_bits_is_nan_iff.
Print Assumptions IvalUnified.flt32_of_bits_pos_mono.
Print Assumptions IvalUnified.flt32_of_bits_neg_antimono.
Print Assumptions IvalUnified.flt64_of_bits_pos_mono.
Print Assumptions IvalUnified.flt64_of_bits_neg_antimono.
Print Assumptions IvalUnified.flt32_neg_zero_bits.
Print Assumptions IvalUnified.flt32_pos_zero_bits.
Print Assumptions IvalUnified.flt64_neg_zero_bits.
Print Assumptions IvalUnified.flt64_pos_zero_bits.
Print Assumptions IvalUnified.iv_reinterpret_as_float_wf.
Print Assumptions IvalUnified.iv_reinterpret_as_float32_sound.
Print Assumptions IvalUnified.iv_reinterpret_as_float64_sound.
Print Assumptions IvalUnified.iv_reinterpret_as_int_wf.
Print Assumptions IvalUnified.iv_reinterpret_as_int_sound_f32.
Print Assumptions IvalUnified.iv_reinterpret_as_int_sound_f64.
Print Assumptions IvalUnified.iv_cast_float_to_int_wf.
Print Assumptions IvalUnified.iv_cast_float_to_int_sound_f32.
Print Assumptions IvalUnified.iv_cast_float_to_int_sound_f64.
Print Assumptions IvalUnified.iv_cast_int_to_float_wf.
Print Assumptions IvalUnified.iv_cast_int_to_float_sound_f32.
Print Assumptions IvalUnified.iv_cast_int_to_float_sound_f64.
Print Assumptions IvalUnified.iv_cast_float_to_int_inverse_wf.
Print Assumptions IvalUnified.iv_cast_float_to_int_inverse_sound_f32.
Print Assumptions IvalUnified.iv_cast_float_to_int_inverse_sound_f64.
Print Assumptions IvalUnified.iv_cast_int_to_float_inverse_wf.
Print Assumptions IvalUnified.iv_cast_int_to_float_inverse_sound_f32.
Print Assumptions IvalUnified.iv_cast_int_to_float_inverse_sound_f64.

(* CvalSpec (54 theorems - all discrete) *)
Print Assumptions CvalSpec.bs_empty_wf.
Print Assumptions CvalSpec.bs_empty_mem.
Print Assumptions CvalSpec.bs_singleton_wf.
Print Assumptions CvalSpec.bs_singleton_mem.
Print Assumptions CvalSpec.bs_mem_b_iff.
Print Assumptions CvalSpec.bs_subset_b_iff.
Print Assumptions CvalSpec.bs_union_wf.
Print Assumptions CvalSpec.bs_union_mem.
Print Assumptions CvalSpec.bs_inter_wf.
Print Assumptions CvalSpec.bs_inter_mem.
Print Assumptions CvalSpec.bs_filter_wf.
Print Assumptions CvalSpec.bs_filter_sound.
Print Assumptions CvalSpec.bs_remove_wf.
Print Assumptions CvalSpec.bs_remove_sound.
Print Assumptions CvalSpec.cv_bottom_wf.
Print Assumptions CvalSpec.cv_bottom_sound.
Print Assumptions CvalSpec.cv_top_wf.
Print Assumptions CvalSpec.cv_top_sound.
Print Assumptions CvalSpec.cv_top_int_wf.
Print Assumptions CvalSpec.cv_top_int_sound.
Print Assumptions CvalSpec.cv_singleton_zero_wf.
Print Assumptions CvalSpec.cv_singleton_zero_sound_int.
Print Assumptions CvalSpec.cv_inject_int_wf.
Print Assumptions CvalSpec.cv_inject_int_sound.
Print Assumptions CvalSpec.cv_inject_ival_wf.
Print Assumptions CvalSpec.cv_inject_ival_sound_int.
Print Assumptions CvalSpec.cv_inject_ival_sound_f32.
Print Assumptions CvalSpec.cv_inject_ival_sound_f64.
Print Assumptions CvalSpec.cv_inject_float32_wf.
Print Assumptions CvalSpec.cv_inject_float32_sound.
Print Assumptions CvalSpec.cv_inject_float64_wf.
Print Assumptions CvalSpec.cv_inject_float64_sound.
Print Assumptions CvalSpec.cv_inject_ptr_wf.
Print Assumptions CvalSpec.cv_inject_ptr_sound.
Print Assumptions CvalSpec.cv_is_bottom_sound.
Print Assumptions CvalSpec.cv_is_arithmetic_sound.
Print Assumptions CvalSpec.cv_is_isotropic_spec.
Print Assumptions CvalSpec.cv_contains_zero_sound_int.
Print Assumptions CvalSpec.cv_contains_non_zero_sound_int.
Print Assumptions CvalSpec.cv_contains_non_zero_sound_ptr.
Print Assumptions CvalSpec.cv_cardinal_zero_or_one_sound_int.
Print Assumptions CvalSpec.cv_cardinal_zero_or_one_sound_ptr.
Print Assumptions CvalSpec.cv_may_reach_sound_ptr.
Print Assumptions CvalSpec.cv_topify_with_origin_wf.
Print Assumptions CvalSpec.cv_topify_with_origin_isotropic.
Print Assumptions CvalSpec.cv_topify_with_origin_sound.
Print Assumptions CvalSpec.cv_filter_base_wf.
Print Assumptions CvalSpec.cv_filter_base_sound_ptr.
Print Assumptions CvalSpec.cv_filter_base_sound_int.
Print Assumptions CvalSpec.cv_remove_escaping_locals_wf.
Print Assumptions CvalSpec.cv_remove_escaping_locals_sound_int.
Print Assumptions CvalSpec.cv_remove_escaping_locals_sound_ptr.
Print Assumptions CvalSpec.cv_replace_base_wf.
Print Assumptions CvalSpec.cv_replace_base_sound_ptr.

(* CvalLattice (22 theorems - all discrete) *)
Print Assumptions CvalLattice.cv_is_included_sound.
Print Assumptions CvalLattice.cv_join_wf.
Print Assumptions CvalLattice.cv_join_sound.
Print Assumptions CvalLattice.cv_narrow_wf.
Print Assumptions CvalLattice.cv_narrow_sound.
Print Assumptions CvalLattice.cv_widen_wf.
Print Assumptions CvalLattice.cv_widen_sound.
Print Assumptions CvalLattice.cv_anisotropic_cast_wf.
Print Assumptions CvalLattice.cv_anisotropic_cast_isotropic.
Print Assumptions CvalLattice.cv_anisotropic_cast_sound.
Print Assumptions CvalLattice.cv_extract_bits_wf.
Print Assumptions CvalLattice.cv_extract_bits_isotropic.
Print Assumptions CvalLattice.cv_extract_bits_sound_int.
Print Assumptions CvalLattice.cv_shift_bits_wf.
Print Assumptions CvalLattice.cv_shift_bits_isotropic.
Print Assumptions CvalLattice.cv_shift_bits_sound_int.
Print Assumptions CvalLattice.cv_merge_neutral_element_wf.
Print Assumptions CvalLattice.cv_merge_neutral_element_isotropic.
Print Assumptions CvalLattice.cv_merge_distinct_bits_neutral_l.
Print Assumptions CvalLattice.cv_merge_distinct_bits_neutral_r.
Print Assumptions CvalLattice.cv_merge_distinct_bits_wf.
Print Assumptions CvalLattice.cv_merge_distinct_bits_sound_int.

(* CvalPointerArith (42 theorems - all discrete) *)
Print Assumptions CvalPointerArith.cv_add_untyped_wf.
Print Assumptions CvalPointerArith.cv_add_untyped_sound_int.
Print Assumptions CvalPointerArith.cv_add_untyped_sound_ptr_int.
Print Assumptions CvalPointerArith.cv_add_untyped_sound_int_ptr.
Print Assumptions CvalPointerArith.cv_sub_untyped_pointwise_wf.
Print Assumptions CvalPointerArith.cv_sub_untyped_pointwise_sound_same_ptr.
Print Assumptions CvalPointerArith.cv_sub_untyped_pointwise_sound_int.
Print Assumptions CvalPointerArith.cv_sub_untyped_pointwise_sound_ptr_int.
Print Assumptions CvalPointerArith.cv_cast_int_to_int_wf.
Print Assumptions CvalPointerArith.cv_cast_int_to_int_sound_int.
Print Assumptions CvalPointerArith.cv_cast_int_to_int_sound_ptr.
Print Assumptions CvalPointerArith.cv_mul_wf.
Print Assumptions CvalPointerArith.cv_mul_sound_int.
Print Assumptions CvalPointerArith.cv_div_wf.
Print Assumptions CvalPointerArith.cv_div_sound_int.
Print Assumptions CvalPointerArith.cv_c_rem_wf.
Print Assumptions CvalPointerArith.cv_c_rem_sound_int.
Print Assumptions CvalPointerArith.cv_shift_left_wf.
Print Assumptions CvalPointerArith.cv_shift_left_sound_int.
Print Assumptions CvalPointerArith.cv_shift_right_wf.
Print Assumptions CvalPointerArith.cv_shift_right_sound_int.
Print Assumptions CvalPointerArith.cv_bitwise_and_wf.
Print Assumptions CvalPointerArith.cv_bitwise_and_sound_int.
Print Assumptions CvalPointerArith.cv_bitwise_or_wf.
Print Assumptions CvalPointerArith.cv_bitwise_or_sound_int.
Print Assumptions CvalPointerArith.cv_bitwise_xor_wf.
Print Assumptions CvalPointerArith.cv_bitwise_xor_sound_int.
Print Assumptions CvalPointerArith.cv_bitwise_not_wf.
Print Assumptions CvalPointerArith.cv_bitwise_not_sound_int.
Print Assumptions CvalPointerArith.cv_forward_comp_int_sound.
Print Assumptions CvalPointerArith.cv_backward_comp_int_left_wf.
Print Assumptions CvalPointerArith.cv_backward_comp_int_left_sound.
Print Assumptions CvalPointerArith.cv_backward_comp_float32_left_true_wf.
Print Assumptions CvalPointerArith.cv_backward_comp_float32_left_true_sound.
Print Assumptions CvalPointerArith.cv_backward_comp_float32_left_false_wf.
Print Assumptions CvalPointerArith.cv_backward_comp_float32_left_false_sound.
Print Assumptions CvalPointerArith.cv_backward_comp_float64_left_true_wf.
Print Assumptions CvalPointerArith.cv_backward_comp_float64_left_true_sound.
Print Assumptions CvalPointerArith.cv_backward_comp_float64_left_false_wf.
Print Assumptions CvalPointerArith.cv_backward_comp_float64_left_false_sound.
Print Assumptions CvalPointerArith.cv_backward_mult_int_left_wf.
Print Assumptions CvalPointerArith.cv_backward_mult_int_left_sound.

(* CvalForwardBackward (60 theorems) *)
Print Assumptions CvalForwardBackward.assume_non_zero_sound.
Print Assumptions CvalForwardBackward.assume_bounded_sound.
Print Assumptions CvalForwardBackward.assume_not_nan_sound.
Print Assumptions CvalForwardBackward.assume_pointer_sound.
Print Assumptions CvalForwardBackward.assume_aligned_sound.
Print Assumptions CvalForwardBackward.assume_comparable_sound.
Print Assumptions CvalForwardBackward.rewrap_integer_wf.
Print Assumptions CvalForwardBackward.rewrap_integer_sound_int.
Print Assumptions CvalForwardBackward.rewrap_integer_sound_ptr.
Print Assumptions CvalForwardBackward.forward_unop_wf.
Print Assumptions CvalForwardBackward.forward_unop_sound_neg_int.
Print Assumptions CvalForwardBackward.forward_unop_sound_neg_f32.
Print Assumptions CvalForwardBackward.forward_unop_sound_neg_f64.
Print Assumptions CvalForwardBackward.forward_unop_sound_bnot_int.
Print Assumptions CvalForwardBackward.forward_unop_sound_lnot_int.
Print Assumptions CvalForwardBackward.forward_binop_int_wf.
Print Assumptions CvalForwardBackward.forward_binop_int_sound_int.
Print Assumptions CvalForwardBackward.forward_binop_int_sound_plus_pi.
Print Assumptions CvalForwardBackward.forward_binop_int_sound_minus_pi.
Print Assumptions CvalForwardBackward.forward_binop_int_sound_minus_pp.
Print Assumptions CvalForwardBackward.forward_binop_float_wf.
Print Assumptions CvalForwardBackward.forward_binop_float_sound_f32.
Print Assumptions CvalForwardBackward.forward_binop_float_sound_f64.
Print Assumptions CvalForwardBackward.forward_binop_float_comp_sound_f32.
Print Assumptions CvalForwardBackward.forward_binop_float_comp_sound_f64.
Print Assumptions CvalForwardBackward.forward_cast_wf.
Print Assumptions CvalForwardBackward.forward_cast_sound_int_to_int.
Print Assumptions CvalForwardBackward.forward_cast_sound_s2d.
Print Assumptions CvalForwardBackward.forward_cast_sound_d2s.
Print Assumptions CvalForwardBackward.forward_cast_sound_int_to_f32.
Print Assumptions CvalForwardBackward.forward_cast_sound_int_to_f64.
Print Assumptions CvalForwardBackward.forward_cast_sound_f32_to_int.
Print Assumptions CvalForwardBackward.forward_cast_sound_f64_to_int.
Print Assumptions CvalForwardBackward.reinterpret_wf.
Print Assumptions CvalForwardBackward.reinterpret_sound_int_to_f32.
Print Assumptions CvalForwardBackward.reinterpret_sound_int_to_f64.
Print Assumptions CvalForwardBackward.reinterpret_sound_f32_to_int.
Print Assumptions CvalForwardBackward.reinterpret_sound_f64_to_int.
Print Assumptions CvalForwardBackward.reinterpret_sound_ptr.
Print Assumptions CvalForwardBackward.backward_unop_wf.
Print Assumptions CvalForwardBackward.backward_unop_sound_neg_int.
Print Assumptions CvalForwardBackward.backward_unop_sound_neg_f32.
Print Assumptions CvalForwardBackward.backward_unop_sound_neg_f64.
Print Assumptions CvalForwardBackward.backward_unop_sound_bnot_int.
Print Assumptions CvalForwardBackward.backward_unop_sound_lnot_int.
Print Assumptions CvalForwardBackward.backward_binop_wf.
Print Assumptions CvalForwardBackward.backward_binop_sound_int.
Print Assumptions CvalForwardBackward.backward_binop_sound_add_f32.
Print Assumptions CvalForwardBackward.backward_binop_sound_sub_f32.
Print Assumptions CvalForwardBackward.backward_binop_sound_add_f64.
Print Assumptions CvalForwardBackward.backward_binop_sound_sub_f64.
Print Assumptions CvalForwardBackward.backward_binop_sound_comp_f32.
Print Assumptions CvalForwardBackward.backward_binop_sound_comp_f64.
Print Assumptions CvalForwardBackward.backward_cast_wf.
Print Assumptions CvalForwardBackward.backward_cast_sound_int_to_int.
Print Assumptions CvalForwardBackward.backward_cast_sound_f32_to_int.
Print Assumptions CvalForwardBackward.backward_cast_sound_f64_to_int.
Print Assumptions CvalForwardBackward.backward_cast_sound_int_to_f32.
Print Assumptions CvalForwardBackward.backward_cast_sound_int_to_f64.
Print Assumptions CvalForwardBackward.backward_cast_sound_s2d.
Print Assumptions CvalForwardBackward.backward_cast_sound_d2s.

(* CvalApi (8 corollaries: 7 discrete, 1 Flocq-backed) *)
Print Assumptions CvalApi.api_assume_non_zero_sound.
Print Assumptions CvalApi.api_assume_bounded_sound.
Print Assumptions CvalApi.api_assume_comparable_sound.
Print Assumptions CvalApi.api_forward_binop_int_sound.
Print Assumptions CvalApi.api_reinterpret_sound_f32.
Print Assumptions CvalApi.api_backward_binop_sound_int.
Print Assumptions CvalApi.api_backward_cast_sound_f32_to_int.
Print Assumptions CvalApi.api_backward_cast_sound_int_to_f32.

(* CvalCompCertBridge (60 theorems) *)
Print Assumptions CvalCompCertBridge.compcert_val_add_int_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_add_int_signed_no_overflow_sound.
Print Assumptions CvalCompCertBridge.compcert_val_add_ptr_int_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_add_ptr_int_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_add_int_ptr_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_addl_long_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_addl_long_signed_no_overflow_sound.
Print Assumptions CvalCompCertBridge.compcert_val_addl_ptr_long_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_addl_ptr_long_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_sub_int_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_sub_int_signed_no_overflow_sound.
Print Assumptions CvalCompCertBridge.compcert_val_sub_ptr_int_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_sub_same_ptr_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_subl_long_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_subl_long_signed_no_overflow_sound.
Print Assumptions CvalCompCertBridge.compcert_val_subl_ptr_long_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_subl_same_ptr_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_mul_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_mul_signed_no_overflow_sound.
Print Assumptions CvalCompCertBridge.compcert_val_divs_sound.
Print Assumptions CvalCompCertBridge.compcert_val_divu_sound.
Print Assumptions CvalCompCertBridge.compcert_val_mods_sound.
Print Assumptions CvalCompCertBridge.compcert_val_modu_sound.
Print Assumptions CvalCompCertBridge.compcert_val_shl_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_shl_signed_no_overflow_sound.
Print Assumptions CvalCompCertBridge.compcert_val_shr_sound.
Print Assumptions CvalCompCertBridge.compcert_val_shru_sound.
Print Assumptions CvalCompCertBridge.compcert_val_and_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_and_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_or_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_or_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_xor_unsigned_sound.
Print Assumptions CvalCompCertBridge.compcert_val_xor_signed_sound.
Print Assumptions CvalCompCertBridge.compcert_val_cmp_sound.
Print Assumptions CvalCompCertBridge.compcert_val_cmpu_int_sound.
Print Assumptions CvalCompCertBridge.compcert_val_cmpu_ptr_sound.
Print Assumptions CvalCompCertBridge.compcert_val_addf_sound.
Print Assumptions CvalCompCertBridge.compcert_val_subf_sound.
Print Assumptions CvalCompCertBridge.compcert_val_mulf_sound.
Print Assumptions CvalCompCertBridge.compcert_val_divf_sound.
Print Assumptions CvalCompCertBridge.compcert_val_cmpf_sound.
Print Assumptions CvalCompCertBridge.compcert_val_addfs_sound.
Print Assumptions CvalCompCertBridge.compcert_val_subfs_sound.
Print Assumptions CvalCompCertBridge.compcert_val_mulfs_sound.
Print Assumptions CvalCompCertBridge.compcert_val_divfs_sound.
Print Assumptions CvalCompCertBridge.compcert_val_cmpfs_sound.
Print Assumptions CvalCompCertBridge.compcert_val_bits_of_single_sound.
Print Assumptions CvalCompCertBridge.compcert_val_single_of_bits_sound.
Print Assumptions CvalCompCertBridge.compcert_val_bits_of_float_sound.
Print Assumptions CvalCompCertBridge.compcert_val_float_of_bits_sound.
Print Assumptions CvalCompCertBridge.compcert_val_singleoffloat_sound.
Print Assumptions CvalCompCertBridge.compcert_val_floatofsingle_sound.
Print Assumptions CvalCompCertBridge.compcert_val_intoffloat_sound.
Print Assumptions CvalCompCertBridge.compcert_val_intuoffloat_sound.
Print Assumptions CvalCompCertBridge.compcert_val_floatofint_sound.
Print Assumptions CvalCompCertBridge.compcert_val_floatofintu_sound.
Print Assumptions CvalCompCertBridge.compcert_val_intofsingle_sound.
Print Assumptions CvalCompCertBridge.compcert_val_intuofsingle_sound.
Print Assumptions CvalCompCertBridge.compcert_val_singleofint_sound.
Print Assumptions CvalCompCertBridge.compcert_val_singleofintu_sound.

(* CvalOffsetmapBridge (54 theorems - all discrete) *)
Print Assumptions CvalOffsetmapBridge.cvou_bottom_wf.
Print Assumptions CvalOffsetmapBridge.cvou_uninitialized_wf.
Print Assumptions CvalOffsetmapBridge.cvou_zero_wf.
Print Assumptions CvalOffsetmapBridge.cvou_top_wf.
Print Assumptions CvalOffsetmapBridge.cvou_is_bottom_sound.
Print Assumptions CvalOffsetmapBridge.cvou_is_included_sound.
Print Assumptions CvalOffsetmapBridge.cvou_join_wf.
Print Assumptions CvalOffsetmapBridge.cvou_join_sound_l.
Print Assumptions CvalOffsetmapBridge.cvou_join_sound_r.
Print Assumptions CvalOffsetmapBridge.cvou_narrow_wf.
Print Assumptions CvalOffsetmapBridge.cvou_narrow_sound.
Print Assumptions CvalOffsetmapBridge.cvou_widen_wf.
Print Assumptions CvalOffsetmapBridge.cvou_widen_sound_l.
Print Assumptions CvalOffsetmapBridge.cvou_widen_sound_r.
Print Assumptions CvalOffsetmapBridge.cvou_widen_preserves_flags.
Print Assumptions CvalOffsetmapBridge.cvou_topify_wf.
Print Assumptions CvalOffsetmapBridge.cvou_topify_isotropic.
Print Assumptions CvalOffsetmapBridge.cvou_topify_sound.
Print Assumptions CvalOffsetmapBridge.cvou_anisotropic_cast_wf.
Print Assumptions CvalOffsetmapBridge.cvou_anisotropic_cast_isotropic.
Print Assumptions CvalOffsetmapBridge.cvou_anisotropic_cast_sound.
Print Assumptions CvalOffsetmapBridge.cvou_extract_bits_wf.
Print Assumptions CvalOffsetmapBridge.cvou_extract_bits_isotropic.
Print Assumptions CvalOffsetmapBridge.cvou_extract_bits_sound_int.
Print Assumptions CvalOffsetmapBridge.cvou_shift_bits_wf.
Print Assumptions CvalOffsetmapBridge.cvou_shift_bits_isotropic.
Print Assumptions CvalOffsetmapBridge.cvou_shift_bits_sound_int.
Print Assumptions CvalOffsetmapBridge.cvou_merge_neutral_element_wf.
Print Assumptions CvalOffsetmapBridge.cvou_merge_neutral_element_isotropic.
Print Assumptions CvalOffsetmapBridge.cvou_merge_distinct_bits_neutral_l.
Print Assumptions CvalOffsetmapBridge.cvou_merge_distinct_bits_neutral_r.
Print Assumptions CvalOffsetmapBridge.cvou_merge_distinct_bits_wf.
Print Assumptions CvalOffsetmapBridge.cvou_merge_distinct_bits_sound_int.
Print Assumptions CvalOffsetmapBridge.vou_of_cval_wf.
Print Assumptions CvalOffsetmapBridge.vou_of_cvou_wf.
Print Assumptions CvalOffsetmapBridge.cval_of_vou_wf.
Print Assumptions CvalOffsetmapBridge.cvou_of_vou_wf.
Print Assumptions CvalOffsetmapBridge.vou_of_cval_isotropic.
Print Assumptions CvalOffsetmapBridge.vou_of_cvou_isotropic.
Print Assumptions CvalOffsetmapBridge.cvou_of_vou_isotropic.
Print Assumptions CvalOffsetmapBridge.vou_of_cval_sound_int.
Print Assumptions CvalOffsetmapBridge.cval_of_vou_sound_int.
Print Assumptions CvalOffsetmapBridge.vou_of_cvou_sound_val.
Print Assumptions CvalOffsetmapBridge.vou_of_cvou_sound_uninit.
Print Assumptions CvalOffsetmapBridge.vou_of_cvou_sound_esc.
Print Assumptions CvalOffsetmapBridge.cvou_of_vou_sound_int.
Print Assumptions CvalOffsetmapBridge.cvou_of_vou_sound_uninit.
Print Assumptions CvalOffsetmapBridge.cvou_of_vou_sound_esc.
Print Assumptions CvalOffsetmapBridge.cvou_roundtrip_sound_int.
Print Assumptions CvalOffsetmapBridge.cvou_om_find_wf.
Print Assumptions CvalOffsetmapBridge.cvou_om_find_sound.
Print Assumptions CvalOffsetmapBridge.cvou_om_update_wf.
Print Assumptions CvalOffsetmapBridge.cvou_om_update_sound.
Print Assumptions CvalOffsetmapBridge.cvou_om_write_then_read_sound.

(* NegativeWitnesses (18 theorems - all discrete) *)
Print Assumptions NegativeWitnesses.refute_buggy_int_val_forward_comp.
Print Assumptions NegativeWitnesses.fixed_int_val_forward_comp_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ival_narrow_zero_neg_zero.
Print Assumptions NegativeWitnesses.fixed_ival_narrow_zero_neg_zero_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cast_int_to_float_inverse_int.
Print Assumptions NegativeWitnesses.fixed_cast_int_to_float_inverse_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_merge_distinct_bits_float.
Print Assumptions NegativeWitnesses.fixed_merge_distinct_bits_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cast_int_to_int_float.
Print Assumptions NegativeWitnesses.fixed_cast_int_to_int_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_assume_pointer_float.
Print Assumptions NegativeWitnesses.fixed_assume_pointer_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_forward_binop_int_float.
Print Assumptions NegativeWitnesses.fixed_forward_binop_int_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_backward_binop_float.
Print Assumptions NegativeWitnesses.fixed_backward_binop_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ival_widen_int_float.
Print Assumptions NegativeWitnesses.fixed_ival_widen_int_float_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ival_intersects_bottom.
Print Assumptions NegativeWitnesses.refute_buggy_ival_intersects_nan_unsound.
Print Assumptions NegativeWitnesses.refute_buggy_ival_intersects_signed_zeros.
Print Assumptions NegativeWitnesses.fixed_ival_intersects_satisfies_spec.

(* IntValExt (55 theorems - all discrete) *)
Print Assumptions IntValExt.is_remove_wf.
Print Assumptions IntValExt.is_subdivide_spec.
Print Assumptions IntValExt.join_set_and_itv_wf.
Print Assumptions IntValExt.join_set_and_itv_sound.
Print Assumptions IntValExt.iv_join_v2_wf.
Print Assumptions IntValExt.iv_join_v2_sound.
Print Assumptions IntValExt.iv_join_int_v2_wf.
Print Assumptions IntValExt.iv_join_int_v2_sound.
Print Assumptions IntValExt.iv_diff_if_one_wf.
Print Assumptions IntValExt.iv_diff_if_one_sound.
Print Assumptions IntValExt.iv_backward_comp_int_left_full_wf.
Print Assumptions IntValExt.iv_backward_comp_int_left_full_sound.
Print Assumptions IntValExt.iv_widen_full_wf.
Print Assumptions IntValExt.iv_widen_full_sound.
Print Assumptions IntValExt.iv_cardinal_int_exact.
Print Assumptions IntValExt.iv_intersects_iff.
Print Assumptions IntValExt.iv_link_wf.
Print Assumptions IntValExt.iv_link_sound.
Print Assumptions IntValExt.iv_add_under_wf.
Print Assumptions IntValExt.iv_add_under_sound.
Print Assumptions IntValExt.iv_add_singleton_wf.
Print Assumptions IntValExt.iv_add_singleton_sound.
Print Assumptions IntValExt.iv_neg_wf.
Print Assumptions IntValExt.iv_neg_sound.
Print Assumptions IntValExt.iv_abs_wf.
Print Assumptions IntValExt.iv_abs_sound.
Print Assumptions IntValExt.iv_scale_wf.
Print Assumptions IntValExt.iv_scale_sound.
Print Assumptions IntValExt.iv_scale_div_wf.
Print Assumptions IntValExt.iv_scale_div_sound.
Print Assumptions IntValExt.iv_scale_div_under_wf.
Print Assumptions IntValExt.iv_scale_div_under_sound.
Print Assumptions IntValExt.iv_scale_rem_wf.
Print Assumptions IntValExt.iv_scale_rem_sound.
Print Assumptions IntValExt.iv_subdivide_spec.
Print Assumptions IntValExt.iv_extract_bits_wf.
Print Assumptions IntValExt.iv_extract_bits_sound.
Print Assumptions IntValExt.iv_create_all_values_wf.
Print Assumptions IntValExt.iv_create_all_values_sound.
Print Assumptions IntValExt.iv_all_values_sound.
Print Assumptions IntValExt.iv_complement_under_wf.
Print Assumptions IntValExt.iv_complement_under_sound.
Print Assumptions IntValExt.iv_add_int_v2_wf.
Print Assumptions IntValExt.iv_add_int_v2_sound.
Print Assumptions IntValExt.iv_sub_int_v2_wf.
Print Assumptions IntValExt.iv_sub_int_v2_sound.
Print Assumptions IntValExt.iv_mul_v2_wf.
Print Assumptions IntValExt.iv_mul_v2_sound.
Print Assumptions IntValExt.iv_div_generic_v2_wf.
Print Assumptions IntValExt.iv_div_generic_v2_sound.
Print Assumptions IntValExt.iv_c_rem_v2_wf.
Print Assumptions IntValExt.iv_c_rem_v2_sound.
Print Assumptions IntValExt.iv_shift_aux_v2_wf.
Print Assumptions IntValExt.iv_shift_left_v2_sound.
Print Assumptions IntValExt.iv_shift_right_v2_sound.

(* IntValBitwise (18 theorems - all discrete, incl. 6 CompCert 3.18 bridges) *)
Print Assumptions IntValBitwise.compute_modulo_sound.
Print Assumptions IntValBitwise.compute_bound_sound.
Print Assumptions IntValBitwise.compute_small_set_wf.
Print Assumptions IntValBitwise.compute_small_set_sound.
Print Assumptions IntValBitwise.iv_bitwise_precise_wf.
Print Assumptions IntValBitwise.iv_bitwise_precise_sound.
Print Assumptions IntValBitwise.iv_bitwise_and_precise_wf.
Print Assumptions IntValBitwise.iv_bitwise_and_precise_sound.
Print Assumptions IntValBitwise.iv_bitwise_or_precise_wf.
Print Assumptions IntValBitwise.iv_bitwise_or_precise_sound.
Print Assumptions IntValBitwise.iv_bitwise_xor_precise_wf.
Print Assumptions IntValBitwise.iv_bitwise_xor_precise_sound.
Print Assumptions IntValBitwise.compcert_iv_bitwise_and_unsigned_sound.
Print Assumptions IntValBitwise.compcert_iv_bitwise_and_signed_sound.
Print Assumptions IntValBitwise.compcert_iv_bitwise_or_unsigned_sound.
Print Assumptions IntValBitwise.compcert_iv_bitwise_or_signed_sound.
Print Assumptions IntValBitwise.compcert_iv_bitwise_xor_unsigned_sound.
Print Assumptions IntValBitwise.compcert_iv_bitwise_xor_signed_sound.

(* IvalExt (19 theorems - all discrete, incl. 4 CompCert 3.18 float-bits bridges) *)
Print Assumptions IvalExt.ival_narrow_full_wf.
Print Assumptions IvalExt.ival_narrow_full_sound.
Print Assumptions IvalExt.ival_intersects_v2_exact.
Print Assumptions IvalExt.ival_reinterpret_as_int_v2_wf.
Print Assumptions IvalExt.ival_reinterpret_as_int_v2_sound_int.
Print Assumptions IvalExt.ival_reinterpret_as_int_v2_sound_f32.
Print Assumptions IvalExt.ival_reinterpret_as_int_v2_sound_f64.
Print Assumptions IvalExt.compcert_ival_reinterpret_f32_signed_sound.
Print Assumptions IvalExt.compcert_ival_reinterpret_f32_unsigned_sound.
Print Assumptions IvalExt.compcert_ival_reinterpret_f64_signed_sound.
Print Assumptions IvalExt.compcert_ival_reinterpret_f64_unsigned_sound.
Print Assumptions IvalExt.ival_extract_bits_v2_wf.
Print Assumptions IvalExt.ival_extract_bits_v2_sound_int.
Print Assumptions IvalExt.ival_extract_bits_v2_sound_f32.
Print Assumptions IvalExt.ival_extract_bits_v2_sound_f64.
Print Assumptions IvalExt.ival_subdivide_spec.
Print Assumptions IvalExt.ival_cardinal_zero_or_one_int_iff.
Print Assumptions IvalExt.ival_cardinal_zero_or_one_f32_iff.
Print Assumptions IvalExt.ival_cardinal_zero_or_one_f64_iff.

(* CvalExt (36 theorems - all discrete) *)
Print Assumptions CvalExt.cv_contains_zero_v2_sound_int.
Print Assumptions CvalExt.cv_contains_zero_v2_sound_oob_ptr.
Print Assumptions CvalExt.cv_intersects_v2_exact.
Print Assumptions CvalExt.cv_forward_comp_int_v2_sound_int.
Print Assumptions CvalExt.cv_forward_comp_int_v2_sound_same_ptr.
Print Assumptions CvalExt.cv_diff_if_one_wf.
Print Assumptions CvalExt.cv_diff_if_one_sound_int.
Print Assumptions CvalExt.cv_diff_if_one_sound_ptr.
Print Assumptions CvalExt.cv_backward_comp_int_left_v2_wf.
Print Assumptions CvalExt.cv_backward_comp_int_left_v2_sound_int.
Print Assumptions CvalExt.cv_cast_int_to_int_v2_wf.
Print Assumptions CvalExt.cv_cast_int_to_int_v2_sound_int.
Print Assumptions CvalExt.cv_cast_int_to_int_v2_sound_ptr.
Print Assumptions CvalExt.cv_reinterpret_as_int_v2_wf.
Print Assumptions CvalExt.cv_reinterpret_as_int_v2_sound_int.
Print Assumptions CvalExt.cv_add_untyped_v2_wf.
Print Assumptions CvalExt.cv_add_untyped_v2_sound_int.
Print Assumptions CvalExt.cv_add_untyped_v2_sound_ptr_int.
Print Assumptions CvalExt.cv_add_untyped_under_wf.
Print Assumptions CvalExt.cv_sub_untyped_pointwise_v2_wf.
Print Assumptions CvalExt.cv_sub_untyped_pointwise_v2_sound_same_ptr.
Print Assumptions CvalExt.cv_bitwise_or_v2_wf.
Print Assumptions CvalExt.cv_bitwise_or_v2_sound_int.
Print Assumptions CvalExt.cv_bitwise_and_v2_wf.
Print Assumptions CvalExt.cv_bitwise_and_v2_sound_int.
Print Assumptions CvalExt.cv_bitwise_xor_v2_wf.
Print Assumptions CvalExt.cv_bitwise_xor_v2_sound_int.
Print Assumptions CvalExt.cv_extract_bits_v2_wf.
Print Assumptions CvalExt.cv_extract_bits_v2_sound_int.
Print Assumptions CvalExt.cv_shift_bits_v2_wf.
Print Assumptions CvalExt.cv_shift_bits_v2_sound_int.
Print Assumptions CvalExt.cv_merge_distinct_bits_v2_wf.
Print Assumptions CvalExt.cv_merge_distinct_bits_v2_sound_int.
Print Assumptions CvalExt.cv_all_values_v2_sound.
Print Assumptions CvalExt.cv_anisotropic_cast_v2_wf.
Print Assumptions CvalExt.cv_anisotropic_cast_v2_sound_int.

(* CvalApiExt (8 theorems - all discrete) *)
Print Assumptions CvalApiExt.api_iv_join_v2_sound.
Print Assumptions CvalApiExt.api_iv_bitwise_and_precise_sound.
Print Assumptions CvalApiExt.api_iv_bitwise_or_precise_sound.
Print Assumptions CvalApiExt.api_iv_bitwise_xor_precise_sound.
Print Assumptions CvalApiExt.api_ival_narrow_full_sound.
Print Assumptions CvalApiExt.api_ival_intersects_v2_exact.
Print Assumptions CvalApiExt.api_cv_contains_zero_v2_sound.
Print Assumptions CvalApiExt.api_cv_intersects_v2_exact.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Float_shim Int32 Int64.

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
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

(* Prune unreachable Stdlib Z/Pos/N internal helpers. *)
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "Zarith_shim.z_sub".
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
Extract Inlined Constant Init.Nat.sub => "(fun a b -> let d = a - b in if d < 0 then 0 else d)".
Extract Inlined Constant Init.Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.sub => "(fun a b -> let d = a - b in if d < 0 then 0 else d)".
Extract Inlined Constant Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.ltb => "(<)".
Extract Inlined Constant Nat.div => "(fun a b -> if b = 0 then 0 else a / b)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Z.to_pos => "(fun x -> x)".
Extract Inlined Constant Z.even => "(fun _ -> false)".
Extract Inlined Constant Z.sqrtrem => "(fun a -> (a, a))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even => "(fun _ -> false)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> x)".

(* IEEE-754 float type, rounding modes, and audited Float_shim primitives *)
Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun _ _ _ -> Float_shim.f_nan)" ]
  "(fun _ _ _ _ _ -> Float_shim.f_nan)".

Extract Inductive BinarySingleNaN.mode => "Float_shim.rmode"
  [ "Float_shim.NE"
    "Float_shim.ZR"
    "Float_shim.DN"
    "Float_shim.UP"
    "Float_shim.NA" ].

Extract Inductive FvalFloat.int_round_mode => "int"
  [ "0" "1" "2" "3" ]
  "(fun fFl fCe fTr fRd m -> if m = 0 then fFl () else if m = 1 then fCe () else if m = 2 then fTr () else fRd ())".

Extract Inlined Constant FvalFloat.flt_zero => "(fun _ _ -> Float_shim.f_zero)".
Extract Inlined Constant FvalFloat.flt_inf => "(fun _ _ -> Float_shim.f_inf)".
Extract Inlined Constant FvalFloat.flt_nan => "(fun _ _ -> Float_shim.f_nan)".
Extract Inlined Constant FvalFloat.flt_max_fin => "Float_shim.f_max_fin".
Extract Inlined Constant FvalFloat.flt_min_sub => "Float_shim.f_min_sub".
Extract Inlined Constant FvalFloat.flt_is_nan => "(fun _ _ -> Float_shim.f_is_nan)".
Extract Inlined Constant FvalFloat.flt_is_inf => "(fun _ _ -> Float_shim.f_is_inf)".
Extract Inlined Constant FvalFloat.flt_is_finite => "(fun _ _ -> Float_shim.f_is_finite)".
Extract Inlined Constant FvalFloat.flt_sign => "(fun _ _ -> Float_shim.f_sign)".
Extract Inlined Constant FvalFloat.flt_total_compare => "(fun _ _ -> Float_shim.f_total_compare)".
Extract Inlined Constant FvalFloat.flt_ieee_compare => "(fun _ _ -> Float_shim.f_ieee_compare)".
Extract Inlined Constant FvalFloat.flt_neg => "(fun _ _ -> Float_shim.f_neg)".
Extract Inlined Constant FvalFloat.flt_abs => "(fun _ _ -> Float_shim.f_abs)".
Extract Inlined Constant FvalFloat.flt_next => "Float_shim.f_next".
Extract Inlined Constant FvalFloat.flt_prev => "Float_shim.f_prev".
Extract Inlined Constant FvalFloat.flt_add => "Float_shim.f_add".
Extract Inlined Constant FvalFloat.flt_sub => "Float_shim.f_sub".
Extract Inlined Constant FvalFloat.flt_mul => "Float_shim.f_mul".
Extract Inlined Constant FvalFloat.flt_div => "Float_shim.f_div".
Extract Inlined Constant FvalFloat.flt_sqrt => "Float_shim.f_sqrt".
Extract Inlined Constant FvalFloat.flt_round_integral =>
  "(fun _ _ rm x -> if rm = 0 then Float_shim.f_floor x else if rm = 1 then Float_shim.f_ceil x else if rm = 2 then Float_shim.f_trunc x else Float_shim.f_round x)".
Extract Inlined Constant FvalFloat.flt_floor => "(fun _ _ -> Float_shim.f_floor)".
Extract Inlined Constant FvalFloat.flt_ceil => "(fun _ _ -> Float_shim.f_ceil)".
Extract Inlined Constant FvalFloat.flt_trunc => "(fun _ _ -> Float_shim.f_trunc)".
Extract Inlined Constant FvalFloat.flt_round => "(fun _ _ -> Float_shim.f_round)".
Extract Inlined Constant FvalFloat.flt_conv => "Float_shim.f_conv".
Extract Inlined Constant FvalFloat.flt_of_Z => "Float_shim.f_of_Z".
Extract Inlined Constant FvalFloat.flt_trunc_to_Z => "(fun _ _ -> Float_shim.f_trunc_to_Z)".

(* Inline overflow-free IEEE-754 bit-level conversions & floor/ceil-to-Z
   without modifying zarith_shim.ml or float_shim.ml. *)
Extract Inlined Constant IvalUnified.flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt32_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 32 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int32.shift_left 1l i else 0l in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int32.logor acc bit) in Int32.float_of_bits (go 0 b 0l))".
Extract Inlined Constant IvalUnified.flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt64_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 64 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int64.shift_left 1L i else 0L in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int64.logor acc bit) in Int64.float_of_bits (go 0 b 0L))".
Extract Inlined Constant IvalUnified.flt_floor_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_floor x))".
Extract Inlined Constant IvalUnified.flt_ceil_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_ceil x))".
Extract Inlined Constant FvalBits.fb_flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant FvalBits.fb_flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".

Extraction "cvalue_core_rocq.ml"
  (* Section 1: Unified Ival operations (43 operations) *)
  CvalApi.api_iv_bottom
  CvalApi.api_iv_zero
  CvalApi.api_iv_one
  CvalApi.api_iv_top
  CvalApi.api_iv_inject_singleton
  CvalApi.api_iv_inject_set
  CvalApi.api_iv_inject_range
  CvalApi.api_iv_inject_interval
  CvalApi.api_iv_inject_float32
  CvalApi.api_iv_inject_float64
  CvalApi.api_iv_is_bottom
  CvalApi.api_iv_is_zero
  CvalApi.api_iv_is_int
  CvalApi.api_iv_is_float
  CvalApi.api_iv_contains_zero
  CvalApi.api_iv_contains_non_zero
  CvalApi.api_iv_cardinal_zero_or_one
  CvalApi.api_iv_project_small_set
  CvalApi.api_iv_is_included
  CvalApi.api_iv_join
  CvalApi.api_iv_narrow
  CvalApi.api_iv_widen
  CvalApi.api_iv_add_int
  CvalApi.api_iv_sub_int
  CvalApi.api_iv_mul
  CvalApi.api_iv_div
  CvalApi.api_iv_c_rem
  CvalApi.api_iv_cast_int_to_int
  CvalApi.api_iv_bitwise_and
  CvalApi.api_iv_bitwise_or
  CvalApi.api_iv_bitwise_xor
  CvalApi.api_iv_bitwise_not
  CvalApi.api_iv_shift_left
  CvalApi.api_iv_shift_right
  CvalApi.api_iv_forward_comp_int
  CvalApi.api_iv_backward_comp_int_left
  CvalApi.api_iv_backward_mult_int_left
  CvalApi.api_iv_reinterpret_as_float
  CvalApi.api_iv_reinterpret_as_int
  CvalApi.api_iv_cast_float_to_int
  CvalApi.api_iv_cast_int_to_float
  CvalApi.api_iv_cast_float_to_int_inverse
  CvalApi.api_iv_cast_int_to_float_inverse
  (* Section 2: Cvalue.V operations (48 operations) *)
  CvalApi.api_cv_bottom
  CvalApi.api_cv_top
  CvalApi.api_cv_top_int
  CvalApi.api_cv_singleton_zero
  CvalApi.api_cv_inject_int
  CvalApi.api_cv_inject_ival
  CvalApi.api_cv_inject_float32
  CvalApi.api_cv_inject_float64
  CvalApi.api_cv_inject_ptr
  CvalApi.api_cv_is_bottom
  CvalApi.api_cv_is_arithmetic
  CvalApi.api_cv_is_isotropic
  CvalApi.api_cv_contains_zero
  CvalApi.api_cv_contains_non_zero
  CvalApi.api_cv_cardinal_zero_or_one
  CvalApi.api_cv_may_reach
  CvalApi.api_cv_topify_with_origin
  CvalApi.api_cv_filter_base
  CvalApi.api_cv_remove_escaping_locals
  CvalApi.api_cv_replace_base
  CvalApi.api_cv_is_included
  CvalApi.api_cv_join
  CvalApi.api_cv_narrow
  CvalApi.api_cv_widen
  CvalApi.api_cv_anisotropic_cast
  CvalApi.api_cv_extract_bits
  CvalApi.api_cv_shift_bits
  CvalApi.api_cv_merge_neutral_element
  CvalApi.api_cv_merge_distinct_bits
  CvalApi.api_cv_add_untyped
  CvalApi.api_cv_sub_untyped_pointwise
  CvalApi.api_cv_cast_int_to_int
  CvalApi.api_cv_mul
  CvalApi.api_cv_div
  CvalApi.api_cv_c_rem
  CvalApi.api_cv_shift_left
  CvalApi.api_cv_shift_right
  CvalApi.api_cv_bitwise_and
  CvalApi.api_cv_bitwise_or
  CvalApi.api_cv_bitwise_xor
  CvalApi.api_cv_bitwise_not
  CvalApi.api_cv_forward_comp_int
  CvalApi.api_cv_backward_comp_int_left
  CvalApi.api_cv_backward_comp_float32_left_true
  CvalApi.api_cv_backward_comp_float32_left_false
  CvalApi.api_cv_backward_comp_float64_left_true
  CvalApi.api_cv_backward_comp_float64_left_false
  CvalApi.api_cv_backward_mult_int_left
  (* Section 3: Cvalue_forward & Cvalue_backward operations (15 operations) *)
  CvalApi.api_assume_non_zero
  CvalApi.api_assume_bounded
  CvalApi.api_assume_not_nan
  CvalApi.api_assume_pointer
  CvalApi.api_assume_aligned
  CvalApi.api_assume_comparable
  CvalApi.api_forward_unop
  CvalApi.api_forward_binop_int
  CvalApi.api_forward_binop_float
  CvalApi.api_forward_cast
  CvalApi.api_rewrap_integer
  CvalApi.api_reinterpret
  CvalApi.api_backward_unop
  CvalApi.api_backward_binop
  CvalApi.api_backward_cast
  (* Section 4: Wave 2 extended Int_val operations (33 operations) *)
  CvalApiExt.api_iv_join_v2
  CvalApiExt.api_iv_join_int_v2
  CvalApiExt.api_iv_diff_if_one
  CvalApiExt.api_iv_diff
  CvalApiExt.api_iv_backward_comp_int_left_full
  CvalApiExt.api_iv_widen_full
  CvalApiExt.api_iv_cardinal
  CvalApiExt.api_iv_intersects
  CvalApiExt.api_iv_link
  CvalApiExt.api_iv_add_under
  CvalApiExt.api_iv_add_singleton
  CvalApiExt.api_iv_neg
  CvalApiExt.api_iv_abs
  CvalApiExt.api_iv_scale
  CvalApiExt.api_iv_scale_div
  CvalApiExt.api_iv_scale_div_under
  CvalApiExt.api_iv_scale_rem
  CvalApiExt.api_iv_subdivide
  CvalApiExt.api_iv_extract_bits
  CvalApiExt.api_iv_create_all_values
  CvalApiExt.api_iv_all_values
  CvalApiExt.api_iv_complement_under
  CvalApiExt.api_iv_add_int_v2
  CvalApiExt.api_iv_sub_int_v2
  CvalApiExt.api_iv_mul_v2
  CvalApiExt.api_iv_div_v2
  CvalApiExt.api_iv_ediv_v2
  CvalApiExt.api_iv_c_rem_v2
  CvalApiExt.api_iv_shift_left_v2
  CvalApiExt.api_iv_shift_right_v2
  CvalApiExt.api_iv_bitwise_and_precise
  CvalApiExt.api_iv_bitwise_or_precise
  CvalApiExt.api_iv_bitwise_xor_precise
  (* Section 5: Wave 2 extended Ival operations (7 operations) *)
  CvalApiExt.api_ival_narrow_full
  CvalApiExt.api_ival_intersects_v2
  CvalApiExt.api_ival_reinterpret_as_int_v2
  CvalApiExt.api_ival_extract_bits_v2
  CvalApiExt.api_ival_subdivide
  CvalApiExt.api_ival_cardinal
  CvalApiExt.api_ival_cardinal_zero_or_one
  (* Section 6: Wave 2 extended Cvalue.V operations (19 operations) *)
  CvalApiExt.api_cv_contains_zero_v2
  CvalApiExt.api_cv_cardinal_zero_or_one_v2
  CvalApiExt.api_cv_intersects_v2
  CvalApiExt.api_cv_forward_comp_int_v2
  CvalApiExt.api_cv_diff_if_one
  CvalApiExt.api_cv_backward_comp_int_left_v2
  CvalApiExt.api_cv_cast_int_to_int_v2
  CvalApiExt.api_cv_reinterpret_as_int_v2
  CvalApiExt.api_cv_add_untyped_v2
  CvalApiExt.api_cv_add_untyped_under
  CvalApiExt.api_cv_sub_untyped_pointwise_v2
  CvalApiExt.api_cv_bitwise_or_v2
  CvalApiExt.api_cv_bitwise_and_v2
  CvalApiExt.api_cv_bitwise_xor_v2
  CvalApiExt.api_cv_extract_bits_v2
  CvalApiExt.api_cv_shift_bits_v2
  CvalApiExt.api_cv_merge_distinct_bits_v2
  CvalApiExt.api_cv_all_values_v2
  CvalApiExt.api_cv_anisotropic_cast_v2.
