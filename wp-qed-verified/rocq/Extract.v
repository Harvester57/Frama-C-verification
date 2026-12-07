From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From WpQedVerified Require
  QedCore WpArith WpBitwise WpFloat WpMemory WpQedApi
  WpQedCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of WpQed_core (353 theorems).        *)
(** QedCore (22), WpArith (14), WpBitwise (38), WpFloat (75), WpMemory (90),  *)
(** WpQedApi (5), WpQedCompCertBridge (41), NegativeWitnesses (68).           *)
(** ========================================================================= *)

(* QedCore (22 theorems) *)
Print Assumptions QedCore.qed_not_sound.
Print Assumptions QedCore.qed_and_sound.
Print Assumptions QedCore.qed_or_sound.
Print Assumptions QedCore.qed_imply_sound.
Print Assumptions QedCore.qed_if_sound.
Print Assumptions QedCore.qed_consequence_sound.
Print Assumptions QedCore.qed_times_sound.
Print Assumptions QedCore.qed_add_sound.
Print Assumptions QedCore.qed_sub_sound.
Print Assumptions QedCore.qed_mul_sound.
Print Assumptions QedCore.qed_div_sound.
Print Assumptions QedCore.qed_mod_sound.
Print Assumptions QedCore.qed_gcd_cong_eq_sound.
Print Assumptions QedCore.qed_gcd_cong_lt_sound.
Print Assumptions QedCore.qed_ratio_max_le_sound.
Print Assumptions QedCore.qed_ratio_min_le_sound.
Print Assumptions QedCore.qed_aget_sound.
Print Assumptions QedCore.qed_aset_sound.
Print Assumptions QedCore.qed_eq_acst_aset_sound.
Print Assumptions QedCore.qed_subst_int_sound.
Print Assumptions QedCore.qed_subst_arr_sound.
Print Assumptions QedCore.qed_subst_bool_sound.

(* WpArith (14 theorems) *)
Print Assumptions WpArith.to_cint_in_range.
Print Assumptions WpArith.to_cint_is_cint.
Print Assumptions WpArith.to_cint_idempotent.
Print Assumptions WpArith.simplify_range_comp_sound.
Print Assumptions WpArith.simplify_f_to_bounds_sound.
Print Assumptions WpArith.simplify_leq_lo_sound.
Print Assumptions WpArith.simplify_leq_hi_sound.
Print Assumptions WpArith.simplify_is_cint_bounds_sound.
Print Assumptions WpArith.cint_downcast_bool_sound.
Print Assumptions WpArith.cint_cdiv_cmod_euclid.
Print Assumptions WpArith.cmath_iabs_nonneg.
Print Assumptions WpArith.cmath_abs_eq_neg_sound.
Print Assumptions WpArith.cmath_abs_leq_zero_sound.
Print Assumptions WpArith.cmath_pow_simp_sound.

(* WpBitwise (38 theorems) *)
Print Assumptions WpBitwise.smp_cmp_with_lsl_sound.
Print Assumptions WpBitwise.smp_bitk_lsr_sound.
Print Assumptions WpBitwise.smp_bitk_lsl_sound.
Print Assumptions WpBitwise.smp_bitk_power2_sound.
Print Assumptions WpBitwise.smp_bitk_lnot_sound.
Print Assumptions WpBitwise.smp_bitk_land_sound.
Print Assumptions WpBitwise.smp_bitk_lor_sound.
Print Assumptions WpBitwise.smp_bitk_lxor_sound.
Print Assumptions WpBitwise.smp_eq_with_lsl_cst_sound.
Print Assumptions WpBitwise.smp_shift_lsl_safe_sound.
Print Assumptions WpBitwise.smp_shift_lsr_safe_sound.
Print Assumptions WpBitwise.smp_eq_with_land_mask_sound.
Print Assumptions WpBitwise.smp_leq_with_land_sound.
Print Assumptions WpBitwise.smp_leq_with_lsr_lo_sound.
Print Assumptions WpBitwise.smp_leq_with_lsr_hi_sound.
Print Assumptions WpBitwise.smp_eq_with_lsr_sound.
Print Assumptions WpBitwise.to_uint_land_rewrite_sound.
Print Assumptions WpBitwise.is_uint_land_sound.
Print Assumptions WpBitwise.to_uint_land_absorb_l_sound.
Print Assumptions WpBitwise.to_uint_lor_rewrite_sound.
Print Assumptions WpBitwise.to_uint_lnot_rewrite_sound.
Print Assumptions WpBitwise.is_uint_lor_rewrite_sound.
Print Assumptions WpBitwise.tac_bitrange_land_leq_sound.
Print Assumptions WpBitwise.mask_top_wf.
Print Assumptions WpBitwise.mask_const_wf.
Print Assumptions WpBitwise.mask_lnot_wf.
Print Assumptions WpBitwise.mask_land_wf.
Print Assumptions WpBitwise.mask_lor_wf.
Print Assumptions WpBitwise.mask_lxor_wf.
Print Assumptions WpBitwise.mask_to_uint_wf.
Print Assumptions WpBitwise.mask_top_sound.
Print Assumptions WpBitwise.mask_const_sound.
Print Assumptions WpBitwise.mask_lnot_sound.
Print Assumptions WpBitwise.mask_land_sound.
Print Assumptions WpBitwise.mask_lor_sound.
Print Assumptions WpBitwise.mask_lxor_sound.
Print Assumptions WpBitwise.mask_to_uint_sound.
Print Assumptions WpBitwise.mask_bittest_sound.

(* WpFloat (75 theorems) *)
Print Assumptions WpFloat.bits_of_f32_range.
Print Assumptions WpFloat.bits_of_f64_range.
Print Assumptions WpFloat.f32_of_bits_of_f32.
Print Assumptions WpFloat.f64_of_bits_of_f64.
Print Assumptions WpFloat.bits_of_f32_of_bits_non_nan.
Print Assumptions WpFloat.bits_of_f64_of_bits_non_nan.
Print Assumptions WpFloat.bits_of_f32_special_values.
Print Assumptions WpFloat.f32_classify_partition.
Print Assumptions WpFloat.f64_classify_partition.
Print Assumptions WpFloat.f32_is_zero_spec.
Print Assumptions WpFloat.f64_is_zero_spec.
Print Assumptions WpFloat.f32_is_zero_B2R.
Print Assumptions WpFloat.f32_is_neg_zero_spec.
Print Assumptions WpFloat.f32_is_pos_zero_spec.
Print Assumptions WpFloat.f64_is_neg_zero_spec.
Print Assumptions WpFloat.f32_feq_nan.
Print Assumptions WpFloat.f32_feq_zeros.
Print Assumptions WpFloat.f32_feq_finite_B2R.
Print Assumptions WpFloat.cfloat_f32_neg_pos_zero.
Print Assumptions WpFloat.cfloat_f32_neg_neg_zero.
Print Assumptions WpFloat.cfloat_f32_neg_involutive.
Print Assumptions WpFloat.cfloat_f32_neg_B2R.
Print Assumptions WpFloat.cfloat_f32_mul_neg_one_pos_zero.
Print Assumptions WpFloat.cfloat_f32_div_one_neg_zero.
Print Assumptions WpFloat.cfloat_f32_div_one_neg_zero_upstream.
Print Assumptions WpFloat.cfloat_f32_fold_upstream_disagrees_div.
Print Assumptions WpFloat.cfloat_f32_nan_propagates.
Print Assumptions WpFloat.cfloat_f32_add_correct.
Print Assumptions WpFloat.cfloat_f32_sub_correct.
Print Assumptions WpFloat.cfloat_f32_mul_correct.
Print Assumptions WpFloat.cfloat_f32_div_correct.
Print Assumptions WpFloat.cfloat_f64_add_correct.
Print Assumptions WpFloat.cfloat_f64_mul_correct.
Print Assumptions WpFloat.cfloat_f64_div_correct.
Print Assumptions WpFloat.cfloat_round_of_real_f32_rejects_special.
Print Assumptions WpFloat.cfloat_round_of_real_f32_neg_zero.
Print Assumptions WpFloat.cfloat_round_of_real_f32_exact_id.
Print Assumptions WpFloat.cfloat_round_of_real_f32_sound.
Print Assumptions WpFloat.cfloat_round_of_real_f64_sound.
Print Assumptions WpFloat.cfloat_round_of_real_f32_upstream_unsound.
Print Assumptions WpFloat.f32_threshold_constants.
Print Assumptions WpFloat.cfloat_of_Z_mode_correct.
Print Assumptions WpFloat.cfloat_of_Z_rne_gap_finite.
Print Assumptions WpFloat.cfloat_of_Z_rne_just_below_threshold_finite.
Print Assumptions WpFloat.cfloat_of_Z_rne_threshold_inf.
Print Assumptions WpFloat.cfloat_of_Z_rne_overflow_iff.
Print Assumptions WpFloat.cfloat_of_Z_rtz_always_finite.
Print Assumptions WpFloat.cfloat_of_Z_rtz_2p128.
Print Assumptions WpFloat.cfloat_of_Z_rtn_2p128.
Print Assumptions WpFloat.cfloat_of_Z_rtp_neg_2p128.
Print Assumptions WpFloat.cfloat_mlw_overflow_upstream_wrong_on_gap.
Print Assumptions WpFloat.cfloat_mlw_rtz_upstream_wrong_on_2p128.
Print Assumptions WpFloat.cfloat_sign_f32_none_iff.
Print Assumptions WpFloat.cfloat_sign_f64_none_iff.
Print Assumptions WpFloat.cfloat_sign_f32_special_values.
Print Assumptions WpFloat.cfloat_sign_f32_neg_flips.
Print Assumptions WpFloat.cfloat_sign_f32_finite_B2R.
Print Assumptions WpFloat.cfloat_sign_f32_upstream_nan_contradiction.
Print Assumptions WpFloat.cfloat_f32_to_bool_spec.
Print Assumptions WpFloat.cfloat_f32_to_bool_false_iff.
Print Assumptions WpFloat.cfloat_f32_to_bool_special_values.
Print Assumptions WpFloat.cfloat_f32_to_bool_finite_nonzero.
Print Assumptions WpFloat.cfloat_f32_to_bool_struct_upstream_wrong_neg_zero.
Print Assumptions WpFloat.cfloat_f32_to_f64_exact.
Print Assumptions WpFloat.cfloat_f64_to_f32_correct.
Print Assumptions WpFloat.cfloat_f64_to_f32_f32_to_f64_id.
Print Assumptions WpFloat.cfloat_z_to_f32_double_rounding_disagrees.
Print Assumptions WpFloat.membytes_int_of_f32_range.
Print Assumptions WpFloat.membytes_int_of_f64_range.
Print Assumptions WpFloat.membytes_f32_roundtrip_float.
Print Assumptions WpFloat.membytes_f64_roundtrip_float.
Print Assumptions WpFloat.membytes_f32_of_int_oob.
Print Assumptions WpFloat.membytes_f32_roundtrip_int_non_nan.
Print Assumptions WpFloat.membytes_codec_upstream_oob_breaks_roundtrip.
Print Assumptions WpFloat.membytes_upstream_axioms_inconsistent.

(* WpMemory (90 theorems) *)
Print Assumptions WpMemory.addr_shift_0.
Print Assumptions WpMemory.addr_shift_add.
Print Assumptions WpMemory.addr_eqb_spec.
Print Assumptions WpMemory.addr_eqb_false_iff.
Print Assumptions WpMemory.addr_eqb_refl.
Print Assumptions WpMemory.r_eq_shift_sound_complete.
Print Assumptions WpMemory.r_eq_shift_same_base.
Print Assumptions WpMemory.valid_rd_spec.
Print Assumptions WpMemory.valid_rw_spec.
Print Assumptions WpMemory.valid_obj_spec.
Print Assumptions WpMemory.valid_rw_implies_rd.
Print Assumptions WpMemory.valid_rw_const_false.
Print Assumptions WpMemory.valid_obj_sound_cells.
Print Assumptions WpMemory.valid_rd_not_invalid.
Print Assumptions WpMemory.r_invalid_spec.
Print Assumptions WpMemory.r_separated_sym.
Print Assumptions WpMemory.r_separated_spec.
Print Assumptions WpMemory.r_included_spec.
Print Assumptions WpMemory.r_included_refl.
Print Assumptions WpMemory.r_included_trans.
Print Assumptions WpMemory.r_included_valid_rd.
Print Assumptions WpMemory.r_included_valid_rw.
Print Assumptions WpMemory.r_included_separated.
Print Assumptions WpMemory.valid_obj_upstream_unsound.
Print Assumptions WpMemory.memaddr_range_of_rseg_sound.
Print Assumptions WpMemory.memaddr_range_upstream_unsound_semi_inf.
Print Assumptions WpMemory.memaddr_range_upstream_unsound_closed.
Print Assumptions WpMemory.range_included_sound_complete.
Print Assumptions WpMemory.memvar_included_delta_upstream_unsound_none.
Print Assumptions WpMemory.memvar_included_delta_upstream_incomplete_empty.
Print Assumptions WpMemory.int_of_addr_trunc_bounds.
Print Assumptions WpMemory.int_of_addr_of_int_trunc.
Print Assumptions WpMemory.int_of_addr_trunc_in_range.
Print Assumptions WpMemory.int_of_addr_upstream_unsound.
Print Assumptions WpMemory.chunk_eqb_spec.
Print Assumptions WpMemory.chunk_eqb_refl.
Print Assumptions WpMemory.chunk_rank_injective.
Print Assumptions WpMemory.chunk_rank_bounds.
Print Assumptions WpMemory.chunk_rank_upstream_collision.
Print Assumptions WpMemory.tm_read_write_same.
Print Assumptions WpMemory.tm_read_write_other.
Print Assumptions WpMemory.r_get_memcpy_sep.
Print Assumptions WpMemory.r_get_memcpy_in.
Print Assumptions WpMemory.r_eqmem_0.
Print Assumptions WpMemory.r_eqmem_1.
Print Assumptions WpMemory.tm_eqmem_refl.
Print Assumptions WpMemory.tm_eqmem_sym.
Print Assumptions WpMemory.tm_eqmem_trans.
Print Assumptions WpMemory.tm_eqmem_included.
Print Assumptions WpMemory.tm_eqmem_write_sep.
Print Assumptions WpMemory.tm_havoc_sep.
Print Assumptions WpMemory.tm_havoc_eqmem_sep.
Print Assumptions WpMemory.tm_memcpy_eqmem_sep.
Print Assumptions WpMemory.memloader_2d_get_in_bounds.
Print Assumptions WpMemory.memloader_2d_get_oob.
Print Assumptions WpMemory.memloader_2d_get_framed.
Print Assumptions WpMemory.memloader_2d_get_rev_upstream_unsound.
Print Assumptions WpMemory.memloader_oob_get_upstream_violates_framed.
Print Assumptions WpMemory.field_layout_eqb_spec.
Print Assumptions WpMemory.layout_fits_sound.
Print Assumptions WpMemory.option_chunk_eqb_spec.
Print Assumptions WpMemory.layout_fits_typed_sound.
Print Assumptions WpMemory.layout_fits_upstream_unsound_padding_and_ptr.
Print Assumptions WpMemory.cstring_char_val_signed_bounds.
Print Assumptions WpMemory.cstring_char_val_unsigned_bounds.
Print Assumptions WpMemory.cstring_char_val_mod_256.
Print Assumptions WpMemory.cstring_char_val_upstream_violates_sint8.
Print Assumptions WpMemory.usage_cup_comm.
Print Assumptions WpMemory.usage_cup_assoc.
Print Assumptions WpMemory.usage_cup_idem.
Print Assumptions WpMemory.usage_cup_lub.
Print Assumptions WpMemory.refusage_param_sound.
Print Assumptions WpMemory.refusage_param_monotone.
Print Assumptions WpMemory.refusage_param_upstream_unsound.
Print Assumptions WpMemory.memvar_range_check_2d_sound.
Print Assumptions WpMemory.memvar_range_check_2d_upstream_unsound.
Print Assumptions WpMemory.memvar_loc_lt_sound.
Print Assumptions WpMemory.memvar_loc_lt_upstream_contradiction.
Print Assumptions WpMemory.memvar_loc_eq_nullable_sound.
Print Assumptions WpMemory.memvar_loc_eq_nullable_upstream_unsound.
Print Assumptions WpMemory.memvar_cref_initialized_sound.
Print Assumptions WpMemory.memvar_cref_initialized_upstream_unsound.
Print Assumptions WpMemory.memvar_valid_base_sound.
Print Assumptions WpMemory.memvar_valid_base_upstream_unsound_const_local.
Print Assumptions WpMemory.sth_read_write_same_chunk.
Print Assumptions WpMemory.sth_read_write_diff_chunk.
Print Assumptions WpMemory.typed_cast_sound_spec.
Print Assumptions WpMemory.typed_cast_read_after_write_sound.
Print Assumptions WpMemory.bh_write_u32_read_s32_small.
Print Assumptions WpMemory.typed_cast_unsafe_read_after_write_upstream_unsound.

(* WpQedApi (5 theorems) *)
Print Assumptions WpQedApi.api_op_counts_consistent.
Print Assumptions WpQedApi.api_cint_downcast_bool_vs_upstream.
Print Assumptions WpQedApi.api_f32_neg_zero_preserved.
Print Assumptions WpQedApi.api_typed_cast_u32_s32_diverges.
Print Assumptions WpQedApi.api_memvar_const_local_vs_upstream.

(* WpQedCompCertBridge (41 theorems) *)
Print Assumptions WpQedCompCertBridge.bridge_to_cint_uint32.
Print Assumptions WpQedCompCertBridge.bridge_to_cint_sint32.
Print Assumptions WpQedCompCertBridge.bridge_to_cint_uint64.
Print Assumptions WpQedCompCertBridge.bridge_to_cint_sint64.
Print Assumptions WpQedCompCertBridge.bridge_to_cint_uint8.
Print Assumptions WpQedCompCertBridge.bridge_to_cint_sint8.
Print Assumptions WpQedCompCertBridge.bridge_sem_cast_cbool.
Print Assumptions WpQedCompCertBridge.bridge_cint_downcast_cbool.
Print Assumptions WpQedCompCertBridge.bridge_cint_cdiv_cmod_signed.
Print Assumptions WpQedCompCertBridge.bridge_cint_cdiv_cmod_unsigned.
Print Assumptions WpQedCompCertBridge.bridge_simplify_range_comp_sem_cast.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_add.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_div_mod.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_cast_bool.
Print Assumptions WpQedCompCertBridge.bridge_bitwise_int32_unsigned.
Print Assumptions WpQedCompCertBridge.bridge_bitwise_int32_signed.
Print Assumptions WpQedCompCertBridge.bridge_to_uint32_lnot.
Print Assumptions WpQedCompCertBridge.bridge_shift_int32.
Print Assumptions WpQedCompCertBridge.bridge_shift_int64.
Print Assumptions WpQedCompCertBridge.bridge_cop_sem_shift.
Print Assumptions WpQedCompCertBridge.bridge_smp_cmp_with_lsl.
Print Assumptions WpQedCompCertBridge.bridge_smp_leq_with_lsr.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_bitwise.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_shifts.
Print Assumptions WpQedCompCertBridge.bridge_f32_bool_val.
Print Assumptions WpQedCompCertBridge.bridge_f32_bool_val_special.
Print Assumptions WpQedCompCertBridge.bridge_f32_ops.
Print Assumptions WpQedCompCertBridge.bridge_f32_f64_conv.
Print Assumptions WpQedCompCertBridge.bridge_membytes_f32_bits.
Print Assumptions WpQedCompCertBridge.bridge_membytes_f64_bits.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_f32_add_div.
Print Assumptions WpQedCompCertBridge.bridge_clight_eval_f32_div_one_neg_zero.
Print Assumptions WpQedCompCertBridge.bridge_valid_rw_compcert.
Print Assumptions WpQedCompCertBridge.bridge_r_separated_disjoint.
Print Assumptions WpQedCompCertBridge.bridge_r_separated_load_store_other.
Print Assumptions WpQedCompCertBridge.bridge_tm_write_compcert.
Print Assumptions WpQedCompCertBridge.bridge_memloader_2d_get_compcert.
Print Assumptions WpQedCompCertBridge.bridge_layout_fits_compcert.
Print Assumptions WpQedCompCertBridge.bridge_typed_cast_u32_s32_alias_compcert.
Print Assumptions WpQedCompCertBridge.bridge_typed_ref_sassign_preserves_lifted.
Print Assumptions WpQedCompCertBridge.bridge_clight_sequence_assign_ifthenelse_qed_guard.

(* NegativeWitnesses (68 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_qed_acst_aset_eq.
Print Assumptions NegativeWitnesses.fixed_qed_acst_aset_eq_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_qed_consequence_or_imply.
Print Assumptions NegativeWitnesses.fixed_qed_consequence_or_imply_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_qed_acst_subst_alpha.
Print Assumptions NegativeWitnesses.fixed_qed_acst_subst_alpha_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cmath_pow_nonpos.
Print Assumptions NegativeWitnesses.fixed_cmath_pow_nonpos_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cint_bool_downcast.
Print Assumptions NegativeWitnesses.fixed_cint_bool_downcast_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cint_lsl_cmp_nonzero.
Print Assumptions NegativeWitnesses.fixed_cint_lsl_cmp_nonzero_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cint_bittest_neg_k.
Print Assumptions NegativeWitnesses.fixed_cint_bittest_neg_k_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cint_lsl_cst_unconstrained_shift.
Print Assumptions NegativeWitnesses.fixed_cint_lsl_cst_unconstrained_shift_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cint_shift_overflow_crash.
Print Assumptions NegativeWitnesses.fixed_cint_shift_overflow_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_tac_bitrange_land_leq.
Print Assumptions NegativeWitnesses.fixed_tac_bitrange_land_leq_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_neg_zero_fold.
Print Assumptions NegativeWitnesses.fixed_cfloat_neg_zero_fold_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_round_of_real_uncond.
Print Assumptions NegativeWitnesses.fixed_cfloat_round_of_real_uncond_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_mlw_conv_overflow_inconsistent.
Print Assumptions NegativeWitnesses.fixed_cfloat_mlw_conv_overflow_inconsistent_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_mlw_sign_nan_false.
Print Assumptions NegativeWitnesses.fixed_cfloat_mlw_sign_nan_false_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_mlw_round_rtz_overflow.
Print Assumptions NegativeWitnesses.fixed_cfloat_mlw_round_rtz_overflow_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_bool_struct_neg_zero.
Print Assumptions NegativeWitnesses.fixed_cfloat_bool_struct_neg_zero_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cfloat_double_rounding.
Print Assumptions NegativeWitnesses.fixed_cfloat_double_rounding_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_membytes_float_codec_false.
Print Assumptions NegativeWitnesses.fixed_membytes_float_codec_false_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memloader_2d_index_reversal.
Print Assumptions NegativeWitnesses.fixed_memloader_2d_index_reversal_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memloader_oob_vs_framed.
Print Assumptions NegativeWitnesses.fixed_memloader_oob_vs_framed_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memtyped_chunk_rank_u128_f32.
Print Assumptions NegativeWitnesses.fixed_memtyped_chunk_rank_u128_f32_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memaddr_range_drop_offset.
Print Assumptions NegativeWitnesses.fixed_memaddr_range_drop_offset_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memvar_included_none_empty.
Print Assumptions NegativeWitnesses.fixed_memvar_included_none_empty_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memvar_2d_range_check.
Print Assumptions NegativeWitnesses.fixed_memvar_2d_range_check_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memvar_loc_compare_lt.
Print Assumptions NegativeWitnesses.fixed_memvar_loc_compare_lt_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memvar_loc_compare_nullable.
Print Assumptions NegativeWitnesses.fixed_memvar_loc_compare_nullable_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memvar_cref_always_initialized.
Print Assumptions NegativeWitnesses.fixed_memvar_cref_always_initialized_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_refusage_byaddr_escape.
Print Assumptions NegativeWitnesses.fixed_refusage_byaddr_escape_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memtyped_obj_drops_len.
Print Assumptions NegativeWitnesses.fixed_memtyped_obj_drops_len_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memvar_const_local_valid.
Print Assumptions NegativeWitnesses.fixed_memvar_const_local_valid_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memtyped_layout_fits_padding_ptr.
Print Assumptions NegativeWitnesses.fixed_memtyped_layout_fits_padding_ptr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memtyped_cast_type_pun.
Print Assumptions NegativeWitnesses.fixed_memtyped_cast_type_pun_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memaddr_int_of_addr_trunc.
Print Assumptions NegativeWitnesses.fixed_memaddr_int_of_addr_trunc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cstring_signed_char_false.
Print Assumptions NegativeWitnesses.fixed_cstring_signed_char_false_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives (semantically faithful)  *)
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

(* WP_QED_CORE: 148 operations (111 verified + 37 _upstream). *)
Extraction "wp_qed_core_rocq.ml"
  (* QedCore: 23 ops *)
  WpQedApi.api_qed_not
  WpQedApi.api_qed_and
  WpQedApi.api_qed_or
  WpQedApi.api_qed_imply
  WpQedApi.api_qed_if
  WpQedApi.api_qed_consequence
  WpQedApi.api_qed_consequence_upstream
  WpQedApi.api_qed_add
  WpQedApi.api_qed_sub
  WpQedApi.api_qed_mul
  WpQedApi.api_qed_times
  WpQedApi.api_qed_div
  WpQedApi.api_qed_mod
  WpQedApi.api_qed_gcd_cong_eq
  WpQedApi.api_qed_gcd_cong_lt
  WpQedApi.api_qed_ratio_max_le
  WpQedApi.api_qed_ratio_min_le
  WpQedApi.api_qed_aget
  WpQedApi.api_qed_aset
  WpQedApi.api_qed_eq_acst_aset
  WpQedApi.api_qed_eq_acst_aset_upstream
  WpQedApi.api_qed_subst_arr
  WpQedApi.api_qed_subst_arr_upstream
  (* WpArith: 17 ops *)
  WpQedApi.api_cint_min
  WpQedApi.api_cint_max
  WpQedApi.api_is_cint
  WpQedApi.api_to_cint
  WpQedApi.api_simplify_range_comp
  WpQedApi.api_simplify_f_to_bounds
  WpQedApi.api_simplify_leq_lo
  WpQedApi.api_simplify_leq_hi
  WpQedApi.api_simplify_is_cint_bounds
  WpQedApi.api_cint_downcast
  WpQedApi.api_cint_downcast_upstream
  WpQedApi.api_cint_overflow
  WpQedApi.api_cint_cdiv
  WpQedApi.api_cint_cmod
  WpQedApi.api_cmath_iabs
  WpQedApi.api_cmath_pow_simp
  WpQedApi.api_cmath_pow_simp_upstream
  (* WpBitwise: 36 ops *)
  WpQedApi.api_z_lnot
  WpQedApi.api_z_land
  WpQedApi.api_z_lor
  WpQedApi.api_z_lxor
  WpQedApi.api_to_uint
  WpQedApi.api_is_uint
  WpQedApi.api_smp_cmp_with_lsl
  WpQedApi.api_smp_cmp_with_lsl_upstream
  WpQedApi.api_smp_bitk_lsr
  WpQedApi.api_smp_bitk_lsr_upstream
  WpQedApi.api_smp_bitk_lsl
  WpQedApi.api_smp_bitk_lsl_upstream
  WpQedApi.api_smp_bitk_power2
  WpQedApi.api_smp_bitk_power2_upstream
  WpQedApi.api_smp_eq_with_lsl_cst
  WpQedApi.api_smp_eq_with_lsl_cst_upstream
  WpQedApi.api_smp_shift_lsl
  WpQedApi.api_smp_shift_lsr
  WpQedApi.api_smp_shift_lsl_upstream
  WpQedApi.api_smp_eq_with_land_mask
  WpQedApi.api_smp_leq_with_land
  WpQedApi.api_smp_leq_with_lsr_lo
  WpQedApi.api_smp_leq_with_lsr_hi
  WpQedApi.api_smp_eq_with_lsr
  WpQedApi.api_to_uint_land
  WpQedApi.api_to_uint_lor
  WpQedApi.api_to_uint_lnot
  WpQedApi.api_is_uint_lor
  WpQedApi.api_tac_bitrange_land_leq
  WpQedApi.api_tac_bitrange_land_leq_upstream
  WpQedApi.api_mask_lnot
  WpQedApi.api_mask_land
  WpQedApi.api_mask_lor
  WpQedApi.api_mask_lxor
  WpQedApi.api_mask_to_uint
  WpQedApi.api_mask_bittest
  (* WpFloat: 30 ops *)
  WpQedApi.api_f32_is_finite
  WpQedApi.api_f32_is_nan
  WpQedApi.api_f32_is_inf
  WpQedApi.api_f32_is_neg_zero
  WpQedApi.api_f32_feq
  WpQedApi.api_f32_neg
  WpQedApi.api_f32_add
  WpQedApi.api_f32_sub
  WpQedApi.api_f32_mul
  WpQedApi.api_f32_div
  WpQedApi.api_f32_fold_upstream
  WpQedApi.api_f32_round_of_real
  WpQedApi.api_f32_round_of_real_upstream
  WpQedApi.api_f32_of_Z_rne
  WpQedApi.api_f32_of_Z_rtz
  WpQedApi.api_f32_of_Z_rtn
  WpQedApi.api_f32_of_Z_rtp
  WpQedApi.api_f32_mlw_overflow_upstream
  WpQedApi.api_f32_mlw_rtz_upstream
  WpQedApi.api_f32_sign
  WpQedApi.api_f32_sign_upstream
  WpQedApi.api_f32_to_bool
  WpQedApi.api_f32_to_bool_upstream
  WpQedApi.api_f32_to_f64
  WpQedApi.api_f64_to_f32
  WpQedApi.api_z_to_f32_single
  WpQedApi.api_z_to_f32_double_upstream
  WpQedApi.api_membytes_f32_of_int
  WpQedApi.api_membytes_int_of_f32
  WpQedApi.api_membytes_codec_upstream
  (* WpMemory: 42 ops *)
  WpQedApi.api_addr_shift
  WpQedApi.api_r_eq_shift
  WpQedApi.api_valid_rd
  WpQedApi.api_valid_rw
  WpQedApi.api_valid_obj
  WpQedApi.api_valid_obj_upstream
  WpQedApi.api_r_invalid
  WpQedApi.api_r_separated
  WpQedApi.api_r_included
  WpQedApi.api_memaddr_range
  WpQedApi.api_memaddr_range_upstream
  WpQedApi.api_range_included
  WpQedApi.api_memvar_included_delta_upstream
  WpQedApi.api_addr_of_int_trunc
  WpQedApi.api_int_of_addr_trunc
  WpQedApi.api_int_of_addr_upstream
  WpQedApi.api_chunk_rank
  WpQedApi.api_chunk_rank_upstream
  WpQedApi.api_memloader_2d_get
  WpQedApi.api_memloader_2d_get_rev_upstream
  WpQedApi.api_memloader_oob_get_upstream
  WpQedApi.api_layout_fits
  WpQedApi.api_layout_fits_upstream
  WpQedApi.api_layout_fits_typed
  WpQedApi.api_layout_fits_typed_upstream
  WpQedApi.api_cstring_char_val
  WpQedApi.api_cstring_char_val_upstream
  WpQedApi.api_refusage_param
  WpQedApi.api_refusage_param_upstream
  WpQedApi.api_memvar_range_check_2d
  WpQedApi.api_memvar_range_check_2d_upstream
  WpQedApi.api_memvar_loc_lt
  WpQedApi.api_memvar_loc_lt_upstream
  WpQedApi.api_memvar_loc_eq_nullable
  WpQedApi.api_memvar_loc_eq_nullable_upstream
  WpQedApi.api_memvar_cref_init
  WpQedApi.api_memvar_cref_init_upstream
  WpQedApi.api_memvar_valid_base
  WpQedApi.api_memvar_valid_base_upstream
  WpQedApi.api_typed_cast_sound
  WpQedApi.api_typed_cast_unsafe_upstream
  WpQedApi.api_byte_heap_u32_to_s32.
