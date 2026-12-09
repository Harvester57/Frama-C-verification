From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice HptSet.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From OctagonsVerified Require Import
  OctTypes OctDiamond OctLattice OctTransfer OctCexp OctApi OctCompCertBridge
  NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: 100% of top-level well-formedness, soundness, and negative   *)
(** witness theorems across OctDiamond (71), OctLattice (39),                 *)
(** OctTransfer (25), OctCexp (14), OctApi (17), OctCompCertBridge (54), and  *)
(** NegativeWitnesses (8) = 228 theorems total.                               *)
(** Discrete Int/Int64/Vint/Vlong and NegativeWitnesses theorems MUST print   *)
(** "Closed under the global context".                                        *)
(** Float/Flocq-backed theorems may only use the 4 standard Stdlib.Reals      *)
(** axioms.                                                                   *)
(** ========================================================================= *)

(* OctDiamond (71 theorems) *)
Print Assumptions OctDiamond.ov_join_wf.
Print Assumptions OctDiamond.ov_narrow_wf.
Print Assumptions OctDiamond.ov_widen_wf.
Print Assumptions OctDiamond.ov_neg_wf.
Print Assumptions OctDiamond.ov_add_wf.
Print Assumptions OctDiamond.ov_sub_wf.
Print Assumptions OctDiamond.ov_apply_wf.
Print Assumptions OctDiamond.ov_singleton_int_wf.
Print Assumptions OctDiamond.ov_range_int_wf.
Print Assumptions OctDiamond.ov_singleton_float_wf.
Print Assumptions OctDiamond.ov_top_sound_int.
Print Assumptions OctDiamond.ov_is_included_sound_int.
Print Assumptions OctDiamond.ov_join_sound_int.
Print Assumptions OctDiamond.ov_narrow_sound_int.
Print Assumptions OctDiamond.ov_widen_sound_int.
Print Assumptions OctDiamond.ov_neg_sound_int.
Print Assumptions OctDiamond.ov_add_sound_int.
Print Assumptions OctDiamond.ov_sub_sound_int.
Print Assumptions OctDiamond.ov_apply_sound_int.
Print Assumptions OctDiamond.ov_singleton_int_sound.
Print Assumptions OctDiamond.ov_range_int_sound.
Print Assumptions OctDiamond.ov_top_sound.
Print Assumptions OctDiamond.ov_top_sound_rel.
Print Assumptions OctDiamond.ov_singleton_float_sound.
Print Assumptions OctDiamond.ov_is_included_sound.
Print Assumptions OctDiamond.ov_is_included_sound_rel.
Print Assumptions OctDiamond.ov_join_sound.
Print Assumptions OctDiamond.ov_join_sound_rel.
Print Assumptions OctDiamond.ov_narrow_sound.
Print Assumptions OctDiamond.ov_narrow_sound_rel.
Print Assumptions OctDiamond.ov_widen_sound.
Print Assumptions OctDiamond.ov_widen_sound_rel.
Print Assumptions OctDiamond.ov_neg_sound_rel.
Print Assumptions OctDiamond.ov_apply_sound.
Print Assumptions OctDiamond.diamond_top_wf.
Print Assumptions OctDiamond.diamond_top_kind.
Print Assumptions OctDiamond.diamond_make_wf.
Print Assumptions OctDiamond.diamond_swap_wf.
Print Assumptions OctDiamond.diamond_neg_wf.
Print Assumptions OctDiamond.diamond_join_wf.
Print Assumptions OctDiamond.diamond_narrow_wf.
Print Assumptions OctDiamond.diamond_widen_wf.
Print Assumptions OctDiamond.diamond_from_intervals_wf.
Print Assumptions OctDiamond.diamond_transitive_wf.
Print Assumptions OctDiamond.diamond_top_sound_discrete.
Print Assumptions OctDiamond.diamond_swap_sound_discrete.
Print Assumptions OctDiamond.diamond_is_included_sound_discrete.
Print Assumptions OctDiamond.diamond_join_sound_discrete.
Print Assumptions OctDiamond.diamond_narrow_sound_discrete.
Print Assumptions OctDiamond.diamond_widen_sound_discrete.
Print Assumptions OctDiamond.diamond_from_intervals_sound_discrete.
Print Assumptions OctDiamond.diamond_transitive_sound_discrete.
Print Assumptions OctDiamond.diamond_top_sound_int.
Print Assumptions OctDiamond.diamond_make_sound_int.
Print Assumptions OctDiamond.diamond_swap_sound_int.
Print Assumptions OctDiamond.diamond_neg_sound_int.
Print Assumptions OctDiamond.diamond_is_included_sound_int.
Print Assumptions OctDiamond.diamond_join_sound_int.
Print Assumptions OctDiamond.diamond_narrow_sound_int.
Print Assumptions OctDiamond.diamond_widen_sound_int.
Print Assumptions OctDiamond.diamond_from_intervals_sound_int.
Print Assumptions OctDiamond.diamond_transitive_sound_int.
Print Assumptions OctDiamond.diamond_top_sound.
Print Assumptions OctDiamond.diamond_make_sound.
Print Assumptions OctDiamond.diamond_swap_sound.
Print Assumptions OctDiamond.diamond_is_included_sound.
Print Assumptions OctDiamond.diamond_join_sound.
Print Assumptions OctDiamond.diamond_narrow_sound.
Print Assumptions OctDiamond.diamond_widen_sound.
Print Assumptions OctDiamond.diamond_from_intervals_sound.
Print Assumptions OctDiamond.diamond_transitive_sound.

(* OctLattice (39 theorems) *)
Print Assumptions OctLattice.oct_top_wf.
Print Assumptions OctLattice.oct_top_sound.
Print Assumptions OctLattice.oct_set_interval_wf.
Print Assumptions OctLattice.oct_set_interval_sound.
Print Assumptions OctLattice.oct_narrow_interval_wf.
Print Assumptions OctLattice.oct_narrow_interval_sound_int.
Print Assumptions OctLattice.oct_narrow_interval_sound.
Print Assumptions OctLattice.oct_set_deps_wf.
Print Assumptions OctLattice.oct_set_deps_sound.
Print Assumptions OctLattice.oct_add_diamond_nosat_wf.
Print Assumptions OctLattice.oct_add_diamond_nosat_sound_int.
Print Assumptions OctLattice.oct_add_diamond_nosat_sound.
Print Assumptions OctLattice.oct_add_diamond_wf.
Print Assumptions OctLattice.oct_add_diamond_sound_int.
Print Assumptions OctLattice.oct_add_diamond_sound.
Print Assumptions OctLattice.oct_add_wf.
Print Assumptions OctLattice.oct_add_sound_int.
Print Assumptions OctLattice.oct_add_sound.
Print Assumptions OctLattice.oct_is_included_sound_int.
Print Assumptions OctLattice.oct_is_included_sound.
Print Assumptions OctLattice.oct_join_wf.
Print Assumptions OctLattice.oct_widen_wf.
Print Assumptions OctLattice.oct_join_sound_int.
Print Assumptions OctLattice.oct_join_sound.
Print Assumptions OctLattice.oct_widen_sound_int.
Print Assumptions OctLattice.oct_widen_sound.
Print Assumptions OctLattice.oct_narrow_wf.
Print Assumptions OctLattice.oct_narrow_sound_int.
Print Assumptions OctLattice.oct_narrow_sound.
Print Assumptions OctLattice.oct_forget_var_wf.
Print Assumptions OctLattice.oct_forget_var_sound.
Print Assumptions OctLattice.oct_kill_zone_wf.
Print Assumptions OctLattice.oct_kill_zone_sound.
Print Assumptions OctLattice.oct_kill_zones_wf.
Print Assumptions OctLattice.oct_kill_zones_sound.
Print Assumptions OctLattice.oct_top_sound_discrete.
Print Assumptions OctLattice.oct_is_included_sound_discrete.
Print Assumptions OctLattice.oct_forget_var_sound_discrete.
Print Assumptions OctLattice.oct_kill_zone_sound_discrete.

(* OctTransfer (25 theorems) *)
Print Assumptions OctTransfer.oct_eval_add_wf.
Print Assumptions OctTransfer.oct_eval_add_sound_discrete.
Print Assumptions OctTransfer.oct_eval_sub_wf.
Print Assumptions OctTransfer.oct_eval_sub_sound_discrete.
Print Assumptions OctTransfer.oct_eval_cmp_sound_discrete.
Print Assumptions OctTransfer.oct_infer_var_interval_wf.
Print Assumptions OctTransfer.oct_infer_var_interval_sound_discrete.
Print Assumptions OctTransfer.oct_assume_rel_wf.
Print Assumptions OctTransfer.oct_assume_rel_sound_discrete.
Print Assumptions OctTransfer.oct_assume_cmp_wf.
Print Assumptions OctTransfer.oct_assume_cmp_sound_discrete.
Print Assumptions OctTransfer.oct_reduce_from_intervals_wf.
Print Assumptions OctTransfer.oct_reduce_from_intervals_sound_discrete.
Print Assumptions OctTransfer.oct_assign_unknown_wf.
Print Assumptions OctTransfer.oct_assign_unknown_sound_discrete.
Print Assumptions OctTransfer.oct_assign_unknown_sound.
Print Assumptions OctTransfer.oct_assign_const_wf.
Print Assumptions OctTransfer.oct_assign_const_sound_discrete.
Print Assumptions OctTransfer.oct_assign_const_sound.
Print Assumptions OctTransfer.oct_assign_self_shift_wf.
Print Assumptions OctTransfer.oct_assign_self_shift_sound_discrete.
Print Assumptions OctTransfer.oct_assign_copy_offset_wf.
Print Assumptions OctTransfer.oct_assign_copy_offset_sound_discrete.
Print Assumptions OctTransfer.oct_assign_int_checked_wf.
Print Assumptions OctTransfer.oct_assign_int_checked_sound_discrete.

(* OctCexp (14 theorems - all discrete, Closed under the global context) *)
Print Assumptions OctCexp.ov_scale_int_wf.
Print Assumptions OctCexp.ov_scale_int_sound_int.
Print Assumptions OctCexp.omz_join_wf.
Print Assumptions OctCexp.omz_join_sound.
Print Assumptions OctCexp.omz_intersects_sound.
Print Assumptions OctCexp.oct_may_overflow_sound.
Print Assumptions OctCexp.oct_rewrite_exp_sound.
Print Assumptions OctCexp.oct_rewrite_binop_sound.
Print Assumptions OctCexp.oct_make_octagons_sound.
Print Assumptions OctCexp.oct_eval_cexp_sound.
Print Assumptions OctCexp.oct_assign_cexp_self_indirect_guard_sound.
Print Assumptions OctCexp.oct_revert_recursion_mzone_sound.
Print Assumptions OctCexp.oct_finalize_recursive_wf.
Print Assumptions OctCexp.oct_finalize_recursive_intra_sound.

(* OctApi (17 theorems - all discrete) *)
Print Assumptions OctApi.api_oct_eval_add_sound_discrete.
Print Assumptions OctApi.api_oct_eval_sub_sound_discrete.
Print Assumptions OctApi.api_oct_eval_cmp_sound_discrete.
Print Assumptions OctApi.api_oct_infer_var_interval_sound_discrete.
Print Assumptions OctApi.api_oct_assume_rel_sound_discrete.
Print Assumptions OctApi.api_oct_assume_cmp_sound_discrete.
Print Assumptions OctApi.api_oct_reduce_from_intervals_sound_discrete.
Print Assumptions OctApi.api_oct_assign_const_sound_discrete.
Print Assumptions OctApi.api_oct_assign_copy_offset_sound_discrete.
Print Assumptions OctApi.api_oct_assign_self_shift_sound_discrete.
Print Assumptions OctApi.api_oct_assign_unknown_sound_discrete.
Print Assumptions OctApi.api_oct_assign_int_checked_sound_discrete.
Print Assumptions OctApi.api_oct_rewrite_exp_sound.
Print Assumptions OctApi.api_oct_make_octagons_sound.
Print Assumptions OctApi.api_oct_eval_cexp_sound.
Print Assumptions OctApi.api_oct_assign_cexp_self_indirect_sound.
Print Assumptions OctApi.api_oct_finalize_recursive_sound.

(* OctCompCertBridge (54 theorems: 42 discrete, 12 Flocq-backed) *)
Print Assumptions OctCompCertBridge.compcert_oct_int_add_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_add_signed_wrap_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_add_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_sub_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_sub_signed_wrap_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_sub_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_neg_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_neg_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_eval_cmp_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_eval_cmpu_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assume_cmp_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assume_cmpu_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assign_checked_signed_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assign_checked_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assign_sign_ext_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assign_zero_ext_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assign_copy_offset_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int_assign_self_shift_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_add_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_add_signed_wrap_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_add_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_sub_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_sub_signed_wrap_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_sub_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_neg_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_neg_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_eval_cmp_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_eval_cmpu_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_assume_cmp_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_assume_cmpu_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_assign_checked_signed_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_assign_checked_unsigned_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_assign_copy_offset_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_oct_int64_assign_self_shift_signed_no_overflow_sound.
Print Assumptions OctCompCertBridge.compcert_float_diamond_from_intervals_sound.
Print Assumptions OctCompCertBridge.compcert_float_diamond_neg_sound.
Print Assumptions OctCompCertBridge.compcert_float_eval_cmp_sound.
Print Assumptions OctCompCertBridge.compcert_float_add_interval_sound.
Print Assumptions OctCompCertBridge.compcert_float_sub_interval_sound.
Print Assumptions OctCompCertBridge.compcert_float_neg_interval_sound.
Print Assumptions OctCompCertBridge.compcert_float32_to_double_diamond_sound.
Print Assumptions OctCompCertBridge.compcert_float_oct_add_diamond_sound.
Print Assumptions OctCompCertBridge.compcert_float_oct_assign_const_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vint_assign_checked_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vlong_assign_checked_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vint_guard_signed_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vlong_guard_signed_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vfloat_assign_const_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vsingle_assign_const_sound.
Print Assumptions OctCompCertBridge.compcert_val_env_vfloat_eval_cmp_sound.
Print Assumptions OctCompCertBridge.compcert_int32_signed_may_overflow_no_wrap.
Print Assumptions OctCompCertBridge.compcert_int32_unsigned_may_overflow_no_wrap.
Print Assumptions OctCompCertBridge.compcert_int64_signed_may_overflow_no_wrap.
Print Assumptions OctCompCertBridge.compcert_int32_add_cexp_rewrite_sound.

(* NegativeWitnesses (8 theorems - all discrete, Closed under the global context) *)
Print Assumptions NegativeWitnesses.refute_buggy_self_indirect_sub_delta.
Print Assumptions NegativeWitnesses.fixed_self_indirect_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_minuspp_unscaled.
Print Assumptions NegativeWitnesses.fixed_minuspp_scaled_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_minuspp_witness_includes_20_16.
Print Assumptions NegativeWitnesses.refute_buggy_eval_ne_missing.
Print Assumptions NegativeWitnesses.fixed_eval_ne_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_eval_ne_witness_minus_one.

(* HptmapVerified parametric *_hc & extended-state soundness theorems *)
Print Assumptions OctLattice.oct_set_interval_hc_wf.
Print Assumptions OctLattice.oct_set_interval_hc_sound.
Print Assumptions OctLattice.oct_narrow_interval_hc_wf.
Print Assumptions OctLattice.oct_narrow_interval_hc_sound_int.
Print Assumptions OctLattice.oct_narrow_interval_hc_sound.
Print Assumptions OctLattice.oct_set_deps_hc_wf.
Print Assumptions OctLattice.oct_add_diamond_nosat_hc_wf.
Print Assumptions OctLattice.oct_add_diamond_nosat_hc_sound_int.
Print Assumptions OctLattice.oct_add_diamond_nosat_hc_sound.
Print Assumptions OctLattice.oct_add_diamond_hc_wf.
Print Assumptions OctLattice.oct_add_diamond_hc_sound_int.
Print Assumptions OctLattice.oct_add_diamond_hc_sound.
Print Assumptions OctLattice.oct_add_hc_wf.
Print Assumptions OctLattice.oct_add_hc_sound_int.
Print Assumptions OctLattice.oct_add_hc_sound.
Print Assumptions OctLattice.oct_is_included_hc_sound_int.
Print Assumptions OctLattice.oct_is_included_hc_sound.
Print Assumptions OctLattice.oct_is_included_hc_sound_discrete.
Print Assumptions OctLattice.oct_join_hc_wf.
Print Assumptions OctLattice.oct_join_hc_sound_int.
Print Assumptions OctLattice.oct_join_hc_sound.
Print Assumptions OctLattice.oct_widen_hc_wf.
Print Assumptions OctLattice.oct_widen_hc_sound_int.
Print Assumptions OctLattice.oct_widen_hc_sound.
Print Assumptions OctLattice.oct_narrow_hc_wf.
Print Assumptions OctLattice.oct_narrow_hc_sound_int.
Print Assumptions OctLattice.oct_narrow_hc_sound.
Print Assumptions OctLattice.oct_forget_var_hc_wf.
Print Assumptions OctLattice.oct_forget_var_hc_sound.
Print Assumptions OctLattice.oct_forget_var_hc_sound_discrete.
Print Assumptions OctLattice.oct_kill_zone_hc_wf.
Print Assumptions OctLattice.oct_kill_zone_hc_sound.
Print Assumptions OctLattice.oct_kill_zone_hc_sound_discrete.
Print Assumptions OctLattice.oct_kill_zones_hc_wf.
Print Assumptions OctLattice.oct_kill_zones_hc_sound.
Print Assumptions OctTransfer.oct_assume_rel_hc_wf.
Print Assumptions OctTransfer.oct_assume_rel_hc_sound_discrete.
Print Assumptions OctTransfer.oct_assume_cmp_hc_wf.
Print Assumptions OctTransfer.oct_assume_cmp_hc_sound_discrete.
Print Assumptions OctTransfer.oct_reduce_from_intervals_hc_wf.
Print Assumptions OctTransfer.oct_reduce_from_intervals_hc_sound_discrete.
Print Assumptions OctTransfer.oct_assign_unknown_hc_wf.
Print Assumptions OctTransfer.oct_assign_unknown_hc_sound_discrete.
Print Assumptions OctTransfer.oct_assign_unknown_hc_sound.
Print Assumptions OctTransfer.oct_assign_const_hc_wf.
Print Assumptions OctTransfer.oct_assign_const_hc_sound_discrete.
Print Assumptions OctTransfer.oct_assign_const_hc_sound.
Print Assumptions OctTransfer.oct_assign_self_shift_hc_wf.
Print Assumptions OctTransfer.oct_assign_self_shift_hc_sound_discrete.
Print Assumptions OctTransfer.oct_assign_copy_offset_hc_wf.
Print Assumptions OctTransfer.oct_assign_copy_offset_hc_sound_discrete.
Print Assumptions OctTransfer.oct_assign_int_checked_hc_wf.
Print Assumptions OctTransfer.oct_assign_int_checked_hc_sound_discrete.
Print Assumptions OctCexp.omz_of_list_hc_wf.
Print Assumptions OctCexp.omz_join_hc_wf.
Print Assumptions OctCexp.omz_join_hc_sound.
Print Assumptions OctCexp.omz_narrow_hc_wf.
Print Assumptions OctCexp.omz_intersects_hc_sound.
Print Assumptions OctCexp.oct_ext_top_wf.
Print Assumptions OctCexp.oct_ext_empty_wf.
Print Assumptions OctCexp.oct_ext_join_hc_core_wf.
Print Assumptions OctCexp.oct_ext_widen_hc_core_wf.
Print Assumptions OctCexp.oct_ext_narrow_hc_core_wf.
Print Assumptions OctCexp.oct_ext_filter_bases_hc_core_wf.
Print Assumptions OctCexp.oct_ext_reuse_hc_core_wf.
Print Assumptions OctCexp.oct_assign_cexp_hc_self_indirect_guard_sound.
Print Assumptions OctCexp.oct_revert_recursion_mzone_hc_sound.
Print Assumptions OctCexp.oct_finalize_recursive_hc_wf.
Print Assumptions OctCexp.oct_finalize_recursive_hc_intra_sound.
Print Assumptions OctApi.api_oct_assign_cexp_hc_self_indirect_sound.
Print Assumptions OctApi.api_oct_finalize_recursive_hc_sound.

(** ========================================================================= *)
(** Native OCaml 5.5.2 + Zarith + Float_shim extraction directives            *)
(** ========================================================================= *)

Extraction Language OCaml.
Extraction Blacklist Z Zarith_shim Float_shim.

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
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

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
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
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
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant BinPos.Pos.succ_double_mask => "(fun x -> x)".
Extract Inlined Constant BinPos.Pos.double_mask => "(fun x -> x)".
Extract Inlined Constant BinPos.Pos.double_pred_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ_double_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.double_mask => "(fun x -> x)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.double_pred_mask => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> x)".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> x)".

(* IEEE-754 float type, rounding modes, and audited Float_shim primitives *)
Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun _ _ _ -> assert false)" ]
  "(fun _ _ _ _ _ -> assert false)".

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

Extraction "octagons_core_rocq.ml"
  OctApi.api_make_pair
  OctApi.api_ov_top
  OctApi.api_ov_is_top
  OctApi.api_ov_kind
  OctApi.api_ov_singleton_int
  OctApi.api_ov_range_int
  OctApi.api_ov_singleton_float
  OctApi.api_ov_is_included
  OctApi.api_ov_join
  OctApi.api_ov_narrow
  OctApi.api_ov_widen
  OctApi.api_ov_neg
  OctApi.api_ov_add
  OctApi.api_ov_sub
  OctApi.api_ov_apply
  OctApi.api_diamond_top
  OctApi.api_diamond_is_top
  OctApi.api_diamond_make
  OctApi.api_diamond_swap
  OctApi.api_diamond_neg
  OctApi.api_diamond_is_included
  OctApi.api_diamond_join
  OctApi.api_diamond_narrow
  OctApi.api_diamond_widen
  OctApi.api_diamond_from_intervals
  OctApi.api_diamond_transitive
  OctApi.api_oct_top
  OctApi.api_oct_is_top
  OctApi.api_oct_find
  OctApi.api_itv_find
  OctApi.api_rel_find
  OctApi.api_dep_find
  OctApi.api_oct_related_diamonds
  OctApi.api_oct_set_interval
  OctApi.api_oct_narrow_interval
  OctApi.api_oct_set_deps
  OctApi.api_oct_add_diamond
  OctApi.api_oct_add
  OctApi.api_oct_is_included
  OctApi.api_oct_join
  OctApi.api_oct_narrow
  OctApi.api_oct_widen
  OctApi.api_oct_forget_var
  OctApi.api_oct_kill_zone
  OctApi.api_oct_kill_zones
  OctApi.api_oct_eval_add
  OctApi.api_oct_eval_sub
  OctApi.api_oct_eval_cmp
  OctApi.api_oct_infer_var_interval
  OctApi.api_oct_assume_rel
  OctApi.api_oct_assume_cmp
  OctApi.api_oct_reduce_from_intervals
  OctApi.api_oct_assign_const
  OctApi.api_oct_assign_copy_offset
  OctApi.api_oct_assign_self_shift
  OctApi.api_oct_assign_unknown
  OctApi.api_oct_assign_int_checked
  OctApi.api_ov_scale_int
  OctApi.api_omz_bottom
  OctApi.api_omz_top
  OctApi.api_omz_join
  OctApi.api_omz_narrow
  OctApi.api_omz_intersects
  OctApi.api_omz_is_included
  OctApi.api_oct_ext_top
  OctApi.api_oct_ext_empty
  OctApi.api_oct_ext_is_included
  OctApi.api_oct_ext_join
  OctApi.api_oct_ext_widen
  OctApi.api_oct_ext_narrow
  OctApi.api_oct_ext_remove_var
  OctApi.api_oct_ext_register_var
  OctApi.api_oct_ext_set_interval
  OctApi.api_oct_ext_add_rel
  OctApi.api_oct_ext_kill_mzone
  OctApi.api_oct_ext_kill_varinfos
  OctApi.api_oct_rewrite_exp
  OctApi.api_oct_rewrite_binop
  OctApi.api_oct_make_octagons
  OctApi.api_oct_eval_cexp
  OctApi.api_oct_assign_cexp
  OctApi.api_oct_finalize_recursive
  OctApi.api_oct_hc_default
  OctApi.api_mk_oct_hc_hooks
  OctApi.api_ov_eqb
  OctApi.api_diamond_eqb
  OctApi.api_bit_ranges_eqb
  OctApi.api_omz_eqb_fast
  OctApi.api_vdep_eqb_fast
  OctApi.api_oct_entries
  OctApi.api_itv_entries
  OctApi.api_ps_empty
  OctApi.api_ps_add_hc
  OctApi.api_ps_of_list_hc
  OctApi.api_ps_elements
  OctApi.api_omz_of_list_hc
  OctApi.api_omz_of_list
  OctApi.api_omz_join_hc
  OctApi.api_omz_narrow_hc
  OctApi.api_omz_intersects_hc
  OctApi.api_omz_is_included_hc
  OctApi.api_oct_set_interval_hc
  OctApi.api_oct_narrow_interval_hc
  OctApi.api_oct_set_deps_hc
  OctApi.api_oct_add_diamond_hc
  OctApi.api_oct_add_hc
  OctApi.api_oct_is_included_hc
  OctApi.api_oct_join_hc
  OctApi.api_oct_narrow_hc
  OctApi.api_oct_widen_hc
  OctApi.api_oct_forget_var_hc
  OctApi.api_oct_kill_zone_hc
  OctApi.api_oct_kill_zones_hc
  OctApi.api_oct_assume_rel_hc
  OctApi.api_oct_assume_cmp_hc
  OctApi.api_oct_reduce_from_intervals_hc
  OctApi.api_oct_assign_const_hc
  OctApi.api_oct_assign_copy_offset_hc
  OctApi.api_oct_assign_self_shift_hc
  OctApi.api_oct_assign_unknown_hc
  OctApi.api_oct_assign_int_checked_hc
  OctApi.api_oct_ext_is_included_hc
  OctApi.api_oct_ext_join_hc
  OctApi.api_oct_ext_widen_hc
  OctApi.api_oct_ext_narrow_hc
  OctApi.api_oct_ext_remove_var_hc
  OctApi.api_oct_ext_register_var_hc
  OctApi.api_oct_ext_set_interval_hc
  OctApi.api_oct_ext_add_rel_hc
  OctApi.api_oct_ext_kill_mzone_hc
  OctApi.api_oct_ext_kill_varinfos_hc
  OctApi.api_oct_assign_cexp_hc
  OctApi.api_oct_finalize_recursive_hc
  OctApi.api_oct_ext_relate_bases_hc
  OctApi.api_oct_ext_filter_bases_hc
  OctApi.api_oct_ext_reuse_hc
  OctApi.api_vdeps_list_find.
