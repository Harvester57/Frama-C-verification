From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From EqualityVerified Require Import
  EqTypes EqPartition EqDomain EqCexp EqApi EqCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: 100% of the top-level theorems of the equality files.        *)
(** EqTypes (8), EqPartition (91), EqDomain (76), EqCexp (11), EqApi (61), EqCompCertBridge (42), NegativeWitnesses (17) = 306 theorems.
    Classes: every theorem outside EqCompCertBridge.v must print
    "Closed under the global context"; EqCompCertBridge.v theorems may
    only use the 4 standard Stdlib.Reals axioms and CompCert Events
    parameters (Events.external_functions_sem, Events.inline_assembly_sem). *)
(** ========================================================================= *)

(* EqTypes (8 theorems) *)
Print Assumptions EqTypes.sym_expr_cmp_refl.
Print Assumptions EqTypes.sym_expr_cmp_eq.
Print Assumptions EqTypes.sym_expr_eqb_eq.
Print Assumptions EqTypes.sym_expr_eq_dec.
Print Assumptions EqTypes.sym_expr_cmp_antisym.
Print Assumptions EqTypes.sym_expr_cmp_trans.
Print Assumptions EqTypes.cval_c99_eq_bit_eq_safe.
Print Assumptions EqTypes.eval_sym_expr_frame.

(* EqPartition (91 theorems) *)
Print Assumptions EqPartition.eq_pair_trivial_iff.
Print Assumptions EqPartition.eq_pair_wf.
Print Assumptions EqPartition.eq_pair_in.
Print Assumptions EqPartition.eq_pair_sound.
Print Assumptions EqPartition.eq_mem_iff.
Print Assumptions EqPartition.eq_add_in.
Print Assumptions EqPartition.eq_add_sorted.
Print Assumptions EqPartition.eq_add_wf.
Print Assumptions EqPartition.eq_add_sound.
Print Assumptions EqPartition.eq_remove_wf.
Print Assumptions EqPartition.eq_remove_in.
Print Assumptions EqPartition.eq_remove_sound.
Print Assumptions EqPartition.eq_union_in.
Print Assumptions EqPartition.eq_union_sorted.
Print Assumptions EqPartition.eq_union_wf.
Print Assumptions EqPartition.eq_union_sound.
Print Assumptions EqPartition.eq_inter_wf.
Print Assumptions EqPartition.eq_inter_in.
Print Assumptions EqPartition.eq_inter_sound_l.
Print Assumptions EqPartition.eq_inter_sound_r.
Print Assumptions EqPartition.eq_intersects_iff.
Print Assumptions EqPartition.eq_subset_iff.
Print Assumptions EqPartition.eq_subset_refl.
Print Assumptions EqPartition.eq_subset_trans.
Print Assumptions EqPartition.eq_subset_sound.
Print Assumptions EqPartition.eq_equal_eq.
Print Assumptions EqPartition.eq_equal_iff.
Print Assumptions EqPartition.eq_filter_wf.
Print Assumptions EqPartition.eq_filter_in.
Print Assumptions EqPartition.eq_filter_sound.
Print Assumptions EqPartition.eq_choose_in.
Print Assumptions EqPartition.eq_choose_some.
Print Assumptions EqPartition.eq_cardinal_wf.
Print Assumptions EqPartition.eqs_empty_wf.
Print Assumptions EqPartition.eqs_empty_sound.
Print Assumptions EqPartition.eqs_is_empty_iff.
Print Assumptions EqPartition.eqs_find_some.
Print Assumptions EqPartition.eqs_find_none.
Print Assumptions EqPartition.eqs_contains_iff.
Print Assumptions EqPartition.eqs_mem_iff.
Print Assumptions EqPartition.eqs_subset_fast_iff.
Print Assumptions EqPartition.eqs_subset_iff.
Print Assumptions EqPartition.eqs_subset_fast_sound.
Print Assumptions EqPartition.eqs_subset_sound.
Print Assumptions EqPartition.eqs_subset_refl.
Print Assumptions EqPartition.eqs_subset_trans.
Print Assumptions EqPartition.eqs_equal_fast_eq.
Print Assumptions EqPartition.eqs_equal_eq.
Print Assumptions EqPartition.eqs_subset_antisym.
Print Assumptions EqPartition.eqs_equal_iff.
Print Assumptions EqPartition.eqs_unite_hc_wf.
Print Assumptions EqPartition.eqs_unite_wf.
Print Assumptions EqPartition.eqs_unite_hc_sound.
Print Assumptions EqPartition.eqs_unite_sound.
Print Assumptions EqPartition.eqs_union_hc_wf.
Print Assumptions EqPartition.eqs_union_wf.
Print Assumptions EqPartition.eqs_union_hc_sound.
Print Assumptions EqPartition.eqs_union_sound.
Print Assumptions EqPartition.eqs_union_sup_r.
Print Assumptions EqPartition.eqs_union_sup_l.
Print Assumptions EqPartition.eqs_inter_in.
Print Assumptions EqPartition.eqs_inter_hc_wf.
Print Assumptions EqPartition.eqs_inter_wf.
Print Assumptions EqPartition.eqs_inter_hc_sound_l.
Print Assumptions EqPartition.eqs_inter_sound_l.
Print Assumptions EqPartition.eqs_inter_hc_sound_r.
Print Assumptions EqPartition.eqs_inter_sound_r.
Print Assumptions EqPartition.eqs_inter_subset_l.
Print Assumptions EqPartition.eqs_inter_subset_r.
Print Assumptions EqPartition.eqs_remove_expr_hc_wf.
Print Assumptions EqPartition.eqs_remove_expr_wf.
Print Assumptions EqPartition.eqs_remove_expr_hc_not_contains.
Print Assumptions EqPartition.eqs_remove_expr_not_contains.
Print Assumptions EqPartition.eqs_remove_expr_hc_sound.
Print Assumptions EqPartition.eqs_remove_expr_sound.
Print Assumptions EqPartition.eqs_filter_exprs_hc_wf.
Print Assumptions EqPartition.eqs_filter_exprs_wf.
Print Assumptions EqPartition.eqs_filter_exprs_hc_sound.
Print Assumptions EqPartition.eqs_filter_exprs_sound.
Print Assumptions EqPartition.eqs_kill_zone_hc_wf.
Print Assumptions EqPartition.eqs_kill_zone_wf.
Print Assumptions EqPartition.eqs_kill_zone_hc_sound.
Print Assumptions EqPartition.eqs_kill_zone_sound.
Print Assumptions EqPartition.rev_build_hc_wf.
Print Assumptions EqPartition.rev_build_wf.
Print Assumptions EqPartition.eqs_kill_zone_indexed_hc_wf.
Print Assumptions EqPartition.eqs_kill_zone_indexed_wf.
Print Assumptions EqPartition.eqs_kill_zone_indexed_hc_eq.
Print Assumptions EqPartition.eqs_kill_zone_indexed_eq.
Print Assumptions EqPartition.eqs_kill_zone_indexed_hc_sound.
Print Assumptions EqPartition.eqs_kill_zone_indexed_sound.

(* EqDomain (76 theorems) *)
Print Assumptions EqDomain.dep_join_hc_wf.
Print Assumptions EqDomain.dep_join_wf.
Print Assumptions EqDomain.dep_join_hc_sound_l.
Print Assumptions EqDomain.dep_join_sound_l.
Print Assumptions EqDomain.dep_join_hc_sound_r.
Print Assumptions EqDomain.dep_join_sound_r.
Print Assumptions EqDomain.eqd_kill_zone_hc_wf.
Print Assumptions EqDomain.eqd_kill_zone_wf.
Print Assumptions EqDomain.eqd_kill_zone_hc_sound.
Print Assumptions EqDomain.eqd_kill_zone_sound.
Print Assumptions EqDomain.eqd_kill_zone_modified_mono.
Print Assumptions EqDomain.eqd_kill_zone_modified_covers.
Print Assumptions EqDomain.eqd_prune_empty_deps_wf.
Print Assumptions EqDomain.eqd_prune_empty_deps_sound.
Print Assumptions EqDomain.eqd_empty_wf.
Print Assumptions EqDomain.eqd_empty_sound.
Print Assumptions EqDomain.eqd_top_wf.
Print Assumptions EqDomain.eqd_top_sound.
Print Assumptions EqDomain.eqd_is_included_hc_sound.
Print Assumptions EqDomain.eqd_is_included_sound.
Print Assumptions EqDomain.eqd_is_included_hc_mod_sound.
Print Assumptions EqDomain.eqd_is_included_mod_sound.
Print Assumptions EqDomain.eqd_join_hc_wf.
Print Assumptions EqDomain.eqd_join_wf.
Print Assumptions EqDomain.eqd_join_hc_sound_l.
Print Assumptions EqDomain.eqd_join_sound_l.
Print Assumptions EqDomain.eqd_join_hc_sound_r.
Print Assumptions EqDomain.eqd_join_sound_r.
Print Assumptions EqDomain.eqd_widen_wf.
Print Assumptions EqDomain.eqd_widen_sound_l.
Print Assumptions EqDomain.eqd_widen_sound_r.
Print Assumptions EqDomain.eqd_narrow_hc_wf.
Print Assumptions EqDomain.eqd_narrow_wf.
Print Assumptions EqDomain.eqd_narrow_hc_sound.
Print Assumptions EqDomain.eqd_narrow_sound.
Print Assumptions EqDomain.eqd_concat_hc_wf.
Print Assumptions EqDomain.eqd_concat_wf.
Print Assumptions EqDomain.eqd_concat_hc_sound.
Print Assumptions EqDomain.eqd_concat_sound.
Print Assumptions EqDomain.eqd_add_dep_hc_wf.
Print Assumptions EqDomain.eqd_add_dep_hc_sound.
Print Assumptions EqDomain.eqd_assign_hc_wf.
Print Assumptions EqDomain.eqd_assign_wf.
Print Assumptions EqDomain.eqd_assign_hc_sound.
Print Assumptions EqDomain.eqd_assign_sound.
Print Assumptions EqDomain.eqd_assume_eq_hc_wf.
Print Assumptions EqDomain.eqd_assume_eq_wf.
Print Assumptions EqDomain.eqd_assume_eq_hc_sound.
Print Assumptions EqDomain.eqd_assume_eq_sound.
Print Assumptions EqDomain.eqd_find_equivalents_sound.
Print Assumptions EqDomain.eqd_substitute_sound.
Print Assumptions EqDomain.eqd_substitute_height.
Print Assumptions EqDomain.eqs_choose_wf.
Print Assumptions EqDomain.eqs_choose_sound.
Print Assumptions EqDomain.eqd_enter_scope_wf.
Print Assumptions EqDomain.eqd_enter_scope_sound.
Print Assumptions EqDomain.eqd_leave_scope_wf.
Print Assumptions EqDomain.eqd_leave_scope_sound.
Print Assumptions EqDomain.eqd_start_call_hc_wf.
Print Assumptions EqDomain.eqd_start_call_wf.
Print Assumptions EqDomain.eqd_start_call_hc_sound.
Print Assumptions EqDomain.eqd_start_call_sound.
Print Assumptions EqDomain.eqd_finalize_call_hc_wf.
Print Assumptions EqDomain.eqd_finalize_call_wf.
Print Assumptions EqDomain.eqd_finalize_call_hc_sound.
Print Assumptions EqDomain.eqd_finalize_call_sound.
Print Assumptions EqDomain.eqd_start_recursive_call_hc_wf.
Print Assumptions EqDomain.eqd_start_recursive_call_wf.
Print Assumptions EqDomain.eqd_start_recursive_call_hc_sound.
Print Assumptions EqDomain.eqd_start_recursive_call_sound.
Print Assumptions EqDomain.eqd_finalize_recursive_call_hc_wf.
Print Assumptions EqDomain.eqd_finalize_recursive_call_wf.
Print Assumptions EqDomain.eqd_finalize_recursive_call_hc_sound.
Print Assumptions EqDomain.eqd_finalize_recursive_call_sound.
Print Assumptions EqDomain.eqd_relate_wf.
Print Assumptions EqDomain.eqd_relate_sound.

(* EqApi (61 theorems) *)
Print Assumptions EqApi.api_eq_pair_sound.
Print Assumptions EqApi.api_eq_add_sound.
Print Assumptions EqApi.api_eq_remove_sound.
Print Assumptions EqApi.api_eq_union_sound.
Print Assumptions EqApi.api_eq_inter_sound_l.
Print Assumptions EqApi.api_eq_inter_sound_r.
Print Assumptions EqApi.api_eq_subset_sound.
Print Assumptions EqApi.api_eq_filter_sound.
Print Assumptions EqApi.api_eqs_empty_sound.
Print Assumptions EqApi.api_eqs_subset_sound.
Print Assumptions EqApi.api_eqs_subset_fast_sound.
Print Assumptions EqApi.api_eqs_unite_sound.
Print Assumptions EqApi.api_eqs_union_sound.
Print Assumptions EqApi.api_eqs_inter_sound_l.
Print Assumptions EqApi.api_eqs_inter_sound_r.
Print Assumptions EqApi.api_eqs_remove_expr_sound.
Print Assumptions EqApi.api_eqs_filter_exprs_sound.
Print Assumptions EqApi.api_eqs_kill_zone_sound.
Print Assumptions EqApi.api_eqs_kill_zone_indexed_eq.
Print Assumptions EqApi.api_eqs_kill_zone_indexed_hc_eq.
Print Assumptions EqApi.api_eqs_kill_zone_indexed_sound.
Print Assumptions EqApi.api_eqs_kill_zone_indexed_hc_sound.
Print Assumptions EqApi.api_eqs_choose_sound.
Print Assumptions EqApi.api_eqd_empty_sound.
Print Assumptions EqApi.api_eqd_top_sound.
Print Assumptions EqApi.api_eqd_prune_empty_deps_sound.
Print Assumptions EqApi.api_eqd_add_dep_hc_sound.
Print Assumptions EqApi.api_eqd_is_included_sound.
Print Assumptions EqApi.api_eqd_is_included_hc_sound.
Print Assumptions EqApi.api_eqd_join_sound_l.
Print Assumptions EqApi.api_eqd_join_sound_r.
Print Assumptions EqApi.api_eqd_join_hc_sound_l.
Print Assumptions EqApi.api_eqd_join_hc_sound_r.
Print Assumptions EqApi.api_eqd_widen_sound_l.
Print Assumptions EqApi.api_eqd_widen_sound_r.
Print Assumptions EqApi.api_eqd_narrow_sound.
Print Assumptions EqApi.api_eqd_narrow_hc_sound.
Print Assumptions EqApi.api_eqd_concat_sound.
Print Assumptions EqApi.api_eqd_concat_hc_sound.
Print Assumptions EqApi.api_eqd_kill_zone_sound.
Print Assumptions EqApi.api_eqd_kill_zone_hc_sound.
Print Assumptions EqApi.api_eqd_assign_sound.
Print Assumptions EqApi.api_eqd_assign_hc_sound.
Print Assumptions EqApi.api_eqd_assume_eq_sound.
Print Assumptions EqApi.api_eqd_assume_eq_hc_sound.
Print Assumptions EqApi.api_eqd_find_equivalents_sound.
Print Assumptions EqApi.api_eqd_substitute_sound.
Print Assumptions EqApi.api_eqd_enter_scope_sound.
Print Assumptions EqApi.api_eqd_leave_scope_sound.
Print Assumptions EqApi.api_eqd_start_call_sound.
Print Assumptions EqApi.api_eqd_start_call_hc_sound.
Print Assumptions EqApi.api_eqd_finalize_call_sound.
Print Assumptions EqApi.api_eqd_finalize_call_hc_sound.
Print Assumptions EqApi.api_eqd_start_recursive_call_sound.
Print Assumptions EqApi.api_eqd_start_recursive_call_hc_sound.
Print Assumptions EqApi.api_eqd_finalize_recursive_call_sound.
Print Assumptions EqApi.api_eqd_finalize_recursive_call_hc_sound.
Print Assumptions EqApi.api_eqd_relate_sound.
Print Assumptions EqApi.api_eq_encode_cexp_sound.
Print Assumptions EqApi.api_eq_encode_float_signed_zero_distinct.
Print Assumptions EqApi.api_eq_encode_cexp_deps_complete.

(* EqCexp (11 theorems) *)
Print Assumptions EqCexp.eq_sentinel_wf.
Print Assumptions EqCexp.eq_sentinel_mem.
Print Assumptions EqCexp.eq_sentinel_disjoint_nonneg.
Print Assumptions EqCexp.eq_zone_of_vars_wf.
Print Assumptions EqCexp.eq_encode_cexp_sound.
Print Assumptions EqCexp.eq_encode_float_signed_zero_distinct.
Print Assumptions EqCexp.eq_encode_cexp_deps_complete.
Print Assumptions EqCexp.eq_register_deps_hc_wf.
Print Assumptions EqCexp.eq_register_deps_wf.
Print Assumptions EqCexp.eq_encode_cexp_register_hc_covers_all_lvals.
Print Assumptions EqCexp.eq_encode_cexp_register_covers_all_lvals.

(* EqCompCertBridge (42 theorems) *)
Print Assumptions EqCompCertBridge.cval_to_val_of_val_to_cval_int32.
Print Assumptions EqCompCertBridge.cval_to_val_of_val_to_cval_int64.
Print Assumptions EqCompCertBridge.cval_to_val_of_val_to_cval_float.
Print Assumptions EqCompCertBridge.cval_to_val_of_val_to_cval_single.
Print Assumptions EqCompCertBridge.cval_to_val_of_val_to_cval_ptr.
Print Assumptions EqCompCertBridge.val_to_cval_of_cval_to_val_float.
Print Assumptions EqCompCertBridge.val_to_cval_of_cval_to_val_single.
Print Assumptions EqCompCertBridge.val_to_cval_of_cval_to_val_ptr.
Print Assumptions EqCompCertBridge.cval_to_val_roundtrip.
Print Assumptions EqCompCertBridge.val_to_cval_injective.
Print Assumptions EqCompCertBridge.tr_clight_const_float_agree.
Print Assumptions EqCompCertBridge.tr_clight_const_single_agree.
Print Assumptions EqCompCertBridge.float_pos_zero_bits.
Print Assumptions EqCompCertBridge.float_neg_zero_bits.
Print Assumptions EqCompCertBridge.float_neg_zero_bits_ne_pos_zero_bits.
Print Assumptions EqCompCertBridge.float_neg_zero_ne_pos_zero.
Print Assumptions EqCompCertBridge.float_sem_cmp_neg_zero_pos_zero_true.
Print Assumptions EqCompCertBridge.float32_pos_zero_bits.
Print Assumptions EqCompCertBridge.float32_neg_zero_bits.
Print Assumptions EqCompCertBridge.float32_neg_zero_bits_ne_pos_zero_bits.
Print Assumptions EqCompCertBridge.float32_neg_zero_ne_pos_zero.
Print Assumptions EqCompCertBridge.float32_sem_cmp_neg_zero_pos_zero_true.
Print Assumptions EqCompCertBridge.bridge_sem_cmp_eq_sound.
Print Assumptions EqCompCertBridge.bridge_eval_oeq_true_sound.
Print Assumptions EqCompCertBridge.eval_expr_det.
Print Assumptions EqCompCertBridge.eval_lvalue_det.
Print Assumptions EqCompCertBridge.mem_load_store_disjoint.
Print Assumptions EqCompCertBridge.eval_expr_store_iff.
Print Assumptions EqCompCertBridge.bridge_sassign_sound.
Print Assumptions EqCompCertBridge.eval_expr_set_temp_iff.
Print Assumptions EqCompCertBridge.bridge_stmt_sskip.
Print Assumptions EqCompCertBridge.bridge_stmt_sbreak.
Print Assumptions EqCompCertBridge.bridge_stmt_scontinue.
Print Assumptions EqCompCertBridge.bridge_stmt_sset.
Print Assumptions EqCompCertBridge.bridge_stmt_sassign.
Print Assumptions EqCompCertBridge.bridge_stmt_ssequence.
Print Assumptions EqCompCertBridge.bridge_stmt_sifthenelse.
Print Assumptions EqCompCertBridge.bridge_stmt_sifthenelse_oeq.
Print Assumptions EqCompCertBridge.bridge_stmt_sloop.
Print Assumptions EqCompCertBridge.bridge_example1_transitive_eq.
Print Assumptions EqCompCertBridge.bridge_example2_memory_sassign.
Print Assumptions EqCompCertBridge.bridge_encode_compcert_signed_zero_distinct.

(* NegativeWitnesses (17 theorems) *)
Print Assumptions NegativeWitnesses.fixed_stale_addrof_kill_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_stale_addrof_kill.
Print Assumptions NegativeWitnesses.fixed_recursive_unscope_diff_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_recursive_unscope_diff.
Print Assumptions NegativeWitnesses.companion_recursive_unscope_diff_finalize_unsound.
Print Assumptions NegativeWitnesses.fixed_union_partition_corrupt_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_union_partition_corrupt.
Print Assumptions NegativeWitnesses.fixed_choose_empty_dep_only_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_choose_empty_dep_only.
Print Assumptions NegativeWitnesses.refute_float_signed_zero_eq.
Print Assumptions NegativeWitnesses.fixed_float_signed_zero_eq_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_float_signed_zero_eq_blocked_when_false.
Print Assumptions NegativeWitnesses.fixed_volatile_non_equality_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_volatile_non_equality.
Print Assumptions NegativeWitnesses.fixed_recursive_subst_finalize_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_recursive_subst_finalize.
Print Assumptions NegativeWitnesses.companion_recursive_subst_finalize_both_addr_taken.

(** ========================================================================= *)
(** Native OCaml 5.5.2 + Zarith extraction directives (no float shim).        *)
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
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

(* Prune unreachable Stdlib Z/Pos/N internal helpers. *)
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".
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
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.max => "Stdlib.max".

(* EQUALITY_CORE: 131 operations. *)
Extraction "equality_core_rocq.ml"
  EqApi.api_ty_int
  EqApi.api_ty_float
  EqApi.api_ty_ptr
  EqApi.api_econst_int
  EqApi.api_econst_float
  EqApi.api_elvar
  EqApi.api_elmem
  EqApi.api_eaddrof
  EqApi.api_eunop
  EqApi.api_ebinop
  EqApi.api_ecast
  EqApi.api_is_lval
  EqApi.api_expr_ty
  EqApi.api_expr_height
  EqApi.api_expr_is_volatile
  EqApi.api_scalar_ty_cmp
  EqApi.api_scalar_ty_eqb
  EqApi.api_sym_expr_cmp
  EqApi.api_sym_expr_eqb
  EqApi.api_sym_expr_hash
  EqApi.api_zone_eqb
  EqApi.api_ieee_neg_zero
  EqApi.api_ieee_is_nan
  EqApi.api_ieee_is_zero
  EqApi.api_cval_c99_eq
  EqApi.api_eq_hc_default
  EqApi.api_mk_eq_hc_hooks
  EqApi.api_dep_empty
  EqApi.api_dep_bindings
  EqApi.api_dep_find
  EqApi.api_dep_add
  EqApi.api_dep_add_hc
  EqApi.api_dep_remove
  EqApi.api_dep_remove_hc
  EqApi.api_dep_join
  EqApi.api_dep_join_hc
  EqApi.api_expr_deps
  EqApi.api_eq_pair
  EqApi.api_eq_mem
  EqApi.api_eq_add
  EqApi.api_eq_remove
  EqApi.api_eq_union
  EqApi.api_eq_inter
  EqApi.api_eq_intersects
  EqApi.api_eq_subset
  EqApi.api_eq_equal
  EqApi.api_eq_filter
  EqApi.api_eq_choose
  EqApi.api_eq_cardinal
  EqApi.api_eqs_empty
  EqApi.api_eqs_is_empty
  EqApi.api_eqs_find
  EqApi.api_eqs_contains
  EqApi.api_eqs_mem
  EqApi.api_eqs_classes
  EqApi.api_eqs_unite
  EqApi.api_eqs_unite_hc
  EqApi.api_eqs_union
  EqApi.api_eqs_union_hc
  EqApi.api_eqs_inter
  EqApi.api_eqs_inter_hc
  EqApi.api_eqs_subset
  EqApi.api_eqs_subset_fast
  EqApi.api_eqs_equal
  EqApi.api_eqs_equal_fast
  EqApi.api_eqs_remove_expr
  EqApi.api_eqs_remove_expr_hc
  EqApi.api_eqs_filter_exprs
  EqApi.api_eqs_filter_exprs_hc
  EqApi.api_eqs_kill_zone
  EqApi.api_eqs_kill_zone_hc
  EqApi.api_rev_empty
  EqApi.api_rev_build
  EqApi.api_rev_build_hc
  EqApi.api_eqs_kill_zone_indexed
  EqApi.api_eqs_kill_zone_indexed_hc
  EqApi.api_eqs_cardinal
  EqApi.api_eqs_choose
  EqApi.api_state_make
  EqApi.api_state_eqs
  EqApi.api_state_deps
  EqApi.api_state_modified
  EqApi.api_state_rev
  EqApi.api_eqd_empty
  EqApi.api_eqd_top
  EqApi.api_eqd_prune_empty_deps
  EqApi.api_eqd_add_dep
  EqApi.api_eqd_add_dep_hc
  EqApi.api_eqd_is_included
  EqApi.api_eqd_is_included_hc
  EqApi.api_eqd_join
  EqApi.api_eqd_join_hc
  EqApi.api_eqd_widen
  EqApi.api_eqd_widen_hc
  EqApi.api_eqd_narrow
  EqApi.api_eqd_narrow_hc
  EqApi.api_eqd_concat
  EqApi.api_eqd_concat_hc
  EqApi.api_eqd_kill_zone
  EqApi.api_eqd_kill_zone_hc
  EqApi.api_eqd_assign
  EqApi.api_eqd_assign_hc
  EqApi.api_eqd_assume_eq
  EqApi.api_eqd_assume_eq_hc
  EqApi.api_eqd_find_equivalents
  EqApi.api_eqd_substitute
  EqApi.api_eqd_enter_scope
  EqApi.api_eqd_enter_scope_hc
  EqApi.api_eqd_leave_scope
  EqApi.api_eqd_leave_scope_hc
  EqApi.api_eqd_start_call
  EqApi.api_eqd_start_call_hc
  EqApi.api_eqd_finalize_call
  EqApi.api_eqd_finalize_call_hc
  EqApi.api_eqd_start_recursive_call
  EqApi.api_eqd_start_recursive_call_hc
  EqApi.api_eqd_finalize_recursive_call
  EqApi.api_eqd_finalize_recursive_call_hc
  EqApi.api_eqd_relate
  EqApi.api_eq_sentinel
  EqApi.api_eq_zone_of_vars
  EqApi.api_eq_encode_cexp
  EqApi.api_eq_encode_clval
  EqApi.api_eq_register_deps
  EqApi.api_eq_register_deps_hc
  EqApi.api_eqd_kill_zone_upstream
  EqApi.api_eqd_leave_scope_upstream
  EqApi.api_eqd_finalize_call_upstream
  EqApi.api_eqd_finalize_recursive_call_upstream
  EqApi.api_eqs_union_upstream
  EqApi.api_eqs_choose_upstream.
