From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From EacslExtVerified Require
  EacslExtContract EacslExtLogic EacslExtTracking EacslExtBittree
  EacslExtApi EacslExtCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of EacslExt_core (131 theorems). *)
(** ========================================================================= *)

(* EacslExtContract (13 theorems) *)
Print Assumptions EacslExtContract.partial_count_sound.
Print Assumptions EacslExtContract.complete_sound.
Print Assumptions EacslExtContract.disjoint_sound.
Print Assumptions EacslExtContract.eval_contract_pre_sound.
Print Assumptions EacslExtContract.eval_contract_post_sound.
Print Assumptions EacslExtContract.at_eval_verified_exact.
Print Assumptions EacslExtContract.at_flat_index_in_bounds.
Print Assumptions EacslExtContract.at_flat_index_injective.
Print Assumptions EacslExtContract.at_flat_index_roundtrip.
Print Assumptions EacslExtContract.gmp_old_verified_exact.
Print Assumptions EacslExtContract.continue_deletes_loop_locals.
Print Assumptions EacslExtContract.continue_deletes_switch_locals.
Print Assumptions EacslExtContract.call_init_verified_sound.

(* EacslExtLogic (11 theorems) *)
Print Assumptions EacslExtLogic.select_body_ty_exact.
Print Assumptions EacslExtLogic.logic_fn_memo_verified_sound.
Print Assumptions EacslExtLogic.spec_half_odd_dec.
Print Assumptions EacslExtLogic.mode_invert_complete_verified_sound.
Print Assumptions EacslExtLogic.half_odd_upstream_always_false.
Print Assumptions EacslExtLogic.eval_ctor_verified_nonmatching_tag_safe.
Print Assumptions EacslExtLogic.eval_ctor_verified_agrees_when_nonzero.
Print Assumptions EacslExtLogic.normalize_prog_verified_eliminates_numof.
Print Assumptions EacslExtLogic.array_cmp_plan_verified_safe.
Print Assumptions EacslExtLogic.il_opt_verified_preserves_type.
Print Assumptions EacslExtLogic.il_opt_verified_preserves_eq.

(* EacslExtTracking (10 theorems) *)
Print Assumptions EacslExtTracking.relevance_aliasing_sound.
Print Assumptions EacslExtTracking.mtrack_rec_verified_tracks_all_three.
Print Assumptions EacslExtTracking.mtrack_seed_contract_verified_sound.
Print Assumptions EacslExtTracking.global_mark_ro_verified_is_addr.
Print Assumptions EacslExtTracking.rte_array_cmp_verified_no_ub.
Print Assumptions EacslExtTracking.temporal_alloc_valid.
Print Assumptions EacslExtTracking.temporal_detects_uaf_reuse.
Print Assumptions EacslExtTracking.temporal_one_past_end_valid.
Print Assumptions EacslExtTracking.temporal_vla_init_verified_sound.
Print Assumptions EacslExtTracking.temporal_fp_call_verified_preserves_dangling.

(* EacslExtBittree (18 theorems) *)
Print Assumptions EacslExtBittree.pt_lookup_insert_hit.
Print Assumptions EacslExtBittree.pt_lookup_insert_other.
Print Assumptions EacslExtBittree.pt_find_insert_hit.
Print Assumptions EacslExtBittree.bt_valid_implies_valid_read.
Print Assumptions EacslExtBittree.bt_initialized_oob_false.
Print Assumptions EacslExtBittree.bt_initialized_empty_true.
Print Assumptions EacslExtBittree.bt_memory_init_verified_stdout_valid.
Print Assumptions EacslExtBittree.bt_freeable_verified_stdout_false.
Print Assumptions EacslExtBittree.bt_freeable_verified_heap_base.
Print Assumptions EacslExtBittree.bt_separated_sym.
Print Assumptions EacslExtBittree.bt_separated_empty.
Print Assumptions EacslExtBittree.bt_base_offset_consistent.
Print Assumptions EacslExtBittree.object_pointer_verified_null.
Print Assumptions EacslExtBittree.object_pointer_verified_readonly.
Print Assumptions EacslExtBittree.libc_memcpy_init_verified_exact.
Print Assumptions EacslExtBittree.libc_strncat_verified_non_nul_exact_len.
Print Assumptions EacslExtBittree.stdio_argno_verified_exact.
Print Assumptions EacslExtBittree.string_memcmp_verified_allows_identical.

(* EacslExtApi (5 theorems) *)
Print Assumptions EacslExtApi.api_partial_count_agrees_spec.
Print Assumptions EacslExtApi.api_logic_fn_agrees_spec.
Print Assumptions EacslExtApi.api_temporal_uaf_sound.
Print Assumptions EacslExtApi.api_bt_separated_sym.
Print Assumptions EacslExtApi.api_object_pointer_null.

(* EacslExtCompCertBridge (18 theorems) *)
Print Assumptions EacslExtCompCertBridge.bridge_u32_add_wrap.
Print Assumptions EacslExtCompCertBridge.bridge_logic_fn_u32_wrap_witness.
Print Assumptions EacslExtCompCertBridge.bridge_logic_fn_i64_exact_witness.
Print Assumptions EacslExtCompCertBridge.bridge_interlang_cop_cmp_bug_i32_u32.
Print Assumptions EacslExtCompCertBridge.bridge_interlang_cop_cmp_fixed_i64_u32.
Print Assumptions EacslExtCompCertBridge.bridge_cop_div_zero_stuck.
Print Assumptions EacslExtCompCertBridge.bridge_contract_bitset_bit_ops.
Print Assumptions EacslExtCompCertBridge.bridge_contract_bitset_disjoint_bits.
Print Assumptions EacslExtCompCertBridge.bridge_float_zero_bits_distinct.
Print Assumptions EacslExtCompCertBridge.bridge_alloc_valid_range_perm.
Print Assumptions EacslExtCompCertBridge.bridge_alloc_free_invalidates.
Print Assumptions EacslExtCompCertBridge.bridge_store_load_int32.
Print Assumptions EacslExtCompCertBridge.bridge_valid_access_implies_bt_valid.
Print Assumptions EacslExtCompCertBridge.bridge_mem_valid_pointer_and_weak_object_pointer.
Print Assumptions EacslExtCompCertBridge.bridge_alloc_two_blocks_distinct.
Print Assumptions EacslExtCompCertBridge.bridge_clight_continue_in_switch_exits_continue.
Print Assumptions EacslExtCompCertBridge.bridge_clight_inductive_pattern_first_executes.
Print Assumptions EacslExtCompCertBridge.bridge_clight_inductive_reversed_div0_stuck.

(* NegativeWitnesses (56 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_contract_partial_count.
Print Assumptions NegativeWitnesses.fixed_contract_partial_count_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_at_pred_struct_eq.
Print Assumptions NegativeWitnesses.fixed_at_pred_struct_eq_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_at_multivar_transpose.
Print Assumptions NegativeWitnesses.fixed_at_multivar_transpose_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_at_gmp_memo_stale.
Print Assumptions NegativeWitnesses.fixed_at_gmp_memo_stale_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_continue_switch_leak.
Print Assumptions NegativeWitnesses.fixed_continue_switch_leak_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_call_full_init_before.
Print Assumptions NegativeWitnesses.fixed_call_full_init_before_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_fn_memo_ival.
Print Assumptions NegativeWitnesses.fixed_logic_fn_memo_ival_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inductive_div_invert.
Print Assumptions NegativeWitnesses.fixed_inductive_div_invert_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inductive_hyp_order.
Print Assumptions NegativeWitnesses.fixed_inductive_hyp_order_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_norm_skip_fun.
Print Assumptions NegativeWitnesses.fixed_logic_norm_skip_fun_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_logic_array_gmp_only.
Print Assumptions NegativeWitnesses.fixed_logic_array_gmp_only_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_interlang_strip_coerce.
Print Assumptions NegativeWitnesses.fixed_interlang_strip_coerce_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_mtracking_rec_memo.
Print Assumptions NegativeWitnesses.fixed_mtracking_rec_memo_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_mtracking_main_contract.
Print Assumptions NegativeWitnesses.fixed_mtracking_main_contract_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_global_const_mark_ro.
Print Assumptions NegativeWitnesses.fixed_global_const_mark_ro_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_rte_array_cmp_skip.
Print Assumptions NegativeWitnesses.fixed_rte_array_cmp_skip_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_temporal_one_past_end.
Print Assumptions NegativeWitnesses.fixed_temporal_one_past_end_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_temporal_lifo_vla.
Print Assumptions NegativeWitnesses.fixed_temporal_lifo_vla_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_temporal_fp_launder.
Print Assumptions NegativeWitnesses.fixed_temporal_fp_launder_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_freeable_safeloc.
Print Assumptions NegativeWitnesses.fixed_freeable_safeloc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_patricia_lookup_uninit.
Print Assumptions NegativeWitnesses.fixed_patricia_lookup_uninit_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_bittree_init_no_bounds.
Print Assumptions NegativeWitnesses.fixed_bittree_init_no_bounds_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_bittree_safeloc_missing.
Print Assumptions NegativeWitnesses.fixed_bittree_safeloc_missing_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_object_pointer_spec.
Print Assumptions NegativeWitnesses.fixed_object_pointer_spec_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_libc_memcpy_init.
Print Assumptions NegativeWitnesses.fixed_libc_memcpy_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_libc_strncat_non_nul.
Print Assumptions NegativeWitnesses.fixed_libc_strncat_non_nul_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_stdio_zero_flag_argno.
Print Assumptions NegativeWitnesses.fixed_stdio_zero_flag_argno_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_string_memcmp_overlap.
Print Assumptions NegativeWitnesses.fixed_string_memcmp_overlap_satisfies_spec.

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

(* EACSL_EXT_CORE: 72 operations (43 verified + 29 _upstream). *)
Extraction "eacsl_ext_core_rocq.ml"
  EacslExtApi.api_contract_get_assumes
  EacslExtApi.api_contract_set_assumes
  EacslExtApi.api_partial_count_behaviors
  EacslExtApi.api_partial_count_behaviors_upstream
  EacslExtApi.api_check_complete
  EacslExtApi.api_check_disjoint
  EacslExtApi.api_eval_contract_pre
  EacslExtApi.api_eval_contract_post
  EacslExtApi.api_at_eval
  EacslExtApi.api_at_eval_upstream
  EacslExtApi.api_at_multivar_ok
  EacslExtApi.api_at_multivar_ok_upstream
  EacslExtApi.api_at_gmp_old
  EacslExtApi.api_at_gmp_old_upstream
  EacslExtApi.api_continue_delete_vars
  EacslExtApi.api_continue_delete_vars_upstream
  EacslExtApi.api_call_init
  EacslExtApi.api_call_init_upstream
  EacslExtApi.api_logic_fn_eval
  EacslExtApi.api_logic_fn_eval_upstream
  EacslExtApi.api_inductive_invert
  EacslExtApi.api_inductive_invert_upstream
  EacslExtApi.api_half_odd_spec
  EacslExtApi.api_half_odd_upstream
  EacslExtApi.api_inductive_ctor
  EacslExtApi.api_inductive_ctor_upstream
  EacslExtApi.api_normalize_prog_has_numof
  EacslExtApi.api_normalize_prog_has_numof_upstream
  EacslExtApi.api_array_cmp_safe
  EacslExtApi.api_array_cmp_safe_upstream
  EacslExtApi.api_interlang_if_eq
  EacslExtApi.api_interlang_if_eq_upstream
  EacslExtApi.api_relevance_back_iter
  EacslExtApi.api_mtrack_rec
  EacslExtApi.api_mtrack_rec_upstream
  EacslExtApi.api_mtrack_seed_contract
  EacslExtApi.api_mtrack_seed_contract_upstream
  EacslExtApi.api_global_mark_ro
  EacslExtApi.api_global_mark_ro_upstream
  EacslExtApi.api_rte_array_cmp
  EacslExtApi.api_rte_array_cmp_upstream
  EacslExtApi.api_temporal_uaf_reuse
  EacslExtApi.api_temporal_one_past_end
  EacslExtApi.api_temporal_one_past_end_upstream
  EacslExtApi.api_temporal_vla_init
  EacslExtApi.api_temporal_vla_init_upstream
  EacslExtApi.api_temporal_fp_call
  EacslExtApi.api_temporal_fp_call_upstream
  EacslExtApi.api_pt_lookup
  EacslExtApi.api_pt_lookup_upstream
  EacslExtApi.api_pt_find
  EacslExtApi.api_bt_valid
  EacslExtApi.api_bt_valid_read
  EacslExtApi.api_bt_initialized
  EacslExtApi.api_bt_initialized_upstream
  EacslExtApi.api_bt_safeloc_valid
  EacslExtApi.api_bt_safeloc_valid_upstream
  EacslExtApi.api_freeable_safeloc
  EacslExtApi.api_freeable_safeloc_upstream
  EacslExtApi.api_bt_separated
  EacslExtApi.api_bt_block_length
  EacslExtApi.api_bt_offset
  EacslExtApi.api_object_pointer
  EacslExtApi.api_object_pointer_upstream
  EacslExtApi.api_libc_memcpy_init
  EacslExtApi.api_libc_memcpy_init_upstream
  EacslExtApi.api_libc_strncat_src_ok
  EacslExtApi.api_libc_strncat_src_ok_upstream
  EacslExtApi.api_stdio_argno
  EacslExtApi.api_stdio_argno_upstream
  EacslExtApi.api_string_memcmp_ok
  EacslExtApi.api_string_memcmp_ok_upstream.
