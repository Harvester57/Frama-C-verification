From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From MemExecVerified Require Import
  MemExecContract MemExecCache InoutRecursion MemExecApi MemExecCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: 100% of the top-level theorems of MemExec_core.              *)
(** MemExecContract (8), MemExecCache (11), InoutRecursion (19),              *)
(** MemExecApi (11), MemExecCompCertBridge (14), NegativeWitnesses (13) = 76. *)
(** Every theorem outside MemExecCompCertBridge.v must print                  *)
(** "Closed under the global context".                                        *)
(** ========================================================================= *)

(* MemExecContract (8 theorems) *)
Print Assumptions MemExecContract.sure_write_implies_frame_separated.
Print Assumptions MemExecContract.bsl_is_included_sound.
Print Assumptions MemExecContract.bsl_join_included_iff.
Print Assumptions MemExecContract.prod_filter_sound.
Print Assumptions MemExecContract.prod_reuse_sound.
Print Assumptions MemExecContract.product_relate_filter_closed_sound.
Print Assumptions MemExecContract.product_memexec_contract_preserved.
Print Assumptions MemExecContract.product_one_step_relate_insufficient.

(* MemExecCache (11 theorems) *)
Print Assumptions MemExecCache.diff_base_full_zone_sorted.
Print Assumptions MemExecCache.diff_base_full_zone_subset.
Print Assumptions MemExecCache.diff_base_full_zone_keeps_variable.
Print Assumptions MemExecCache.diff_base_full_zone_removes_only_full_known.
Print Assumptions MemExecCache.expand_inputs_wf.
Print Assumptions MemExecCache.expand_inputs_sound_closed.
Print Assumptions MemExecCache.expand_inputs_exceeded_returns_top.
Print Assumptions MemExecCache.reuse_preserves_partition_keys.
Print Assumptions MemExecCache.memexec_cache_replay_sound.
Print Assumptions MemExecCache.store_computed_call_preserves_cache_sound.
Print Assumptions MemExecCache.memexec_cache_replay_sound_sure_outputs.

(* InoutRecursion (19 theorems) *)
Print Assumptions InoutRecursion.acc_wf_bottom.
Print Assumptions InoutRecursion.acc_wf_join.
Print Assumptions InoutRecursion.acc_is_bottom_sound.
Print Assumptions InoutRecursion.acc_is_included_refl.
Print Assumptions InoutRecursion.acc_is_included_sound.
Print Assumptions InoutRecursion.acc_join_lub_l.
Print Assumptions InoutRecursion.acc_join_lub_r.
Print Assumptions InoutRecursion.acc_mk_filter_wf.
Print Assumptions InoutRecursion.acc_mk_filter_sound.
Print Assumptions InoutRecursion.acc_keep_globals_only_sound.
Print Assumptions InoutRecursion.stmt_access_overapprox_sound.
Print Assumptions InoutRecursion.use_spec_consistent_with_target.
Print Assumptions InoutRecursion.recursion_depth_forces_spec.
Print Assumptions InoutRecursion.merge_status_partial_absorbs.
Print Assumptions InoutRecursion.rec_revert_involutive.
Print Assumptions InoutRecursion.rec_subst_revert_id.
Print Assumptions InoutRecursion.recursion_frame_push_pop_pointer_alias_sound.
Print Assumptions InoutRecursion.bounded_rec_unroll_sound.
Print Assumptions InoutRecursion.recursion_modified_zone_revert_sound.

(* MemExecApi (11 theorems) *)
Print Assumptions MemExecApi.vm_memexec_contract.
Print Assumptions MemExecApi.rs_memexec_contract.
Print Assumptions MemExecApi.api_diff_base_full_zone_sound.
Print Assumptions MemExecApi.api_expand_relations_prod_closed.
Print Assumptions MemExecApi.api_reuse_call_prod_sound.
Print Assumptions MemExecApi.api_acc_join_sound.
Print Assumptions MemExecApi.api_stmt_access_sound.
Print Assumptions MemExecApi.api_rec_finalize_mem_sound.
Print Assumptions MemExecApi.api_rec_finalize_oct_fixed_kills_reverted.
Print Assumptions MemExecApi.api_taint_memexec_store_fixed_keeps_acsl.
Print Assumptions MemExecApi.api_rec_finalize_taint_fixed_preserves_caller_taint.

(* MemExecCompCertBridge (14 theorems) *)
Print Assumptions MemExecCompCertBridge.mem_agree_on_refl.
Print Assumptions MemExecCompCertBridge.mem_agree_on_sym.
Print Assumptions MemExecCompCertBridge.mem_agree_on_trans.
Print Assumptions MemExecCompCertBridge.mem_load_store_other_block.
Print Assumptions MemExecCompCertBridge.mem_store_preserves_outside.
Print Assumptions MemExecCompCertBridge.mem_store_agree_on_same.
Print Assumptions MemExecCompCertBridge.patch_mem_blocks_exists.
Print Assumptions MemExecCompCertBridge.eval_expr_lvalue_mem_agree.
Print Assumptions MemExecCompCertBridge.eval_expr_mem_agree.
Print Assumptions MemExecCompCertBridge.eval_lvalue_mem_agree.
Print Assumptions MemExecCompCertBridge.eval_funcall_sassign_frame_separated.
Print Assumptions MemExecCompCertBridge.clight_memexec_eval_funcall_sound.
Print Assumptions MemExecCompCertBridge.clight_worked_cached_call_sound.
Print Assumptions MemExecCompCertBridge.clight_worked_program_terminates_sound.

(* NegativeWitnesses (13 theorems) *)
Print Assumptions NegativeWitnesses.refute_octagons_recursive_finalize_modified.
Print Assumptions NegativeWitnesses.companion_octagons_recursive_finalize_bottom.
Print Assumptions NegativeWitnesses.fixed_octagons_recursive_finalize_modified_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_taint_recursive_unscope_drops_caller_taint.
Print Assumptions NegativeWitnesses.fixed_taint_recursive_unscope_drops_caller_taint_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_taint_memexec_acsl_taint_dropped.
Print Assumptions NegativeWitnesses.fixed_taint_memexec_acsl_taint_dropped_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_omitting_relate_closure.
Print Assumptions NegativeWitnesses.fixed_omitting_relate_closure_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_omitting_output_invalidation_reuse.
Print Assumptions NegativeWitnesses.fixed_omitting_output_invalidation_reuse_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_dropping_caller_frame_ptr_writes.
Print Assumptions NegativeWitnesses.fixed_dropping_caller_frame_ptr_writes_satisfies_spec.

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
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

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
Extract Inlined Constant BinPos.Pos.sub_mask => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.sub_mask_carry => "(fun _ _ -> assert false)".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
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
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.max => "Stdlib.max".

(* MEMEXEC_CORE: 34 operations + memexec_exported_ops. *)
Extraction "memexec_core_rocq.ml"
  MemExecApi.api_val_validity_empty
  MemExecApi.api_val_validity_var
  MemExecApi.api_val_validity_known
  MemExecApi.api_diff_base_full_zone
  MemExecApi.api_expand_relations_vm
  MemExecApi.api_expand_relations_rs
  MemExecApi.api_expand_relations_prod
  MemExecApi.api_cache_empty
  MemExecApi.api_store_call_prod
  MemExecApi.api_reuse_call_prod
  MemExecApi.api_acc_bottom
  MemExecApi.api_acc_is_bottom
  MemExecApi.api_acc_is_included
  MemExecApi.api_acc_join
  MemExecApi.api_acc_make
  MemExecApi.api_acc_add_read
  MemExecApi.api_acc_add_write
  MemExecApi.api_acc_keep_globals
  MemExecApi.api_stmt_access
  MemExecApi.api_use_spec
  MemExecApi.api_analysis_target
  MemExecApi.api_merge_status
  MemExecApi.api_rec_make
  MemExecApi.api_rec_revert
  MemExecApi.api_rec_start_mem
  MemExecApi.api_rec_finalize_mem
  MemExecApi.api_rec_finalize_oct_fixed
  MemExecApi.api_rec_finalize_oct_upstream
  MemExecApi.api_rec_start_taint_fixed
  MemExecApi.api_rec_finalize_taint_fixed
  MemExecApi.api_rec_finalize_taint_upstream
  MemExecApi.api_taint_memexec_store_fixed
  MemExecApi.api_taint_memexec_store_upstream
  MemExecApi.api_taint_memexec_reuse
  MemExecApi.memexec_exported_ops.
