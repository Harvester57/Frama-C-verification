From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From LogicEvalVerified Require
  LogicTypes MemPredicates EvalTerms SpecTransfer UpstreamModels LogicEvalApi
  LogicCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of the logic-evaluation files.       *)
(** LogicTypes (13), MemPredicates (13), EvalTerms (8), SpecTransfer (11), UpstreamModels (13), LogicEvalApi (30), LogicCompCertBridge (19), NegativeWitnesses (44) = 151 theorems.
    Classes: a theorem is closed under the global context, or uses only the
    4 standard Stdlib.Reals axioms that the sibling theories may bring in;
    LogicCompCertBridge.v may also use the CompCert Events parameters
    (Events.external_functions_sem, Events.inline_assembly_sem). *)
(** ========================================================================= *)

(* LogicTypes (13 theorems) *)
Print Assumptions LogicTypes.range_valid_iff.
Print Assumptions LogicTypes.range_valid_sub.
Print Assumptions LogicTypes.rel_b_iff.
Print Assumptions LogicTypes.rel_b_neg.
Print Assumptions LogicTypes.peval_forall.
Print Assumptions LogicTypes.peval_exists.
Print Assumptions LogicTypes.forall_loop_true.
Print Assumptions LogicTypes.forall_loop_all.
Print Assumptions LogicTypes.exists_loop_false.
Print Assumptions LogicTypes.exists_loop_none.
Print Assumptions LogicTypes.valid_empty_range.
Print Assumptions LogicTypes.bnot_is_mathematical.
Print Assumptions LogicTypes.coerce_is_identity.

(* MemPredicates (13 theorems) *)
Print Assumptions MemPredicates.aval_join_wf.
Print Assumptions MemPredicates.aval_join_sound.
Print Assumptions MemPredicates.gamma_state_nil.
Print Assumptions MemPredicates.wf_state_nil.
Print Assumptions MemPredicates.aset_wf.
Print Assumptions MemPredicates.aset_sound.
Print Assumptions MemPredicates.akill_wf.
Print Assumptions MemPredicates.akill_sound.
Print Assumptions MemPredicates.a_load_wf.
Print Assumptions MemPredicates.a_load_sound.
Print Assumptions MemPredicates.a_valid_sound.
Print Assumptions MemPredicates.a_separated_sound.
Print Assumptions MemPredicates.a_initialized_sound.

(* EvalTerms (8 theorems) *)
Print Assumptions EvalTerms.a_unop_sound.
Print Assumptions EvalTerms.a_binop_sound.
Print Assumptions EvalTerms.irel_status_sound.
Print Assumptions EvalTerms.a_rel_sound.
Print Assumptions EvalTerms.aeval_sound.
Print Assumptions EvalTerms.apred_sound.
Print Assumptions EvalTerms.apred_true_holds.
Print Assumptions EvalTerms.apred_false_fails.

(* SpecTransfer (11 theorems) *)
Print Assumptions SpecTransfer.reduce_sound.
Print Assumptions SpecTransfer.reduce_bottom_sound.
Print Assumptions SpecTransfer.annot_status_sound.
Print Assumptions SpecTransfer.annot_check_keeps_state.
Print Assumptions SpecTransfer.annot_transfer_sound.
Print Assumptions SpecTransfer.locs_zone_sound.
Print Assumptions SpecTransfer.havoc_sound.
Print Assumptions SpecTransfer.call_transfer_sound.
Print Assumptions SpecTransfer.call_requires_status_sound.
Print Assumptions SpecTransfer.complete_status_sound.
Print Assumptions SpecTransfer.disjoint_status_sound.

(* UpstreamModels (13 theorems) *)
Print Assumptions UpstreamModels.reduce_nexists_sound.
Print Assumptions UpstreamModels.reduce_aligned_sound.
Print Assumptions UpstreamModels.subset_status_sound.
Print Assumptions UpstreamModels.comprehension_sound.
Print Assumptions UpstreamModels.set_separated_sound.
Print Assumptions UpstreamModels.reduce_not_initialized_sound.
Print Assumptions UpstreamModels.cast_bool_sound.
Print Assumptions UpstreamModels.block_length_etype_sound.
Print Assumptions UpstreamModels.cast_f2i_sound.
Print Assumptions UpstreamModels.narrow_by_real_sound.
Print Assumptions UpstreamModels.valid_const_sound.
Print Assumptions UpstreamModels.valid_at_sound.
Print Assumptions UpstreamModels.behavior_clause_status_sound.

(* LogicEvalApi (30 theorems) *)
Print Assumptions LogicEvalApi.api_itv_single_sound.
Print Assumptions LogicEvalApi.api_itv_range_sound.
Print Assumptions LogicEvalApi.api_itv_mem_sound.
Print Assumptions LogicEvalApi.api_state_empty_sound.
Print Assumptions LogicEvalApi.api_state_set_sound.
Print Assumptions LogicEvalApi.api_eval_term_sound.
Print Assumptions LogicEvalApi.api_eval_pred_sound.
Print Assumptions LogicEvalApi.api_valid_sound.
Print Assumptions LogicEvalApi.api_separated_sound.
Print Assumptions LogicEvalApi.api_initialized_sound.
Print Assumptions LogicEvalApi.api_reduce_sound.
Print Assumptions LogicEvalApi.api_annot_sound.
Print Assumptions LogicEvalApi.api_annot_check_identity.
Print Assumptions LogicEvalApi.api_locs_zone_sound.
Print Assumptions LogicEvalApi.api_call_sound.
Print Assumptions LogicEvalApi.api_complete_sound.
Print Assumptions LogicEvalApi.api_disjoint_sound.
Print Assumptions LogicEvalApi.api_reduce_nexists_sound.
Print Assumptions LogicEvalApi.api_reduce_aligned_sound.
Print Assumptions LogicEvalApi.api_subset_sound.
Print Assumptions LogicEvalApi.api_comprehension_sound.
Print Assumptions LogicEvalApi.api_set_separated_sound.
Print Assumptions LogicEvalApi.api_reduce_not_initialized_sound.
Print Assumptions LogicEvalApi.api_cast_bool_sound.
Print Assumptions LogicEvalApi.api_block_length_etype_sound.
Print Assumptions LogicEvalApi.api_cast_f2i_sound.
Print Assumptions LogicEvalApi.api_narrow_by_real_sound.
Print Assumptions LogicEvalApi.api_valid_const_sound.
Print Assumptions LogicEvalApi.api_valid_at_sound.
Print Assumptions LogicEvalApi.api_behavior_clause_sound.

(* LogicCompCertBridge (19 theorems) *)
Print Assumptions LogicCompCertBridge.bridge_view_load.
Print Assumptions LogicCompCertBridge.bridge_valid_range_perm.
Print Assumptions LogicCompCertBridge.bridge_valid_status_range_perm.
Print Assumptions LogicCompCertBridge.bridge_valid_int_store.
Print Assumptions LogicCompCertBridge.bridge_valid_read_int_load.
Print Assumptions LogicCompCertBridge.bridge_separated_store_load.
Print Assumptions LogicCompCertBridge.bridge_offset_base_addr.
Print Assumptions LogicCompCertBridge.bridge_block_length_bound.
Print Assumptions LogicCompCertBridge.bridge_initialized_load.
Print Assumptions LogicCompCertBridge.bridge_cast_unsigned.
Print Assumptions LogicCompCertBridge.bridge_cast_signed.
Print Assumptions LogicCompCertBridge.bridge_binop_wraps.
Print Assumptions LogicCompCertBridge.bridge_binop_exact.
Print Assumptions LogicCompCertBridge.bridge_bnot_signed.
Print Assumptions LogicCompCertBridge.bridge_bnot_unsigned_wraps.
Print Assumptions LogicCompCertBridge.bridge_annot_after_stmt.
Print Assumptions LogicCompCertBridge.bridge_contract_transfer.
Print Assumptions LogicCompCertBridge.bridge_example_store_satisfies.
Print Assumptions LogicCompCertBridge.bridge_example_store_transfer.

(* NegativeWitnesses (44 theorems) *)
Print Assumptions NegativeWitnesses.fixed_bnot_unsigned_etype_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_bnot_unsigned_etype_stale_type.
Print Assumptions NegativeWitnesses.companion_bnot_unsigned_etype_concrete_true.
Print Assumptions NegativeWitnesses.companion_bnot_unsigned_etype_upstream_invalid.
Print Assumptions NegativeWitnesses.companion_bnot_unsigned_etype_fixed_valid.
Print Assumptions NegativeWitnesses.refute_bnot_unsigned_etype.
Print Assumptions NegativeWitnesses.companion_bnot_unsigned_etype_upstream_stops.
Print Assumptions NegativeWitnesses.companion_bnot_unsigned_etype_fixed_continues.
Print Assumptions NegativeWitnesses.fixed_nexists_positive_reduce_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_nexists_positive_reduce_holds.
Print Assumptions NegativeWitnesses.refute_nexists_positive_reduce.
Print Assumptions NegativeWitnesses.fixed_not_aligned_reduce_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_not_aligned_reduce.
Print Assumptions NegativeWitnesses.companion_not_aligned_reduce_fixed_keeps.
Print Assumptions NegativeWitnesses.fixed_subset_maybe_empty_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_subset_maybe_empty.
Print Assumptions NegativeWitnesses.companion_subset_maybe_empty_left.
Print Assumptions NegativeWitnesses.companion_subset_maybe_empty_fixed_unknown.
Print Assumptions NegativeWitnesses.fixed_not_initialized_aggregate_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_not_initialized_aggregate.
Print Assumptions NegativeWitnesses.companion_not_initialized_aggregate_fixed_keeps.
Print Assumptions NegativeWitnesses.fixed_bool_cast_noop_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_bool_cast_noop.
Print Assumptions NegativeWitnesses.companion_bool_cast_noop_fixed_one.
Print Assumptions NegativeWitnesses.fixed_block_length_etype_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_block_length_etype_crash.
Print Assumptions NegativeWitnesses.fixed_float_to_int_cast_range_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_float_to_int_cast_range.
Print Assumptions NegativeWitnesses.companion_float_to_int_cast_range_fixed_alarm.
Print Assumptions NegativeWitnesses.fixed_integer_var_real_narrow_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_integer_var_real_narrow_crash.
Print Assumptions NegativeWitnesses.fixed_valid_const_empty_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_valid_const_empty.
Print Assumptions NegativeWitnesses.companion_valid_const_empty_fixed_valid.
Print Assumptions NegativeWitnesses.fixed_valid_label_ignored_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_valid_label_ignored.
Print Assumptions NegativeWitnesses.companion_valid_label_ignored_fixed_invalid.
Print Assumptions NegativeWitnesses.fixed_inactive_behavior_invalid_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_inactive_behavior_invalid.
Print Assumptions NegativeWitnesses.companion_inactive_behavior_invalid_fixed_unknown.
Print Assumptions NegativeWitnesses.fixed_comprehension_under_separated_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_comprehension_under_separated.
Print Assumptions NegativeWitnesses.companion_comprehension_under_separated_invalid.
Print Assumptions NegativeWitnesses.companion_comprehension_under_separated_fixed_unknown.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
(** ========================================================================= *)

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

(* LOGIC_EVAL_CORE: 64 operations. *)
Extraction "logic_eval_core_rocq.ml"
  LogicEvalApi.api_itv_single
  LogicEvalApi.api_itv_range
  LogicEvalApi.api_itv_mem
  LogicEvalApi.api_itv_bounds
  LogicEvalApi.api_aval_int
  LogicEvalApi.api_aval_ptr
  LogicEvalApi.api_cell_val
  LogicEvalApi.api_cell_uninit
  LogicEvalApi.api_state_empty
  LogicEvalApi.api_state_set
  LogicEvalApi.api_state_find
  LogicEvalApi.api_base_valid
  LogicEvalApi.api_base_invalid
  LogicEvalApi.api_env_make
  LogicEvalApi.api_env_here
  LogicEvalApi.api_cenv_make
  LogicEvalApi.api_etype
  LogicEvalApi.api_eval_term
  LogicEvalApi.api_eval_pred
  LogicEvalApi.api_eval_term_upstream
  LogicEvalApi.api_eval_pred_upstream
  LogicEvalApi.api_concrete_term
  LogicEvalApi.api_concrete_pred
  LogicEvalApi.api_valid
  LogicEvalApi.api_separated
  LogicEvalApi.api_initialized
  LogicEvalApi.api_concrete_valid
  LogicEvalApi.api_concrete_separated
  LogicEvalApi.api_reduce
  LogicEvalApi.api_annot
  LogicEvalApi.api_locs_zone
  LogicEvalApi.api_in_zone
  LogicEvalApi.api_call
  LogicEvalApi.api_complete
  LogicEvalApi.api_disjoint
  LogicEvalApi.api_reduce_nexists
  LogicEvalApi.api_reduce_nexists_upstream
  LogicEvalApi.api_bottom_to_option
  LogicEvalApi.api_reduce_aligned
  LogicEvalApi.api_reduce_aligned_upstream
  LogicEvalApi.api_set_make
  LogicEvalApi.api_subset
  LogicEvalApi.api_subset_upstream
  LogicEvalApi.api_comprehension
  LogicEvalApi.api_comprehension_upstream
  LogicEvalApi.api_set_separated
  LogicEvalApi.api_reduce_not_initialized
  LogicEvalApi.api_reduce_not_initialized_upstream
  LogicEvalApi.api_cast_bool
  LogicEvalApi.api_cast_bool_upstream
  LogicEvalApi.api_int_only_res_type
  LogicEvalApi.api_block_length_etype
  LogicEvalApi.api_block_length_etype_upstream
  LogicEvalApi.api_cast_f2i
  LogicEvalApi.api_cast_f2i_upstream
  LogicEvalApi.api_narrow_by_real
  LogicEvalApi.api_narrow_by_real_upstream
  LogicEvalApi.api_num_add_int
  LogicEvalApi.api_valid_const
  LogicEvalApi.api_valid_const_upstream
  LogicEvalApi.api_valid_at
  LogicEvalApi.api_valid_at_upstream
  LogicEvalApi.api_behavior_clause
  LogicEvalApi.api_behavior_clause_upstream.
