From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From KernelSpecVerified Require
  KernelSpecTypes PropertyConsolidation GhostNonInterference SpecPopulate ReducValue2Acsl
  KernelSpecApi KernelSpecCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem of every KernelSpec_core file.     *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions PropertyConsolidation.consolidation_sound.
Print Assumptions PropertyConsolidation.justified_consolidated_valid.
Print Assumptions PropertyConsolidation.false_reachable_reported.
Print Assumptions PropertyConsolidation.consolidation_iter_sound.
Print Assumptions PropertyConsolidation.justified_iter_valid.
Print Assumptions PropertyConsolidation.false_reachable_iter_reported.
Print Assumptions PropertyConsolidation.classify_sound.
Print Assumptions PropertyConsolidation.dump_valid_exact.
Print Assumptions PropertyConsolidation.merge_dead_requires_invalid_hyp.
Print Assumptions PropertyConsolidation.conflict_valid_not_dead.
Print Assumptions PropertyConsolidation.callsite_proxy_sound.
Print Assumptions PropertyConsolidation.proxy_empty_conservative.
Print Assumptions PropertyConsolidation.proxy_direct_agree.
Print Assumptions GhostNonInterference.ghost_check_sound.
Print Assumptions GhostNonInterference.ghost_terminates.
Print Assumptions GhostNonInterference.ghost_erasure_sound.
Print Assumptions GhostNonInterference.ghost_check_refines_upstream.
Print Assumptions GhostNonInterference.ghost_term_frame.
Print Assumptions GhostNonInterference.ghost_term_terminates.
Print Assumptions GhostNonInterference.ghost_erasure_term_sound.
Print Assumptions GhostNonInterference.ghost_check_implies_term.
Print Assumptions SpecPopulate.inferred_assigns_sound.
Print Assumptions SpecPopulate.populate_assigns_sound.
Print Assumptions SpecPopulate.allocates_sound.
Print Assumptions SpecPopulate.asm_contract_sound.
Print Assumptions SpecPopulate.asm_no_clobber_agree.
Print Assumptions ReducValue2Acsl.b2q_exact.
Print Assumptions ReducValue2Acsl.congruence_pred_sound.
Print Assumptions ReducValue2Acsl.value2acsl_sound.
Print Assumptions ReducValue2Acsl.value2acsl_itv_opt_bounded.
Print Assumptions ReducValue2Acsl.value2acsl_top_and_empty_trivial.
Print Assumptions ReducValue2Acsl.value2acsl_float_empty_nan.
Print Assumptions ReducValue2Acsl.float_bound_exact.
Print Assumptions ReducValue2Acsl.value2acsl_agree_small.
Print Assumptions ReducValue2Acsl.value2acsl_agree_itv.
Print Assumptions ReducValue2Acsl.reduc_inject_sound.
Print Assumptions ReducValue2Acsl.reduc_inject_acyclic.
Print Assumptions NegativeWitnesses.refute_buggy_cycle_memo_order.
Print Assumptions NegativeWitnesses.fixed_cycle_memo_order_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_cycle_memo_order_values.
Print Assumptions NegativeWitnesses.refute_buggy_classify_invalid_under_hyp.
Print Assumptions NegativeWitnesses.fixed_classify_invalid_under_hyp_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_classify_invalid_under_hyp_unknown_reviewed.
Print Assumptions NegativeWitnesses.refute_buggy_callsite_fptr_proxy.
Print Assumptions NegativeWitnesses.fixed_callsite_fptr_proxy_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_callsite_fptr_proxy_values.
Print Assumptions NegativeWitnesses.refute_buggy_false_reachable_dead.
Print Assumptions NegativeWitnesses.fixed_false_reachable_dead_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_false_reachable_dead_values.
Print Assumptions NegativeWitnesses.refute_buggy_ghost_builtin_write.
Print Assumptions NegativeWitnesses.fixed_ghost_builtin_write_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_ghost_builtin_write_rejected.
Print Assumptions NegativeWitnesses.refute_buggy_ghost_nonterm_call.
Print Assumptions NegativeWitnesses.fixed_ghost_nonterm_call_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_ghost_nonterm_call_rejected.
Print Assumptions NegativeWitnesses.companion_ghost_nonterm_call_term_checker.
Print Assumptions NegativeWitnesses.companion_ghost_nonterm_call_verker_erasure.
Print Assumptions NegativeWitnesses.refute_buggy_reduc_nan_false.
Print Assumptions NegativeWitnesses.fixed_reduc_nan_false_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_reduc_nan_false_values.
Print Assumptions NegativeWitnesses.refute_buggy_reduc_float_bound_inward.
Print Assumptions NegativeWitnesses.fixed_reduc_float_bound_inward_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_reduc_float_bound_inward_literals.
Print Assumptions NegativeWitnesses.refute_buggy_reduc_congruence_negative.
Print Assumptions NegativeWitnesses.fixed_reduc_congruence_negative_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_reduc_congruence_negative_values.
Print Assumptions NegativeWitnesses.refute_buggy_infer_assigns_ptr_to_ptr.
Print Assumptions NegativeWitnesses.fixed_infer_assigns_ptr_to_ptr_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_infer_assigns_ptr_to_ptr_values.
Print Assumptions NegativeWitnesses.refute_buggy_asm_memory_clobber.
Print Assumptions NegativeWitnesses.fixed_asm_memory_clobber_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_allocates_nothing.
Print Assumptions NegativeWitnesses.fixed_allocates_nothing_satisfies_spec.
Print Assumptions KernelSpecCompCertBridge.bridge_ghost_erasure_sound.
Print Assumptions KernelSpecCompCertBridge.bridge_ghost_store_frame.
Print Assumptions KernelSpecCompCertBridge.bridge_nonghost_store_observable.
Print Assumptions KernelSpecCompCertBridge.bridge_assigns_frame.
Print Assumptions KernelSpecCompCertBridge.bridge_unassigned_write_observable.
Print Assumptions KernelSpecCompCertBridge.bridge_c_mod_truncates.
Print Assumptions KernelSpecCompCertBridge.bridge_c_mod_floor_encoding.
Print Assumptions KernelSpecCompCertBridge.bridge_third_is_c_division.
Print Assumptions KernelSpecCompCertBridge.bridge_float_bound_excludes.
Print Assumptions KernelSpecCompCertBridge.bridge_1e308_above_literal.
Print Assumptions KernelSpecCompCertBridge.bridge_nan_unordered.
Print Assumptions KernelSpecCompCertBridge.bridge_consolidation_clight.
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(** Flocq's [Binary.BSN2B'] has an absurd [B754_nan] branch (its proof
    argument excludes NaN), which plain extraction turns into
    [assert false]. It is replaced by the total conversion [BSN2B] with a
    canonical NaN; on every non-NaN input both definitions agree. *)
Extract Constant Flocq.IEEE754.Binary.BSN2B' =>
  "(fun prec emax x -> bSN2B prec emax (B754_nan0 (false, Zarith_shim.z_one)) x)".

(* KERNEL_SPEC_CORE: 35 operations. *)
Extraction "kernel_spec_core_rocq.ml"
  KernelSpecApi.api_local_status
  KernelSpecApi.api_reduce
  KernelSpecApi.api_merge
  KernelSpecApi.api_merge_upstream
  KernelSpecApi.api_consolidate
  KernelSpecApi.api_consolidate_upstream
  KernelSpecApi.api_dump
  KernelSpecApi.api_classify
  KernelSpecApi.api_classify_upstream
  KernelSpecApi.api_rsev
  KernelSpecApi.api_proxy
  KernelSpecApi.api_proxy_upstream
  KernelSpecApi.api_ghost_check
  KernelSpecApi.api_ghost_check_upstream
  KernelSpecApi.api_ghost_check_term
  KernelSpecApi.api_ghost_exec
  KernelSpecApi.api_ghost_erase
  KernelSpecApi.api_ghost_eval
  KernelSpecApi.api_ghost_agree_on
  KernelSpecApi.api_infer_assigns
  KernelSpecApi.api_infer_assigns_upstream
  KernelSpecApi.api_populate_assigns
  KernelSpecApi.api_populate_assigns_upstream
  KernelSpecApi.api_populate_allocates
  KernelSpecApi.api_populate_allocates_upstream
  KernelSpecApi.api_covers
  KernelSpecApi.api_asm_assigns
  KernelSpecApi.api_asm_assigns_upstream
  KernelSpecApi.api_asm_covers
  KernelSpecApi.api_value2acsl
  KernelSpecApi.api_value2acsl_upstream
  KernelSpecApi.api_eval_pred
  KernelSpecApi.api_in_gamma
  KernelSpecApi.api_ext_bits
  KernelSpecApi.api_q12.
