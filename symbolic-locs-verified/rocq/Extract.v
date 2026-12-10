From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified CvalSpec CvalLattice.
From HptmapVerified Require Import HptTree HptTreeOps HptCombine HptPredicates.
From SymbolicLocsVerified Require
  SymLocTypes SymLocState SymLocDomain SymLocsCexp SymLocApi SymLocCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of the symbolic-locations files.     *)
(** SymLocTypes (20), SymLocState (55), SymLocDomain (43), SymLocsCexp (25), SymLocApi (22), SymLocCompCertBridge (33), NegativeWitnesses (24) = 222 theorems.
    Classes: a theorem is closed under the global context, or uses only the
    4 standard Stdlib.Reals axioms that the Flocq-based concretization of
    abstract values brings in; SymLocCompCertBridge.v may also use the
    CompCert Events parameters (Events.external_functions_sem, Events.inline_assembly_sem). *)
(** ========================================================================= *)

(* SymLocTypes (20 theorems) *)
Print Assumptions SymLocTypes.sym_expr_cmp_refl.
Print Assumptions SymLocTypes.sym_expr_cmp_eq.
Print Assumptions SymLocTypes.sym_expr_eqb_eq.
Print Assumptions SymLocTypes.sym_expr_eq_dec.
Print Assumptions SymLocTypes.sym_expr_cmp_antisym.
Print Assumptions SymLocTypes.sym_expr_cmp_trans.
Print Assumptions SymLocTypes.raw_eval_lval.
Print Assumptions SymLocTypes.float64_signed_zeros_distinct.
Print Assumptions SymLocTypes.float32_signed_zeros_distinct.
Print Assumptions SymLocTypes.wrap_int_bitfield_3.
Print Assumptions SymLocTypes.wrap_int_bitfield_5_signed.
Print Assumptions SymLocTypes.raw_eval_frame.
Print Assumptions SymLocTypes.expr_zone_footprint.
Print Assumptions SymLocTypes.indirect_zone_addr_footprint.
Print Assumptions SymLocTypes.expr_zone_frame.
Print Assumptions SymLocTypes.key_valid_frame_zone.
Print Assumptions SymLocTypes.key_valid_frame_bases.
Print Assumptions SymLocTypes.kadd_sorted.
Print Assumptions SymLocTypes.kremove_sorted.
Print Assumptions SymLocTypes.gamma_state_volatile_stable.

(* SymLocState (55 theorems) *)
Print Assumptions SymLocState.sl_top_wf.
Print Assumptions SymLocState.sl_top_sound.
Print Assumptions SymLocState.sl_find_sound.
Print Assumptions SymLocState.sl_remove_key_hc_wf.
Print Assumptions SymLocState.sl_remove_key_wf.
Print Assumptions SymLocState.sl_remove_key_hc_sound.
Print Assumptions SymLocState.sl_remove_key_sound.
Print Assumptions SymLocState.sl_remove_keys_hc_wf.
Print Assumptions SymLocState.sl_remove_keys_wf.
Print Assumptions SymLocState.sl_remove_keys_hc_sound.
Print Assumptions SymLocState.sl_remove_keys_sound.
Print Assumptions SymLocState.sl_add_key_hc_wf.
Print Assumptions SymLocState.sl_add_key_wf.
Print Assumptions SymLocState.sl_add_key_hc_sound.
Print Assumptions SymLocState.sl_add_key_sound.
Print Assumptions SymLocState.sl_kill_hc_wf.
Print Assumptions SymLocState.sl_kill_wf.
Print Assumptions SymLocState.sl_kill_hc_sound.
Print Assumptions SymLocState.sl_kill_sound.
Print Assumptions SymLocState.sl_remove_bases_hc_wf.
Print Assumptions SymLocState.sl_remove_bases_wf.
Print Assumptions SymLocState.sl_remove_bases_hc_sound.
Print Assumptions SymLocState.sl_remove_bases_sound.
Print Assumptions SymLocState.sl_remove_by_deps_hc_wf.
Print Assumptions SymLocState.sl_remove_by_deps_wf.
Print Assumptions SymLocState.sl_remove_by_deps_hc_sound.
Print Assumptions SymLocState.sl_remove_by_deps_sound.
Print Assumptions SymLocState.sl_remove_by_syn_wf.
Print Assumptions SymLocState.sl_prune_hc_wf.
Print Assumptions SymLocState.sl_prune_wf.
Print Assumptions SymLocState.sl_prune_hc_sound.
Print Assumptions SymLocState.sl_prune_sound.
Print Assumptions SymLocState.sl_prune_keeps_only.
Print Assumptions SymLocState.sl_join_hc_wf.
Print Assumptions SymLocState.sl_join_wf.
Print Assumptions SymLocState.sl_join_hc_sound_l.
Print Assumptions SymLocState.sl_join_sound_l.
Print Assumptions SymLocState.sl_join_hc_sound_r.
Print Assumptions SymLocState.sl_join_sound_r.
Print Assumptions SymLocState.sl_widen_hc_wf.
Print Assumptions SymLocState.sl_widen_wf.
Print Assumptions SymLocState.sl_widen_hc_sound_l.
Print Assumptions SymLocState.sl_widen_sound_l.
Print Assumptions SymLocState.sl_widen_hc_sound_r.
Print Assumptions SymLocState.sl_widen_sound_r.
Print Assumptions SymLocState.sl_narrow_wf.
Print Assumptions SymLocState.sl_narrow_sound.
Print Assumptions SymLocState.sl_is_included_hc_sound.
Print Assumptions SymLocState.sl_is_included_sound.
Print Assumptions SymLocState.sl_is_included_top.
Print Assumptions SymLocState.sl_top_sorted.
Print Assumptions SymLocState.sl_remove_key_sorted.
Print Assumptions SymLocState.sl_remove_keys_sorted.
Print Assumptions SymLocState.sl_add_key_sorted.
Print Assumptions SymLocState.sl_combine_sorted.

(* SymLocDomain (43 theorems) *)
Print Assumptions SymLocDomain.interesting_exp_not_comparison.
Print Assumptions SymLocDomain.interesting_exp_not_address.
Print Assumptions SymLocDomain.sl_update_wf.
Print Assumptions SymLocDomain.sl_update_sound.
Print Assumptions SymLocDomain.sl_assume_wf.
Print Assumptions SymLocDomain.sl_assume_sound.
Print Assumptions SymLocDomain.sl_extract_sound.
Print Assumptions SymLocDomain.sl_store_value_wf.
Print Assumptions SymLocDomain.sl_assign_wf.
Print Assumptions SymLocDomain.sl_store_value_sound.
Print Assumptions SymLocDomain.sl_store_indeterminate_sound.
Print Assumptions SymLocDomain.sl_assign_value_sound.
Print Assumptions SymLocDomain.sl_assign_invalidate_sound.
Print Assumptions SymLocDomain.sl_logic_assign_wf.
Print Assumptions SymLocDomain.sl_logic_assign_sound.
Print Assumptions SymLocDomain.sl_enter_scope_wf.
Print Assumptions SymLocDomain.sl_enter_scope_sound.
Print Assumptions SymLocDomain.sl_leave_scope_wf.
Print Assumptions SymLocDomain.sl_leave_scope_sound.
Print Assumptions SymLocDomain.sl_free_wf.
Print Assumptions SymLocDomain.sl_free_sound.
Print Assumptions SymLocDomain.sl_overwrite_wf.
Print Assumptions SymLocDomain.sl_overwrite_sound.
Print Assumptions SymLocDomain.raw_eval_rename.
Print Assumptions SymLocDomain.sl_remove_bases_rename_sound.
Print Assumptions SymLocDomain.sl_start_call_wf.
Print Assumptions SymLocDomain.sl_start_call_sound.
Print Assumptions SymLocDomain.sl_start_recursive_call_sound.
Print Assumptions SymLocDomain.sl_finalize_call_wf.
Print Assumptions SymLocDomain.sl_finalize_call_sound.
Print Assumptions SymLocDomain.sl_finalize_recursive_call_sound.
Print Assumptions SymLocDomain.sl_filter_hc_bindings.
Print Assumptions SymLocDomain.sl_filter_bindings.
Print Assumptions SymLocDomain.sl_filter_hc_sound.
Print Assumptions SymLocDomain.sl_filter_sound.
Print Assumptions SymLocDomain.sl_rebuild_hc_wf.
Print Assumptions SymLocDomain.sl_rebuild_wf.
Print Assumptions SymLocDomain.sl_rebuild_hc_sound.
Print Assumptions SymLocDomain.sl_rebuild_sound.
Print Assumptions SymLocDomain.sl_reuse_hc_wf.
Print Assumptions SymLocDomain.sl_reuse_wf.
Print Assumptions SymLocDomain.sl_reuse_hc_sound.
Print Assumptions SymLocDomain.sl_reuse_sound.

(* SymLocsCexp (25 theorems) *)
Print Assumptions SymLocsCexp.sl_update_hc_wf.
Print Assumptions SymLocsCexp.sl_update_hc_sound.
Print Assumptions SymLocsCexp.sl_store_value_hc_wf.
Print Assumptions SymLocsCexp.sl_assign_lval_hc_wf.
Print Assumptions SymLocsCexp.sl_store_value_hc_sound.
Print Assumptions SymLocsCexp.sl_assign_lval_hc_value_sound.
Print Assumptions SymLocsCexp.sl_assign_lval_hc_invalidate_sound.
Print Assumptions SymLocsCexp.sl_logic_assign_dispatch_hc_wf.
Print Assumptions SymLocsCexp.sl_logic_assign_dispatch_free_hc_sound.
Print Assumptions SymLocsCexp.sl_start_call_hc_wf.
Print Assumptions SymLocsCexp.sl_start_recursive_call_hc_sound.
Print Assumptions SymLocsCexp.sl_finalize_call_hc_wf.
Print Assumptions SymLocsCexp.sl_finalize_recursive_call_hc_sound.
Print Assumptions SymLocsCexp.lower_clval_is_lval.
Print Assumptions SymLocsCexp.lower_cexp_bool_cast_rejected.
Print Assumptions SymLocsCexp.lower_cexp_inexact_float32_rejected.
Print Assumptions SymLocsCexp.lower_coffset_bitfield_rejected.
Print Assumptions SymLocsCexp.lower_coffset_unaligned_rejected.
Print Assumptions SymLocsCexp.lower_coffset_preserves_ptr.
Print Assumptions SymLocsCexp.lower_caddr_is_ptr.
Print Assumptions SymLocsCexp.zone_of_bit_entries_wf.
Print Assumptions SymLocsCexp.byte_of_bit_mono.
Print Assumptions SymLocsCexp.zone_of_bit_entry_sound.
Print Assumptions SymLocsCexp.sl_state_cmp_refl.
Print Assumptions SymLocsCexp.sl_state_eqb_refl.

(* SymLocApi (22 theorems) *)
Print Assumptions SymLocApi.api_mem_make_cell.
Print Assumptions SymLocApi.api_top_wf.
Print Assumptions SymLocApi.api_top_sound.
Print Assumptions SymLocApi.api_extract_sound.
Print Assumptions SymLocApi.api_add_key_sound.
Print Assumptions SymLocApi.api_kill_sound.
Print Assumptions SymLocApi.api_join_sound_l.
Print Assumptions SymLocApi.api_join_sound_r.
Print Assumptions SymLocApi.api_widen_sound_l.
Print Assumptions SymLocApi.api_widen_sound_r.
Print Assumptions SymLocApi.api_is_included_sound.
Print Assumptions SymLocApi.api_update_sound.
Print Assumptions SymLocApi.api_assign_value_sound.
Print Assumptions SymLocApi.api_leave_scope_sound.
Print Assumptions SymLocApi.api_free_sound.
Print Assumptions SymLocApi.api_finalize_recursive_call_sound.
Print Assumptions SymLocApi.api_start_recursive_call_sound.
Print Assumptions SymLocApi.api_reuse_sound.
Print Assumptions SymLocApi.api_join_hc_sound_l.
Print Assumptions SymLocApi.api_is_included_hc_sound.
Print Assumptions SymLocApi.api_assign_lval_hc_value_sound.
Print Assumptions SymLocApi.api_logic_assign_dispatch_free_hc_sound.

(* SymLocCompCertBridge (33 theorems) *)
Print Assumptions SymLocCompCertBridge.conc_of_val_int_signed.
Print Assumptions SymLocCompCertBridge.conc_of_val_ptr.
Print Assumptions SymLocCompCertBridge.conc_of_val_ptr_base_positive.
Print Assumptions SymLocCompCertBridge.conc_of_val_float_signed_zeros_distinct.
Print Assumptions SymLocCompCertBridge.conc_of_val_single_signed_zeros_distinct.
Print Assumptions SymLocCompCertBridge.conc_of_val_signedness_matters.
Print Assumptions SymLocCompCertBridge.val_in_aval_join_l.
Print Assumptions SymLocCompCertBridge.val_in_aval_join_r.
Print Assumptions SymLocCompCertBridge.eval_expr_det.
Print Assumptions SymLocCompCertBridge.eval_lvalue_det.
Print Assumptions SymLocCompCertBridge.mem_load_store_disjoint.
Print Assumptions SymLocCompCertBridge.eval_expr_store_iff.
Print Assumptions SymLocCompCertBridge.bridge_lookup_sound.
Print Assumptions SymLocCompCertBridge.bridge_lookup_evaluates.
Print Assumptions SymLocCompCertBridge.bridge_lookup_pointer_base.
Print Assumptions SymLocCompCertBridge.clight_join_sound_l.
Print Assumptions SymLocCompCertBridge.clight_join_sound_r.
Print Assumptions SymLocCompCertBridge.eval_expr_set_temp_iff.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sskip.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sbreak.
Print Assumptions SymLocCompCertBridge.bridge_stmt_scontinue.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sset.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sset_kill.
Print Assumptions SymLocCompCertBridge.bridge_sassign_frame.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sassign.
Print Assumptions SymLocCompCertBridge.bridge_stmt_ssequence.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sifthenelse.
Print Assumptions SymLocCompCertBridge.bridge_stmt_sloop.
Print Assumptions SymLocCompCertBridge.bridge_example1_stmt_sound.
Print Assumptions SymLocCompCertBridge.bridge_example1_constant_propagation.
Print Assumptions SymLocCompCertBridge.bridge_example2_memory_sassign.
Print Assumptions SymLocCompCertBridge.bridge_example3_loop_invariant.
Print Assumptions SymLocCompCertBridge.bridge_example3_lookup_after_loop.

(* NegativeWitnesses (24 theorems) *)
Print Assumptions NegativeWitnesses.fixed_memexec_stale_reuse_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_memexec_stale_reuse_keeps_key.
Print Assumptions NegativeWitnesses.refute_memexec_stale_reuse.
Print Assumptions NegativeWitnesses.companion_memexec_stale_reuse_fixed_drops_key.
Print Assumptions NegativeWitnesses.fixed_memexec_merge_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_memexec_merge_crash.
Print Assumptions NegativeWitnesses.companion_memexec_merge_crash_fixed_keeps_current.
Print Assumptions NegativeWitnesses.fixed_free_dangling_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_free_dangling.
Print Assumptions NegativeWitnesses.companion_free_dangling_fixed_drops_key.
Print Assumptions NegativeWitnesses.fixed_recursive_finalize_stale_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_recursive_finalize_stale.
Print Assumptions NegativeWitnesses.companion_recursive_finalize_stale_fixed_drops_key.
Print Assumptions NegativeWitnesses.fixed_recursive_start_stale_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_recursive_start_stale_keeps_key.
Print Assumptions NegativeWitnesses.refute_recursive_start_stale.
Print Assumptions NegativeWitnesses.companion_recursive_start_stale_fixed_drops_key.
Print Assumptions NegativeWitnesses.fixed_leave_scope_syntactic_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_leave_scope_syntactic.
Print Assumptions NegativeWitnesses.companion_leave_scope_syntactic_fixed_drops_key.
Print Assumptions NegativeWitnesses.fixed_assign_self_reference_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_assign_self_reference.
Print Assumptions NegativeWitnesses.companion_assign_self_reference_fixed_drops_key.
Print Assumptions NegativeWitnesses.companion_widen_orphan_zone_upstream.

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
Extract Inlined Constant Z.testbit => "(fun z n -> if Zarith_shim.z_ltb n Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr z n) Zarith_shim.z_one) Zarith_shim.z_one)".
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

(* SYMBOLIC_LOCS_CORE: 121 operations. *)
Extraction "symbolic_locs_core_rocq.ml"
  SymLocApi.api_ty_int
  SymLocApi.api_ty_float
  SymLocApi.api_ty_ptr
  SymLocApi.api_econst_int
  SymLocApi.api_econst_float
  SymLocApi.api_elvar
  SymLocApi.api_elmem
  SymLocApi.api_eaddrof
  SymLocApi.api_eunop
  SymLocApi.api_ebinop
  SymLocApi.api_ecast
  SymLocApi.api_is_lval
  SymLocApi.api_expr_ty
  SymLocApi.api_expr_is_volatile
  SymLocApi.api_sym_expr_cmp
  SymLocApi.api_sym_expr_eqb
  SymLocApi.api_sym_expr_hash
  SymLocApi.api_key_vars
  SymLocApi.api_conc_int
  SymLocApi.api_conc_ptr
  SymLocApi.api_conc_float
  SymLocApi.api_conc_view
  SymLocApi.api_wrap_int
  SymLocApi.api_eval_unop
  SymLocApi.api_eval_binop
  SymLocApi.api_eval_cast
  SymLocApi.api_conc_eq
  SymLocApi.api_mem_make
  SymLocApi.api_mem_write
  SymLocApi.api_mem_kill
  SymLocApi.api_mem_cell
  SymLocApi.api_raw_eval
  SymLocApi.api_eval_addr
  SymLocApi.api_aval_int
  SymLocApi.api_aval_ints
  SymLocApi.api_aval_ptr
  SymLocApi.api_aval_join
  SymLocApi.api_aval_is_included
  SymLocApi.api_aval_bases
  SymLocApi.api_zone_bottom
  SymLocApi.api_zone_base
  SymLocApi.api_zone_range
  SymLocApi.api_zone_join
  SymLocApi.api_zone_intersects
  SymLocApi.api_zone_bases
  SymLocApi.api_top
  SymLocApi.api_empty
  SymLocApi.api_find
  SymLocApi.api_find_zone
  SymLocApi.api_keys
  SymLocApi.api_cardinal
  SymLocApi.api_deps_of
  SymLocApi.api_syn_of
  SymLocApi.api_add_key
  SymLocApi.api_remove_key
  SymLocApi.api_kill
  SymLocApi.api_remove_bases
  SymLocApi.api_prune
  SymLocApi.api_join
  SymLocApi.api_widen
  SymLocApi.api_narrow
  SymLocApi.api_is_included
  SymLocApi.api_entry
  SymLocApi.api_interesting_exp
  SymLocApi.api_update
  SymLocApi.api_assume
  SymLocApi.api_extract
  SymLocApi.api_store_value
  SymLocApi.api_store_indeterminate
  SymLocApi.api_assign
  SymLocApi.api_logic_assign
  SymLocApi.api_enter_scope
  SymLocApi.api_leave_scope
  SymLocApi.api_free
  SymLocApi.api_overwrite
  SymLocApi.api_start_call
  SymLocApi.api_finalize_call
  SymLocApi.api_filter
  SymLocApi.api_rebuild
  SymLocApi.api_reuse
  SymLocApi.api_leave_scope_upstream
  SymLocApi.api_free_upstream
  SymLocApi.api_start_call_upstream
  SymLocApi.api_finalize_call_upstream
  SymLocApi.api_reuse_upstream
  SymLocApi.api_widen_upstream
  SymLocApi.api_hc_default
  SymLocApi.api_add_key_hc
  SymLocApi.api_remove_key_hc
  SymLocApi.api_kill_hc
  SymLocApi.api_remove_bases_hc
  SymLocApi.api_prune_hc
  SymLocApi.api_join_hc
  SymLocApi.api_widen_hc
  SymLocApi.api_is_included_hc
  SymLocApi.api_update_hc
  SymLocApi.api_assume_hc
  SymLocApi.api_store_value_hc
  SymLocApi.api_store_indeterminate_hc
  SymLocApi.api_assign_hc
  SymLocApi.api_assign_lval_hc
  SymLocApi.api_logic_assign_hc
  SymLocApi.api_logic_assign_dispatch_hc
  SymLocApi.api_enter_scope_hc
  SymLocApi.api_leave_scope_hc
  SymLocApi.api_free_hc
  SymLocApi.api_overwrite_hc
  SymLocApi.api_start_call_hc
  SymLocApi.api_finalize_call_hc
  SymLocApi.api_filter_hc
  SymLocApi.api_rebuild_hc
  SymLocApi.api_reuse_hc
  SymLocApi.api_lower_cexp_tagged
  SymLocApi.api_lower_cexp
  SymLocApi.api_lower_clval_tagged
  SymLocApi.api_lower_clval
  SymLocApi.api_zone_of_bit_entries
  SymLocApi.api_state_cmp
  SymLocApi.api_state_eqb
  SymLocApi.api_state_hash
  SymLocApi.api_values_sorted.
