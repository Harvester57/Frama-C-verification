From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From InoutSignVerified Require
  SignValue SimpleMemory SignCexp InoutDomain HcexprsSpec InoutSignApi InoutSignCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of the InoutSign_core files.         *)
(** SignValue (47), SimpleMemory (62), InoutDomain (30), HcexprsSpec (13), InoutSignApi (8), InoutSignCompCertBridge (35), NegativeWitnesses (17) = 212 theorems.
    Classes: a theorem is closed under the global context, or uses only the
    standard Stdlib.Reals axioms that the Flocq-based CompCert floats bring in;
    InoutSignCompCertBridge.v may also use the CompCert Events parameters. *)
(** ========================================================================= *)

(* SignValue (47 theorems) *)
Print Assumptions SignValue.gamma_top.
Print Assumptions SignValue.gamma_empty.
Print Assumptions SignValue.s_join_sound_l.
Print Assumptions SignValue.s_join_sound_r.
Print Assumptions SignValue.s_is_included_sound.
Print Assumptions SignValue.s_narrow_sound.
Print Assumptions SignValue.s_narrow_reduce.
Print Assumptions SignValue.s_is_included_refl.
Print Assumptions SignValue.s_join_upper.
Print Assumptions SignValue.s_join_comm.
Print Assumptions SignValue.inject_int_sound.
Print Assumptions SignValue.inject_int_exact.
Print Assumptions SignValue.sign_constant_sound.
Print Assumptions SignValue.sign_constant_other_top.
Print Assumptions SignValue.neg_unop_sound.
Print Assumptions SignValue.bitwise_not_signed_sound.
Print Assumptions SignValue.bitwise_not_unsigned_sound.
Print Assumptions SignValue.logical_not_sound.
Print Assumptions SignValue.plus_sound.
Print Assumptions SignValue.minus_sound.
Print Assumptions SignValue.mul_sound.
Print Assumptions SignValue.cdiv_sound.
Print Assumptions SignValue.cmod_sound.
Print Assumptions SignValue.bitwise_and_sound.
Print Assumptions SignValue.bitwise_or_sound.
Print Assumptions SignValue.bitwise_xor_sound.
Print Assumptions SignValue.logical_and_sound.
Print Assumptions SignValue.logical_or_sound.
Print Assumptions SignValue.logical_or_zero_imprecise.
Print Assumptions SignValue.rewrap_integer_sound.
Print Assumptions SignValue.wrap_range.
Print Assumptions SignValue.forward_cast_sound.
Print Assumptions SignValue.forward_cast_other_sound.
Print Assumptions SignValue.assume_non_zero_sound.
Print Assumptions SignValue.assume_non_zero_false_complete.
Print Assumptions SignValue.backward_comp_right_sound.
Print Assumptions SignValue.backward_binop_sound.
Print Assumptions SignValue.backward_binop_other.
Print Assumptions SignValue.forward_binop_sound.
Print Assumptions SignValue.forward_div_by_zero_bottom.
Print Assumptions SignValue.forward_unop_sound_neg.
Print Assumptions SignValue.forward_unop_sound_lnot.
Print Assumptions SignValue.forward_unop_sound_bnot_signed.
Print Assumptions SignValue.sign_of_ival_sound.
Print Assumptions SignValue.reduce_product_sound.
Print Assumptions SignValue.reduce_product_bottom.
Print Assumptions SignValue.reduce_product_refines.

(* SimpleMemory (62 theorems) *)
Print Assumptions SimpleMemory.sm_top_wf.
Print Assumptions SimpleMemory.sm_of_list_hc_wf.
Print Assumptions SimpleMemory.gamma_sm_top.
Print Assumptions SimpleMemory.sm_find_sound.
Print Assumptions SimpleMemory.gamma_sm_remove_bases.
Print Assumptions SimpleMemory.sm_add_hc_wf.
Print Assumptions SimpleMemory.sm_add_hc_sound.
Print Assumptions SimpleMemory.sm_add_sound.
Print Assumptions SimpleMemory.sm_add_read_sound.
Print Assumptions SimpleMemory.sm_find_loc_sound.
Print Assumptions SimpleMemory.sm_remove_loc_sound.
Print Assumptions SimpleMemory.sm_remove_loc_top_raises.
Print Assumptions SimpleMemory.sm_remove_loc_fixed_hc_wf.
Print Assumptions SimpleMemory.sm_remove_loc_fixed_hc_sound.
Print Assumptions SimpleMemory.sm_remove_loc_fixed_sound.
Print Assumptions SimpleMemory.sm_remove_variables_hc_wf.
Print Assumptions SimpleMemory.sm_remove_variables_hc_sound.
Print Assumptions SimpleMemory.sm_remove_variables_sound.
Print Assumptions SimpleMemory.sm_join_hc_wf.
Print Assumptions SimpleMemory.sm_join_hc_sound_l.
Print Assumptions SimpleMemory.sm_join_hc_sound_r.
Print Assumptions SimpleMemory.sm_widen_hc_wf.
Print Assumptions SimpleMemory.sm_widen_hc_sound_l.
Print Assumptions SimpleMemory.sm_widen_hc_sound_r.
Print Assumptions SimpleMemory.sm_join_sound_l.
Print Assumptions SimpleMemory.sm_join_sound_r.
Print Assumptions SimpleMemory.sm_widen_sound_l.
Print Assumptions SimpleMemory.sm_widen_sound_r.
Print Assumptions SimpleMemory.sm_is_included_hc_sound.
Print Assumptions SimpleMemory.sm_is_included_sound.
Print Assumptions SimpleMemory.sm_is_included_top.
Print Assumptions SimpleMemory.sm_narrow_hc_wf.
Print Assumptions SimpleMemory.sm_narrow_hc_sound.
Print Assumptions SimpleMemory.sm_narrow_sound.
Print Assumptions SimpleMemory.sm_start_recursive_call_hc_wf.
Print Assumptions SimpleMemory.sm_start_recursive_call_hc_sound.
Print Assumptions SimpleMemory.sm_start_recursive_call_sound.
Print Assumptions SimpleMemory.sm_filter_shape_hc_wf.
Print Assumptions SimpleMemory.sm_filter_shape_hc_sound.
Print Assumptions SimpleMemory.sm_finalize_recursive_call_shape_hc_wf.
Print Assumptions SimpleMemory.sm_finalize_recursive_call_shape_hc_sound.
Print Assumptions SimpleMemory.sm_finalize_recursive_call_sound.
Print Assumptions SimpleMemory.sm_finalize_recursive_collision_aborts.
Print Assumptions SimpleMemory.sm_overwrite_shape_hc_wf.
Print Assumptions SimpleMemory.sm_overwrite_shape_hc_sound.
Print Assumptions SimpleMemory.sm_reuse_shape_hc_wf.
Print Assumptions SimpleMemory.sm_reuse_shape_hc_sound.
Print Assumptions SimpleMemory.sm_reuse_sound.
Print Assumptions SimpleMemory.sd_bind_loc_value_sound.
Print Assumptions SimpleMemory.sd_bind_loc_indeterminate_sound.
Print Assumptions SimpleMemory.sd_leave_scope_sound.
Print Assumptions SimpleMemory.sd_logic_assign_sound.
Print Assumptions SimpleMemory.sign_vsound.
Print Assumptions SimpleMemory.sign_narrow_refines.
Print Assumptions SimpleMemory.sign_add_sound.
Print Assumptions SimpleMemory.sign_find_sound.
Print Assumptions SimpleMemory.sign_join_sound.
Print Assumptions SimpleMemory.sign_join_hc_sound.
Print Assumptions SimpleMemory.sign_is_included_hc_sound.
Print Assumptions SimpleMemory.sign_narrow_sound.
Print Assumptions SimpleMemory.sign_narrow_hc_sound.
Print Assumptions SimpleMemory.sign_add_exact.

(* SignCexp (15 theorems) *)
Print Assumptions SignCexp.sc_sign_code_bound.
Print Assumptions SignCexp.sc_sign_code_inj.
Print Assumptions SignCexp.sc_sign_cmp_refl.
Print Assumptions SignCexp.sc_sign_cmp_eq.
Print Assumptions SignCexp.sc_constant_sound.
Print Assumptions SignCexp.sc_forward_unop_neg_sound.
Print Assumptions SignCexp.sc_forward_unop_lnot_sound.
Print Assumptions SignCexp.sc_forward_unop_bnot_signed_sound.
Print Assumptions SignCexp.sc_find_hc_sound.
Print Assumptions SignCexp.sc_bind_loc_hc_wf.
Print Assumptions SignCexp.sc_bind_loc_hc_value_sound.
Print Assumptions SignCexp.sc_bind_loc_hc_bottom_sound.
Print Assumptions SignCexp.sc_bind_entries_hc_wf.
Print Assumptions SignCexp.sc_assign_hc_wf.
Print Assumptions SignCexp.sc_start_call_hc_wf.
Print Assumptions SignCexp.sc_finalize_call_hc_wf.

(* InoutDomain (30 theorems) *)
Print Assumptions InoutDomain.io_empty_wf.
Print Assumptions InoutDomain.io_top_wf.
Print Assumptions InoutDomain.io_empty_sound.
Print Assumptions InoutDomain.io_top_sound.
Print Assumptions InoutDomain.io_join_sound_l.
Print Assumptions InoutDomain.io_join_sound_r.
Print Assumptions InoutDomain.io_widen_sound_l.
Print Assumptions InoutDomain.io_widen_sound_r.
Print Assumptions InoutDomain.io_narrow_sound.
Print Assumptions InoutDomain.io_is_included_sound.
Print Assumptions InoutDomain.catenate_sound.
Print Assumptions InoutDomain.effects_assign_sound.
Print Assumptions InoutDomain.effects_assume_sound.
Print Assumptions InoutDomain.effects_assign_wf.
Print Assumptions InoutDomain.effects_assume_wf.
Print Assumptions InoutDomain.io_assign_sound.
Print Assumptions InoutDomain.io_assume_sound.
Print Assumptions InoutDomain.io_remove_variables_sound.
Print Assumptions InoutDomain.io_remove_variables_wf.
Print Assumptions InoutDomain.io_logic_assign_sound.
Print Assumptions InoutDomain.io_start_call_sound.
Print Assumptions InoutDomain.io_reuse_sound.
Print Assumptions InoutDomain.io_overwrite_sound.
Print Assumptions InoutDomain.io_rename_wf.
Print Assumptions InoutDomain.io_rename_sound.
Print Assumptions InoutDomain.io_finalize_call_upstream_sound_without_args.
Print Assumptions InoutDomain.io_finalize_call_fixed_sound.
Print Assumptions InoutDomain.io_finalize_call_fixed_rec_sound.
Print Assumptions InoutDomain.io_finalize_call_fixed_no_copies.
Print Assumptions InoutDomain.io_entry_state_fixed_sound.

(* HcexprsSpec (13 theorems) *)
Print Assumptions HcexprsSpec.exp_eqb_fixed_eq.
Print Assumptions HcexprsSpec.exp_eqb_fixed_refl.
Print Assumptions HcexprsSpec.float_eq_upstream_zeros.
Print Assumptions HcexprsSpec.hashcons_fixed_same.
Print Assumptions HcexprsSpec.hashcons_fixed_idempotent.
Print Assumptions HcexprsSpec.hashcons_fixed_satisfies_spec.
Print Assumptions HcexprsSpec.hcexprs_deps_frame.
Print Assumptions HcexprsSpec.syntactic_lvalues_complete.
Print Assumptions HcexprsSpec.lval_eqb_fixed_eq.
Print Assumptions HcexprsSpec.replace_fixed_sound.
Print Assumptions HcexprsSpec.replace_deleted_addrof.
Print Assumptions HcexprsSpec.replace_keeps_inner_index.
Print Assumptions HcexprsSpec.hce_replace_height_bound.

(* InoutSignApi (8 theorems) *)
Print Assumptions InoutSignApi.api_forward_binop_sound.
Print Assumptions InoutSignApi.api_rewrap_integer_sound.
Print Assumptions InoutSignApi.api_hashcons_sound.
Print Assumptions InoutSignApi.api_catenate_sound.
Print Assumptions InoutSignApi.api_sm_add_sound.
Print Assumptions InoutSignApi.api_sm_join_hc_sound.
Print Assumptions InoutSignApi.api_sm_is_included_hc_sound.
Print Assumptions InoutSignApi.api_sm_narrow_hc_sound.

(* InoutSignCompCertBridge (35 theorems) *)
Print Assumptions InoutSignCompCertBridge.signed_repr_wrap.
Print Assumptions InoutSignCompCertBridge.signed_and.
Print Assumptions InoutSignCompCertBridge.signed_or.
Print Assumptions InoutSignCompCertBridge.signed_xor.
Print Assumptions InoutSignCompCertBridge.signed_not.
Print Assumptions InoutSignCompCertBridge.signed_neg.
Print Assumptions InoutSignCompCertBridge.signed_add.
Print Assumptions InoutSignCompCertBridge.signed_sub.
Print Assumptions InoutSignCompCertBridge.signed_mul.
Print Assumptions InoutSignCompCertBridge.signed_divs.
Print Assumptions InoutSignCompCertBridge.bridge_sign_add.
Print Assumptions InoutSignCompCertBridge.bridge_sign_sub.
Print Assumptions InoutSignCompCertBridge.bridge_sign_mul.
Print Assumptions InoutSignCompCertBridge.bridge_sign_and.
Print Assumptions InoutSignCompCertBridge.bridge_sign_or.
Print Assumptions InoutSignCompCertBridge.bridge_sign_xor.
Print Assumptions InoutSignCompCertBridge.bridge_sign_notint.
Print Assumptions InoutSignCompCertBridge.bridge_sign_neg.
Print Assumptions InoutSignCompCertBridge.bridge_sign_notbool.
Print Assumptions InoutSignCompCertBridge.bridge_sign_divs.
Print Assumptions InoutSignCompCertBridge.bridge_sign_backward_cmp.
Print Assumptions InoutSignCompCertBridge.bridge_sign_cast_uchar.
Print Assumptions InoutSignCompCertBridge.bridge_store_write_rel.
Print Assumptions InoutSignCompCertBridge.bridge_load_read_rel.
Print Assumptions InoutSignCompCertBridge.bridge_sign_store.
Print Assumptions InoutSignCompCertBridge.bridge_sign_load.
Print Assumptions InoutSignCompCertBridge.bridge_sign_free.
Print Assumptions InoutSignCompCertBridge.bridge_sign_exec_assign_const.
Print Assumptions InoutSignCompCertBridge.bridge_inout_assign_frame.
Print Assumptions InoutSignCompCertBridge.bridge_inout_assign_outputs.
Print Assumptions InoutSignCompCertBridge.bridge_inout_assign_sure_output.
Print Assumptions InoutSignCompCertBridge.bridge_eval_expr_reads.
Print Assumptions InoutSignCompCertBridge.bridge_eval_exprlist_reads.
Print Assumptions InoutSignCompCertBridge.bridge_exec_stmt_frame.
Print Assumptions InoutSignCompCertBridge.bridge_exec_stmt_outputs.

(* NegativeWitnesses (17 theorems) *)
Print Assumptions NegativeWitnesses.refute_inout_call_args.
Print Assumptions NegativeWitnesses.fixed_inout_call_args_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_inout_call_args_fixed_records_read.
Print Assumptions NegativeWitnesses.refute_inout_recursive_copies.
Print Assumptions NegativeWitnesses.fixed_inout_recursive_copies_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_inout_entry_initializers.
Print Assumptions NegativeWitnesses.fixed_inout_entry_initializers_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_hcexprs_signed_zero.
Print Assumptions NegativeWitnesses.fixed_hcexprs_signed_zero_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_hcexprs_signed_zero_same_hce.
Print Assumptions NegativeWitnesses.companion_hcexprs_signed_zero_values.
Print Assumptions NegativeWitnesses.refute_sm_finalize_collision.
Print Assumptions NegativeWitnesses.fixed_sm_finalize_collision_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_sm_remove_top.
Print Assumptions NegativeWitnesses.fixed_sm_remove_top_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_logical_or_precision_sound.
Print Assumptions NegativeWitnesses.companion_logical_or_precision_imprecise.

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
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

(* Prune unreachable Stdlib Z/Pos/N internal helpers. *)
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
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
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
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub a b))".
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

(* INOUT_SIGN_CORE: 103 operations. *)
Extraction "inout_sign_core_rocq.ml"
  InoutSignApi.api_sign
  InoutSignApi.api_sign_flags
  InoutSignApi.api_sign_top
  InoutSignApi.api_sign_join
  InoutSignApi.api_sign_narrow
  InoutSignApi.api_sign_is_included
  InoutSignApi.api_sign_eqb
  InoutSignApi.api_inject_int
  InoutSignApi.api_neg_unop
  InoutSignApi.api_bitwise_not
  InoutSignApi.api_logical_not
  InoutSignApi.api_plus
  InoutSignApi.api_mul
  InoutSignApi.api_cdiv
  InoutSignApi.api_cmod
  InoutSignApi.api_bitwise_and
  InoutSignApi.api_bitwise_or
  InoutSignApi.api_bitwise_xor
  InoutSignApi.api_logical_and
  InoutSignApi.api_logical_or
  InoutSignApi.api_forward_binop
  InoutSignApi.api_math_binop
  InoutSignApi.api_rewrap_integer
  InoutSignApi.api_wrap
  InoutSignApi.api_forward_cast
  InoutSignApi.api_assume_non_zero
  InoutSignApi.api_backward_comp_right
  InoutSignApi.api_backward_binop
  InoutSignApi.api_cmp_value
  InoutSignApi.api_sign_of_ints
  InoutSignApi.api_reduce_with_ints
  InoutSignApi.api_sign_mem
  InoutSignApi.api_var_info
  InoutSignApi.api_loc_map
  InoutSignApi.api_loc_garbled
  InoutSignApi.api_loc_top
  InoutSignApi.api_sm_top
  InoutSignApi.api_ps_empty
  InoutSignApi.api_ps_add
  InoutSignApi.api_sm_add
  InoutSignApi.api_sm_add_hc
  InoutSignApi.api_sm_find
  InoutSignApi.api_sm_binding
  InoutSignApi.api_sm_bindings
  InoutSignApi.api_sm_of_list
  InoutSignApi.api_sm_of_list_hc
  InoutSignApi.api_sm_remove_upstream
  InoutSignApi.api_sm_remove
  InoutSignApi.api_sm_remove_hc
  InoutSignApi.api_sm_remove_variables
  InoutSignApi.api_sm_remove_variables_hc
  InoutSignApi.api_sm_join
  InoutSignApi.api_sm_join_hc
  InoutSignApi.api_sm_widen_hc
  InoutSignApi.api_sm_is_included
  InoutSignApi.api_sm_is_included_hc
  InoutSignApi.api_sm_narrow
  InoutSignApi.api_sm_narrow_hc
  InoutSignApi.api_sm_filter_shape_hc
  InoutSignApi.api_sm_overwrite_shape_hc
  InoutSignApi.api_sm_reuse
  InoutSignApi.api_sm_reuse_shape_hc
  InoutSignApi.api_sm_start_recursive_call
  InoutSignApi.api_sm_start_recursive_call_hc
  InoutSignApi.api_sm_finalize_recursive_call
  InoutSignApi.api_sm_finalize_recursive_call_shape_hc
  InoutSignApi.api_zone_bottom
  InoutSignApi.api_zone_top
  InoutSignApi.api_zone_var
  InoutSignApi.api_zone_join
  InoutSignApi.api_zone_mem_base
  InoutSignApi.api_zone_is_included
  InoutSignApi.api_io
  InoutSignApi.api_io_view
  InoutSignApi.api_io_empty
  InoutSignApi.api_io_top
  InoutSignApi.api_io_join
  InoutSignApi.api_io_narrow
  InoutSignApi.api_io_is_included
  InoutSignApi.api_catenate
  InoutSignApi.api_io_assign
  InoutSignApi.api_io_assume
  InoutSignApi.api_io_remove_variables
  InoutSignApi.api_io_finalize_call_upstream
  InoutSignApi.api_io_finalize_call
  InoutSignApi.api_io_entry_state_upstream
  InoutSignApi.api_io_entry_state
  InoutSignApi.api_ecint
  InoutSignApi.api_ecreal
  InoutSignApi.api_evar
  InoutSignApi.api_emul
  InoutSignApi.api_eplus
  InoutSignApi.api_eaddrof_var
  InoutSignApi.api_eindex_var
  InoutSignApi.api_float_eq_upstream
  InoutSignApi.api_exp_eqb_upstream
  InoutSignApi.api_exp_eqb
  InoutSignApi.api_hashcons_upstream
  InoutSignApi.api_hashcons
  InoutSignApi.api_replace_upstream
  InoutSignApi.api_replace
  InoutSignApi.api_syntactic_read_count
  InoutSignApi.api_syntactic_addr_count
  InoutSignApi.api_sc_sign_code
  InoutSignApi.api_sc_sign_cmp
  InoutSignApi.api_sc_constant
  InoutSignApi.api_sc_forward_unop
  InoutSignApi.api_sc_find_hc
  InoutSignApi.api_sc_bind_loc_hc
  InoutSignApi.api_sc_bind_entries_hc
  InoutSignApi.api_sc_assign_hc
  InoutSignApi.api_sc_start_call_hc
  InoutSignApi.api_sc_finalize_call_hc.
