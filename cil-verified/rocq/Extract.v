From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From CilVerified Require
  CilTypes CilConstFold CilFloatFold CilLayout CilInit CilApi
  CilCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of Cil_core (121 theorems).
    CilTypes (20), CilConstFold (6), CilFloatFold (9), CilLayout (11), CilInit (11), CilApi (3), CilCompCertBridge (24), NegativeWitnesses (37). *)
(** ========================================================================= *)

(* CilTypes (20 theorems) *)
Print Assumptions CilTypes.conv_ik_in_range.
Print Assumptions CilTypes.conv_ik_id.
Print Assumptions CilTypes.bool_conv_int_spec.
Print Assumptions CilTypes.bool_conv_256.
Print Assumptions CilTypes.arith_conv_upstream_agrees_x86_64.
Print Assumptions CilTypes.arith_conv_upstream_agrees_x86_32.
Print Assumptions CilTypes.uac_kinds_comm.
Print Assumptions CilTypes.usual_arith_conv_comm.
Print Assumptions CilTypes.usual_arith_conv_float_dominates.
Print Assumptions CilTypes.integer_promotion_preserves_values_x86_64.
Print Assumptions CilTypes.integer_promotion_preserves_values_x86_32.
Print Assumptions CilTypes.bitfield_promotion_preserves_values.
Print Assumptions CilTypes.promotion_examples.
Print Assumptions CilTypes.uac_examples.
Print Assumptions CilTypes.literal_type_fits.
Print Assumptions CilTypes.literal_type_examples.
Print Assumptions CilTypes.cast_elision_sound.
Print Assumptions CilTypes.need_cast_upstream_sound.
Print Assumptions CilTypes.ternary_type_comm.
Print Assumptions CilTypes.ternary_type_examples.

(* CilConstFold (6 theorems) *)
Print Assumptions CilConstFold.const_fold_sound.
Print Assumptions CilConstFold.const_fold_value.
Print Assumptions CilConstFold.const_fold_preserves_ub.
Print Assumptions CilConstFold.const_fold_land_zero.
Print Assumptions CilConstFold.const_fold_cond_live_branch.
Print Assumptions CilConstFold.upstream_agrees_in_range.

(* CilFloatFold (9 theorems) *)
Print Assumptions CilFloatFold.long_to_single_upstream_ok_small.
Print Assumptions CilFloatFold.int_to_single_upstream_ok.
Print Assumptions CilFloatFold.long_to_single_witness.
Print Assumptions CilFloatFold.hex_single_witness.
Print Assumptions CilFloatFold.hex_single_control.
Print Assumptions CilFloatFold.hex_double_subnormal_min.
Print Assumptions CilFloatFold.bool_conv_examples.
Print Assumptions CilFloatFold.fold_double_to_int_refuses.
Print Assumptions CilFloatFold.single_div_examples.

(* CilLayout (11 theorems) *)
Print Assumptions CilLayout.layout_ordered.
Print Assumptions CilLayout.layout_no_overlap.
Print Assumptions CilLayout.layout_aligned.
Print Assumptions CilLayout.struct_size_aligned.
Print Assumptions CilLayout.struct_size_covers.
Print Assumptions CilLayout.union_size_ge_member.
Print Assumptions CilLayout.union_size_aligned.
Print Assumptions CilLayout.array_size.
Print Assumptions CilLayout.gcc_layout_facts.
Print Assumptions CilLayout.x86_32_layout_facts.
Print Assumptions CilLayout.upstream_layout_unpacked_agree.

(* CilInit (11 theorems) *)
Print Assumptions CilInit.get_set_same.
Print Assumptions CilInit.elab_brace_independent.
Print Assumptions CilInit.desig_reinit_example.
Print Assumptions CilInit.union_last_wins_example.
Print Assumptions CilInit.union_set_total.
Print Assumptions CilInit.init_agree_no_override.
Print Assumptions CilInit.init_agree_no_override_example.
Print Assumptions CilInit.subst_sound.
Print Assumptions CilInit.subst_examples.
Print Assumptions CilInit.sizeof_vla_evaluates_once.
Print Assumptions CilInit.sizeof_vla_call_upstream_rejects.

(* CilApi (3 theorems) *)
Print Assumptions CilApi.ik_code_of.
Print Assumptions CilApi.api_const_fold_sound.
Print Assumptions CilApi.api_subst_sound.

(* CilCompCertBridge (24 theorems) *)
Print Assumptions CilCompCertBridge.bridge_fold_arith.
Print Assumptions CilCompCertBridge.bridge_fold_add.
Print Assumptions CilCompCertBridge.bridge_fold_div.
Print Assumptions CilCompCertBridge.bridge_fold_mod.
Print Assumptions CilCompCertBridge.bridge_fold_shl.
Print Assumptions CilCompCertBridge.bridge_shl_count_undefined.
Print Assumptions CilCompCertBridge.bridge_fold_shr.
Print Assumptions CilCompCertBridge.bridge_fold_bitwise.
Print Assumptions CilCompCertBridge.bridge_fold_cmp.
Print Assumptions CilCompCertBridge.bridge_fold_binop.
Print Assumptions CilCompCertBridge.bridge_overflow_gap.
Print Assumptions CilCompCertBridge.bridge_const_fold_cop.
Print Assumptions CilCompCertBridge.bridge_need_cast.
Print Assumptions CilCompCertBridge.bridge_need_cast_int_short.
Print Assumptions CilCompCertBridge.bridge_long_to_single.
Print Assumptions CilCompCertBridge.bridge_long_to_single_upstream_differs.
Print Assumptions CilCompCertBridge.bridge_bool_of_double.
Print Assumptions CilCompCertBridge.bridge_scalar_layout.
Print Assumptions CilCompCertBridge.bridge_array_size.
Print Assumptions CilCompCertBridge.bridge_bitsizeof_struct.
Print Assumptions CilCompCertBridge.bridge_field_offsets.
Print Assumptions CilCompCertBridge.bridge_exec_folded_div.
Print Assumptions CilCompCertBridge.bridge_exec_int_min_div.
Print Assumptions CilCompCertBridge.bridge_exec_absorb_div0.

(* NegativeWitnesses (37 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_constfold_overflow_wrap.
Print Assumptions NegativeWitnesses.fixed_constfold_overflow_wrap_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_constfold_overflow_wrap_shapes.
Print Assumptions NegativeWitnesses.refute_buggy_constfold_absorb_ub.
Print Assumptions NegativeWitnesses.fixed_constfold_absorb_ub_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_constfold_absorb_ub_shapes.
Print Assumptions NegativeWitnesses.refute_buggy_constfold_int_to_float_double_round.
Print Assumptions NegativeWitnesses.fixed_constfold_int_to_float_double_round_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_constfold_int_to_float_double_round_bits.
Print Assumptions NegativeWitnesses.refute_buggy_hexfloat_single_double_round.
Print Assumptions NegativeWitnesses.fixed_hexfloat_single_double_round_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_hexfloat_single_double_round_bits.
Print Assumptions NegativeWitnesses.refute_buggy_const_subst_zero_fallback.
Print Assumptions NegativeWitnesses.fixed_const_subst_zero_fallback_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_const_subst_zero_fallback_oob.
Print Assumptions NegativeWitnesses.refute_buggy_const_subst_volatile.
Print Assumptions NegativeWitnesses.fixed_const_subst_volatile_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_const_subst_volatile_values.
Print Assumptions NegativeWitnesses.refute_buggy_desig_brace_reinit_stale.
Print Assumptions NegativeWitnesses.fixed_desig_brace_reinit_stale_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_desig_brace_reinit_stale_values.
Print Assumptions NegativeWitnesses.refute_buggy_union_multi_designator_rejected.
Print Assumptions NegativeWitnesses.fixed_union_multi_designator_rejected_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_union_multi_designator_rejected_values.
Print Assumptions NegativeWitnesses.refute_buggy_sizeof_vla_call_rejected.
Print Assumptions NegativeWitnesses.fixed_sizeof_vla_call_rejected_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_sizeof_vla_call_rejected_values.
Print Assumptions NegativeWitnesses.refute_buggy_constexpr_lnot_logic_rejected.
Print Assumptions NegativeWitnesses.fixed_constexpr_lnot_logic_rejected_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_constexpr_lnot_logic_rejected_shapes.
Print Assumptions NegativeWitnesses.refute_buggy_packed_zero_width_bitfield_layout.
Print Assumptions NegativeWitnesses.fixed_packed_zero_width_bitfield_layout_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_packed_zero_width_bitfield_layout_examples.
Print Assumptions NegativeWitnesses.companion_packed_zero_width_bitfield_layout_unpacked_agree.
Print Assumptions NegativeWitnesses.refute_buggy_constfold_logical_unnormalized.
Print Assumptions NegativeWitnesses.fixed_constfold_logical_unnormalized_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_constfold_logical_unnormalized_shapes.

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

(* CIL_CORE: 47 operations (36 verified + 11 _upstream). *)
(** Flocq's [BSN2B'] has an absurd [NaN] case (excluded by its proof
    argument [is_nan x = false]) that would extract to [assert false];
    the total version below agrees with it on every reachable input. *)
Extract Constant Flocq.IEEE754.Binary.BSN2B' =>
  "(fun _ _ x -> match x with B754_zero s -> B754_zero0 s | B754_infinity s -> B754_infinity0 s | B754_nan -> B754_nan0 (false, Zarith_shim.z_one) | B754_finite (s, m, e) -> B754_finite0 (s, m, e))".

Extraction "cil_core_rocq.ml"
  CilApi.api_ik_size
  CilApi.api_ik_align
  CilApi.api_ik_signed
  CilApi.api_ik_min
  CilApi.api_ik_max
  CilApi.api_rank
  CilApi.api_conv_ik
  CilApi.api_in_ik
  CilApi.api_integer_promotion
  CilApi.api_usual_arith_conv
  CilApi.api_arith_conv_upstream
  CilApi.api_literal_type
  CilApi.api_need_cast
  CilApi.api_need_cast_upstream
  CilApi.api_conv_at
  CilApi.api_ternary_type
  CilApi.api_eval_unop
  CilApi.api_eval_binop
  CilApi.api_eval
  CilApi.api_const_fold
  CilApi.api_const_fold_upstream
  CilApi.api_const_value
  CilApi.api_long_to_single_bits
  CilApi.api_long_to_single_bits_upstream
  CilApi.api_long_to_double_bits
  CilApi.api_hex_single_bits
  CilApi.api_hex_single_bits_upstream
  CilApi.api_hex_double_bits
  CilApi.api_bool_of_double_bits
  CilApi.api_double_to_int
  CilApi.api_struct_size
  CilApi.api_struct_align
  CilApi.api_field_offsets
  CilApi.api_union_size
  CilApi.api_scalar_fd
  CilApi.api_initialize
  CilApi.api_initialize_upstream
  CilApi.api_get_at
  CilApi.api_eval_r
  CilApi.api_subst
  CilApi.api_subst_upstream
  CilApi.api_sizeof_array
  CilApi.api_sizeof_array_upstream
  CilApi.api_cond_const
  CilApi.api_cond_const_upstream
  CilApi.api_struct_size_upstream
  CilApi.api_field_offsets_upstream.
