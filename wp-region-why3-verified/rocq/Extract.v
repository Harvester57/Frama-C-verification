From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From WpRegionWhy3Verified Require
  WrwWhy3Int WrwWhy3Mem WrwWhy3Coll WrwPointsTo WrwRegion WrwAlias
  NegativeWitnesses WrwApi WrwCompCertBridge.
Import WrwApi.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem of every WpRegionWhy3_core file.   *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions WrwWhy3Int.cint_to_uint_equations.
Print Assumptions WrwWhy3Int.cint_to_sint_equations.
Print Assumptions WrwWhy3Int.cint_to_uint_range.
Print Assumptions WrwWhy3Int.cint_to_sint_range.
Print Assumptions WrwWhy3Int.cint_proj_int.
Print Assumptions WrwWhy3Int.cdiv_euclidian.
Print Assumptions WrwWhy3Int.cdiv_remainder.
Print Assumptions WrwWhy3Int.cdiv_neutral.
Print Assumptions WrwWhy3Int.cdiv_inv.
Print Assumptions WrwWhy3Int.cdiv_remainder_ext.
Print Assumptions WrwWhy3Int.cbits_ac.
Print Assumptions WrwWhy3Int.cbits_constants.
Print Assumptions WrwWhy3Int.cbits_land_mask.
Print Assumptions WrwWhy3Int.cbits_land_uint_mask.
Print Assumptions WrwWhy3Int.cbits_shifts.
Print Assumptions WrwWhy3Int.cbits_bit_test_extraction.
Print Assumptions WrwWhy3Int.cbits_logic_extraction.
Print Assumptions WrwWhy3Int.cbits_land_1_lsl_1.
Print Assumptions WrwWhy3Int.cbits_shift_extraction.
Print Assumptions WrwWhy3Int.cbits_is_uint_lxor.
Print Assumptions WrwWhy3Int.cbits_uint_closures.
Print Assumptions WrwWhy3Int.cbits_to_uint_extraction.
Print Assumptions WrwWhy3Int.cbits_to_sint_extraction.
Print Assumptions WrwWhy3Int.cbits_sint_closures.
Print Assumptions WrwWhy3Int.cbits_addition.
Print Assumptions WrwWhy3Mem.separatedb_spec.
Print Assumptions WrwWhy3Mem.includedb_spec.
Print Assumptions WrwWhy3Mem.valid_rwb_spec.
Print Assumptions WrwWhy3Mem.memaddr_lemmas.
Print Assumptions WrwWhy3Mem.memaddr_axioms_model.
Print Assumptions WrwWhy3Mem.memaddr_machine_range_inconsistent.
Print Assumptions WrwWhy3Mem.memory_lemmas.
Print Assumptions WrwWhy3Mem.membytes_codec_roundtrip.
Print Assumptions WrwWhy3Mem.memcpy_fixed_spec.
Print Assumptions WrwWhy3Mem.memcpy_fixed_copy_sep.
Print Assumptions WrwWhy3Coll.vlist_axioms_model.
Print Assumptions WrwWhy3Coll.vset_range_closed.
Print Assumptions WrwWhy3Coll.vset_ranges_spec.
Print Assumptions WrwWhy3Coll.vset_range_disjoint_iff.
Print Assumptions WrwWhy3Coll.sequence_lemmas.
Print Assumptions WrwWhy3Coll.sequence_equal_spec.
Print Assumptions WrwWhy3Coll.cmath_explog_model.
Print Assumptions WrwPointsTo.checkb_spec.
Print Assumptions WrwPointsTo.exec_stmt_sound.
Print Assumptions WrwPointsTo.exec_sound.
Print Assumptions WrwPointsTo.separation_sound.
Print Assumptions WrwPointsTo.init_sound.
Print Assumptions WrwPointsTo.solve_sound.
Print Assumptions WrwRegion.included_fixed_spec.
Print Assumptions WrwRegion.separated_fixed_sound.
Print Assumptions WrwRegion.region_fixed_sound.
Print Assumptions WrwRegion.region_fixed_sound_cell.
Print Assumptions WrwRegion.contract_fixed_sound.
Print Assumptions WrwRegion.memval_range_fixed_disjoint_iff.
Print Assumptions WrwRegion.memval_init_fixed_spec.
Print Assumptions WrwRegion.memval_valid_base_fixed_spec.
Print Assumptions WrwRegion.region_node_fixed_spec.
Print Assumptions WrwRegion.obj_of_path_fixed_spec.
Print Assumptions WrwAlias.alias_fixed_sound.
Print Assumptions WrwAlias.vertex_of_lval_fixed_spec.
Print Assumptions WrwAlias.inst_fixed_on_spec.
Print Assumptions WrwAlias.inst_fixed_preserves_alias.
Print Assumptions WrwAlias.incl_fixed_spec.
Print Assumptions WrwAlias.bind_targets_fixed_spec.
Print Assumptions WrwAlias.fsucc_opt_fixed_spec.
Print Assumptions WrwAlias.lhost_mem_fixed_spec.
Print Assumptions WrwAlias.graph_incl_sound.
Print Assumptions WrwAlias.graph_incl_complete.
Print Assumptions WrwAlias.graph_incl_iff.
Print Assumptions WrwAlias.graph_incl_preserves_paths.
Print Assumptions NegativeWitnesses.fixed_membytes_memcpy_length_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_membytes_memcpy_length.
Print Assumptions NegativeWitnesses.refute_buggy_membytes_memcpy_length_copy_sep.
Print Assumptions NegativeWitnesses.fixed_membytes_memcpy_length_copy_sep_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_region_field_included_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_field_included.
Print Assumptions NegativeWitnesses.fixed_region_formals_separated_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_formals_separated.
Print Assumptions NegativeWitnesses.fixed_region_global_init_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_global_init.
Print Assumptions NegativeWitnesses.fixed_region_uintptr_roundtrip_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_uintptr_roundtrip.
Print Assumptions NegativeWitnesses.fixed_region_bytecopy_pointer_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_bytecopy_pointer.
Print Assumptions NegativeWitnesses.fixed_alias_struct_copy_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_struct_copy.
Print Assumptions NegativeWitnesses.fixed_wp_from_nothing_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_wp_from_nothing.
Print Assumptions NegativeWitnesses.fixed_memval_may_must_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memval_may_must.
Print Assumptions NegativeWitnesses.refute_buggy_memval_may_must_range_offbyone.
Print Assumptions NegativeWitnesses.fixed_memval_may_must_range_offbyone_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memval_may_must_initialized.
Print Assumptions NegativeWitnesses.fixed_memval_may_must_initialized_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_memval_may_must_invalid_base.
Print Assumptions NegativeWitnesses.fixed_memval_may_must_invalid_base_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_region_crashes_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_region_crashes.
Print Assumptions NegativeWitnesses.refute_buggy_region_crashes_fam.
Print Assumptions NegativeWitnesses.refute_buggy_region_crashes_incomplete_array.
Print Assumptions NegativeWitnesses.fixed_zeroalias_array_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_zeroalias_array_crash.
Print Assumptions NegativeWitnesses.fixed_alias_crashes_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_crashes.
Print Assumptions NegativeWitnesses.fixed_alias_crashes_fsucc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_crashes_fsucc.
Print Assumptions NegativeWitnesses.fixed_alias_crashes_const_addr_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_crashes_const_addr.
Print Assumptions NegativeWitnesses.fixed_alias_union_fields_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_union_fields.
Print Assumptions NegativeWitnesses.fixed_alias_first_member_cast_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_first_member_cast.
Print Assumptions NegativeWitnesses.fixed_alias_global_summary_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_global_summary.
Print Assumptions NegativeWitnesses.fixed_alias_loop_fixpoint_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_alias_loop_fixpoint.
Print Assumptions NegativeWitnesses.refute_buggy_float_codec_lemmas.
Print Assumptions NegativeWitnesses.fixed_float_codec_lemmas_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_addr_int_pigeonhole.
Print Assumptions NegativeWitnesses.fixed_addr_int_pigeonhole_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_literals_signed_char_read.
Print Assumptions WrwApi.api_may_alias_sound.
Print Assumptions WrwApi.api_region_may_alias_sound.
Print Assumptions WrwApi.api_contract_may_alias_sound.
Print Assumptions WrwApi.api_region_separated_sound.
Print Assumptions WrwApi.api_memcpy_read_spec.
Print Assumptions WrwApi.api_codec_spec.
Print Assumptions WrwApi.api_alias_lval_vertex_sound.
Print Assumptions WrwApi.api_alias_inst_summary_sound.
Print Assumptions WrwApi.api_alias_incl_sound.
Print Assumptions WrwApi.api_alias_incl_complete.
Print Assumptions WrwApi.api_alias_incl_preserves_paths.
Print Assumptions WrwCompCertBridge.bridge_cdiv.
Print Assumptions WrwCompCertBridge.bridge_cdiv_signed.
Print Assumptions WrwCompCertBridge.bridge_cdiv64.
Print Assumptions WrwCompCertBridge.bridge_to_uint32.
Print Assumptions WrwCompCertBridge.bridge_to_sint32.
Print Assumptions WrwCompCertBridge.bridge_to_uint64.
Print Assumptions WrwCompCertBridge.bridge_to_sint64.
Print Assumptions WrwCompCertBridge.bridge_shl.
Print Assumptions WrwCompCertBridge.bridge_shru.
Print Assumptions WrwCompCertBridge.bridge_shl64.
Print Assumptions WrwCompCertBridge.bridge_shru64.
Print Assumptions WrwCompCertBridge.bridge_bitwise_32.
Print Assumptions WrwCompCertBridge.bridge_decode_le.
Print Assumptions WrwCompCertBridge.bridge_decode_be.
Print Assumptions WrwCompCertBridge.bridge_encode_le.
Print Assumptions WrwCompCertBridge.bridge_encode_be.
Print Assumptions WrwCompCertBridge.bridge_separated_store.
Print Assumptions WrwCompCertBridge.bridge_valid_rw_perm.
Print Assumptions WrwCompCertBridge.bridge_pointsto_separation_store.
Print Assumptions WrwCompCertBridge.bridge_region_separation_store.
Print Assumptions WrwCompCertBridge.bridge_alias_sound_compcert.
(* AUDIT_END *)

Extraction Language OCaml.
Set Extraction Output Directory ".".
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
Extract Inlined Constant Nat.eqb => "(=)".

(* WP_REGION_WHY3_CORE: 55 operations (37 verified + 18 _upstream). *)
Extraction "wp_region_why3_core_rocq.ml"
  api_to_uint
  api_to_sint
  api_cdiv
  api_cmod
  api_land
  api_lor
  api_lxor
  api_lnot
  api_lsl
  api_lsr
  api_bit_test
  api_separated
  api_included
  api_sep_memval_upstream
  api_sep_memval_range_upstream
  api_memval_init
  api_memval_init_upstream
  api_memval_valid_base
  api_memval_valid_base_upstream
  api_valid_rw
  api_decode
  api_encode
  api_decode_be
  api_memcpy_read
  api_memcpy_read_upstream
  api_vrepeat
  api_vnth
  api_region_included
  api_region_included_upstream
  api_region_separated
  api_region_separated_upstream
  api_exec_target
  api_may_alias
  api_may_alias_upstream
  api_region_may_alias
  api_region_may_alias_upstream
  api_contract_may_alias
  api_contract_may_alias_upstream
  api_check
  api_alias_lval_vertex
  api_alias_lval_vertex_upstream
  api_alias_inst_summary
  api_alias_inst_summary_upstream
  api_alias_incl
  api_alias_incl_upstream
  api_region_node
  api_region_node_upstream
  api_obj_path
  api_obj_path_upstream
  api_bind_targets
  api_bind_targets_upstream
  api_alias_fsucc
  api_alias_fsucc_upstream
  api_alias_lhost_mem
  api_alias_lhost_mem_upstream.
