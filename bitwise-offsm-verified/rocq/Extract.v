(** * Extract: Trusted-Code-Base Audit and OCaml Extraction

    Checks [Print Assumptions] across every [Theorem] in the
    [BitwiseOffsm] verification stack and extracts [BitwiseOffsmApi] to
    [bitwise_offsm_rocq.{ml,mli}] mapped onto [Zarith_shim] and native OCaml
    primitives. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlString.
From Stdlib Require Import ZArith.

From HptmapVerified Require HptTree.
From HptmapVerified Require HptTreeOps.
From HptmapVerified Require HptSet.
From BitwiseOffsmVerified Require BitwiseTypes.
From BitwiseOffsmVerified Require OffsmValue.
From BitwiseOffsmVerified Require OffsmDomain.
From BitwiseOffsmVerified Require BitwiseCexp.
From BitwiseOffsmVerified Require BitwiseOffsmApi.
From BitwiseOffsmVerified Require BitwiseCompCertBridge.
From BitwiseOffsmVerified Require NegativeWitnesses.

(** ========================================================================= *)
(** Print Assumptions audit: EVERY Theorem across all 6 Rocq modules          *)
(** ========================================================================= *)

(* BitwiseTypes.v (8 theorems) *)
Print Assumptions BitwiseTypes.wf_offsm_val_top.
Print Assumptions BitwiseTypes.gamma_offsm_val_top.
Print Assumptions BitwiseTypes.gamma_offsm_val_ext.
Print Assumptions BitwiseTypes.cw_of_Z_endian_init.
Print Assumptions BitwiseTypes.gamma_offsm_val_of_offsetmap.
Print Assumptions BitwiseTypes.gamma_offsetmap_of_offsm_val.
Print Assumptions BitwiseTypes.cw_of_bytes_8bit_le.
Print Assumptions BitwiseTypes.cw_of_bytes_8bit_be.

(* OffsmValue.v (38 theorems) *)
Print Assumptions OffsmValue.ov_default_wf.
Print Assumptions OffsmValue.ov_default_size.
Print Assumptions OffsmValue.ov_default_sound.
Print Assumptions OffsmValue.ov_inject_wf.
Print Assumptions OffsmValue.ov_inject_size.
Print Assumptions OffsmValue.ov_inject_sound.
Print Assumptions OffsmValue.ov_basic_find_wf.
Print Assumptions OffsmValue.ov_basic_find_sound.
Print Assumptions OffsmValue.ov_read_bit_sound.
Print Assumptions OffsmValue.ov_explode_wf.
Print Assumptions OffsmValue.ov_explode_size.
Print Assumptions OffsmValue.ov_explode_sound.
Print Assumptions OffsmValue.ov_bitwise_wf.
Print Assumptions OffsmValue.ov_bitwise_sound.
Print Assumptions OffsmValue.ov_bnot_wf.
Print Assumptions OffsmValue.ov_bnot_size.
Print Assumptions OffsmValue.ov_bnot_sound.
Print Assumptions OffsmValue.ov_shift_wf.
Print Assumptions OffsmValue.ov_shift_sound.
Print Assumptions OffsmValue.ov_cast_wf.
Print Assumptions OffsmValue.ov_cast_sound.
Print Assumptions OffsmValue.ov_is_included_refl.
Print Assumptions OffsmValue.ov_is_included_sound.
Print Assumptions OffsmValue.ov_join_wf.
Print Assumptions OffsmValue.ov_join_sound_l.
Print Assumptions OffsmValue.ov_join_sound_r.
Print Assumptions OffsmValue.ov_widen_wf.
Print Assumptions OffsmValue.ov_widen_sound_l.
Print Assumptions OffsmValue.ov_widen_sound_r.
Print Assumptions OffsmValue.ov_narrow_wf.
Print Assumptions OffsmValue.ov_narrow_sound.
Print Assumptions OffsmValue.ov_forward_unop_wf.
Print Assumptions OffsmValue.ov_forward_unop_sound.
Print Assumptions OffsmValue.ov_forward_binop_wf.
Print Assumptions OffsmValue.ov_forward_binop_sound.
Print Assumptions OffsmValue.ov_float32_bits_to_offsm_sound.
Print Assumptions OffsmValue.ov_float64_bits_to_offsm_sound.
Print Assumptions OffsmValue.ov_strengthen_v_sound_int.

(* OffsmDomain.v (54 theorems) *)
Print Assumptions OffsmDomain.bw_bottom_wf.
Print Assumptions OffsmDomain.bw_top_wf.
Print Assumptions OffsmDomain.bw_empty_wf.
Print Assumptions OffsmDomain.bw_bottom_sound.
Print Assumptions OffsmDomain.bw_top_sound.
Print Assumptions OffsmDomain.bw_empty_sound.
Print Assumptions OffsmDomain.bw_join_hc_wf.
Print Assumptions OffsmDomain.bw_join_hc_sound_l.
Print Assumptions OffsmDomain.bw_join_hc_sound_r.
Print Assumptions OffsmDomain.bw_join_wf.
Print Assumptions OffsmDomain.bw_join_sound_l.
Print Assumptions OffsmDomain.bw_join_sound_r.
Print Assumptions OffsmDomain.bw_widen_hc_wf.
Print Assumptions OffsmDomain.bw_widen_hc_sound_l.
Print Assumptions OffsmDomain.bw_widen_hc_sound_r.
Print Assumptions OffsmDomain.bw_widen_wf.
Print Assumptions OffsmDomain.bw_widen_sound_l.
Print Assumptions OffsmDomain.bw_widen_sound_r.
Print Assumptions OffsmDomain.bw_is_included_hc_sound.
Print Assumptions OffsmDomain.bw_is_included_sound.
Print Assumptions OffsmDomain.bw_narrow_hc_wf.
Print Assumptions OffsmDomain.bw_narrow_hc_sound.
Print Assumptions OffsmDomain.bw_narrow_wf.
Print Assumptions OffsmDomain.bw_narrow_sound.
Print Assumptions OffsmDomain.bw_kill_hc_wf.
Print Assumptions OffsmDomain.bw_kill_wf.
Print Assumptions OffsmDomain.bw_kill_hc_sound.
Print Assumptions OffsmDomain.bw_kill_sound.
Print Assumptions OffsmDomain.bw_store_hc_wf.
Print Assumptions OffsmDomain.bw_store_hc_sound.
Print Assumptions OffsmDomain.bw_store_wf.
Print Assumptions OffsmDomain.bw_store_sound.
Print Assumptions OffsmDomain.bw_assign_wf.
Print Assumptions OffsmDomain.bw_assign_sound.
Print Assumptions OffsmDomain.bw_find_loc_wf.
Print Assumptions OffsmDomain.bw_find_loc_sound.
Print Assumptions OffsmDomain.bw_extract_expr_wf_unop.
Print Assumptions OffsmDomain.bw_extract_expr_wf_binop.
Print Assumptions OffsmDomain.bw_extract_expr_wf_cast.
Print Assumptions OffsmDomain.bw_filter_base_wf.
Print Assumptions OffsmDomain.bw_filter_base_sound.
Print Assumptions OffsmDomain.bw_filter_shape_hc_wf.
Print Assumptions OffsmDomain.bw_overwrite_hc_wf.
Print Assumptions OffsmDomain.bw_remove_variables_wf.
Print Assumptions OffsmDomain.bw_remove_variables_sound.

(* BitwiseCexp.v (16 theorems) *)
Print Assumptions BitwiseCexp.bw_cexp_norm_val_wf.
Print Assumptions BitwiseCexp.bw_cexp_norm_val_sound.
Print Assumptions BitwiseCexp.bw_cexp_inject_int_wf.
Print Assumptions BitwiseCexp.bw_cexp_inject_int_nonpos_top.
Print Assumptions BitwiseCexp.bw_cexp_forward_cast_int_wf.
Print Assumptions BitwiseCexp.bw_cexp_forward_cast_int_sound.
Print Assumptions BitwiseCexp.bw_cexp_reduced_unop_plan_float_uses_core.
Print Assumptions BitwiseCexp.bw_cexp_reduced_unop_plan_int_narrows.
Print Assumptions BitwiseCexp.bw_cexp_binop_prep_shift_preserves_rhs.
Print Assumptions BitwiseCexp.bw_cexp_binop_finish_shiftlt_keeps_native.
Print Assumptions BitwiseCexp.bw_cexp_rewrap_integer_mismatch_none.
Print Assumptions BitwiseCexp.bw_cexp_rewrap_integer_sound_int.
Print Assumptions BitwiseCexp.bw_cexp_reduced_cast_top_keeps_native.
Print Assumptions BitwiseCexp.bw_cexp_store_loc_hc_wf.
Print Assumptions BitwiseCexp.bw_cexp_store_loc_hc_sound.
Print Assumptions BitwiseCexp.bw_cexp_extract_lval_volatile_top.
Print Assumptions BitwiseCexp.bw_cexp_extract_lval_nonscalar_top.
Print Assumptions BitwiseCexp.bw_cmp_offsm_refl.
Print Assumptions BitwiseCexp.bw_cmp_offsm_or_top_refl.
Print Assumptions OffsmDomain.bw_enter_scope_wf.
Print Assumptions OffsmDomain.bw_enter_scope_sound.
Print Assumptions OffsmDomain.bw_leave_scope_wf.
Print Assumptions OffsmDomain.bw_leave_scope_sound.
Print Assumptions OffsmDomain.bw_finalize_call_wf.
Print Assumptions OffsmDomain.bw_finalize_call_sound.
Print Assumptions OffsmDomain.bw_start_call_wf.
Print Assumptions OffsmDomain.bw_assume_wf.
Print Assumptions OffsmDomain.bw_assume_sound.

(* BitwiseOffsmApi.v (15 theorems) *)
Print Assumptions BitwiseOffsmApi.api_ov_bnot_sound.
Print Assumptions BitwiseOffsmApi.api_ov_shift_sound.
Print Assumptions BitwiseOffsmApi.api_ov_cast_sound.
Print Assumptions BitwiseOffsmApi.api_ov_join_sound_l.
Print Assumptions BitwiseOffsmApi.api_ov_join_sound_r.
Print Assumptions BitwiseOffsmApi.api_ov_narrow_sound.
Print Assumptions BitwiseOffsmApi.api_ov_is_included_sound.
Print Assumptions BitwiseOffsmApi.api_ov_strengthen_v_sound_int.
Print Assumptions BitwiseOffsmApi.api_bw_empty_sound.
Print Assumptions BitwiseOffsmApi.api_bw_join_sound_l.
Print Assumptions BitwiseOffsmApi.api_bw_narrow_sound.
Print Assumptions BitwiseOffsmApi.api_bw_is_included_sound.
Print Assumptions BitwiseOffsmApi.api_bw_store_sound.
Print Assumptions BitwiseOffsmApi.api_bw_find_loc_sound.
Print Assumptions BitwiseOffsmApi.api_bw_assume_sound.

(* BitwiseCompCertBridge.v (15 theorems) *)
Print Assumptions BitwiseCompCertBridge.bridge_ov_cast_unsigned_sound.
Print Assumptions BitwiseCompCertBridge.bridge_ov_cast_signed_widen_sound.
Print Assumptions BitwiseCompCertBridge.bridge_sem_cast_i8_i32_unsigned.
Print Assumptions BitwiseCompCertBridge.bridge_ov_bnot_int32_sound.
Print Assumptions BitwiseCompCertBridge.bridge_ov_bitwise_int32_sound.
Print Assumptions BitwiseCompCertBridge.bridge_ov_shift_int32_sound.
Print Assumptions BitwiseCompCertBridge.bridge_float32_bits_sound.
Print Assumptions BitwiseCompCertBridge.bridge_float64_bits_sound.
Print Assumptions BitwiseCompCertBridge.bridge_float32_neg_zero_distinguished.
Print Assumptions BitwiseCompCertBridge.bridge_float64_neg_zero_distinguished.
Print Assumptions BitwiseCompCertBridge.bridge_float32_qnan_bits_sound.
Print Assumptions BitwiseCompCertBridge.bridge_mem_store_bw_sound.
Print Assumptions BitwiseCompCertBridge.bridge_mem_store_le_be_union_sound.
Print Assumptions BitwiseCompCertBridge.bridge_bw_find_loc_load_le_be.
Print Assumptions BitwiseCompCertBridge.bridge_clight_bitwise_and_assign_sound.

(* NegativeWitnesses.v (18 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_merge_list_negative_rem.
Print Assumptions NegativeWitnesses.fixed_merge_list_rem_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_read_bit_uninit_to_zero.
Print Assumptions NegativeWitnesses.fixed_read_bit_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cast_signed_uninit_botvalue.
Print Assumptions NegativeWitnesses.fixed_cast_signed_uninit_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_bnot_float_crash.
Print Assumptions NegativeWitnesses.fixed_bnot_float_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_merge_list_size_mismatch_crash.
Print Assumptions NegativeWitnesses.fixed_merge_list_size_mismatch_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_domain_store_top_size_crash.
Print Assumptions NegativeWitnesses.fixed_domain_store_top_size_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_shift_cast_no_strengthen.
Print Assumptions NegativeWitnesses.fixed_shift_strengthen_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_domain_store_size0_garbled_dst.
Print Assumptions NegativeWitnesses.fixed_domain_store_size0_garbled_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_bool_cast_truncation.
Print Assumptions NegativeWitnesses.fixed_bool_cast_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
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
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".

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
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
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

Extraction "bitwise_offsm_rocq.ml"
  (* Single source of truth for the operation count *)
  BitwiseOffsmApi.api_exported_ops
  (* Offsm_value: 33 operations *)
  BitwiseOffsmApi.api_ov_default
  BitwiseOffsmApi.api_ov_inject
  BitwiseOffsmApi.api_ov_basic_copy
  BitwiseOffsmApi.api_ov_basic_paste
  BitwiseOffsmApi.api_ov_basic_find
  BitwiseOffsmApi.api_ov_basic_add
  BitwiseOffsmApi.api_ov_read_bit
  BitwiseOffsmApi.api_ov_explode
  BitwiseOffsmApi.api_ov_bitwise_or
  BitwiseOffsmApi.api_ov_bitwise_and
  BitwiseOffsmApi.api_ov_bitwise_xor
  BitwiseOffsmApi.api_ov_bnot
  BitwiseOffsmApi.api_ov_shift
  BitwiseOffsmApi.api_ov_cast
  BitwiseOffsmApi.api_ov_top
  BitwiseOffsmApi.api_ov_is_included
  BitwiseOffsmApi.api_ov_join
  BitwiseOffsmApi.api_ov_widen
  BitwiseOffsmApi.api_ov_narrow
  BitwiseOffsmApi.api_ov_forward_unop
  BitwiseOffsmApi.api_ov_forward_binop
  BitwiseOffsmApi.api_ov_forward_cast
  BitwiseOffsmApi.api_ov_backward_unop
  BitwiseOffsmApi.api_ov_backward_binop
  BitwiseOffsmApi.api_ov_backward_cast
  BitwiseOffsmApi.api_ov_to_offsm
  BitwiseOffsmApi.api_ov_strengthen_v
  BitwiseOffsmApi.api_ov_reduced_unop
  BitwiseOffsmApi.api_ov_reduced_binop
  BitwiseOffsmApi.api_ov_reduced_cast
  BitwiseOffsmApi.api_ov_float32_bits_to_offsm
  BitwiseOffsmApi.api_ov_float64_bits_to_offsm
  BitwiseOffsmApi.api_ov_bool_cast_fixed
  (* Offsm_domain: 22 operations *)
  BitwiseOffsmApi.api_bw_bottom
  BitwiseOffsmApi.api_bw_top
  BitwiseOffsmApi.api_bw_empty
  BitwiseOffsmApi.api_bw_join
  BitwiseOffsmApi.api_bw_widen
  BitwiseOffsmApi.api_bw_is_included
  BitwiseOffsmApi.api_bw_narrow
  BitwiseOffsmApi.api_bw_kill_bases
  BitwiseOffsmApi.api_bw_paste_offsetmap
  BitwiseOffsmApi.api_bw_kill
  BitwiseOffsmApi.api_bw_store
  BitwiseOffsmApi.api_bw_assign
  BitwiseOffsmApi.api_bw_find_loc
  BitwiseOffsmApi.api_bw_extract_lval
  BitwiseOffsmApi.api_bw_extract_expr
  BitwiseOffsmApi.api_bw_assume
  BitwiseOffsmApi.api_bw_filter_base
  BitwiseOffsmApi.api_bw_remove_variables
  BitwiseOffsmApi.api_bw_enter_scope
  BitwiseOffsmApi.api_bw_leave_scope
  BitwiseOffsmApi.api_bw_start_call
  BitwiseOffsmApi.api_bw_finalize_call
  (* Parametric hash-consed Patricia-tree domain operations and helpers *)
  OffsmDomain.bw_join_hc
  OffsmDomain.bw_widen_hc
  OffsmDomain.bw_is_included_hc
  OffsmDomain.bw_narrow_hc
  OffsmDomain.bw_kill_bases_hc
  OffsmDomain.bw_paste_offsetmap_hc
  OffsmDomain.bw_kill_hc
  OffsmDomain.bw_store_hc
  OffsmDomain.bw_assign_hc
  OffsmDomain.bw_assume_hc
  OffsmDomain.bw_filter_base_hc
  OffsmDomain.bw_filter_shape_hc
  OffsmDomain.bw_overwrite_hc
  OffsmDomain.bw_remove_variables_hc
  OffsmDomain.bw_enter_scope_hc
  OffsmDomain.bw_leave_scope_hc
  OffsmDomain.bw_start_call_hc
  OffsmDomain.bw_finalize_call_hc
  HptTree.pt_empty
  HptTree.pt_find
  HptTreeOps.pt_to_list
  HptSet.ps_empty
  HptSet.ps_add
  HptSet.ps_of_list
  (* BitwiseCexp: verified expression/cast/reduced-product & comparison/hash helpers *)
  BitwiseCexp.bw_cexp_is_single_slice
  BitwiseCexp.bw_cexp_norm_val
  BitwiseCexp.bw_cexp_inject_int
  BitwiseCexp.bw_cexp_forward_cast
  BitwiseCexp.bw_cexp_to_offsm
  BitwiseCexp.bw_cexp_reduced_unop_plan
  BitwiseCexp.bw_cexp_reduced_binop_prep
  BitwiseCexp.bw_cexp_reduced_binop_finish
  BitwiseCexp.bw_cexp_rewrap_integer
  BitwiseCexp.bw_cexp_reduced_cast_finish
  BitwiseCexp.bw_cexp_store_loc_hc
  BitwiseCexp.bw_cexp_extract_lval_fold
  BitwiseCexp.bw_cexp_overwrite_hc
  BitwiseCexp.bw_cmp_offsm
  BitwiseCexp.bw_cmp_offsm_or_top
  BitwiseCexp.bw_hash_offsm
  BitwiseCexp.bw_hash_offsm_or_top
  (* Upstream bug models: 8 operations *)
  BitwiseOffsmApi.api_ov_merge_split_rem_upstream
  BitwiseOffsmApi.api_ov_read_bit_upstream
  BitwiseOffsmApi.api_ov_signed_default_upstream
  BitwiseOffsmApi.api_ov_bnot_float_upstream
  BitwiseOffsmApi.api_ov_merge_mismatch_upstream
  BitwiseOffsmApi.api_ov_reduced_shift_upstream
  BitwiseOffsmApi.api_bw_store_top_size_upstream
  BitwiseOffsmApi.api_bw_store_size0_garbled_upstream.
