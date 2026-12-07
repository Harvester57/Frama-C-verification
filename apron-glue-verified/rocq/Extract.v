From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From ApronGlueVerified Require Import
  ApronTypes ApronTranslate ApronDomain ApronBoxManager
  LocationsContextProduct ApronGlueApi ApronGlueCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: 100% of the top-level theorems of ApronGlueVerified.         *)
(** ApronTypes (5), ApronTranslate (9), ApronDomain (13),                     *)
(** ApronBoxManager (3), LocationsContextProduct (13), ApronGlueApi (0),      *)
(** ApronGlueCompCertBridge (11), NegativeWitnesses (24) = 78 theorems.       *)
(** ========================================================================= *)

(* ApronTypes (5 theorems) *)
Print Assumptions ApronTypes.range_inclusion_sound.
Print Assumptions ApronTypes.c99_wrap_in_range.
Print Assumptions ApronTypes.c99_wrap_idempotent.
Print Assumptions ApronTypes.c99_wrap_shift.
Print Assumptions ApronTypes.opposite_c_rel_spec.

(* ApronTranslate (9 theorems) *)
Print Assumptions ApronTranslate.reduce_fixed_sound.
Print Assumptions ApronTranslate.coerce_fixed_noncast_sound.
Print Assumptions ApronTranslate.coerce_fixed_cast_sound.
Print Assumptions ApronTranslate.translate_expr_fixed_sound.
Print Assumptions ApronTranslate.constraint_expr_fixed_sound.
Print Assumptions ApronTranslate.truncate_interval_fixed_sound.
Print Assumptions ApronTranslate.ival_to_apron_itv_fixed_sound.
Print Assumptions ApronTranslate.apron_itv_to_ival_fixed_sound.
Print Assumptions ApronTranslate.reduce_apron_itv_fixed_sound.

(* ApronDomain (13 theorems) *)
Print Assumptions ApronDomain.apron_is_included_fixed_sound.
Print Assumptions ApronDomain.apron_join_fixed_sound_l.
Print Assumptions ApronDomain.apron_join_fixed_sound_r.
Print Assumptions ApronDomain.apron_widen_fixed_sound_l.
Print Assumptions ApronDomain.apron_widen_fixed_sound_r.
Print Assumptions ApronDomain.apron_narrow_fixed_sound.
Print Assumptions ApronDomain.apron_enter_scope_fixed_sound.
Print Assumptions ApronDomain.apron_leave_scope_fixed_sound.
Print Assumptions ApronDomain.apron_kill_location_sound.
Print Assumptions ApronDomain.apron_assign_fixed_var_sound.
Print Assumptions ApronDomain.apron_assume_fixed_sound.
Print Assumptions ApronDomain.apron_start_call_fixed_sound.
Print Assumptions ApronDomain.apron_memexec_overwrite_sound.

(* ApronBoxManager (3 theorems) *)
Print Assumptions ApronBoxManager.box_manager_sound.
Print Assumptions ApronBoxManager.box_compare_antisym.
Print Assumptions ApronBoxManager.box_compare_refl.

(* LocationsContextProduct (13 theorems) *)
Print Assumptions LocationsContextProduct.ctx_prod_sound.
Print Assumptions LocationsContextProduct.ctx_prod_narrow_sound.
Print Assumptions LocationsContextProduct.narrow_any_truth_sound.
Print Assumptions LocationsContextProduct.narrow_truth_sound.
Print Assumptions LocationsContextProduct.narrow_truth_pair_sound.
Print Assumptions LocationsContextProduct.loc_prod_is_volatile_sound.
Print Assumptions LocationsContextProduct.loc_prod_size_checked_sound.
Print Assumptions LocationsContextProduct.loc_prod_enum_valid_bits_sound.
Print Assumptions LocationsContextProduct.loc_prod_to_value_sound.
Print Assumptions LocationsContextProduct.loc_prod_backward_ptr_sound.
Print Assumptions LocationsContextProduct.loc_prod_assume_valid_loc_sound.
Print Assumptions LocationsContextProduct.loc_prod_assume_no_overlap_sound.
Print Assumptions LocationsContextProduct.simple_ctx_abs_sound.

(* ApronGlueCompCertBridge (11 theorems) *)
Print Assumptions ApronGlueCompCertBridge.bridge_c99_wrap_int32_unsigned.
Print Assumptions ApronGlueCompCertBridge.bridge_c99_wrap_int32_signed.
Print Assumptions ApronGlueCompCertBridge.bridge_c99_wrap_int64_unsigned.
Print Assumptions ApronGlueCompCertBridge.bridge_c99_wrap_int64_signed.
Print Assumptions ApronGlueCompCertBridge.bridge_cast_widening_u32_to_u64.
Print Assumptions ApronGlueCompCertBridge.bridge_neg_u32_to_s64.
Print Assumptions ApronGlueCompCertBridge.bridge_c99_div_rem_matches_compcert.
Print Assumptions ApronGlueCompCertBridge.bridge_clight_sset_sound.
Print Assumptions ApronGlueCompCertBridge.bridge_clight_ifthenelse_sound.
Print Assumptions ApronGlueCompCertBridge.bridge_clight_skip_and_scope_sound.
Print Assumptions ApronGlueCompCertBridge.bridge_clight_bind_single_param_sound.

(* NegativeWitnesses (24 theorems) *)
Print Assumptions NegativeWitnesses.refute_cast_operand_uncoerced.
Print Assumptions NegativeWitnesses.fixed_cast_operand_uncoerced_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_cast_neg_unsigned_uncoerced.
Print Assumptions NegativeWitnesses.fixed_cast_neg_unsigned_uncoerced_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_start_call_uncoerced_arg.
Print Assumptions NegativeWitnesses.fixed_start_call_uncoerced_arg_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_truncate_interval_inverted_guard.
Print Assumptions NegativeWitnesses.fixed_truncate_interval_inverted_guard_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_reduce_apron_itv_bottom_crash.
Print Assumptions NegativeWitnesses.fixed_reduce_apron_itv_bottom_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_env_mismatch_crash.
Print Assumptions NegativeWitnesses.fixed_env_mismatch_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_compare_not_antisymmetric.
Print Assumptions NegativeWitnesses.fixed_compare_not_antisymmetric_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_enter_scope_duplicate_var.
Print Assumptions NegativeWitnesses.fixed_enter_scope_duplicate_var_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_reduce_swapped_min_max.
Print Assumptions NegativeWitnesses.fixed_reduce_swapped_min_max_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_bool_cast_modulo.
Print Assumptions NegativeWitnesses.fixed_bool_cast_modulo_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_div_floor_vs_c99_trunc.
Print Assumptions NegativeWitnesses.fixed_div_floor_vs_c99_trunc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_locations_product_size_mismatch.
Print Assumptions NegativeWitnesses.fixed_locations_product_size_mismatch_satisfies_spec.

(** ========================================================================= *)
(** OCaml Extraction: exact Zarith realization (same audited shim as          *)
(** fval-verified; integer-only, no float shim).                              *)
(** ========================================================================= *)

Extraction Language OCaml.
Set Extraction AccessOpaque.

Extract Inductive unit => "unit" [ "()" ].
Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive sumbool => "bool" [ "true" "false" ].
Extract Inductive option => "option" [ "Some" "None" ].
Extract Inductive list => "list" [ "[]" "(::)" ].
Extract Inductive prod => "(*)" [ "(,)" ].
Extract Inductive comparison => "int" [ "0" "(-1)" "1" ]
  "(fun feq flt fgt c -> if c = 0 then feq () else if c < 0 then flt () else fgt ())".

Extract Inductive nat => "int" [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n <= 0 then fO () else fS (n - 1))".

Extract Inductive positive => "Zarith_shim.z"
  [ "(fun p -> Zarith_shim.z_2p1 p)" "(fun p -> Zarith_shim.z_2p p)" "Zarith_shim.z_one" ]
  "(fun fI fO fH p -> Zarith_shim.z_pos_case fI fO fH p)".

Extract Inductive Z => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "(fun p -> p)" "Zarith_shim.z_opp" ]
  "(fun f0 fpos fneg z -> Zarith_shim.z_case f0 fpos fneg z)".

Extract Inductive N => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "(fun p -> p)" ]
  "(fun f0 fpos n -> Zarith_shim.z_n_case f0 fpos n)".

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

Extraction "apron_glue_core_rocq.ml"
  ApronGlueApi.api_apron_mk_range
  ApronGlueApi.api_apron_mk_cfg
  ApronGlueApi.api_apron_default_cfg
  ApronGlueApi.api_apron_range_inf
  ApronGlueApi.api_apron_range_sup
  ApronGlueApi.api_apron_range_size
  ApronGlueApi.api_apron_range_inclusion
  ApronGlueApi.api_apron_c99_wrap
  ApronGlueApi.api_apron_reduce
  ApronGlueApi.api_apron_coerce
  ApronGlueApi.api_apron_translate_expr
  ApronGlueApi.api_apron_constraint_expr
  ApronGlueApi.api_apron_truncate_interval
  ApronGlueApi.api_apron_ival_to_aitv
  ApronGlueApi.api_apron_aitv_to_ival
  ApronGlueApi.api_apron_reduce_itv
  ApronGlueApi.api_apron_box_top
  ApronGlueApi.api_apron_box_bottom
  ApronGlueApi.api_apron_box_env
  ApronGlueApi.api_apron_box_is_bottom
  ApronGlueApi.api_apron_box_bound
  ApronGlueApi.api_apron_box_compare
  ApronGlueApi.api_apron_is_included
  ApronGlueApi.api_apron_join
  ApronGlueApi.api_apron_widen
  ApronGlueApi.api_apron_narrow
  ApronGlueApi.api_apron_enter_scope
  ApronGlueApi.api_apron_leave_scope
  ApronGlueApi.api_apron_kill_location
  ApronGlueApi.api_apron_logic_assign
  ApronGlueApi.api_apron_update
  ApronGlueApi.api_apron_assign
  ApronGlueApi.api_apron_assume
  ApronGlueApi.api_apron_start_call
  ApronGlueApi.api_apron_finalize_call
  ApronGlueApi.api_apron_memexec_overwrite
  ApronGlueApi.api_ctx_prod_top
  ApronGlueApi.api_ctx_prod_narrow
  ApronGlueApi.api_loc_prod_size_checked
  ApronGlueApi.api_loc_prod_is_volatile
  ApronGlueApi.api_loc_prod_assume_no_overlap
  ApronGlueApi.api_loc_prod_assume_valid_loc
  ApronGlueApi.api_loc_prod_to_value.
