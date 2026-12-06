From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From MultidimVerified Require Import
  MultidimTypes AbstractOffset Segmentation AbstractStructure TypedMemory MultidimApi
  MultidimCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: 100% of the top-level theorems of the multidim files.       *)
(** MultidimTypes (0), AbstractOffset (11), Segmentation (16), AbstractStructure (19), TypedMemory (21), MultidimApi (0), MultidimCompCertBridge (29), NegativeWitnesses (28) *)
(** = 124 theorems.
    Classes: every theorem of the types, offset, segmentation, structure,
    typed-memory, API and negative-witness files must print
    "Closed under the global context"; bridge theorems over [Values],
    [Memory], [Cop] and [Clight.eval_expr] may only use the 4 standard
    Stdlib.Reals axioms; bridge theorems over [ClightBigstep.exec_stmt] may
    additionally use CompCert's own [Events.external_functions_sem] and
    [Events.inline_assembly_sem]. *)
(** ========================================================================= *)

(* MultidimTypes (0 theorems) *)

(* AbstractOffset (11 theorems) *)
Print Assumptions AbstractOffset.ao_eqb_sound.
Print Assumptions AbstractOffset.ao_append_sound.
Print Assumptions AbstractOffset.ao_append_complete.
Print Assumptions AbstractOffset.mb_add_sound.
Print Assumptions AbstractOffset.ao_add_index_sound.
Print Assumptions AbstractOffset.ao_add_index_complete.
Print Assumptions AbstractOffset.ao_is_singleton_sound.
Print Assumptions AbstractOffset.ao_references_sound.
Print Assumptions AbstractOffset.ao_of_var_address_sound.
Print Assumptions AbstractOffset.ao_of_ival_sound.
Print Assumptions AbstractOffset.ao_of_ival_closed.

(* Segmentation (16 theorems) *)
Print Assumptions Segmentation.b_cmp_sound.
Print Assumptions Segmentation.seg_single_sound.
Print Assumptions Segmentation.seg_raw_sound.
Print Assumptions Segmentation.seg_map_sound.
Print Assumptions Segmentation.seg_weak_erase_sound.
Print Assumptions Segmentation.seg_is_included_sound.
Print Assumptions Segmentation.seg_read_sound.
Print Assumptions Segmentation.seg_read_any_sound.
Print Assumptions Segmentation.seg_remove_empty_sound.
Print Assumptions Segmentation.seg_unify_sound_l.
Print Assumptions Segmentation.seg_unify_sound_r.
Print Assumptions Segmentation.seg_update_sound.
Print Assumptions Segmentation.seg_add_bounds_sound.
Print Assumptions Segmentation.seg_hull_sound.
Print Assumptions Segmentation.seg_incr_bound_sound.
Print Assumptions Segmentation.seg_update_not_bot.

(* AbstractStructure (19 theorems) *)
Print Assumptions AbstractStructure.st_of_raw_sound.
Print Assumptions AbstractStructure.st_raw_sound.
Print Assumptions AbstractStructure.st_read_sound.
Print Assumptions AbstractStructure.st_map_sound.
Print Assumptions AbstractStructure.st_weak_erase_sound.
Print Assumptions AbstractStructure.st_update_sound.
Print Assumptions AbstractStructure.st_unify_sound_l.
Print Assumptions AbstractStructure.st_unify_sound_r.
Print Assumptions AbstractStructure.st_is_included_sound.
Print Assumptions AbstractStructure.dj_smash_sound.
Print Assumptions AbstractStructure.dj_of_struct_sound.
Print Assumptions AbstractStructure.dj_of_raw_sound.
Print Assumptions AbstractStructure.dj_raw_sound.
Print Assumptions AbstractStructure.dj_weak_erase_sound.
Print Assumptions AbstractStructure.dj_is_included_sound.
Print Assumptions AbstractStructure.dj_unify_sound_l.
Print Assumptions AbstractStructure.dj_unify_sound_r.
Print Assumptions AbstractStructure.dj_read_sound.
Print Assumptions AbstractStructure.dj_update_sound.

(* TypedMemory (21 theorems) *)
Print Assumptions TypedMemory.tm_top_sound.
Print Assumptions TypedMemory.tm_zero_sound.
Print Assumptions TypedMemory.tm_is_top_sound.
Print Assumptions TypedMemory.tm_weak_erase_sound.
Print Assumptions TypedMemory.tm_join_sound_l.
Print Assumptions TypedMemory.tm_join_sound_r.
Print Assumptions TypedMemory.tm_widen_sound_l.
Print Assumptions TypedMemory.tm_widen_sound_r.
Print Assumptions TypedMemory.tm_smash_sound_l.
Print Assumptions TypedMemory.tm_smash_sound_r.
Print Assumptions TypedMemory.tm_read_sound.
Print Assumptions TypedMemory.tm_get_sound.
Print Assumptions TypedMemory.tm_extract_sound.
Print Assumptions TypedMemory.tm_update_sound.
Print Assumptions TypedMemory.tm_set_sound.
Print Assumptions TypedMemory.tm_erase_sound.
Print Assumptions TypedMemory.tm_overwrite_sound.
Print Assumptions TypedMemory.tm_reinforce_sound.
Print Assumptions TypedMemory.tm_segmentation_hint_sound.
Print Assumptions TypedMemory.tm_is_included_sound.
Print Assumptions TypedMemory.tm_incr_bound_sound.

(* MultidimApi (0 theorems) *)

(* MultidimCompCertBridge (29 theorems) *)
Print Assumptions MultidimCompCertBridge.bridge_store_path.
Print Assumptions MultidimCompCertBridge.bridge_load_path.
Print Assumptions MultidimCompCertBridge.bridge_load_store_path.
Print Assumptions MultidimCompCertBridge.bridge_store_array_cell.
Print Assumptions MultidimCompCertBridge.bridge_store_struct_field.
Print Assumptions MultidimCompCertBridge.bridge_store_array_struct_field.
Print Assumptions MultidimCompCertBridge.bridge_store_array2_cell.
Print Assumptions MultidimCompCertBridge.bridge_store_union_member.
Print Assumptions MultidimCompCertBridge.bridge_load_array_cell.
Print Assumptions MultidimCompCertBridge.bridge_load_struct_field.
Print Assumptions MultidimCompCertBridge.bridge_load_array_struct_field.
Print Assumptions MultidimCompCertBridge.bridge_load_array2_cell.
Print Assumptions MultidimCompCertBridge.bridge_load_union_member.
Print Assumptions MultidimCompCertBridge.bridge_union_int_read.
Print Assumptions MultidimCompCertBridge.bridge_array_cell_in_gamma.
Print Assumptions MultidimCompCertBridge.bridge_array_cell_scalar.
Print Assumptions MultidimCompCertBridge.bridge_array_cell_raw.
Print Assumptions MultidimCompCertBridge.bridge_array_cell_itv.
Print Assumptions MultidimCompCertBridge.bridge_struct_field_in_gamma.
Print Assumptions MultidimCompCertBridge.bridge_struct_field_itv.
Print Assumptions MultidimCompCertBridge.bridge_array_struct_field_in_gamma.
Print Assumptions MultidimCompCertBridge.bridge_array2_cell_in_gamma.
Print Assumptions MultidimCompCertBridge.bridge_tagged_struct_update.
Print Assumptions MultidimCompCertBridge.bridge_init_iteration.
Print Assumptions MultidimCompCertBridge.bridge_init_loop_sound.
Print Assumptions MultidimCompCertBridge.bridge_init_inv_gamma.
Print Assumptions MultidimCompCertBridge.bridge_init_for_sound.
Print Assumptions MultidimCompCertBridge.bridge_init_for_exec.
Print Assumptions MultidimCompCertBridge.bridge_tagged_update_exec.

(* NegativeWitnesses (15 theorems) *)
From MultidimVerified Require NegativeWitnesses.
Print Assumptions NegativeWitnesses.refute_raw_union_padding.
Print Assumptions NegativeWitnesses.fixed_raw_union_padding_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_raw_union_padding_values.
Print Assumptions NegativeWitnesses.refute_bound_unsigned_wrap.
Print Assumptions NegativeWitnesses.fixed_bound_unsigned_wrap_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_incr_unsigned_wrap.
Print Assumptions NegativeWitnesses.fixed_incr_unsigned_wrap_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_add_index_out_of_range.
Print Assumptions NegativeWitnesses.fixed_add_index_out_of_range_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_add_index_out_of_range_alias.
Print Assumptions NegativeWitnesses.companion_add_index_out_of_range_checked.
Print Assumptions NegativeWitnesses.fixed_empty_segmentation_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_empty_segmentation_hint.
Print Assumptions NegativeWitnesses.refute_empty_segmentation.
Print Assumptions NegativeWitnesses.fixed_empty_segmentation_check_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_weak_erase_array_bounds.
Print Assumptions NegativeWitnesses.fixed_weak_erase_array_bounds_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_memexec_stale_bounds.
Print Assumptions NegativeWitnesses.fixed_memexec_stale_bounds_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_copy_loses_referers.
Print Assumptions NegativeWitnesses.fixed_copy_loses_referers_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_copy_loses_referers_stale.
Print Assumptions NegativeWitnesses.refute_scope_drops_referers.
Print Assumptions NegativeWitnesses.fixed_scope_drops_referers_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_linearity_addrof.
Print Assumptions NegativeWitnesses.fixed_linearity_addrof_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_oracle_addrof_crash.
Print Assumptions NegativeWitnesses.fixed_oracle_addrof_crash_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml 5.5.2 + Zarith extraction directives (integer-only domain:  *)
(** no float shim).                                                           *)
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

(* MULTIDIM_CORE: 63 operations. *)
Extraction "multidim_core_rocq.ml"
  MultidimApi.api_bit_join
  MultidimApi.api_bit_is_included
  MultidimApi.api_bit_eqb
  MultidimApi.api_mv_top
  MultidimApi.api_mv_of_int
  MultidimApi.api_mv_of_itv
  MultidimApi.api_mv_of_bit
  MultidimApi.api_mv_to_bit
  MultidimApi.api_mv_to_integer
  MultidimApi.api_mv_is_initialized
  MultidimApi.api_mv_join
  MultidimApi.api_mv_widen
  MultidimApi.api_mv_is_included
  MultidimApi.api_mv_narrow
  MultidimApi.api_typ_eqb
  MultidimApi.api_typ_size
  MultidimApi.api_are_typ_compatible
  MultidimApi.api_ao_eqb
  MultidimApi.api_ao_append
  MultidimApi.api_ao_add_index
  MultidimApi.api_ao_is_singleton
  MultidimApi.api_ao_references
  MultidimApi.api_ao_of_var_address
  MultidimApi.api_ao_of_ival
  MultidimApi.api_path_bit_offset
  MultidimApi.api_b_cmp
  MultidimApi.api_b_lt
  MultidimApi.api_b_le
  MultidimApi.api_b_eq
  MultidimApi.api_b_to_integer
  MultidimApi.api_b_lower_bound
  MultidimApi.api_b_upper_bound
  MultidimApi.api_mb_succ
  MultidimApi.api_mb_pred
  MultidimApi.api_mb_incr
  MultidimApi.api_seg_single
  MultidimApi.api_seg_raw
  MultidimApi.api_seg_hull
  MultidimApi.api_seg_remove_empty
  MultidimApi.api_seg_aging
  MultidimApi.api_st_read
  MultidimApi.api_st_raw
  MultidimApi.api_mk_cfg
  MultidimApi.api_raw
  MultidimApi.api_of_raw
  MultidimApi.api_of_value
  MultidimApi.api_to_value
  MultidimApi.api_top
  MultidimApi.api_zero
  MultidimApi.api_is_top
  MultidimApi.api_get
  MultidimApi.api_extract
  MultidimApi.api_weak_erase
  MultidimApi.api_erase
  MultidimApi.api_set
  MultidimApi.api_overwrite
  MultidimApi.api_reinforce
  MultidimApi.api_is_included
  MultidimApi.api_join
  MultidimApi.api_widen
  MultidimApi.api_smash
  MultidimApi.api_incr_bound
  MultidimApi.api_segmentation_hint.
