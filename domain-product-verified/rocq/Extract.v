(** * Extract: assumption audit and OCaml extraction of DomainProduct_core. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From DomainProductVerified Require Import
  ProductTypes ValueProduct DomainProduct DomainInstances DomainModeLift
  DomainProductApi DomainProductCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level theorem of DomainProduct_core (96).       *)
(** Every theorem outside DomainProductCompCertBridge.v must print           *)
(** "Closed under the global context".                                        *)
(** ========================================================================= *)

(* ProductTypes (6 theorems) *)
Print Assumptions ProductTypes.status_inter_sound.
Print Assumptions ProductTypes.status_inter_comm.
Print Assumptions ProductTypes.status_inter_unknown_l.
Print Assumptions ProductTypes.bsl_join_covers_l.
Print Assumptions ProductTypes.bsl_join_covers_r.
Print Assumptions ProductTypes.bsl_join_top.

(* ValueProduct (9 theorems) *)
Print Assumptions ValueProduct.vprod_ok.
Print Assumptions ValueProduct.vprod_narrow_none_disjoint.
Print Assumptions ValueProduct.narrow_truth_sound.
Print Assumptions ValueProduct.narrow_truth_false_wins.
Print Assumptions ValueProduct.vd_ival_ok.
Print Assumptions ValueProduct.vd_sign_ok.
Print Assumptions ValueProduct.reduce_cs_sound.
Print Assumptions ValueProduct.vd_cs_ok.
Print Assumptions ValueProduct.reduce_all_sound.

(* DomainProduct (14 theorems) *)
Print Assumptions DomainProduct.dp_merge_sound.
Print Assumptions DomainProduct.dp_merge_unreduced_left.
Print Assumptions DomainProduct.dp_merge_unreduced_right.
Print Assumptions DomainProduct.dp_merge_keeps_proof.
Print Assumptions DomainProduct.dp_eval_pred_sound.
Print Assumptions DomainProduct.prod_dom_ok.
Print Assumptions DomainProduct.prod_relate_covers.
Print Assumptions DomainProduct.prod_absent_top.
Print Assumptions DomainProduct.prod_narrow_none_disjoint.
Print Assumptions DomainProduct.store_get_prod_sound.
Print Assumptions DomainProduct.store_callstacks_prod_left.
Print Assumptions DomainProduct.store_set_get.
Print Assumptions DomainProduct.store_set_get_other.
Print Assumptions DomainProduct.store_prod_roundtrip.

(* DomainInstances (8 theorems) *)
Print Assumptions DomainInstances.cvd_ok.
Print Assumptions DomainInstances.cvd_not_absent_top.
Print Assumptions DomainInstances.eqd_ok.
Print Assumptions DomainInstances.eqd_absent_top.
Print Assumptions DomainInstances.eq_copy_sound.
Print Assumptions DomainInstances.taint_dom_ok.
Print Assumptions DomainInstances.taint_dom_absent_top.
Print Assumptions DomainInstances.taint_havoc_fixed_sound.

(* DomainModeLift (27 theorems) *)
Print Assumptions DomainModeLift.mode_join_comm.
Print Assumptions DomainModeLift.mode_join_assoc.
Print Assumptions DomainModeLift.mode_join_idem.
Print Assumptions DomainModeLift.mode_narrow_comm.
Print Assumptions DomainModeLift.mode_narrow_idem.
Print Assumptions DomainModeLift.mode_join_write.
Print Assumptions DomainModeLift.mode_chars_roundtrip.
Print Assumptions DomainModeLift.fmode_print_fixed_roundtrip.
Print Assumptions DomainModeLift.restrict_join_sound.
Print Assumptions DomainModeLift.restrict_narrow_sound.
Print Assumptions DomainModeLift.restrict_incl_sound.
Print Assumptions DomainModeLift.restrict_extract_sound.
Print Assumptions DomainModeLift.restrict_bound_absent_top.
Print Assumptions DomainModeLift.restrict_assign_sound.
Print Assumptions DomainModeLift.restrict_havoc_sound.
Print Assumptions DomainModeLift.restrict_assume_sound.
Print Assumptions DomainModeLift.restrict_scope_sound.
Print Assumptions DomainModeLift.restrict_start_call_sound.
Print Assumptions DomainModeLift.restrict_finalize_sound.
Print Assumptions DomainModeLift.restrict_filter_sound.
Print Assumptions DomainModeLift.restrict_reuse_sound.
Print Assumptions DomainModeLift.cfg_fixed_wraps_only_absent_top.
Print Assumptions DomainModeLift.cfg_fixed_agrees_upstream.
Print Assumptions DomainModeLift.cfg_main_mode_all.
Print Assumptions DomainModeLift.lift_dom_ok.
Print Assumptions DomainModeLift.conv_id_ok.
Print Assumptions DomainModeLift.conv_cs_ival_ok.

(* DomainProductApi (13 theorems) *)
Print Assumptions DomainProductApi.ce_dom_ok.
Print Assumptions DomainProductApi.ct_dom_ok.
Print Assumptions DomainProductApi.cet_dom_ok.
Print Assumptions DomainProductApi.et_absent_top.
Print Assumptions DomainProductApi.api_ce_extract_is_product.
Print Assumptions DomainProductApi.api_ce_assign_is_product.
Print Assumptions DomainProductApi.api_ce_assign_sound.
Print Assumptions DomainProductApi.api_ce_extract_sound.
Print Assumptions DomainProductApi.api_ct_assign_sound.
Print Assumptions DomainProductApi.start_formals_f_eq.
Print Assumptions DomainProductApi.api_rt_assign_fixed_sound.
Print Assumptions DomainProductApi.api_re_extract_sound.
Print Assumptions DomainProductApi.api_re_start_call_sound.

(* DomainProductCompCertBridge (7 theorems) *)
Print Assumptions DomainProductCompCertBridge.eval_funcall_copy_effect.
Print Assumptions DomainProductCompCertBridge.copy_cst_is_cassign.
Print Assumptions DomainProductCompCertBridge.clight_restrict_copy_sound.
Print Assumptions DomainProductCompCertBridge.clight_mode_switch_call_sound.
Print Assumptions DomainProductCompCertBridge.eval_expr_global_int_value.
Print Assumptions DomainProductCompCertBridge.clight_product_extract_sound.
Print Assumptions DomainProductCompCertBridge.clight_ce_extract_sound.

(* NegativeWitnesses (12 theorems) *)
Print Assumptions NegativeWitnesses.refute_taint_mode_havoc.
Print Assumptions NegativeWitnesses.companion_taint_mode_havoc_upstream_is_identity.
Print Assumptions NegativeWitnesses.companion_taint_mode_havoc_fixed_taints_pub.
Print Assumptions NegativeWitnesses.fixed_taint_mode_havoc_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_cvalue_mode_scope.
Print Assumptions NegativeWitnesses.companion_cvalue_mode_scope_upstream_wraps_cvalue.
Print Assumptions NegativeWitnesses.companion_cvalue_mode_scope_cvd_not_absent_top.
Print Assumptions NegativeWitnesses.fixed_cvalue_mode_scope_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_fmode_none_prints_all.
Print Assumptions NegativeWitnesses.fixed_fmode_none_prints_all_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_restrict_nowrite_scope.
Print Assumptions NegativeWitnesses.fixed_restrict_nowrite_scope_satisfies_spec.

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

(* DOMAIN_PRODUCT_CORE: 47 operations + api_exported_ops. *)
Extraction "domain_product_core_rocq.ml"
  DomainProductApi.api_status_inter
  DomainProductApi.api_merge_ival
  DomainProductApi.api_eval_pred
  DomainProductApi.api_vp_narrow_cs
  DomainProductApi.api_vp_join_cs
  DomainProductApi.api_narrow_truth_cs
  DomainProductApi.api_reduce_cs
  DomainProductApi.api_ival_const
  DomainProductApi.api_ival_range
  DomainProductApi.api_ival_join
  DomainProductApi.api_ival_narrow
  DomainProductApi.api_ival_mem
  DomainProductApi.api_sign_of_z
  DomainProductApi.api_ce_join
  DomainProductApi.api_ce_narrow
  DomainProductApi.api_ce_incl
  DomainProductApi.api_ce_extract
  DomainProductApi.api_ce_assign
  DomainProductApi.api_ce_havoc
  DomainProductApi.api_ce_relate
  DomainProductApi.api_ce_reuse
  DomainProductApi.api_eq_copy
  DomainProductApi.api_ct_assign
  DomainProductApi.api_ct_join
  DomainProductApi.api_taint_mem
  DomainProductApi.api_taint_havoc_fixed
  DomainProductApi.api_taint_havoc_upstream
  DomainProductApi.api_store_get_prod_ce
  DomainProductApi.api_store_get_cv
  DomainProductApi.api_store_set_cv
  DomainProductApi.api_mode_join
  DomainProductApi.api_mode_narrow
  DomainProductApi.api_mode_of_chars
  DomainProductApi.api_mode_to_chars
  DomainProductApi.api_fmode_parse
  DomainProductApi.api_fmode_print_upstream
  DomainProductApi.api_fmode_print_fixed
  DomainProductApi.api_rt_assign_fixed
  DomainProductApi.api_rt_assign_upstream
  DomainProductApi.api_rt_finalize
  DomainProductApi.api_rc_start_call
  DomainProductApi.api_rc_extract
  DomainProductApi.api_re_start_call
  DomainProductApi.api_re_extract
  DomainProductApi.api_mode_lookup
  DomainProductApi.api_cfg_upstream
  DomainProductApi.api_cfg_fixed
  DomainProductApi.api_exported_ops.
