From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From CilTransformVerified Require
  CtTypes CtLang CtLower CtUnroll CtUnrollAnnot CtSwitch CtInline CtSpecialFloat CtOneret CtMerge
  CtScoped CtClone CtApi NegativeWitnesses CilTransformCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: one directive per Theorem of every CilTransform_core file.   *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions CtLower.collapse_ok_sound.
Print Assumptions CtLower.low_sound.
Print Assumptions CtLower.asg_sound.
Print Assumptions CtLower.asgop_sound.
Print Assumptions CtLower.postinc_sound.
Print Assumptions CtLower.asgop_idx_sound.
Print Assumptions CtLower.lower_for_sound.
Print Assumptions CtLower.lower_dowhile_sound.
Print Assumptions CtUnroll.unroll_sound.
Print Assumptions CtUnrollAnnot.unroll_annot_loopentry_sound.
Print Assumptions CtUnrollAnnot.loopentry_sound.
Print Assumptions CtUnrollAnnot.invariant_sound.
Print Assumptions CtUnrollAnnot.copy_name_fresh.
Print Assumptions CtUnrollAnnot.retarget_labelled.
Print Assumptions CtSwitch.dispatch_sound.
Print Assumptions CtInline.inline_pre_sound.
Print Assumptions CtInline.inline_requires_sound.
Print Assumptions CtInline.inline_static_shared.
Print Assumptions CtInline.inline_locals_fresh.
Print Assumptions CtInline.inline_copyin_sound.
Print Assumptions CtSpecialFloat.sf_fixed_sound.
Print Assumptions CtOneret.oneret_sound.
Print Assumptions CtOneret.oneret_void_sound.
Print Assumptions CtMerge.merge_sound.
Print Assumptions CtMerge.merge_statics_isolated.
Print Assumptions CtMerge.rmtmps_sound.
Print Assumptions CtMerge.rmtmps_converges.
Print Assumptions CtApi.api_tmp_inj.
Print Assumptions CtApi.tenv_of_api_tmp.
Print Assumptions CtApi.api_lower_sound.
Print Assumptions CtApi.api_lower_postinc_sound.
Print Assumptions CtApi.api_labelled_spec.
Print Assumptions NegativeWitnesses.fixed_cond_assign_tresult_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_cond_assign_tresult.
Print Assumptions NegativeWitnesses.companion_cond_assign_tresult_values.
Print Assumptions NegativeWitnesses.fixed_bool_call_collapse_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_bool_call_collapse.
Print Assumptions NegativeWitnesses.companion_bool_call_collapse_values.
Print Assumptions NegativeWitnesses.fixed_simplify_cfg_default_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_simplify_cfg_default.
Print Assumptions NegativeWitnesses.companion_simplify_cfg_default_values.
Print Assumptions NegativeWitnesses.fixed_ulevel_residual_loopentry_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ulevel_residual_loopentry.
Print Assumptions NegativeWitnesses.fixed_ulevel_invariant_residual_only_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ulevel_invariant_residual_only.
Print Assumptions NegativeWitnesses.fixed_ulevel_copy_name_capture_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ulevel_copy_name_capture.
Print Assumptions NegativeWitnesses.fixed_ulevel_goto_loop_label_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ulevel_goto_loop_label.
Print Assumptions NegativeWitnesses.fixed_inline_pre_label_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inline_pre_label.
Print Assumptions NegativeWitnesses.fixed_inline_requires_dropped_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inline_requires_dropped.
Print Assumptions NegativeWitnesses.fixed_special_float_negated_requires_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_special_float_negated_requires.
Print Assumptions NegativeWitnesses.fixed_special_float_merge_assigns_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_special_float_merge_assigns.
Print Assumptions CilTransformCompCertBridge.bridge_conv_sem_cast_32.
Print Assumptions CilTransformCompCertBridge.bridge_conv_sem_cast_32_64.
Print Assumptions CilTransformCompCertBridge.bridge_cond_tresult_cast_general.
Print Assumptions CilTransformCompCertBridge.bridge_cond_tresult_cast.
Print Assumptions CilTransformCompCertBridge.bridge_bool_cast_conv.
Print Assumptions CilTransformCompCertBridge.bridge_bool_store_2.
Print Assumptions CilTransformCompCertBridge.bridge_and_short_circuit.
Print Assumptions CilTransformCompCertBridge.bridge_and_right.
Print Assumptions CilTransformCompCertBridge.bridge_and_lowered_ctlower.
Print Assumptions CilTransformCompCertBridge.bridge_unroll_while.
Print Assumptions CtScoped.vla_size_captured.
Print Assumptions CtScoped.compound_literal_reinit.
Print Assumptions CtScoped.stmt_expr_sound.
Print Assumptions CtClone.clone_sound.
Print Assumptions CtClone.filter_sound.
(* AUDIT_END *)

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
  "(fun fO fS n -> if n <= 0 then fO () else fS (n - 1))".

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
Extract Inlined Constant Nat.eqb => "(=)".
Extract Inlined Constant Nat.ltb => "(<)".

(* CIL_TRANSFORM_CORE: 42 operations. *)
Extraction "cil_transform_core_rocq.ml"
  CtApi.api_tmp
  CtApi.api_conv
  CtApi.api_uac
  CtApi.api_binop_eval
  CtApi.api_run
  CtApi.api_asg_src
  CtApi.api_lower
  CtApi.api_lower_upstream
  CtApi.api_collapse
  CtApi.api_collapse_upstream
  CtApi.api_asgop_src
  CtApi.api_lower_asgop
  CtApi.api_postinc_src
  CtApi.api_lower_postinc
  CtApi.api_unroll
  CtApi.api_entry
  CtApi.api_entry_upstream
  CtApi.api_inv_obligations
  CtApi.api_inv_obligations_upstream
  CtApi.api_copy_name
  CtApi.api_copy_name_upstream
  CtApi.api_retarget
  CtApi.api_retarget_upstream
  CtApi.api_labelled
  CtApi.api_dispatch
  CtApi.api_dispatch_upstream
  CtApi.api_eval_pred
  CtApi.api_inline_pred
  CtApi.api_inline_pred_upstream
  CtApi.api_inline_requires
  CtApi.api_inline_requires_upstream
  CtApi.api_sf
  CtApi.api_sf_upstream
  CtApi.api_sf_pre
  CtApi.api_sf_allowed
  CtApi.api_sf_no_special
  CtApi.api_oneret
  CtApi.api_resolve_sep
  CtApi.api_merge
  CtApi.api_rename_ref
  CtApi.api_lookup
  CtApi.api_keep_closure.
