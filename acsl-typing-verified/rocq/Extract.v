From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From AcslTypingVerified Require
  AcslTypes AcslUnify AcslLogicConst AcslFold AcslCoerce AcslSpec AcslInductive AcslTyping AcslScope AcslSame NegativeWitnesses AcslTypingApi AcslCompCertBridge.

(** ========================================================================= *)
(** Axiom audit: every top-level Theorem of AcslTyping_core (109 theorems).
    AcslTypes (0), AcslUnify (5), AcslLogicConst (14), AcslFold (3), AcslCoerce (5), AcslSpec (2), AcslInductive (5), AcslTyping (11), AcslScope (10), AcslSame (7), NegativeWitnesses (23), AcslTypingApi (10), AcslCompCertBridge (14). *)
(** ========================================================================= *)

(* AcslTypes (0 theorems) *)

(* AcslUnify (5 theorems) *)
Print Assumptions AcslUnify.occurs_no_unifier.
Print Assumptions AcslUnify.unify_sound.
Print Assumptions AcslUnify.unify_refl.
Print Assumptions AcslUnify.is_instance_sound.
Print Assumptions AcslUnify.set_of_self_not_instance.

(* AcslLogicConst (14 theorems) *)
Print Assumptions AcslLogicConst.pand_sound.
Print Assumptions AcslLogicConst.por_sound.
Print Assumptions AcslLogicConst.pnot_sound_neg.
Print Assumptions AcslLogicConst.pnot_sound_pos.
Print Assumptions AcslLogicConst.pimplies_sound.
Print Assumptions AcslLogicConst.pif_sound.
Print Assumptions AcslLogicConst.piff_sound.
Print Assumptions AcslLogicConst.plet_sound.
Print Assumptions AcslLogicConst.pforall_sound.
Print Assumptions AcslLogicConst.pexists_sound.
Print Assumptions AcslLogicConst.pands_sound.
Print Assumptions AcslLogicConst.pors_sound.
Print Assumptions AcslLogicConst.peval_sound.
Print Assumptions AcslLogicConst.pxor_sound.

(* AcslFold (3 theorems) *)
Print Assumptions AcslFold.fold_sound.
Print Assumptions AcslFold.fold_div_mod_zero_none.
Print Assumptions AcslFold.upstream_agrees_nonneg.

(* AcslCoerce (17 theorems) *)
Print Assumptions AcslCoerce.numeric_coerce_preserves.
Print Assumptions AcslCoerce.numeric_coerce_refines_upstream.
Print Assumptions AcslCoerce.numeric_coerce_upstream_ok_int.
Print Assumptions AcslCoerce.numeric_coerce_upstream_ok_real.
Print Assumptions AcslCoerce.suffixed_literal_exact.
Print Assumptions AcslCoerce.is_exact_float_spec.
Print Assumptions AcslCoerce.fits_in_width_agrees_fits_in_int.
Print Assumptions AcslCoerce.truncate_int_width_agrees_wrap.
Print Assumptions AcslCoerce.truncate_int_width_in_range.
Print Assumptions AcslCoerce.truncate_int_width_flag.
Print Assumptions AcslCoerce.truncate_int_width_bool_nonzero.
Print Assumptions AcslCoerce.type_acsl_wchar_in_range.
Print Assumptions AcslCoerce.check_acsl_narrow_char_codes_sound.
Print Assumptions AcslCoerce.refute_buggy_acsl_wchar_trunc.
Print Assumptions AcslCoerce.fixed_acsl_wchar_trunc_satisfies_spec.
Print Assumptions AcslCoerce.refute_buggy_acsl_narrow_char_range.
Print Assumptions AcslCoerce.fixed_acsl_narrow_char_range_satisfies_spec.

(* AcslSpec (2 theorems) *)
Print Assumptions AcslSpec.merge_complete.
Print Assumptions AcslSpec.merge_name.

(* AcslInductive (5 theorems) *)
Print Assumptions AcslInductive.check_def_monotone.
Print Assumptions AcslInductive.lfp_fixpoint.
Print Assumptions AcslInductive.lfp_least.
Print Assumptions AcslInductive.check_def_has_lfp.
Print Assumptions AcslInductive.check_hyp_agrees.

(* AcslTyping (11 theorems) *)
Print Assumptions AcslTyping.implicit_ok_preserves.
Print Assumptions AcslTyping.implicit_ok_cast_id.
Print Assumptions AcslTyping.implicit_upstream_agrees_same_sign.
Print Assumptions AcslTyping.arith_binop_integral.
Print Assumptions AcslTyping.arith_binop_float.
Print Assumptions AcslTyping.promoted_add_exact.
Print Assumptions AcslTyping.cast_bool_is_ne_zero.
Print Assumptions AcslTyping.implicit_real_to_integer_rejected.
Print Assumptions AcslTyping.implicit_bool_to_integer_rejected.
Print Assumptions AcslTyping.type_ptr_sub_compatible.
Print Assumptions AcslTyping.type_ptr_sub_complete.

(* AcslScope (10 theorems) *)
Print Assumptions AcslScope.lookup_innermost.
Print Assumptions AcslScope.lookup_other.
Print Assumptions AcslScope.lookup_logic_shadows_c.
Print Assumptions AcslScope.tsubst_sound.
Print Assumptions AcslScope.let_elim.
Print Assumptions AcslScope.formal_post_reads_pre.
Print Assumptions AcslScope.old_not_in_requires.
Print Assumptions AcslScope.default_label_ok.
Print Assumptions AcslScope.lemma_rejects_here.
Print Assumptions AcslScope.norm_label_preserves_ok.

(* AcslSame (7 theorems) *)
Print Assumptions AcslSame.is_same_term_sound.
Print Assumptions AcslSame.is_same_pred_sound.
Print Assumptions AcslSame.is_same_not_alpha.
Print Assumptions AcslSame.is_same_cterm_sound.
Print Assumptions AcslSame.is_same_literal_suffix.
Print Assumptions AcslSame.expr_to_term_correct.
Print Assumptions AcslSame.expr_to_term_cast_needed.

(* NegativeWitnesses (25 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_numeric_coerce_inexact_literal.
Print Assumptions NegativeWitnesses.fixed_numeric_coerce_inexact_literal_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_numeric_coerce_inexact_literal_c_compare.
Print Assumptions NegativeWitnesses.refute_buggy_numeric_coerce_bool_cast.
Print Assumptions NegativeWitnesses.fixed_numeric_coerce_bool_cast_satisfies_spec.
Print Assumptions NegativeWitnesses.companion_numeric_coerce_bool_cast_value.
Print Assumptions NegativeWitnesses.refute_buggy_pxor_true.
Print Assumptions NegativeWitnesses.fixed_pxor_true_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_constfold_div_mod_euclid_div.
Print Assumptions NegativeWitnesses.refute_buggy_constfold_div_mod_euclid_mod.
Print Assumptions NegativeWitnesses.refute_buggy_constfold_div_mod_euclid_crash.
Print Assumptions NegativeWitnesses.fixed_constfold_div_mod_euclid_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_same_behavior_allocation.
Print Assumptions NegativeWitnesses.fixed_same_behavior_allocation_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_inductive_positivity_ite_xor_concl.
Print Assumptions NegativeWitnesses.refute_buggy_inductive_positivity_ite_xor_premise_if.
Print Assumptions NegativeWitnesses.refute_buggy_inductive_positivity_ite_xor_premise_xor.
Print Assumptions NegativeWitnesses.fixed_inductive_positivity_ite_xor_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_inductive_positivity_ite_xor_rejects_witnesses_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_ptr_minus_incompatible.
Print Assumptions NegativeWitnesses.fixed_ptr_minus_incompatible_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_implicit_int_sign.
Print Assumptions NegativeWitnesses.fixed_implicit_int_sign_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_numeric_coerce_bool_cast_truncate_256.
Print Assumptions NegativeWitnesses.fixed_numeric_coerce_bool_cast_truncate_satisfies_spec.

(* AcslTypingApi (14 theorems) *)
Print Assumptions AcslTypingApi.api_fold_spec.
Print Assumptions AcslTypingApi.api_peval_spec.
Print Assumptions AcslTypingApi.api_pxor_spec.
Print Assumptions AcslTypingApi.api_numeric_coerce_spec.
Print Assumptions AcslTypingApi.api_merge_spec.
Print Assumptions AcslTypingApi.api_check_def_spec.
Print Assumptions AcslTypingApi.api_unify_spec.
Print Assumptions AcslTypingApi.api_type_ptr_sub_spec.
Print Assumptions AcslTypingApi.api_implicit_int_spec.
Print Assumptions AcslTypingApi.api_wrap_spec.
Print Assumptions AcslTypingApi.api_is_exact_float_spec.
Print Assumptions AcslTypingApi.api_truncate_int_width_spec.
Print Assumptions AcslTypingApi.api_type_acsl_wchar_spec.
Print Assumptions AcslTypingApi.api_check_acsl_narrow_char_codes_spec.

(* AcslCompCertBridge (14 theorems) *)
Print Assumptions AcslCompCertBridge.bridge_wrap_int.
Print Assumptions AcslCompCertBridge.bridge_wrap_uint.
Print Assumptions AcslCompCertBridge.bridge_wrap_long.
Print Assumptions AcslCompCertBridge.bridge_wrap_ulong.
Print Assumptions AcslCompCertBridge.bridge_cast_bool.
Print Assumptions AcslCompCertBridge.bridge_cast_bool_two.
Print Assumptions AcslCompCertBridge.bridge_divs_def.
Print Assumptions AcslCompCertBridge.bridge_mods_rem.
Print Assumptions AcslCompCertBridge.bridge_divs_example.
Print Assumptions AcslCompCertBridge.bridge_fold_div_compcert.
Print Assumptions AcslCompCertBridge.bridge_fold_mod_compcert.
Print Assumptions AcslCompCertBridge.bridge_add_wraps.
Print Assumptions AcslCompCertBridge.bridge_q_of_binary_exact.
Print Assumptions AcslCompCertBridge.bridge_literal_01_inexact.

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
Extract Inlined Constant Z.modulo =>
  "Zarith_shim.z_fmod".
Extract Inlined Constant Z.div_eucl =>
  "Zarith_shim.z_fdiv_rem".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl =>
  "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(** Flocq's [BSN2B'] has an absurd [NaN] case (excluded by its proof
    argument [is_nan x = false]) that would extract to [assert false];
    the total version below agrees with it on every reachable input. *)
Extract Constant Flocq.IEEE754.Binary.BSN2B' =>
  "(fun _ _ x -> match x with B754_zero s -> B754_zero0 s | B754_infinity s -> B754_infinity0 s | B754_nan -> B754_nan0 (false, Zarith_shim.z_one) | B754_finite (s, m, e) -> B754_finite0 (s, m, e))".

(* ACSL_TYPING_CORE: 57 operations (45 verified + 12 _upstream). *)
Extraction "acsl_typing_core_rocq.ml"
  AcslTypingApi.api_ik_min
  AcslTypingApi.api_ik_max
  AcslTypingApi.api_wrap
  AcslTypingApi.api_in_range
  AcslTypingApi.api_unify
  AcslTypingApi.api_is_instance
  AcslTypingApi.api_apply_subst
  AcslTypingApi.api_env_of_list
  AcslTypingApi.api_teval
  AcslTypingApi.api_peval
  AcslTypingApi.api_pand
  AcslTypingApi.api_por
  AcslTypingApi.api_pnot
  AcslTypingApi.api_pxor
  AcslTypingApi.api_pxor_upstream
  AcslTypingApi.api_pimplies
  AcslTypingApi.api_pif
  AcslTypingApi.api_piff
  AcslTypingApi.api_pforall
  AcslTypingApi.api_pexists
  AcslTypingApi.api_fold
  AcslTypingApi.api_fold_upstream
  AcslTypingApi.api_fsem
  AcslTypingApi.api_c_literal
  AcslTypingApi.api_suffixed_literal
  AcslTypingApi.api_denote
  AcslTypingApi.api_numeric_coerce
  AcslTypingApi.api_numeric_coerce_upstream
  AcslTypingApi.api_qeq
  AcslTypingApi.api_is_exact_float
  AcslTypingApi.api_is_exact_float_upstream
  AcslTypingApi.api_fits_in_int_width
  AcslTypingApi.api_fits_in_int_width_upstream
  AcslTypingApi.api_truncate_int_width
  AcslTypingApi.api_truncate_int_width_upstream
  AcslTypingApi.api_type_acsl_wchar
  AcslTypingApi.api_type_acsl_wchar_upstream
  AcslTypingApi.api_check_acsl_narrow_char_codes
  AcslTypingApi.api_check_acsl_narrow_char_codes_upstream
  AcslTypingApi.api_is_same_behavior
  AcslTypingApi.api_is_same_behavior_upstream
  AcslTypingApi.api_merge_behavior
  AcslTypingApi.api_merge_behavior_upstream
  AcslTypingApi.api_merge_allocation
  AcslTypingApi.api_check_def
  AcslTypingApi.api_check_def_upstream
  AcslTypingApi.api_implicit_int
  AcslTypingApi.api_implicit_int_upstream
  AcslTypingApi.api_arith_binop_type
  AcslTypingApi.api_elab_cast
  AcslTypingApi.api_run_cast
  AcslTypingApi.api_type_ptr_sub
  AcslTypingApi.api_type_ptr_sub_upstream
  AcslTypingApi.api_lookup
  AcslTypingApi.api_psubst
  AcslTypingApi.api_label_ok
  AcslTypingApi.api_default_label.
