From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From RteVerified Require
  RteTypes RteFloat RteSem RteAlarms RteGen RteStmt RteApi
  RteSoundBase RteSound RteSoundStmt RteMono RteCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit (filled by the assumption section below).                      *)
(** ========================================================================= *)

(* AUDIT_BEGIN *)
Print Assumptions RteFloat.zofb_qtrunc.
Print Assumptions RteFloat.f2i_bounds_exact.
Print Assumptions RteFloat.f2i_float_exact.
Print Assumptions RteFloat.zofb_range_exact.
Print Assumptions RteFloat.w32_exact_sum_below.
Print Assumptions RteFloat.w32_rounded_sum_overflows.
Print Assumptions RteFloat.w64_exact_sum_below.
Print Assumptions RteFloat.w64_rounded_sum_overflows.
Print Assumptions RteFloat.bf_to_Q_B2R.
Print Assumptions RteFloat.f2i_real_exact.
Print Assumptions RteSem.eval_fits.
Print Assumptions RteSem.eval_int_range.
Print Assumptions RteAlarms.div_pred_exact.
Print Assumptions RteAlarms.index_pred_exact.
Print Assumptions RteAlarms.shift_pred_exact.
Print Assumptions RteAlarms.overflow_pred_exact.
Print Assumptions RteAlarms.f2i_pred_exact.
Print Assumptions RteAlarms.f2i_pred_exact32.
Print Assumptions RteAlarms.finite_pred_exact64.
Print Assumptions RteAlarms.finite_pred_exact32.
Print Assumptions RteAlarms.nan_pred_exact64.
Print Assumptions RteAlarms.nan_pred_exact32.
Print Assumptions RteAlarms.pointer_value_pred_exact.
Print Assumptions RteAlarms.bool_pred_exact.
Print Assumptions RteGen.rte_verified_no_crash.
Print Assumptions RteSoundBase.cfold_sound.
Print Assumptions RteSoundBase.pointer_alignment_sound.
Print Assumptions RteSoundBase.lval_assertion_sound.
Print Assumptions RteSound.unop_node_sound.
Print Assumptions RteSound.binop_node_sound.
Print Assumptions RteSound.cast_node_sound.
Print Assumptions RteSound.lval_read_sound.
Print Assumptions RteSound.rte_sound_mut.
Print Assumptions RteSound.rte_exp_sound.
Print Assumptions RteSound.rte_lval_sound.
Print Assumptions RteSound.rte_exp_sound_all.
Print Assumptions RteSound.rte_expr_sound.
Print Assumptions RteSound.rte_lval_read_sound.
Print Assumptions RteSoundStmt.rte_instr_sound.
Print Assumptions RteSoundStmt.annotate_sound.
Print Assumptions RteSoundStmt.annotate_land_ok.
Print Assumptions RteSoundStmt.land_eager_fails.
Print Assumptions RteMono.rte_exp_mono.
Print Assumptions RteMono.rte_instr_mono.
Print Assumptions RteMono.rte_exp_trivial_subset.
Print Assumptions RteMono.rte_instr_trivial_subset.
Print Assumptions RteMono.shift_invalid_alarm_false.
Print Assumptions RteCompCertBridge.bridge_int_bounds.
Print Assumptions RteCompCertBridge.bridge_wrap_signed32.
Print Assumptions RteCompCertBridge.bridge_wrap_unsigned32.
Print Assumptions RteCompCertBridge.bridge_wrap_signed64.
Print Assumptions RteCompCertBridge.bridge_add_int.
Print Assumptions RteCompCertBridge.bridge_add_int_overflow.
Print Assumptions RteCompCertBridge.bridge_div_defined.
Print Assumptions RteCompCertBridge.bridge_div_zero.
Print Assumptions RteCompCertBridge.bridge_div_min_m1.
Print Assumptions RteCompCertBridge.bridge_shift_count.
Print Assumptions RteCompCertBridge.bridge_sem_shl.
Print Assumptions RteCompCertBridge.bridge_f2i_double.
Print Assumptions RteCompCertBridge.bridge_f2i_single.
Print Assumptions RteCompCertBridge.bridge_f2i_rounded_sum_undefined.
Print Assumptions RteCompCertBridge.bridge_f2i_big_undefined.
Print Assumptions RteCompCertBridge.bridge_valid_access_alloc.
Print Assumptions RteCompCertBridge.bridge_zero_length_no_access.
Print Assumptions RteCompCertBridge.bridge_exec_guarded_div_zero.
Print Assumptions RteCompCertBridge.bridge_unguarded_div_zero_stuck.
Print Assumptions RteCompCertBridge.bridge_unguarded_f2i_stuck.
Print Assumptions RteCompCertBridge.bridge_guarded_f2i_runs.
Print Assumptions NegativeWitnesses.refute_buggy_f2i_typedef_dst.
Print Assumptions NegativeWitnesses.fixed_f2i_typedef_dst_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_f2i_enum_dst.
Print Assumptions NegativeWitnesses.fixed_f2i_enum_dst_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_f2i_real_arith_pred.
Print Assumptions NegativeWitnesses.fixed_f2i_real_arith_pred_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_zero_length_var_unguarded.
Print Assumptions NegativeWitnesses.fixed_zero_length_var_unguarded_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_shift_trivial_false_invalid.
Print Assumptions NegativeWitnesses.fixed_shift_trivial_false_invalid_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_shift_trivial_zoverflow_crash.
Print Assumptions NegativeWitnesses.fixed_shift_trivial_zoverflow_crash_satisfies_spec.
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

(** Flocq's [Binary.BSN2B'] has an absurd [B754_nan] branch (its proof
    argument excludes NaN), which plain extraction turns into
    [assert false]. It is replaced by the total conversion [BSN2B] with a
    canonical NaN; on every non-NaN input both definitions agree. *)
Extract Constant Flocq.IEEE754.Binary.BSN2B' =>
  "(fun prec emax x -> bSN2B prec emax (B754_nan0 (false, Zarith_shim.z_one)) x)".

(* RTE_CORE: 45 operations. *)
Extraction "rte_core_rocq.ml"
  RteApi.api_flags_default
  RteApi.api_flags_all
  RteApi.api_with_trivial
  RteApi.api_rte_exp
  RteApi.api_rte_exp_upstream
  RteApi.api_rte_instr
  RteApi.api_rte_instr_upstream
  RteApi.api_crash_instr
  RteApi.api_crash_instr_upstream
  RteApi.api_alarm_code
  RteApi.api_codes
  RteApi.api_f2i
  RteApi.api_f2i_upstream
  RteApi.api_cast_node
  RteApi.api_cast_node_upstream
  RteApi.api_lval_assertion
  RteApi.api_lval_assertion_upstream
  RteApi.api_shl_exceeds
  RteApi.api_shl_exceeds_upstream
  RteApi.api_cfold
  RteApi.api_create_pred
  RteApi.api_create_pred_upstream
  RteApi.api_holds
  RteApi.api_holds_upstream
  RteApi.api_eval
  RteApi.api_exec_instr
  RteApi.api_store
  RteApi.api_typeof
  RteApi.api_sizeof
  RteApi.api_ub_enabled
  RteApi.api_ik_min
  RteApi.api_ik_max
  RteApi.api_wrap
  RteApi.api_f64_of_bits
  RteApi.api_f32_of_bits
  RteApi.api_bits_of_f64
  RteApi.api_bits_of_f32
  RteApi.api_zofb64
  RteApi.api_zofb32
  RteApi.api_f64_to_Q
  RteApi.api_f64_add
  RteApi.api_f32_add
  RteApi.api_annotate
  RteApi.api_annotate_upstream
  RteApi.api_exec.
