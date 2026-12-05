From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import IvalUnified.
From EngineVerified Require EngineTypes AlarmsetSpec EvalExprs TransferStmt EngineApi ClightBridge NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level [Theorem] of every engine-verified file.     *)
(** Three classes: [Closed under the global context]; the 4 [Stdlib.Reals]    *)
(** axioms (theorems over [Clight.eval_expr] / CompCert floats / [Mem.load]); *)
(** those plus CompCert's own [Events.external_functions_sem] and            *)
(** [Events.inline_assembly_sem] (theorems over [ClightBigstep.exec_stmt]).   *)
(** This list is generated: one directive per [Theorem], in file order.       *)
(** ========================================================================= *)

(* EngineTypes.v (0 theorems) *)

(* AlarmsetSpec.v (61 theorems) *)
Print Assumptions AlarmsetSpec.as_status_join_comm.
Print Assumptions AlarmsetSpec.as_status_join_assoc.
Print Assumptions AlarmsetSpec.as_status_join_idem.
Print Assumptions AlarmsetSpec.as_status_is_included_refl.
Print Assumptions AlarmsetSpec.as_status_is_included_trans.
Print Assumptions AlarmsetSpec.as_status_is_included_antisym.
Print Assumptions AlarmsetSpec.as_status_join_upper_l.
Print Assumptions AlarmsetSpec.as_status_join_upper_r.
Print Assumptions AlarmsetSpec.as_status_join_least.
Print Assumptions AlarmsetSpec.as_status_narrow_comm.
Print Assumptions AlarmsetSpec.as_status_narrow_lower.
Print Assumptions AlarmsetSpec.as_status_narrow_greatest.
Print Assumptions AlarmsetSpec.status_holds_included.
Print Assumptions AlarmsetSpec.status_holds_join.
Print Assumptions AlarmsetSpec.status_holds_narrow.
Print Assumptions AlarmsetSpec.as_ext.
Print Assumptions AlarmsetSpec.as_none_wf.
Print Assumptions AlarmsetSpec.as_all_wf.
Print Assumptions AlarmsetSpec.as_none_find.
Print Assumptions AlarmsetSpec.as_all_find.
Print Assumptions AlarmsetSpec.as_singleton_wf.
Print Assumptions AlarmsetSpec.as_singleton_find.
Print Assumptions AlarmsetSpec.as_set_find.
Print Assumptions AlarmsetSpec.as_set_wf.
Print Assumptions AlarmsetSpec.as_union_wf.
Print Assumptions AlarmsetSpec.as_union_find.
Print Assumptions AlarmsetSpec.as_combine_wf.
Print Assumptions AlarmsetSpec.as_combine_find.
Print Assumptions AlarmsetSpec.as_inter_wf.
Print Assumptions AlarmsetSpec.as_inter_find.
Print Assumptions AlarmsetSpec.as_inter_defined.
Print Assumptions AlarmsetSpec.as_is_included_spec.
Print Assumptions AlarmsetSpec.as_is_empty_spec.
Print Assumptions AlarmsetSpec.as_only_true_find.
Print Assumptions AlarmsetSpec.as_only_true_complete.
Print Assumptions AlarmsetSpec.as_union_comm.
Print Assumptions AlarmsetSpec.as_union_assoc.
Print Assumptions AlarmsetSpec.as_union_idem.
Print Assumptions AlarmsetSpec.as_union_true_iff.
Print Assumptions AlarmsetSpec.as_is_included_refl.
Print Assumptions AlarmsetSpec.as_is_included_trans.
Print Assumptions AlarmsetSpec.as_is_included_antisym.
Print Assumptions AlarmsetSpec.as_union_upper_l.
Print Assumptions AlarmsetSpec.as_union_upper_r.
Print Assumptions AlarmsetSpec.as_union_least.
Print Assumptions AlarmsetSpec.as_inter_lower.
Print Assumptions AlarmsetSpec.as_inter_greatest.
Print Assumptions AlarmsetSpec.as_inter_comm.
Print Assumptions AlarmsetSpec.as_all_greatest.
Print Assumptions AlarmsetSpec.as_none_least.
Print Assumptions AlarmsetSpec.as_none_minimal.
Print Assumptions AlarmsetSpec.as_all_holds.
Print Assumptions AlarmsetSpec.as_none_holds.
Print Assumptions AlarmsetSpec.as_singleton_holds.
Print Assumptions AlarmsetSpec.as_set_holds.
Print Assumptions AlarmsetSpec.as_is_included_sound.
Print Assumptions AlarmsetSpec.as_union_sound.
Print Assumptions AlarmsetSpec.as_inter_sound.
Print Assumptions AlarmsetSpec.as_combine_sound.
Print Assumptions AlarmsetSpec.as_only_true_sound.
Print Assumptions AlarmsetSpec.as_holds_true.

(* EvalExprs.v (14 theorems) *)
Print Assumptions EvalExprs.engine_ev_expr_sound.
Print Assumptions EvalExprs.engine_ev_expr_defined.
Print Assumptions EvalExprs.engine_ev_lvalue_sound.
Print Assumptions EvalExprs.engine_ev_cast_sound.
Print Assumptions EvalExprs.engine_ev_reduce_sound.
Print Assumptions EvalExprs.engine_eval_ops_sound.
Print Assumptions EvalExprs.ev_progress_div_int.
Print Assumptions EvalExprs.ev_progress_div_long.
Print Assumptions EvalExprs.ev_progress_shift_int.
Print Assumptions EvalExprs.ev_progress_shift_long.
Print Assumptions EvalExprs.ev_progress_overflow_int.
Print Assumptions EvalExprs.ev_progress_overflow_long.
Print Assumptions EvalExprs.ev_progress_load.
Print Assumptions EvalExprs.ev_progress_read_int32.

(* TransferStmt.v (21 theorems) *)
Print Assumptions TransferStmt.fixpoint_loop_post.
Print Assumptions TransferStmt.fixpoint_loop_wf.
Print Assumptions TransferStmt.fixpoint_loop_init.
Print Assumptions TransferStmt.fixpoint_loop_step.
Print Assumptions TransferStmt.fixpoint_loop_iter_sound.
Print Assumptions TransferStmt.st_join_sound.
Print Assumptions TransferStmt.st_widen_sound.
Print Assumptions TransferStmt.st_narrow_sound_both.
Print Assumptions TransferStmt.st_is_included_gamma.
Print Assumptions TransferStmt.st_lattice_wf.
Print Assumptions TransferStmt.out_join_sound.
Print Assumptions TransferStmt.out_top_gamma.
Print Assumptions TransferStmt.transfer_stmt_wf.
Print Assumptions TransferStmt.transfer_stmt_exec_sound.
Print Assumptions TransferStmt.analyze_stmt_sound.
Print Assumptions TransferStmt.analyze_stmt_wf.
Print Assumptions TransferStmt.transfer_Sset_sound.
Print Assumptions TransferStmt.transfer_Sassign_sound.
Print Assumptions TransferStmt.transfer_Sifthenelse_branch_sound.
Print Assumptions TransferStmt.transfer_Ssequence_sound.
Print Assumptions TransferStmt.transfer_Sloop_unfold.

(* EngineApi.v (31 theorems) *)
Print Assumptions EngineApi.api_actx_wf.
Print Assumptions EngineApi.api_sanitize_wf.
Print Assumptions EngineApi.api_sanitize_sound.
Print Assumptions EngineApi.api_init_state_wf.
Print Assumptions EngineApi.mini_stmt_sugar.
Print Assumptions EngineApi.api_transfer_stmt_wf.
Print Assumptions EngineApi.api_transfer_stmt_sound.
Print Assumptions EngineApi.api_analyze_wf.
Print Assumptions EngineApi.api_analyze_sound.
Print Assumptions EngineApi.api_transfer_set_sound.
Print Assumptions EngineApi.api_transfer_assign_sound.
Print Assumptions EngineApi.api_fixpoint_loop_wf.
Print Assumptions EngineApi.api_fixpoint_loop_init.
Print Assumptions EngineApi.api_fixpoint_loop_step.
Print Assumptions EngineApi.api_fixpoint_loop_iter_sound.
Print Assumptions EngineApi.api_st_join_sound.
Print Assumptions EngineApi.api_st_widen_sound.
Print Assumptions EngineApi.api_st_narrow_sound.
Print Assumptions EngineApi.api_st_is_included_sound.
Print Assumptions EngineApi.api_st_lattice_wf.
Print Assumptions EngineApi.api_out_join_sound.
Print Assumptions EngineApi.api_out_top_sound.
Print Assumptions EngineApi.api_eval_expr_sound.
Print Assumptions EngineApi.api_eval_expr_defined.
Print Assumptions EngineApi.api_eval_lvalue_sound.
Print Assumptions EngineApi.api_eval_cast_sound.
Print Assumptions EngineApi.api_reduce_by_cond_sound.
Print Assumptions EngineApi.api_as_union_sound.
Print Assumptions EngineApi.api_as_is_included_sound.
Print Assumptions EngineApi.api_as_union_find.
Print Assumptions EngineApi.api_obs_cval_int_sound.

(* ClightBridge.v (32 theorems) *)
Print Assumptions ClightBridge.eval_expr_clight_sound.
Print Assumptions ClightBridge.eval_expr_clight_defined.
Print Assumptions ClightBridge.eval_expr_clight_sound_defined.
Print Assumptions ClightBridge.eval_lvalue_clight_sound.
Print Assumptions ClightBridge.sem_cast_clight_sound.
Print Assumptions ClightBridge.bool_val_clight_reduce_sound.
Print Assumptions ClightBridge.eval_expr_clight_no_alarm_progress_div.
Print Assumptions ClightBridge.eval_expr_clight_no_alarm_progress_shift.
Print Assumptions ClightBridge.eval_expr_clight_no_alarm_progress_read_int32.
Print Assumptions ClightBridge.exec_stmt_clight_sound.
Print Assumptions ClightBridge.exec_stmt_clight_transfer_sound.
Print Assumptions ClightBridge.exec_stmt_clight_normal_sound.
Print Assumptions ClightBridge.exec_stmt_clight_break_sound.
Print Assumptions ClightBridge.exec_stmt_clight_continue_sound.
Print Assumptions ClightBridge.exec_stmt_clight_return_sound.
Print Assumptions ClightBridge.exec_stmt_clight_bottom_unreachable.
Print Assumptions ClightBridge.sloop_iterations_clight_sound.
Print Assumptions ClightBridge.ts_as_join_union.
Print Assumptions ClightBridge.ts_as_join_union_find.
Print Assumptions ClightBridge.transfer_stmt_only_true_alarm_free.
Print Assumptions ClightBridge.alarm_free_Sset_defined.
Print Assumptions ClightBridge.alarm_free_Sassign_defined.
Print Assumptions ClightBridge.exec_assign_clight_no_alarm_progress.
Print Assumptions ClightBridge.exec_assign_clight_only_true_progress.
Print Assumptions ClightBridge.alarm_free_supported.
Print Assumptions ClightBridge.analyze_stmt_zero_alarm_safe.
Print Assumptions ClightBridge.analyze_stmt_zero_alarm_safe_none.
Print Assumptions ClightBridge.api_init_state_gamma.
Print Assumptions ClightBridge.api_init_mem_fresh_gamma.
Print Assumptions ClightBridge.api_init_state_gamma_fresh.
Print Assumptions ClightBridge.api_init_mem_store_gamma.
Print Assumptions ClightBridge.gamma_state_inhabited_example.

(* NegativeWitnesses.v (12 theorems) *)
Print Assumptions NegativeWitnesses.buggy_alarmset_combine_noncanonical_witness.
Print Assumptions NegativeWitnesses.refute_buggy_alarmset_combine_noncanonical_is_empty.
Print Assumptions NegativeWitnesses.refute_buggy_alarmset_combine_noncanonical_equal.
Print Assumptions NegativeWitnesses.refute_buggy_alarmset_combine_noncanonical.
Print Assumptions NegativeWitnesses.fixed_alarmset_combine_noncanonical_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_alarmset_combine_noncanonical_witness.
Print Assumptions NegativeWitnesses.precond_alarmset_combine_inconsistent_total.
Print Assumptions NegativeWitnesses.buggy_stale_status_after_tuning_revert_witness.
Print Assumptions NegativeWitnesses.refute_buggy_stale_status_after_tuning_revert.
Print Assumptions NegativeWitnesses.buggy_stale_status_without_revert_is_fresh.
Print Assumptions NegativeWitnesses.fixed_stale_status_after_tuning_revert_satisfies_spec.
Print Assumptions NegativeWitnesses.fixed_stale_status_after_tuning_revert_witness.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
(** (the block of cvalue-verified/rocq/Extract.v, then the engine additions)  *)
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
Extract Inlined Constant Z.of_nat =>
  "(let rec of_int n = if n <= 0 then Zarith_shim.z_zero else if n = 1 then Zarith_shim.z_one else if n land 1 = 0 then Zarith_shim.z_2p (of_int (n lsr 1)) else Zarith_shim.z_2p1 (of_int (n lsr 1)) in of_int)".
Extract Inlined Constant Z.to_nat =>
  "(fun z -> if Zarith_shim.z_leb z Zarith_shim.z_zero then 0 else let rec to_int p = Zarith_shim.z_pos_case (fun q -> (to_int q lsl 1) lor 1) (fun q -> to_int q lsl 1) (fun () -> 1) p in to_int z)".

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
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".

(* IEEE-754 float type, rounding modes, and audited Float_shim primitives *)
Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun _ _ _ -> Float_shim.f_nan)" ]
  "(fun _ _ _ _ _ -> Float_shim.f_nan)".

Extract Inductive BinarySingleNaN.mode => "Float_shim.rmode"
  [ "Float_shim.NE"
    "Float_shim.ZR"
    "Float_shim.DN"
    "Float_shim.UP"
    "Float_shim.NA" ].

Extract Inductive FvalFloat.int_round_mode => "int"
  [ "0" "1" "2" "3" ]
  "(fun fFl fCe fTr fRd m -> if m = 0 then fFl () else if m = 1 then fCe () else if m = 2 then fTr () else fRd ())".

Extract Inlined Constant FvalFloat.flt_zero => "(fun _ _ -> Float_shim.f_zero)".
Extract Inlined Constant FvalFloat.flt_inf => "(fun _ _ -> Float_shim.f_inf)".
Extract Inlined Constant FvalFloat.flt_nan => "(fun _ _ -> Float_shim.f_nan)".
Extract Inlined Constant FvalFloat.flt_max_fin => "Float_shim.f_max_fin".
Extract Inlined Constant FvalFloat.flt_min_sub => "Float_shim.f_min_sub".
Extract Inlined Constant FvalFloat.flt_is_nan => "(fun _ _ -> Float_shim.f_is_nan)".
Extract Inlined Constant FvalFloat.flt_is_inf => "(fun _ _ -> Float_shim.f_is_inf)".
Extract Inlined Constant FvalFloat.flt_is_finite => "(fun _ _ -> Float_shim.f_is_finite)".
Extract Inlined Constant FvalFloat.flt_sign => "(fun _ _ -> Float_shim.f_sign)".
Extract Inlined Constant FvalFloat.flt_total_compare => "(fun _ _ -> Float_shim.f_total_compare)".
Extract Inlined Constant FvalFloat.flt_ieee_compare => "(fun _ _ -> Float_shim.f_ieee_compare)".
Extract Inlined Constant FvalFloat.flt_neg => "(fun _ _ -> Float_shim.f_neg)".
Extract Inlined Constant FvalFloat.flt_abs => "(fun _ _ -> Float_shim.f_abs)".
Extract Inlined Constant FvalFloat.flt_next => "Float_shim.f_next".
Extract Inlined Constant FvalFloat.flt_prev => "Float_shim.f_prev".
Extract Inlined Constant FvalFloat.flt_add => "Float_shim.f_add".
Extract Inlined Constant FvalFloat.flt_sub => "Float_shim.f_sub".
Extract Inlined Constant FvalFloat.flt_mul => "Float_shim.f_mul".
Extract Inlined Constant FvalFloat.flt_div => "Float_shim.f_div".
Extract Inlined Constant FvalFloat.flt_sqrt => "Float_shim.f_sqrt".
Extract Inlined Constant FvalFloat.flt_round_integral =>
  "(fun _ _ rm x -> if rm = 0 then Float_shim.f_floor x else if rm = 1 then Float_shim.f_ceil x else if rm = 2 then Float_shim.f_trunc x else Float_shim.f_round x)".
Extract Inlined Constant FvalFloat.flt_floor => "(fun _ _ -> Float_shim.f_floor)".
Extract Inlined Constant FvalFloat.flt_ceil => "(fun _ _ -> Float_shim.f_ceil)".
Extract Inlined Constant FvalFloat.flt_trunc => "(fun _ _ -> Float_shim.f_trunc)".
Extract Inlined Constant FvalFloat.flt_round => "(fun _ _ -> Float_shim.f_round)".
Extract Inlined Constant FvalFloat.flt_conv => "Float_shim.f_conv".
Extract Inlined Constant FvalFloat.flt_of_Z => "Float_shim.f_of_Z".
Extract Inlined Constant FvalFloat.flt_trunc_to_Z => "(fun _ _ -> Float_shim.f_trunc_to_Z)".

(* Inline overflow-free IEEE-754 bit-level conversions & floor/ceil-to-Z
   without modifying zarith_shim.ml or float_shim.ml. *)
Extract Inlined Constant IvalUnified.flt32_to_bits =>
  "(fun f -> let b = Int32.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int32.logand (Int32.shift_right_logical b i) 1l in go (i - 1) (if bit = 0l then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 31 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt32_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 32 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int32.shift_left 1l i else 0l in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int32.logor acc bit) in Int32.float_of_bits (go 0 b 0l))".
Extract Inlined Constant IvalUnified.flt64_to_bits =>
  "(fun f -> let b = Int64.bits_of_float f in let rec go i acc = if i < 0 then acc else let bit = Int64.logand (Int64.shift_right_logical b i) 1L in go (i - 1) (if bit = 0L then Zarith_shim.z_double acc else Zarith_shim.z_succ_double acc) in go 63 Zarith_shim.z_zero)".
Extract Inlined Constant IvalUnified.flt64_of_bits =>
  "(fun b -> let rec go i cur acc = if i = 64 then acc else let bit = if Zarith_shim.z_eqb (Zarith_shim.z_land cur Zarith_shim.z_one) Zarith_shim.z_one then Int64.shift_left 1L i else 0L in go (i + 1) (Zarith_shim.z_shiftr cur Zarith_shim.z_one) (Int64.logor acc bit) in Int64.float_of_bits (go 0 b 0L))".
Extract Inlined Constant IvalUnified.flt_floor_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_floor x))".
Extract Inlined Constant IvalUnified.flt_ceil_to_Z =>
  "(fun _ _ x -> Float_shim.f_trunc_to_Z (Float_shim.f_ceil x))".

(* Engine additions.  The extraction closure now contains CompCert code
   ([Integers], [Floats], [Maps], [Ctypes], [Cop], [Clight]), so the
   realizations below, which the sibling domains could leave as pruning
   stubs, are given their exact meaning here. *)
Extract Inlined Constant Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> if Zarith_shim.z_eqb a Zarith_shim.z_one then a else Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.iter =>
  "(let rec pos_iter f x n = Zarith_shim.z_pos_case (fun q -> f (pos_iter f (pos_iter f x q) q)) (fun q -> pos_iter f (pos_iter f x q) q) (fun () -> f x) n in pos_iter)".
Extract Inlined Constant BinPos.Pos.size =>
  "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".

(* [Binary.B2BSN] converts a CompCert floating-point constant to the
   single-NaN float type realized by an OCaml [float], so the constructor
   of a finite float is reachable here: [B754_finite s m e] is the float
   [(-1)^s * m * 2^e], exact for every bounded mantissa and exponent (the
   mantissa is below [2^53] and the value is representable, so both the
   integer conversion and [ldexp] are exact).  The match function stays a
   stub: no extracted function matches on a float (checked after each
   extraction). *)
Extract Inductive BinarySingleNaN.binary_float => "float"
  [ "Float_shim.f_zero"
    "Float_shim.f_inf"
    "Float_shim.f_nan"
    "(fun (s, m, e) -> let x = Stdlib.ldexp (Q.to_float (Q.of_bigint m)) (Q.to_int (Q.of_bigint e)) in if s then Stdlib.Float.neg x else x)" ]
  "(fun _ _ _ _ _ -> Float_shim.f_nan)".

Extraction "engine_core_rocq.ml"
  (* mini-AST translators *)
  EngineApi.mini_type_to_clight
  EngineApi.mini_expr_to_clight
  EngineApi.mini_stmt_to_clight
  (* 65 api values *)
  EngineApi.api_menv
  EngineApi.api_actx
  EngineApi.api_sanitize
  EngineApi.api_cv_range
  EngineApi.api_init_temps
  EngineApi.api_init_mem
  EngineApi.api_init_state
  EngineApi.api_state_bottom
  EngineApi.api_state_top
  EngineApi.api_transfer_stmt
  EngineApi.api_analyze
  EngineApi.api_transfer_set
  EngineApi.api_transfer_assign
  EngineApi.api_transfer_if
  EngineApi.api_transfer_seq
  EngineApi.api_transfer_loop
  EngineApi.api_transfer_return
  EngineApi.api_fixpoint_loop
  EngineApi.api_st_join
  EngineApi.api_st_widen
  EngineApi.api_st_narrow
  EngineApi.api_st_is_included
  EngineApi.api_out_join
  EngineApi.api_out_bottom
  EngineApi.api_out_top
  EngineApi.api_eval_expr
  EngineApi.api_eval_lvalue
  EngineApi.api_eval_cast
  EngineApi.api_reduce_by_cond
  EngineApi.api_as_none
  EngineApi.api_as_all
  EngineApi.api_as_is_empty
  EngineApi.api_as_only_true
  EngineApi.api_as_singleton
  EngineApi.api_as_set
  EngineApi.api_as_union
  EngineApi.api_as_inter
  EngineApi.api_as_combine
  EngineApi.api_as_is_included
  EngineApi.api_as_status_join
  EngineApi.api_as_status_narrow
  EngineApi.api_as_status_narrow_total
  EngineApi.api_as_status_is_included
  EngineApi.api_as_find
  EngineApi.api_alarm_key
  EngineApi.api_out_normal
  EngineApi.api_out_break
  EngineApi.api_out_continue
  EngineApi.api_out_return
  EngineApi.api_out_alarms
  EngineApi.api_state_is_bottom
  EngineApi.api_state_temp
  EngineApi.api_state_alarms
  EngineApi.api_state_mem_find
  EngineApi.api_obs_cval
  EngineApi.api_obs_temp
  EngineApi.api_obs_cell
  EngineApi.api_alarm_list
  EngineApi.api_alarm_is_all_but
  EngineApi.api_alarm_key_site
  EngineApi.api_alarm_key_kind
  EngineApi.api_state_is_top
  EngineApi.api_mem_is_bottom
  EngineApi.api_mem_is_top
  EngineApi.api_exported_ops.
