From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import IvalUnified.
From EngineVerified Require EngineApi.
From RichEngineVerified Require RichMemTypes RichOffsetmap RichModel OctProduct RichEval
  RichTransfer RichEngineApi RichClightBridge NegativeWitnesses.

(** ========================================================================= *)
(** Assumption audit: every top-level [Theorem] of every rich-engine file.    *)
(** Three classes: [Closed under the global context]; the 4 [Stdlib.Reals]    *)
(** axioms (theorems over [Clight.eval_expr] / CompCert floats / [Mem.load]); *)
(** those plus CompCert's own [Events.external_functions_sem] and            *)
(** [Events.inline_assembly_sem] (theorems over [ClightBigstep.exec_stmt]).   *)
(** This list is generated: one directive per [Theorem], in file order.       *)
(** ========================================================================= *)

(* RichMemTypes.v (6 theorems) *)
Print Assumptions RichMemTypes.encode_pointer_fragments.
Print Assumptions RichMemTypes.encode_float64_bytes.
Print Assumptions RichMemTypes.encode_float32_bytes.
Print Assumptions RichMemTypes.store_pointer_loadbytes_fragments.
Print Assumptions RichMemTypes.store_pointer_load_same.
Print Assumptions RichMemTypes.store_pointer_load_pointer.

(* RichOffsetmap.v (19 theorems) *)
Print Assumptions RichOffsetmap.rom_find_wf.
Print Assumptions RichOffsetmap.rom_find_sound.
Print Assumptions RichOffsetmap.rom_update_strong_wf.
Print Assumptions RichOffsetmap.rom_update_strong_sound.
Print Assumptions RichOffsetmap.rom_update_weak_wf.
Print Assumptions RichOffsetmap.rom_update_weak_sound.
Print Assumptions RichOffsetmap.rom_join_wf.
Print Assumptions RichOffsetmap.rom_widen_wf.
Print Assumptions RichOffsetmap.rom_join_sound_l.
Print Assumptions RichOffsetmap.rom_join_sound_r.
Print Assumptions RichOffsetmap.rom_widen_sound_l.
Print Assumptions RichOffsetmap.rom_widen_sound_r.
Print Assumptions RichOffsetmap.rom_incl_sound.
Print Assumptions RichOffsetmap.rom_narrow_wf.
Print Assumptions RichOffsetmap.rom_narrow_sound.
Print Assumptions RichOffsetmap.rom_mark_esc_wf.
Print Assumptions RichOffsetmap.rom_mark_esc_sound.
Print Assumptions RichOffsetmap.rom_copy_slice_wf.
Print Assumptions RichOffsetmap.rom_copy_slice_sound.

(* RichModel.v (24 theorems) *)
Print Assumptions RichModel.rm_havoc_wf.
Print Assumptions RichModel.rm_havoc_sound.
Print Assumptions RichModel.rm_load_wf.
Print Assumptions RichModel.rm_load_sound.
Print Assumptions RichModel.rm_store_wf.
Print Assumptions RichModel.rm_store_sound.
Print Assumptions RichModel.rm_kill_wf.
Print Assumptions RichModel.rm_kill_sound.
Print Assumptions RichModel.rm_copy_slice_wf.
Print Assumptions RichModel.rm_copy_slice_sound.
Print Assumptions RichModel.rm_access_ok_sound.
Print Assumptions RichModel.rm_alloc_wf.
Print Assumptions RichModel.rm_alloc_sound.
Print Assumptions RichModel.rm_free_wf.
Print Assumptions RichModel.rm_free_sound.
Print Assumptions RichModel.rm_join_wf.
Print Assumptions RichModel.rm_widen_wf.
Print Assumptions RichModel.rm_join_sound_l.
Print Assumptions RichModel.rm_join_sound_r.
Print Assumptions RichModel.rm_widen_sound_l.
Print Assumptions RichModel.rm_widen_sound_r.
Print Assumptions RichModel.rm_narrow_wf.
Print Assumptions RichModel.rm_narrow_sound.
Print Assumptions RichModel.rm_incl_sound.

(* OctProduct.v (16 theorems) *)
Print Assumptions OctProduct.op_assign_wf.
Print Assumptions OctProduct.op_assign_sound.
Print Assumptions OctProduct.op_guard_sound.
Print Assumptions OctProduct.op_push_wf.
Print Assumptions OctProduct.op_push_sound.
Print Assumptions OctProduct.op_pull_wf.
Print Assumptions OctProduct.op_pull_sound.
Print Assumptions OctProduct.op_eval_add_wf.
Print Assumptions OctProduct.op_eval_sub_wf.
Print Assumptions OctProduct.op_eval_add_sound.
Print Assumptions OctProduct.op_eval_sub_sound.
Print Assumptions OctProduct.op_narrow_wf.
Print Assumptions OctProduct.op_join_sound.
Print Assumptions OctProduct.op_widen_sound.
Print Assumptions OctProduct.op_narrow_sound.
Print Assumptions OctProduct.op_incl_sound.

(* RichEval.v (4 theorems) *)
Print Assumptions RichEval.rev_expr_wf.
Print Assumptions RichEval.rev_lval_wf.
Print Assumptions RichEval.rev_expr_sound.
Print Assumptions RichEval.rev_lval_sound.

(* RichTransfer.v (7 theorems) *)
Print Assumptions RichTransfer.rstate_narrow_wf.
Print Assumptions RichTransfer.rstate_narrow_sound.
Print Assumptions RichTransfer.rt_stmt_ok.
Print Assumptions RichTransfer.rt_fun_body_wf.
Print Assumptions RichTransfer.rt_fun_body_sound.
Print Assumptions RichTransfer.rt_fun_wf.
Print Assumptions RichTransfer.rt_fun_sound.

(* RichEngineApi.v (6 theorems) *)
Print Assumptions RichEngineApi.rich_funcs_ok.
Print Assumptions RichEngineApi.rich_cfg_ok.
Print Assumptions RichEngineApi.rich_program_exists.
Print Assumptions RichEngineApi.rich_analyze_wf.
Print Assumptions RichEngineApi.rcallee_declared.
Print Assumptions RichEngineApi.rich_ret_obs_int_sound.

(* RichClightBridge.v (15 theorems) *)
Print Assumptions RichClightBridge.rich_eval_expr_sound.
Print Assumptions RichClightBridge.rich_eval_expr_defined.
Print Assumptions RichClightBridge.rich_eval_lvalue_sound.
Print Assumptions RichClightBridge.rich_eval_expr_no_alarm_progress_div.
Print Assumptions RichClightBridge.rich_eval_expr_no_alarm_progress_shift.
Print Assumptions RichClightBridge.rich_eval_expr_no_alarm_progress_load.
Print Assumptions RichClightBridge.rich_exec_assign_no_alarm_progress.
Print Assumptions RichClightBridge.rich_exec_assign_only_true_progress.
Print Assumptions RichClightBridge.rich_exec_stmt_sound.
Print Assumptions RichClightBridge.rich_exec_stmt_wf.
Print Assumptions RichClightBridge.rich_eval_funcall_sound.
Print Assumptions RichClightBridge.rich_args_ok.
Print Assumptions RichClightBridge.rich_analyze_sound.
Print Assumptions RichClightBridge.rich_main_sound.
Print Assumptions RichClightBridge.rich_main_obs_sound.

(* NegativeWitnesses.v (7 theorems) *)
Print Assumptions NegativeWitnesses.trap_psub_distinct_blocks.
Print Assumptions NegativeWitnesses.trap_ptr_eq_dangling.
Print Assumptions NegativeWitnesses.trap_ptr_lt_distinct_blocks.
Print Assumptions NegativeWitnesses.trap_switch_fallthrough.
Print Assumptions NegativeWitnesses.trap_undef_temp.
Print Assumptions NegativeWitnesses.trap_freed_frame_load.
Print Assumptions NegativeWitnesses.trap_signed_wrap.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
(** (the block of engine-verified/rocq/Extract.v, then the octagon additions) *)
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

(* Octagon additions (the realizations of octagons-verified/rocq/Extract.v
   that the engine block does not already give). *)
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

Extraction "rich_engine_core_rocq.ml"
  (* AST translators *)
  RichEngineApi.rtype_to_clight
  RichEngineApi.rexpr_to_clight
  RichEngineApi.rstmt_to_clight
  RichEngineApi.rich_funcs
  RichEngineApi.rich_cenv
  (* 12 api values *)
  RichEngineApi.rich_analyze
  RichEngineApi.rich_main
  RichEngineApi.rich_ret_obs
  RichEngineApi.rich_ret_signed
  RichEngineApi.rich_ret_defined
  RichEngineApi.rich_no_return
  RichEngineApi.rich_mem_top
  RichEngineApi.rich_alarms
  RichEngineApi.rich_alarms_all_but
  RichEngineApi.rich_alarm_key_site
  RichEngineApi.rich_alarm_key_kind
  RichEngineApi.rich_alarm_kinds
  RichEngineApi.rich_exported_ops.
