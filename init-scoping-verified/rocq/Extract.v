From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import IvalUnified.
From InitScopingVerified Require InitScopingTypes GlobalInit LibEntryInit LocalsScoping
  InitScopingApi InitScopingCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Assumption audit: every top-level [Theorem] of every init-scoping file.   *)
(** Three classes: [Closed under the global context]; the 4 [Stdlib.Reals]    *)
(** axioms (theorems over CompCert floats / [Mem.load]); those plus CompCert  *)
(** [Events.external_functions_sem] and [Events.inline_assembly_sem]          *)
(** (theorems over [ClightBigstep]).                                          *)
(** ========================================================================= *)

(* InitScopingTypes.v (14 theorems) *)
Print Assumptions InitScopingTypes.cval_mentions_base_gamma_ptr.
Print Assumptions InitScopingTypes.cell_mark_escaping_wf.
Print Assumptions InitScopingTypes.cell_mark_escaping_mentions_mono.
Print Assumptions InitScopingTypes.cell_mark_escaping_preserves_non_escaping.
Print Assumptions InitScopingTypes.cell_mark_escaping_sets_esc.
Print Assumptions InitScopingTypes.cell_mentions_base_join.
Print Assumptions InitScopingTypes.empty_init_state_wf.
Print Assumptions InitScopingTypes.gamma_cell_join_l.
Print Assumptions InitScopingTypes.gamma_cell_join_r.
Print Assumptions InitScopingTypes.gamma_cell_top_byte.
Print Assumptions InitScopingTypes.gamma_cell_byte.
Print Assumptions InitScopingTypes.gamma_cell_zero.
Print Assumptions InitScopingTypes.gamma_cell_uninit.
Print Assumptions InitScopingTypes.gamma_cell_ptr.

(* GlobalInit.v (20 theorems) *)
Print Assumptions GlobalInit.encode_int_bytes_len.
Print Assumptions GlobalInit.encode_int_bytes_range.
Print Assumptions GlobalInit.encode_int_bytes_nth.
Print Assumptions GlobalInit.encode_int_bytes_be_eq_rev_le.
Print Assumptions GlobalInit.block_fill_cells_read.
Print Assumptions GlobalInit.write_bitfield_wf.
Print Assumptions GlobalInit.write_bitfield_zero_width.
Print Assumptions GlobalInit.apply_volatile_overlay_wf.
Print Assumptions GlobalInit.apply_c_init_wf.
Print Assumptions GlobalInit.init_global_block_wf.
Print Assumptions GlobalInit.init_global_wf.
Print Assumptions GlobalInit.init_globals_wf.
Print Assumptions GlobalInit.init_program_wf.
Print Assumptions GlobalInit.volatile_global_read_sound.
Print Assumptions GlobalInit.zero_global_sound.
Print Assumptions GlobalInit.int_global_byte_sound.
Print Assumptions GlobalInit.padding_bytes_preserved.
Print Assumptions GlobalInit.union_trailing_padding_sound.
Print Assumptions GlobalInit.ptr_global_sound.
Print Assumptions GlobalInit.union_volatile_nonfirst_member_sound.

(* LibEntryInit.v (16 theorems) *)
Print Assumptions LibEntryInit.lib_entry_fval32_wf.
Print Assumptions LibEntryInit.lib_entry_fval64_wf.
Print Assumptions LibEntryInit.lib_entry_float_cell_wf.
Print Assumptions LibEntryInit.lib_entry_fval64_all_sound.
Print Assumptions LibEntryInit.lib_entry_fval64_nonan_inf_sound.
Print Assumptions LibEntryInit.lib_entry_fval64_finite_sound.
Print Assumptions LibEntryInit.lib_entry_init_type_wf.
Print Assumptions LibEntryInit.lib_entry_init_global_wf.
Print Assumptions LibEntryInit.lib_entry_init_globals_wf.
Print Assumptions LibEntryInit.lib_entry_init_formal_wf.
Print Assumptions LibEntryInit.lib_entry_init_formals_wf.
Print Assumptions LibEntryInit.lib_entry_program_wf.
Print Assumptions LibEntryInit.lib_entry_union_const_member_sound.
Print Assumptions LibEntryInit.lib_entry_fc_mutable_strinit_sound.
Print Assumptions LibEntryInit.lib_entry_const_global_concrete.
Print Assumptions LibEntryInit.lib_entry_depth_zero_ptr_sound.

(* LocalsScoping.v (10 theorems) *)
Print Assumptions LocalsScoping.write_byte_strong_wf.
Print Assumptions LocalsScoping.write_byte_weak_wf.
Print Assumptions LocalsScoping.memset_bytes_wf.
Print Assumptions LocalsScoping.copy_bytes_wf.
Print Assumptions LocalsScoping.top_addresses_of_locals_sound.
Print Assumptions LocalsScoping.top_addresses_of_locals_preserves_live_ptr.
Print Assumptions LocalsScoping.leave_block_scope_wf.
Print Assumptions LocalsScoping.leave_call_frame_wf.
Print Assumptions LocalsScoping.memset_garbled_local_marks_escaping.
Print Assumptions LocalsScoping.finalize_recursive_call_reverts_clob_and_ptr.

(* InitScopingApi.v (4 theorems) *)
Print Assumptions InitScopingApi.api_init_program_wf.
Print Assumptions InitScopingApi.api_lib_entry_program_wf.
Print Assumptions InitScopingApi.api_float64_special_modes_sound.
Print Assumptions InitScopingApi.api_cell_is_top_byte_sound.

(* NegativeWitnesses.v (17 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_union_volatile_init.
Print Assumptions NegativeWitnesses.fixed_union_volatile_init.
Print Assumptions NegativeWitnesses.refute_buggy_lib_entry_union_const_overwrite.
Print Assumptions NegativeWitnesses.fixed_lib_entry_union_const_overwrite.
Print Assumptions NegativeWitnesses.refute_buggy_lib_entry_fc_mutable_strinit_crash.
Print Assumptions NegativeWitnesses.fixed_lib_entry_fc_mutable_strinit_crash.
Print Assumptions NegativeWitnesses.refute_buggy_cvalue_init_float_ignores_special_float.
Print Assumptions NegativeWitnesses.fixed_cvalue_init_float_ignores_special_float.
Print Assumptions NegativeWitnesses.refute_buggy_recursion_clob_base_rename.
Print Assumptions NegativeWitnesses.fixed_recursion_clob_base_rename.
Print Assumptions NegativeWitnesses.refute_buggy_memset_drops_clobbered_locals.
Print Assumptions NegativeWitnesses.fixed_memset_drops_clobbered_locals.
Print Assumptions NegativeWitnesses.trap_union_padding.
Print Assumptions NegativeWitnesses.trap_const_volatile_fold.
Print Assumptions NegativeWitnesses.trap_weak_write_clob_miss.
Print Assumptions NegativeWitnesses.trap_recursive_frame_aliasing.
Print Assumptions NegativeWitnesses.trap_be_le_byte_order.

(* InitScopingCompCertBridge.v (28 theorems) *)
Print Assumptions InitScopingCompCertBridge.compcert_encode_int_bytes_agree.
Print Assumptions InitScopingCompCertBridge.compcert_storebytes_int_endian_sound.
Print Assumptions InitScopingCompCertBridge.compcert_store_int_le_sound.
Print Assumptions InitScopingCompCertBridge.compcert_store_ptr_sound.
Print Assumptions InitScopingCompCertBridge.compcert_store_init_data_list_sound.
Print Assumptions InitScopingCompCertBridge.compcert_init_mem_global_sound.
Print Assumptions InitScopingCompCertBridge.compcert_init_mem_global_live_sound.
Print Assumptions InitScopingCompCertBridge.compcert_init_mem_volatile_global_sound.
Print Assumptions InitScopingCompCertBridge.compcert_init_global_step_sound.
Print Assumptions InitScopingCompCertBridge.compcert_init_mem_program_sound.
Print Assumptions InitScopingCompCertBridge.compcert_lib_entry_scalar_bytes_sound.
Print Assumptions InitScopingCompCertBridge.compcert_lib_entry_formal_store_sound.
Print Assumptions InitScopingCompCertBridge.compcert_lib_entry_ptr_depth_limit_sound.
Print Assumptions InitScopingCompCertBridge.compcert_lib_entry_const_global_sound.
Print Assumptions InitScopingCompCertBridge.clight_alloc_variables_alloc_seq.
Print Assumptions InitScopingCompCertBridge.compcert_alloc_locals_sound.
Print Assumptions InitScopingCompCertBridge.compcert_enter_block_scope_sound.
Print Assumptions InitScopingCompCertBridge.compcert_enter_call_frame_sound.
Print Assumptions InitScopingCompCertBridge.compcert_free_list_top_addresses_sound.
Print Assumptions InitScopingCompCertBridge.compcert_leave_block_scope_sound.
Print Assumptions InitScopingCompCertBridge.compcert_leave_call_frame_sound.
Print Assumptions InitScopingCompCertBridge.compcert_eval_funcall_internal_alloc_free.
Print Assumptions InitScopingCompCertBridge.compcert_goto_unwind_sound.
Print Assumptions InitScopingCompCertBridge.compcert_clob_sound_cover.
Print Assumptions InitScopingCompCertBridge.compcert_store_local_ptr_sound.
Print Assumptions InitScopingCompCertBridge.compcert_storebyte_weak_sound.
Print Assumptions InitScopingCompCertBridge.compcert_free_dangling_ptr_escaping.
Print Assumptions InitScopingCompCertBridge.compcert_free_live_ptr_preserved.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim + Float_shim extraction directives             *)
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
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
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
Extract Inlined Constant Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.gcdn => "(fun _ a b -> Zarith_shim.z_gcd a b)".
Extract Inlined Constant BinPos.Pos.size_nat => "(fun _ -> 0)".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant BinPos.Pos.sqrtrem_step => "(fun _ _ p -> p)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "Zarith_shim.z_sub".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 =>
  "(fun a -> if Zarith_shim.z_eqb a Zarith_shim.z_one then a else Zarith_shim.z_shiftr a Zarith_shim.z_one)".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem => "(fun a -> (a, a))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sqrtrem_step => "(fun _ _ p -> p)".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos =>
  "(fun x -> if Zarith_shim.z_leb x Zarith_shim.z_zero then Zarith_shim.z_one else x)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun x -> Zarith_shim.z_eqb (Zarith_shim.z_land x Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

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

Extraction "init_scoping_core_rocq.ml"
  InitScopingApi.api_default_cfg
  InitScopingApi.api_empty_state
  InitScopingApi.api_encode_int_bytes
  InitScopingApi.api_cell_byte
  InitScopingApi.api_cell_zero
  InitScopingApi.api_cell_uninit
  InitScopingApi.api_cell_top_byte
  InitScopingApi.api_cell_ptr
  InitScopingApi.api_cell_garbled
  InitScopingApi.api_bs_singleton
  InitScopingApi.api_bs_of_list
  InitScopingApi.api_init_global
  InitScopingApi.api_init_program
  InitScopingApi.api_lib_entry_global
  InitScopingApi.api_lib_entry_program
  InitScopingApi.api_lib_entry_float64
  InitScopingApi.api_lib_entry_float32
  InitScopingApi.api_float64_allows_nan
  InitScopingApi.api_float64_allows_inf
  InitScopingApi.api_enter_block
  InitScopingApi.api_leave_block
  InitScopingApi.api_unwind_blocks
  InitScopingApi.api_enter_call
  InitScopingApi.api_leave_call
  InitScopingApi.api_write_byte_strong
  InitScopingApi.api_write_byte_weak
  InitScopingApi.api_write_range_strong
  InitScopingApi.api_memset_bytes
  InitScopingApi.api_copy_bytes
  InitScopingApi.api_top_addresses_of_locals
  InitScopingApi.api_finalize_recursive_call
  InitScopingApi.api_read_byte
  InitScopingApi.api_read_raw
  InitScopingApi.api_is_bottom
  InitScopingApi.api_block_is_live
  InitScopingApi.api_block_is_readonly
  InitScopingApi.api_block_is_volatile
  InitScopingApi.api_is_clobbered
  InitScopingApi.api_cell_is_init
  InitScopingApi.api_cell_is_escaping
  InitScopingApi.api_cell_mentions_base
  InitScopingApi.api_cell_singleton_byte
  InitScopingApi.api_cell_is_top_byte
  InitScopingApi.init_scoping_exported_ops.
