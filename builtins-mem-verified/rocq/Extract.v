From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From BuiltinsMemVerified Require Import
  BuiltinsMemTypes BuiltinsMemory BuiltinsString BuiltinsMalloc BuiltinsMemApi.
From BuiltinsMemVerified Require BuiltinsCompCertBridge.
From BuiltinsMemVerified Require NegativeWitnesses.

(** ========================================================================= *)
(** Axiom audit: every top-level [Theorem] of every builtins-mem-verified     *)
(** file.  All of them MUST print "Closed under the global context", except   *)
(** any documented CompCert Mem.load/Mem.store corollary (4 Stdlib.Reals).    *)
(** ========================================================================= *)

(* BuiltinsMemTypes.v (0 theorems) *)

(* BuiltinsMemory.v (20 theorems) *)
Print Assumptions BuiltinsMemory.m_add_indeterminate_binding_multi_sound.
Print Assumptions BuiltinsMemory.builtin_memcpy_wf.
Print Assumptions BuiltinsMemory.builtin_memmove_wf.
Print Assumptions BuiltinsMemory.builtin_memcpy_sound.
Print Assumptions BuiltinsMemory.builtin_memmove_sound.
Print Assumptions BuiltinsMemory.builtin_memcpy_sound_zero.
Print Assumptions BuiltinsMemory.builtin_memcpy_over_zone_sound.
Print Assumptions BuiltinsMemory.builtin_memset_wf.
Print Assumptions BuiltinsMemory.builtin_memset_sound.
Print Assumptions BuiltinsMemory.builtin_memset_sound_zero.
Print Assumptions BuiltinsMemory.builtin_memset_sure_zone_nonweak.
Print Assumptions BuiltinsMemory.builtin_is_base_aligned_wf.
Print Assumptions BuiltinsMemory.builtin_is_base_aligned_sound.
Print Assumptions BuiltinsMemory.builtin_offset_wf.
Print Assumptions BuiltinsMemory.builtin_offset_sound.
Print Assumptions BuiltinsMemory.builtin_interval_split_wf.
Print Assumptions BuiltinsMemory.builtin_interval_split_sound.
Print Assumptions BuiltinsMemory.builtin_ungarble_wf.
Print Assumptions BuiltinsMemory.builtin_ungarble_sound_int.
Print Assumptions BuiltinsMemory.builtin_ungarble_precise.

(* BuiltinsString.v (35 theorems) *)
Print Assumptions BuiltinsString.read_exact_char_periodic_sound.
Print Assumptions BuiltinsString.search_offsm_sound.
Print Assumptions BuiltinsString.search_base_sound.
Print Assumptions BuiltinsString.return_pointer_preserves_abs_null.
Print Assumptions BuiltinsString.return_top_wf.
Print Assumptions BuiltinsString.return_top_sound_length.
Print Assumptions BuiltinsString.return_top_sound_null.
Print Assumptions BuiltinsString.return_top_sound_ptr.
Print Assumptions BuiltinsString.do_search_wf.
Print Assumptions BuiltinsString.do_search_sound.
Print Assumptions BuiltinsString.builtin_strlen_wf.
Print Assumptions BuiltinsString.builtin_strnlen_wf.
Print Assumptions BuiltinsString.builtin_memchr_wf.
Print Assumptions BuiltinsString.builtin_memchr_off_wf.
Print Assumptions BuiltinsString.builtin_rawmemchr_wf.
Print Assumptions BuiltinsString.builtin_strchr_wf.
Print Assumptions BuiltinsString.builtin_wcslen_wf.
Print Assumptions BuiltinsString.builtin_wcschr_wf.
Print Assumptions BuiltinsString.builtin_wmemchr_wf.
Print Assumptions BuiltinsString.builtin_wmemchr_off_wf.
Print Assumptions BuiltinsString.builtin_strlen_sound.
Print Assumptions BuiltinsString.builtin_strnlen_sound.
Print Assumptions BuiltinsString.builtin_memchr_sound.
Print Assumptions BuiltinsString.builtin_memchr_off_sound.
Print Assumptions BuiltinsString.builtin_rawmemchr_sound.
Print Assumptions BuiltinsString.builtin_strchr_sound.
Print Assumptions BuiltinsString.builtin_wcslen_sound.
Print Assumptions BuiltinsString.builtin_wcschr_sound.
Print Assumptions BuiltinsString.builtin_wmemchr_sound.
Print Assumptions BuiltinsString.builtin_wmemchr_off_sound.
Print Assumptions BuiltinsString.builtin_strchr_nul_sound.
Print Assumptions BuiltinsString.builtin_strnlen_limit_zero_sound.
Print Assumptions BuiltinsString.builtin_memchr_limit_zero_sound.
Print Assumptions BuiltinsString.builtin_wmemchr_limit_zero_sound.
Print Assumptions BuiltinsString.builtin_char_trunc_equiv.

(* BuiltinsMalloc.v (34 theorems) *)
Print Assumptions BuiltinsMalloc.choose_base_allocation_spec.
Print Assumptions BuiltinsMalloc.freeable_sound_true.
Print Assumptions BuiltinsMalloc.freeable_sound_false.
Print Assumptions BuiltinsMalloc.free_bases_wf.
Print Assumptions BuiltinsMalloc.free_bases_sound.
Print Assumptions BuiltinsMalloc.builtin_malloc_aux_wf.
Print Assumptions BuiltinsMalloc.builtin_malloc_wf.
Print Assumptions BuiltinsMalloc.builtin_vla_alloc_wf.
Print Assumptions BuiltinsMalloc.builtin_alloca_wf.
Print Assumptions BuiltinsMalloc.builtin_malloc_aux_sound.
Print Assumptions BuiltinsMalloc.builtin_malloc_sound.
Print Assumptions BuiltinsMalloc.builtin_vla_alloc_sound.
Print Assumptions BuiltinsMalloc.builtin_alloca_sound.
Print Assumptions BuiltinsMalloc.builtin_calloc_wf.
Print Assumptions BuiltinsMalloc.builtin_calloc_sound_ok.
Print Assumptions BuiltinsMalloc.builtin_calloc_sound_overflow.
Print Assumptions BuiltinsMalloc.builtin_free_wf.
Print Assumptions BuiltinsMalloc.builtin_free_sound_null.
Print Assumptions BuiltinsMalloc.builtin_free_sound_dyn.
Print Assumptions BuiltinsMalloc.builtin_vla_free_wf.
Print Assumptions BuiltinsMalloc.builtin_vla_free_sound.
Print Assumptions BuiltinsMalloc.builtin_free_automatic_bases_wf.
Print Assumptions BuiltinsMalloc.builtin_free_automatic_bases_sound.
Print Assumptions BuiltinsMalloc.builtin_realloc_wf.
Print Assumptions BuiltinsMalloc.builtin_realloc_sound_null.
Print Assumptions BuiltinsMalloc.builtin_realloc_sound_dyn.
Print Assumptions BuiltinsMalloc.builtin_realloc_sound_fail.
Print Assumptions BuiltinsMalloc.builtin_reallocarray_wf.
Print Assumptions BuiltinsMalloc.builtin_reallocarray_sound_ok_null.
Print Assumptions BuiltinsMalloc.builtin_reallocarray_sound_ok_dyn.
Print Assumptions BuiltinsMalloc.builtin_reallocarray_sound_overflow.
Print Assumptions BuiltinsMalloc.builtin_check_leak_wf.
Print Assumptions BuiltinsMalloc.builtin_check_leak_sound_state.
Print Assumptions BuiltinsMalloc.check_if_base_is_leaked_sound.

(* BuiltinsCompCertBridge.v (43 theorems) *)
Print Assumptions BuiltinsCompCertBridge.compcert_memcpy_bits_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_memmove_bits_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_memset_bytes_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_memset_int_arg_equiv.
Print Assumptions BuiltinsCompCertBridge.compcert_memset_big_endian_msb_unsound_witness.
Print Assumptions BuiltinsCompCertBridge.byte_repr_eq_iff_c_wrap_int.
Print Assumptions BuiltinsCompCertBridge.compcert_char_signed_unsigned_equiv.
Print Assumptions BuiltinsCompCertBridge.compcert_int_to_char_trunc_equiv.
Print Assumptions BuiltinsCompCertBridge.compcert_loadbytes_char_at.
Print Assumptions BuiltinsCompCertBridge.compcert_loadbytes_byte_scan_found.
Print Assumptions BuiltinsCompCertBridge.compcert_loadbytes_byte_scan_notfound_nul.
Print Assumptions BuiltinsCompCertBridge.compcert_loadbytes_byte_scan_notfound_limit.
Print Assumptions BuiltinsCompCertBridge.compcert_loadbytes_wchar_scan_found.
Print Assumptions BuiltinsCompCertBridge.compcert_loadbytes_wchar_scan_notfound.
Print Assumptions BuiltinsCompCertBridge.compcert_heap_alloc_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_heap_calloc_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_heap_free_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_dangling_pointer_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_heap_realloc_sim.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_malloc_aux_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_calloc_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_calloc_overflow_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_free_dyn_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_free_null_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_vla_free_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_realloc_dyn_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_realloc_null_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_memcpy_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_memmove_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_memset_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_strlen_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_strnlen_found_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_strnlen_limit_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_memchr_found_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_memchr_notfound_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_rawmemchr_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_strchr_found_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_strchr_notfound_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_wcslen_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_wcschr_found_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_wcschr_notfound_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_wmemchr_found_sound.
Print Assumptions BuiltinsCompCertBridge.compcert_builtin_wmemchr_notfound_sound.

(* BuiltinsMemApi.v (0 theorems) *)

(* NegativeWitnesses.v (16 theorems) *)
Print Assumptions NegativeWitnesses.refute_buggy_memset_imprecise_extra_oob_bottom.
Print Assumptions NegativeWitnesses.fixed_memset_imprecise_extra_oob_bottom_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_is_base_aligned_div_by_zero.
Print Assumptions NegativeWitnesses.fixed_is_base_aligned_div_by_zero_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_string_read_exact_char_truncate.
Print Assumptions NegativeWitnesses.fixed_string_read_exact_char_truncate_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_string_return_pointer_null_overwrite.
Print Assumptions NegativeWitnesses.fixed_string_return_pointer_null_overwrite_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_string_return_top_crash.
Print Assumptions NegativeWitnesses.fixed_string_return_top_crash_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_vla_free_strong_on_weak_base.
Print Assumptions NegativeWitnesses.fixed_vla_free_strong_on_weak_base_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_realloc_imprecise_loses_data.
Print Assumptions NegativeWitnesses.fixed_realloc_imprecise_loses_data_satisfies_spec.
Print Assumptions NegativeWitnesses.refute_buggy_calloc_reallocarray_off_by_one_max_bytes.
Print Assumptions NegativeWitnesses.fixed_calloc_reallocarray_off_by_one_max_bytes_satisfies_spec.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
(** (identical to model-verified/rocq/Extract.v)                              *)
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

(* Prune unreachable Stdlib Z/Pos/N internal helpers pulled in by Rocq's
   dependency collector before custom-constant inlining. *)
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
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.compare_cont => "(fun _ a b -> Zarith_shim.z_compare a b)".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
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

Extraction "builtins_mem_core_rocq.ml"
  BuiltinsMemApi.api_reduce_to_valid_loc
  BuiltinsMemApi.api_char_location
  BuiltinsMemApi.api_compute_memcpy
  BuiltinsMemApi.api_builtin_memcpy
  BuiltinsMemApi.api_builtin_memmove
  BuiltinsMemApi.api_memset_byte_val
  BuiltinsMemApi.api_compute_memset
  BuiltinsMemApi.api_builtin_memset
  BuiltinsMemApi.api_builtin_is_base_aligned
  BuiltinsMemApi.api_builtin_offset
  BuiltinsMemApi.api_builtin_interval_split
  BuiltinsMemApi.api_builtin_ungarble
  BuiltinsMemApi.api_read_exact_char
  BuiltinsMemApi.api_check_limit
  BuiltinsMemApi.api_return_length
  BuiltinsMemApi.api_return_pointer
  BuiltinsMemApi.api_return_top
  BuiltinsMemApi.api_reduce_by_validity
  BuiltinsMemApi.api_do_search
  BuiltinsMemApi.api_builtin_strlen
  BuiltinsMemApi.api_builtin_strnlen
  BuiltinsMemApi.api_builtin_memchr
  BuiltinsMemApi.api_builtin_memchr_off
  BuiltinsMemApi.api_builtin_rawmemchr
  BuiltinsMemApi.api_builtin_strchr
  BuiltinsMemApi.api_builtin_wcslen
  BuiltinsMemApi.api_builtin_wcschr
  BuiltinsMemApi.api_builtin_wmemchr
  BuiltinsMemApi.api_builtin_wmemchr_off
  BuiltinsMemApi.api_heap_model_env
  BuiltinsMemApi.api_extract_size
  BuiltinsMemApi.api_zero_to_max_bytes
  BuiltinsMemApi.api_alloc_size_ok
  BuiltinsMemApi.api_make_escaping_model
  BuiltinsMemApi.api_freeable
  BuiltinsMemApi.api_resolve_bases_to_free
  BuiltinsMemApi.api_free_bases
  BuiltinsMemApi.api_builtin_malloc
  BuiltinsMemApi.api_builtin_vla_alloc
  BuiltinsMemApi.api_builtin_alloca
  BuiltinsMemApi.api_builtin_calloc
  BuiltinsMemApi.api_builtin_free
  BuiltinsMemApi.api_builtin_vla_free
  BuiltinsMemApi.api_builtin_free_automatic_bases
  BuiltinsMemApi.api_builtin_realloc
  BuiltinsMemApi.api_builtin_reallocarray
  BuiltinsMemApi.api_check_if_base_is_leaked
  BuiltinsMemApi.api_builtin_check_leak
  BuiltinsMemApi.api_exported_ops.
