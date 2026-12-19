(** Extraction for the differential harness (diff/): the 31 Frama-C-facing
    values of Extract.v together with the 124 remaining operations (115
    verified + 37 _upstream + 3 helper roots = 155 total), in one module so
    that they share their types. Frama-C links wp_qed_core_rocq.ml only. The
    directives below are identical to Extract.v (verify.sh gate 4 checks that
    both files state the same directives and that every definition of
    wp_qed_core_rocq.{ml,mli} appears verbatim in wp_qed_diff_rocq.{ml,mli}).
    This file states no theorem and audits no assumption: the axiom audit is in
    Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From WpQedVerified Require
  QedCore WpArith WpBitwise WpFloat WpMemory WpQedApi
  WpQedCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives (semantically faithful)  *)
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
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.div => "Zarith_shim.z_fdiv".
Extract Inlined Constant Z.modulo => "Zarith_shim.z_fmod".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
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
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.shiftl => "Zarith_shim.z_shiftl".
Extract Inlined Constant Corelib.BinNums.IntDef.Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Init.Nat.add => "(+)".

(* WP_QED_DIFF: 3 helper roots + 152 WpQedApi ops (115 verified + 37 _upstream) = 155 roots. *)
Extraction "wp_qed_diff_rocq.ml"
  (* Frama-C-facing helper roots (3) *)
  WpBitwise.sign_gt_zero
  WpBitwise.sign_lt_zero
  WpMemory.ptr_modulus
  (* QedCore: 23 ops *)
  WpQedApi.api_qed_not
  WpQedApi.api_qed_and
  WpQedApi.api_qed_or
  WpQedApi.api_qed_imply
  WpQedApi.api_qed_if
  WpQedApi.api_qed_consequence
  WpQedApi.api_qed_consequence_upstream
  WpQedApi.api_qed_add
  WpQedApi.api_qed_sub
  WpQedApi.api_qed_mul
  WpQedApi.api_qed_times
  WpQedApi.api_qed_div
  WpQedApi.api_qed_mod
  WpQedApi.api_qed_gcd_cong_eq
  WpQedApi.api_qed_gcd_cong_lt
  WpQedApi.api_qed_ratio_max_le
  WpQedApi.api_qed_ratio_min_le
  WpQedApi.api_qed_aget
  WpQedApi.api_qed_aset
  WpQedApi.api_qed_eq_acst_aset
  WpQedApi.api_qed_eq_acst_aset_upstream
  WpQedApi.api_qed_subst_arr
  WpQedApi.api_qed_subst_arr_upstream
  (* WpArith: 18 ops *)
  WpQedApi.api_cint_min
  WpQedApi.api_cint_max
  WpQedApi.api_is_cint
  WpQedApi.api_to_cint
  WpQedApi.api_simplify_range_comp
  WpQedApi.api_simplify_f_to_bounds
  WpQedApi.api_simplify_leq_lo
  WpQedApi.api_simplify_leq_hi
  WpQedApi.api_simplify_is_cint_bounds
  WpQedApi.api_cint_downcast
  WpQedApi.api_cint_downcast_upstream
  WpQedApi.api_cint_overflow
  WpQedApi.api_cint_cdiv
  WpQedApi.api_cint_cmod
  WpQedApi.api_cmath_iabs
  WpQedApi.api_cmath_pow_simp
  WpQedApi.api_cmath_pow_simp_upstream
  WpQedApi.api_cmath_pow_simp_q
  (* WpBitwise: 38 ops *)
  WpQedApi.api_z_lnot
  WpQedApi.api_z_land
  WpQedApi.api_z_lor
  WpQedApi.api_z_lxor
  WpQedApi.api_to_uint
  WpQedApi.api_is_uint
  WpQedApi.api_smp_cmp_with_lsl
  WpQedApi.api_smp_cmp_with_lsl_upstream
  WpQedApi.api_smp_bitk_lsr
  WpQedApi.api_smp_bitk_lsr_upstream
  WpQedApi.api_smp_bitk_lsl
  WpQedApi.api_smp_bitk_lsl_upstream
  WpQedApi.api_smp_bitk_power2
  WpQedApi.api_smp_bitk_power2_upstream
  WpQedApi.api_smp_eq_with_lsl_cst
  WpQedApi.api_smp_eq_with_lsl_cst_upstream
  WpQedApi.api_smp_shift_lsl
  WpQedApi.api_smp_shift_lsr
  WpQedApi.api_smp_shift_lsl_upstream
  WpQedApi.api_smp_eq_with_land_mask
  WpQedApi.api_smp_leq_with_land
  WpQedApi.api_smp_leq_with_lsr_lo
  WpQedApi.api_smp_leq_with_lsr_hi
  WpQedApi.api_smp_eq_with_lsr
  WpQedApi.api_to_uint_land
  WpQedApi.api_to_uint_lor
  WpQedApi.api_to_uint_lnot
  WpQedApi.api_is_uint_lor
  WpQedApi.api_tac_bitrange_land_leq
  WpQedApi.api_tac_bitrange_land_leq_upstream
  WpQedApi.api_mask_lnot
  WpQedApi.api_mask_land
  WpQedApi.api_mask_lor
  WpQedApi.api_mask_lxor
  WpQedApi.api_mask_to_uint
  WpQedApi.api_mask_bittest
  WpQedApi.api_smp_cmp_with_lsl_dispatch
  WpQedApi.api_smp_bitk_dispatch
  (* WpFloat: 30 ops *)
  WpQedApi.api_f32_is_finite
  WpQedApi.api_f32_is_nan
  WpQedApi.api_f32_is_inf
  WpQedApi.api_f32_is_neg_zero
  WpQedApi.api_f32_feq
  WpQedApi.api_f32_neg
  WpQedApi.api_f32_add
  WpQedApi.api_f32_sub
  WpQedApi.api_f32_mul
  WpQedApi.api_f32_div
  WpQedApi.api_f32_fold_upstream
  WpQedApi.api_f32_round_of_real
  WpQedApi.api_f32_round_of_real_upstream
  WpQedApi.api_f32_of_Z_rne
  WpQedApi.api_f32_of_Z_rtz
  WpQedApi.api_f32_of_Z_rtn
  WpQedApi.api_f32_of_Z_rtp
  WpQedApi.api_f32_mlw_overflow_upstream
  WpQedApi.api_f32_mlw_rtz_upstream
  WpQedApi.api_f32_sign
  WpQedApi.api_f32_sign_upstream
  WpQedApi.api_f32_to_bool
  WpQedApi.api_f32_to_bool_upstream
  WpQedApi.api_f32_to_f64
  WpQedApi.api_f64_to_f32
  WpQedApi.api_z_to_f32_single
  WpQedApi.api_z_to_f32_double_upstream
  WpQedApi.api_membytes_f32_of_int
  WpQedApi.api_membytes_int_of_f32
  WpQedApi.api_membytes_codec_upstream
  (* WpMemory: 43 ops *)
  WpQedApi.api_addr_shift
  WpQedApi.api_r_eq_shift
  WpQedApi.api_valid_rd
  WpQedApi.api_valid_rw
  WpQedApi.api_valid_obj
  WpQedApi.api_valid_obj_upstream
  WpQedApi.api_r_invalid
  WpQedApi.api_r_separated
  WpQedApi.api_r_included
  WpQedApi.api_memaddr_range
  WpQedApi.api_memaddr_range_upstream
  WpQedApi.api_range_included
  WpQedApi.api_memvar_included_delta_upstream
  WpQedApi.api_addr_of_int_trunc
  WpQedApi.api_int_of_addr_trunc
  WpQedApi.api_int_of_addr_upstream
  WpQedApi.api_chunk_rank
  WpQedApi.api_chunk_rank_upstream
  WpQedApi.api_memloader_2d_get
  WpQedApi.api_memloader_2d_get_rev_upstream
  WpQedApi.api_memloader_oob_get_upstream
  WpQedApi.api_layout_fits
  WpQedApi.api_layout_fits_upstream
  WpQedApi.api_layout_fits_typed
  WpQedApi.api_layout_fits_typed_upstream
  WpQedApi.api_cstring_char_val
  WpQedApi.api_cstring_char_val_upstream
  WpQedApi.api_refusage_param
  WpQedApi.api_refusage_param_upstream
  WpQedApi.api_memvar_range_check_2d
  WpQedApi.api_memvar_range_check_2d_upstream
  WpQedApi.api_memvar_loc_lt
  WpQedApi.api_memvar_loc_lt_upstream
  WpQedApi.api_memvar_loc_eq_nullable
  WpQedApi.api_memvar_loc_eq_nullable_upstream
  WpQedApi.api_memvar_cref_init
  WpQedApi.api_memvar_cref_init_upstream
  WpQedApi.api_memvar_valid_base
  WpQedApi.api_memvar_valid_base_upstream
  WpQedApi.api_typed_cast_sound
  WpQedApi.api_typed_cast_unsafe_upstream
  WpQedApi.api_byte_heap_u32_to_s32
  WpQedApi.api_memvar_loc_compare.
