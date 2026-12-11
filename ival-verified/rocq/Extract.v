From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From IvalVerified Require Import
  IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise
  IvalExtended IvalReduce NegativeWitnesses IvalCompCertBridge.

(** Axiom audit: every top-level well-formedness, soundness, and refutation theorem
    must print "Closed under the global context". *)

Print Assumptions top_wf.
Print Assumptions top_sound.
Print Assumptions inject_singleton_wf.
Print Assumptions inject_singleton_sound.
Print Assumptions inject_range_wf.
Print Assumptions inject_range_sound.
Print Assumptions make_wf.
Print Assumptions make_sound.
Print Assumptions mem_iff.
Print Assumptions is_included_sound.

Print Assumptions join_wf.
Print Assumptions join_sound.
Print Assumptions narrow_wf.
Print Assumptions narrow_sound.
Print Assumptions narrow_complete.
Print Assumptions widen_wf.
Print Assumptions widen_sound.

Print Assumptions neg_wf.
Print Assumptions neg_sound.
Print Assumptions abs_wf.
Print Assumptions abs_sound.
Print Assumptions add_singleton_int_wf.
Print Assumptions add_singleton_int_sound.
Print Assumptions add_wf.
Print Assumptions add_sound.
Print Assumptions sub_wf.
Print Assumptions sub_sound.
Print Assumptions scale_wf.
Print Assumptions scale_sound.
Print Assumptions mul_wf.
Print Assumptions mul_sound.
Print Assumptions div_wf.
Print Assumptions div_sound.
Print Assumptions ediv_wf.
Print Assumptions ediv_sound.
Print Assumptions c_rem_wf.
Print Assumptions c_rem_sound.
Print Assumptions complement_under_wf.
Print Assumptions complement_under_sound.
Print Assumptions cast_wf.
Print Assumptions cast_sound.

Print Assumptions forward_comp_sound.
Print Assumptions backward_comp_left_wf.
Print Assumptions backward_comp_left_sound.
Print Assumptions backward_mult_int_left_wf.
Print Assumptions backward_mult_int_left_sound.

Print Assumptions bitwise_signed_not_wf.
Print Assumptions bitwise_signed_not_sound.
Print Assumptions bitwise_unsigned_not_wf.
Print Assumptions bitwise_unsigned_not_sound.
Print Assumptions bitwise_and_wf.
Print Assumptions bitwise_and_sound.
Print Assumptions bitwise_or_wf.
Print Assumptions bitwise_or_sound.
Print Assumptions bitwise_xor_wf.
Print Assumptions bitwise_xor_sound.
Print Assumptions shift_left_wf.
Print Assumptions shift_left_sound.
Print Assumptions shift_right_wf.
Print Assumptions shift_right_sound.
Print Assumptions extract_bits_wf.
Print Assumptions extract_bits_sound.

Print Assumptions wf_bool_iff.
Print Assumptions make_or_bottom_wf.
Print Assumptions make_or_bottom_sound.
Print Assumptions cardinal_bounded_exact.
Print Assumptions cardinal_none_unbounded.
Print Assumptions cardinal_zero_or_one_spec.
Print Assumptions cardinal_zero_or_one_iff_cardinal_one.
Print Assumptions intersects_iff.
Print Assumptions link_wf.
Print Assumptions link_sound.
Print Assumptions add_under_wf.
Print Assumptions add_under_sound.
Print Assumptions scale_div_wf.
Print Assumptions scale_div_sound.
Print Assumptions scale_div_under_wf.
Print Assumptions scale_div_under_sound.
Print Assumptions scale_rem_wf.
Print Assumptions scale_rem_sound.
Print Assumptions subdivide_wf.
Print Assumptions subdivide_cover.
Print Assumptions subdivide_disjoint.
Print Assumptions subdivide_none_iff.

Print Assumptions reduce_sign_wf.
Print Assumptions reduce_sign_exact.
Print Assumptions reduce_sign_sound.
Print Assumptions reduce_sign_subset.
Print Assumptions reduce_bit_wf.
Print Assumptions reduce_bit_sound.
Print Assumptions reduce_bit_subset.

Print Assumptions fixed_complement_under_satisfies_spec.
Print Assumptions fixed_c_rem_satisfies_spec.
Print Assumptions fixed_backward_mult_int_left_satisfies_spec.
Print Assumptions fixed_reduce_sign_satisfies_spec.
Print Assumptions fixed_link_satisfies_spec.
Print Assumptions fixed_subdivide_satisfies_wf.
Print Assumptions refute_buggy_complement_under.
Print Assumptions refute_buggy_c_rem.
Print Assumptions refute_buggy_backward_mult_int_left.
Print Assumptions refute_buggy_reduce_sign.
Print Assumptions refute_buggy_reduce_sign_neg_false.
Print Assumptions refute_buggy_reduce_sign_zero_false.
Print Assumptions refute_buggy_reduce_sign_expands.
Print Assumptions refute_buggy_link.
Print Assumptions refute_buggy_subdivide.

Print Assumptions compcert_int_unsigned_repr_eq_z_cast.
Print Assumptions compcert_int_signed_repr_eq_z_cast.
Print Assumptions compcert_int_zero_ext_eq_z_cast.
Print Assumptions compcert_int_sign_ext_eq_z_cast.
Print Assumptions compcert_int_cast_unsigned_sound.
Print Assumptions compcert_int_cast_signed_sound.
Print Assumptions compcert_int_zero_ext_unsigned_sound.
Print Assumptions compcert_int_zero_ext_signed_sound.
Print Assumptions compcert_int_sign_ext_signed_sound.
Print Assumptions compcert_int_sign_ext_unsigned_sound.
Print Assumptions compcert_int_add_unsigned_sound.
Print Assumptions compcert_int_sub_unsigned_sound.
Print Assumptions compcert_int_mul_unsigned_sound.
Print Assumptions compcert_int_neg_unsigned_sound.
Print Assumptions compcert_int_divu_sound.
Print Assumptions compcert_int_edivu_sound.
Print Assumptions compcert_int_modu_sound.
Print Assumptions compcert_int_add_signed_wrap_sound.
Print Assumptions compcert_int_add_signed_no_overflow_sound.
Print Assumptions compcert_int_sub_signed_wrap_sound.
Print Assumptions compcert_int_sub_signed_no_overflow_sound.
Print Assumptions compcert_int_mul_signed_wrap_sound.
Print Assumptions compcert_int_mul_signed_no_overflow_sound.
Print Assumptions compcert_int_neg_signed_wrap_sound.
Print Assumptions compcert_int_neg_signed_no_overflow_sound.
Print Assumptions compcert_int_divs_sound.
Print Assumptions compcert_int_mods_sound.
Print Assumptions compcert_int_forward_cmp_sound.
Print Assumptions compcert_int_forward_cmpu_sound.
Print Assumptions compcert_int_backward_cmp_left_sound.
Print Assumptions compcert_int_backward_cmpu_left_sound.
Print Assumptions compcert_int_backward_mult_signed_sound.
Print Assumptions compcert_int_backward_mult_unsigned_sound.
Print Assumptions compcert_int_not_unsigned_sound.
Print Assumptions compcert_int_not_signed_sound.
Print Assumptions compcert_int_and_unsigned_sound.
Print Assumptions compcert_int_and_signed_sound.
Print Assumptions compcert_int_or_unsigned_sound.
Print Assumptions compcert_int_or_signed_sound.
Print Assumptions compcert_int_xor_unsigned_sound.
Print Assumptions compcert_int_xor_signed_sound.
Print Assumptions compcert_int_shl_unsigned_sound.
Print Assumptions compcert_int_shl_signed_no_overflow_sound.
Print Assumptions compcert_int_shru_sound.
Print Assumptions compcert_int_shr_sound.
Print Assumptions c99_int32_ext_8_16_sound.
Print Assumptions c99_int64_cast_sound.
Print Assumptions c99_int64_arith_unsigned_sound.
Print Assumptions c99_int64_arith_signed_sound.
Print Assumptions c99_int64_divs_mods_sound.
Print Assumptions c99_int64_divu_modu_sound.
Print Assumptions c99_int64_bitwise_shift_sound.
Print Assumptions c99_int64_shr_signed_sound.
Print Assumptions c99_int8_cast_sound.
Print Assumptions c99_int8_arith_sound.
Print Assumptions c99_int8_bitwise_sound.
Print Assumptions c99_int16_cast_sound.
Print Assumptions c99_int16_arith_sound.
Print Assumptions c99_int16_bitwise_sound.
Print Assumptions compcert_int_scale_div_signed_sound.
Print Assumptions compcert_int_scale_div_unsigned_sound.
Print Assumptions compcert_int_scale_rem_signed_sound.
Print Assumptions compcert_int_scale_rem_unsigned_sound.
Print Assumptions compcert_int_reduce_sign_sound.
Print Assumptions compcert_int_reduce_bit_unsigned_sound.
Print Assumptions compcert_int_reduce_bit_signed_sound.
Print Assumptions compcert_int64_scale_div_rem_reduce_sound.
Print Assumptions compcert_int64_reduce_sign_sound.

(** Native OCaml + Zarith extraction directives. *)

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
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

(* Prune unreachable Stdlib Z/Pos/N internal helpers pulled in by Rocq's dependency
   collector before custom-constant inlining, so no dead definitions cause renaming
   of top-level IVAL_CORE exports (add, sub, mul, Lt, Gt, Eq). *)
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

Extraction "ival_core_rocq.ml"
  top
  inject_singleton
  inject_range
  make
  mem
  is_included
  join
  narrow
  widen
  neg
  abs
  add_singleton_int
  add
  sub
  scale
  mul
  div
  ediv
  c_rem
  complement_under
  cast
  forward_comp
  backward_comp_left
  backward_mult_int_left
  bitwise_signed_not
  bitwise_unsigned_not
  bitwise_and
  bitwise_or
  bitwise_xor
  shift_left
  shift_right
  extract_bits
  wf_bool
  make_or_bottom
  cardinal
  cardinal_zero_or_one
  intersects
  link
  add_under
  scale_div
  scale_div_under
  scale_rem
  subdivide
  reduce_sign
  reduce_bit.
