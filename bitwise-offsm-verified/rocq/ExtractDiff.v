(** * ExtractDiff: OCaml Extraction for the Differential Harness

    Extracts [bitwise_offsm_diff_rocq.{ml,mli}], which [diff/] links: the
    values of [Extract.v] that Frama-C names, together with the operations
    only the harness and the smoke tests run, in one module so that they
    share their types. Frama-C links [bitwise_offsm_rocq.ml] only. The
    directives below are those of [Extract.v] (verify.sh gate 4 checks that
    both files state the same directives, that every root of [Extract.v] is a
    root here, and that every block of [bitwise_offsm_rocq.{ml,mli}] appears
    verbatim in [bitwise_offsm_diff_rocq.{ml,mli}]). This file states no
    theorem and audits no assumption: the axiom audit is in [Extract.v]. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlString.
From Stdlib Require Import ZArith.

From HptmapVerified Require HptTree.
From HptmapVerified Require HptTreeOps.
From HptmapVerified Require HptSet.
From BitwiseOffsmVerified Require BitwiseTypes.
From BitwiseOffsmVerified Require OffsmValue.
From BitwiseOffsmVerified Require OffsmDomain.
From BitwiseOffsmVerified Require BitwiseCexp.
From BitwiseOffsmVerified Require BitwiseOffsmApi.
From BitwiseOffsmVerified Require BitwiseCompCertBridge.
From BitwiseOffsmVerified Require NegativeWitnesses.
(* The libraries above already load the four below. Required last, they leave
   the load order, and with it the order and the clash suffixes (or_bottom0,
   top0) of the extracted definitions, as the libraries above set them. *)
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require VOrUninit.
From OffsetmapVerified Require OffsetmapSpec.
From CvalueVerified Require IvalUnified.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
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
Extract Inlined Constant Z.testbit =>
  "(fun a k -> if Zarith_shim.z_ltb k Zarith_shim.z_zero then false else Zarith_shim.z_eqb (Zarith_shim.z_land (Zarith_shim.z_shiftr a k) Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.ones =>
  "(fun n -> Zarith_shim.z_pred (Zarith_shim.z_shiftl Zarith_shim.z_one n))".
Extract Inlined Constant Z.odd =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_one)".
Extract Inlined Constant Z.even =>
  "(fun a -> Zarith_shim.z_eqb (Zarith_shim.z_land a Zarith_shim.z_one) Zarith_shim.z_zero)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".

Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.div2 => "(fun a -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_shiftr a Zarith_shim.z_one))".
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
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".

Extraction "bitwise_offsm_diff_rocq.ml"
  (* Single source of truth for the operation count *)
  BitwiseOffsmApi.api_exported_ops
  (* Offsm_value: 33 operations *)
  BitwiseOffsmApi.api_ov_default
  BitwiseOffsmApi.api_ov_inject
  BitwiseOffsmApi.api_ov_basic_copy
  BitwiseOffsmApi.api_ov_basic_paste
  BitwiseOffsmApi.api_ov_basic_find
  BitwiseOffsmApi.api_ov_basic_add
  BitwiseOffsmApi.api_ov_read_bit
  BitwiseOffsmApi.api_ov_explode
  BitwiseOffsmApi.api_ov_bitwise_or
  BitwiseOffsmApi.api_ov_bitwise_and
  BitwiseOffsmApi.api_ov_bitwise_xor
  BitwiseOffsmApi.api_ov_bnot
  BitwiseOffsmApi.api_ov_shift
  BitwiseOffsmApi.api_ov_cast
  BitwiseOffsmApi.api_ov_top
  BitwiseOffsmApi.api_ov_is_included
  BitwiseOffsmApi.api_ov_join
  BitwiseOffsmApi.api_ov_widen
  BitwiseOffsmApi.api_ov_narrow
  BitwiseOffsmApi.api_ov_forward_unop
  BitwiseOffsmApi.api_ov_forward_binop
  BitwiseOffsmApi.api_ov_forward_cast
  BitwiseOffsmApi.api_ov_backward_unop
  BitwiseOffsmApi.api_ov_backward_binop
  BitwiseOffsmApi.api_ov_backward_cast
  BitwiseOffsmApi.api_ov_to_offsm
  BitwiseOffsmApi.api_ov_strengthen_v
  BitwiseOffsmApi.api_ov_reduced_unop
  BitwiseOffsmApi.api_ov_reduced_binop
  BitwiseOffsmApi.api_ov_reduced_cast
  BitwiseOffsmApi.api_ov_float32_bits_to_offsm
  BitwiseOffsmApi.api_ov_float64_bits_to_offsm
  BitwiseOffsmApi.api_ov_bool_cast_fixed
  (* Offsm_domain: 22 operations *)
  BitwiseOffsmApi.api_bw_bottom
  BitwiseOffsmApi.api_bw_top
  BitwiseOffsmApi.api_bw_empty
  BitwiseOffsmApi.api_bw_join
  BitwiseOffsmApi.api_bw_widen
  BitwiseOffsmApi.api_bw_is_included
  BitwiseOffsmApi.api_bw_narrow
  BitwiseOffsmApi.api_bw_kill_bases
  BitwiseOffsmApi.api_bw_paste_offsetmap
  BitwiseOffsmApi.api_bw_kill
  BitwiseOffsmApi.api_bw_store
  BitwiseOffsmApi.api_bw_assign
  BitwiseOffsmApi.api_bw_find_loc
  BitwiseOffsmApi.api_bw_extract_lval
  BitwiseOffsmApi.api_bw_extract_expr
  BitwiseOffsmApi.api_bw_assume
  BitwiseOffsmApi.api_bw_filter_base
  BitwiseOffsmApi.api_bw_remove_variables
  BitwiseOffsmApi.api_bw_enter_scope
  BitwiseOffsmApi.api_bw_leave_scope
  BitwiseOffsmApi.api_bw_start_call
  BitwiseOffsmApi.api_bw_finalize_call
  (* Parametric hash-consed Patricia-tree domain operations and helpers *)
  OffsmDomain.bw_join_hc
  OffsmDomain.bw_widen_hc
  OffsmDomain.bw_is_included_hc
  OffsmDomain.bw_narrow_hc
  OffsmDomain.bw_kill_bases_hc
  OffsmDomain.bw_paste_offsetmap_hc
  OffsmDomain.bw_kill_hc
  OffsmDomain.bw_store_hc
  OffsmDomain.bw_assign_hc
  OffsmDomain.bw_assume_hc
  OffsmDomain.bw_filter_base_hc
  OffsmDomain.bw_filter_shape_hc
  OffsmDomain.bw_overwrite_hc
  OffsmDomain.bw_remove_variables_hc
  OffsmDomain.bw_enter_scope_hc
  OffsmDomain.bw_leave_scope_hc
  OffsmDomain.bw_start_call_hc
  OffsmDomain.bw_finalize_call_hc
  HptTree.pt_empty
  HptTree.pt_find
  HptTreeOps.pt_to_list
  HptSet.ps_empty
  HptSet.ps_add
  HptSet.ps_of_list
  (* BitwiseCexp: verified expression/cast/reduced-product & comparison/hash helpers *)
  BitwiseCexp.bw_cexp_is_single_slice
  BitwiseCexp.bw_cexp_norm_val
  BitwiseCexp.bw_cexp_inject_int
  BitwiseCexp.bw_cexp_forward_cast
  BitwiseCexp.bw_cexp_to_offsm
  BitwiseCexp.bw_cexp_reduced_unop_plan
  BitwiseCexp.bw_cexp_reduced_binop_prep
  BitwiseCexp.bw_cexp_reduced_binop_finish
  BitwiseCexp.bw_cexp_rewrap_integer
  BitwiseCexp.bw_cexp_reduced_cast_finish
  BitwiseCexp.bw_cexp_store_loc_hc
  BitwiseCexp.bw_cexp_extract_lval_fold
  BitwiseCexp.bw_cexp_overwrite_hc
  BitwiseCexp.bw_cmp_offsm
  BitwiseCexp.bw_cmp_offsm_or_top
  BitwiseCexp.bw_hash_offsm
  BitwiseCexp.bw_hash_offsm_or_top
  (* Upstream bug models: 8 operations *)
  BitwiseOffsmApi.api_ov_merge_split_rem_upstream
  BitwiseOffsmApi.api_ov_read_bit_upstream
  BitwiseOffsmApi.api_ov_signed_default_upstream
  BitwiseOffsmApi.api_ov_bnot_float_upstream
  BitwiseOffsmApi.api_ov_merge_mismatch_upstream
  BitwiseOffsmApi.api_ov_reduced_shift_upstream
  BitwiseOffsmApi.api_bw_store_top_size_upstream
  BitwiseOffsmApi.api_bw_store_size0_garbled_upstream
  (* Frama-C-facing compositions: 2 operations *)
  BitwiseOffsmApi.api_ov_join_fast
  BitwiseOffsmApi.api_ov_narrow_fast
  (* Roots of Extract.v that the list above reaches only as dependencies, so that
     every root of Extract.v is a root here *)
  HptTree.pt_add
  VOrUninit.mk_v_int
  VOrUninit.vou_top
  VOrUninit.vou_is_isotropic
  OffsetmapSpec.mk_norm_slice
  OffsetmapSpec.slice_restrict
  OffsetmapSpec.om_size
  OffsetmapSpec.om_create_isotropic
  IvalSpec.top
  IvalUnified.flt32_to_bits
  IvalUnified.flt32_of_bits
  IvalUnified.flt64_to_bits
  IvalUnified.flt64_of_bits
  OffsmValue.ov_map2
  OffsmValue.ov_sign_bit
  OffsmValue.ov_signed_default
  BitwiseCexp.bw_cexp_is_empty_or_top.
