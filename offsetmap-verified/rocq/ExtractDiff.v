(** Extraction for the differential harness (diff/): the operations of Extract.v
    together with those no Frama-C file calls, in one module so that they share the
    interval, validity and offsetmap types. Frama-C links offsetmap_core_rocq.ml only.
    The directives below are those of Extract.v (verify.sh checks that both files state
    the same directives and that every definition of offsetmap_core_rocq.{ml,mli}
    appears in offsetmap_diff_rocq.{ml,mli}, verbatim or with local binders renamed
    where a global of this module would shadow them). This file states no theorem. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit VOrUninitFlags IntIntervalsExt
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice OffsetmapApi
  OffsetmapParam OffsetmapParamOps OffsetmapParamInst
  NegativeWitnesses OffsetmapCompCertBridge.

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

(* Prune unreachable Stdlib Z/Pos/N internal helpers pulled in by Rocq's
   dependency collector before custom-constant inlining. *)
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
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.pred_N => "Zarith_shim.z_pred".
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
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_zero (Zarith_shim.z_sub a b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_pos => "Zarith_shim.z_succ".
Extract Inlined Constant Corelib.BinNums.NatDef.N.double => "Zarith_shim.z_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lor => "Zarith_shim.z_lor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.ldiff => "(fun a b -> Zarith_shim.z_land a (Zarith_shim.z_lnot b))".
Extract Inlined Constant Corelib.BinNums.NatDef.N.lxor => "Zarith_shim.z_lxor".
Extract Inlined Constant Corelib.BinNums.NatDef.N.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Corelib.BinNums.NatDef.N.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Init.Nat.add => "(+)".
Extract Inlined Constant BinPos.Pos.add => "Zarith_shim.z_add".
Extract Inlined Constant BinPos.Pos.add_carry => "(fun a b -> Zarith_shim.z_succ (Zarith_shim.z_add a b))".

Extraction "offsetmap_diff_rocq.ml"
  (* Int_Intervals: 15 operations *)
  IntIntervals.itv_bottom
  IntIntervals.itv_top
  IntIntervals.itv_is_top
  IntIntervals.itv_is_bottom
  IntIntervals.itv_mem
  IntIntervals.itv_inject_bounds
  IntIntervals.itv_inject_list
  IntIntervals.itv_is_included
  IntIntervals.itv_intersects
  IntIntervals.itv_join
  IntIntervals.itv_narrow
  IntIntervals.itv_diff
  IntIntervals.itv_project_singleton
  IntIntervals.itv_from_ival_size
  IntIntervals.itv_from_ival_size_under
  (* Tr_offset: 3 operations *)
  TrOffset.is_weak_validity
  TrOffset.size_from_validity
  TrOffset.trim_by_validity
  (* V_Or_Uninitialized: 23 operations *)
  VOrUninit.vou_bottom
  VOrUninit.vou_uninitialized
  VOrUninit.vou_zero
  VOrUninit.vou_top
  VOrUninit.vou_singleton
  VOrUninit.vou_of_ival
  VOrUninit.vou_is_bottom
  VOrUninit.vou_is_isotropic
  VOrUninit.vou_topify
  VOrUninit.vou_anisotropic_cast
  VOrUninit.vou_extract_bits
  VOrUninit.vou_shift_bits
  VOrUninit.vou_merge_distinct_bits
  VOrUninit.vou_merge_neutral_element
  VOrUninit.vou_is_included
  VOrUninit.vou_join
  VOrUninit.vou_narrow
  VOrUninit.vou_narrow_reinterpret
  VOrUninit.vou_widen
  VOrUninit.vou_cardinal_zero_or_one
  VOrUninit.vou_reduce_by_initializedness
  VOrUninit.vou_reduce_by_danglingness
  VOrUninit.vou_remove_indeterminateness
  (* Offsetmap: 25 operations *)
  OffsetmapSpec.om_empty
  OffsetmapSpec.om_create
  OffsetmapSpec.om_create_isotropic
  OffsetmapSpec.om_size
  OffsetmapSpec.om_bounds
  OffsetmapSpec.om_is_single_interval
  OffsetmapSpec.om_single_interval_value
  OffsetmapSpec.om_is_same_value
  OffsetmapSpec.om_cardinal_zero_or_one
  OffsetmapLattice.om_is_included
  OffsetmapLattice.om_join
  OffsetmapLattice.om_narrow
  OffsetmapLattice.om_narrow_reinterpret
  OffsetmapLattice.om_widen
  OffsetmapLattice.om_map_on_values
  OffsetmapRead.om_find
  OffsetmapRead.om_find_single
  OffsetmapRead.om_find_imprecise
  OffsetmapRead.om_find_imprecise_everywhere
  OffsetmapWrite.om_add
  OffsetmapWrite.om_update
  OffsetmapWrite.om_update_under
  OffsetmapWrite.om_update_imprecise_everywhere
  OffsetmapSlice.om_copy_slice
  OffsetmapSlice.om_paste_slice
  (* V_Or_Uninitialized flag-only API: 23 operations *)
  VOrUninitFlags.vou_flags_make
  VOrUninitFlags.vou_flags_bottom
  VOrUninitFlags.vou_flags_uninitialized
  VOrUninitFlags.vou_flags_top
  VOrUninitFlags.vou_flags_is_initialized
  VOrUninitFlags.vou_flags_is_noesc
  VOrUninitFlags.vou_flags_is_indeterminate
  VOrUninitFlags.vou_flags_is_bottom
  VOrUninitFlags.vou_flags_cardinal_zero_or_one
  VOrUninitFlags.vou_flags_is_included
  VOrUninitFlags.vou_flags_join
  VOrUninitFlags.vou_flags_narrow
  VOrUninitFlags.vou_flags_link
  VOrUninitFlags.vou_flags_meet
  VOrUninitFlags.vou_flags_widen
  VOrUninitFlags.vou_flags_reduce_by_initializedness
  VOrUninitFlags.vou_flags_reduce_by_danglingness
  VOrUninitFlags.vou_flags_remove_indeterminateness
  VOrUninitFlags.vou_flags_extract_bits
  VOrUninitFlags.vou_flags_shift_bits
  VOrUninitFlags.vou_flags_merge_distinct_bits
  VOrUninitFlags.vou_flags_anisotropic_cast
  VOrUninitFlags.vou_flags_unspecify_escaping_locals
  (* Int_Intervals & Tr_offset extended API: 8 operations *)
  IntIntervalsExt.ival_in_to_ext
  IntIntervalsExt.itv_inject_itv
  IntIntervalsExt.itv_link
  IntIntervalsExt.itv_meet
  IntIntervalsExt.itv_from_ival_size_ext
  IntIntervalsExt.itv_from_ival_size_under_ext
  IntIntervalsExt.trim_by_validity_ext
  IntIntervalsExt.om_trim_by_validity_ext
  (* Parametric Option B Offsetmap.Make slice/node algebra: 20 operations *)
  OffsetmapParam.om_extract_bits_bounds
  OffsetmapParam.om_merge_bits_offset
  OffsetmapParam.om_realign
  OffsetmapParam.om_is_above
  OffsetmapParam.om_normalize_rem_modu
  OffsetmapParam.om_copy_node_params
  OffsetmapParam.om_subspan_params
  OffsetmapParam.om_are_mergeable_nodes
  OffsetmapParam.om_is_included_node_step
  OffsetmapParam.om_extract_and_stitch_step
  OffsetmapParam.om_extract_and_stitch
  OffsetmapParam.om_find_slice_fold
  OffsetmapParamOps.om_merge_node_generic
  OffsetmapParamOps.om_merge_node_decision
  OffsetmapParamOps.om_widen_node_step
  OffsetmapParamOps.om_weak_update_node_step
  OffsetmapParamOps.om_tr_offset_approximates
  OffsetmapParamOps.om_update_under_approx
  OffsetmapParamOps.om_copy_slice_plan
  OffsetmapParamOps.om_paste_slice_plan.
