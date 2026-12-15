(** Extraction for the differential harness (diff/): the operations of Extract.v
    together with those no Frama-C file calls, in one module so that they share
    the zone, location, bitwise offsetmap and model types. Frama-C links
    model_core_rocq.ml only.
    The directives below are those of Extract.v (verify.sh checks that both files
    state the same directives and that every definition of model_core_rocq.{ml,mli}
    appears in model_diff_rocq.{ml,mli}, verbatim or with local binders renamed
    where a global of this module would shadow them). This file states no theorem. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef.
From ModelVerified Require Import
  ModelTypes MemoryZone LocationsSpec LocationsExt LmapBitwise LmapBitwiseExt
  LmapModel LmapParam ModelApi.
From ModelVerified Require ModelCompCertBridge.
From ModelVerified Require NegativeWitnesses.

(** ========================================================================= *)
(** Native OCaml + Zarith_shim extraction directives                          *)
(** (identical to Extract.v and offsetmap-verified/rocq/Extract.v)            *)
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

Extraction "model_diff_rocq.ml"
  (* Single source of truth for the diff harness operation count *)
  ModelApi.api_exported_ops
  (* Memory_zone / Locations.Zone: 23 operations *)
  ModelApi.api_bs_union
  ModelApi.api_bs_inter
  ModelApi.api_bs_included
  ModelApi.api_bs_intersects
  ModelApi.api_z_bottom
  ModelApi.api_z_top
  ModelApi.api_z_is_bottom
  ModelApi.api_z_is_top
  ModelApi.api_z_inject
  ModelApi.api_z_add
  ModelApi.api_z_find
  ModelApi.api_z_mem_base
  ModelApi.api_z_get_bases
  ModelApi.api_z_of_bases
  ModelApi.api_z_is_included
  ModelApi.api_z_join
  ModelApi.api_z_narrow
  ModelApi.api_z_diff
  ModelApi.api_z_intersects
  ModelApi.api_valid_itvs
  ModelApi.api_z_valid_intersects
  ModelApi.api_z_filter_base
  ModelApi.api_z_link
  (* Addresses.Bits / Locations: 29 operations *)
  ModelApi.api_ab_bottom
  ModelApi.api_ab_top
  ModelApi.api_ab_inject
  ModelApi.api_ab_add
  ModelApi.api_ab_filter_base
  ModelApi.api_ab_cardinal_zero_or_one
  ModelApi.api_ab_map_ival
  ModelApi.api_ab_of_bytes
  ModelApi.api_ab_to_bytes
  ModelApi.api_ab_to_bytes_under
  ModelApi.api_ab_intersects
  ModelApi.api_offset_for_validity
  ModelApi.api_valid_offset
  ModelApi.api_offset_is_in_validity
  ModelApi.api_is_valid_offset
  ModelApi.api_loc_bottom
  ModelApi.api_loc_top
  ModelApi.api_loc_make
  ModelApi.api_loc_addr_bytes
  ModelApi.api_loc_is_valid
  ModelApi.api_loc_valid_part
  ModelApi.api_loc_cardinal_zero_or_one
  ModelApi.api_loc_valid_cardinal_zero_or_one
  ModelApi.api_loc_filter_base
  ModelApi.api_loc_overlaps
  ModelApi.api_loc_enumerate_bits
  ModelApi.api_loc_enumerate_bits_under
  ModelApi.api_loc_enumerate_valid_bits
  ModelApi.api_loc_enumerate_valid_bits_under
  (* Lmap_bitwise: 35 operations *)
  ModelApi.api_bo_create
  ModelApi.api_bo_get
  ModelApi.api_bo_map
  ModelApi.api_bo_add
  ModelApi.api_bo_find_itv
  ModelApi.api_bo_join_all
  ModelApi.api_bo_find_iset
  ModelApi.api_bo_add_iset
  ModelApi.api_bo_join
  ModelApi.api_bo_is_included
  ModelApi.api_bo_is_default
  ModelApi.api_bo_canon
  ModelApi.api_lmb_bottom
  ModelApi.api_lmb_top
  ModelApi.api_lmb_empty
  ModelApi.api_lmb_is_bottom
  ModelApi.api_lmb_is_empty
  ModelApi.api_lmb_default_bo
  ModelApi.api_lmb_find_bo
  ModelApi.api_lmb_get
  ModelApi.api_zone_memb
  ModelApi.api_lmb_add_binding
  ModelApi.api_lmb_find
  ModelApi.api_lmb_join
  ModelApi.api_lmb_is_included
  ModelApi.api_lmb_add_base
  ModelApi.api_lmb_remove_base
  ModelApi.api_lmb_filter_base
  ModelApi.api_lmb_map
  ModelApi.api_loc_memb
  ModelApi.api_loc_zone
  ModelApi.api_loc_is_single
  ModelApi.api_lmb_loc_exact
  ModelApi.api_lmb_add_binding_loc
  ModelApi.api_bool_lat_ops
  (* Lmap / Cvalue.Model: 29 operations + default_offsetmap *)
  ModelTypes.default_offsetmap
  ModelApi.api_model_plevel
  ModelApi.api_vou_make_initialized
  ModelApi.api_m_bottom
  ModelApi.api_m_top
  ModelApi.api_m_empty
  ModelApi.api_m_is_reachable
  ModelApi.api_m_is_top
  ModelApi.api_m_is_empty
  ModelApi.api_m_find_base
  ModelApi.api_m_find_base_or_default
  ModelApi.api_m_join
  ModelApi.api_m_widen
  ModelApi.api_m_is_included
  ModelApi.api_m_narrow
  ModelApi.api_m_merge
  ModelApi.api_m_add_base
  ModelApi.api_m_add_base_value
  ModelApi.api_m_remove_base
  ModelApi.api_m_filter_base
  ModelApi.api_m_remove_variables
  ModelApi.api_m_replace_base
  ModelApi.api_m_find_indeterminate
  ModelApi.api_m_find
  ModelApi.api_m_add_indeterminate_binding
  ModelApi.api_m_add_binding
  ModelApi.api_m_reduce_indeterminate_binding
  ModelApi.api_m_reduce_previous_binding
  ModelApi.api_m_copy_offsetmap
  ModelApi.api_m_paste_offsetmap
  (* Wave 2 LocationsExt: 12 operations *)
  ModelApi.api_addr_to_ext
  ModelApi.api_loc_to_ext
  ModelApi.api_loc_is_valid_ext
  ModelApi.api_loc_valid_part_ext
  ModelApi.api_loc_cardinal_zero_or_one_ext
  ModelApi.api_loc_valid_cardinal_zero_or_one_ext
  ModelApi.api_loc_filter_base_ext
  ModelApi.api_loc_overlaps_ext
  ModelApi.api_loc_enumerate_bits_ext
  ModelApi.api_loc_enumerate_bits_under_ext
  ModelApi.api_loc_enumerate_valid_bits_ext
  ModelApi.api_loc_enumerate_valid_bits_under_ext
  (* Wave 2 Parametric Lmap.Make_LOffset: 22 operations *)
  ModelApi.api_lm_is_top
  ModelApi.api_lm_is_bottom
  ModelApi.api_lm_is_reachable
  ModelApi.api_lm_is_empty_map
  ModelApi.api_lm_join_top_bot
  ModelApi.api_lm_is_included_top_bot
  ModelApi.api_lm_narrow_top_bot
  ModelApi.api_lm_widen_top_bot
  ModelApi.api_lm_merge_top_bot
  ModelApi.api_lm_find_base_or_default
  ModelApi.api_lm_decide_join_base
  ModelApi.api_lm_decide_is_included_base
  ModelApi.api_lm_decide_narrow_base
  ModelApi.api_lm_decide_widen_base
  ModelApi.api_lm_add_base_step
  ModelApi.api_lm_remove_base_step
  ModelApi.api_lm_filter_base_step
  ModelApi.api_lm_find_step
  ModelApi.api_lm_copy_offsetmap_step
  ModelApi.api_lm_add_binding_step
  ModelApi.api_lm_paste_offsetmap_step
  ModelApi.api_lm_finalize_binding
  (* Wave 2 Lmap_bitwise & Offsetmap.Make_bitwise: 16 operations *)
  ModelApi.api_bo_add_binding_ival
  ModelApi.api_bo_is_single_interval
  ModelApi.api_bo_single_interval_value
  ModelApi.api_bo_is_same_value
  ModelApi.api_lmb_join_base_step
  ModelApi.api_lmb_is_included_base_step
  ModelApi.api_lmb_add_binding_base_step
  ModelApi.api_lmb_find_base_step
  ModelApi.api_lmb_top_bot_is_bottom
  ModelApi.api_lmb_top_bot_is_empty
  ModelApi.api_lmb_top_bot_join
  ModelApi.api_lmb_top_bot_is_included
  ModelApi.api_lmb_top_bot_add_base
  ModelApi.api_lmb_top_bot_remove_base
  ModelApi.api_lmb_top_bot_filter_base
  ModelApi.api_lmb_top_bot_map.
