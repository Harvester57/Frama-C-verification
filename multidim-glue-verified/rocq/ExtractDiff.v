(** Extraction for the differential harness (diff/): the values of Extract.v that
    Frama-C names, together with the operations only the harness runs, in one module
    so that they share their types. Frama-C links multidim_glue_rocq.ml only. The
    directives below are those of Extract.v (verify.sh gate 4 checks that both files
    state the same directives and that every definition of multidim_glue_rocq.{ml,mli}
    appears in multidim_glue_diff_rocq.{ml,mli}). This file states no theorem and audits
    no assumption: the axiom audit is in Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From MultidimVerified Require Import
  MultidimTypes AbstractOffset Segmentation AbstractStructure TypedMemory MultidimApi.
From HptmapVerified Require Import
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptLattice HptSet.
From MultidimGlueVerified Require Import
  BoundExp CellLocation CellMemory MultidimDomain MultidimGlueCexp MultidimGlueApi
  MultidimGlueCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** OCaml Extraction: exact Zarith realization (same audited shim as          *)
(** fval-verified, hptmap-verified, and multidim-verified; integer-only).     *)
(** ========================================================================= *)

Extraction Language OCaml.
Set Extraction AccessOpaque.
Extraction Blacklist Z Zarith_shim Int32 Int64.

Extract Inductive unit => "unit" [ "()" ].
Extract Inductive bool => "bool" [ "true" "false" ].
Extract Inductive sumbool => "bool" [ "true" "false" ].
Extract Inductive option => "option" [ "Some" "None" ].
Extract Inductive list => "list" [ "[]" "(::)" ].
Extract Inductive prod => "(*)" [ "(,)" ].
Extract Inductive comparison => "int" [ "0" "(-1)" "1" ]
  "(fun feq flt fgt c -> if c = 0 then feq () else if c < 0 then flt () else fgt ())".

Extract Inductive nat => "int" [ "0" "Stdlib.succ" ]
  "(fun fO fS n -> if n <= 0 then fO () else fS (n - 1))".

Extract Inductive positive => "Zarith_shim.z"
  [ "Zarith_shim.z_2p1" "Zarith_shim.z_2p" "Zarith_shim.z_one" ]
  "Zarith_shim.z_pos_case".

Extract Inductive Z => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" "Zarith_shim.z_opp" ]
  "Zarith_shim.z_case".

Extract Inductive N => "Zarith_shim.z"
  [ "Zarith_shim.z_zero" "" ]
  "Zarith_shim.z_n_case".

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
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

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

(* MULTIDIM_GLUE_DIFF: IvalSpec.top, which Extract.v names, and the 115 operations the
   differential harness links, in the order of the previous single extraction: standard
   and parametric hash-consing (_hc) glue operations. *)
Extraction "multidim_glue_diff_rocq.ml"
  IvalSpec.top
  MultidimApi.api_mk_cfg
  MultidimApi.api_mv_top
  MultidimApi.api_mv_of_int
  MultidimApi.api_mv_of_itv
  MultidimApi.api_mv_of_bit
  MultidimApi.api_mv_to_bit
  MultidimApi.api_mv_to_integer
  MultidimApi.api_mv_is_initialized
  MultidimApi.api_mv_join
  MultidimApi.api_mv_narrow
  MultidimGlueApi.api_glue_ityp_eval
  MultidimGlueApi.api_glue_be_eval
  MultidimGlueApi.api_glue_be_vars
  MultidimGlueApi.api_glue_be_linearity
  MultidimGlueApi.api_glue_co_eval_exp
  MultidimGlueApi.api_glue_guard_no_wrap
  MultidimGlueApi.api_glue_bound_of_exp_guarded
  MultidimGlueApi.api_glue_incr_of_exp_guarded
  MultidimGlueApi.api_glue_ao_in_bounds
  MultidimGlueApi.api_glue_add_index_checked
  MultidimGlueApi.api_glue_cloc_empty
  MultidimGlueApi.api_glue_cloc_singleton
  MultidimGlueApi.api_glue_cloc_of_var
  MultidimGlueApi.api_glue_cloc_bases
  MultidimGlueApi.api_glue_cloc_to_singleton
  MultidimGlueApi.api_glue_cloc_is_singleton
  MultidimGlueApi.api_glue_cloc_to_singleton_var
  MultidimGlueApi.api_glue_cloc_references
  MultidimGlueApi.api_glue_cloc_append_offset_checked
  MultidimGlueApi.api_glue_cloc_of_lval_var
  MultidimGlueApi.api_glue_cloc_of_lval_mem
  MultidimGlueApi.api_glue_mk_cm_hc
  MultidimGlueApi.api_glue_ps_empty
  MultidimGlueApi.api_glue_ps_add_hc
  MultidimGlueApi.api_glue_mem_vars
  MultidimGlueApi.api_glue_cm_top
  MultidimGlueApi.api_glue_cm_is_empty
  MultidimGlueApi.api_glue_cm_cardinal
  MultidimGlueApi.api_glue_cm_find_mem
  MultidimGlueApi.api_glue_cm_find_refs
  MultidimGlueApi.api_glue_cm_add_references
  MultidimGlueApi.api_glue_cm_add_references_hc
  MultidimGlueApi.api_glue_cm_write_base
  MultidimGlueApi.api_glue_cm_write_base_hc
  MultidimGlueApi.api_glue_cm_update_var_references
  MultidimGlueApi.api_glue_cm_update_var_references_hc
  MultidimGlueApi.api_glue_cm_update_references
  MultidimGlueApi.api_glue_cm_update_references_hc
  MultidimGlueApi.api_glue_cm_get
  MultidimGlueApi.api_glue_cm_extract
  MultidimGlueApi.api_glue_cm_set
  MultidimGlueApi.api_glue_cm_set_hc
  MultidimGlueApi.api_glue_cm_replace
  MultidimGlueApi.api_glue_cm_replace_hc
  MultidimGlueApi.api_glue_cm_erase
  MultidimGlueApi.api_glue_cm_erase_hc
  MultidimGlueApi.api_glue_cm_reinforce
  MultidimGlueApi.api_glue_cm_reinforce_hc
  MultidimGlueApi.api_glue_cm_segmentation_hint
  MultidimGlueApi.api_glue_cm_segmentation_hint_hc
  MultidimGlueApi.api_glue_cm_remove
  MultidimGlueApi.api_glue_cm_remove_hc
  MultidimGlueApi.api_glue_cm_set_tracking
  MultidimGlueApi.api_glue_cm_set_tracking_hc
  MultidimGlueApi.api_glue_cm_filter_ps_hc
  MultidimGlueApi.api_glue_cm_is_included
  MultidimGlueApi.api_glue_cm_is_included_hc
  MultidimGlueApi.api_glue_cm_join
  MultidimGlueApi.api_glue_cm_join_hc
  MultidimGlueApi.api_glue_cm_widen
  MultidimGlueApi.api_glue_cm_widen_hc
  MultidimGlueApi.api_glue_cm_narrow
  MultidimGlueApi.api_glue_cm_narrow_hc
  MultidimGlueApi.api_glue_cm_overwrite
  MultidimGlueApi.api_glue_cm_overwrite_hc
  MultidimGlueApi.api_glue_cm_overwrite_ps_hc
  MultidimGlueApi.api_glue_dom_assign
  MultidimGlueApi.api_glue_dom_assign_hc
  MultidimGlueApi.api_glue_dom_assume
  MultidimGlueApi.api_glue_dom_assume_hc
  MultidimGlueApi.api_glue_dom_start_call
  MultidimGlueApi.api_glue_dom_start_call_hc
  MultidimGlueApi.api_glue_dom_finalize_call
  MultidimGlueApi.api_glue_dom_finalize_call_hc
  MultidimGlueApi.api_glue_dom_enter_scope
  MultidimGlueApi.api_glue_dom_enter_scope_hc
  MultidimGlueApi.api_glue_dom_leave_scope
  MultidimGlueApi.api_glue_dom_leave_scope_hc
  MultidimGlueApi.api_glue_dom_array_partition
  MultidimGlueApi.api_glue_dom_array_partition_hc
  MultidimGlueApi.api_glue_dom_eva_domain_scope
  MultidimGlueApi.api_glue_dom_eva_domain_scope_hc
  MultidimGlueApi.api_glue_dom_memexec_reuse
  MultidimGlueApi.api_glue_dom_memexec_reuse_hc
  MultidimGlueApi.api_glue_cexp_bound_bounds
  MultidimGlueApi.api_glue_cexp_aoffset_of_raw
  MultidimGlueApi.api_glue_cexp_bits_pts
  MultidimGlueApi.api_glue_cexp_cloc_of_var_raw
  MultidimGlueApi.api_glue_cexp_cloc_of_mem_raw
  MultidimGlueApi.api_glue_cexp_cloc_of_bases
  MultidimGlueApi.api_glue_cexp_extract_lval
  MultidimGlueApi.api_glue_cexp_assume_step_hc
  MultidimGlueApi.api_glue_cexp_assign_hc
  MultidimGlueApi.api_glue_cexp_start_call_hc
  MultidimGlueApi.api_glue_cexp_finalize_call_hc
  MultidimGlueApi.api_glue_cexp_logic_assign_hc
  MultidimGlueApi.api_glue_cexp_init_var_hc
  MultidimGlueApi.api_glue_cexp_init_var_type_hc
  MultidimGlueApi.api_glue_cm_join_fast_hc
  MultidimGlueApi.api_glue_cm_widen_fast_hc
  MultidimGlueApi.api_glue_cm_narrow_fast_hc
  MultidimGlueApi.api_glue_cexp_cloc_of_mem_raw_opt
  MultidimGlueApi.api_glue_cexp_assume_step_hc_fold
  MultidimGlueApi.api_glue_cexp_assign_hc_after_steps
  MultidimGlueApi.api_glue_dom_acsl_extension_hc.
