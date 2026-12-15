(** Extraction for the differential harness (diff/): the values of Extract.v that
    Frama-C names, together with the operations only the harness runs, in one module
    so that they share their types. Frama-C links equality_core_rocq.ml only. The
    directives below are those of Extract.v (verify.sh gate 4 checks that both files
    state the same directives and that every definition of equality_core_rocq.{ml,mli}
    appears in equality_diff_rocq.{ml,mli}). This file states no theorem and audits
    no assumption: the axiom audit is in Extract.v. *)

From Stdlib Require Extraction.
From Stdlib Require Import ExtrOcamlBasic.
From Stdlib Require Import ZArith.
From Corelib Require BinNums.PosDef BinNums.NatDef BinNums.IntDef.
From IvalVerified Require Import IvalSpec.
From EqualityVerified Require Import
  EqTypes EqPartition EqDomain EqCexp EqApi EqCompCertBridge NegativeWitnesses.

(** ========================================================================= *)
(** Native OCaml 5.5.2 + Zarith extraction directives (no float shim).        *)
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
Extract Inlined Constant Z.double => "Zarith_shim.z_double".
Extract Inlined Constant IvalSpec.ediv_eucl => "Zarith_shim.z_ediv".
Extract Inlined Constant IvalSpec.erem_eucl => "Zarith_shim.z_erem".

(* Prune unreachable Stdlib Z/Pos/N internal helpers. *)
Extract Inlined Constant Z.succ_double => "Zarith_shim.z_succ_double".
Extract Inlined Constant Z.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant Z.pos_sub => "Zarith_shim.z_sub".
Extract Inlined Constant Z.pow_pos => "Zarith_shim.z_pow".
Extract Inlined Constant Z.compare => "Zarith_shim.z_compare".
Extract Inlined Constant Z.of_N => "(fun x -> x)".
Extract Inlined Constant Z.to_pos => "(fun x -> Zarith_shim.z_max Zarith_shim.z_one x)".
Extract Inlined Constant Z.to_N => "(fun x -> Zarith_shim.z_max Zarith_shim.z_zero x)".
Extract Inlined Constant Z.abs_N => "Zarith_shim.z_abs".
Extract Inlined Constant Z.div_eucl => "Zarith_shim.z_fdiv_rem".
Extract Inlined Constant Z.quotrem => "Zarith_shim.z_quot_rem".
Extract Inlined Constant Z.div2 => "(fun a -> Zarith_shim.z_shiftr a Zarith_shim.z_one)".
Extract Inlined Constant BinPos.Pos.gcd => "Zarith_shim.z_gcd".
Extract Inlined Constant BinPos.Pos.size => "(fun p -> Zarith_shim.z_succ (Zarith_shim.z_log2 p))".
Extract Inlined Constant BinPos.Pos.succ => "Zarith_shim.z_succ".
Extract Inlined Constant BinPos.Pos.pred_double => "Zarith_shim.z_pred_double".
Extract Inlined Constant BinPos.Pos.sub => "(fun a b -> Zarith_shim.z_max Zarith_shim.z_one (Zarith_shim.z_sub a b))".
Extract Inlined Constant BinPos.Pos.compare => "Zarith_shim.z_compare".
Extract Inlined Constant BinPos.Pos.eqb => "Zarith_shim.z_eqb".
Extract Inlined Constant BinPos.Pos.ltb => "Zarith_shim.z_ltb".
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
Extract Inlined Constant BinPos.Pos.mul => "Zarith_shim.z_mul".
Extract Inlined Constant BinPos.Pos.leb => "Zarith_shim.z_leb".
Extract Inlined Constant Corelib.BinNums.PosDef.Pos.leb => "Zarith_shim.z_leb".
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
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.max => "Stdlib.max".

(* EQUALITY_DIFF: the 138 EqApi operations the differential harness runs, and the
   seven other roots of Extract.v (EqTypes.unop_tag, EqTypes.binop_tag,
   IntIntervals.insert_itv, IntIntervals.itv_of_list, MemoryZone.z_bottom,
   MemoryZone.z_top, MemoryZone.z_join), so that every root of Extract.v is a root
   here (145 roots). *)
Extraction "equality_diff_rocq.ml"
  EqTypes.unop_tag
  EqTypes.binop_tag
  IntIntervals.insert_itv
  IntIntervals.itv_of_list
  MemoryZone.z_bottom
  MemoryZone.z_top
  MemoryZone.z_join
  EqApi.api_ty_int
  EqApi.api_ty_float
  EqApi.api_ty_ptr
  EqApi.api_econst_int
  EqApi.api_econst_float
  EqApi.api_elvar
  EqApi.api_elmem
  EqApi.api_eaddrof
  EqApi.api_eunop
  EqApi.api_ebinop
  EqApi.api_ecast
  EqApi.api_is_lval
  EqApi.api_expr_ty
  EqApi.api_expr_height
  EqApi.api_expr_is_volatile
  EqApi.api_scalar_ty_cmp
  EqApi.api_scalar_ty_eqb
  EqApi.api_sym_expr_cmp
  EqApi.api_sym_expr_eqb
  EqApi.api_sym_expr_hash
  EqApi.api_zone_eqb
  EqApi.api_ieee_neg_zero
  EqApi.api_ieee_is_nan
  EqApi.api_ieee_is_zero
  EqApi.api_cval_c99_eq
  EqApi.api_eq_hc_default
  EqApi.api_mk_eq_hc_hooks
  EqApi.api_dep_empty
  EqApi.api_dep_bindings
  EqApi.api_dep_find
  EqApi.api_dep_add
  EqApi.api_dep_add_hc
  EqApi.api_dep_remove
  EqApi.api_dep_remove_hc
  EqApi.api_dep_join
  EqApi.api_dep_join_hc
  EqApi.api_expr_deps
  EqApi.api_eq_pair
  EqApi.api_eq_mem
  EqApi.api_eq_add
  EqApi.api_eq_remove
  EqApi.api_eq_union
  EqApi.api_eq_inter
  EqApi.api_eq_intersects
  EqApi.api_eq_subset
  EqApi.api_eq_equal
  EqApi.api_eq_filter
  EqApi.api_eq_choose
  EqApi.api_eq_cardinal
  EqApi.api_eqs_empty
  EqApi.api_eqs_is_empty
  EqApi.api_eqs_find
  EqApi.api_eqs_contains
  EqApi.api_eqs_mem
  EqApi.api_eqs_classes
  EqApi.api_eqs_unite
  EqApi.api_eqs_unite_hc
  EqApi.api_eqs_union
  EqApi.api_eqs_union_hc
  EqApi.api_eqs_inter
  EqApi.api_eqs_inter_hc
  EqApi.api_eqs_subset
  EqApi.api_eqs_subset_fast
  EqApi.api_eqs_equal
  EqApi.api_eqs_equal_fast
  EqApi.api_eqs_remove_expr
  EqApi.api_eqs_remove_expr_hc
  EqApi.api_eqs_filter_exprs
  EqApi.api_eqs_filter_exprs_hc
  EqApi.api_eqs_kill_zone
  EqApi.api_eqs_kill_zone_hc
  EqApi.api_rev_empty
  EqApi.api_rev_build
  EqApi.api_rev_build_hc
  EqApi.api_eqs_kill_zone_indexed
  EqApi.api_eqs_kill_zone_indexed_hc
  EqApi.api_eqs_cardinal
  EqApi.api_eqs_choose
  EqApi.api_state_make
  EqApi.api_state_eqs
  EqApi.api_state_deps
  EqApi.api_state_modified
  EqApi.api_state_rev
  EqApi.api_eqd_empty
  EqApi.api_eqd_top
  EqApi.api_eqd_prune_empty_deps
  EqApi.api_eqd_add_dep
  EqApi.api_eqd_add_dep_hc
  EqApi.api_eqd_is_included
  EqApi.api_eqd_is_included_hc
  EqApi.api_eqd_join
  EqApi.api_eqd_join_hc
  EqApi.api_eqd_widen
  EqApi.api_eqd_widen_hc
  EqApi.api_eqd_narrow
  EqApi.api_eqd_narrow_hc
  EqApi.api_eqd_concat
  EqApi.api_eqd_concat_hc
  EqApi.api_eqd_kill_zone
  EqApi.api_eqd_kill_zone_hc
  EqApi.api_eqd_assign
  EqApi.api_eqd_assign_hc
  EqApi.api_eqd_assume_eq
  EqApi.api_eqd_assume_eq_hc
  EqApi.api_eqd_find_equivalents
  EqApi.api_eqd_substitute
  EqApi.api_eqd_enter_scope
  EqApi.api_eqd_enter_scope_hc
  EqApi.api_eqd_leave_scope
  EqApi.api_eqd_leave_scope_hc
  EqApi.api_eqd_start_call
  EqApi.api_eqd_start_call_hc
  EqApi.api_eqd_finalize_call
  EqApi.api_eqd_finalize_call_hc
  EqApi.api_eqd_start_recursive_call
  EqApi.api_eqd_start_recursive_call_hc
  EqApi.api_eqd_finalize_recursive_call
  EqApi.api_eqd_finalize_recursive_call_hc
  EqApi.api_eqd_relate
  EqApi.api_eq_sentinel
  EqApi.api_eq_zone_of_vars
  EqApi.api_eq_encode_cexp
  EqApi.api_eq_encode_clval
  EqApi.api_eq_register_deps
  EqApi.api_eq_register_deps_hc
  EqApi.api_eqd_kill_zone_upstream
  EqApi.api_eqd_leave_scope_upstream
  EqApi.api_eqd_finalize_call_upstream
  EqApi.api_eqd_finalize_recursive_call_upstream
  EqApi.api_eqs_union_upstream
  EqApi.api_eqs_choose_upstream
  EqApi.api_eqd_join_fast_hc
  EqApi.api_eqd_widen_fast_hc
  EqApi.api_eqd_narrow_fast_hc
  EqApi.api_eqd_kill_prune_hc
  EqApi.api_eqd_enter_scope_fast_hc
  EqApi.api_eqd_leave_scope_fast_hc
  EqApi.api_eqd_assume_eq_hc_opt.
