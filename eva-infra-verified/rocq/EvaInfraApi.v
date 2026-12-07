(** * EvaInfraApi: flat OCaml-extraction API for [EvaInfra_core].

    Exposes pure [Z]/[bool]/ADT operations for every verified and [_upstream]
    function across [EvaAstSpec], [EvaAutomata], [EvalTypWiden],
    [ResultsQueries], and [BuiltinsDispatch], with zero [Prop], zero [R],
    and zero CompCert types in the extracted interface. *)

From Stdlib Require Import ZArith List Bool Lia.
From EvaInfraVerified Require Import
  EvaAstSpec EvaAutomata EvalTypWiden ResultsQueries BuiltinsDispatch.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Eva_ast API (lowering, typing, normalize_condition, const_fold) *)
(** ========================================================================= *)

Definition api_rel_of_code (c : Z) : eva_rel :=
  if Z.eqb c 0 then RLt
  else if Z.eqb c 1 then RLe
  else if Z.eqb c 2 then RGt
  else if Z.eqb c 3 then RGe
  else if Z.eqb c 4 then REq
  else RNe.

Definition api_rel_to_code (r : eva_rel) : Z :=
  match r with
  | RLt => 0 | RLe => 1 | RGt => 2 | RGe => 3 | REq => 4 | RNe => 5
  end.

Definition api_invert_relation (code : Z) : Z :=
  api_rel_to_code (invert_relation (api_rel_of_code code)).

(** Evaluate [normalize_condition] (upstream vs verified) on a floating-point
    comparison [x rel y] where [x_is_nan]/[y_is_nan] indicate IEEE 754 NaN. *)
Definition api_eval_norm_float_cond_upstream
  (rel_code : Z) (positive : bool)
  (x_is_nan : bool) (xv : Z) (y_is_nan : bool) (yv : Z) : option bool :=
  let r := api_rel_of_code rel_code in
  let e1 := mk_exp (ENLval (LVVar 1 c_double_typ)) in
  let e2 := mk_exp (ENLval (LVVar 2 c_double_typ)) in
  let cmp := mk_exp (ENBinOp (BRel r) e1 e2 c_int_typ) in
  let norm := normalize_condition_upstream cmp positive in
  let env := fun id =>
    if Z.eqb id 1 then (if x_is_nan then FNaN else FReal xv)
    else (if y_is_nan then FNaN else FReal yv) in
  eval_fcond env norm.

Definition api_eval_norm_float_cond
  (rel_code : Z) (positive : bool)
  (x_is_nan : bool) (xv : Z) (y_is_nan : bool) (yv : Z) : option bool :=
  let r := api_rel_of_code rel_code in
  let e1 := mk_exp (ENLval (LVVar 1 c_double_typ)) in
  let e2 := mk_exp (ENLval (LVVar 2 c_double_typ)) in
  let cmp := mk_exp (ENBinOp (BRel r) e1 e2 c_int_typ) in
  let norm := normalize_condition cmp positive in
  let env := fun id =>
    if Z.eqb id 1 then (if x_is_nan then FNaN else FReal xv)
    else (if y_is_nan then FNaN else FReal yv) in
  eval_fcond env norm.

(** Constant-folding [LAnd]/[LOr] and [int64 -> float] rounding. *)
Definition api_const_fold_land_val_upstream (v1 v2 : Z) : Z * bool :=
  let e1 := mk_exp (ENConst (ECInt v1 (IInt 32 true))) in
  let e2 := mk_exp (ENCast (CTPtr 4 quals_none) (mk_exp (ENConst (ECInt v2 (IInt 32 true))))) in
  let res := const_fold_land_lor_upstream BLAnd e1 e2 in
  (match to_integer res with Some v => v | None => -1 end,
   ctyp_eqb (exp_typ res) c_int_typ).

Definition api_const_fold_land_val (v1 v2 : Z) : Z * bool :=
  let e1 := mk_exp (ENConst (ECInt v1 (IInt 32 true))) in
  let e2 := mk_exp (ENCast (CTPtr 4 quals_none) (mk_exp (ENConst (ECInt v2 (IInt 32 true))))) in
  let res := const_fold_land_lor BLAnd e1 e2 in
  (match to_integer res with Some v => v | None => -1 end,
   ctyp_eqb (exp_typ res) c_int_typ).

Definition api_int_to_f32_double_upstream (n : Z) : Z :=
  int_to_f32_double_upstream n.

Definition api_int_to_f32_single (n : Z) : Z :=
  int_to_f32_single n.

(** [Build.field] on typedef-ed struct and [Build.lval] qualifier stripping. *)
Definition api_build_field_typedef_upstream (cid fd_cid : Z) : bool :=
  let lv := LVVar 1 (CTNamed 10 (CTComp cid quals_none) quals_none) in
  let fd := mk_field_desc 1 fd_cid c_int_typ in
  match build_field_upstream lv fd with Some _ => true | None => false end.

Definition api_build_field_typedef (cid fd_cid : Z) : bool :=
  let lv := LVVar 1 (CTNamed 10 (CTComp cid quals_none) quals_none) in
  let fd := mk_field_desc 1 fd_cid c_int_typ in
  match build_field lv fd with Some _ => true | None => false end.

Definition api_build_lval_const_typ_match_upstream : bool :=
  let lv := LVVar 1 (CTInt (IInt 32 true) quals_const) in
  ctyp_eqb (exp_typ (build_lval_upstream lv)) (exp_typ (mk_exp (ENLval lv))).

Definition api_build_lval_const_typ_match : bool :=
  let lv := LVVar 1 (CTInt (IInt 32 true) quals_const) in
  ctyp_eqb (exp_typ (build_lval lv)) (exp_typ (mk_exp (ENLval lv))).

(** ========================================================================= *)
(** Section 2: Eva_automata API                                               *)
(** ========================================================================= *)

Definition api_wto_priority_upstream (is_loop_head : bool) (has_stmt : bool) : Z :=
  let v := mk_vertex 1 (if has_stmt then Some 1 else None)
             (if is_loop_head then VLoopHead 1 else VNoneInfo) [] in
  wto_priority_upstream v.

Definition api_wto_priority (is_loop_head : bool) (has_stmt : bool) : Z :=
  let v := mk_vertex 1 (if has_stmt then Some 1 else None)
             (if is_loop_head then VLoopHead 1 else VNoneInfo) [] in
  wto_priority v.

Definition api_is_back_edge (src_idx : list Z) (dst_key : Z) (dst_idx : list Z) : bool :=
  let src := mk_vertex 0 None VNoneInfo src_idx in
  let dst := mk_vertex dst_key None VNoneInfo dst_idx in
  is_back_edge src dst.

Definition api_wto_index_diff (idx1 idx2 : list Z) : list Z * list Z :=
  let v1 := mk_vertex 1 None VNoneInfo idx1 in
  let v2 := mk_vertex 2 None VNoneInfo idx2 in
  wto_index_diff v1 v2.

Definition api_loop_stmt (is_loop_head : bool) (loop_sid : Z) (start_of : option Z) : option Z :=
  let v := mk_vertex 1 start_of (if is_loop_head then VLoopHead loop_sid else VNoneInfo) [] in
  loop_stmt v.

(** ========================================================================= *)
(** Section 3: Eval_typ, Widen, and Eva_annotations API                       *)
(** ========================================================================= *)

Definition api_range_lower_bound_opt (bits : Z) (signed : bool) : option Z :=
  range_lower_bound_opt (mk_integer_range bits signed).

Definition api_range_upper_bound_opt (bits : Z) (signed : bool) : option Z :=
  range_upper_bound_opt (mk_integer_range bits signed).

Definition api_range_inclusion (b1 : Z) (s1 : bool) (b2 : Z) (s2 : bool) : bool :=
  range_inclusion (mk_integer_range b1 s1) (mk_integer_range b2 s2).

Definition api_ik_attrs_range_upstream (base_bits : Z) (signed : bool) (bf : option Z) : Z :=
  i_bits (ik_attrs_range_upstream (IInt base_bits signed) bf).

Definition api_ik_attrs_range (base_bits : Z) (signed : bool) (bf : option Z) : option Z :=
  match ik_attrs_range (IInt base_bits signed) bf with
  | Some r => Some (i_bits r)
  | None => None
  end.

Definition api_need_cast_ptr_upstream (dst_align src_align : Z) : bool :=
  need_cast_upstream (CTPtr dst_align quals_none) (CTPtr src_align quals_none).

Definition api_need_cast_ptr (dst_align src_align : Z) : bool :=
  need_cast (CTPtr dst_align quals_none) (CTPtr src_align quals_none).

Definition api_need_cast_ulong_to_ptr_upstream (dst_align : Z) : bool :=
  need_cast_upstream (CTPtr dst_align quals_none) (CTInt (IInt 64 false) quals_none).

Definition api_need_cast_ulong_to_ptr (dst_align : Z) : bool :=
  need_cast (CTPtr dst_align quals_none) (CTInt (IInt 64 false) quals_none).

Definition api_compatible_functions_nonfun_safe (arg_count : Z) : list Z :=
  compatible_functions CTVoid arg_count [(1, CTFun 0 0 false)].

Definition api_insert_sorted_z (x : Z) (l : list Z) : list Z :=
  insert_sorted_Z x l.

Definition api_next_upper_threshold (bound : Z) (hints : list Z) : option Z :=
  next_upper_threshold bound hints.

Definition api_dynamic_bases_top_upstream : option (list Z) :=
  dynamic_bases_of_lval_upstream ABTop.

Definition api_dynamic_bases_top : list Z :=
  dynamic_bases_of_lval ABTop.

Definition api_split_roundtrip_str0_is_cases_upstream : bool :=
  match import_split_upstream (export_split_upstream (STTermStr 0)) with
  | STConditionalCases => true
  | _ => false
  end.

Definition api_split_roundtrip_str0_is_cases : bool :=
  match import_split (export_split (STTermStr 0)) with
  | STConditionalCases => true
  | _ => false
  end.

(** ========================================================================= *)
(** Section 4: Results, Eva_results, Red_statuses, and Cvalue_queries API     *)
(** ========================================================================= *)

Definition api_res_top_is_empty_upstream : bool :=
  res_is_empty_upstream (ReqPoint (@PSTop Z) None).

Definition api_res_top_is_empty : bool :=
  res_is_empty (ReqPoint (@PSTop Z) None).

Definition api_res_cvalue_is_empty_upstream : bool :=
  res_is_empty_upstream (ReqCvalue false 0).

Definition api_res_cvalue_is_empty : bool :=
  res_is_empty (ReqCvalue false 0).

Definition api_res_by_callstack_cvalue_upstream : option (list (Z * Z)) :=
  res_by_callstack_upstream (ReqCvalue false 0).

Definition api_res_by_callstack_cvalue : list (Z * Z) :=
  res_by_callstack (ReqCvalue false 0).

Definition api_res_eval_bot_is_bottom_upstream : bool :=
  res_is_bottom_upstream (RConsolidated (@EBot Z)).

Definition api_res_eval_bot_is_bottom : bool :=
  res_is_bottom (RConsolidated (@EBot Z)).

Definition api_res_callee_upstream (fid req_args : Z) : list Z :=
  callee_upstream (inl [(fid, req_args)]).

Definition api_res_callee (arg_count fid req_args : Z) : option (list Z) :=
  match callee_verified arg_count (inl [(fid, req_args)]) with
  | inl l => Some l
  | inr _ => None
  end.

(** Returns true iff a [Valid_but_dead] property remains [Valid_but_dead]
    after round-tripping through [get_results]/[set_results]. *)
Definition api_eva_results_preserves_dead_upstream : bool :=
  let dead := mk_prop_entry 1 PETrue false in
  match eva_results_roundtrip_upstream [dead] with
  | [e] =>
    match consolidate_prop e with PCValidButDead => true | _ => false end
  | _ => false
  end.

Definition api_eva_results_preserves_dead : bool :=
  let dead := mk_prop_entry 1 PETrue false in
  match eva_results_roundtrip [dead] with
  | [e] =>
    match consolidate_prop e with PCValidButDead => true | _ => false end
  | _ => false
  end.

Definition api_red_kglobal_is_red_upstream (entry pid : Z) : bool :=
  red_is_red_upstream entry (KStmt entry) pid (add_red KGlobal pid []).

Definition api_red_kglobal_is_red (entry pid : Z) : bool :=
  red_is_red entry (KStmt entry) pid (add_red KGlobal pid []).

Definition api_backward_padded_struct_upstream (target : Z) : list Z :=
  let s0 := [Some 1; None; None; None; Some 2] in
  let s1 := [Some 3; None; None; None; Some 4] in
  backward_location_upstream false [(0, s0); (1, s1)] [target].

Definition api_backward_padded_struct (target : Z) : list Z :=
  let s0 := [Some 1; None; None; None; Some 2] in
  let s1 := [Some 3; None; None; None; Some 4] in
  backward_location false [(0, s0); (1, s1)] [target].

(** ========================================================================= *)
(** Section 5: Builtins and Builtins_misc API                                 *)
(** ========================================================================= *)

Definition api_inconsistent_typedef_fn_upstream (ret arity : Z) : option bool :=
  inconsistent_builtin_typ_upstream
    (CTNamed 1 (CTFun ret arity false) quals_none)
    (mk_builtin_sig ret arity false).

Definition api_inconsistent_typedef_fn (ret arity : Z) : bool :=
  inconsistent_builtin_typ
    (CTNamed 1 (CTFun ret arity false) quals_none)
    (mk_builtin_sig ret arity false).

Definition api_dispatch_extra_args_ok_upstream (expected : Z) (formals rest : list Z) : bool :=
  match dispatch_args_upstream expected false formals rest with
  | DOk _ => true
  | DAbortInvalidArgs _ _ => false
  end.

Definition api_dispatch_extra_args_ok (expected : Z) (formals rest : list Z) : bool :=
  match dispatch_args expected false formals rest with
  | DOk _ => true
  | DAbortInvalidArgs _ _ => false
  end.

Definition api_result_preserves_clobbered_upstream (clob_base : Z) : list Z :=
  let post := mk_cval_state true None [clob_base] in
  match process_result_upstream post (BResult [0]) with
  | s :: _ => cs_clobbered s
  | [] => []
  end.

Definition api_result_preserves_clobbered (clob_base : Z) : list Z :=
  let post := mk_cval_state true None [clob_base] in
  match process_result post (BResult [0]) with
  | s :: _ => cs_clobbered s
  | [] => []
  end.

Definition api_assert_verdict_code (v : assert_verdict) : Z :=
  match v with
  | AVTrue => 0
  | AVUnknown => 1
  | AVFalseBottom => 2
  | AVTypeError => 3
  | AVFatalCrash => 4
  end.

Definition api_assert_arg_of_code (c : Z) : assert_arg :=
  if Z.eqb c 0 then AABottom
  else if Z.eqb c 1 then AAZero
  else if Z.eqb c 2 then AAMayZero true
  else AANonZero.

Definition api_frama_c_assert_upstream (is_scalar : bool) (arg_code : Z) : Z :=
  api_assert_verdict_code (frama_c_assert_upstream is_scalar (api_assert_arg_of_code arg_code)).

Definition api_frama_c_assert (is_scalar : bool) (arg_code : Z) : Z :=
  api_assert_verdict_code (frama_c_assert is_scalar (api_assert_arg_of_code arg_code)).

Definition api_abstract_cardinal_range (lo hi : Z) : Z :=
  abstract_cardinal (AQVIntRange lo hi).

Definition api_abstract_min_range (lo hi : Z) : option Z :=
  abstract_min (AQVIntRange lo hi).

Definition api_abstract_max_range (lo hi : Z) : option Z :=
  abstract_max (AQVIntRange lo hi).

(** Sanity theorems on the API boundary. *)
Theorem api_invert_relation_involutive : forall c,
  0 <= c <= 5 ->
  api_invert_relation (api_invert_relation c) = c.
Proof.
  intros c Hc.
  assert (Hcases : c = 0 \/ c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5) by lia.
  destruct Hcases as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity.
Qed.

Theorem api_verified_vs_upstream_clobbered : forall b,
  api_result_preserves_clobbered b = [b] /\
  api_result_preserves_clobbered_upstream b = [].
Proof. intros b; split; reflexivity. Qed.

Theorem api_verified_assert_never_crashes : forall is_scalar c,
  api_frama_c_assert is_scalar c <> 4.
Proof.
  intros [] c; unfold api_frama_c_assert;
    destruct (api_assert_arg_of_code c); simpl; lia.
Qed.
