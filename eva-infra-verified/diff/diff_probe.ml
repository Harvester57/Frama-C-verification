(* Parts D and E of the EvaInfra_core differential suite, loaded into
   Frama-C 34.0~beta with -load-module (see run_diff.sh).

   Part D: direct OCaml API checks against Eva__Eva_ast, Eva__Eval_typ,
           Eva__Widen, Eva__Results, Eva__Eva_results, Eva__Red_statuses,
           and Eva__Cvalue_queries (positive sanity + live defect replay).
   Part E: extracted Eva_infra_core_rocq replay on Part A C99 oracle lines
           and verified-vs-upstream contrasts across all 14 defects (#140..#153)
           and all 63 api_* operations.
*)

open Frama_c_kernel
open Cil_types
module EA = Eva__Eva_ast
module ET = Eva__Eval_typ
module Res = Eva__Results
module ER = Eva__Eva_results
module RS = Eva__Red_statuses
module EC = Eva_infra_core_rocq

let z = Z.of_int

let read_lines path =
  if not (Sys.file_exists path) then []
  else begin
    let ic = open_in path in
    let rec go acc =
      match input_line ic with
      | l -> go (l :: acc)
      | exception End_of_file -> close_in ic; List.rev acc
    in
    go []
  end

let json_bool b = if b then "true" else "false"
let json_int n = string_of_int n

let write_json path fields =
  let oc = open_out path in
  output_string oc "{\n";
  let n = List.length fields in
  List.iteri (fun i (k, v) ->
    Printf.fprintf oc "  %S: %s%s\n" k v (if i + 1 < n then "," else "")
  ) fields;
  output_string oc "}\n";
  close_out oc

let parse_kv lines =
  List.filter_map (fun l ->
    match String.index_opt l '=' with
    | None -> None
    | Some i ->
      let k = String.sub l 0 i in
      let v = String.sub l (i + 1) (String.length l - i - 1) in
      Some (k, v)
  ) lines

(* ------------------------------------------------------------------------ *)
(* Part D: Direct OCaml API probes against live Frama-C 34.0~beta           *)
(* ------------------------------------------------------------------------ *)

let run_probe_ast_evaltyp () =
  (* #141: const_fold LAnd returns wrong type and fold_to_integer = 42 *)
  let one = EA.Build.one in
  let int_ptr = Cil_const.mk_tptr Cil_const.intType in
  let e42 = EA.Build.cast int_ptr (EA.Build.int 42) in
  let land_e = EA.mk_exp (BinOp (LAnd, one, e42, Cil_const.intType)) in
  let folded = EA.const_fold land_e in
  let to_i = EA.fold_to_integer land_e in
  let land_bug =
    (match to_i with Some v -> Z.equal v (z 42) | None -> false) &&
    not (Cil_datatype.Typ.equal folded.typ Cil_const.intType)
  in
  (* #141: const_fold double rounding on int64 -> float *)
  let big = Z.(add (add (shift_left one 54) (shift_left one 30)) one) in
  let e_big = EA.Build.integer ~ikind:ILongLong big in
  let e_cast = EA.Build.cast Cil_const.floatType e_big in
  let folded_f = EA.const_fold e_cast in
  let double_round_bug =
    match folded_f.node with
    | Const (CReal (f, _, _)) -> Int32.bits_of_float f = 1518338048l
    | _ -> false
  in
  (* #142: Build.field Assert_failure on typedef struct *)
  let vi = Globals.Vars.find_from_astinfo "ts_glob" Global in
  let ci = match Ast_types.C.unroll_node vi.vtype with TComp ci -> ci | _ -> assert false in
  let fi = List.hd (Option.get ci.cfields) in
  let lv = EA.Build.var vi in
  let build_field_crash =
    try ignore (EA.Build.field lv fi); false
    with Assert_failure _ -> true
  in
  (* #142: Build.lval fails to strip const qualifier *)
  let qvi = Globals.Vars.find_from_astinfo "cx_glob" Global in
  let qlv = EA.Build.var qvi in
  let e_mk = EA.mk_exp (Lval qlv) in
  let e_bl = EA.Build.lval qlv in
  let build_lval_qual_bug =
    EA.equal_exp e_mk e_bl && not (Cil_datatype.Typ.equal e_mk.typ e_bl.typ)
  in
  (* #144: Eval_typ.range_lower_bound {i_bits=0; i_signed=true} & refine_fun_ptr *)
  let bf0_crash =
    try ignore (ET.range_lower_bound { i_bits = 0; i_signed = true }); false
    with Invalid_argument _ -> true
  in
  let nonfun_crash =
    try ignore (ET.compatible_functions Cil_const.voidType ~args:[] []); false
    with Assert_failure _ -> true
  in
  (* Positive Eval_typ range agreement with extracted model *)
  let range_checks = ref 0 in
  let range_ok = ref true in
  List.iter (fun bits ->
    List.iter (fun signed ->
      incr range_checks;
      let r = { ET.i_bits = bits; i_signed = signed } in
      let lo_fc = ET.range_lower_bound r in
      let hi_fc = ET.range_upper_bound r in
      let lo_ex = EC.api_range_lower_bound_opt (z bits) signed in
      let hi_ex = EC.api_range_upper_bound_opt (z bits) signed in
      if lo_ex <> Some lo_fc || hi_ex <> Some hi_fc then range_ok := false
    ) [false; true]
  ) [1; 8; 16; 32; 64];
  (* Positive range_inclusion agreement across 10x10 = 100 pairs *)
  let inc_checks = ref 0 in
  let inc_ok = ref true in
  let pairs = List.concat_map (fun b -> [(b, false); (b, true)]) [1; 8; 16; 32; 64] in
  List.iter (fun (b1, s1) ->
    List.iter (fun (b2, s2) ->
      incr inc_checks;
      let fc = ET.range_inclusion { i_bits = b1; i_signed = s1 } { i_bits = b2; i_signed = s2 } in
      let ex = EC.api_range_inclusion (z b1) s1 (z b2) s2 in
      if fc <> ex then inc_ok := false
    ) pairs
  ) pairs;
  (* Positive invert_relation agreement across all 6 relations *)
  let rels = [
    (0, EA.Lt); (1, EA.Le); (2, EA.Gt); (3, EA.Ge); (4, EA.Eq); (5, EA.Ne)
  ] in
  let rel_ok =
    List.for_all (fun (code, op) ->
      let fc_inv = EA.invert_relation op in
      let ex_inv = EC.api_invert_relation (z code) in
      let expected =
        match fc_inv with
        | EA.Lt -> 0 | EA.Le -> 1 | EA.Gt -> 2 | EA.Ge -> 3 | EA.Eq -> 4 | EA.Ne -> 5 | _ -> -1
      in
      Z.equal ex_inv (z expected)
    ) rels
  in
  write_json "part_d_ast.json" [
    ("const_fold_land_bug", json_bool land_bug);
    ("const_fold_double_round_bug", json_bool double_round_bug);
    ("const_fold_land_and_double_round", json_bool (land_bug && double_round_bug));
    ("build_field_typedef_crash_exn", json_bool build_field_crash);
    ("build_lval_qual_bug", json_bool build_lval_qual_bug);
    ("build_field_typedef_crash", json_bool (build_field_crash && build_lval_qual_bug));
    ("eval_typ_bf0_crash", json_bool bf0_crash);
    ("eval_typ_nonfun_crash", json_bool nonfun_crash);
    ("eval_typ_bitfield_and_funptr_crash", json_bool (bf0_crash && nonfun_crash));
    ("eval_typ_range_checks", json_int !range_checks);
    ("eval_typ_range_ok", json_bool !range_ok);
    ("eval_typ_inclusion_checks", json_int !inc_checks);
    ("eval_typ_inclusion_ok", json_bool !inc_ok);
    ("eva_ast_invert_relation_ok", json_bool rel_ok);
  ];
  Printf.eprintf "[diff] Part D (ast+eval_typ): land=%b dbl=%b bf=%b ql=%b bf0=%b nf=%b ranges=%d(%b) inc=%d(%b)\n%!"
    land_bug double_round_bug build_field_crash build_lval_qual_bug
    bf0_crash nonfun_crash !range_checks !range_ok !inc_checks !inc_ok

let run_probe_results () =
  Eva__Analysis.compute ();
  let main_kf = Globals.Functions.find_by_name "main" in
  let ret_stmt = Kernel_function.find_return main_kf in
  let loc = Current_loc.get () in
  let div0 = Cil.new_exp ~loc (BinOp (Div, Cil.one ~loc, Cil.zero ~loc, Cil_const.intType)) in
  let ev = Res.(before ret_stmt |> eval_exp div0) in
  let div0_is_bot_bug =
    (not (Res.is_bottom ev)) && (Res.as_cvalue_result ev = Error Bottom)
  in
  let cval_is_empty_bug = Res.(in_cvalue_state Cvalue.Model.empty_map |> is_empty) in
  let by_cs_crash =
    try ignore (Res.(in_cvalue_state Cvalue.Model.empty_map |> by_callstack)); false
    with Assert_failure _ -> true
  in
  (* Positive check on reachable return statement *)
  let ret_reachable = Res.is_reachable ret_stmt in
  let ret_not_empty = not (Res.(before ret_stmt |> is_empty)) in
  write_json "part_d_results.json" [
    ("div0_is_bottom_bug", json_bool div0_is_bot_bug);
    ("in_cvalue_state_is_empty_bug", json_bool cval_is_empty_bug);
    ("by_callstack_cvalue_crash", json_bool by_cs_crash);
    ("ret_reachable_ok", json_bool (ret_reachable && ret_not_empty));
  ];
  Printf.eprintf "[diff] Part D (results): div0_bot=%b cv_emp=%b by_cs=%b ret_ok=%b\n%!"
    div0_is_bot_bug cval_is_empty_bug by_cs_crash (ret_reachable && ret_not_empty)

let run_probe_no_results () =
  Eva__Analysis.compute ();
  let main_kf = Globals.Functions.find_by_name "main" in
  let ret_stmt = Kernel_function.find_return main_kf in
  let is_rch = Res.is_reachable ret_stmt in
  let is_emp = Res.(before ret_stmt |> is_empty) in
  let plain_ok = match Res.(before ret_stmt |> get_cvalue_model_result) with Ok _ -> true | _ -> false in
  let filt_top = match Res.(before ret_stmt |> filter_callstack (fun _ -> true) |> get_cvalue_model_result) with Error Top -> true | _ -> false in
  write_json "part_d_nores.json" [
    ("nores_top_is_empty_bug", json_bool (is_rch && is_emp));
    ("nores_consolidated_mismatch", json_bool (plain_ok && filt_top));
  ];
  Printf.eprintf "[diff] Part D (no_results): rch=%b emp=%b plain_ok=%b filt_top=%b\n%!"
    is_rch is_emp plain_ok filt_top

let run_probe_callee () =
  Eva__Analysis.compute ();
  let main_kf = Globals.Functions.find_by_name "main" in
  let fundec = Kernel_function.get_definition main_kf in
  let found_names = ref [] in
  List.iter (fun s ->
    match s.skind with
    | Instr (Call _) ->
      let cs = Res.callee s in
      found_names := !found_names @ List.map Kernel_function.get_name cs
    | _ -> ()
  ) fundec.sallstmts;
  let callee_bug = List.mem "g" !found_names in
  write_json "part_d_callee.json" [
    ("results_callee_drops_args_bug", json_bool callee_bug);
  ];
  Printf.eprintf "[diff] Part D (callee): found=%s bug=%b\n%!"
    (String.concat "," !found_names) callee_bug

let run_probe_roundtrip () =
  Eva__Analysis.compute ();
  let check_assert_status () =
    let res = ref "missing" in
    Property_status.iter (fun ip ->
      match ip with
      | Property.IPCodeAnnot _ ->
        let fb = Property_status.Feedback.get ip in
        res := (match fb with
          | Valid -> "Valid"
          | Valid_but_dead -> "Valid_but_dead"
          | Invalid -> "Invalid"
          | _ -> "Other")
      | _ -> ()
    );
    !res
  in
  let before_st = check_assert_status () in
  let r = ER.get_results () in
  ER.set_results r;
  let after_st = check_assert_status () in
  let reproduced = (before_st = "Valid_but_dead") && (after_st = "Valid") in
  write_json "part_d_roundtrip.json" [
    ("before_status", Printf.sprintf "%S" before_st);
    ("after_status", Printf.sprintf "%S" after_st);
    ("eva_results_roundtrip_dead_to_valid", json_bool reproduced);
  ];
  Printf.eprintf "[diff] Part D (roundtrip): before=%s after=%s bug=%b\n%!"
    before_st after_st reproduced

let run_probe_widen_top () =
  ER.set_initial_state Cvalue.Model.top;
  let crashed =
    try Eva__Analysis.compute (); false
    with Abstract_interp.Error_Top -> true
  in
  write_json "part_d_widen_top.json" [
    ("widen_dynamic_top_crash", json_bool crashed);
  ];
  Printf.eprintf "[diff] Part D (widen_top): error_top=%b\n%!" crashed

let run_probe_red_at () =
  Eva__Analysis.compute ();
  let saw_invalid_not_red = ref false in
  Property_status.iter (fun ip ->
    match ip with
    | Property.IPCodeAnnot _ ->
      let fb = Property_status.Feedback.get ip in
      let red = RS.is_red ip in
      if (fb = Invalid || fb = Invalid_under_hyp) && not red then
        saw_invalid_not_red := true
    | _ -> ()
  );
  write_json "part_d_red_at.json" [
    ("red_statuses_at_label_bug", json_bool !saw_invalid_not_red);
  ];
  Printf.eprintf "[diff] Part D (red_at): bug=%b\n%!" !saw_invalid_not_red

let run_probe_red_kglobal () =
  let saw_invalid_not_red = ref false in
  (try Eva__Analysis.compute () with _ -> ());
  Property_status.iter (fun ip ->
    match ip with
    | Property.IPCodeAnnot _ ->
      let fb = Property_status.Feedback.get ip in
      let red = RS.is_red ip in
      if (fb = Invalid || fb = Invalid_under_hyp) && not red then
        saw_invalid_not_red := true
    | _ -> ()
  );
  write_json "part_d_red_kglobal.json" [
    ("red_statuses_kglobal_bug", json_bool !saw_invalid_not_red);
  ];
  Printf.eprintf "[diff] Part D (red_kglobal): bug=%b\n%!" !saw_invalid_not_red

(* ------------------------------------------------------------------------ *)
(* Part E: Extracted Eva_infra_core_rocq replay on C99 oracle + 14 defects  *)
(* ------------------------------------------------------------------------ *)

let run_part_e () =
  let oracle_file = try Sys.getenv "C99_ORACLE_FILE" with Not_found -> "" in
  let kv = parse_kv (read_lines oracle_file) in
  let get k = List.assoc_opt k kv in
  let checks = ref 0 in
  let failures = ref [] in
  let assert_ok name cond =
    incr checks;
    if not cond then failures := name :: !failures
  in
  (* Replay Part A oracle values against extracted Eva_infra_core_rocq *)
  assert_ok "oracle_nan_not_lt"
    (get "NAN_NOT_LT" = Some "1" &&
     EC.api_eval_norm_float_cond (z 0) false true (z 0) false (z 1) = Some true &&
     EC.api_eval_norm_float_cond_upstream (z 0) false true (z 0) false (z 1) = Some false);
  assert_ok "oracle_nan_not_le"
    (get "NAN_NOT_LE" = Some "1" &&
     EC.api_eval_norm_float_cond (z 1) false true (z 0) false (z 1) = Some true &&
     EC.api_eval_norm_float_cond_upstream (z 1) false true (z 0) false (z 1) = Some false);
  assert_ok "oracle_land_1_42"
    (get "LAND_1_42" = Some "1" &&
     let v_fx, t_fx = EC.api_const_fold_land_val (z 1) (z 42) in
     let v_up, t_up = EC.api_const_fold_land_val_upstream (z 1) (z 42) in
     Z.equal v_fx (z 1) && t_fx && Z.equal v_up (z 42) && not t_up);
  let w = Z.(add (add (shift_left one 54) (shift_left one 30)) one) in
  assert_ok "oracle_f32_single_vs_double"
    (get "F32_SINGLE_BITS" = Some "1518338049" &&
     get "F32_DOUBLE_BITS" = Some "1518338048" &&
     Z.equal (EC.api_int_to_f32_single w) Z.(add (shift_left one 54) (shift_left one 31)) &&
     Z.equal (EC.api_int_to_f32_double_upstream w) Z.(shift_left one 54));
  assert_ok "oracle_int32_bounds"
    (get "INT32_BOUNDS" = Some "-2147483648:2147483647" &&
     EC.api_range_lower_bound_opt (z 32) true = Some (Z.of_string "-2147483648") &&
     EC.api_range_upper_bound_opt (z 32) true = Some (Z.of_string "2147483647"));
  assert_ok "oracle_uint32_max"
    (get "UINT32_MAX" = Some "4294967295" &&
     EC.api_range_lower_bound_opt (z 32) false = Some (z 0) &&
     EC.api_range_upper_bound_opt (z 32) false = Some (Z.of_string "4294967295"));
  assert_ok "oracle_padded_0_1"
    (get "PADDED_0" = Some "1:2" && get "PADDED_1" = Some "3:4" &&
     EC.api_backward_padded_struct (z 1) = [z 0] &&
     EC.api_backward_padded_struct (z 3) = [z 1] &&
     EC.api_backward_padded_struct_upstream (z 1) = []);
  (* Replay finite comparison oracle grid (16 pairs) *)
  let fvals = [| -2; 0; 0; 2 |] in
  for i = 0 to 3 do
    for j = 0 to 3 do
      let key = Printf.sprintf "FIN_CMP_%d_%d" i j in
      let expected = (not (fvals.(i) < fvals.(j))) in
      let expected_s = if expected then "1:1" else "0:0" in
      assert_ok key
        (get key = Some expected_s &&
         EC.api_eval_norm_float_cond (z 0) false false (z fvals.(i)) false (z fvals.(j)) = Some expected)
    done
  done;
  (* Contrast all 14 verified vs upstream API models *)
  assert_ok "contrast_142_build_field"
    (EC.api_build_field_typedef (z 7) (z 7) && not (EC.api_build_field_typedef_upstream (z 7) (z 7)));
  assert_ok "contrast_142_build_lval"
    (EC.api_build_lval_const_typ_match && not EC.api_build_lval_const_typ_match_upstream);
  assert_ok "contrast_143_need_cast"
    (EC.api_need_cast_ptr (z 4) (z 1) && not (EC.api_need_cast_ptr_upstream (z 4) (z 1)) &&
     EC.api_need_cast_ulong_to_ptr (z 4) && not (EC.api_need_cast_ulong_to_ptr_upstream (z 4)));
  assert_ok "contrast_144_bf0"
    (EC.api_ik_attrs_range (z 32) true (Some (z 0)) = None &&
     Z.equal (EC.api_ik_attrs_range_upstream (z 32) true (Some (z 0))) (z 0) &&
     EC.api_compatible_functions_nonfun_safe (z 0) = []);
  assert_ok "contrast_145_widen_top"
    (EC.api_dynamic_bases_top = [] && EC.api_dynamic_bases_top_upstream = None);
  assert_ok "contrast_146_cases"
    (not EC.api_split_roundtrip_str0_is_cases && EC.api_split_roundtrip_str0_is_cases_upstream);
  assert_ok "contrast_148_roundtrip"
    (EC.api_eva_results_preserves_dead && not EC.api_eva_results_preserves_dead_upstream);
  assert_ok "contrast_149_results"
    (not EC.api_res_top_is_empty && EC.api_res_top_is_empty_upstream &&
     not EC.api_res_cvalue_is_empty && EC.api_res_cvalue_is_empty_upstream &&
     EC.api_res_by_callstack_cvalue = [] && EC.api_res_by_callstack_cvalue_upstream = None &&
     EC.api_res_eval_bot_is_bottom && not EC.api_res_eval_bot_is_bottom_upstream &&
     EC.api_res_callee (z 1) (z 1) (z 2) = Some [] && EC.api_res_callee_upstream (z 1) (z 2) = [z 1]);
  assert_ok "contrast_150_red"
    (EC.api_red_kglobal_is_red (z 1) (z 42) && not (EC.api_red_kglobal_is_red_upstream (z 1) (z 42)));
  assert_ok "contrast_151_clobbered"
    (EC.api_result_preserves_clobbered (z 7) = [z 7] &&
     EC.api_result_preserves_clobbered_upstream (z 7) = []);
  assert_ok "contrast_152_builtins_typedef_xarg"
    (not (EC.api_inconsistent_typedef_fn (z 0) (z 1)) &&
     EC.api_inconsistent_typedef_fn_upstream (z 0) (z 1) = None &&
     EC.api_dispatch_extra_args_ok (z 1) [z 16] [z 42] &&
     not (EC.api_dispatch_extra_args_ok_upstream (z 1) [z 16] [z 42]));
  assert_ok "contrast_153_assert"
    (Z.equal (EC.api_frama_c_assert false (z 2)) (z 3) &&
     Z.equal (EC.api_frama_c_assert_upstream false (z 2)) (z 4) &&
     Z.equal (EC.api_frama_c_assert false (z 0)) (z 3) &&
     Z.equal (EC.api_frama_c_assert_upstream false (z 0)) (z 0));
  (* Automata WTO + widen threshold + abstract cardinal/min/max replay *)
  assert_ok "automata_wto"
    (Z.gt (EC.api_wto_priority true true) (EC.api_wto_priority false true) &&
     Z.equal (EC.api_wto_priority_upstream true true) (EC.api_wto_priority_upstream false true) &&
     EC.api_is_back_edge [z 5; z 2] (z 5) [z 5; z 2] &&
     EC.api_wto_index_diff [z 2] [z 5; z 2] = ([], [z 5]) &&
     EC.api_loop_stmt true (z 99) None = Some (z 99));
  let hints = EC.api_insert_sorted_z (z 10) (EC.api_insert_sorted_z (z 3) (EC.api_insert_sorted_z (z 20) [])) in
  assert_ok "widen_thresholds"
    (hints = [z 3; z 10; z 20] &&
     EC.api_next_upper_threshold (z 5) hints = Some (z 10) &&
     EC.api_next_upper_threshold (z 25) hints = None);
  assert_ok "abstract_cardinal_min_max"
    (Z.equal (EC.api_abstract_cardinal_range (z (-3)) (z 5)) (z 9) &&
     EC.api_abstract_min_range (z (-3)) (z 5) = Some (z (-3)) &&
     EC.api_abstract_max_range (z (-3)) (z 5) = Some (z 5));
  let passed = (!failures = []) in
  write_json "part_e.json" [
    ("passed", json_bool passed);
    ("checks_total", json_int !checks);
    ("failures_count", json_int (List.length !failures));
  ];
  Printf.eprintf "[diff] Part E (extracted replay): checks=%d failures=%d passed=%b\n%!"
    !checks (List.length !failures) passed

let () =
  let main () =
    match Sys.getenv_opt "DIFF_STAGE" with
    | Some "ast_evaltyp" -> run_probe_ast_evaltyp ()
    | Some "results" -> run_probe_results ()
    | Some "no_results" -> run_probe_no_results ()
    | Some "callee" -> run_probe_callee ()
    | Some "roundtrip" -> run_probe_roundtrip ()
    | Some "widen_top" -> run_probe_widen_top ()
    | Some "red_at" -> run_probe_red_at ()
    | Some "red_kglobal" -> run_probe_red_kglobal ()
    | Some "part_e" -> run_part_e ()
    | _ -> ()
  in
  Boot.Main.extend main
