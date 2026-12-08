(* Part D in-process Frama-C 35.0~~dev OCaml API probe for
 * SpecializedPlugins_core (Stage 46).
 *
 * Linked against:
 *   str, frama-c.kernel, frama-c-eva.core, frama-c-inout.core,
 *   frama-c-callgraph.core, frama-c-loop-analysis.core,
 *   frama-c-constant_propagation.core, frama-c-security_slicing.core
 *
 * Mode (SP_PROBE_MODE=PARTD_SEEDED):
 *   Queries live Frama-C OCaml APIs (Inout, Callgraph, LoopAnalysis,
 *   Constant_Propagation, Security_slicing) on each seeded program and
 *   writes a JSONL record to DIFF_D_OUT for cross-checking against the
 *   extracted Rocq verified and _upstream models.
 *)

open Frama_c_kernel

let zone_has_var z v =
  let b = Base.of_varinfo v in
  Memory_zone.mem_base b z

let find_global_var name =
  let found = ref None in
  Globals.Vars.iter (fun v _ -> if v.Cil_types.vname = name then found := Some v);
  !found

let find_formal kf name =
  let fd = Kernel_function.get_definition kf in
  List.find_opt (fun v -> v.Cil_types.vname = name) fd.Cil_types.sformals

let run_partd_seeded () =
  let name = match Sys.getenv_opt "DIFF_D_NAME" with Some s -> s | None -> "unknown" in
  let out_path = match Sys.getenv_opt "DIFF_D_OUT" with Some s -> s | None -> "" in

  Eva.Analysis.compute ();

  let kf = Globals.Functions.find_by_name "compute" in

  (* 1. Inout OCaml API *)
  let ins = Inout.kf_inputs kf in
  let outs = Inout.kf_outputs kf in
  let has_g_in =
    match find_global_var "g_in" with Some v -> zone_has_var ins v | None -> false
  in
  let has_g_out =
    match find_global_var "g_out" with Some v -> zone_has_var outs v | None -> false
  in
  let has_a_in =
    match find_formal kf "a" with Some v -> zone_has_var ins v | None -> false
  in
  let has_c_in =
    match find_formal kf "c" with Some v -> zone_has_var ins v | None -> false
  in

  (* 2. Callgraph OCaml API (live Uses.nb_calls vs graph edges: SP-23 witness) *)
  let cg = Callgraph.Cg.get () in
  let cg_vertices = Callgraph.Cg.G.nb_vertex cg in
  let cg_edges = Callgraph.Cg.G.nb_edges cg in
  let cg_nb_calls = Callgraph.Uses.nb_calls () in

  (* 3. LoopAnalysis OCaml API *)
  LoopAnalysis.Loop_analysis.analyze kf;
  let max_bound =
    LoopAnalysis.Loop_analysis.fold_bounds
      (fun _stmt b acc -> if b > acc then b else acc)
      (-1)
  in

  (* 4. Constant_Propagation OCaml API *)
  let cp_ok =
    try
      let prj = Constant_Propagation.Api.get Cil_datatype.Fundec.Set.empty ~cast_intro:false in
      Project.get_name prj <> ""
    with _ -> false
  in

  (* 5. Security_slicing OCaml API *)
  let sec_comp_len =
    try
      let s_ret = Kernel_function.find_return kf in
      List.length (Security_slicing.Components.get_direct_component s_ret)
    with _ -> -1
  in

  let line =
    Printf.sprintf
      "{\"name\":%S,\"inout_g_in\":%b,\"inout_g_out\":%b,\"inout_a_in\":%b,\"inout_c_in\":%b,\"cg_vertices\":%d,\"cg_edges\":%d,\"cg_nb_calls\":%d,\"loop_max_bound\":%d,\"cp_api_ok\":%b,\"sec_comp_len\":%d}\n"
      name has_g_in has_g_out has_a_in has_c_in
      cg_vertices cg_edges cg_nb_calls max_bound cp_ok sec_comp_len
  in
  if out_path <> "" then begin
    let oc = open_out out_path in
    output_string oc line;
    close_out oc
  end else
    print_string line

let run () =
  match Sys.getenv_opt "SP_PROBE_MODE" with
  | Some "PARTD_SEEDED" -> run_partd_seeded ()
  | Some m -> failwith ("unknown SP_PROBE_MODE: " ^ m)
  | None -> ()

let () = Boot.Main.extend run
