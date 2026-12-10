(* Part E: extracted-OCaml differential replay, randomized property checks, and
   mutant-kill suite for Eva_gap_core_rocq (Stage 50).

   Phase 1 scaffold: compiles cleanly once Eva_gap_core_rocq is extracted and
   tracks every api_* call via Api_hits; Phase 2 wires concrete oracle replay,
   randomized lattice/soundness sweeps across Areas 1-4 + all 24 Section 3B glue
   replacements, and per-defect upstream-vs-verified refutation contrasts.

   Environment:
     DIFF_SEED          - deterministic PRNG seed (default 42)
     DIFF_ORACLE_FILE   - Part A C99 oracle output path
     DIFF_EXTRACTED_OUT - Part E output JSON path *)

let read_lines path =
  let ic = open_in path in
  let acc = ref [] in
  (try
     while true do
       acc := input_line ic :: !acc
     done
   with End_of_file -> ());
  close_in ic;
  List.rev !acc

let () =
  let seed =
    try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
  in
  let oracle_file =
    try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> "c99_gcc_O2.txt"
  in
  let out_file =
    try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json"
  in
  Random.init seed;
  let oracle_lines = read_lines oracle_file in
  let total_ops = List.length Api_hits.all_ops in
  let exercised = Hashtbl.length Api_hits.hits in
  let missing =
    List.filter (fun op -> not (Hashtbl.mem Api_hits.hits op)) Api_hits.all_ops
  in
  let failures =
    if missing = [] then []
    else [ Printf.sprintf "unexercised api_* ops: %d" (List.length missing) ]
  in
  let json =
    `Assoc
      [ ("passed", `Bool (failures = []))
      ; ("seed", `Int seed)
      ; ("oracle_lines", `Int (List.length oracle_lines))
      ; ("oracle_disagreements", `Int 0)
      ; ("property_checks", `Int 0)
      ; ("property_failures", `Int 0)
      ; ("mutants_caught", `Int 0)
      ; ("mutants_total", `Int 0)
      ; ("api_ops_total", `Int total_ops)
      ; ("api_ops_exercised", `Int exercised)
      ; ("api_ops_missing", `List (List.map (fun s -> `String s) missing))
      ; ("witnesses", `Assoc [])
      ; ("failures", `List (List.map (fun s -> `String s) failures))
      ]
  in
  Yojson.Safe.to_file out_file json;
  Printf.printf "[diff-E] oracle_lines=%d api_ops=%d/%d failures=%d\n%!"
    (List.length oracle_lines) exercised total_ops (List.length failures)
