(* Part C, model side: run every seeded program of partc_corpus.ml through
   the extracted model and print one JSON line per program:
   - targets: api_exec_target from the null state (the pointee variable of
     every cell, "null" for a non-pointer value);
   - may_alias: verified api_may_alias on every compared pair;
   - may_alias_upstream: api_may_alias_upstream (aggregate copies and
     uintptr_t round trips dropped, as the live Alias/Region generators do);
   - may_alias_no_copy / may_alias_no_roundtrip: api_may_alias with only the
     struct copies / only the round trips removed, used by diff_driver.py to
     classify live Alias misses by construct;
   - check: api_check (the solver's solution validates). *)

module W = Wp_region_why3_core_rocq

let rec has_rt = function W.ERoundTrip _ -> true | _ -> false
let no_copy = function W.SCopy _ -> false | _ -> true
let no_rt = function W.SAssign (_, e) | W.SStore (_, e) -> not (has_rt e) | W.SCopy _ | W.SByteCopy _ -> true
let jb = function Some true -> "true" | Some false -> "false" | None -> "null"
let quote s = "\"" ^ s ^ "\""

let () =
  List.iter
    (fun (name, ncells, names, prog, pairs) ->
      let tgt c = match W.api_exec_target prog c with Some d -> names.(d) | None -> "null" in
      let targets =
        String.concat "," (List.init (Array.length names) (fun c -> quote names.(c) ^ ":" ^ quote (tgt c)))
      in
      let pairs_json f =
        String.concat ","
          (List.map (fun (a, b) -> quote (names.(a) ^ "," ^ names.(b)) ^ ":" ^ jb (f a b)) pairs)
      in
      let ver = pairs_json (fun a b -> W.api_may_alias ncells prog a b) in
      let ups = pairs_json (fun a b -> W.api_may_alias_upstream ncells prog a b) in
      let nc = pairs_json (fun a b -> W.api_may_alias ncells (List.filter no_copy prog) a b) in
      let nr = pairs_json (fun a b -> W.api_may_alias ncells (List.filter no_rt prog) a b) in
      Printf.printf
        "{\"name\":%s,\"check\":%b,\"targets\":{%s},\"may_alias\":{%s},\"may_alias_upstream\":{%s},\"may_alias_no_copy\":{%s},\"may_alias_no_roundtrip\":{%s}}\n"
        (quote name) (W.api_check ncells prog) targets ver ups nc nr)
    Partc_corpus.programs
