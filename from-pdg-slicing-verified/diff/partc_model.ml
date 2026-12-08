(* Part C extracted Rocq model runner for FromPdgSlicing_core (Stage 43).
 * Runs api_from_stmt, api_from_dep_zone, api_exec_stmt, api_slice_stmt,
 * and api_impact_outputs on every seeded program in Partc_corpus.corpus,
 * printing one JSON line per program to stdout.
 *)

module BigZ = Z
open From_pdg_slicing_core_rocq

let z = BigZ.of_int
let no_vol _ = false
let z_mem_l x zs = List.exists (fun y -> BigZ.equal x y) zs

let mk_store a b c l =
  if BigZ.equal l (z 1) then z a
  else if BigZ.equal l (z 2) then z b
  else if BigZ.equal l (z 3) then z c
  else z 0

let () =
  List.iter (fun (name, a, b, c, expected, st) ->
    let s1 = mk_store a b c in
    let s2 = mk_store a b (c + 17) in
    let exec_orig =
      match api_exec_stmt 30 no_vol s1 s1 st with
      | Some t -> BigZ.to_int (t (z 7))
      | None -> -999999
    in
    let sliced = api_slice_stmt no_vol st [ z 7 ] in
    let exec_sliced =
      match api_exec_stmt 30 no_vol s2 s2 sliced with
      | Some t -> BigZ.to_int (t (z 7))
      | None -> -999999
    in
    let from_a, from_b, from_c, imp_a_hits_out, imp_c_hits_out =
      match api_from_stmt 12 no_vol st with
      | FM_Map m ->
        let dz = api_from_dep_zone no_vol m (z 7) in
        let imp_a = api_impact_outputs no_vol m [ z 1 ] [ z 4; z 5; z 7 ] in
        let imp_c = api_impact_outputs no_vol m [ z 3 ] [ z 4; z 5; z 7 ] in
        (z_mem_l (z 1) dz, z_mem_l (z 2) dz, z_mem_l (z 3) dz,
         z_mem_l (z 7) imp_a, z_mem_l (z 7) imp_c)
      | _ -> (true, true, true, true, true)
    in
    Printf.printf
      "{\"name\":%S,\"expected\":%d,\"exec_orig\":%d,\"exec_sliced\":%d,\"from_a\":%b,\"from_b\":%b,\"from_c\":%b,\"imp_a_hits_out\":%b,\"imp_c_hits_out\":%b}\n"
      name expected exec_orig exec_sliced from_a from_b from_c imp_a_hits_out imp_c_hits_out
  ) Partc_corpus.corpus
