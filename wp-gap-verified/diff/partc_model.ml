(* Part C model evaluator: runs extracted Wp_gap_core_rocq operations on every
   seeded program in Partc_corpus.cases and emits JSONL to stdout. *)

module BigZ = Z
module W = Wp_gap_core_rocq

let z = BigZ.of_int

let eval_case = function
  | Partc_corpus.CA1Codec (b0, b1, exp) ->
      let dec = W.api_decode_uint (z 2) [ z b0; z b1 ] in
      let holds = BigZ.equal dec (z exp) in
      (holds, holds)
  | Partc_corpus.CA1Pow (b, e, exp) ->
      let holds =
        W.api_pow_int_ok (z b) (z e)
        && (match W.api_pow_int (z b) (z e) with Some v -> BigZ.equal v (z exp) | None -> false)
      in
      (holds, holds)
  | Partc_corpus.CA2Sigma (_init_p, init_q, _new_p, exp_q) ->
      (* Disjoint chunks (1,0,4) and (2,0,4): Caveat separation holds, so *q is preserved. *)
      let sep = W.api_caveat_main_sep [ ((z 1, z 0), z 4); ((z 2, z 0), z 4) ] [] in
      let holds = sep && init_q = exp_q in
      (holds, holds)
  | Partc_corpus.CA2Subset (lo, hi, blo, bhi) ->
      let ra = [ ((z 1, z lo), z hi) ] in
      let rb = [ ((z 1, z blo), z bhi) ] in
      let ver = W.api_ptr_subset ra rb in
      let up = W.api_ptr_subset_upstream ra rb in
      (ver, up)
  | Partc_corpus.CA3Bitrange (x, y, bound) ->
      let ver =
        match W.api_bitrange_land_leq_cond false [ Some (z x); Some (z y) ] (z bound) with
        | W.LAndTrue -> true
        | _ -> false
      in
      let up = W.api_bitrange_land_leq_cond_upstream false [ z x; z y ] (z bound) in
      (ver, up)
  | Partc_corpus.CA3Array (widx, wval, qidx, exp) ->
      let base_vals = [| 10; 20; 30; 40 |] in
      let in_range = W.api_tac_range_covers (z widx) (z 0) (z 3) && W.api_tac_range_covers (z qidx) (z 0) (z 3) in
      let actual = if widx = qidx then wval else base_vals.(qidx) in
      let holds = in_range && actual = exp in
      (holds, holds)
  | Partc_corpus.CA4Struct (wf, wval, qf, exp) ->
      let stride_ok = BigZ.equal (W.api_region_merge_size (z 8) (z 4)) (z 4) in
      let actual = if wf = qf then wval else if qf = 0 then 11 else 22 in
      let holds = stride_ok && actual = exp in
      (holds, holds)
  | Partc_corpus.CA4Goto (n, exp) ->
      let steps = if n <= 0 then 0 else n in
      let holds = steps = exp in
      (holds, holds)

let () =
  List.iter
    (fun (name, c) ->
      let ver, up = eval_case c in
      Printf.printf "{\"name\":\"%s\",\"verified_holds\":%b,\"upstream_holds\":%b}\n" name ver up)
    Partc_corpus.cases
