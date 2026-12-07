(* Parts D and E of the DomainProduct_core differential suite.

   D. Direct randomized checks of the extracted Domain_product_core_rocq
      against concrete executions: product merge (bidirectional reduction
      and alarm intersection), value product narrow and the cvalue x sign
      reducer, narrow_any_truth, domain modes and mode strings, the
      cvalue x equality product, the restricted taint domain, the domain
      store and the abstraction configuration.
   E. Replays of the confirmed live defects on the extracted upstream
      models (bug reproduced) and the verified functions (bug fixed).

   Prints one JSON object on stdout.  Seed: DIFF_SEED (default 42). *)

module BigZ = Z
open Domain_product_core_rocq

let z = BigZ.of_int
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42
let () = Random.init seed
let rint lo hi = lo + Random.int (hi - lo + 1)
let range lo hi = api_ival_range (Some (z lo)) (Some (z hi))
let mem x t = api_ival_mem (z x) t

let checks = Hashtbl.create 16
let failures = Hashtbl.create 16
let count name = Hashtbl.replace checks name (1 + try Hashtbl.find checks name with Not_found -> 0)
let fail name = Hashtbl.replace failures name (1 + try Hashtbl.find failures name with Not_found -> 0)
let expect name b = count name; if not b then fail name
let get tbl k = try Hashtbl.find tbl k with Not_found -> 0

let status_ok st x = match st with STrue -> x <> 0 | SFalse -> x = 0 | SUnknown -> true
let rand_status x = if Random.bool () then SUnknown else if x <> 0 then STrue else SFalse

(* D1. Domain_product.merge *)
let () =
  for _ = 1 to 1000 do
    let x = rint (-30) 30 in
    let a = range (x - rint 0 10) (x + rint 0 10) and b = range (x - rint 0 10) (x + rint 0 10) in
    let s1 = rand_status x and s2 = rand_status x in
    match api_merge_ival (Some a, s1) (Some b, s2) with
    | (Some (v, _), st) -> expect "merge" (mem x v && status_ok st x)
    | (None, _) -> expect "merge" false
  done

(* D2. Value_product narrow and Reducer cvalue x sign *)
let () =
  for _ = 1 to 1000 do
    let x = rint (-30) 30 in
    let t = range (x - rint 0 20) (x + rint 0 20) in
    let s = if Random.bool () then api_sign_of_z (z x) else { s_neg = true; s_zero = true; s_pos = true } in
    let (t', s') = api_reduce_cs (t, s) in
    expect "reduce_cs" (mem x t' && (if x < 0 then s'.s_neg else if x = 0 then s'.s_zero else s'.s_pos));
    let t2 = range (x - rint 0 5) (x + rint 0 5) in
    match api_vp_narrow_cs (t, s) (t2, api_sign_of_z (z x)) with
    | Some (tn, _) -> expect "vp_narrow" (mem x tn)
    | None -> expect "vp_narrow" false
  done

(* D3. narrow_any_truth on the assumption x > 0 *)
let assume_pos_itv lo hi =
  if lo > 0 then TTrue else if hi <= 0 then TFalse else TUnknown (range 1 hi)
let assume_pos_sign s =
  if s.s_pos && not s.s_neg && not s.s_zero then TTrue
  else if not s.s_pos then TFalse
  else TUnknown { s_neg = false; s_zero = false; s_pos = true }
let () =
  for _ = 1 to 1000 do
    let x = rint (-10) 10 in
    let lo = x - rint 0 6 and hi = x + rint 0 6 in
    let s = if Random.bool () then api_sign_of_z (z x) else { s_neg = true; s_zero = true; s_pos = true } in
    let res = api_narrow_truth_cs (range lo hi, assume_pos_itv lo hi) (s, assume_pos_sign s) in
    let keeps (t, sg) = mem x t && (if x < 0 then sg.s_neg else if x = 0 then sg.s_zero else sg.s_pos) in
    let ok =
      if x > 0 then
        (match res with
         | TUnreachable | TFalse -> false
         | TTrue -> true
         | TUnknown v | TTrueReduced v -> keeps v)
      else (match res with TTrue | TTrueReduced _ -> false | _ -> true)
    in
    expect "narrow_truth" ok
  done

(* D4. Domain_mode: lattice laws and mode strings over the 16 modes *)
let all_modes =
  let b = [ false; true ] in
  List.concat_map (fun r -> List.concat_map (fun w -> List.concat_map (fun cr -> List.map (fun cw ->
    { m_current = { p_read = r; p_write = w }; m_calls = { p_read = cr; p_write = cw } }) b) b) b) b
let fmode_upstream_failures = ref 0
let () =
  List.iter (fun m ->
    expect "mode_chars_roundtrip" (api_mode_of_chars (api_mode_to_chars m) = Some m);
    expect "fmode_fixed_roundtrip" (api_fmode_parse (api_fmode_print_fixed m) = Some m);
    if api_fmode_parse (api_fmode_print_upstream m) <> Some m then incr fmode_upstream_failures;
    expect "mode_idem" (api_mode_join m m = m && api_mode_narrow m m = m);
    List.iter (fun n ->
      expect "mode_comm" (api_mode_join m n = api_mode_join n m && api_mode_narrow m n = api_mode_narrow n m);
      let j = api_mode_join m n in
      expect "mode_join_write" ((not j.m_current.p_write) || (m.m_current.p_write && n.m_current.p_write)))
      all_modes)
    all_modes

(* D5. cvalue x equality product against concrete stores *)
let () =
  for _ = 1 to 500 do
    let conc = Array.make 8 0 in
    let st = ref ([], []) in
    for _ = 1 to 8 do
      let b = rint 1 6 in
      if Random.bool () then begin
        let v = rint (-20) 20 in
        conc.(b) <- v;
        match api_ce_assign (z b) [] (api_ival_const (z v)) !st with
        | Some s -> st := s
        | None -> expect "ce_assign_total" false
      end else begin
        let y = rint 1 6 in
        let v = conc.(y) in
        conc.(b) <- v;
        let (cv, eq) = !st in
        let cv' = match lookup cv (z y) with Some t -> (z b, t) :: drop_base (z b) cv | None -> drop_base (z b) cv in
        st := (cv', api_eq_copy (z b) (z y) eq)
      end
    done;
    let (cv, eq) = !st in
    for b = 1 to 6 do
      match lookup cv (z b) with
      | Some _ ->
          (match api_ce_extract (cv, eq) (z b) with
           | (Some (v, _), stt) -> expect "ce_extract" (mem conc.(b) v && status_ok stt conc.(b))
           | (None, _) -> expect "ce_extract" false)
      | None -> ()
    done;
    List.iter (fun (x, y) -> expect "eq_facts" (conc.(BigZ.to_int x) = conc.(BigZ.to_int y))) eq
  done

(* D6. Restricted taint domain: verified havoc is sound, upstream is not *)
let taint_upstream_violations = ref 0
let () =
  for _ = 1 to 1000 do
    let ct = Array.make 7 false in
    let init = List.filter (fun _ -> Random.bool ()) [ 1; 2; 3; 4; 5; 6 ] in
    List.iter (fun b -> ct.(b) <- true) init;
    let st0 = { t_all = false; t_set = List.map z init } in
    let fx = ref (Some (st0, mode_all)) and up = ref (Some (st0, mode_all)) in
    let viol = ref false in
    for _ = 1 to 6 do
      let m = List.nth all_modes (Random.int 16) in
      let b = rint 1 6 in
      let srcs = List.filter (fun _ -> Random.int 3 = 0) [ 1; 2; 3; 4; 5; 6 ] in
      ct.(b) <- List.exists (fun s -> ct.(s)) srcs;
      let with_mode x = match x with Some (s, _) -> Some (s, m) | None -> None in
      let step f x = match f (z b) (List.map z srcs) (api_ival_const (z 0)) (with_mode x) with
        | Some r -> r | None -> None in
      fx := step api_rt_assign_fixed !fx;
      up := step api_rt_assign_upstream !up;
      let covers x = match x with
        | None -> true
        | Some (s, _) -> List.for_all (fun c -> not ct.(c) || api_taint_mem s (z c)) [ 1; 2; 3; 4; 5; 6 ] in
      expect "taint_fixed_sound" (covers !fx);
      if not (covers !up) then viol := true
    done;
    if !viol then incr taint_upstream_violations
  done

(* D7. Domain_store and product store combination *)
let () =
  for _ = 1 to 300 do
    let k = rint 0 20 in
    let tbl = List.init (rint 0 5) (fun i -> (z (rint 0 20), [ (z i, api_ival_const (z i)) ])) in
    let s = [ (z 1, api_ival_const (z k)) ] in
    let tbl' = api_store_set_cv tbl (z k) s in
    expect "store_set_get" (api_store_get_cv true tbl' (z k) = TBVal s);
    expect "store_uncomputed_top" (api_store_get_cv false tbl' (z k) = TBTop);
    expect "store_prod" (api_store_get_prod_ce (TBVal s) TBTop = TBVal (s, [])
                         && api_store_get_prod_ce TBBot (TBVal []) = TBBot)
  done

(* D8. Abstractions.Config.configure *)
let () =
  for _ = 1 to 500 do
    let regs = List.init (rint 1 5) (fun i ->
      { r_name = z i; r_enabled = Random.bool ();
        r_modes = (if Random.bool () then Some [ (z 7, List.nth all_modes (Random.int 16)) ] else None);
        r_absent_top = Random.int 4 <> 0 }) in
    let bad = List.exists (fun r -> r.r_modes <> None && not r.r_absent_top) regs in
    match api_cfg_fixed (z 0) regs with
    | None -> expect "cfg_fixed" bad
    | Some out ->
        expect "cfg_fixed" (not bad && out = api_cfg_upstream (z 0) regs);
        List.iter (fun (n, ms) -> match ms with
          | Some _ -> expect "cfg_fixed_absent_top"
                        (List.exists (fun r -> BigZ.equal r.r_name n && r.r_absent_top) regs)
          | None -> ()) out
  done

(* E. Live defect replays *)
let mnone = mode_none
let mr = { m_current = { p_read = true; p_write = false }; m_calls = { p_read = false; p_write = false } }
let e_taint_upstream, e_taint_fixed =
  let st = { t_all = false; t_set = [ z 1 ] } in
  let up = match api_rt_assign_upstream (z 2) [ z 1 ] (api_ival_const (z 8)) (Some (st, mnone)) with
    | Some (Some (r, _)) -> not (api_taint_mem r (z 2)) | _ -> false in
  let fx = match api_rt_assign_fixed (z 2) [ z 1 ] (api_ival_const (z 8)) (Some (st, mnone)) with
    | Some (Some (r, _)) -> api_taint_mem r (z 2) | _ -> false in
  (up, fx)
let e_cvalue_upstream, e_cvalue_fixed =
  let up = match api_rc_start_call [ (z 5, mr) ] (z 5) [ ((z 10, []), api_ival_const (z 4)) ] [ z 10 ]
                   (Some ([ (z 1, api_ival_const (z 0)) ], mode_all)) with
    | Some r -> (match api_rc_extract r (z 10) with (None, _) -> true | _ -> false)
    | None -> false in
  let reg = { r_name = z 1; r_enabled = true; r_modes = Some [ (z 5, mr) ]; r_absent_top = false } in
  let fx = api_cfg_fixed (z 0) [ reg ] = None
           && List.length (api_cfg_upstream (z 0) [ reg ]) = 1 in
  (up, fx)
let e_fmode_upstream = api_fmode_parse (api_fmode_print_upstream mnone) = Some mode_all
let e_fmode_fixed = api_fmode_parse (api_fmode_print_fixed mnone) = Some mnone

let () =
  let names = [ "merge"; "reduce_cs"; "vp_narrow"; "narrow_truth"; "mode_chars_roundtrip";
                "fmode_fixed_roundtrip"; "mode_idem"; "mode_comm"; "mode_join_write"; "ce_assign_total";
                "ce_extract"; "eq_facts"; "taint_fixed_sound"; "store_set_get"; "store_uncomputed_top";
                "store_prod"; "cfg_fixed"; "cfg_fixed_absent_top" ] in
  let total_fail = List.fold_left (fun a n -> a + get failures n) 0 names in
  let passed = total_fail = 0 && e_taint_upstream && e_taint_fixed && e_cvalue_upstream
               && e_cvalue_fixed && e_fmode_upstream && e_fmode_fixed
               && !taint_upstream_violations > 0 && !fmode_upstream_failures = 1 in
  let fields = List.map (fun n -> Printf.sprintf "\"%s_checks\":%d,\"%s_failures\":%d" n (get checks n) n (get failures n)) names in
  Printf.printf "{\"status\":\"%s\",%s,\"taint_upstream_violating_traces\":%d,\"fmode_upstream_roundtrip_failures\":%d,"
    (if passed then "passed" else "failed") (String.concat "," fields)
    !taint_upstream_violations !fmode_upstream_failures;
  Printf.printf "\"part_e\":{\"taint_mode_havoc_upstream_reproduced\":%b,\"taint_mode_havoc_fixed\":%b,\"cvalue_mode_scope_upstream_reproduced\":%b,\"cvalue_mode_scope_fixed\":%b,\"fmode_none_prints_all_upstream_reproduced\":%b,\"fmode_none_prints_all_fixed\":%b}}\n"
    e_taint_upstream e_taint_fixed e_cvalue_upstream e_cvalue_fixed e_fmode_upstream e_fmode_fixed
