(* Standalone differential checks for Hptmap_core prefix operations:
   pt_may_hold, pt_find_prefix, and pt_prefix_to_list.
   Kept separate from diff_harness.ml so the HPT-01..HPT-04 probe blob
   pinned in ledger/defects.toml remains byte-identical. *)

module BigZ = Z
module Core = Hptmap_diff_rocq
module ZMap = Map.Make (BigZ)

let z_of_int = BigZ.of_int
let total_checks = ref 0
let failures : string list ref = ref []

let record_check (label : string) (ok : bool) =
  incr total_checks;
  if not ok then
    if List.length !failures < 25 then failures := label :: !failures

let rec collect_ne_subtrees = function
  | Core.Empty -> []
  | Core.Leaf _ as t -> [ t ]
  | Core.Branch (_, _, l, r) as t ->
      t :: (collect_ne_subtrees l @ collect_ne_subtrees r)

let root_pref_of = function
  | Core.Empty -> Core.Prefix_Empty
  | Core.Leaf (k, _) -> Core.Prefix_Leaf k
  | Core.Branch (p, b, _, _) -> Core.Prefix_Branch (p, b)

let pos_of = function
  | Core.Empty -> BigZ.zero
  | Core.Leaf (k, _) -> Core.encode_key k
  | Core.Branch (p, _, _, _) -> p

let rec check_may_hold_tree = function
  | (Core.Empty | Core.Leaf _) as tr ->
      not (Core.pt_may_hold tr tr (pos_of tr))
  | Core.Branch (_, _, l, r) as tr ->
      let proper = collect_ne_subtrees l @ collect_ne_subtrees r in
      List.for_all (fun c -> Core.pt_may_hold tr c (pos_of c)) proper
      && check_may_hold_tree l
      && check_may_hold_tree r

let gen_nonneg_key (rng : Random.State.t) (mode : int) : BigZ.t =
  match mode with
  | 0 -> z_of_int (Random.State.int rng 16)
  | 1 -> z_of_int (Random.State.int rng 256)
  | 2 -> z_of_int (1 lsl (Random.State.int rng 20))
  | _ -> z_of_int (Random.State.int rng 100000)

let gen_nonneg_tree (rng : Random.State.t) (mode : int) (n : int) =
  let t = ref Core.Empty in
  for _ = 1 to n do
    let k = gen_nonneg_key rng mode in
    let v = z_of_int (Random.State.int rng 21 - 10) in
    t := Core.pt_add k v !t
  done;
  !t

let two_pow_128 = BigZ.shift_left BigZ.one 128

let gen_signed_big_key (rng : Random.State.t) : BigZ.t =
  match Random.State.int rng 5 with
  | 0 -> z_of_int (Random.State.int rng 64 - 32)
  | 1 -> BigZ.neg (z_of_int (1 + Random.State.int rng 10000))
  | 2 -> BigZ.add two_pow_128 (z_of_int (Random.State.int rng 256))
  | 3 -> BigZ.neg (BigZ.add two_pow_128 (z_of_int (Random.State.int rng 256)))
  | _ ->
      let hi = BigZ.shift_left (z_of_int (Random.State.int rng 1024)) 64 in
      let lo = z_of_int (Random.State.int rng 65536) in
      let v = BigZ.add hi lo in
      if Random.State.bool rng then v else BigZ.neg v

let gen_signed_tree_and_map (rng : Random.State.t) (n : int) =
  let t = ref Core.Empty in
  let m = ref ZMap.empty in
  for _ = 1 to n do
    let k = gen_signed_big_key rng in
    let v = z_of_int (Random.State.int rng 100 - 50) in
    t := Core.pt_add k v !t;
    m := ZMap.add k v !m
  done;
  (!t, !m)

let run_singleton_hpt04_prefix_checks () =
  let rt1 = Core.pt_singleton (z_of_int 1) (z_of_int 10) in
  let rpref = Core.Prefix_Leaf (z_of_int 1) in
  record_check "HPT-04_singleton_prefix_ops"
    (Core.pt_find_prefix rpref rt1 = Some rt1
    && Core.pt_prefix_to_list rpref rt1 = [ (z_of_int 1, z_of_int 10) ]
    && Core.pt_find_prefix Core.Prefix_Empty rt1 = None
    && Core.pt_prefix_to_list Core.Prefix_Empty rt1 = []
    && not (Core.pt_may_hold rt1 rt1 (pos_of rt1)))

let run_nonneg_prefix_checks (rng : Random.State.t) =
  for i = 0 to 119 do
    let pfx = Printf.sprintf "nonneg_%03d" i in
    let mode = i mod 4 in
    let n1 = if i = 0 then 0 else if i = 1 then 1 else Random.State.int rng 24 in
    let n2 = if i = 0 then 0 else Random.State.int rng 24 in
    let p1 = gen_nonneg_tree rng mode n1 in
    let p2 = gen_nonneg_tree rng mode n2 in
    record_check (pfx ^ "_pt_may_hold") (check_may_hold_tree p1);
    let subs1 = collect_ne_subtrees p1 in
    let sub_prefix_ok =
      List.for_all
        (fun s ->
          let pr = root_pref_of s in
          let found = Core.pt_find_prefix pr p1 in
          let listed = Core.pt_prefix_to_list pr p1 in
          let filtered =
            List.filter (fun (k, _) -> Core.pt_prefix_match k pr) (Core.pt_to_list p1)
          in
          found = Some s && listed = Core.pt_to_list s && listed = filtered)
        subs1
    in
    let cp12 = Core.pt_comp_prefixes p1 p2 in
    let cp12_listed = Core.pt_prefix_to_list cp12 p1 in
    let cp12_filtered =
      List.filter (fun (k, _) -> Core.pt_prefix_match k cp12) (Core.pt_to_list p1)
    in
    let cp12_find_ok =
      match Core.pt_find_prefix cp12 p1 with
      | Some sub -> Core.pt_to_list sub = cp12_listed
      | None -> true
    in
    record_check (pfx ^ "_pt_find_prefix_and_list")
      (sub_prefix_ok
      && cp12_listed = cp12_filtered
      && cp12_find_ok
      && Core.pt_find_prefix Core.Prefix_Empty p1 = None
      && Core.pt_prefix_to_list Core.Prefix_Empty p1 = [])
  done

let run_signed_z_prefix_checks (rng : Random.State.t) =
  for i = 0 to 119 do
    let pfx = Printf.sprintf "signed_z_%03d" i in
    let n1 = Random.State.int rng 20 in
    let n2 = Random.State.int rng 20 in
    let p1, m1 = gen_signed_tree_and_map rng n1 in
    let p2, _m2 = gen_signed_tree_and_map rng n2 in
    let cp_z = Core.pt_comp_prefixes p1 p2 in
    let list_z = Core.pt_prefix_to_list cp_z p1 in
    let ref_z =
      List.filter (fun (k, _) -> Core.pt_prefix_match k cp_z) (Core.pt_to_list p1)
    in
    let ref_z_zmap =
      List.filter (fun (k, _) -> Core.pt_prefix_match k cp_z) (ZMap.bindings m1)
    in
    let find_z_ok =
      match Core.pt_find_prefix cp_z p1 with
      | Some sub -> Core.pt_to_list sub = list_z
      | None -> true
    in
    let may_hold_z_ok = check_may_hold_tree p1 in
    record_check (pfx ^ "_z_prefix_ops")
      (list_z = ref_z
      && List.sort (fun (a, _) (b, _) -> BigZ.compare a b) list_z = ref_z_zmap
      && find_z_ok
      && may_hold_z_ok)
  done

let () =
  let seed =
    match Sys.getenv_opt "DIFF_SEED" with
    | Some s -> (try int_of_string s with _ -> 42)
    | None -> 42
  in
  let rng = Random.State.make [| seed; 17 |] in
  run_singleton_hpt04_prefix_checks ();
  run_nonneg_prefix_checks rng;
  run_signed_z_prefix_checks rng;
  if !failures <> [] then (
    Printf.eprintf "[prefix-checks] FAILED (%d/%d): %s\n%!"
      (List.length !failures) !total_checks (String.concat ", " (List.rev !failures));
    exit 1)
  else
    Printf.printf "[prefix-checks] PASSED: %d checks (pt_may_hold, pt_find_prefix, pt_prefix_to_list)\n%!"
      !total_checks
