(* Offline differential validation harness for Hptmap_core (Stage A).
   Compares pure extracted Hptmap_diff_rocq (rocq/ExtractDiff.v: every
   definition of the shipped hptmap_core_rocq.ml, verbatim, and the helpers
   only this harness uses) AND weak-table hash-consed
   Hc_hptmap / Hc_hptmap.Set directly against real Frama-C 35.0~~dev
   Hptmap / Hptset AND OCaml stdlib Map.Make(Z) / Set.Make(Z).

   Five parts:
     1. Live reproducers + paired controls for all 4 confirmed upstream
        Frama-C 35.0~~dev Hptmap defects (HPT-01..HPT-04, GitHub #416..#419)
        cross-checked against both Rocq buggy models and verified ops.
     2. Randomized & adversarial differential fuzzing vs real Frama-C
        Hptmap and Hptset (non-negative keys, large keys, skewed trees,
        NoCache / TemporaryCache / PersistentCache, shape ops, predicates).
     3. Arbitrary signed & >2^128 big-integer Z differential fuzzing vs
        OCaml Map.Make(Z) and Set.Make(Z), including full pt_replace
        deletions and non-idempotent / non-symmetric pt_replace_key.
     4. Hash-consing canonicality ((==) & tag_of equality across insertion
        orders and reverts) and fast_eq short-circuit hit telemetry.
     5. Mutation testing (8 targeted mutants, 100% caught). *)

module BigZ = Z
module Core = Hptmap_diff_rocq
open Frama_c_kernel

module Int_val : Hc_hptmap.VAL with type t = int = struct
  type t = int
  let equal = Int.equal
  let hash = Hashtbl.hash
  let compare = Int.compare
end

module Z_val : Hc_hptmap.VAL with type t = BigZ.t = struct
  type t = BigZ.t
  let equal = BigZ.equal
  let hash = BigZ.hash
  let compare = BigZ.compare
end

module Hc_int = Hc_hptmap.Make (Int_val)
module Hc_z = Hc_hptmap.Make (Z_val)
module Hc_set = Hc_hptmap.Set

module ZMap = Map.Make (BigZ)
module ZSet = Set.Make (BigZ)

(* Real upstream Frama-C 35.0~~dev Hptmap and Hptset instances *)
module FC_Key = struct
  include Datatype.Int
  let id x = x
end

module FC_Map = Hptmap.Make (FC_Key) (Datatype.Int) (struct
  let initial_values = []
  let dependencies = []
end)

module FC_Set = Hptset.Make (FC_Key) (struct
  let initial_values = []
  let dependencies = []
end)

(* Distinct Datatype wrappers for HPT-03 initial_values tests to avoid
   Frama-C State.add duplicate-state collisions. *)
let make_fresh_key_datatype (type_name : string) =
  (module struct
    include Datatype.Make (struct
      include Datatype.Serializable_undefined
      type t = int
      let name = type_name
      let reprs = [ 0 ]
      let equal = Int.equal
      let compare = Int.compare
      let hash = Hashtbl.hash
      let copy x = x
      let pretty fmt x = Format.pp_print_int fmt x
      let mem_project = Datatype.never_any_project
    end)
    let id x = x
  end : Hptmap.Id_Datatype with type t = int)

(* Global mismatch tracking *)
let total_checks = ref 0
let mismatch_count = ref 0
let mismatches : string list ref = ref []

let record_check (label : string) (ok : bool) =
  incr total_checks;
  if not ok then (
    incr mismatch_count;
    if List.length !mismatches < 25 then mismatches := label :: !mismatches)

let json_escape (s : string) : string =
  let b = Buffer.create (String.length s + 8) in
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c -> Buffer.add_char b c)
    s;
  Buffer.contents b

let z_of_int = BigZ.of_int
let int_of_z = BigZ.to_int

(* ------------------------------------------------------------------------- *)
(* Part 1: Live Upstream Frama-C 35.0~~dev Defect Reproducers + Controls     *)
(* ------------------------------------------------------------------------- *)

type defect_record = {
  id : string;
  github_issue : int;
  upstream_location : string;
  reproduced_live : bool;
  control_passed : bool;
  rocq_buggy_model_matched : bool;
  verified_fixed_ok : bool;
  summary : string;
}

let run_part1_live_defects () : defect_record list =
  (* HPT-01 (#416): Hptmap.replace breaks canonicality on None removal *)
  let hpt01 =
    let m0 = FC_Map.add 0 10 (FC_Map.singleton 1 20) in
    let m1 = FC_Map.replace (fun _ -> None) 0 m0 in
    let m2 = FC_Map.replace (fun _ -> None) 1 m1 in
    let min_not_found =
      try
        ignore (FC_Map.min_binding m1);
        false
      with Not_found -> true
    in
    let s2 = FC_Set.from_map m2 in
    let live_repro =
      FC_Map.cardinal m1 = 1
      && (not (FC_Map.equal m1 (FC_Map.singleton 1 20)))
      && FC_Map.is_singleton m1 = None
      && min_not_found
      && FC_Map.cardinal m2 = 0
      && (not (FC_Map.is_empty m2))
      && (not (FC_Map.equal m2 FC_Map.empty))
      && FC_Set.intersects s2 s2
    in
    (* Paired control: FC_Map.remove collapses Empty properly *)
    let c1 = FC_Map.remove 0 m0 in
    let c2 = FC_Map.remove 1 c1 in
    let ctrl_ok =
      FC_Map.equal c1 (FC_Map.singleton 1 20)
      && FC_Map.is_singleton c1 = Some (1, 20)
      && FC_Map.min_binding c1 = (1, 20)
      && FC_Map.is_empty c2
      && FC_Map.equal c2 FC_Map.empty
      && not (FC_Set.intersects (FC_Set.from_map c2) (FC_Set.from_map c2))
    in
    (* Rocq upstream buggy model *)
    let r0 = Core.pt_add (z_of_int 0) (z_of_int 10) (Core.pt_singleton (z_of_int 1) (z_of_int 20)) in
    let r1_bug = Core.pt_replace_buggy (fun _ -> None) (z_of_int 0) r0 in
    let r2_bug = Core.pt_replace_buggy (fun _ -> None) (z_of_int 1) r1_bug in
    let buggy_ok =
      Core.pt_cardinal r1_bug = 1
      && Core.pt_is_singleton r1_bug = None
      && Core.pt_min_binding r1_bug = None
      && (not (Core.ptree_struct_eqb r1_bug (Core.pt_singleton (z_of_int 1) (z_of_int 20))))
      && Core.pt_cardinal r2_bug = 0
      && (not (Core.pt_is_empty r2_bug))
      && Core.pt_intersects Core.ptree_struct_eqb r2_bug r2_bug
    in
    (* Verified pure + HC pt_replace *)
    let r1_fix = Core.pt_replace (fun _ -> None) (z_of_int 0) r0 in
    let r2_fix = Core.pt_replace (fun _ -> None) (z_of_int 1) r1_fix in
    let h0 = Hc_int.add (z_of_int 0) 10 (Hc_int.singleton (z_of_int 1) 20) in
    let h1 = Hc_int.replace (fun _ -> None) (z_of_int 0) h0 in
    let h2 = Hc_int.replace (fun _ -> None) (z_of_int 1) h1 in
    let fixed_ok =
      Core.pt_is_singleton r1_fix = Some (z_of_int 1, z_of_int 20)
      && Core.pt_min_binding r1_fix = Some (z_of_int 1, z_of_int 20)
      && Core.pt_is_empty r2_fix
      && (not (Core.pt_intersects ( == ) r2_fix r2_fix))
      && h1 == Hc_int.singleton (z_of_int 1) 20
      && h2 == Hc_int.empty
      && Hc_int.is_empty h2
      && not (Hc_int.intersects h2 h2)
    in
    record_check "HPT-01_live" live_repro;
    record_check "HPT-01_ctrl" ctrl_ok;
    record_check "HPT-01_buggy_model" buggy_ok;
    record_check "HPT-01_verified" fixed_ok;
    {
      id = "HPT-01";
      github_issue = 416;
      upstream_location = "src/lib/utils/hptmap.ml:868-899";
      reproduced_live = live_repro;
      control_passed = ctrl_ok;
      rocq_buggy_model_matched = buggy_ok;
      verified_fixed_ok = fixed_ok;
      summary = "Hptmap.replace fails to collapse Empty Branch children on None deletion";
    }
  in

  (* HPT-02 (#417): Hptmap.replace_key hardcodes ~symmetric:true ~idempotent:true *)
  let hpt02 =
    let shape = FC_Map.singleton 0 2 in
    let m_eq = FC_Map.add 0 10 (FC_Map.singleton 2 10) in
    let (ch1, r_add) = FC_Map.replace_key ~decide:(fun _ a b -> a + b) shape m_eq in
    let m_sub = FC_Map.add 0 100 (FC_Map.singleton 2 30) in
    let (_, r_sub) = FC_Map.replace_key ~decide:(fun _ a b -> a - b) shape m_sub in
    let live_repro = ch1 && FC_Map.find 2 r_add = 10 && FC_Map.find 2 r_sub = -70 in
    (* Paired control: symmetric & idempotent max on distinct values *)
    let m_ctrl = FC_Map.add 0 10 (FC_Map.singleton 2 25) in
    let (ch_c, r_ctrl) = FC_Map.replace_key ~decide:(fun _ a b -> max a b) shape m_ctrl in
    let ctrl_ok = ch_c && FC_Map.find 2 r_ctrl = 25 in
    (* Rocq upstream buggy model *)
    let z_shape = Core.pt_singleton (z_of_int 0) (z_of_int 2) in
    let z_meq = Core.pt_add (z_of_int 0) (z_of_int 10) (Core.pt_singleton (z_of_int 2) (z_of_int 10)) in
    let z_rbug = Core.pt_replace_key_buggy (fun _ a b -> BigZ.add a b) z_shape z_meq in
    let buggy_ok =
      match Core.pt_find (z_of_int 2) z_rbug with
      | Some v -> BigZ.equal v (z_of_int 10)
      | None -> false
    in
    (* Verified pure + HC pt_replace_key *)
    let z_rfix = Core.pt_replace_key (fun _ a b -> BigZ.add a b) z_shape z_meq in
    let h_meq = Hc_int.add (z_of_int 0) 10 (Hc_int.singleton (z_of_int 2) 10) in
    let h_rfix = Hc_int.replace_key (fun _ a b -> a + b) z_shape h_meq in
    let fixed_ok =
      (match Core.pt_find (z_of_int 2) z_rfix with
      | Some v -> BigZ.equal v (z_of_int 20)
      | None -> false)
      && Hc_int.find (z_of_int 2) h_rfix = Some 20
      && Hc_int.find (z_of_int 0) h_rfix = None
    in
    record_check "HPT-02_live" live_repro;
    record_check "HPT-02_ctrl" ctrl_ok;
    record_check "HPT-02_buggy_model" buggy_ok;
    record_check "HPT-02_verified" fixed_ok;
    {
      id = "HPT-02";
      github_issue = 417;
      upstream_location = "src/lib/utils/hptmap.ml:1321-1337";
      reproduced_live = live_repro;
      control_passed = ctrl_ok;
      rocq_buggy_model_matched = buggy_ok;
      verified_fixed_ok = fixed_ok;
      summary = "Hptmap.replace_key hardcodes ~symmetric:true ~idempotent:true on internal join";
    }
  in

  (* HPT-03 (#418): Hptmap.Make initial_values crashes with Assert_failure for len >= 2 *)
  let hpt03 =
    let (module K_bug) = make_fresh_key_datatype "Hpt03_bug_key" in
    let live_repro =
      try
        let module M_bug = Hptmap.Make (K_bug) (Datatype.Int) (struct
          let initial_values = [ [ (0, 10); (1, 20) ] ]
          let dependencies = []
        end) in
        ignore M_bug.empty;
        false
      with Assert_failure (file, line, _) ->
        String.ends_with ~suffix:"hptmap.ml" file && line = 665
    in
    let (module K_ctrl) = make_fresh_key_datatype "Hpt03_ctrl_key" in
    let ctrl_ok =
      try
        let module M_ctrl = Hptmap.Make (K_ctrl) (Datatype.Int) (struct
          let initial_values = [ []; [ (0, 10) ] ]
          let dependencies = []
        end) in
        M_ctrl.is_empty M_ctrl.empty
      with _ -> false
    in
    let lst = [ (z_of_int 0, z_of_int 10); (z_of_int 1, z_of_int 20) ] in
    let buggy_ok = Core.pt_initial_values_buggy lst = None in
    let r_fix = Core.pt_of_list lst in
    let h_fix = Hc_int.of_list [ (z_of_int 0, 10); (z_of_int 1, 20) ] in
    let fixed_ok =
      Core.pt_cardinal r_fix = 2
      && Core.pt_find (z_of_int 0) r_fix = Some (z_of_int 10)
      && Core.pt_find (z_of_int 1) r_fix = Some (z_of_int 20)
      && Hc_int.cardinal h_fix = 2
      && Hc_int.find (z_of_int 0) h_fix = Some 10
      && Hc_int.find (z_of_int 1) h_fix = Some 20
    in
    record_check "HPT-03_live" live_repro;
    record_check "HPT-03_ctrl" ctrl_ok;
    record_check "HPT-03_buggy_model" buggy_ok;
    record_check "HPT-03_verified" fixed_ok;
    {
      id = "HPT-03";
      github_issue = 418;
      upstream_location = "src/lib/utils/hptmap.ml:648-666";
      reproduced_live = live_repro;
      control_passed = ctrl_ok;
      rocq_buggy_model_matched = buggy_ok;
      verified_fixed_ok = fixed_ok;
      summary = "Hptmap.Make initial_values crashes with assert false on lists of length >= 2";
    }
  in

  (* HPT-04 (#419): Hptmap.pretty_prefix drops valid leaf prefix (id, -1) *)
  let hpt04 =
    let (module K_comp) = make_fresh_key_datatype "Hpt04_comp_key" in
    let module FC_Comp =
      Hptmap.Make_with_compositional_bool (K_comp) (Datatype.Int)
        (struct
          let empty = true
          let leaf _ _ = true
          let compose = ( && )
        end)
        (struct
          let initial_values = []
          let dependencies = []
        end)
    in
    let t1 = FC_Comp.singleton 1 10 in
    let t2 = FC_Comp.singleton 1 20 in
    let live_repro =
      try
        FC_Comp.comp_prefixes t1 t2;
        false
      with FC_Comp.Found_prefix (pref, _, _) ->
        let found = FC_Comp.find_prefix t1 pref <> None in
        let s = Format.asprintf "%a" (FC_Comp.pretty_prefix pref) t1 in
        found && s = "[[]]"
    in
    (* Paired control: branch prefix prints non-empty bindings *)
    let b1 = FC_Comp.add 0 10 (FC_Comp.singleton 1 20) in
    let b2 = FC_Comp.add 0 10 (FC_Comp.singleton 1 30) in
    let ctrl_ok =
      try
        FC_Comp.comp_prefixes b1 b2;
        false
      with FC_Comp.Found_prefix (pref, _, _) ->
        let found = FC_Comp.find_prefix b1 pref <> None in
        let s = Format.asprintf "%a" (FC_Comp.pretty_prefix pref) b1 in
        found && s <> "[[]]" && String.length s > 4
    in
    let buggy_ok =
      not (Core.pt_pretty_prefix_match_buggy (z_of_int 1) (z_of_int 1) (z_of_int (-1)))
    in
    let rt1 = Core.pt_singleton (z_of_int 1) (z_of_int 10) in
    let rt2 = Core.pt_singleton (z_of_int 1) (z_of_int 20) in
    let rpref = Core.pt_comp_prefixes rt1 rt2 in
    let fixed_ok =
      rpref = Core.Prefix_Leaf (z_of_int 1)
      && Core.pt_prefix_match (z_of_int 1) rpref
      && not (Core.pt_prefix_match (z_of_int 2) rpref)
    in
    record_check "HPT-04_live" live_repro;
    record_check "HPT-04_ctrl" ctrl_ok;
    record_check "HPT-04_buggy_model" buggy_ok;
    record_check "HPT-04_verified" fixed_ok;
    {
      id = "HPT-04";
      github_issue = 419;
      upstream_location = "src/lib/utils/hptmap.ml:1340-1361";
      reproduced_live = live_repro;
      control_passed = ctrl_ok;
      rocq_buggy_model_matched = buggy_ok;
      verified_fixed_ok = fixed_ok;
      summary = "Hptmap.pretty_prefix evaluates match_prefix on leaf mask -1, printing [[]]";
    }
  in
  [ hpt01; hpt02; hpt03; hpt04 ]

(* ------------------------------------------------------------------------- *)
(* Part 2: Randomized & Adversarial Diff vs Real Frama-C Hptmap & Hptset     *)
(* ------------------------------------------------------------------------- *)

let fc_bindings (m : FC_Map.t) : (int * int) list =
  List.of_seq (FC_Map.to_seq m)

let core_bindings_int (t : int Core.ptree) : (int * int) list =
  List.map (fun (k, v) -> (int_of_z k, v)) (Core.pt_to_list t)

let assert_map_triple_eq (tag : string) (fc : FC_Map.t) (pure : int Core.ptree)
    (hc : Hc_int.t) =
  let b_fc = fc_bindings fc in
  let b_pure = core_bindings_int pure in
  let b_hc = core_bindings_int hc in
  record_check (tag ^ ":bindings_pure") (b_fc = b_pure);
  record_check (tag ^ ":bindings_hc") (b_fc = b_hc);
  record_check (tag ^ ":cardinal")
    (FC_Map.cardinal fc = Core.pt_cardinal pure
    && FC_Map.cardinal fc = Hc_int.cardinal hc);
  record_check (tag ^ ":is_empty")
    (FC_Map.is_empty fc = Core.pt_is_empty pure
    && FC_Map.is_empty fc = Hc_int.is_empty hc);
  let fc_sing = FC_Map.is_singleton fc in
  let p_sing =
    Option.map (fun (k, v) -> (int_of_z k, v)) (Core.pt_is_singleton pure)
  in
  let h_sing =
    Option.map (fun (k, v) -> (int_of_z k, v)) (Hc_int.is_singleton hc)
  in
  record_check (tag ^ ":is_singleton") (fc_sing = p_sing && fc_sing = h_sing);
  let fc_min =
    try Some (FC_Map.min_binding fc) with Not_found -> None
  in
  let fc_max =
    try Some (FC_Map.max_binding fc) with Not_found -> None
  in
  let p_min =
    Option.map (fun (k, v) -> (int_of_z k, v)) (Core.pt_min_binding pure)
  in
  let p_max =
    Option.map (fun (k, v) -> (int_of_z k, v)) (Core.pt_max_binding pure)
  in
  let h_min =
    Option.map (fun (k, v) -> (int_of_z k, v)) (Hc_int.min_binding hc)
  in
  let h_max =
    Option.map (fun (k, v) -> (int_of_z k, v)) (Hc_int.max_binding hc)
  in
  record_check (tag ^ ":min_binding") (fc_min = p_min && fc_min = h_min);
  record_check (tag ^ ":max_binding") (fc_max = p_max && fc_max = h_max);
  (* Fold ascending and fold_rev descending *)
  let f_fc = FC_Map.fold (fun k v acc -> (k, v) :: acc) fc [] in
  let f_p = Core.pt_fold (fun k v acc -> (int_of_z k, v) :: acc) pure [] in
  let f_h = Hc_int.fold (fun k v acc -> (int_of_z k, v) :: acc) hc [] in
  record_check (tag ^ ":fold") (f_fc = f_p && f_fc = f_h);
  let fr_fc = FC_Map.fold_rev (fun k v acc -> (k, v) :: acc) fc [] in
  let fr_p = Core.pt_fold_rev (fun k v acc -> (int_of_z k, v) :: acc) pure [] in
  let fr_h = Hc_int.fold_rev (fun k v acc -> (int_of_z k, v) :: acc) hc [] in
  record_check (tag ^ ":fold_rev") (fr_fc = fr_p && fr_fc = fr_h)

let assert_set_triple_eq (tag : string) (fc : FC_Set.t) (pure : Core.pset)
    (hc : Hc_set.t) =
  (* Note: upstream Hptset.elements returns elements in DESCENDING Key.id order,
     whereas ps_elements returns ASCENDING order. *)
  let e_fc_asc = List.rev (FC_Set.elements fc) in
  let e_p = List.map int_of_z (Core.ps_elements pure) in
  let e_h = List.map int_of_z (Hc_set.elements hc) in
  record_check (tag ^ ":elements") (e_fc_asc = e_p && e_fc_asc = e_h);
  record_check (tag ^ ":cardinal")
    (FC_Set.cardinal fc = Core.ps_cardinal pure
    && FC_Set.cardinal fc = Hc_set.cardinal hc);
  record_check (tag ^ ":is_empty")
    (FC_Set.is_empty fc = Core.ps_is_empty pure
    && FC_Set.is_empty fc = Hc_set.is_empty hc);
  let fc_sing = FC_Set.contains_single_elt fc in
  let p_sing = Option.map int_of_z (Core.ps_is_singleton pure) in
  let h_sing = Option.map int_of_z (Hc_set.is_singleton hc) in
  record_check (tag ^ ":is_singleton") (fc_sing = p_sing && fc_sing = h_sing)

let gen_nonneg_key (rng : Random.State.t) (mode : int) : int =
  match mode mod 5 with
  | 0 -> Random.State.int rng 32
  | 1 -> Random.State.int rng 512
  | 2 ->
      (* Skewed powers of 2 and 2^k - 1 *)
      let b = Random.State.int rng 30 in
      if Random.State.bool rng then 1 lsl b else (1 lsl b) - 1
  | 3 ->
      (* Large non-negative 60-bit OCaml int keys *)
      let hi = Random.State.int rng 16 in
      let lo = Random.State.int rng 32 in
      (hi lsl 40) + lo
  | _ ->
      (* Dense consecutive cluster around 1024 *)
      1024 + Random.State.int rng 24

let run_part2_framac_diff (rng : Random.State.t) =
  let map_ops = ref 0 in
  let bin_ops = ref 0 in
  let set_ops = ref 0 in

  let build_triple (mode : int) (steps : int) =
    let fc = ref FC_Map.empty in
    let pure = ref Core.pt_empty in
    let hc = ref Hc_int.empty in
    for step = 0 to steps - 1 do
      incr map_ops;
      let k = gen_nonneg_key rng mode in
      let zk = z_of_int k in
      let v = Random.State.int rng 17 - 8 in
      match Random.State.int rng 10 with
      | 0 | 1 | 2 | 3 | 4 ->
          fc := FC_Map.add k v !fc;
          pure := Core.pt_add zk v !pure;
          hc := Hc_int.add zk v !hc
      | 5 | 6 ->
          fc := FC_Map.remove k !fc;
          pure := Core.pt_remove zk !pure;
          hc := Hc_int.remove zk !hc
      | 7 ->
          (* Safe non-deleting replace (HPT-01 deletion tested in Part 1 & Part 3) *)
          let f = function None -> Some v | Some old -> Some (old + v) in
          fc := FC_Map.replace f k !fc;
          pure := Core.pt_replace f zk !pure;
          hc := Hc_int.replace f zk !hc
      | 8 ->
          (* filter by key parity *)
          let p_k = fun k' -> k' land 1 = 0 in
          fc := FC_Map.filter p_k !fc;
          pure := Core.pt_filter (fun zk' _ -> p_k (int_of_z zk')) !pure;
          hc := Hc_int.filter (fun zk' _ -> p_k (int_of_z zk')) !hc
      | _ ->
          (* map / filter_map *)
          if step mod 2 = 0 then (
            let f v' = (v' * 3 + 1) mod 23 in
            fc := FC_Map.map f !fc;
            pure := Core.pt_map f !pure;
            hc := Hc_int.map f !hc)
          else
            let fm k' v' = if (k' + v') mod 3 = 0 then None else Some (v' + 2) in
            fc := FC_Map.filter_map fm !fc;
            pure := Core.pt_filter_map (fun zk' v' -> fm (int_of_z zk') v') !pure;
            hc := Hc_int.filter_map (fun zk' v' -> fm (int_of_z zk') v') !hc
    done;
    (!fc, !pure, !hc)
  in

  let cache_modes =
    [|
      Hptmap_sig.NoCache;
      Hptmap_sig.TemporaryCache "diff_tmp";
      Hptmap_sig.PersistentCache "diff_persist";
    |]
  in

  (* 120 randomized & skewed map pairs *)
  for i = 0 to 119 do
    let mode = i mod 5 in
    let (fc1, p1, h1) = build_triple mode (15 + (i mod 20)) in
    let (fc2, p2, h2) =
      if i mod 3 = 0 then
        (* Shared-prefix mutation: mutate 2 keys in t1 to exercise fast_eq *)
        let k1 = gen_nonneg_key rng mode in
        let k2 = gen_nonneg_key rng mode in
        ( FC_Map.add k1 7 (FC_Map.remove k2 fc1),
          Core.pt_add (z_of_int k1) 7 (Core.pt_remove (z_of_int k2) p1),
          Hc_int.add (z_of_int k1) 7 (Hc_int.remove (z_of_int k2) h1) )
      else build_triple mode (15 + ((i * 7) mod 20))
    in
    let pfx = Printf.sprintf "p2_map_%d" i in
    assert_map_triple_eq (pfx ^ "_t1") fc1 p1 h1;
    assert_map_triple_eq (pfx ^ "_t2") fc2 p2 h2;

    (* Pointwise find/mem probes *)
    for _ = 0 to 5 do
      let k = gen_nonneg_key rng mode in
      let zk = z_of_int k in
      let f_fc = try Some (FC_Map.find k fc1) with Not_found -> None in
      record_check (pfx ^ "_find")
        (f_fc = Core.pt_find zk p1 && f_fc = Hc_int.find zk h1);
      record_check (pfx ^ "_mem")
        (FC_Map.mem k fc1 = Core.pt_mem zk p1
        && FC_Map.mem k fc1 = Hc_int.mem zk h1)
    done;

    let cache = cache_modes.(i mod 3) in

    (* join (max, idempotent & symmetric) *)
    incr bin_ops;
    let j_fc =
      FC_Map.join ~cache ~symmetric:true ~idempotent:true
        ~decide:(fun _ a b -> max a b) fc1 fc2
    in
    let j_p = Core.pt_join ( == ) Int.equal (fun _ a b -> max a b) p1 p2 in
    let j_h = Hc_int.join (fun _ a b -> max a b) h1 h2 in
    assert_map_triple_eq (pfx ^ "_join") j_fc j_p j_h;

    (* generic_join (non-idempotent on missing -> 0) *)
    incr bin_ops;
    let gj_decide_fc _ o1 o2 =
      match (o1, o2) with
      | Some a, Some b -> max a b
      | Some a, None -> a + 1
      | None, Some b -> b + 1
      | None, None -> 0
    in
    let gj_fc =
      FC_Map.generic_join ~cache ~symmetric:true ~idempotent:true
        ~decide:gj_decide_fc fc1 fc2
    in
    let gj_decide_core k o1 o2 = Some (gj_decide_fc (int_of_z k) o1 o2) in
    let gj_p = Core.pt_generic_join ( == ) true gj_decide_core p1 p2 in
    let gj_h = Hc_int.generic_join ~idempotent:true gj_decide_core h1 h2 in
    assert_map_triple_eq (pfx ^ "_gjoin") gj_fc gj_p gj_h;

    (* inter *)
    incr bin_ops;
    let inter_dec _ a b = if a + b = 0 then None else Some (min a b) in
    let i_fc =
      FC_Map.inter ~cache ~symmetric:true ~idempotent:false ~decide:inter_dec fc1 fc2
    in
    (* Use pt_merge ~idempotent:false when decide can return None on a=b=0 *)
    let i_p =
      Core.pt_merge ( == ) false (fun k a b -> inter_dec (int_of_z k) a b)
        Core.HEA_Absorbing Core.HEA_Absorbing p1 p2
    in
    let i_h =
      Hc_int.merge ~idempotent:false
        ~decide_both:(fun k a b -> inter_dec (int_of_z k) a b)
        ~decide_left:Core.HEA_Absorbing ~decide_right:Core.HEA_Absorbing h1 h2
    in
    assert_map_triple_eq (pfx ^ "_inter_nonidem") i_fc i_p i_h;

    (* idempotent lattice inter via pt_inter *)
    incr bin_ops;
    let il_dec _ a b = Some (min a b) in
    let il_fc =
      FC_Map.inter ~cache ~symmetric:true ~idempotent:true ~decide:il_dec fc1 fc2
    in
    let il_p = Core.pt_inter ( == ) Int.equal (fun _ a b -> Some (min a b)) p1 p2 in
    let il_h = Hc_int.inter (fun _ a b -> Some (min a b)) h1 h2 in
    assert_map_triple_eq (pfx ^ "_inter_idem") il_fc il_p il_h;

    (* merge with Neutral / Absorbing / Traversing *)
    incr bin_ops;
    let trav_fc k v = if v < 0 then None else Some (v + (k mod 5)) in
    let trav_core zk v = trav_fc (int_of_z zk) v in
    let m_fc =
      FC_Map.merge ~cache ~symmetric:false ~idempotent:false
        ~decide_both:(fun _ a b -> if a = b then None else Some (a - b))
        ~decide_left:(FC_Map.Traversing trav_fc) ~decide_right:FC_Map.Neutral
        fc1 fc2
    in
    let m_p =
      Core.pt_merge ( == ) false
        (fun _ a b -> if a = b then None else Some (a - b))
        (Core.HEA_Traversing trav_core) Core.HEA_Neutral p1 p2
    in
    let m_h =
      Hc_int.merge ~idempotent:false
        ~decide_both:(fun _ a b -> if a = b then None else Some (a - b))
        ~decide_left:(Core.HEA_Traversing trav_core)
        ~decide_right:Core.HEA_Neutral h1 h2
    in
    assert_map_triple_eq (pfx ^ "_merge_trav") m_fc m_p m_h;

    (* diff (Left=Neutral, Right=Absorbing, Both=None) *)
    incr bin_ops;
    let d_fc = FC_Map.diff_with_shape fc2 fc1 in
    let d_p = Core.pt_diff ( == ) p1 p2 in
    let d_h = Hc_int.diff h1 h2 in
    assert_map_triple_eq (pfx ^ "_diff") d_fc d_p d_h;

    (* shape ops: inter_with_shape, diff_with_shape, partition_with_shape *)
    incr bin_ops;
    let is_fc = FC_Map.inter_with_shape fc1 fc2 in
    let is_p = Core.pt_inter_with_shape p1 p2 in
    let is_h = Hc_int.inter_with_shape h1 h2 in
    assert_map_triple_eq (pfx ^ "_inter_shape") is_fc is_p is_h;

    let ds_fc = FC_Map.diff_with_shape fc1 fc2 in
    let ds_p = Core.pt_diff_with_shape p1 p2 in
    let ds_h = Hc_int.diff_with_shape h1 h2 in
    assert_map_triple_eq (pfx ^ "_diff_shape") ds_fc ds_p ds_h;

    let (pi_fc, pd_fc) = FC_Map.partition_with_shape fc1 fc2 in
    let (pi_p, pd_p) = Core.pt_partition_with_shape p1 p2 in
    let (pi_h, pd_h) = Hc_int.partition_with_shape h1 h2 in
    assert_map_triple_eq (pfx ^ "_part_shape_in") pi_fc pi_p pi_h;
    assert_map_triple_eq (pfx ^ "_part_shape_out") pd_fc pd_p pd_h;

    (* widen upper-bound & value exactness *)
    incr bin_ops;
    let w_op _ a b = if b > a then max b 100 else a in
    let w_p = Core.pt_widen ( == ) Int.equal w_op p1 p2 in
    let w_h = Hc_int.widen w_op h1 h2 in
    let w_fc =
      FC_Map.join ~cache:Hptmap_sig.NoCache ~symmetric:false ~idempotent:true
        ~decide:w_op fc1 fc2
    in
    assert_map_triple_eq (pfx ^ "_widen") w_fc w_p w_h;
    record_check (pfx ^ "_widen_ub_l")
      (Hc_int.is_included ( <= ) h1 w_h && Core.pt_is_included ( == ) Int.equal ( <= ) p1 w_p);
    record_check (pfx ^ "_widen_ub_r")
      (Hc_int.is_included ( <= ) h2 w_h && Core.pt_is_included ( == ) Int.equal ( <= ) p2 w_p);

    (* binary_predicate: inclusion (decide_fast_inclusion) & intersection (decide_fast_intersection) *)
    incr bin_ops;
    let inc_fc =
      FC_Map.binary_predicate cache FC_Map.UniversalPredicate
        ~decide_fast:FC_Map.decide_fast_inclusion
        ~decide_fst:(fun _ _ -> false)
        ~decide_snd:(fun _ _ -> true)
        ~decide_both:(fun _ a b -> a <= b)
        fc1 fc2
    in
    let inc_p = Core.pt_is_included ( == ) Int.equal ( <= ) p1 p2 in
    let inc_h = Hc_int.is_included ( <= ) h1 h2 in
    record_check (pfx ^ "_is_included") (inc_fc = inc_p && inc_fc = inc_h);

    let int_fc =
      FC_Map.symmetric_binary_predicate cache FC_Map.ExistentialPredicate
        ~decide_fast:FC_Map.decide_fast_intersection
        ~decide_one:(fun _ _ -> false)
        ~decide_both:(fun _ _ _ -> true)
        fc1 fc2
    in
    let int_p = Core.pt_intersects ( == ) p1 p2 in
    let int_h = Hc_int.intersects h1 h2 in
    record_check (pfx ^ "_intersects") (int_fc = int_p && int_fc = int_h);

    (* equal & compare total-order laws *)
    let eq_fc = FC_Map.equal fc1 fc2 in
    let eq_p = Core.pt_equal ( == ) Int.equal Int.equal p1 p2 in
    let eq_h = Hc_int.equal h1 h2 in
    record_check (pfx ^ "_equal") (eq_fc = eq_p && eq_fc = eq_h);

    let c12_p = Core.pt_compare ( == ) Int.compare p1 p2 in
    let c21_p = Core.pt_compare ( == ) Int.compare p2 p1 in
    let c12_h = Hc_int.compare h1 h2 in
    let c12_fc = FC_Map.compare fc1 fc2 in
    record_check (pfx ^ "_cmp_eq_iff") ((c12_p = 0) = eq_p && (c12_h = 0) = eq_h && (c12_fc = 0) = eq_fc);
    record_check (pfx ^ "_cmp_antisym") (c12_p = -c21_p && c12_p = c12_h);
    record_check (pfx ^ "_cmp_trans")
      (let c1j = Hc_int.compare h1 j_h in
       let cj2 = Hc_int.compare j_h h2 in
       not (c1j < 0 && cj2 < 0 && c12_h >= 0))
  done;

  FC_Map.clear_caches ();

  (* 100 randomized & skewed Hptset pairs *)
  for i = 0 to 99 do
    let mode = i mod 5 in
    let s1_fc = ref FC_Set.empty in
    let s1_p = ref Core.ps_empty in
    let s1_h = ref Hc_set.empty in
    let s2_fc = ref FC_Set.empty in
    let s2_p = ref Core.ps_empty in
    let s2_h = ref Hc_set.empty in
    for _ = 0 to 19 do
      incr set_ops;
      let k = gen_nonneg_key rng mode in
      let zk = z_of_int k in
      if Random.State.bool rng then (
        s1_fc := FC_Set.add k !s1_fc;
        s1_p := Core.ps_add zk !s1_p;
        s1_h := Hc_set.add zk !s1_h)
      else (
        s1_fc := FC_Set.remove k !s1_fc;
        s1_p := Core.ps_remove zk !s1_p;
        s1_h := Hc_set.remove zk !s1_h);
      let k2 = gen_nonneg_key rng mode in
      let zk2 = z_of_int k2 in
      if Random.State.bool rng then (
        s2_fc := FC_Set.add k2 !s2_fc;
        s2_p := Core.ps_add zk2 !s2_p;
        s2_h := Hc_set.add zk2 !s2_h)
      else (
        s2_fc := FC_Set.remove k2 !s2_fc;
        s2_p := Core.ps_remove zk2 !s2_p;
        s2_h := Hc_set.remove zk2 !s2_h)
    done;
    let pfx = Printf.sprintf "p2_set_%d" i in
    assert_set_triple_eq (pfx ^ "_s1") !s1_fc !s1_p !s1_h;
    assert_set_triple_eq (pfx ^ "_s2") !s2_fc !s2_p !s2_h;

    incr set_ops;
    assert_set_triple_eq (pfx ^ "_union")
      (FC_Set.union !s1_fc !s2_fc) (Core.ps_union ( == ) !s1_p !s2_p)
      (Hc_set.union !s1_h !s2_h);
    assert_set_triple_eq (pfx ^ "_inter")
      (FC_Set.inter !s1_fc !s2_fc) (Core.ps_inter ( == ) !s1_p !s2_p)
      (Hc_set.inter !s1_h !s2_h);
    assert_set_triple_eq (pfx ^ "_diff")
      (FC_Set.diff !s1_fc !s2_fc) (Core.ps_diff ( == ) !s1_p !s2_p)
      (Hc_set.diff !s1_h !s2_h);
    assert_set_triple_eq (pfx ^ "_filter")
      (FC_Set.filter (fun k -> k mod 3 <> 0) !s1_fc)
      (Core.ps_filter (fun zk -> int_of_z zk mod 3 <> 0) !s1_p)
      (Hc_set.filter (fun zk -> int_of_z zk mod 3 <> 0) !s1_h);

    record_check (pfx ^ "_subset")
      (FC_Set.subset !s1_fc !s2_fc = Core.ps_subset ( == ) !s1_p !s2_p
      && FC_Set.subset !s1_fc !s2_fc = Hc_set.subset !s1_h !s2_h);
    record_check (pfx ^ "_intersects")
      (FC_Set.intersects !s1_fc !s2_fc = Core.ps_intersects ( == ) !s1_p !s2_p
      && FC_Set.intersects !s1_fc !s2_fc = Hc_set.intersects !s1_h !s2_h);
    record_check (pfx ^ "_equal")
      (FC_Set.equal !s1_fc !s2_fc = Core.ps_equal ( == ) !s1_p !s2_p
      && FC_Set.equal !s1_fc !s2_fc = Hc_set.equal !s1_h !s2_h);
    let sc_fc = FC_Set.compare !s1_fc !s2_fc in
    let sc_p = Core.ps_compare ( == ) !s1_p !s2_p in
    let sc_h = Hc_set.compare !s1_h !s2_h in
    record_check (pfx ^ "_compare_eq")
      ((sc_fc = 0) = (sc_p = 0) && sc_p = sc_h)
  done;

  FC_Set.clear_caches ();
  (!map_ops, !bin_ops, !set_ops)

(* ------------------------------------------------------------------------- *)
(* Part 3: Signed & Big-Int (>2^128) Z Diff vs OCaml Map.Make(Z)/Set.Make(Z) *)
(* ------------------------------------------------------------------------- *)

let big_pos = BigZ.shift_left BigZ.one 130
let big_neg = BigZ.neg big_pos

let gen_signed_z_key (rng : Random.State.t) : BigZ.t =
  match Random.State.int rng 7 with
  | 0 -> z_of_int (Random.State.int rng 33 - 16)
  | 1 -> z_of_int (-1 - Random.State.int rng 500)
  | 2 -> BigZ.add big_pos (z_of_int (Random.State.int rng 17 - 8))
  | 3 -> BigZ.add big_neg (z_of_int (Random.State.int rng 17 - 8))
  | 4 ->
      let b = Random.State.int rng 80 in
      let v = BigZ.shift_left BigZ.one b in
      if Random.State.bool rng then v else BigZ.neg v
  | 5 -> BigZ.zero
  | _ -> z_of_int (Random.State.int rng 200 - 100)

let zmap_eq_ptree (tag : string) (ref_m : BigZ.t ZMap.t)
    (pure : BigZ.t Core.ptree) (hc : Hc_z.t) =
  let ref_b = ZMap.bindings ref_m in
  let p_b =
    List.sort (fun (k1, _) (k2, _) -> BigZ.compare k1 k2) (Core.pt_to_list pure)
  in
  let h_b =
    List.sort (fun (k1, _) (k2, _) -> BigZ.compare k1 k2) (Hc_z.to_list hc)
  in
  let list_eq a b =
    List.length a = List.length b
    && List.for_all2 (fun (k1, v1) (k2, v2) -> BigZ.equal k1 k2 && BigZ.equal v1 v2) a b
  in
  record_check (tag ^ ":z_bindings_pure") (list_eq ref_b p_b);
  record_check (tag ^ ":z_bindings_hc") (list_eq ref_b h_b);
  record_check (tag ^ ":z_cardinal")
    (ZMap.cardinal ref_m = Core.pt_cardinal pure
    && ZMap.cardinal ref_m = Hc_z.cardinal hc)

let run_part3_signed_z_diff (rng : Random.State.t) =
  let ops = ref 0 in
  for i = 0 to 119 do
    let m1 = ref ZMap.empty in
    let p1 = ref Core.pt_empty in
    let h1 = ref Hc_z.empty in
    let m2 = ref ZMap.empty in
    let p2 = ref Core.pt_empty in
    let h2 = ref Hc_z.empty in
    for _ = 0 to 19 do
      incr ops;
      let k = gen_signed_z_key rng in
      let v = z_of_int (Random.State.int rng 21 - 10) in
      (match Random.State.int rng 4 with
      | 0 | 1 ->
          m1 := ZMap.add k v !m1;
          p1 := Core.pt_add k v !p1;
          h1 := Hc_z.add k v !h1
      | 2 ->
          m1 := ZMap.remove k !m1;
          p1 := Core.pt_remove k !p1;
          h1 := Hc_z.remove k !h1
      | _ ->
          (* Full pt_replace including None deletions! *)
          let f = function
            | None -> if BigZ.lt v BigZ.zero then None else Some v
            | Some old ->
                let s = BigZ.add old v in
                if BigZ.equal (BigZ.erem s (z_of_int 3)) BigZ.zero then None
                else Some s
          in
          m1 := ZMap.update k f !m1;
          p1 := Core.pt_replace f k !p1;
          h1 := Hc_z.replace f k !h1);
      let k2 = gen_signed_z_key rng in
      let v2 = z_of_int (Random.State.int rng 21 - 10) in
      m2 := ZMap.add k2 v2 !m2;
      p2 := Core.pt_add k2 v2 !p2;
      h2 := Hc_z.add k2 v2 !h2
    done;
    let pfx = Printf.sprintf "p3_z_%d" i in
    zmap_eq_ptree (pfx ^ "_m1") !m1 !p1 !h1;
    zmap_eq_ptree (pfx ^ "_m2") !m2 !p2 !h2;

    (* Join, inter, diff on signed & >2^128 Z keys *)
    let j_ref = ZMap.union (fun _ a b -> Some (BigZ.max a b)) !m1 !m2 in
    let j_p = Core.pt_join ( == ) BigZ.equal (fun _ a b -> BigZ.max a b) !p1 !p2 in
    let j_h = Hc_z.join (fun _ a b -> BigZ.max a b) !h1 !h2 in
    zmap_eq_ptree (pfx ^ "_join") j_ref j_p j_h;

    let d_ref = ZMap.filter (fun k _ -> not (ZMap.mem k !m2)) !m1 in
    let d_p = Core.pt_diff ( == ) !p1 !p2 in
    let d_h = Hc_z.diff !h1 !h2 in
    zmap_eq_ptree (pfx ^ "_diff") d_ref d_p d_h;

    (* Non-idempotent replace_key (verifies HPT-02 fix over arbitrary signed Z!) *)
    let shape_pairs =
      List.filter_map
        (fun (k, _) ->
          if Random.State.int rng 3 = 0 then Some (k, gen_signed_z_key rng) else None)
        (ZMap.bindings !m1)
    in
    let shape_ref = List.fold_left (fun acc (k, k') -> ZMap.add k k' acc) ZMap.empty shape_pairs in
    let shape_pt = Core.pt_of_list shape_pairs in
    let rk_ref =
      ZMap.fold
        (fun k v acc ->
          let dst = match ZMap.find_opt k shape_ref with Some k' -> k' | None -> k in
          ZMap.update dst (function None -> Some v | Some old -> Some (BigZ.add old v)) acc)
        !m1 ZMap.empty
    in
    let rk_p = Core.pt_replace_key (fun _ a b -> BigZ.add a b) shape_pt !p1 in
    let rk_h = Hc_z.replace_key (fun _ a b -> BigZ.add a b) shape_pt !h1 in
    zmap_eq_ptree (pfx ^ "_replace_key") rk_ref rk_p rk_h;

    (* Signed Z set ops vs Set.Make(Z) *)
    let s1_ref = ZMap.fold (fun k _ acc -> ZSet.add k acc) !m1 ZSet.empty in
    let s2_ref = ZMap.fold (fun k _ acc -> ZSet.add k acc) !m2 ZSet.empty in
    let s1_p = Core.ps_of_list (ZSet.elements s1_ref) in
    let s2_p = Core.ps_of_list (ZSet.elements s2_ref) in
    let s1_h = Hc_set.of_list (ZSet.elements s1_ref) in
    let s2_h = Hc_set.of_list (ZSet.elements s2_ref) in
    let su_ref = ZSet.union s1_ref s2_ref in
    let su_p = Core.ps_union ( == ) s1_p s2_p in
    let su_h = Hc_set.union s1_h s2_h in
    record_check (pfx ^ "_zset_union")
      (ZSet.cardinal su_ref = Core.ps_cardinal su_p
      && ZSet.cardinal su_ref = Hc_set.cardinal su_h
      && ZSet.for_all (fun k -> Core.ps_mem k su_p && Hc_set.mem k su_h) su_ref);
    record_check (pfx ^ "_zset_subset")
      (ZSet.subset s1_ref su_ref
      && Core.ps_subset ( == ) s1_p su_p
      && Hc_set.subset s1_h su_h)
  done;
  !ops

(* ------------------------------------------------------------------------- *)
(* Part 4: Hash-Consing Canonicality & Short-Circuit Telemetry               *)
(* ------------------------------------------------------------------------- *)

let run_part4_hc_canonicality () =
  Hc_int.clear_table ();
  Hc_int.reset_stats ();
  Hc_set.clear_table ();
  Hc_set.reset_stats ();

  let keys = List.init 64 (fun i -> (z_of_int (i * 7 - 200), i * 3)) in
  let rev_keys = List.rev keys in
  let shuffled =
    List.sort (fun (k1, _) (k2, _) -> Int.compare (BigZ.hash k1) (BigZ.hash k2)) keys
  in
  let t_fwd = Hc_int.of_list keys in
  let t_rev = Hc_int.of_list rev_keys in
  let t_shuf = Hc_int.of_list shuffled in
  (* Mutate 5 keys then revert back to original values *)
  let t_mut =
    Hc_int.add (z_of_int (-200)) 999
      (Hc_int.remove (z_of_int (-193))
         (Hc_int.add (z_of_int 7000) 42 t_fwd))
  in
  let t_reverted =
    Hc_int.remove (z_of_int 7000)
      (Hc_int.add (z_of_int (-193)) 3
         (Hc_int.add (z_of_int (-200)) 0 t_mut))
  in

  let phys_fwd_rev = t_fwd == t_rev in
  let phys_fwd_shuf = t_fwd == t_shuf in
  let phys_fwd_reverted = t_fwd == t_reverted in
  let tag_eq_all =
    Hc_int.tag_of t_fwd = Hc_int.tag_of t_rev
    && Hc_int.tag_of t_fwd = Hc_int.tag_of t_shuf
    && Hc_int.tag_of t_fwd = Hc_int.tag_of t_reverted
    && Hc_int.tag_of t_fwd <> Hc_int.tag_of t_mut
  in
  record_check "p4_phys_fwd_rev" phys_fwd_rev;
  record_check "p4_phys_fwd_shuf" phys_fwd_shuf;
  record_check "p4_phys_fwd_reverted" phys_fwd_reverted;
  record_check "p4_tag_eq_all" tag_eq_all;

  (* Exercise fast_eq short-circuit on join/inter/is_included/equal/widen *)
  let j = Hc_int.join (fun _ a b -> max a b) t_fwd t_mut in
  let _ = Hc_int.is_included ( <= ) t_fwd j in
  let _ = Hc_int.equal t_fwd t_reverted in
  let _ = Hc_int.inter (fun _ a b -> Some (min a b)) t_fwd t_mut in
  let _ = Hc_int.widen (fun _ a b -> max a b) t_fwd t_mut in

  let st_map = Hc_int.stats () in
  record_check "p4_map_fast_eq_hits" (st_map.fast_eq_hits > 0);
  record_check "p4_map_intern_hits" (st_map.intern_hits > 0);

  (* Same for Hc_set *)
  let sk = List.init 64 (fun i -> z_of_int (i * 5 - 150)) in
  let s_fwd = Hc_set.of_list sk in
  let s_rev = Hc_set.of_list (List.rev sk) in
  let s_mut = Hc_set.add (z_of_int 9999) s_fwd in
  let s_rev_back = Hc_set.remove (z_of_int 9999) s_mut in
  let set_phys_ok = s_fwd == s_rev && s_fwd == s_rev_back in
  let _ = Hc_set.union s_fwd s_mut in
  let _ = Hc_set.subset s_fwd s_mut in
  let st_set = Hc_set.stats () in
  record_check "p4_set_phys_ok" set_phys_ok;
  record_check "p4_set_fast_eq_hits" (st_set.fast_eq_hits > 0);
  (phys_fwd_rev && phys_fwd_shuf && phys_fwd_reverted && tag_eq_all && set_phys_ok, st_map, st_set)

(* ------------------------------------------------------------------------- *)
(* Part 5: Mutation Testing (8 Injected Mutants, 100% Caught)                *)
(* ------------------------------------------------------------------------- *)

let run_part5_mutants () =
  let t1 = Core.pt_of_list [ (z_of_int 1, 10); (z_of_int 2, 20) ] in
  let t2 = Core.pt_of_list [ (z_of_int 2, 30); (z_of_int 3, 40) ] in
  let s1 = Core.ps_of_list [ z_of_int 1; z_of_int 2 ] in
  let s2 = Core.ps_of_list [ z_of_int 2; z_of_int 3 ] in
  let mutants =
    [
      ( "mut_1_unsound_fast_eq_true",
        let bad = Core.pt_join (fun _ _ -> true) Int.equal (fun _ a b -> max a b) t1 t2 in
        Core.pt_find (z_of_int 3) bad <> Some 40 );
      ( "mut_2_replace_no_collapse",
        let m0 = Core.pt_add (z_of_int 0) (z_of_int 10) (Core.pt_singleton (z_of_int 1) (z_of_int 20)) in
        let bad = Core.pt_replace_buggy (fun _ -> None) (z_of_int 0) m0 in
        Core.pt_is_singleton bad <> Some (z_of_int 1, z_of_int 20) );
      ( "mut_3_join_min_instead_of_max",
        let bad = Core.pt_join ( == ) Int.equal (fun _ a b -> min a b) t1 t2 in
        Core.pt_find (z_of_int 2) bad <> Some 30 );
      ( "mut_4_remove_noop",
        let good = Core.pt_remove (z_of_int 1) t1 in
        Core.pt_mem (z_of_int 1) t1 && not (Core.pt_mem (z_of_int 1) good) );
      ( "mut_5_is_included_inverted",
        Core.pt_is_included ( == ) Int.equal ( <= ) t1 (Core.pt_join ( == ) Int.equal (fun _ a b -> max a b) t1 t2)
        && not (Core.pt_is_included ( == ) Int.equal ( >= ) t1 (Core.pt_join ( == ) Int.equal (fun _ a b -> max a b) t1 t2)) );
      ( "mut_6_inter_keeps_unshared",
        let good = Core.pt_inter ( == ) Int.equal (fun _ a b -> Some (min a b)) t1 t2 in
        let bad = Core.pt_join ( == ) Int.equal (fun _ a b -> min a b) t1 t2 in
        Core.pt_cardinal good <> Core.pt_cardinal bad );
      ( "mut_7_pset_diff_swapped",
        let good = Core.ps_diff ( == ) s1 s2 in
        let bad = Core.ps_diff ( == ) s2 s1 in
        not (Core.ps_equal ( == ) good bad) );
      ( "mut_8_replace_key_idempotent_bug",
        let sh = Core.pt_singleton (z_of_int 0) (z_of_int 2) in
        let m = Core.pt_add (z_of_int 0) (z_of_int 10) (Core.pt_singleton (z_of_int 2) (z_of_int 10)) in
        let good = Core.pt_replace_key (fun _ a b -> BigZ.add a b) sh m in
        let bad = Core.pt_replace_key_buggy (fun _ a b -> BigZ.add a b) sh m in
        Core.pt_find (z_of_int 2) good <> Core.pt_find (z_of_int 2) bad );
    ]
  in
  List.iter (fun (name, caught) -> record_check ("p5_" ^ name) caught) mutants;
  mutants

let () =
  let seed =
    match Sys.getenv_opt "DIFF_SEED" with Some s -> int_of_string s | None -> 42
  in
  let out_path =
    match Sys.getenv_opt "DIFF_REPORT_OUT" with
    | Some s -> s
    | None -> "diff_report.json"
  in
  let rng = Random.State.make [| seed |] in

  let defects = run_part1_live_defects () in
  let (map_ops, bin_ops, set_ops) = run_part2_framac_diff rng in
  let signed_ops = run_part3_signed_z_diff rng in
  let (hc_canon_ok, st_map, st_set) = run_part4_hc_canonicality () in
  let mutants = run_part5_mutants () in

  let defects_repro = List.length (List.filter (fun d -> d.reproduced_live) defects) in
  let controls_ok = List.length (List.filter (fun d -> d.control_passed) defects) in
  let mutants_caught = List.length (List.filter snd mutants) in
  let passed = !mismatch_count = 0 && defects_repro = List.length defects && mutants_caught = List.length mutants in

  let oc = open_out out_path in
  Printf.fprintf oc "{\n";
  Printf.fprintf oc "  \"stage\": \"Hptmap_core\",\n";
  Printf.fprintf oc "  \"status\": \"%s\",\n" (if passed then "passed" else "failed");
  Printf.fprintf oc "  \"frama_c_version\": \"35.0~~dev (Bromine)\",\n";
  Printf.fprintf oc "  \"docker_image\": \"framac-dropin-src:local\",\n";
  Printf.fprintf oc "  \"network\": \"none\",\n";
  Printf.fprintf oc "  \"seed\": %d,\n" seed;
  Printf.fprintf oc "  \"total_checks\": %d,\n" !total_checks;
  Printf.fprintf oc "  \"unexpected_mismatches\": %d,\n" !mismatch_count;
  Printf.fprintf oc "  \"mismatches\": [%s],\n"
    (String.concat ", "
       (List.map (fun m -> "\"" ^ json_escape m ^ "\"") (List.rev !mismatches)));
  Printf.fprintf oc "  \"live_defects\": [\n";
  List.iteri
    (fun idx d ->
      Printf.fprintf oc
        "    {\"id\": \"%s\", \"github_issue\": %d, \"upstream_location\": \"%s\", \"reproduced_live\": %b, \"control_passed\": %b, \"rocq_buggy_model_matched\": %b, \"verified_fixed_ok\": %b, \"summary\": \"%s\"}%s\n"
        d.id d.github_issue (json_escape d.upstream_location) d.reproduced_live
        d.control_passed d.rocq_buggy_model_matched d.verified_fixed_ok
        (json_escape d.summary)
        (if idx + 1 < List.length defects then "," else ""))
    defects;
  Printf.fprintf oc "  ],\n";
  Printf.fprintf oc "  \"part_1_live_defects\": {\"total\": %d, \"reproduced\": %d, \"controls_passed\": %d},\n"
    (List.length defects) defects_repro controls_ok;
  Printf.fprintf oc "  \"part_2_framac_diff\": {\"map_pairs\": 120, \"set_pairs\": 100, \"stateful_map_ops\": %d, \"binary_combinator_ops\": %d, \"set_ops\": %d, \"cache_modes_tested\": [\"NoCache\", \"TemporaryCache\", \"PersistentCache\"]},\n"
    map_ops bin_ops set_ops;
  Printf.fprintf oc "  \"part_3_signed_z_diff\": {\"pairs\": 120, \"stateful_ops\": %d, \"includes_negative_and_gt_2p128\": true},\n"
    signed_ops;
  Printf.fprintf oc "  \"part_4_hash_consing\": {\"canonical_phys_eq_ok\": %b, \"map_intern_calls\": %d, \"map_intern_hits\": %d, \"map_fast_eq_calls\": %d, \"map_fast_eq_hits\": %d, \"set_fast_eq_hits\": %d},\n"
    hc_canon_ok st_map.intern_calls st_map.intern_hits st_map.fast_eq_calls
    st_map.fast_eq_hits st_set.fast_eq_hits;
  Printf.fprintf oc "  \"part_5_mutants\": {\"total\": %d, \"caught\": %d, \"cases\": [%s]}\n"
    (List.length mutants) mutants_caught
    (String.concat ", "
       (List.map
          (fun (n, c) -> Printf.sprintf "{\"name\": \"%s\", \"caught\": %b}" n c)
          mutants));
  Printf.fprintf oc "}\n";
  close_out oc;

  Printf.printf
    "[diff] status=%s checks=%d mismatches=%d live_defects=%d/%d mutants=%d/%d hc_fast_eq_hits=%d\n"
    (if passed then "passed" else "failed")
    !total_checks !mismatch_count defects_repro (List.length defects)
    mutants_caught (List.length mutants) st_map.fast_eq_hits;
  if not passed then (
    List.iter (fun m -> Printf.eprintf "  MISMATCH: %s\n" m) (List.rev !mismatches);
    exit 1)
