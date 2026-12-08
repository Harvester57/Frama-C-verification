(* Part D, model side: replays the rows the in-process probe
   (diff_probe_upstream.ml) read from live Frama-C WP against the extracted
   model.  Usage: partd_model PROBE.jsonl > partd_model.json
   - steps: the live step tree of a goal becomes a model sequent (atomic step
     -> SHave, branch -> SBranch, either -> SEither) and, for every live step
     id k, api_tac_absurd_upstream k must select a step iff live step k is
     atomic (same global pre-order numbering as Conditions.index), while
     api_tac_absurd k selects it iff it is also top-level; the live ids must
     be exactly 0..n-1 in pre-order;
   - lit: Cfloat.code_lit under -wp-model real against
     api_parse_literal_upstream (same rational, or an error iff None);
   - name: LogicUsage.get_name against api_why3_name_upstream, with the
     symbols of the file in lv_id order, and api_why3_name injective. *)
module BigZ = Z
open Wp_backend_core_rocq
module Z = BigZ
module J = Yojson.Basic
module U = Yojson.Basic.Util

let failures = ref []
let fail fmt = Printf.ksprintf (fun s -> failures := s :: !failures) fmt

(* ---------- steps ---------- *)

(* model step, list of (id, atomic, top) in pre-order *)
let rec to_seq top (l : J.t list) acc =
  match l with
  | [] -> (SNil, acc)
  | j :: r ->
    let st, acc = to_step top j acc in
    let rest, acc = to_seq top r acc in
    (SCons (st, rest), acc)

and to_step top (j : J.t) acc =
  let id = U.to_int (U.member "id" j) in
  match U.to_string (U.member "k" j) with
  | "branch" ->
    let acc = (id, false, top) :: acc in
    let a, acc = to_seq false (U.to_list (U.member "then" j)) acc in
    let b, acc = to_seq false (U.to_list (U.member "else" j)) acc in
    (SBranch (FTrue, a, b), acc)
  | "either" ->
    let acc = (id, false, top) :: acc in
    let rec cases l acc =
      match l with
      | [] -> (CNil, acc)
      | c :: r ->
        let q, acc = to_seq false (U.to_list c) acc in
        let rest, acc = cases r acc in
        (CCons (q, rest), acc)
    in
    let cs, acc = cases (U.to_list (U.member "cases" j)) acc in
    (SEither cs, acc)
  | _ -> (SHave FTrue, (id, true, top) :: acc)

let goals = ref 0
let steps_checked = ref 0
let nested_atomic = ref 0
let branches = ref 0

let check_steps src goal hyps =
  incr goals;
  let hs, acc = to_seq true hyps [] in
  let ids = List.rev acc in
  let sq = (hs, FFalse) in
  List.iteri
    (fun i (id, _, _) -> if i <> id then fail "%s %s: live step %d at pre-order position %d" src goal id i)
    ids;
  if qsize hs <> List.length ids then fail "%s %s: model size %d vs %d live steps" src goal (qsize hs) (List.length ids);
  List.iter
    (fun (id, atomic, top) ->
      incr steps_checked;
      if atomic && not top then incr nested_atomic;
      if not atomic then incr branches;
      if (api_tac_absurd_upstream id sq <> None) <> atomic then
        fail "%s %s: api_tac_absurd_upstream %d disagrees with live kind" src goal id;
      if (api_tac_absurd id sq <> None) <> (atomic && top) then
        fail "%s %s: api_tac_absurd %d disagrees with live top-level kind" src goal id)
    ids

(* ---------- literals ---------- *)

let lits = ref 0
let lit_errors = ref 0
let lit_zero = ref 0

let check_lit src lit res =
  incr lits;
  let model = api_parse_literal_upstream lit in
  match (U.member "error" res, U.member "num" res, model) with
  | `String _, _, None -> incr lit_errors
  | `String e, _, Some _ -> fail "%s: literal %s: live error %s, model parses it" src lit e
  | _, `String n, Some (mn, md) ->
    let n = Z.of_string n and d = Z.of_string (U.to_string (U.member "den" res)) in
    if Z.equal n Z.zero then incr lit_zero;
    if not (Z.equal (Z.mul n md) (Z.mul mn d)) then
      fail "%s: literal %s: live %s/%s, model %s/%s" src lit (Z.to_string n) (Z.to_string d) (Z.to_string mn)
        (Z.to_string md)
  | _, `String _, None -> fail "%s: literal %s: live parses it, model None" src lit
  | _ -> fail "%s: literal %s: unexpected live result %s" src lit (J.to_string res)

(* ---------- names ---------- *)

let names : (string, (string * int * string) list) Hashtbl.t = Hashtbl.create 16
let name_rows = ref 0
let live_collisions = ref 0

let check_names () =
  Hashtbl.iter
    (fun src rows ->
      let rows = List.sort_uniq (fun (_, a, _) (_, b, _) -> compare a b) rows in
      let db = List.map (fun (n, o, _) -> (n, o)) rows in
      List.iter
        (fun (n, o, wp) ->
          incr name_rows;
          let m = api_why3_name_upstream db n o in
          if m <> wp then fail "%s: %s#%d live name %s, model %s" src n o wp m)
        rows;
      let wps = List.map (fun (_, _, w) -> w) rows in
      if List.length (List.sort_uniq compare wps) < List.length wps then incr live_collisions;
      let fx = List.map (fun (n, o) -> api_why3_name db n o) db in
      if List.length (List.sort_uniq compare fx) < List.length fx then fail "%s: api_why3_name not injective" src)
    names

let () =
  let ic = open_in Sys.argv.(1) in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" then begin
         let j = J.from_string line in
         let src = U.to_string (U.member "src" j) in
         match U.to_string (U.member "kind" j) with
         | "steps" -> (
           let goal = U.to_string (U.member "goal" j) in
           match U.member "hyps" j with
           | `List hyps -> check_steps src goal hyps
           | _ -> fail "%s %s: probe error %s" src goal (J.to_string (U.member "error" j)))
         | "lit" -> check_lit src (U.to_string (U.member "lit" j)) (U.member "res" j)
         | "name" ->
           let r = (U.to_string (U.member "acsl" j), U.to_int (U.member "order" j), U.to_string (U.member "wp" j)) in
           Hashtbl.replace names src (r :: (try Hashtbl.find names src with Not_found -> []))
         | k -> fail "unknown probe row kind %s" k
       end
     done
   with End_of_file -> ());
  close_in ic;
  check_names ();
  let out =
    `Assoc
      [ ("goals", `Int !goals); ("steps_checked", `Int !steps_checked); ("nested_atomic_steps", `Int !nested_atomic);
        ("branch_steps", `Int !branches); ("literals", `Int !lits); ("literal_errors", `Int !lit_errors);
        ("literals_parsed_zero", `Int !lit_zero); ("name_rows", `Int !name_rows);
        ("files_with_live_name_collision", `Int !live_collisions);
        ("failures", `List (List.rev_map (fun s -> `String s) !failures)) ]
  in
  print_endline (J.pretty_to_string out)
