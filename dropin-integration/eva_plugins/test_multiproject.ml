(* Offline multi-project, Project.copy, Project.clear, and Project.save/load
   regression harness for ALL 8 verified Eva domain plugins:
     verified-sign, verified-equality, verified-taint, verified-symbolic-locs,
     verified-octagon, verified-gauges, verified-bitwise, verified-multidim.

   Runs inside framac-dropin-src:local via run_multiproject_test.sh in two modes
   controlled by environment variable MP_TEST_MODE:
     - "check_and_save": verifies two live projects ("default" = proj_a and
       "proj_b") analyzed via -then-on with all 8 verified domains active,
       checks strict interning isolation, Project.copy, Project.create_by_copy,
       Project.clear, and saves both projects to MP_SAV_A and MP_SAV_B.
     - "verify_reloaded": runs in a brand-new Frama-C process (all Weak.Make
       hash-consing tables start empty), loads MP_SAV_A and MP_SAV_B, verifies
       every unmarshaled + rehashed state, checks zero cross-project leakage,
       exercises Eva.Results queries, Project.create_by_copy, and clearing +
       re-computing Eva in the reloaded project. *)

open Frama_c_kernel
module G = Dropin_glue
module B = Dropin_bridge

let total = ref 0
let failures = ref 0

let check name cond =
  incr total;
  if not cond then (
    incr failures;
    Printf.eprintf "[FAIL] %s\n%!" name
  )

let check_no_exn name f =
  try check name (f ())
  with exn ->
    incr total;
    incr failures;
    Printf.eprintf "[FAIL/EXN] %s: %s\n%!" name (Printexc.to_string exn)

let base_names_in_glue () : string list =
  G.Base_table.fold (fun _ b acc ->
    match b with
    | Base.Var (vi, _) -> vi.Cil_types.vname :: acc
    | _ -> acc) []

let base_names_in_bij () : string list =
  B.Bij_rev.fold (fun _ b acc ->
    match b with
    | Base.Var (vi, _) -> vi.Cil_types.vname :: acc
    | _ -> acc) []

let has_prefix pre s =
  let lp = String.length pre in
  String.length s >= lp && String.sub s 0 lp = pre

let any_with_prefix pre l = List.exists (has_prefix pre) l

let check_bij_roundtrip label =
  let ok = ref true in
  let count = ref 0 in
  B.Bij_rev.iter (fun id b ->
    incr count;
    let id' = B.bijective_bid b in
    if not (Z.equal id' (Z.of_int id)) then ok := false;
    match B.base_of_bijective_bid (Z.of_int id) with
    | Some b' when Base.equal b b' -> ()
    | _ -> ok := false);
  check (label ^ ": Bij_rev non-empty and bijective round-trip holds") (!count > 0 && !ok)

let check_glue_roundtrip label =
  let ok = ref true in
  let count = ref 0 in
  G.Base_table.iter (fun id b ->
    incr count;
    if Base.id b <> id then ok := false;
    match G.base_of_zid (Z.of_int id) with
    | Some b' when Base.equal b b' -> ()
    | _ -> ok := false);
  check (label ^ ": Base_table non-empty and zid round-trip holds") (!count > 0 && !ok)

let check_main_var_exact label var_name expected =
  check_no_exn (Printf.sprintf "%s: %s == %d" label var_name expected) (fun () ->
    let kf = Globals.Functions.find_by_name "main" in
    let ret = Kernel_function.find_return kf in
    let vi = Globals.Vars.find_from_astinfo var_name Cil_types.Global in
    let r = Eva.Results.(before ret |> eval_var vi |> as_cvalue) in
    match Cvalue.V.project_ival r with
    | iv ->
      (match Ival.project_small_set iv with
       | Some [ z ] -> Z.equal z (Z.of_int expected)
       | _ -> false)
    | exception _ -> false)

let check_main_var_range label var_name lo hi =
  check_no_exn (Printf.sprintf "%s: %s in [%d..%d]" label var_name lo hi) (fun () ->
    let kf = Globals.Functions.find_by_name "main" in
    let ret = Kernel_function.find_return kf in
    let vi = Globals.Vars.find_from_astinfo var_name Cil_types.Global in
    let r = Eva.Results.(before ret |> eval_var vi |> as_cvalue) in
    match Cvalue.V.project_ival r with
    | iv ->
      let target = Ival.inject_range (Some (Z.of_int lo)) (Some (Z.of_int hi)) in
      Ival.is_included iv target && not (Ival.is_bottom iv)
    | exception _ -> false)

let check_all_verified_domain_stores_present label =
  let expected = [
    "verified-sign";
    "verified-equality";
    "verified-taint";
    "verified-symbolic-locs";
    "verified-octagon";
    "verified-gauges";
    "verified-bitwise";
    "verified-multidim";
  ] in
  let found = ref [] in
  State_builder.States.iter (fun name _ _ _ ->
    List.iter (fun dom ->
      let marker = "Eva.Domain_store.Make(" ^ dom ^ ":" in
      if has_prefix marker name && not (List.mem dom !found) then
        found := dom :: !found) expected);
  List.iter (fun dom ->
    check (Printf.sprintf "%s: Domain_store registered for %s" label dom)
      (List.mem dom !found)) expected

let check_project_a label =
  check (label ^ ": Eva.Analysis.is_computed") (Eva.Analysis.is_computed ());
  check_all_verified_domain_stores_present label;
  check_glue_roundtrip label;
  check_bij_roundtrip label;
  check (label ^ ": Typ_table non-empty") (G.Typ_table.length () > 0);
  let glue_names = base_names_in_glue () in
  let bij_names = base_names_in_bij () in
  check (label ^ ": Base_table contains proj_a vars and zero proj_b vars")
    (any_with_prefix "pa_" glue_names && not (any_with_prefix "pb_" glue_names));
  check (label ^ ": Bij_rev contains proj_a vars and zero proj_b vars")
    (any_with_prefix "pa_" bij_names && not (any_with_prefix "pb_" bij_names));
  check_main_var_exact label "pa_diff" 0;
  check_main_var_exact label "pa_res_arr" 4;
  check_main_var_range label "pa_masked" 0 255

let check_project_b label =
  check (label ^ ": Eva.Analysis.is_computed") (Eva.Analysis.is_computed ());
  check_all_verified_domain_stores_present label;
  check_glue_roundtrip label;
  check_bij_roundtrip label;
  check (label ^ ": Typ_table non-empty") (G.Typ_table.length () > 0);
  let glue_names = base_names_in_glue () in
  let bij_names = base_names_in_bij () in
  check (label ^ ": Base_table contains proj_b vars and zero proj_a vars")
    (any_with_prefix "pb_" glue_names && not (any_with_prefix "pa_" glue_names));
  check (label ^ ": Bij_rev contains proj_b vars and zero proj_a vars")
    (any_with_prefix "pb_" bij_names && not (any_with_prefix "pa_" bij_names));
  check_main_var_exact label "pb_diff" 0;
  check_main_var_exact label "pb_res_arr" 13;
  check_main_var_range label "pb_masked" 0 15

let find_project name =
  let res = ref None in
  Project.iter_on_projects (fun p ->
    if String.equal (Project.get_name p) name then res := Some p);
  match !res with Some p -> p | None -> failwith ("project not found: " ^ name)

let run_check_and_save () =
  let sav_a = Option.value ~default:"/tmp/mp_proj_a.sav" (Sys.getenv_opt "MP_SAV_A") in
  let sav_b = Option.value ~default:"/tmp/mp_proj_b.sav" (Sys.getenv_opt "MP_SAV_B") in
  let proj_a = find_project "default" in
  let proj_b = find_project "proj_b" in

  Project.on proj_a (fun () -> check_project_a "live_proj_a") ();
  Project.on proj_b (fun () -> check_project_b "live_proj_b") ();
  (* Switch back to proj_a again to verify repeated switches stay isolated *)
  Project.on proj_a (fun () -> check_project_a "live_proj_a_after_b") ();

  (* Exercise Project.copy on every verified adapter State_builder state *)
  let proj_copy_dst = Project.create "mp_copy_dst" in
  let adapter_states = ref [] in
  State_builder.States.iter ~prj:proj_a (fun name _ _ _ ->
    if has_prefix "Dropin_glue." name
       || has_prefix "Dropin_bridge." name
       || has_prefix "Verified_" name
       || has_prefix "Eva.Domain_store.Make(verified-" name
    then
      try adapter_states := State.get name :: !adapter_states
      with _ -> ());
  check "live_proj_a: discovered >= 20 verified adapter/Domain_store states"
    (List.length !adapter_states >= 20);
  check_no_exn "Project.copy succeeds on ALL verified adapter + Domain_store states" (fun () ->
    let sel = State_selection.of_list !adapter_states in
    Project.copy ~selection:sel ~src:proj_a proj_copy_dst;
    true);

  (* Project.clear on proj_copy_dst resets interning tables without affecting proj_a *)
  Project.clear ~project:proj_copy_dst ();
  Project.on proj_copy_dst (fun () ->
    check "Project.clear: resets Base_table, Typ_table, Bij_tbl, Bij_rev to 0"
      (G.Base_table.length () = 0
       && G.Typ_table.length () = 0
       && G.Typ_counter.get () = 0
       && B.Bij_tbl.length () = 0
       && B.Bij_rev.length () = 0
       && B.Bij_counter.get () = 0)) ();
  Project.on proj_a (fun () -> check_project_a "live_proj_a_after_clear_copy") ();
  Project.remove ~project:proj_copy_dst ();

  (* Project.create_by_copy (full marshal/unmarshal copy of proj_a) *)
  check_no_exn "Project.create_by_copy succeeds on proj_a with all 8 verified domains" (fun () ->
    let proj_dup = Project.create_by_copy ~last:false ~src:proj_a "mp_dup_a" in
    Project.on proj_dup (fun () -> check_project_a "create_by_copy_proj_a") ();
    Project.remove ~project:proj_dup ();
    true);

  (* Save both projects to disk for fresh-process reload verification *)
  check_no_exn "Project.save proj_a" (fun () ->
    Project.save ~project:proj_a (Filepath.of_string sav_a); true);
  check_no_exn "Project.save proj_b" (fun () ->
    Project.save ~project:proj_b (Filepath.of_string sav_b); true)

let run_verify_reloaded () =
  let sav_a = Option.value ~default:"/tmp/mp_proj_a.sav" (Sys.getenv_opt "MP_SAV_A") in
  let sav_b = Option.value ~default:"/tmp/mp_proj_b.sav" (Sys.getenv_opt "MP_SAV_B") in
  let proj_a = ref None and proj_b = ref None in
  check_no_exn "fresh process: Project.load proj_a.sav" (fun () ->
    proj_a := Some (Project.load ~name:"reloaded_proj_a" (Filepath.of_string sav_a));
    true);
  check_no_exn "fresh process: Project.load proj_b.sav" (fun () ->
    proj_b := Some (Project.load ~name:"reloaded_proj_b" (Filepath.of_string sav_b));
    true);
  match !proj_a, !proj_b with
  | Some pa, Some pb ->
    Project.on pa (fun () -> check_project_a "reloaded_proj_a") ();
    Project.on pb (fun () -> check_project_b "reloaded_proj_b") ();
    Project.on pa (fun () -> check_project_a "reloaded_proj_a_after_b") ();

    (* Verify re-running Eva after clearing Eva.Analysis.self in a reloaded copy *)
    check_no_exn "reloaded_proj_a: clear Eva and recompute all 8 domains cleanly" (fun () ->
      let pa_re = Project.create_by_copy ~last:false ~src:pa "reloaded_recompute" in
      Project.on pa_re (fun () ->
        let sel = State_selection.with_dependencies Eva.Analysis.self in
        Project.clear ~selection:sel ();
        Eva.Analysis.compute ();
        check_project_a "reloaded_recomputed_proj_a") ();
      Project.remove ~project:pa_re ();
      true);
    Project.remove ~project:pa ();
    Project.remove ~project:pb ()
  | _ -> ()

let main () =
  match Sys.getenv_opt "MP_TEST_MODE" with
  | Some "check_and_save" ->
    let cur = Project.get_name (Project.current ()) in
    if String.equal cur "default" then
      ignore (Project.create "proj_b")
    else if String.equal cur "proj_b" then begin
      run_check_and_save ();
      Printf.printf "[test_multiproject:check_and_save] total=%d passed=%d failed=%d\n%!"
        !total (!total - !failures) !failures;
      if !failures > 0 then exit 1
    end
  | Some "verify_reloaded" ->
    run_verify_reloaded ();
    Printf.printf "[test_multiproject:verify_reloaded] total=%d passed=%d failed=%d\n%!"
      !total (!total - !failures) !failures;
    if !failures > 0 then exit 1
  | _ -> ()

let () = Boot.Main.extend main
