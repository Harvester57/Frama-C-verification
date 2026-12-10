(* Part D: in-process probe of live Frama-C WP, Region, and Qed internals
   (frama-c.kernel, frama-c-wp.core, frama-c-region.core, qed, yojson),
   loaded with -load-module. Writes JSON to $DIFF_UPSTREAM_OUT.

   Checks performed against live upstream internals:
   1. tac_bitrange_land_any_zero (#425): Wp.bitrange (positive-land=false) on
      land(x,y) <= 0 emits a subgoal that evaluates to True at x=-1, y=1.
   2. tac_bitrange_land_any_neg (#425 line 61): Wp.bitrange (positive-land=false)
      on land(x,y) <= -5 emits a subgoal that evaluates to True at x=-6, y=0.
   3. tac_bitrange_positive_safe: Wp.bitrange (positive-land=true) on
      land(x,y) <= 0 evaluates to False at x=-1, y=1.
   4. qed_cbits_witness_values: Cint.l_and/l_or/l_xor/l_not agree with Zarith
      on concrete integers including (-1 & 1) = 1 and (-6 & 0) = 0.
   5. vset_is_empty_descr_bug (Vset.ml:182): Vset.is_empty on non-empty Descr
      fails to simplify to False (treats element term as a set).
   6. vset_sub_range_empty_bug (Vset.ml:105): Vset.sub_range [5..2] [0..0]
      returns False on an empty sub-range.
   7. wpreached_por_true_bug (wpReached.ml:62): WpReached.is_predicate true
      (true || false) returns false, while is_predicate false (false || true)
      is false (sound).
   8. sigma_framing_and_writes: Sigma.havoc_chunk changes only the targeted
      chunk in Sigma.writes and preserves disjoint chunks in Sigma.assigned.
   9. tactical_registry_complete: all 13 tactical IDs across the 11 audited
      WP tactical modules resolve via Tactical.lookup.
   10. region_ranges_gcd_and_merge: Region.Ranges.gcd matches mathematical gcd
       and Region.Ranges.merge preserves sorted non-overlapping ranges. *)

open Frama_c_kernel
open Wp
module F = Lang.F

let out_file = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json"

class dummy_feedback (pool : F.pool) : Tactical.feedback =
  object
    val mutable title = ""
    val mutable err : string option = None
    method pool = pool
    method interactive = false
    method get_title = title
    method has_error = err <> None
    method get_error = err
    method set_title : 'a. 'a Tactical.formatter =
      fun fmt -> Format.kasprintf (fun s -> title <- s) fmt
    method set_descr : 'a. 'a Tactical.formatter =
      fun fmt -> Format.kasprintf (fun _ -> ()) fmt
    method set_error : 'a. 'a Tactical.formatter =
      fun fmt -> Format.kasprintf (fun s -> err <- Some s) fmt
    method update_field :
      'a. ?enabled:bool -> ?title:string -> ?tooltip:string ->
      ?range:bool -> ?vmin:int -> ?vmax:int ->
      ?filter:(F.term -> bool) -> 'a Tactical.field -> unit =
      fun ?enabled:_ ?title:_ ?tooltip:_ ?range:_ ?vmin:_ ?vmax:_ ?filter:_ _ -> ()
  end

let eval_pred_with (assign : (F.var * F.term) list) (p : F.pred) : bool option =
  let subst t =
    match F.repr t with
    | Qed.Logic.Fvar v -> List.assq v assign
    | _ -> raise Not_found
  in
  let p' = Lang.p_subst subst p in
  match F.is_true (F.e_prop p') with
  | Qed.Logic.Yes -> Some true
  | Qed.Logic.No -> Some false
  | Qed.Logic.Maybe -> None

let set_checkbox (tac : Tactical.t) (param_id : string) (v : bool) : unit =
  match Tactical.lookup_param tac ~id:param_id with
  | Tactical.Checkbox field -> tac#set_field field v
  | _ -> failwith ("parameter is not a checkbox: " ^ param_id)

let probe_bitrange (pool : F.pool) (positive_land : bool) (bound : int) (vx : int) (vy : int) : bool option =
  let tac = Tactical.lookup ~id:"Wp.bitrange" in
  tac#reset;
  set_checkbox tac "positive-land" positive_land;
  let x = Lang.freshvar ~basename:"x" Lang.t_int in
  let y = Lang.freshvar ~basename:"y" Lang.t_int in
  let goal = F.p_leq (Cint.l_and (F.e_var x) (F.e_var y)) (F.e_int bound) in
  let fb = new dummy_feedback pool in
  match tac#select fb (Tactical.Clause (Tactical.Goal goal)) with
  | Tactical.Applicable proc ->
    let subgoals = proc (Conditions.empty, goal) in
    let assign = [ (x, F.e_int vx); (y, F.e_int vy) ] in
    let all_true =
      subgoals <> []
      && List.for_all
           (fun (_, (_, g)) -> eval_pred_with assign g = Some true)
           subgoals
    in
    let any_false =
      List.exists
        (fun (_, (_, g)) -> eval_pred_with assign g = Some false)
        subgoals
    in
    if all_true then Some true
    else if any_false then Some false
    else None
  | _ -> None

let int_of_term t =
  match F.repr t with Qed.Logic.Kint z -> Some z | _ -> None

let probe_qed_cbits () : bool * int * int =
  let rollback = Cint.configure Cint.Machine in
  let vals = [ -8; -6; -1; 0; 1; 5; 7; 15; 255 ] in
  let ok = ref true and count = ref 0 and folded = ref 0 in
  let check_op t expected =
    incr count;
    match int_of_term t with
    | Some z ->
      incr folded;
      if not (Z.equal z expected) then ok := false
    | None -> ()
  in
  List.iter
    (fun a ->
      let za = Z.of_int a in
      check_op (Cint.l_not (F.e_int a)) (Z.lognot za);
      List.iter
        (fun b ->
          let zb = Z.of_int b in
          check_op (Cint.l_and (F.e_int a) (F.e_int b)) (Z.logand za zb);
          check_op (Cint.l_or (F.e_int a) (F.e_int b)) (Z.logor za zb);
          check_op (Cint.l_xor (F.e_int a) (F.e_int b)) (Z.logxor za zb))
        vals)
    vals;
  let w1 = int_of_term (Cint.l_and (F.e_int (-1)) (F.e_int 1)) = Some Z.one in
  let w2 = int_of_term (Cint.l_and (F.e_int (-6)) (F.e_int 0)) = Some Z.zero in
  rollback ();
  (!ok && !folded > 0 && w1 && w2, !count, !folded)

let probe_vset () : bool * bool =
  let module Vset = Wp__.Vset in
  let x = Lang.freshvar ~basename:"x" Lang.t_int in
  let emp = Vset.is_empty [ Vset.Descr ([ x ], F.e_var x, F.p_true) ] in
  let descr_bug = F.is_true (F.e_prop emp) <> Qed.Logic.No in
  let sub = Vset.sub_range (F.e_int 5) (F.e_int 2) (Some (F.e_int 0)) (Some (F.e_int 0)) in
  let sub_bug = F.is_true (F.e_prop sub) = Qed.Logic.No in
  (descr_bug, sub_bug)

let probe_wpreached () : bool =
  let p_tf = Logic_const.unnamed (Cil_types.Por (Logic_const.ptrue, Logic_const.pfalse)) in
  let p_ft = Logic_const.unnamed (Cil_types.Por (Logic_const.pfalse, Logic_const.ptrue)) in
  let bug_true = not (WpReached.is_predicate true p_tf) in
  let sound_false = not (WpReached.is_predicate false p_ft) in
  bug_true && sound_false

module TestChunk = Sigma.Make (struct
  type t = int
  let self = "wg_probe_chunk"
  let hash i = i
  let equal = Int.equal
  let compare = Int.compare
  let pretty fmt i = Format.fprintf fmt "C%d" i
  let tau_of_chunk _ = Lang.t_int
  let basename_of_chunk i = Printf.sprintf "c%d" i
  let is_init _ = false
  let is_primary _ = true
  let is_framed _ = false
end)

let probe_sigma () : bool =
  let pre = Sigma.create () in
  let v1_pre = TestChunk.get pre 1 in
  let v2_pre = TestChunk.get pre 2 in
  let post = Sigma.havoc_chunk pre (TestChunk.chunk 1) in
  let v1_post = TestChunk.get post 1 in
  let v2_post = TestChunk.get post 2 in
  let w = Sigma.writes ~pre ~post in
  let c1_written = Sigma.Domain.mem (TestChunk.chunk 1) w in
  let c2_clean = not (Sigma.Domain.mem (TestChunk.chunk 2) w) in
  let v1_changed = not (F.Var.equal v1_pre v1_post) in
  let v2_same = F.Var.equal v2_pre v2_post in
  let assigned_preds = Bag.elements (Sigma.assigned ~pre ~post (TestChunk.singleton 1)) in
  let assigned_ok = List.for_all (fun p -> F.is_true (F.e_prop p) = Qed.Logic.Yes) assigned_preds in
  c1_written && c2_clean && v1_changed && v2_same && assigned_ok

let probe_tacticals () : bool * int =
  let ids =
    [ "Wp.array"; "Wp.bitrange"; "Wp.bitwised"; "Wp.choice"; "Wp.absurd";
      "Wp.contrapose"; "Wp.compound"; "Wp.filter"; "Wp.instance";
      "Wp.normal_form"; "Wp.range"; "Wp.sequence"; "Wp.unfold" ]
  in
  let found =
    List.fold_left
      (fun acc id ->
        match Tactical.lookup ~id with
        | _ -> acc + 1
        | exception Not_found -> acc)
      0 ids
  in
  (found = List.length ids, found)

let rec math_gcd a b = if b = 0 then abs a else math_gcd b (a mod b)

let probe_region_ranges () : bool * int =
  let module Ranges = Region__.Ranges in
  let ok = ref true and n = ref 0 in
  for a = 1 to 24 do
    for b = 1 to 24 do
      incr n;
      if Ranges.gcd a b <> math_gcd a b then ok := false
    done
  done;
  let r1 = Ranges.range ~offset:0 ~length:4 "a" in
  let r2 = Ranges.range ~offset:8 ~length:4 "b" in
  let r3 = Ranges.range ~offset:2 ~length:8 "c" in
  let m = Ranges.merge (fun x y -> x.data ^ "+" ^ y.data) (Ranges.merge (fun x _ -> x.data) r1 r2) r3 in
  let prev_end = ref (-1) and count = ref 0 in
  Ranges.iteri
    (fun rg ->
      incr count;
      if rg.offset < !prev_end || rg.length <= 0 then ok := false;
      prev_end := rg.offset + rg.length)
    m;
  (!ok && !count > 0, !n)

let () =
  Boot.Main.extend (fun () ->
      let pool = Lang.new_pool () in
      Lang.local ~pool (fun () ->
          let br_zero = probe_bitrange pool false 0 (-1) 1 = Some true in
          let br_neg = probe_bitrange pool false (-5) (-6) 0 = Some true in
          let br_pos_safe = probe_bitrange pool true 0 (-1) 1 = Some false in
          let qed_ok, qed_checks, qed_folded = probe_qed_cbits () in
          let vset_descr_bug, vset_sub_bug = probe_vset () in
          let wpr_ok = probe_wpreached () in
          let sigma_ok = probe_sigma () in
          let tac_ok, tac_count = probe_tacticals () in
          let reg_ok, reg_gcd_checks = probe_region_ranges () in
          let json =
            `Assoc
              [
                ( "checks",
                  `Assoc
                    [
                      ("tac_bitrange_land_any_zero", `Bool br_zero);
                      ("tac_bitrange_land_any_neg", `Bool br_neg);
                      ("tac_bitrange_positive_safe", `Bool br_pos_safe);
                      ("qed_cbits_witness_values", `Bool qed_ok);
                      ("vset_is_empty_descr_bug", `Bool vset_descr_bug);
                      ("vset_sub_range_empty_bug", `Bool vset_sub_bug);
                      ("wpreached_por_true_bug", `Bool wpr_ok);
                      ("sigma_framing_and_writes", `Bool sigma_ok);
                      ("tactical_registry_complete", `Bool tac_ok);
                      ("region_ranges_gcd_and_merge", `Bool reg_ok);
                    ] );
                ( "details",
                  `Assoc
                    [
                      ("qed_cbits_grid_checks", `Int qed_checks);
                      ("qed_cbits_folded_checks", `Int qed_folded);
                      ("tacticals_resolved", `Int tac_count);
                      ("region_gcd_grid_checks", `Int reg_gcd_checks);
                    ] );
              ]
          in
          let oc = open_out out_file in
          output_string oc (Yojson.Basic.pretty_to_string json ^ "\n");
          close_out oc;
          Printf.printf "[diff-D] in-process WP/Region/Qed probe written to %s\n" out_file)
        ())
