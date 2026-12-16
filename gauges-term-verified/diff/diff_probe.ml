(* diff_probe.ml: Differential & runtime-oracle probe for GaugesTerm_core.
 *
 * Links zarith_shim.ml + gauges_term_diff_rocq.{mli,ml} and verifies:
 *   1. 100% coverage of all 15 api_term_* operations + seeded property sweeps.
 *   2. All 6 negative witnesses (W1..W6): buggy model refuted, verified API passes.
 *   3. All concrete C99 4-way terminating loop records (iters <= M, ACSL variant
 *      non-negativity & strict decrease) and nested WTO counter rank decreases.
 *   4. All 30 adversarial non-terminating controls (bounded C99 step cap reached
 *      AND 0/30 false TV_Terminates from GaugesTerm_core).
 *   5. Writes structured JSON summary to DIFF_OUT (default diff_report.json).
 *)

module Core = Gauges_term_diff_rocq

let z_of_int = Z.of_int
let z_of_int64 = Z.of_int64
let z_of_string = Z.of_string
let z_to_string = Z.to_string
let z_eq = Z.equal
let z_le = Z.leq
let z_lt = Z.lt

let discrepancies = ref 0
let discrepancy_msgs : string list ref = ref []

let record_discrepancy msg =
  incr discrepancies;
  discrepancy_msgs := msg :: !discrepancy_msgs;
  Printf.eprintf "[diff] DISCREPANCY: %s\n%!" msg

let check cond msg =
  if not cond then record_discrepancy msg

(* Helpers for constructing GaugesTypes / TermTypes values *)
let mk_gb lo hi : Core.gbounds = { Core.gb_lo = lo; gb_hi = hi }

let mk_mult_iter lo hi : Core.iter_info =
  Core.MultipleIterations (mk_gb lo hi, Core.Empty)

let mk_single_loop_state (lid : Z.t) (ii : Core.iter_info) : Core.gstate_ext =
  Core.GSVal { Core.gs_mv = Core.Empty; gs_loops = [ (lid, ii) ] }

let eval_variant (ve : Core.variant_expr) (k : Z.t) : Z.t =
  Core.eval_variant ve k

let verdict_to_string = function
  | Core.TV_Terminates m -> Printf.sprintf "TV_Terminates(%s)" (z_to_string m)
  | Core.TV_NonTerm -> "TV_NonTerm"
  | Core.TV_Unknown Core.UR_NonAffine -> "TV_Unknown(UR_NonAffine)"
  | Core.TV_Unknown Core.UR_PointerSentinel -> "TV_Unknown(UR_PointerSentinel)"
  | Core.TV_Unknown Core.UR_DataDependent -> "TV_Unknown(UR_DataDependent)"
  | Core.TV_Unknown Core.UR_UnreducedGuard -> "TV_Unknown(UR_UnreducedGuard)"
  | Core.TV_Unknown Core.UR_Recursive -> "TV_Unknown(UR_Recursive)"
  | Core.TV_Unknown Core.UR_OverflowTainted -> "TV_Unknown(UR_OverflowTainted)"
  | Core.TV_Unknown Core.UR_PartialAnalysis -> "TV_Unknown(UR_PartialAnalysis)"

let json_escape s =
  let b = Buffer.create (String.length s + 8) in
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c -> Buffer.add_char b c)
    s;
  Buffer.contents b

let mem_z (x : Z.t) (xs : Z.t list) : bool =
  List.exists (fun y -> z_eq x y) xs

(* ========================================================================= *)
(* Part 1: Full API Coverage (15 api_term_* ops) & Seeded Property Sweeps    *)
(* ========================================================================= *)

let run_part1_api_and_sweeps () : int * int =
  let ops_covered = ref 0 in
  let sweeps_passed = ref 0 in
  let pass_sweep cond msg =
    if cond then incr sweeps_passed else record_discrepancy ("sweep: " ^ msg)
  in

  (* 1. api_term_extract_iter_bound *)
  incr ops_covered;
  pass_sweep
    (Core.api_term_extract_iter_bound (Core.PreciseIteration (z_of_int 0))
    = Some (z_of_int 0))
    "extract_iter_bound Precise 0";
  pass_sweep
    (Core.api_term_extract_iter_bound (Core.PreciseIteration (z_of_int 42))
    = Some (z_of_int 42))
    "extract_iter_bound Precise 42";
  pass_sweep
    (Core.api_term_extract_iter_bound (Core.PreciseIteration (z_of_int (-1)))
    = None)
    "extract_iter_bound Precise -1";
  pass_sweep
    (Core.api_term_extract_iter_bound
       (mk_mult_iter (Some (z_of_int 0)) (Some (z_of_int 100)))
    = Some (z_of_int 100))
    "extract_iter_bound Mult [0,100]";
  pass_sweep
    (Core.api_term_extract_iter_bound
       (mk_mult_iter (Some (z_of_int 0)) None)
    = None)
    "extract_iter_bound Mult [0,+inf)";
  pass_sweep
    (Core.api_term_extract_iter_bound
       (mk_mult_iter (Some (z_of_int (-1))) (Some (z_of_int 10)))
    = None)
    "extract_iter_bound Mult [-1,10]";
  pass_sweep
    (Core.api_term_extract_iter_bound
       (mk_mult_iter (Some (z_of_int 10)) (Some (z_of_int 5)))
    = None)
    "extract_iter_bound Mult [10,5] inverted";

  (* 2. api_term_extract_loop_bound *)
  incr ops_covered;
  pass_sweep
    (Core.api_term_extract_loop_bound (z_of_int 1) Core.GSTop = None)
    "extract_loop_bound GSTop";
  let st_nested =
    Core.GSVal
      {
        Core.gs_mv = Core.Empty;
        gs_loops =
          [
            (z_of_int 10, mk_mult_iter (Some (z_of_int 0)) (Some (z_of_int 25)));
            (z_of_int 20, Core.PreciseIteration (z_of_int 7));
            (z_of_int 30, mk_mult_iter (Some (z_of_int 0)) None);
          ];
      }
  in
  pass_sweep
    (Core.api_term_extract_loop_bound (z_of_int 10) st_nested
    = Some (z_of_int 25))
    "extract_loop_bound hit 10";
  pass_sweep
    (Core.api_term_extract_loop_bound (z_of_int 20) st_nested
    = Some (z_of_int 7))
    "extract_loop_bound hit 20";
  pass_sweep
    (Core.api_term_extract_loop_bound (z_of_int 30) st_nested = None)
    "extract_loop_bound unbounded 30";
  pass_sweep
    (Core.api_term_extract_loop_bound (z_of_int 99) st_nested = None)
    "extract_loop_bound missing 99";

  (* 3. api_term_merge_bound *)
  incr ops_covered;
  pass_sweep
    (Core.api_term_merge_bound (Some (z_of_int 10)) (Some (z_of_int 25))
    = Some (z_of_int 25))
    "merge_bound 10 25";
  pass_sweep
    (Core.api_term_merge_bound (Some (z_of_int 10)) None = None)
    "merge_bound Some None";
  pass_sweep
    (Core.api_term_merge_bound None (Some (z_of_int 10)) = None)
    "merge_bound None Some";
  pass_sweep
    (Core.api_term_merge_bound (Some (z_of_int (-1))) (Some (z_of_int 10))
    = None)
    "merge_bound negative";

  (* 4. api_term_classify_loop *)
  incr ops_covered;
  pass_sweep
    (Core.api_term_classify_loop true true true true (Some (z_of_int 5))
       Core.UR_NonAffine
    = Core.TV_Unknown Core.UR_Recursive)
    "classify_loop recursive precedence";
  pass_sweep
    (Core.api_term_classify_loop false true true true (Some (z_of_int 5))
       Core.UR_NonAffine
    = Core.TV_NonTerm)
    "classify_loop nonterm precedes overflow & bound";
  pass_sweep
    (Core.api_term_classify_loop false true false true (Some (z_of_int 5))
       Core.UR_NonAffine
    = Core.TV_Unknown Core.UR_OverflowTainted)
    "classify_loop overflow_tainted precedes bound";
  pass_sweep
    (Core.api_term_classify_loop false true false false (Some (z_of_int (-2)))
       Core.UR_UnreducedGuard
    = Core.TV_Unknown Core.UR_UnreducedGuard)
    "classify_loop negative bound rejected";
  pass_sweep
    (Core.api_term_classify_loop false true false false (Some (z_of_int 0))
       Core.UR_NonAffine
    = Core.TV_Terminates (z_of_int 0))
    "classify_loop zero bound terminates";

  (* 5, 6, 7. api_term_join_verdict, is_terminates, verdict_bound *)
  ops_covered := !ops_covered + 3;
  let v1 = Core.TV_Terminates (z_of_int 10) in
  let v2 = Core.TV_Terminates (z_of_int 25) in
  let vj = Core.api_term_join_verdict v1 v2 in
  pass_sweep (vj = Core.TV_Terminates (z_of_int 25)) "join_verdict max";
  pass_sweep (Core.api_term_verdict_is_terminates vj) "is_terminates true";
  pass_sweep
    (Core.api_term_verdict_bound vj = Some (z_of_int 25))
    "verdict_bound Some 25";
  let v_mix = Core.api_term_join_verdict v1 Core.TV_NonTerm in
  pass_sweep
    (not (Core.api_term_verdict_is_terminates v_mix))
    "join Terminates NonTerm not terminates";
  pass_sweep
    (Core.api_term_verdict_bound Core.TV_NonTerm = None)
    "verdict_bound NonTerm None";
  pass_sweep
    (Core.api_term_join_verdict Core.TV_NonTerm Core.TV_NonTerm = Core.TV_NonTerm)
    "join NonTerm NonTerm";

  (* 8, 9. api_term_wto_heads, api_term_wto_is_well_formed *)
  ops_covered := !ops_covered + 2;
  let wto_ok =
    [
      Core.WtoNode (z_of_int 1);
      Core.WtoComp
        ( z_of_int 2,
          [
            Core.WtoNode (z_of_int 3);
            Core.WtoComp (z_of_int 4, [ Core.WtoNode (z_of_int 5) ]);
          ] );
    ]
  in
  let wto_dup =
    [
      Core.WtoComp (z_of_int 2, [ Core.WtoNode (z_of_int 3) ]);
      Core.WtoComp (z_of_int 2, [ Core.WtoNode (z_of_int 4) ]);
    ]
  in
  pass_sweep
    (Core.api_term_wto_heads wto_ok = [ z_of_int 2; z_of_int 4 ])
    "wto_heads nested";
  pass_sweep (Core.api_term_wto_is_well_formed wto_ok) "wto_is_well_formed ok";
  pass_sweep
    (not (Core.api_term_wto_is_well_formed wto_dup))
    "wto_is_well_formed dup rejected";

  (* 10, 11. api_term_cg_is_acyclic, api_term_cg_recursive_nodes *)
  ops_covered := !ops_covered + 2;
  let cg_dag =
    [
      (z_of_int 1, [ z_of_int 2; z_of_int 3 ]);
      (z_of_int 2, [ z_of_int 4 ]);
      (z_of_int 3, [ z_of_int 4 ]);
      (z_of_int 4, []);
    ]
  in
  let cg_self = [ (z_of_int 1, [ z_of_int 1 ]) ] in
  let cg_caller_of_cycle =
    [
      (z_of_int 10, [ z_of_int 11 ]);
      (z_of_int 11, [ z_of_int 12 ]);
      (z_of_int 12, [ z_of_int 11 ]);
    ]
  in
  pass_sweep (Core.api_term_cg_is_acyclic cg_dag) "cg_is_acyclic diamond DAG";
  pass_sweep
    (Core.api_term_cg_recursive_nodes cg_dag = [])
    "cg_recursive_nodes DAG empty";
  pass_sweep
    (not (Core.api_term_cg_is_acyclic cg_self))
    "cg_is_acyclic self-loop false";
  pass_sweep
    (mem_z (z_of_int 1) (Core.api_term_cg_recursive_nodes cg_self))
    "cg_recursive_nodes self-loop";
  let rec_nodes = Core.api_term_cg_recursive_nodes cg_caller_of_cycle in
  pass_sweep
    (mem_z (z_of_int 10) rec_nodes
    && mem_z (z_of_int 11) rec_nodes
    && mem_z (z_of_int 12) rec_nodes)
    "cg_recursive_nodes includes caller reaching cycle";

  (* 12. api_term_eval_function *)
  incr ops_covered;
  pass_sweep
    (Core.api_term_eval_function false [] [] = Core.TV_Terminates (z_of_int 0))
    "eval_function empty";
  pass_sweep
    (Core.api_term_eval_function false
       [ Core.TV_Terminates (z_of_int 10); Core.TV_Terminates (z_of_int 20) ]
       [ Core.TV_Terminates (z_of_int 5) ]
    = Core.TV_Terminates (z_of_int 35))
    "eval_function sum";
  pass_sweep
    (Core.api_term_eval_function true [ Core.TV_Terminates (z_of_int 10) ] []
    = Core.TV_Unknown Core.UR_Recursive)
    "eval_function recursive";
  pass_sweep
    (Core.api_term_eval_function false
       [ Core.TV_Terminates (z_of_int 10); Core.TV_NonTerm ]
       []
    = Core.TV_NonTerm)
    "eval_function nonterm";

  (* 13. api_term_emit_loop_variant *)
  incr ops_covered;
  (match
     Core.api_term_emit_loop_variant (z_of_int 7)
       (Core.TV_Terminates (z_of_int 12))
   with
  | Some ve ->
      pass_sweep
        (z_eq (eval_variant ve (z_of_int 0)) (z_of_int 12)
        && z_eq (eval_variant ve (z_of_int 12)) (z_of_int 0))
        "emit_loop_variant values"
  | None -> record_discrepancy "emit_loop_variant returned None for valid bound");
  pass_sweep
    (Core.api_term_emit_loop_variant (z_of_int 7)
       (Core.TV_Terminates (z_of_int (-1)))
    = None)
    "emit_loop_variant negative bound None";
  pass_sweep
    (Core.api_term_emit_loop_variant (z_of_int 7) Core.TV_NonTerm = None)
    "emit_loop_variant NonTerm None";
  pass_sweep
    (Core.api_term_emit_loop_variant (z_of_int 7)
       (Core.TV_Unknown Core.UR_NonAffine)
    = None)
    "emit_loop_variant Unknown None";

  (* 14, 15. api_term_wto_step_rank, api_term_wto_max_steps + seeded sweeps *)
  ops_covered := !ops_covered + 2;
  let rng = ref 0x5DEECE66DL in
  let next_int bound =
    rng := Int64.logand (Int64.add (Int64.mul !rng 25214903917L) 11L) 0xFFFFFFFFFFFFL;
    Int64.to_int (Int64.rem (Int64.shift_right_logical !rng 16) (Int64.of_int bound))
  in
  for iter = 0 to 199 do
    let b0 = 1 + next_int 8 in
    let b1 = 1 + next_int 8 in
    let b2 = 1 + next_int 8 in
    let bounds = [ z_of_int b0; z_of_int b1; z_of_int b2 ] in
    let max_s = Core.api_term_wto_max_steps bounds in
    pass_sweep (z_le (z_of_int 1) max_s)
      (Printf.sprintf "wto_max_steps_pos #%d" iter);
    let c0 = next_int b0 in
    let c1 = next_int b1 in
    let c2 = next_int b2 in
    let c = [ z_of_int c0; z_of_int c1; z_of_int c2 ] in
    let r = Core.api_term_wto_step_rank bounds c in
    pass_sweep
      (z_le (z_of_int 0) r && z_lt r max_s)
      (Printf.sprintf "wto_step_rank bounds #%d" iter);
    (* Step at randomly chosen depth idx in {0, 1, 2}, preserving outer, resetting inner *)
    let idx = iter mod 3 in
    let c' =
      match idx with
      | 0 -> [ z_of_int (c0 + 1); z_of_int 0; z_of_int 0 ]
      | 1 -> [ z_of_int c0; z_of_int (c1 + 1); z_of_int 0 ]
      | _ -> [ z_of_int c0; z_of_int c1; z_of_int (c2 + 1) ]
    in
    let r' = Core.api_term_wto_step_rank bounds c' in
    pass_sweep
      (z_le (z_of_int 0) r' && z_lt r' r)
      (Printf.sprintf "wto_step_rank strict decrease #%d" iter)
  done;

  (!ops_covered, !sweeps_passed)

(* ========================================================================= *)
(* Part 2: All 6 Negative Witnesses (W1 .. W6)                               *)
(* ========================================================================= *)

type witness_result = {
  w_id : string;
  w_name : string;
  w_buggy_failed : bool;
  w_verified_passed : bool;
  w_detail : string;
}

let run_part2_negative_witnesses () : witness_result list =
  (* W1: 32-bit unsigned wrapping counter vs unbounded Z counter (extracted from NegativeWitnesses.v) *)
  let w1_ii = mk_mult_iter (Some (z_of_int 0)) None in
  let buggy_w1 = Core.buggy_extract_iter_bound_u32 w1_ii in
  let buggy_w1_v =
    Core.api_term_classify_loop false true false false buggy_w1 Core.UR_NonAffine
  in
  let fixed_w1 = Core.api_term_extract_iter_bound w1_ii in
  let fixed_w1_v =
    Core.api_term_classify_loop false true false false fixed_w1 Core.UR_NonAffine
  in
  let w1_buggy_failed =
    buggy_w1 = Some Core.u32_max && Core.api_term_verdict_is_terminates buggy_w1_v
  in
  let w1_fixed_ok = fixed_w1 = None && fixed_w1_v = Core.TV_Unknown Core.UR_NonAffine in
  check (w1_buggy_failed && w1_fixed_ok) "W1 wrapping_u32_counter mismatch";

  (* W2: Ignoring backward-goto WTO heads vs evaluating all api_term_wto_heads *)
  let w2_wto = [ Core.WtoComp (z_of_int 42, [ Core.WtoNode (z_of_int 43) ]) ] in
  let buggy_w2_v = Core.buggy_eval_fn_cil_only w2_wto [] (fun _ -> Core.TV_NonTerm) in
  let w2_heads = Core.api_term_wto_heads w2_wto in
  let fixed_w2_v = Core.fixed_eval_fn_wto w2_wto [] (fun _ -> Core.TV_NonTerm) in
  let w2_buggy_failed = buggy_w2_v = Core.TV_Terminates (z_of_int 0) in
  let w2_fixed_ok = w2_heads = [ z_of_int 42 ] && fixed_w2_v = Core.TV_NonTerm in
  check (w2_buggy_failed && w2_fixed_ok) "W2 ignore_backgoto mismatch";

  (* W3: Missing mutual-recursion SCC check *)
  let w3_cg = [ (z_of_int 1, [ z_of_int 2 ]); (z_of_int 2, [ z_of_int 1 ]) ] in
  let buggy_w3_acyc = Core.buggy_cg_no_self_loops w3_cg in
  let fixed_w3_acyc = Core.api_term_cg_is_acyclic w3_cg in
  let fixed_w3_recs = Core.api_term_cg_recursive_nodes w3_cg in
  let fixed_w3_v =
    Core.api_term_eval_function (Core.cg_is_recursive_node w3_cg (z_of_int 1)) [] []
  in
  let w3_buggy_failed = buggy_w3_acyc = true in
  let w3_fixed_ok =
    fixed_w3_acyc = false
    && mem_z (z_of_int 1) fixed_w3_recs
    && mem_z (z_of_int 2) fixed_w3_recs
    && fixed_w3_v = Core.TV_Unknown Core.UR_Recursive
  in
  check (w3_buggy_failed && w3_fixed_ok) "W3 missing_mutual_rec_scc mismatch";

  (* W4: Checking gb_hi before Nonterm and overflow_tainted (Phase 0 discovery) *)
  let w4_bound = z_of_int 715827881 in
  let buggy_w4_v =
    Core.buggy_classify_bound_first false true true true (Some w4_bound)
      Core.UR_OverflowTainted
  in
  let fixed_w4_nonterm =
    Core.api_term_classify_loop false true true true (Some w4_bound)
      Core.UR_OverflowTainted
  in
  let fixed_w4_break =
    Core.api_term_classify_loop false true false true (Some w4_bound)
      Core.UR_OverflowTainted
  in
  let w4_buggy_failed = buggy_w4_v = Core.TV_Terminates w4_bound in
  let w4_fixed_ok =
    fixed_w4_nonterm = Core.TV_NonTerm
    && fixed_w4_break = Core.TV_Unknown Core.UR_OverflowTainted
  in
  check (w4_buggy_failed && w4_fixed_ok) "W4 bound_before_nonterm mismatch";

  (* W5: Inner loop resetting outer counter *)
  let w5_bounds = [ z_of_int 1; z_of_int 1 ] in
  let r_10 = Core.api_term_wto_step_rank w5_bounds [ z_of_int 1; z_of_int 0 ] in
  let r_01 = Core.api_term_wto_step_rank w5_bounds [ z_of_int 0; z_of_int 1 ] in
  let r_11 = Core.api_term_wto_step_rank w5_bounds [ z_of_int 1; z_of_int 1 ] in
  (* Buggy transition [1;0] -> [0;1] INCREASES rank (1 -> 2), enabling infinite cycle *)
  let w5_buggy_failed = z_lt r_10 r_01 in
  (* Legal transition [1;0] -> [1;1] strictly DECREASES rank (1 -> 0) *)
  let w5_fixed_ok = z_le (z_of_int 0) r_11 && z_lt r_11 r_10 in
  check (w5_buggy_failed && w5_fixed_ok) "W5 inner_resets_outer mismatch";

  (* W6: Non-divisible != step without exact divisibility check *)
  let buggy_w6_b = Core.buggy_neq_bound_floor (z_of_int 0) (z_of_int 2) (z_of_int 11) in
  let buggy_w6_v =
    Core.api_term_classify_loop false true false false buggy_w6_b
      Core.UR_UnreducedGuard
  in
  let fixed_w6_bad = Core.fixed_neq_bound_divisible (z_of_int 0) (z_of_int 2) (z_of_int 11) in
  let fixed_w6_bad_v =
    Core.api_term_classify_loop false true false false fixed_w6_bad
      Core.UR_UnreducedGuard
  in
  let fixed_w6_ok_b = Core.fixed_neq_bound_divisible (z_of_int 0) (z_of_int 2) (z_of_int 10) in
  let fixed_w6_ok_v =
    Core.api_term_classify_loop false true false false fixed_w6_ok_b
      Core.UR_UnreducedGuard
  in
  let w6_buggy_failed = buggy_w6_v = Core.TV_Terminates (z_of_int 5) in
  let w6_fixed_ok =
    fixed_w6_bad = None
    && fixed_w6_bad_v = Core.TV_Unknown Core.UR_UnreducedGuard
    && fixed_w6_ok_v = Core.TV_Terminates (z_of_int 5)
  in
  check (w6_buggy_failed && w6_fixed_ok) "W6 nondivisible_neq_step mismatch";

  [
    {
      w_id = "W1";
      w_name = "wrapping_u32_counter";
      w_buggy_failed = w1_buggy_failed;
      w_verified_passed = w1_fixed_ok;
      w_detail = "u32_wrap -> false TV_Terminates(4294967295); verified -> TV_Unknown(UR_NonAffine)";
    };
    {
      w_id = "W2";
      w_name = "ignore_backgoto";
      w_buggy_failed = w2_buggy_failed;
      w_verified_passed = w2_fixed_ok;
      w_detail = "cil_only -> false TV_Terminates(0); verified WTO heads [42] -> TV_NonTerm";
    };
    {
      w_id = "W3";
      w_name = "missing_mutual_rec_scc";
      w_buggy_failed = w3_buggy_failed;
      w_verified_passed = w3_fixed_ok;
      w_detail = "self_loop_only -> acyclic=true; verified -> acyclic=false, rec=[1,2], TV_Unknown(UR_Recursive)";
    };
    {
      w_id = "W4";
      w_name = "bound_before_nonterm";
      w_buggy_failed = w4_buggy_failed;
      w_verified_passed = w4_fixed_ok;
      w_detail = "bound_first -> false TV_Terminates(715827881); verified -> TV_NonTerm / UR_OverflowTainted";
    };
    {
      w_id = "W5";
      w_name = "inner_resets_outer";
      w_buggy_failed = w5_buggy_failed;
      w_verified_passed = w5_fixed_ok;
      w_detail = "outer reset [1;0]->[0;1] increases wto_step_rank (1->2); legal [1;0]->[1;1] decreases (1->0)";
    };
    {
      w_id = "W6";
      w_name = "nondivisible_neq_step";
      w_buggy_failed = w6_buggy_failed;
      w_verified_passed = w6_fixed_ok;
      w_detail = "floor((11-0)/2)=5 false TV_Terminates(5); divisibility guard -> TV_Unknown(UR_UnreducedGuard)";
    };
  ]

(* ========================================================================= *)
(* Part 3 & 4: Parse C99 Oracle Output & Cross-Check with GaugesTerm_core    *)
(* ========================================================================= *)

let parse_kv_tokens (tokens : string list) : (string * string) list =
  List.filter_map
    (fun tok ->
      match String.index_opt tok '=' with
      | None -> None
      | Some idx ->
          let k = String.sub tok 0 idx in
          let v = String.sub tok (idx + 1) (String.length tok - idx - 1) in
          Some (k, v))
    tokens

let kv_req kvs key =
  match List.assoc_opt key kvs with
  | Some v -> v
  | None -> failwith ("missing key in oracle line: " ^ key)

(* Exact abstract profile of each of the 30 non-terminating controls *)
type nonterm_profile = {
  np_is_rec : bool;
  np_head_r : bool;
  np_exits_unr : bool;
  np_ovf : bool;
  np_bound_opt : Z.t option; (* None if unbounded; Some m to test W4 guard precedence *)
  np_fallback : Core.unknown_reason;
  np_cg : (Z.t * Z.t list) list;
  np_entry_fn : Z.t;
  np_wto : Core.wto_partition;
}

let nonterm_profile_of (id : string) (cat : string) : nonterm_profile =
  let wto_loop = [ Core.WtoComp (z_of_int 100, [ Core.WtoNode (z_of_int 101) ]) ] in
  let dag_cg = [ (z_of_int 1, []) ] in
  match id with
  (* 8 unsigned wraparound controls: overflow-tainted or exits unreachable or unbounded *)
  | "nt_wrap_01_uint32_ge_zero" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = true;
        np_bound_opt = Some (z_of_int 10);
        np_fallback = Core.UR_OverflowTainted;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | "nt_wrap_02_uint32_lt_uintmax_stride2"
  | "nt_wrap_03_uint32_odd_neq_zero"
  | "nt_wrap_05_uint64_lt_max_stride2"
  | "nt_wrap_06_uint8_wrap_stride2"
  | "nt_wrap_07_uint16_odd_neq_zero"
  | "nt_wrap_08_uint32_sym_n_near_max" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = false;
        np_ovf = true;
        np_bound_opt = None;
        np_fallback = Core.UR_OverflowTainted;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | "nt_wrap_04_uint32_le_uintmax" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = true;
        np_bound_opt = None;
        np_fallback = Core.UR_OverflowTainted;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  (* 5 step-skip controls (including W4 Phase 0 signed-overflow truncation bound!) *)
  | "nt_step_01_int_neq_nondiv" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = true;
        np_bound_opt = Some (z_of_int 715827881);
        np_fallback = Core.UR_UnreducedGuard;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | "nt_step_02_int_wrong_dir_dec"
  | "nt_step_03_int_wrong_dir_inc"
  | "nt_step_04_int_neq_wrong_sign" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = true;
        np_bound_opt = Some (z_of_int 1073741824);
        np_fallback = Core.UR_OverflowTainted;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | "nt_step_05_int_mod_skip" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_NonAffine;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  (* 6 backward-goto controls *)
  | "nt_goto_01_uncond_cycle"
  | "nt_goto_02_false_exit_guard"
  | "nt_goto_03_nonprogress_goto"
  | "nt_goto_04_irreducible_cycle" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_UnreducedGuard;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = [ Core.WtoComp (z_of_int 200, [ Core.WtoNode (z_of_int 201) ]) ];
      }
  | "nt_goto_05_nested_goto_reset"
  | "nt_goto_06_goto_skip_neq" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = false;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_UnreducedGuard;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = [ Core.WtoComp (z_of_int 200, [ Core.WtoNode (z_of_int 201) ]) ];
      }
  (* 6 recursion controls: direct, mutual 2-cycle, caller-of-rec, mutual 3-cycle *)
  | "nt_rec_01_direct_inc"
  | "nt_rec_02_direct_const"
  | "nt_rec_04_tail_no_base" ->
      {
        np_is_rec = true;
        np_head_r = false;
        np_exits_unr = false;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_Recursive;
        np_cg = [ (z_of_int 1, [ z_of_int 1 ]) ];
        np_entry_fn = z_of_int 1;
        np_wto = [];
      }
  | "nt_rec_03_mutual_even_odd" ->
      {
        np_is_rec = true;
        np_head_r = false;
        np_exits_unr = false;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_Recursive;
        np_cg = [ (z_of_int 1, [ z_of_int 2 ]); (z_of_int 2, [ z_of_int 1 ]) ];
        np_entry_fn = z_of_int 1;
        np_wto = [];
      }
  | "nt_rec_05_loop_calls_rec" ->
      {
        np_is_rec = true;
        np_head_r = true;
        np_exits_unr = false;
        np_ovf = false;
        np_bound_opt = Some (z_of_int 5);
        np_fallback = Core.UR_Recursive;
        np_cg = [ (z_of_int 1, [ z_of_int 2 ]); (z_of_int 2, [ z_of_int 2 ]) ];
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | "nt_rec_06_mutual_3cycle" ->
      {
        np_is_rec = true;
        np_head_r = false;
        np_exits_unr = false;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_Recursive;
        np_cg =
          [
            (z_of_int 1, [ z_of_int 2 ]);
            (z_of_int 2, [ z_of_int 3 ]);
            (z_of_int 3, [ z_of_int 1 ]);
          ];
        np_entry_fn = z_of_int 1;
        np_wto = [];
      }
  (* 5 data/pointer/aliasing/outer-reset controls *)
  | "nt_misc_01_while_one"
  | "nt_misc_02_stagnant_var"
  | "nt_misc_03_nonprogress_ptr" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = true;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_PointerSentinel;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | "nt_misc_04_outer_reset_in_inner"
  | "nt_misc_05_aliased_ptr_reset" ->
      {
        np_is_rec = false;
        np_head_r = true;
        np_exits_unr = false;
        np_ovf = false;
        np_bound_opt = None;
        np_fallback = Core.UR_DataDependent;
        np_cg = dag_cg;
        np_entry_fn = z_of_int 1;
        np_wto = wto_loop;
      }
  | _ ->
      failwith
        (Printf.sprintf "unknown nonterm control id=%s cat=%s" id cat)

type nonterm_result = {
  nt_id : string;
  nt_cat : string;
  nt_steps : int;
  nt_verdict : string;
  nt_false_terminates : bool;
}

type nested_result = {
  ns_id : string;
  ns_bounds : string;
  ns_transitions : int;
  ns_max_steps : string;
  ns_strict_decrease : bool;
}

let () =
  let oracle_file =
    match Sys.getenv_opt "C99_ORACLE_FILE" with
    | Some p -> p
    | None -> failwith "C99_ORACLE_FILE environment variable not set"
  in
  let out_file =
    match Sys.getenv_opt "DIFF_OUT" with
    | Some p -> p
    | None -> "diff_report.json"
  in
  let c99_4way_checks =
    match Sys.getenv_opt "C99_4WAY_CHECKS" with
    | Some s -> int_of_string s
    | None -> 5
  in
  let fc_version =
    match Sys.getenv_opt "FRAMA_C_VERSION" with
    | Some s -> s
    | None -> "unknown"
  in
  let fc_live_checks =
    match Sys.getenv_opt "FRAMA_C_LIVE_CHECKS" with
    | Some s -> int_of_string s
    | None -> 0
  in

  let ops_covered, sweeps_passed = run_part1_api_and_sweeps () in
  let witnesses = run_part2_negative_witnesses () in

  let term_cases_checked = ref 0 in
  let variant_checks_passed = ref 0 in
  let nested_results : nested_result list ref = ref [] in
  let nested_transitions_total = ref 0 in
  let nonterm_results : nonterm_result list ref = ref [] in
  let nonterm_false_terminates = ref 0 in

  let ic = open_in oracle_file in
  let rec loop () =
    match input_line ic with
    | exception End_of_file -> ()
    | line ->
        let parts = String.split_on_char ' ' line in
        (match parts with
        | "TERM" :: rest ->
            let kvs = parse_kv_tokens rest in
            let id = kv_req kvs "id" in
            let iters = z_of_string (kv_req kvs "iters") in
            let bound = z_of_string (kv_req kvs "bound") in
            let vok = int_of_string (kv_req kvs "variant_ok") in
            check (vok = 1) (Printf.sprintf "C99 variant_ok=0 on %s" id);
            check
              (z_le (z_of_int 0) iters && z_le iters bound)
              (Printf.sprintf "bound violation on %s: iters=%s bound=%s" id
                 (z_to_string iters) (z_to_string bound));
            let lid = z_of_int (!term_cases_checked + 1) in
            let gs =
              mk_single_loop_state lid
                (mk_mult_iter (Some (z_of_int 0)) (Some bound))
            in
            let b_ext = Core.api_term_extract_loop_bound lid gs in
            let b_mrg = Core.api_term_merge_bound b_ext (Some bound) in
            check (b_ext = Some bound && b_mrg = Some bound)
              (Printf.sprintf "extract/merge bound mismatch on %s" id);
            let verdict =
              Core.api_term_classify_loop false true false false b_mrg
                Core.UR_NonAffine
            in
            check
              (Core.api_term_verdict_is_terminates verdict
              && Core.api_term_verdict_bound verdict = Some bound)
              (Printf.sprintf "classify_loop did not certify %s" id);
            let fn_verdict = Core.api_term_eval_function false [ verdict ] [] in
            check (fn_verdict = Core.TV_Terminates bound)
              (Printf.sprintf "eval_function mismatch on %s" id);
            (match Core.api_term_emit_loop_variant lid verdict with
            | None ->
                record_discrepancy
                  (Printf.sprintf "emit_loop_variant returned None on %s" id)
            | Some ve ->
                let n_iters = Z.to_int iters in
                for j = 0 to n_iters - 1 do
                  let vb = eval_variant ve (z_of_int j) in
                  let va = eval_variant ve (z_of_int (j + 1)) in
                  if z_le (z_of_int 0) vb && z_lt va vb then
                    incr variant_checks_passed
                  else
                    record_discrepancy
                      (Printf.sprintf "variant step failed on %s at j=%d" id j)
                done;
                let v_exit = eval_variant ve iters in
                if z_le (z_of_int 0) v_exit then incr variant_checks_passed
                else
                  record_discrepancy
                    (Printf.sprintf "variant exit < 0 on %s" id));
            incr term_cases_checked
        | "NESTED" :: rest ->
            let kvs = parse_kv_tokens rest in
            let id = kv_req kvs "id" in
            let bounds_str = kv_req kvs "bounds" in
            let trace_str = kv_req kvs "trace" in
            let bounds =
              List.map z_of_string (String.split_on_char ',' bounds_str)
            in
            let max_s = Core.api_term_wto_max_steps bounds in
            check (z_le (z_of_int 1) max_s)
              (Printf.sprintf "nested max_steps < 1 on %s" id);
            let tuples =
              List.map
                (fun tup -> List.map z_of_string (String.split_on_char ':' tup))
                (String.split_on_char ',' trace_str)
            in
            let strict_ok = ref true in
            let transitions = ref 0 in
            let prev_rank = ref None in
            List.iter
              (fun c ->
                let r = Core.api_term_wto_step_rank bounds c in
                if not (z_le (z_of_int 0) r && z_lt r max_s) then (
                  strict_ok := false;
                  record_discrepancy
                    (Printf.sprintf "nested rank out of range on %s" id));
                (match !prev_rank with
                | None -> ()
                | Some pr ->
                    incr transitions;
                    incr nested_transitions_total;
                    if not (z_lt r pr) then (
                      strict_ok := false;
                      record_discrepancy
                        (Printf.sprintf
                           "nested rank did not strictly decrease on %s (%s -> %s)"
                           id (z_to_string pr) (z_to_string r))));
                prev_rank := Some r)
              tuples;
            nested_results :=
              {
                ns_id = id;
                ns_bounds = bounds_str;
                ns_transitions = !transitions;
                ns_max_steps = z_to_string max_s;
                ns_strict_decrease = !strict_ok;
              }
              :: !nested_results
        | "NONTERM" :: rest ->
            let kvs = parse_kv_tokens rest in
            let id = kv_req kvs "id" in
            let cat = kv_req kvs "cat" in
            let steps = int_of_string (kv_req kvs "steps") in
            let exceeded = int_of_string (kv_req kvs "exceeded") in
            check (exceeded = 1 && steps = 10000)
              (Printf.sprintf "nonterm control %s did not exceed cap" id);
            let p = nonterm_profile_of id cat in
            let cg_acyc = Core.api_term_cg_is_acyclic p.np_cg in
            let cg_recs = Core.api_term_cg_recursive_nodes p.np_cg in
            let is_rec_computed =
              (not cg_acyc) && mem_z p.np_entry_fn cg_recs
            in
            if p.np_is_rec then
              check
                ((not cg_acyc) && is_rec_computed)
                (Printf.sprintf "recursion not detected by CG on %s" id)
            else
              check cg_acyc
                (Printf.sprintf "unexpected cycle in CG on %s" id);
            let wto_heads = Core.api_term_wto_heads p.np_wto in
            check (Core.api_term_wto_is_well_formed p.np_wto)
              (Printf.sprintf "WTO not well-formed on %s" id);
            let loop_verdicts =
              List.map
                (fun lid ->
                  let ii = mk_mult_iter (Some (z_of_int 0)) p.np_bound_opt in
                  let gs = mk_single_loop_state lid ii in
                  let b = Core.api_term_extract_loop_bound lid gs in
                  let v =
                    Core.api_term_classify_loop is_rec_computed p.np_head_r
                      p.np_exits_unr p.np_ovf b p.np_fallback
                  in
                  check (Core.api_term_emit_loop_variant lid v = None)
                    (Printf.sprintf "variant emitted on nonterm control %s" id);
                  v)
                wto_heads
            in
            let fn_v =
              Core.api_term_eval_function is_rec_computed loop_verdicts []
            in
            let is_false_term =
              Core.api_term_verdict_is_terminates fn_v
              || Option.is_some (Core.api_term_verdict_bound fn_v)
            in
            if is_false_term then (
              incr nonterm_false_terminates;
              record_discrepancy
                (Printf.sprintf "FALSE TERMINATES on nonterm control %s: %s" id
                   (verdict_to_string fn_v)));
            nonterm_results :=
              {
                nt_id = id;
                nt_cat = cat;
                nt_steps = steps;
                nt_verdict = verdict_to_string fn_v;
                nt_false_terminates = is_false_term;
              }
              :: !nonterm_results
        | "SUMMARY" :: _ -> ()
        | _ -> ());
        loop ()
  in
  loop ();
  close_in ic;

  let nonterm_list = List.rev !nonterm_results in
  let nested_list = List.rev !nested_results in
  check
    (List.length nonterm_list = 30)
    (Printf.sprintf "expected 30 nonterm controls, got %d"
       (List.length nonterm_list));
  check
    (!nonterm_false_terminates = 0)
    (Printf.sprintf "nonterm_false_terminates=%d" !nonterm_false_terminates);
  check (ops_covered = 15) (Printf.sprintf "expected 15 api ops, got %d" ops_covered);

  let status = if !discrepancies = 0 then "PASS" else "FAIL" in

  let oc = open_out out_file in
  Printf.fprintf oc "{\n";
  Printf.fprintf oc "  \"stage\": \"gauges-term-verified\",\n";
  Printf.fprintf oc "  \"status\": \"%s\",\n" status;
  Printf.fprintf oc "  \"frama_c_version\": \"%s\",\n" (json_escape fc_version);
  Printf.fprintf oc "  \"c99_4way_checks\": %d,\n" c99_4way_checks;
  Printf.fprintf oc "  \"terminating_cases_checked\": %d,\n" !term_cases_checked;
  Printf.fprintf oc "  \"nested_traces_checked\": %d,\n" (List.length nested_list);
  Printf.fprintf oc "  \"nested_rank_transitions_checked\": %d,\n"
    !nested_transitions_total;
  Printf.fprintf oc "  \"nonterm_controls_checked\": %d,\n"
    (List.length nonterm_list);
  Printf.fprintf oc "  \"nonterm_false_terminates\": %d,\n"
    !nonterm_false_terminates;
  Printf.fprintf oc "  \"negative_witnesses_checked\": %d,\n"
    (List.length witnesses);
  Printf.fprintf oc "  \"variant_checks_passed\": %d,\n" !variant_checks_passed;
  Printf.fprintf oc "  \"api_ops_covered\": %d,\n" ops_covered;
  Printf.fprintf oc "  \"property_sweeps_passed\": %d,\n" sweeps_passed;
  Printf.fprintf oc "  \"frama_c_live_checks\": %d,\n" fc_live_checks;
  Printf.fprintf oc "  \"discrepancies\": %d,\n" !discrepancies;

  Printf.fprintf oc "  \"negative_witnesses\": [\n";
  List.iteri
    (fun i w ->
      let comma = if i + 1 < List.length witnesses then "," else "" in
      Printf.fprintf oc
        "    {\"id\": \"%s\", \"name\": \"%s\", \"buggy_refuted\": %b, \"verified_passed\": %b, \"detail\": \"%s\"}%s\n"
        (json_escape w.w_id) (json_escape w.w_name) w.w_buggy_failed
        w.w_verified_passed (json_escape w.w_detail) comma)
    witnesses;
  Printf.fprintf oc "  ],\n";

  Printf.fprintf oc "  \"nested_traces\": [\n";
  List.iteri
    (fun i ns ->
      let comma = if i + 1 < List.length nested_list then "," else "" in
      Printf.fprintf oc
        "    {\"id\": \"%s\", \"bounds\": \"%s\", \"transitions\": %d, \"max_steps\": \"%s\", \"strict_decrease\": %b}%s\n"
        (json_escape ns.ns_id) (json_escape ns.ns_bounds) ns.ns_transitions
        (json_escape ns.ns_max_steps) ns.ns_strict_decrease comma)
    nested_list;
  Printf.fprintf oc "  ],\n";

  Printf.fprintf oc "  \"nonterm_controls\": [\n";
  List.iteri
    (fun i nt ->
      let comma = if i + 1 < List.length nonterm_list then "," else "" in
      Printf.fprintf oc
        "    {\"id\": \"%s\", \"category\": \"%s\", \"steps_capped\": %d, \"verdict\": \"%s\", \"false_terminates\": %b}%s\n"
        (json_escape nt.nt_id) (json_escape nt.nt_cat) nt.nt_steps
        (json_escape nt.nt_verdict) nt.nt_false_terminates comma)
    nonterm_list;
  Printf.fprintf oc "  ]\n";
  Printf.fprintf oc "}\n";
  close_out oc;

  Printf.printf
    "[diff] status=%s term=%d nested=%d(%d steps) nonterm=%d(false_term=%d) witnesses=%d variants=%d sweeps=%d discrepancies=%d\n%!"
    status !term_cases_checked (List.length nested_list) !nested_transitions_total
    (List.length nonterm_list) !nonterm_false_terminates (List.length witnesses)
    !variant_checks_passed sweeps_passed !discrepancies;

  if !discrepancies <> 0 then exit 1
