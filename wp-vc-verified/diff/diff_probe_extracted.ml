(* Part E: native harness over the extracted Wp_vc_core_rocq.
   1. Oracle replay: every DIV / WRAP8 / WRAPU8 / SW64 line of the Part A
      C99 oracle against binop_sem, LWrap (through api_fdec), case_values
      and select.
   2. Live-defect witnesses: each _upstream tactical is refuted at the
      concrete point of its NegativeWitnesses theorem; the verified one is
      not.
   3. Property sweeps (seeded): random quantifier-free sequents fed to every
      verified tactical and simplifier; a sub-goal set that holds at a point
      where the input fails would refute soundness (must never happen).
      Upstream tacticals are swept on the same families and their
      refutations are counted.
   4. Mutants: deliberately broken variants (dropped sub-goal, floor
      division, truncated wrap, upstream case values) must each be caught.
   Writes JSON to $DIFF_EXTRACTED_OUT and the qed_div model grid used by
   Part D. *)

module BigZ = Z
open Wp_vc_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string
let fails = ref []
let fail msg = fails := msg :: !fails
let g l = api_genv_of_list (List.map z l)
let qf s = api_seq_qf s
let holds gl s = api_seq_holds gl s

(* ------------------------------------------------------------------ *)
(* 1. Oracle replay                                                    *)
(* ------------------------------------------------------------------ *)

let sw_cases =
  CCase (Some BigZ.zero, SReturn (EConst (z 1)),
    CCase (Some (zs "9223372036854775808"), SReturn (EConst (z 2)),
      CCase (Some (zs "18446744073709551615"), SReturn (EConst (z 3)),
        CCase (None, SReturn (EConst BigZ.zero), CNil))))

let sw_labels = [ BigZ.zero; zs "9223372036854775808"; zs "18446744073709551615" ]

let oracle_replay file wrap8 quot =
  let ic = open_in file in
  let n = ref 0 and bad = ref 0 in
  (try
     while true do
       let line = input_line ic in
       incr n;
       let ok =
         match String.split_on_char ' ' line with
         | [ "DIV"; a; b; q; r ] ->
             BigZ.equal (quot (zs a) (zs b)) (zs q) && BigZ.equal (api_binop OMod (zs a) (zs b)) (zs r)
         | [ "WRAP8"; v; w ] -> wrap8 (zs v) (zs w)
         | [ "WRAPU8"; v; w ] ->
             api_fdec (g []) (FCmp (REq, LWrap (BigZ.zero, z 255, LCst (zs v)), LCst (zs w)))
         | [ "SW64"; u; k ] -> (
             api_case_values sw_labels <> None
             &&
             match api_select (zs u) sw_cases with
             | CCase (_, SReturn (EConst r), _) -> BigZ.equal r (zs k)
             | _ -> false)
         | _ -> false
       in
       if not ok then incr bad
     done
   with End_of_file -> close_in ic);
  (!n, !bad)

let wrap8_model v w = api_fdec (g []) (FCmp (REq, LWrap (z (-128), z 127, LCst v), LCst w))

(* ------------------------------------------------------------------ *)
(* 2. Live-defect witnesses (the NegativeWitnesses sequents)           *)
(* ------------------------------------------------------------------ *)

let x0 = LVar 0 and x1 = LVar 1 and x2 = LVar 2
let c k = LCst (z k)
let have p rest = SCons (Have p, rest)

let ov_seq =
  { hyps = have (FCmp (RLe, c (-200), x0)) (have (FCmp (RLt, x0, c (-128))) SNil);
    goal = FCmp (RLt, LWrap (z (-128), z 127, x0), c (-128)) }

let cg_seq =
  { hyps = have (FCmp (RLe, x0, LOp (OAdd, LOp (OMul, c 2, x1), c 2))) SNil;
    goal = FCmp (RLe, LOp (ODiv, x0, c 2), x1) }

let ci_seq = { hyps = SNil; goal = FCmp (REq, LIte (x0, x0, x1), x0) }
let sx_seq = { hyps = SNil; goal = FXor (FCmp (RLt, c 1, x0), FCmp (RLt, x0, c 0)) }
let nx_seq = { hyps = SNil; goal = FXor (FCmp (RLe, c 0, x0), FCmp (RLe, x0, c 0)) }

let sp_seq =
  { hyps = have (FCmp (RLe, c (-7), x2)) (have (FCmp (RLt, x2, c 0)) (have (FCmp (REq, x0, LOp (OAdd, x1, c 7))) SNil));
    goal = FNot (FSep (x0, LOp (OAdd, x2, c 1), x1, c 10)) }

let fb_seq =
  { hyps =
      SCons
        ( Branch
            ( FCmp (RLt, c 0, x0),
              have (FCmp (REq, x1, LOp (OMul, x2, x2))) SNil,
              have (FCmp (REq, x1, c (-1))) SNil ),
          SNil );
    goal = FCmp (RLe, c 0, x1) }

let lm_db = [ FCmp (RLt, c 0, x0) ]
let lm_seq = { hyps = SNil; goal = FCmp (RLt, c 0, x0) }

let witnesses =
  [ ("bug_filter_branch_condition", api_tac_filter_var_upstream 0 fb_seq, api_tac_filter_var 0 fb_seq, [ 0; -1; 0 ], fb_seq);
    ("bug_tac_overflow_lower", api_tac_overflow_upstream (z (-128)) (z 127) x0 ov_seq,
     api_tac_overflow (z (-128)) (z 127) x0 ov_seq, [ -129 ], ov_seq);
    ("bug_tac_congruence_div", api_tac_congruence_upstream cg_seq, api_tac_congruence cg_seq, [ 2; 0 ], cg_seq);
    ("bug_tac_compute_if_split", api_tac_compute_ite_upstream x0 x0 x1 ci_seq, api_tac_compute_ite x0 x0 x1 ci_seq,
     [ 0; 1 ], ci_seq);
    ("bug_tac_split_xor", api_tac_split_upstream sx_seq, api_tac_split sx_seq, [ 0 ], sx_seq);
    ("bug_tac_cnf_xor", api_tac_nf_xor_upstream nx_seq, api_tac_nf_xor nx_seq, [ 0 ], nx_seq);
    ("bug_tac_separated_empty", api_tac_separated_upstream sp_seq, api_tac_separated sp_seq, [ 7; 0; -1 ], sp_seq);
    ("bug_tac_lemma_circular", api_tac_lemma_upstream lm_db 0 0 lm_seq, api_tac_lemma lm_db 0 0 lm_seq, [ 0 ], lm_seq) ]

let cfg_witnesses () =
  let cls = [ { b_guard = Some (2, z 1); b_locs = [ ALoc (0, BigZ.zero) ] } ] in
  let m0 = api_mem_of_list [] in
  [ ("bug_guarded_assigns_havoc",
     api_frame_upstream cls = Some [ ALoc (0, BigZ.zero) ] && api_frame m0 cls = None);
    ("bug_indirect_call_dead_exit",
     api_dead_exit_upstream [ Indirect None ] && not (api_dead_exit [ Indirect None ]));
    ("bug_switch_case_int64_crash",
     api_case_values_upstream [ zs "18446744073709551615" ] = None
     && api_case_values [ zs "18446744073709551615" ] <> None);
    ("bug_rec_logic_label_permutation",
     (* pass 1 signature [0] (arity 1) vs final signature after the permuted call *)
     List.length (api_sig_upstream [ 0 ]) <> 1 && List.length (api_sig 2) = 2) ]

(* ------------------------------------------------------------------ *)
(* 3. Property sweeps                                                  *)
(* ------------------------------------------------------------------ *)

let rnd = Random.State.make [| (try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42) |]
let ri lo hi = lo + Random.State.int rnd (hi - lo + 1)
let pick l = List.nth l (Random.State.int rnd (List.length l))

let rec gterm d =
  if d = 0 || ri 0 3 = 0 then (if ri 0 2 = 0 then c (ri (-5) 5) else LVar (ri 0 2))
  else
    match ri 0 6 with
    | 0 | 1 -> LOp (pick [ OAdd; OSub; OMul ], gterm (d - 1), gterm (d - 1))
    | 2 -> LOp (pick [ ODiv; OMod ], gterm (d - 1), gterm (d - 1))
    | 3 -> LNeg (gterm (d - 1))
    | 4 -> LWrap (z (ri (-4) 0), z (ri 0 4), gterm (d - 1))
    | 5 -> LIte (gterm (d - 1), gterm (d - 1), gterm (d - 1))
    | _ -> gterm 0

let rec gform d =
  if d = 0 || ri 0 3 = 0 then FCmp (pick [ RLt; RLe; REq; RNe ], gterm 2, gterm 2)
  else
    match ri 0 6 with
    | 0 -> FNot (gform (d - 1))
    | 1 -> FAnd (gform (d - 1), gform (d - 1))
    | 2 -> FOr (gform (d - 1), gform (d - 1))
    | 3 -> FImp (gform (d - 1), gform (d - 1))
    | 4 -> FXor (gform (d - 1), gform (d - 1))
    | 5 -> FSep (gterm 1, gterm 1, gterm 1, gterm 1)
    | _ -> FCmp (pick [ RLt; RLe ], gterm 2, gterm 2)

let rec ghyps n =
  if n = 0 then SNil
  else if ri 0 4 = 0 then SCons (Branch (gform 1, ghyps 1, ghyps 1), ghyps (n - 1))
  else SCons (pick [ (fun p -> Have p); (fun p -> When p); (fun p -> Core p) ] (gform 1), ghyps (n - 1))

let gseq () = { hyps = ghyps (ri 0 3); goal = gform 2 }
let gpoint () = [ ri (-6) 6; ri (-6) 6; ri (-6) 6 ]

(* Families tailored so the tacticals apply. *)
let fam_overflow () =
  let lo = ri (-8) 0 and hi = ri 0 8 in
  let a = gterm 1 in
  let s = { hyps = ghyps (ri 0 2); goal = FCmp (pick [ RLt; RLe; REq; RNe ], LWrap (z lo, z hi, a), gterm 1) } in
  (s, z lo, z hi, a)

let fam_congruence () =
  { hyps = ghyps (ri 0 2); goal = FCmp (RLe, LOp (ODiv, gterm 1, c (ri 1 4)), gterm 1) }

let fam_ite () =
  let cc = gterm 0 and x = gterm 1 and y = gterm 1 in
  ({ hyps = ghyps (ri 0 2); goal = FCmp (pick [ REq; RLe; RLt ], LIte (cc, x, y), gterm 1) }, cc, x, y)

let fam_xor () = { hyps = ghyps (ri 0 2); goal = FXor (gform 1, gform 1) }
let fam_sep () = { hyps = ghyps (ri 0 2); goal = (if ri 0 1 = 0 then FSep (gterm 1, gterm 1, gterm 1, gterm 1)
                                                  else FNot (FSep (gterm 1, gterm 1, gterm 1, gterm 1))) }

type stats = { mutable checks : int; mutable refuted : int }

let sweep name (verified : bool) gen points tbl =
  let st = { checks = 0; refuted = 0 } in
  for _ = 1 to 400 do
    let s, r = gen () in
    let all_qf = qf s && (match r with Some l -> List.for_all qf l | None -> true) in
    if all_qf then
      for _ = 1 to points do
        let gl = g (gpoint ()) in
        st.checks <- st.checks + 1;
        if api_refuted_at r gl s then st.refuted <- st.refuted + 1
      done
  done;
  if verified && st.refuted > 0 then fail (Printf.sprintf "verified %s refuted %d times" name st.refuted);
  Hashtbl.replace tbl name st

let simp_sweep ?(upstream = false) name f tbl =
  (* f s = Some s' with valid s' -> valid s: a point where s' holds and s
     fails refutes the simplifier. *)
  let st = { checks = 0; refuted = 0 } in
  for _ = 1 to 400 do
    let s = gseq () in
    match f s with
    | Some s' when qf s && qf s' ->
        for _ = 1 to 8 do
          let gl = g (gpoint ()) in
          st.checks <- st.checks + 1;
          if holds gl s' && not (holds gl s) then st.refuted <- st.refuted + 1
        done
    | _ -> ()
  done;
  if st.refuted > 0 && not upstream then fail (Printf.sprintf "verified %s refuted %d times" name st.refuted);
  Hashtbl.replace tbl name st

(* ------------------------------------------------------------------ *)
(* 4. Mutants                                                          *)
(* ------------------------------------------------------------------ *)

let drop_last = function Some (_ :: _ :: _ as l) -> Some (List.rev (List.tl (List.rev l))) | r -> r

(* For xor, the last two sub-goals of tac_split are equivalent (p -> ~q and
   q -> ~p), so dropping the last one is an equivalent mutant; the first one
   (p \/ q) is the clause whose absence is issue #232. *)
let drop_first = function Some (_ :: (_ :: _ as l)) -> Some l | r -> r

let mutant_caught_by_sweep gen =
  let caught = ref false in
  for _ = 1 to 600 do
    if not !caught then begin
      let s, r = gen () in
      let all_qf = qf s && (match r with Some l -> List.for_all qf l | None -> true) in
      if all_qf then
        for _ = 1 to 8 do
          if api_refuted_at r (g (gpoint ())) s then caught := true
        done
    end
  done;
  !caught

let () =
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oracle = Sys.getenv "DIFF_ORACLE_FILE" in
  (* 1 *)
  let n_or, bad_or = oracle_replay oracle wrap8_model (api_binop ODiv) in
  if bad_or > 0 then fail (Printf.sprintf "oracle replay: %d / %d lines disagree" bad_or n_or);
  Printf.printf "[diff-E] oracle replay: %d lines, %d disagreements\n" n_or bad_or;
  (* 2 *)
  let wit =
    List.map
      (fun (id, up, ver, pt, s) ->
        let up_ref = api_refuted_at up (g pt) s and ver_ref = api_refuted_at ver (g pt) s in
        if not up_ref then fail (id ^ ": upstream model not refuted at its witness");
        if ver_ref then fail (id ^ ": verified model refuted at the witness");
        (id, up_ref && not ver_ref))
      witnesses
    @ cfg_witnesses ()
  in
  List.iter (fun (id, ok) -> if not ok then fail (id ^ ": model witness check failed")) wit;
  (* 3 *)
  let tbl = Hashtbl.create 32 in
  let pair f = fun () -> let s = gseq () in (s, f s) in
  sweep "tac_split" true (pair api_tac_split) 8 tbl;
  sweep "tac_split_upstream" false (fun () -> let s = fam_xor () in (s, api_tac_split_upstream s)) 8 tbl;
  sweep "tac_split_xor" true (fun () -> let s = fam_xor () in (s, api_tac_split s)) 8 tbl;
  sweep "tac_nf_xor" true (fun () -> let s = fam_xor () in (s, api_tac_nf_xor s)) 8 tbl;
  sweep "tac_nf_xor_upstream" false (fun () -> let s = fam_xor () in (s, api_tac_nf_xor_upstream s)) 8 tbl;
  sweep "tac_overflow" true (fun () -> let s, lo, hi, a = fam_overflow () in (s, api_tac_overflow lo hi a s)) 8 tbl;
  sweep "tac_overflow_upstream" false
    (fun () -> let s, lo, hi, a = fam_overflow () in (s, api_tac_overflow_upstream lo hi a s)) 8 tbl;
  sweep "tac_congruence" true (fun () -> let s = fam_congruence () in (s, api_tac_congruence s)) 8 tbl;
  sweep "tac_congruence_upstream" false (fun () -> let s = fam_congruence () in (s, api_tac_congruence_upstream s)) 8 tbl;
  sweep "tac_compute_ite" true (fun () -> let s, cc, x, y = fam_ite () in (s, api_tac_compute_ite cc x y s)) 8 tbl;
  sweep "tac_compute_ite_upstream" false
    (fun () -> let s, cc, x, y = fam_ite () in (s, api_tac_compute_ite_upstream cc x y s)) 8 tbl;
  sweep "tac_separated" true (fun () -> let s = fam_sep () in (s, api_tac_separated s)) 8 tbl;
  sweep "tac_separated_upstream" false (fun () -> let s = fam_sep () in (s, api_tac_separated_upstream s)) 8 tbl;
  sweep "tac_filter_var" true (fun () -> let s = gseq () in (s, api_tac_filter_var (ri 0 2) s)) 8 tbl;
  sweep "tac_filter_var_upstream" false (fun () -> let s = gseq () in (s, api_tac_filter_var_upstream (ri 0 2) s)) 8 tbl;
  sweep "tac_cut" true (fun () -> let s = gseq () in (s, api_tac_cut (gform 1) s)) 8 tbl;
  sweep "tac_clear" true (fun () -> let s = gseq () in (s, api_tac_clear (ri 0 3) s)) 8 tbl;
  sweep "tac_range" true (fun () -> let s = gseq () in (s, api_tac_range (gterm 1) (z (ri (-3) 0)) (z (ri 0 3)) s)) 8 tbl;
  sweep "tac_rewrite" true (pair api_tac_rewrite) 8 tbl;
  sweep "tac_shift_left" true (fun () -> let s = gseq () in (s, api_tac_shift_left (gterm 1) (z (ri 0 3)) s)) 8 tbl;
  sweep "tac_shift_right" true (fun () -> let s = gseq () in (s, api_tac_shift_right (gterm 1) (z (ri 0 3)) s)) 8 tbl;
  sweep "tac_modmask" true (fun () -> let s = gseq () in (s, api_tac_modmask (gterm 1) (z (ri 0 3)) s)) 8 tbl;
  sweep "tac_lemma" true
    (fun () -> let db = [ gform 1; gform 1 ] in let s = gseq () in (s, api_tac_lemma db 0 (ri 0 1) s)) 8 tbl;
  sweep "split_goal" true (pair api_split_goal) 8 tbl;
  sweep "split_branch" true (pair api_split_branch) 8 tbl;
  simp_sweep "letify" api_letify tbl;
  simp_sweep "simp" api_simp tbl;
  simp_sweep "clean_var" (fun s -> Some (api_clean_var (ri 0 2) s)) tbl;
  simp_sweep "filter_var" (fun s -> Some (api_filter_var (ri 0 2) s)) tbl;
  simp_sweep ~upstream:true "filter_var_upstream" (fun s -> Some (api_filter_var_upstream (ri 0 2) s)) tbl;
  (* 4 *)
  let mutants =
    [ ("split_drop_subgoal", mutant_caught_by_sweep (fun () -> let s = fam_xor () in (s, drop_first (api_tac_split s))));
      ("nf_xor_drop_subgoal", mutant_caught_by_sweep (fun () -> let s = fam_xor () in (s, drop_last (api_tac_nf_xor s))));
      ("overflow_drop_subgoal",
       mutant_caught_by_sweep (fun () -> let s, lo, hi, a = fam_overflow () in (s, drop_last (api_tac_overflow lo hi a s))));
      ("congruence_drop_subgoal",
       mutant_caught_by_sweep (fun () -> let s = fam_congruence () in (s, drop_last (api_tac_congruence s))));
      ("floor_division", snd (oracle_replay oracle wrap8_model (fun a b -> BigZ.fdiv a b)) > 0);
      ("truncated_wrap",
       snd (oracle_replay oracle
              (fun v w -> BigZ.equal (BigZ.add (z (-128)) (BigZ.rem (BigZ.sub v (z (-128))) (z 256))) w)
              (api_binop ODiv)) > 0);
      ("upstream_case_values", api_case_values_upstream sw_labels = None) ]
  in
  List.iter (fun (m, caught) -> if not caught then fail ("mutant survived: " ^ m)) mutants;
  (* model grid for Part D *)
  let grid = Buffer.create 4096 and first = ref true in
  for a = -12 to 12 do
    for b = -5 to 5 do
      if b <> 0 then begin
        if not !first then Buffer.add_char grid ',';
        first := false;
        Buffer.add_string grid
          (Printf.sprintf "[%d,%d,\"%s\",\"%s\"]" a b (BigZ.to_string (api_binop ODiv (z a) (z b)))
             (BigZ.to_string (api_binop OMod (z a) (z b))))
      end
    done
  done;
  let sweeps =
    Hashtbl.fold (fun k st acc -> Printf.sprintf "\"%s\":{\"checks\":%d,\"refuted\":%d}" k st.checks st.refuted :: acc) tbl []
  in
  let total_checks = Hashtbl.fold (fun _ st acc -> acc + st.checks) tbl 0 in
  let oc = open_out out in
  Printf.fprintf oc
    "{\"oracle_lines\":%d,\"oracle_disagreements\":%d,\"witnesses\":{%s},\"sweeps\":{%s},\"sweep_checks\":%d,\"mutants\":{%s},\"mutants_caught\":%d,\"mutants_total\":%d,\"model_div_grid\":[%s],\"failures\":[%s]}\n"
    n_or bad_or
    (String.concat "," (List.map (fun (id, ok) -> Printf.sprintf "\"%s\":%b" id ok) wit))
    (String.concat "," (List.sort compare sweeps)) total_checks
    (String.concat "," (List.map (fun (m, ok) -> Printf.sprintf "\"%s\":%b" m ok) mutants))
    (List.length (List.filter snd mutants)) (List.length mutants) (Buffer.contents grid)
    (String.concat "," (List.map (fun f -> Printf.sprintf "%S" f) (List.rev !fails)));
  close_out oc;
  Printf.printf "[diff-E] %d sweep checks, %d/%d mutants caught, %d failures\n" total_checks
    (List.length (List.filter snd mutants)) (List.length mutants) (List.length !fails);
  if !fails <> [] then (List.iter (fun f -> Printf.printf "[diff-E] FAIL %s\n" f) (List.rev !fails); exit 1)
