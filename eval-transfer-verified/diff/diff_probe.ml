(* Part E of run_diff.sh: the extracted EvalTransfer_core on the C99 oracle
   facts, the seeded snippets and the model side of the live defects.

   Usage: diff_probe ORACLE.txt SNIPPETS.txt OUT.txt
   - ORACLE.txt: the output of c99_eval_transfer_oracle.c (Part A);
   - SNIPPETS.txt: one line per snippet, "snip ID KIND LO HI P1 P2 P3 : V1 V2 ...",
     with the concrete values observed by gcc/clang after the colon;
   - OUT.txt: one line per check, "oracle OK|FAIL ...", "snip ID OK|FAIL ...",
     "witness ID SOUND UPSTREAM_LIKE". *)

module BigZ = Z

open Eval_transfer_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string
let ik n s = { ik_size = z n; ik_signed = s }
let s32 = ik 32 true
let u32 = ik 32 false
let s64 = ik 64 true
let u8 = ik 8 false

let out = ref []
let emit fmt = Printf.ksprintf (fun s -> out := s :: !out) fmt

let state = function SOState s -> Some s | SOBottom -> None

let member_cell s b z0 = et_mem_member s (z b) (z 0) z0

let singleton_of (o : cell_obs) =
  match o.co_lo, o.co_hi with
  | Some a, Some b when BigZ.equal a b -> Some a
  | _ -> None

(* ------------------------------------------------------------------------ *)
(* Oracle replay                                                            *)
(* ------------------------------------------------------------------------ *)

let env1 = et_env [ ((z 1, z 4), false); ((z 2, z 4), false); ((z 3, z 1), false) ]

let rel_of_index = function
  | 0 -> Lt | 1 -> Le | 2 -> Gt | 3 -> Ge | 4 -> Eq | _ -> Ne

let eval_exact e expected =
  let o = et_eval env1 (et_state []) e in
  (not o.eo_bottom)
  && (match o.eo_lo, o.eo_hi with
      | Some a, Some b -> BigZ.equal a expected && BigZ.equal b expected
      | _ -> false)

let eval_member e expected = et_eval_member env1 (et_state []) e expected

let bitfield_store w signed x =
  let lv = { lv_host = HVar (z 3); lv_off = z 0; lv_kind = ik 32 signed; lv_bf = Some (z w) } in
  match state (et_assign env1 (et_state []) lv (EConst (x, s32)) false) with
  | Some s -> singleton_of (et_cell s (z 3) (z 0))
  | None -> None

let switch_case kind labels v expected_index =
  let st = et_state [ ((z 3, z 0), et_cell_const v) ] in
  let e = EVar (z 3, z 0, kind) in
  let cases = et_switch_cases env1 st e labels in
  let reachable =
    List.mapi (fun i o -> (i, not (et_is_bottom o))) cases
    |> List.filter snd |> List.map fst in
  let default_reachable = not (et_is_bottom (et_switch_default env1 st e labels)) in
  match expected_index with
  | Some i -> List.mem i reachable
  | None -> default_reachable

let oracle_line toks =
  match toks with
  | [ "wrap"; n; s; v; r ] ->
    let k = ik (int_of_string n) (s = "1") in
    let ok = BigZ.equal (et_case_conv k (zs v)) (zs r) in
    emit "oracle %s wrap %s %s %s" (if ok then "OK" else "FAIL") n s v
  | [ "div"; a; b; q; r ] ->
    let ea = EConst (zs a, s32) and eb = EConst (zs b, s32) in
    let ok = eval_member (EBinop (BDiv, ea, eb, s32)) (zs q)
             && eval_member (EBinop (BMod, ea, eb, s32)) (zs r) in
    emit "oracle %s div %s %s" (if ok then "OK" else "FAIL") a b
  | "cmp" :: a :: b :: rs ->
    let ea = EConst (zs a, s32) and eb = EConst (zs b, s32) in
    let ok =
      List.for_all2
        (fun i r -> eval_exact (EBinop (BCmp (rel_of_index i), ea, eb, s32)) (zs r))
        [ 0; 1; 2; 3; 4; 5 ] rs in
    emit "oracle %s cmp %s %s" (if ok then "OK" else "FAIL") a b
  | [ "lnot"; a; r ] ->
    let ok = eval_exact (EUnop (ULNot, EConst (zs a, s32), s32)) (zs r) in
    emit "oracle %s lnot %s" (if ok then "OK" else "FAIL") a
  | [ "bitfield"; x; u3; b3; u5 ] ->
    let xv = zs x in
    let eq w s r = match bitfield_store w s xv with Some v -> BigZ.equal v (zs r) | None -> false in
    let ok = eq 3 false u3 && eq 3 true b3 && eq 5 false u5 in
    emit "oracle %s bitfield %s" (if ok then "OK" else "FAIL") x
  | [ "switch_u32"; v; label ] ->
    let labels = [ z (-1); z 0; zs "4294967294" ] in
    let idx = match label with "case_m1" -> Some 0 | "case_0" -> Some 1 | "case_m2" -> Some 2 | _ -> None in
    let ok = switch_case u32 labels (zs v) idx in
    emit "oracle %s switch_u32 %s" (if ok then "OK" else "FAIL") v
  | [ "switch_s8"; v; label ] ->
    (* the controlling expression is promoted to int *)
    let labels = [ z 255; z (-1); z 127 ] in
    let idx = match label with "case_255" -> Some 0 | "case_m1" -> Some 1 | "case_127" -> Some 2 | _ -> None in
    let ok = switch_case s32 labels (zs v) idx in
    emit "oracle %s switch_s8 %s" (if ok then "OK" else "FAIL") v
  | [ "switch_ll"; v; label ] ->
    let labels = [ zs "4294967296"; z 0; z (-1) ] in
    let idx = match label with "case_2p32" -> Some 0 | "case_0" -> Some 1 | "case_m1" -> Some 2 | _ -> None in
    let ok = switch_case s64 labels (zs v) idx in
    emit "oracle %s switch_ll %s" (if ok then "OK" else "FAIL") v
  | "copy" :: vals ->
    let st = et_state (List.init 4 (fun i -> ((z 1, z i), et_cell_const (z (i + 1))))) in
    let self = et_copy_struct env1 st (HVar (z 1)) (HVar (z 1)) (z 0) (z 0) (z 4) in
    let self_alarms = et_copy_struct_alarms env1 st (HVar (z 1)) (HVar (z 1)) (z 0) (z 0) (z 4) in
    let cp = et_copy_struct env1 st (HVar (z 2)) (HVar (z 1)) (z 0) (z 0) (z 4) in
    let expected = List.map zs vals in
    let cells s b = List.init 4 (fun i -> singleton_of (et_cell s (z b) (z i))) in
    let ok =
      match state self, state cp with
      | Some s1, Some s2 ->
        cells s1 1 @ cells s2 2 = List.map (fun v -> Some v) expected && self_alarms = []
      | _ -> false in
    emit "oracle %s copy" (if ok then "OK" else "FAIL")
  | _ -> emit "oracle FAIL unparsed %s" (String.concat " " toks)

(* ------------------------------------------------------------------------ *)
(* Snippets                                                                 *)
(* ------------------------------------------------------------------------ *)

(* bases: 1 = x, 2 = y, 4 = a struct whose cell 0 holds a 3-bit unsigned field *)
let env2 = et_env [ ((z 1, z 1), false); ((z 2, z 1), false); ((z 4, z 1), false) ]
let x = EVar (z 1, z 0, s32)
let c n = EConst (z n, s32)
let bin op a b = EBinop (op, a, b, s32)
let lv_var b k bf = { lv_host = HVar (z b); lv_off = z 0; lv_kind = k; lv_bf = bf }

(* The abstract state at the probe point of a snippet and the probed base
   (1 = x, 2 = y).  [None]: bottom. *)
let snippet kind lo hi p1 p2 p3 =
  let st = et_state [ ((z 1, z 0), et_cell_range (z lo) (z hi)) ] in
  match kind with
  | "cmp" -> (state (et_assume env2 st (bin (BCmp (rel_of_index p1)) x (c p2)) true), 1)
  | "addcmp" ->
    (state (et_assume env2 st (bin (BCmp (rel_of_index p1)) (bin BAdd x (c p3)) (c p2)) true), 1)
  | "castcmp" ->
    (state (et_assume env2 st (EBinop (BCmp Eq, ECast (u8, x), EConst (z p2, u8), s32)) true), 1)
  | "lnot" -> (state (et_assume env2 st (EUnop (ULNot, bin BSub x (c p2), s32)) true), 1)
  | "div" -> (state (et_assign env2 st (lv_var 2 s32 None) (bin BDiv (c p2) x) false), 2)
  | "bitfield" ->
    (match state (et_assign env2 st (lv_var 4 u32 (Some (z 3))) x false) with
     | Some s ->
       (state (et_assume env2 s (EBinop (BCmp Eq, EVar (z 4, z 0, u32), EConst (z p2, u32), s32)) true), 1)
     | None -> (None, 1))
  | "switch" ->
    (match et_switch_cases env2 st (ECast (u32, x)) [ z p2 ] with
     | [ o ] -> (state o, 1)
     | _ -> (None, 1))
  | _ -> (None, 0)

let snippet_line toks =
  match toks with
  | "snip" :: id :: kind :: lo :: hi :: p1 :: p2 :: p3 :: ":" :: vals ->
    let i = int_of_string in
    let st, base = snippet kind (i lo) (i hi) (i p1) (i p2) (i p3) in
    let concrete = List.map zs vals in
    (match st with
     | None ->
       if concrete = [] then emit "snip %s OK bottom" id
       else emit "snip %s FAIL bottom_with_runs" id
     | Some s ->
       let missing = List.filter (fun v -> not (member_cell s base v)) concrete in
       if missing = [] then emit "snip %s OK %d" id (List.length concrete)
       else emit "snip %s FAIL missing %s" id (BigZ.to_string (List.hd missing)))
  | _ -> emit "snip FAIL unparsed %s" (String.concat " " toks)

(* ------------------------------------------------------------------------ *)
(* Model side of the live defects                                           *)
(* ------------------------------------------------------------------------ *)

let b2i b = if b then 1 else 0

let witnesses () =
  (* bug_eq_bitfield_trunc: after s.u3 = x with x in [0, 15], the guard
     s.u3 == 1 keeps x = 9 (Eva with the equality domain drops it). *)
  let st, _ = snippet "bitfield" 0 15 0 1 0 in
  let sound = match st with Some s -> member_cell s 1 (z 9) | None -> false in
  emit "witness bug_eq_bitfield_trunc %d 0" (b2i sound);
  (* bug_asm_written_formal: the caller's y in [0, 9] is kept when the
     written set contains the formal, and reduced to {5} (the upstream
     behaviour) when it does not. *)
  let env3 = et_env [ ((z 1, z 1), false); ((z 5, z 1), false); ((z 6, z 1), false) ] in
  let st = et_state [ ((z 1, z 0), et_cell_range (z 0) (z 9)) ] in
  let set5 s =
    Value (fun b o -> if BigZ.equal b (z 5) && BigZ.equal o (z 0) then et_cell_const (z 5) else s b o) in
  let complete = { cl_formals = [ z 5 ]; cl_ret = z 6; cl_written = [ z 5 ]; cl_body = set5 } in
  let missing = { cl_formals = [ z 5 ]; cl_ret = z 6; cl_written = []; cl_body = set5 } in
  let y = EVar (z 1, z 0, s32) in
  let sound =
    match state (et_call env3 st complete [ y ] None) with
    | Some s -> List.for_all (fun v -> member_cell s 1 (z v)) [ 0; 1; 2; 3; 4; 5; 6; 7; 8; 9 ]
    | None -> false in
  let upstream_like =
    match state (et_call env3 st missing [ y ] None) with
    | Some s -> (not (member_cell s 1 (z 0))) && member_cell s 1 (z 5)
    | None -> false in
  emit "witness bug_asm_written_formal %d %d" (b2i sound) (b2i upstream_like)

let read_lines f =
  let ic = open_in f in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> List.rev acc in
  let l = go [] in
  close_in ic;
  l

let tokens l = String.split_on_char ' ' l |> List.filter (fun s -> s <> "")

let () =
  match Sys.argv with
  | [| _; oracle; snippets; outf |] ->
    List.iter (fun l -> if tokens l <> [] then oracle_line (tokens l)) (read_lines oracle);
    List.iter (fun l -> if tokens l <> [] then snippet_line (tokens l)) (read_lines snippets);
    witnesses ();
    let oc = open_out outf in
    List.iter (fun s -> output_string oc (s ^ "\n")) (List.rev !out);
    close_out oc
  | _ -> prerr_endline "usage: diff_probe ORACLE SNIPPETS OUT"; exit 2
