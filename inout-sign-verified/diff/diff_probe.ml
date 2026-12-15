(* Parts D and E of the InoutSign_core differential suite, loaded into
   Frama-C 34.0~beta with -load-module (see run_diff.sh).

   D. direct OCaml calls to the installed Frama-C modules, compared with the
      extracted model on every input: Sign_val operators,
      Eva__Sign_value forward/backward transfer functions, lattice, casts and
      rewrapping (all 8 sign values, all operators); and Eva__Hcexprs
      hash-consing of the two binary64 zeros.
   E. the extracted Inout_sign_diff_rocq (rocq/ExtractDiff.v: every value of
      Inout_sign_core_rocq and the operations no Frama-C file names, under
      the same directives) replayed on real C executions: the
      C99 oracle lines (integer operators, casts, wrapping, binary64
      products) and the concrete read/write traces of the generated inout
      snippets, with the fixed and the upstream [finalize_call].

   Writes part_d.json and part_e.json in the current directory. *)

open Frama_c_kernel
module SV = Eva__Sign_value
module SG = Sign_val
module EA = Eva__Eva_ast
module EC = Inout_sign_diff_rocq

let z = Z.of_int

(* ------------------------------------------------------------------------ *)
(* Helpers                                                                  *)
(* ------------------------------------------------------------------------ *)

let read_lines path =
  if not (Sys.file_exists path) then []
  else begin
    let ic = open_in path in
    let rec go acc = match input_line ic with
      | l -> go (l :: acc)
      | exception End_of_file -> close_in ic; List.rev acc
    in
    go []
  end

let json_bool b = if b then "true" else "false"

let write_json path fields =
  let oc = open_out path in
  output_string oc "{\n";
  let n = List.length fields in
  List.iteri (fun i (k, v) ->
      Printf.fprintf oc "  %S: %s%s\n" k v (if i + 1 < n then "," else "")) fields;
  output_string oc "}\n";
  close_out oc

let bools = [false; true]
let all_signs =
  List.concat_map (fun p -> List.concat_map (fun zr -> List.map (fun n -> (p, zr, n)) bools) bools) bools

let to_up (p, zr, n) : SG.signs = { SG.pos = p; zero = zr; neg = n }
let of_up (s : SG.signs) = (s.SG.pos, s.SG.zero, s.SG.neg)
let to_sv (p, zr, n) : SV.t = { SV.pos = p; zero = zr; neg = n }
let of_sv (s : SV.t) = (s.SV.pos, s.SV.zero, s.SV.neg)
let to_model (p, zr, n) = EC.api_sign p zr n
let of_model s = let (p, (zr, n)) = EC.api_sign_flags s in (p, zr, n)

let ctx : SV.context Eva__Abstract_value.enriched = { Eva__Abstract_value.from_domains = () }
let int_t = Cil_const.intType

(* ------------------------------------------------------------------------ *)
(* Part D                                                                   *)
(* ------------------------------------------------------------------------ *)

let binops : (int * EA.binop) list =
  [ 0, EA.PlusA; 1, EA.MinusA; 2, EA.Mult; 3, EA.Div; 4, EA.Mod; 5, EA.Shiftlt; 6, EA.Shiftrt;
    7, EA.Lt; 8, EA.Gt; 9, EA.Le; 10, EA.Ge; 11, EA.Eq; 12, EA.Ne; 13, EA.BAnd; 14, EA.BXor;
    15, EA.BOr; 16, EA.LAnd; 17, EA.LOr ]

let mismatches = ref []
let note name = if not (List.mem name !mismatches) then mismatches := name :: !mismatches

let check_sign_val () =
  let ok = ref true in
  let pairs = [
    "plus", SG.plus, EC.api_plus; "mul", SG.mul, EC.api_mul; "cdiv", SG.cdiv, EC.api_cdiv;
    "cmod", SG.cmod, EC.api_cmod; "bitwise_and", SG.bitwise_and, EC.api_bitwise_and;
    "bitwise_or", SG.bitwise_or, EC.api_bitwise_or; "bitwise_xor", SG.bitwise_xor, EC.api_bitwise_xor;
    "logical_and", SG.logical_and, EC.api_logical_and; "logical_or", SG.logical_or, EC.api_logical_or ] in
  List.iter (fun a -> List.iter (fun b ->
      List.iter (fun (name, up, md) ->
          if of_up (up (to_up a) (to_up b)) <> of_model (md (to_model a) (to_model b)) then
            (ok := false; note ("Sign_val." ^ name))) pairs) all_signs) all_signs;
  List.iter (fun a ->
      if of_up (SG.neg_unop (to_up a)) <> of_model (EC.api_neg_unop (to_model a)) then (ok := false; note "neg_unop");
      if of_up (SG.bitwise_not (to_up a)) <> of_model (EC.api_bitwise_not true (z 32) (to_model a))
      then (ok := false; note "bitwise_not");
      if of_up (SG.logical_not (to_up a)) <> of_model (EC.api_logical_not (to_model a)) then (ok := false; note "logical_not"))
    all_signs;
  !ok

let opt_up = function `Bottom -> None | `Value v -> Some (of_sv v)
let opt_md = function None -> None | Some v -> Some (of_model v)

let check_forward_binop () =
  let ok = ref true in
  List.iter (fun (code, op) -> List.iter (fun a -> List.iter (fun b ->
      if opt_up (SV.forward_binop ctx int_t op (to_sv a) (to_sv b))
         <> opt_md (EC.api_forward_binop (z code) (to_model a) (to_model b))
      then (ok := false; note (Printf.sprintf "forward_binop %d" code))) all_signs) all_signs) binops;
  List.iter (fun a ->
      if opt_up (SV.forward_unop ctx int_t EA.Neg (to_sv a)) <> Some (of_model (EC.api_neg_unop (to_model a)))
      then (ok := false; note "forward_unop Neg");
      if opt_up (SV.forward_unop ctx int_t EA.LNot (to_sv a)) <> Some (of_model (EC.api_logical_not (to_model a)))
      then (ok := false; note "forward_unop LNot");
      if opt_up (SV.forward_unop ctx int_t EA.BNot (to_sv a))
         <> Some (of_model (EC.api_bitwise_not true (z 32) (to_model a)))
      then (ok := false; note "forward_unop BNot int");
      if opt_up (SV.forward_unop ctx Cil_const.uintType EA.BNot (to_sv a))
         <> Some (of_model (EC.api_bitwise_not false (z 32) (to_model a)))
      then (ok := false; note "forward_unop BNot unsigned"))
    all_signs;
  !ok

let check_backward_binop () =
  let ok = ref true in
  let res_up = function
    | `Bottom -> None
    | `Value (l, r) -> Some (Option.map of_sv l, Option.map of_sv r) in
  let res_md = function
    | None -> None
    | Some (l, r) -> Some (Option.map of_model l, Option.map of_model r) in
  List.iter (fun (code, op) -> List.iter (fun a -> List.iter (fun b -> List.iter (fun r ->
      if res_up (SV.backward_binop ctx ~input_type:int_t ~resulting_type:int_t op
                   ~left:(to_sv a) ~right:(to_sv b) ~result:(to_sv r))
         <> res_md (EC.api_backward_binop (z code) (to_model a) (to_model b) (to_model r))
      then (ok := false; note (Printf.sprintf "backward_binop %d" code)))
      all_signs) all_signs) all_signs) binops;
  !ok

let check_lattice () =
  let ok = ref true in
  List.iter (fun a -> List.iter (fun b ->
      if of_sv (SV.join (to_sv a) (to_sv b)) <> of_model (EC.api_sign_join (to_model a) (to_model b))
      then (ok := false; note "join");
      if opt_up (SV.narrow (to_sv a) (to_sv b)) <> opt_md (EC.api_sign_narrow (to_model a) (to_model b))
      then (ok := false; note "narrow");
      if SV.is_included (to_sv a) (to_sv b) <> EC.api_sign_is_included (to_model a) (to_model b)
      then (ok := false; note "is_included")) all_signs) all_signs;
  List.iter (fun a ->
      let up = match SV.assume_non_zero (to_sv a) with
        | `False -> (0, a) | `Unknown v -> (1, of_sv v) | `True -> (2, a) | `TrueReduced v -> (3, of_sv v)
        | `Unreachable -> (4, a) in
      let (c, v) = EC.api_assume_non_zero (to_model a) in
      if up <> (Z.to_int c, of_model v) then (ok := false; note "assume_non_zero")) all_signs;
  !ok

let ranges = List.concat_map (fun bits -> List.map (fun s -> (bits, s)) bools) [8; 16; 32; 64]

let check_casts () =
  let ok = ref true in
  List.iter (fun (sb, ss) -> List.iter (fun (db, ds) -> List.iter (fun a ->
      let src = Eva__Eval_typ.TSInt { Eva__Eval_typ.i_bits = sb; i_signed = ss } in
      let dst = Eva__Eval_typ.TSInt { Eva__Eval_typ.i_bits = db; i_signed = ds } in
      if opt_up (SV.forward_cast ctx ~src_type:src ~dst_type:dst (to_sv a))
         <> Some (of_model (EC.api_forward_cast (z sb) ss (z db) ds (to_model a)))
      then (ok := false; note "forward_cast")) all_signs) ranges) ranges;
  List.iter (fun (b, s) -> List.iter (fun a ->
      if of_sv (SV.rewrap_integer ctx { Eva__Eval_typ.i_bits = b; i_signed = s } (to_sv a))
         <> of_model (EC.api_rewrap_integer (z b) s (to_model a))
      then (ok := false; note "rewrap_integer")) all_signs) ranges;
  !ok

(* Hcexprs: [Exp.equal] identifies [a * -0.] and [a * 0.] (constant without
   source text), and the HCE of the second is the first. *)
let check_hcexprs_live () =
  let vi = Cil.makeGlobalVar "diff_probe_a" Cil_const.doubleType in
  let a = EA.Build.var_exp vi in
  let cst f = EA.mk_exp (EA.Const (EA.CReal (f, Cil_types.FDouble, None))) in
  let mul x y = EA.mk_exp (EA.BinOp (EA.Mult, x, y, Cil_const.doubleType)) in
  let eneg = mul a (cst (-0.0)) and epos = mul a (cst 0.0) in
  let equal = EA.Exp.equal eneg epos in
  let hneg = Eva__Hcexprs.HCE.of_exp eneg in
  let hpos = Eva__Hcexprs.HCE.of_exp epos in
  let rep_is_neg =
    match (Eva__Hcexprs.HCE.to_exp hpos).node with
    | EA.BinOp (_, _, { node = EA.Const (EA.CReal (f, _, _)); _ }, _) -> 1.0 /. f < 0.0
    | _ -> false in
  equal && Eva__Hcexprs.HCE.equal hneg hpos && rep_is_neg

(* ------------------------------------------------------------------------ *)
(* Part E                                                                   *)
(* ------------------------------------------------------------------------ *)

let oracle = match Sys.getenv_opt "C99_ORACLE_FILE" with Some p -> read_lines p | None -> []

let words s = List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim s))

let e_stats = Hashtbl.create 17
let bump k = Hashtbl.replace e_stats k (1 + (try Hashtbl.find e_stats k with Not_found -> 0))
let e_fail = ref []
let efail s = if List.length !e_fail < 20 then e_fail := s :: !e_fail

let replay_oracle () =
  let ok_bin = ref true and ok_un = ref true and ok_cast = ref true and ok_wrap = ref true in
  let fl = ref [] in
  List.iter (fun line ->
      match words line with
      | [ "bin"; c; x; y; r ] ->
        bump "bin";
        let sx = EC.api_inject_int (Z.of_string x) and sy = EC.api_inject_int (Z.of_string y) in
        (match EC.api_forward_binop (Z.of_string c) sx sy with
         | Some s when EC.api_sign_mem s (Z.of_string r) -> ()
         | _ -> ok_bin := false; efail line);
        (match EC.api_math_binop (Z.of_string c) (Z.of_string x) (Z.of_string y) with
         | Some m when Z.equal m (Z.of_string r) -> ()
         | _ -> ok_bin := false; efail ("math " ^ line))
      | [ "un"; op; x; r ] ->
        bump "un";
        let s = EC.api_inject_int (Z.of_string x) in
        let res = match op with
          | "neg" -> EC.api_neg_unop s
          | "bnot" -> EC.api_bitwise_not true (z 32) s
          | _ -> EC.api_logical_not s in
        if not (EC.api_sign_mem res (Z.of_string r)) then (ok_un := false; efail line)
      | [ "cast"; bits; sg; x; r ] ->
        bump "cast";
        let signed = sg = "1" in
        let s = EC.api_inject_int (Z.of_string x) in
        let c = EC.api_forward_cast (z 32) true (Z.of_string bits) signed s in
        if not (EC.api_sign_mem c (Z.of_string r)) then (ok_cast := false; efail line);
        if not (Z.equal (EC.api_wrap (Z.of_string bits) signed (Z.of_string x)) (Z.of_string r)) then
          (ok_cast := false; efail ("wrap " ^ line))
      | [ "wrapu"; x; r ] ->
        bump "wrapu";
        let s = EC.api_inject_int (Z.of_string x) in
        if not (Z.equal (EC.api_wrap (z 32) false (Z.of_string x)) (Z.of_string r)) then (ok_wrap := false; efail line);
        if not (EC.api_sign_mem (EC.api_rewrap_integer (z 32) false s) (Z.of_string r)) then (ok_wrap := false; efail line)
      | [ "fmul"; a; b; r ] -> bump "fmul"; fl := (a, b, r) :: !fl
      | _ -> ())
    oracle;
  (* binary64 products: pairs of expressions [a * b1] and [a * b2] whose
     results differ while the upstream equality identifies them. *)
  let fl = List.rev !fl in
  let up_conf = ref 0 and fx_conf = ref 0 and distinct = ref 0 in
  List.iter (fun (a, b1, r1) -> List.iter (fun (a', b2, r2) ->
      if a = a' && b1 <> b2 && r1 <> r2 then begin
        incr distinct;
        let ea = EC.api_evar (z 1) in
        let e1 = EC.api_emul ea (EC.api_ecreal (Z.of_string b1) (z 64) None) in
        let e2 = EC.api_emul ea (EC.api_ecreal (Z.of_string b2) (z 64) None) in
        if EC.api_exp_eqb_upstream e1 e2 then incr up_conf;
        if EC.api_exp_eqb e1 e2 then incr fx_conf
      end) fl) fl;
  (!ok_bin, !ok_un, !ok_cast, !ok_wrap, !distinct, !up_conf, !fx_conf)

(* Inout snippets: bases g0..g4 -> 1..5, sink -> 6, formal a -> 7. *)
let base_of v = if v = 5 then 6 else v + 1
let zv b = EC.api_zone_var (z b)

let replay_io ~fixed k =
  let model = read_lines (Printf.sprintf "io_%d.model" k) in
  let trace = read_lines (Printf.sprintf "io_%d.gcc.txt" k) in
  (* statements executed, and whether a conditional wrote *)
  let executed = Hashtbl.create 7 and wrote = Hashtbl.create 7 in
  let cur = ref (-1) in
  let reads = ref [] and writes = ref [] and op = ref [] in
  List.iter (fun l -> match words l with
      | [ "S"; id ] -> cur := int_of_string id; Hashtbl.replace executed !cur ()
      | [ "R"; v ] -> let b = base_of (int_of_string v) in
        reads := b :: !reads; if not (List.mem b !writes) then op := b :: !op
      | [ "W"; v ] -> let b = base_of (int_of_string v) in
        writes := b :: !writes; Hashtbl.replace wrote !cur ()
      | _ -> ()) trace;
  let io = ref EC.api_io_empty in
  List.iter (fun m -> match words m with
      | [ "assign"; s; a; b; c ] when Hashtbl.mem executed (int_of_string s) ->
        let ins = EC.api_zone_join (zv (base_of (int_of_string b))) (zv (base_of (int_of_string c))) in
        io := EC.api_io_assign ins (zv (base_of (int_of_string a))) true !io
      | [ "cond"; s; a; b; c ] when Hashtbl.mem executed (int_of_string s) ->
        io := EC.api_io_assume (zv (base_of (int_of_string b))) !io;
        if Hashtbl.mem wrote (int_of_string s) then
          io := EC.api_io_assign (zv (base_of (int_of_string c))) (zv (base_of (int_of_string a))) true !io
      | [ "call"; s; b ] when Hashtbl.mem executed (int_of_string s) ->
        let post = EC.api_io_assign (zv 7) (zv 6) true EC.api_io_empty in
        let post = EC.api_io_remove_variables [ z 7 ] post in
        io := if fixed then EC.api_io_finalize_call (zv (base_of (int_of_string b))) [] !io post
          else EC.api_io_finalize_call_upstream !io post
      | _ -> ()) model;
  let (oo, (oi, (uo, opi))) = EC.api_io_view !io in
  let mem b zz = EC.api_zone_mem_base (z b) zz in
  let bad = ref 0 in
  List.iter (fun b -> if not (mem b oi) then incr bad) !reads;
  List.iter (fun b -> if not (mem b oo) then incr bad) !writes;
  List.iter (fun b -> if not (mem b opi) then incr bad) !op;
  List.iter (fun b -> if mem b uo && not (List.mem b !writes) then incr bad) [1; 2; 3; 4; 5; 6];
  !bad = 0

let main () =
  if Sys.getenv_opt "DIFF_STAGE" = Some "probe" then begin
    let d1 = check_sign_val () in
    let d2 = check_forward_binop () in
    let d3 = check_backward_binop () in
    let d4 = check_lattice () in
    let d5 = check_casts () in
    let d6 = check_hcexprs_live () in
    write_json "part_d.json" [
      "sign_val_operators_match_model", json_bool d1;
      "sign_value_forward_transfer_match_model", json_bool d2;
      "sign_value_backward_binop_match_model", json_bool d3;
      "sign_value_lattice_match_model", json_bool d4;
      "sign_value_casts_and_rewrap_match_model", json_bool d5;
      "live_hcexprs_signed_zero", json_bool d6;
    ];
    if !mismatches <> [] then
      Printf.eprintf "[diff] Part D mismatches: %s\n" (String.concat ", " !mismatches);
    let (b, u, c, w, distinct, upc, fxc) = replay_oracle () in
    let n_io = try int_of_string (Sys.getenv "DIFF_IO_SNIPPETS") with _ -> 0 in
    let fixed_ok = ref 0 and up_ok = ref 0 in
    for k = 0 to n_io - 1 do
      if replay_io ~fixed:true k then incr fixed_ok;
      if replay_io ~fixed:false k then incr up_ok
    done;
    let stat k = try Hashtbl.find e_stats k with Not_found -> 0 in
    write_json "part_e.json" [
      "oracle_lines_replayed",
      Printf.sprintf "{\"bin\": %d, \"un\": %d, \"cast\": %d, \"wrapu\": %d, \"fmul\": %d}"
        (stat "bin") (stat "un") (stat "cast") (stat "wrapu") (stat "fmul");
      "binary64_zero_pairs_with_distinct_products", string_of_int distinct;
      "upstream_equality_conflations", string_of_int upc;
      "fixed_equality_conflations", string_of_int fxc;
      "inout_snippets", string_of_int n_io;
      "inout_fixed_model_sound", string_of_int !fixed_ok;
      "inout_upstream_model_sound", string_of_int !up_ok;
      "first_failures", "[" ^ String.concat ", " (List.map (Printf.sprintf "%S") (List.rev !e_fail)) ^ "]";
      "checks",
      Printf.sprintf
        "{\"forward_binop_sound_on_oracle\": %s, \"unary_sound_on_oracle\": %s, \"casts_sound_on_oracle\": %s, \"unsigned_wrap_matches_oracle\": %s, \"upstream_equality_conflates_distinct_products\": %s, \"fixed_equality_separates_them\": %s, \"fixed_inout_model_sound_on_every_snippet\": %s, \"upstream_inout_model_misses_call_reads\": %s}"
        (json_bool b) (json_bool u) (json_bool c) (json_bool w) (json_bool (upc > 0 && upc = distinct))
        (json_bool (fxc = 0)) (json_bool (!fixed_ok = n_io)) (json_bool (!up_ok < n_io));
    ];
    prerr_endline "[diff] Parts D and E written."
  end

let () = Boot.Main.extend main
