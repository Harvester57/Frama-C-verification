(* Part D: in-process probe of the live Frama-C kernel (frama-c.kernel),
   loaded with -load-module. Reads $DIFF_PARTD_IN (written by
   seeded_programs.py) and writes JSON to $DIFF_UPSTREAM_OUT.
   Directly probes Frama-C 35.0~~dev kernel parsing modules across all 11
   Parser_core defects D1..D11 (#331..#341):
     - Clexer.initial (empty /*@*/ comment eat, UTF-8 wide string split,
       C hex \X / 64-bit wrap)
     - Clexer.push_context / add_type / add_identifier / pop_context
       (Lexerhack undo-stack desync)
     - Frontc.parse (Cparser int(T) parameter typedef disambiguation &
       spec drop on typedef declarations)
     - Logic_preprocess.file (//@ ... */ premature close injection &
       _FC_UTF8_ sentinel collision / Char.chr crash)
     - Logic_lexer.token (ACSL hex chunking, octal/UCN Char.chr crash,
       check/admit requires merge & state_stack leak)
     - Logic_lexer.annot / Logic_lexer.lexpr (Logic_parser loop assigns/alloc
       drop, unary '+' erasure in sizeof(+c), '\3' label quote corruption). *)

open Frama_c_kernel

let out_file = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json"
let in_file = try Sys.getenv "DIFF_PARTD_IN" with Not_found -> "partd_cases.txt"
let json_escape s =
  let buf = Buffer.create (String.length s + 8) in
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string buf "\\\""
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | '\r' -> Buffer.add_string buf "\\r"
      | '\t' -> Buffer.add_string buf "\\t"
      | c when Char.code c < 0x20 || Char.code c >= 0x7f ->
          Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char buf c)
    s;
  Buffer.contents buf

let q s = "\"" ^ json_escape s ^ "\""

let tmp_counter = ref 0

let write_tmp_file ~ext content =
  incr tmp_counter;
  let path = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "fc_partd_%d.%s" !tmp_counter ext) in
  let oc = open_out_bin path in
  output_string oc content;
  close_out oc;
  path

let read_all path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let contains_sub ~sub s =
  let ls = String.length s and ln = String.length sub in
  if ln = 0 then true
  else if ln > ls then false
  else
    let rec go i =
      if i + ln > ls then false
      else if String.sub s i ln = sub then true
      else go (i + 1)
    in
    go 0

(* ------------------------------------------------------------------ *)
(* D1 (#331): Clexer empty /*@*/ comment eat                           *)
(* ------------------------------------------------------------------ *)

let lex_all_tokens content =
  let path = write_tmp_file ~ext:"c" content in
  let lb, lexer = Clexer.init ~filename:path Clexer.initial in
  let rec loop acc =
    match lexer lb with
    | Cparser.EOF -> List.rev acc
    | tok -> loop (tok :: acc)
  in
  let res =
    try
      let toks = loop [] in
      Clexer.finish ();
      Ok toks
    with exn ->
      (try Clexer.finish () with _ -> ());
      Error exn
  in
  (try Sys.remove path with _ -> ());
  res

let probe_clex_comment tag is_empty =
  let var =
    if contains_sub ~sub:"_y" tag then "y"
    else if contains_sub ~sub:"_z" tag then "z"
    else "x"
  in
  let src =
    if is_empty = "1" then Printf.sprintf "/*@*/ int %s = 1; /* end */\n" var
    else if contains_sub ~sub:"c_comment" tag then Printf.sprintf "/**/ int %s = 1; /* end */\n" var
    else Printf.sprintf "/*@ assert 1 == 1; */ int %s = 1; /* end */\n" var
  in
  match lex_all_tokens src with
  | Ok toks ->
      let found = List.exists (function Cparser.IDENT s -> s = var | _ -> false) toks in
      if found then "preserved" else "swallowed"
  | Error _ -> "err"

(* ------------------------------------------------------------------ *)
(* D2 (#332): Clexer UTF-8 wide string split & C hex escape            *)
(* ------------------------------------------------------------------ *)

let probe_clex_utf8 byte_strs =
  let buf = Buffer.create 16 in
  Buffer.add_string buf "L\"";
  List.iter (fun bs -> Buffer.add_char buf (Char.chr (int_of_string bs))) byte_strs;
  Buffer.add_string buf "\"";
  match lex_all_tokens (Buffer.contents buf) with
  | Ok [ Cparser.CST_WSTRING (ws, _) ] ->
      "[" ^ String.concat "," (List.map Int64.to_string ws) ^ "]"
  | Ok _ -> q "unexpected"
  | Error _ -> q "err"

let probe_clex_hex esc digits =
  let src = Printf.sprintf "const char s_hex[] = \"\\%s%s\";\n" esc digits in
  let path = write_tmp_file ~ext:"i" src in
  let fp = Filepath.of_string path in
  let ans =
    try
      let cil_file, _ = Frontc.parse ~original:fp fp in
      let rec find = function
        | [] -> "not_found"
        | Cil_types.GVar (vi, { Cil_types.init = Some (Cil_types.StrInit (Cil_types.Str s)) }, _) :: _
          when vi.Cil_types.vname = "s_hex" ->
            let v = if String.length s = 0 then 0 else Char.code s.[0] in
            Printf.sprintf "ok:%d" v
        | _ :: tl -> find tl
      in
      find cil_file.Cil_types.globals
    with _ ->
      (try Clexer.finish () with _ -> ());
      (try Errorloc.finishParsing () with _ -> ());
      "err"
  in
  (try Sys.remove path with _ -> ());
  ans

(* ------------------------------------------------------------------ *)
(* D3 (#333) & D4 (#334): Frontc.parse (Cparser)                       *)
(* ------------------------------------------------------------------ *)

let probe_cparser_param tag is_typedef =
  let sym = if contains_sub ~sub:"_U" tag then "U" else if contains_sub ~sub:"_y" tag then "y" else "T" in
  let src =
    if is_typedef = "1" then
      Printf.sprintf "typedef int %s;\nint f(int (%s));\n" sym sym
    else
      Printf.sprintf "int f(int (%s));\n" sym
  in
  let path = write_tmp_file ~ext:"i" src in
  let fp = Filepath.of_string path in
  let ans =
    try
      let cil_file, _ = Frontc.parse ~original:fp fp in
      let rec find = function
        | [] -> "not_found"
        | Cil_types.GFunDecl (_, vi, _) :: _ when vi.Cil_types.vname = "f" -> (
            match vi.Cil_types.vtype.Cil_types.tnode with
            | Cil_types.TFun (_, Some [ (_, pty, _) ], _) -> (
                match pty.Cil_types.tnode with
                | Cil_types.TPtr { Cil_types.tnode = Cil_types.TFun _; _ } -> "fnptr"
                | Cil_types.TInt _ | Cil_types.TNamed _ -> "named_int"
                | _ -> "other_param")
            | _ -> "other_fun")
        | _ :: tl -> find tl
      in
      find cil_file.Cil_types.globals
    with _ ->
      (try Clexer.finish () with _ -> ());
      (try Errorloc.finishParsing () with _ -> ());
      "err"
  in
  (try Sys.remove path with _ -> ());
  ans

let probe_cparser_spec decl_kind =
  let src =
    match decl_kind with
    | "fun" -> "/*@ requires \\true; */\nint f(void);\n"
    | "typedef" -> "/*@ requires \\true; */\ntypedef int T_spec;\nint main(void) { return 0; }\n"
    | "only_typedef" -> "/*@ requires \\true; */\ntypedef int;\nint main(void) { return 0; }\n"
    | _ -> failwith ("unknown decl_kind: " ^ decl_kind)
  in
  let path = write_tmp_file ~ext:"i" src in
  let fp = Filepath.of_string path in
  let ans =
    try
      let cil_file, _ = Frontc.parse ~original:fp fp in
      let has_spec =
        List.exists
          (function
            | Cil_types.GFunDecl (sp, _, _) ->
                List.exists (fun b -> b.Cil_types.b_requires <> []) sp.Cil_types.spec_behavior
            | _ -> false)
          cil_file.Cil_types.globals
      in
      if has_spec then "kept" else "dropped"
    with _ ->
      (try Clexer.finish () with _ -> ());
      (try Errorloc.finishParsing () with _ -> ());
      "err"
  in
  (try Sys.remove path with _ -> ());
  ans

(* ------------------------------------------------------------------ *)
(* D5 (#335): Clexer/Lexerhack context stack                           *)
(* ------------------------------------------------------------------ *)

let lh_idx = ref 0

let probe_lexerhack outer_bind inner_bind =
  incr lh_idx;
  let name = Printf.sprintf "LH_T_%d" !lh_idx in
  let path = write_tmp_file ~ext:"c" (name ^ "\n") in
  let lb, lexer = Clexer.init ~filename:path Clexer.initial in
  let apply_bind = function
    | "type" -> Clexer.add_type name
    | "ident" -> Clexer.add_identifier name
    | "none" -> ()
    | s -> failwith ("unknown bind: " ^ s)
  in
  apply_bind outer_bind;
  Clexer.push_context ();
  apply_bind inner_bind;
  Clexer.pop_context ();
  let res =
    try
      let tok = lexer lb in
      Clexer.finish ();
      match tok with
      | Cparser.NAMED_TYPE s when s = name -> "type"
      | Cparser.IDENT s when s = name -> "ident"
      | _ -> "other"
    with _ ->
      (try Clexer.finish () with _ -> ());
      "err"
  in
  (try Sys.remove path with _ -> ());
  res

(* ------------------------------------------------------------------ *)
(* D6 (#336) & D7 (#337): Logic_preprocess.file                        *)
(* ------------------------------------------------------------------ *)

let run_logic_preprocess content =
  let path = write_tmp_file ~ext:"c" content in
  let fp = Filepath.of_string path in
  let cpp_cmd src dst = Printf.sprintf "cp %s %s" (Filename.quote (Filepath.to_string src)) (Filename.quote (Filepath.to_string dst)) in
  let res =
    try
      let out_fp = Logic_preprocess.file ".i" cpp_cmd fp in
      let out_s = read_all (Filepath.to_string out_fp) in
      (try Sys.remove (Filepath.to_string out_fp) with _ -> ());
      Ok out_s
    with
    | Invalid_argument _ -> Error "crash"
    | _ -> Error "err"
  in
  (try Sys.remove path with _ -> ());
  res

let has_premature_close_in_annot s =
  (* Find the first "/*@" and check if "*/" appears before a following "x = 1;" or "y = 1;" *)
  let ls = String.length s in
  let rec find_at i =
    if i + 3 > ls then None
    else if String.sub s i 3 = "/*@" then Some (i + 3)
    else find_at (i + 1)
  in
  match find_at 0 with
  | None -> false
  | Some start ->
      let rest = String.sub s start (ls - start) in
      contains_sub ~sub:"*/ x = 1;" rest || contains_sub ~sub:"*/ y = 1;" rest

let probe_pp_oneline kind =
  let src =
    match kind with
    | "assert_1" -> "int f(void) {\n  //@ assert 1 == 1;\n  return 0;\n}\n"
    | "assert_2" -> "int f(void) {\n  //@ assert 2 + 2 == 4;\n  return 0;\n}\n"
    | "close_x" -> "int f(void) {\n  int x = 0;\n  //@ */ x = 1;\n  return x;\n}\n"
    | "close_y" -> "int f(void) {\n  int y = 0;\n  //@ */ y = 1;\n  return y;\n}\n"
    | _ -> failwith ("unknown pp_oneline kind: " ^ kind)
  in
  match run_logic_preprocess src with
  | Ok out_s -> if has_premature_close_in_annot out_s then "inject" else "safe"
  | Error e -> e

let probe_pp_sentinel kind =
  let src =
    match kind with
    | "clean" -> "int main(void) {\n  /*@ assert 1 == 1; */\n  return 0;\n}\n"
    | "collision" -> "int main(void) {\n  /*@ assert __FC_UTF8_65 == 0; */\n  return 0;\n}\n"
    | "crash" ->
        Printf.sprintf "int main(void) {\n  /*@ assert %c%c%c1 < 0; */\n  return 0;\n}\n"
          (Char.chr 226) (Char.chr 136) (Char.chr 146)
    | _ -> failwith ("unknown pp_sentinel kind: " ^ kind)
  in
  match run_logic_preprocess src with
  | Ok out_s ->
      if kind = "collision" && (not (contains_sub ~sub:"__FC_UTF8_65" out_s)) && contains_sub ~sub:"assert A == 0" out_s
      then "corrupted"
      else "ok"
  | Error e -> e

(* ------------------------------------------------------------------ *)
(* D8 (#338) & D9 (#339): Logic_lexer.token                            *)
(* ------------------------------------------------------------------ *)

let decode_logic_char_const ~wide s =
  let start = if wide then 2 else 1 in
  let len = String.length s - start - 1 in
  if len < 0 then "err"
  else
    let shift = if wide then 32 else 8 in
    let acc = ref Z.zero in
    for i = start to start + len - 1 do
      acc := Z.add (Z.shift_left !acc shift) (Z.of_int (Char.code s.[i]))
    done;
    "ok:" ^ Z.to_string !acc

let lex_single_logic_char ~wide lit =
  let lb = Lexing.from_string lit in
  try
    match Logic_lexer.token lb with
    | Logic_parser.INT_CONSTANT s -> decode_logic_char_const ~wide s
    | _ -> "other"
  with
  | Invalid_argument _ -> "crash"
  | _ -> "err"

let probe_logic_hex wide digits =
  let w = wide = "1" in
  let lit = if w then Printf.sprintf "L'\\x%s'" digits else Printf.sprintf "'\\x%s'" digits in
  lex_single_logic_char ~wide:w lit

let probe_logic_oct digits = lex_single_logic_char ~wide:false (Printf.sprintf "'\\%s'" digits)

let probe_logic_ucn hex4 =
  let lb = Lexing.from_string ("\\u" ^ hex4) in
  try
    let _ = Logic_lexer.token lb in
    "ok"
  with
  | Invalid_argument _ -> "crash"
  | _ -> "err"

let lex_all_logic s =
  let lb = Lexing.from_string s in
  let rec go acc =
    match Logic_lexer.token lb with
    | Logic_parser.EOF -> List.rev acc
    | t -> go (t :: acc)
  in
  go []

let probe_logic_stream case_id =
  match case_id with
  | "clause_ok" -> (
      let toks = lex_all_logic "check requires x > 0;" in
      match toks with
      | Logic_parser.CHECK_REQUIRES :: _ -> "merged"
      | Logic_parser.CHECK :: Logic_parser.REQUIRES :: _ -> "split"
      | _ -> "other")
  | "expr_minus" -> (
      let toks = lex_all_logic "check requires - x < 0;" in
      match toks with
      | Logic_parser.CHECK_REQUIRES :: _ -> "merged"
      | Logic_parser.CHECK :: Logic_parser.REQUIRES :: _ -> "split"
      | _ -> "other")
  | "admit_minus" -> (
      let toks = lex_all_logic "admit requires - x < 0;" in
      match toks with
      | Logic_parser.ADMIT_REQUIRES :: _ -> "merged"
      | Logic_parser.ADMIT :: Logic_parser.REQUIRES :: _ -> "split"
      | _ -> "other")
  | "stack_clean" -> (
      let _ = lex_all_logic "assert (1 ? 2 : 3) == 2;" in
      let toks2 = lex_all_logic "lbl : assert 1 == 1;" in
      if List.mem Logic_parser.COLON2 toks2 then "colon2"
      else if List.mem Logic_parser.COLON toks2 then "colon"
      else "other")
  | "stack_leak" -> (
      (* First stream leaks STTest on check ? a : b; then second stream sees COLON2 on lbl : *)
      let _ = lex_all_logic "check ? a : b;" in
      let toks2 = lex_all_logic "lbl : assert 1 == 1;" in
      (* Clean up any leftover state so subsequent tests are unaffected *)
      let _ = lex_all_logic ":" in
      if List.mem Logic_parser.COLON2 toks2 then "colon2"
      else if List.mem Logic_parser.COLON toks2 then "colon"
      else "other")
  | _ -> failwith ("unknown logic_stream case: " ^ case_id)

(* ------------------------------------------------------------------ *)
(* D10 (#340) & D11 (#341): Logic_parser via Logic_lexer.annot / lexpr *)
(* ------------------------------------------------------------------ *)

let unknown_pos = (Filepos.unknown [@alert "-deprecated"])

let probe_logic_loop case_id =
  let src =
    match case_id with
    | "assigns_only" -> "for b1: loop assigns x;"
    | "same_block" -> "for b1: loop assigns x; loop allocates p;"
    | "drop_assigns" -> "for b1: loop assigns x; loop allocates p; for b1: loop allocates q;"
    | "drop_alloc" -> "for b1: loop assigns x; loop allocates p; for b1: loop assigns y;"
    | _ -> failwith ("unknown logic_loop case: " ^ case_id)
  in
  try
    match Logic_lexer.annot (unknown_pos, src) with
    | Some (_, Logic_ptree.Aloop_annot (_, cas)) ->
        let has_asg = List.exists (function Logic_ptree.AAssigns _ -> true | _ -> false) cas in
        let has_alc = List.exists (function Logic_ptree.AAllocation _ -> true | _ -> false) cas in
        (match (has_asg, has_alc) with
        | true, true -> "both"
        | true, false -> "assigns_only"
        | false, true -> "alloc_only"
        | false, false -> "neither")
    | _ -> "other"
  with _ -> "err"

let probe_logic_uplus expr_kind =
  let src =
    match expr_kind with
    | "bare" -> "sizeof(c)"
    | "minus" -> "sizeof(-c)"
    | "plus" -> "sizeof(+c)"
    | "plus_plus" -> "sizeof(+ +c)"
    | _ -> failwith ("unknown uplus kind: " ^ expr_kind)
  in
  try
    match Logic_lexer.lexpr (unknown_pos, src) with
    | Some (_, { Logic_ptree.lexpr_node = Logic_ptree.PLsizeofE inner; _ }) -> (
        match inner.Logic_ptree.lexpr_node with
        | Logic_ptree.PLvar "c" -> "bare"
        | Logic_ptree.PLunop (Logic_ptree.Uminus, _) -> "uminus"
        | _ -> "other_inner")
    | _ -> "other"
  with _ -> "err"

let probe_logic_label lbl =
  let src = Printf.sprintf "assert \"%s\": 1 == 1;" lbl in
  try
    match Logic_lexer.annot (unknown_pos, src) with
    | Some (_, Logic_ptree.Acode_annot (_, Logic_ptree.AAssert (_, tp))) -> (
        match tp.Logic_ptree.tp_statement.Logic_ptree.lexpr_node with
        | Logic_ptree.PLnamed (name, _) -> name
        | _ -> "unnamed")
    | _ -> "other"
  with _ -> "err"

(* ------------------------------------------------------------------ *)
(* Main hook                                                           *)
(* ------------------------------------------------------------------ *)

let () =
  Boot.Main.extend (fun () ->
      ignore (Ast.get ());
      let clex_comment = ref []
      and clex_utf8 = ref []
      and clex_hex = ref []
      and cparser_param = ref []
      and cparser_spec = ref []
      and lexerhack = ref []
      and pp_oneline = ref []
      and pp_sentinel = ref []
      and logic_hex = ref []
      and logic_oct = ref []
      and logic_ucn = ref []
      and logic_stream = ref []
      and logic_loop = ref []
      and logic_uplus = ref []
      and logic_label = ref [] in
      let add r line v = r := Printf.sprintf "[%s,%s]" (q line) v :: !r in
      let ic = open_in in_file in
      (try
         while true do
           let line = input_line ic in
           match String.split_on_char ' ' line with
           | [ "CLEX_COMMENT"; tag; is_empty ] -> add clex_comment line (q (probe_clex_comment tag is_empty))
           | "CLEX_UTF8" :: _tag :: bs -> add clex_utf8 line (probe_clex_utf8 bs)
           | [ "CLEX_HEX"; _tag; esc; digits ] -> add clex_hex line (q (probe_clex_hex esc digits))
           | [ "CPARSER_PARAM"; tag; is_td ] -> add cparser_param line (q (probe_cparser_param tag is_td))
           | [ "CPARSER_SPEC"; _tag; dk ] -> add cparser_spec line (q (probe_cparser_spec dk))
           | [ "LEXERHACK"; _tag; outer_b; inner_b ] -> add lexerhack line (q (probe_lexerhack outer_b inner_b))
           | [ "PP_ONELINE"; _tag; kind ] -> add pp_oneline line (q (probe_pp_oneline kind))
           | [ "PP_SENTINEL"; _tag; kind ] -> add pp_sentinel line (q (probe_pp_sentinel kind))
           | [ "LOGIC_HEX"; _tag; wide; digits ] -> add logic_hex line (q (probe_logic_hex wide digits))
           | [ "LOGIC_OCT"; _tag; digits ] -> add logic_oct line (q (probe_logic_oct digits))
           | [ "LOGIC_UCN"; _tag; hex4 ] -> add logic_ucn line (q (probe_logic_ucn hex4))
           | [ "LOGIC_STREAM"; _tag; cid ] -> add logic_stream line (q (probe_logic_stream cid))
           | [ "LOGIC_LOOP"; _tag; cid ] -> add logic_loop line (q (probe_logic_loop cid))
           | [ "LOGIC_UPLUS"; _tag; ek ] -> add logic_uplus line (q (probe_logic_uplus ek))
           | [ "LOGIC_LABEL"; _tag; lbl ] -> add logic_label line (q (probe_logic_label lbl))
           | _ -> ()
         done
       with End_of_file -> close_in ic);
      let jlist r = "[" ^ String.concat "," (List.rev !r) ^ "]" in
      let oc = open_out out_file in
      Printf.fprintf oc
        "{\"clex_comment\":%s,\"clex_utf8\":%s,\"clex_hex\":%s,\"cparser_param\":%s,\"cparser_spec\":%s,\"lexerhack\":%s,\"pp_oneline\":%s,\"pp_sentinel\":%s,\"logic_hex\":%s,\"logic_oct\":%s,\"logic_ucn\":%s,\"logic_stream\":%s,\"logic_loop\":%s,\"logic_uplus\":%s,\"logic_label\":%s}\n"
        (jlist clex_comment) (jlist clex_utf8) (jlist clex_hex) (jlist cparser_param) (jlist cparser_spec)
        (jlist lexerhack) (jlist pp_oneline) (jlist pp_sentinel) (jlist logic_hex) (jlist logic_oct)
        (jlist logic_ucn) (jlist logic_stream) (jlist logic_loop) (jlist logic_uplus) (jlist logic_label);
      close_out oc;
      let total =
        List.fold_left (fun acc r -> acc + List.length !r) 0
          [ clex_comment; clex_utf8; clex_hex; cparser_param; cparser_spec; lexerhack; pp_oneline;
            pp_sentinel; logic_hex; logic_oct; logic_ucn; logic_stream; logic_loop; logic_uplus; logic_label ]
      in
      Printf.printf "[diff-D] live kernel parser probe: %d cases across 15 families (D1..D11) written to %s\n"
        total out_file)
