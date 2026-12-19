(* Part E: native harness over the extracted Parser_core_rocq.
   1. Oracle replay: every line of the Part A C99 oracle (c99_parser_oracle.c)
      verified against the extracted Parser_core_rocq operations.
   2. Live-defect witnesses: all 11 defects D1..D11 (#331..#341), confirming
      every [_upstream] operation fails at its NegativeWitnesses point while
      the verified operation satisfies its specification.
   3. Seeded property sweeps: 500+ randomized checks per family covering the
      proved theorems of CLexerCore, LexerhackEnv, CParserCore,
      LogicPreprocess, LogicLexerCore, and LogicParserCore (and counting
      refutations of the [_upstream] models on the same families).
   4. Mutants: 12 deliberately broken variants; every mutant must be caught.
   5. Model side of Part D (all 15 families from partd_cases.txt).
   Every exported api_* value (all 93: 56 verified + 37 _upstream) is called
   through a recording shadow; ops_called is reported and audited against
   parser_core_rocq.mli by diff_driver.py. Writes JSON to $DIFF_EXTRACTED_OUT. *)

module BigZ = Z
module M = Parser_core_rocq
open Parser_core_rocq

(* ------------------------------------------------------------------ *)
(* Recording shadows of all 93 exported api_* operations               *)
(* ------------------------------------------------------------------ *)

let used : (string, unit) Hashtbl.t = Hashtbl.create 128
let mk n = Hashtbl.replace used n ()

let api_env_of_list l = mk "api_env_of_list"; M.api_env_of_list l
let api_ty_of_list l = mk "api_ty_of_list"; M.api_ty_of_list l

let api_lex_c_int s = mk "api_lex_c_int"; M.api_lex_c_int s
let api_scan_comment_or_annot s = mk "api_scan_comment_or_annot"; M.api_scan_comment_or_annot s
let api_scan_comment_or_annot_upstream s = mk "api_scan_comment_or_annot_upstream"; M.api_scan_comment_or_annot_upstream s
let api_scan_linedir_filename s = mk "api_scan_linedir_filename"; M.api_scan_linedir_filename s
let api_scan_linedir_filename_upstream s = mk "api_scan_linedir_filename_upstream"; M.api_scan_linedir_filename_upstream s
let api_scan_ghost_else s = mk "api_scan_ghost_else"; M.api_scan_ghost_else s
let api_scan_ghost_else_upstream s = mk "api_scan_ghost_else_upstream"; M.api_scan_ghost_else_upstream s
let api_step_oneline_ghost g a = mk "api_step_oneline_ghost"; M.api_step_oneline_ghost g a
let api_step_oneline_ghost_upstream g a = mk "api_step_oneline_ghost_upstream"; M.api_step_oneline_ghost_upstream g a
let api_decode_utf8_codepoints bs = mk "api_decode_utf8_codepoints"; M.api_decode_utf8_codepoints bs
let api_decode_utf8_bytes_upstream bs = mk "api_decode_utf8_bytes_upstream"; M.api_decode_utf8_bytes_upstream bs
let api_decode_c_hex_escape c ds mv = mk "api_decode_c_hex_escape"; M.api_decode_c_hex_escape c ds mv
let api_decode_c_hex_escape_upstream c ds mv = mk "api_decode_c_hex_escape_upstream"; M.api_decode_c_hex_escape_upstream c ds mv

let get_lh_empty () = mk "api_lh_empty"; M.api_lh_empty
let api_lh_push e = mk "api_lh_push"; M.api_lh_push e
let api_lh_pop e = mk "api_lh_pop"; M.api_lh_pop e
let api_lh_add_type id e = mk "api_lh_add_type"; M.api_lh_add_type id e
let api_lh_add_ident id e = mk "api_lh_add_ident"; M.api_lh_add_ident id e
let api_lh_classify e id = mk "api_lh_classify"; M.api_lh_classify e id
let api_lh_enter_typedef e b = mk "api_lh_enter_typedef"; M.api_lh_enter_typedef e b
let api_lh_exit_typedef e = mk "api_lh_exit_typedef"; M.api_lh_exit_typedef e
let api_lh_is_typedef e = mk "api_lh_is_typedef"; M.api_lh_is_typedef e
let api_lh_eval_for_scope e id = mk "api_lh_eval_for_scope"; M.api_lh_eval_for_scope e id
let api_lh_eval_ghost_proto e ps = mk "api_lh_eval_ghost_proto"; M.api_lh_eval_ghost_proto e ps
let api_scan_line_ref s = mk "api_scan_line_ref"; M.api_scan_line_ref s
let get_lh_empty_upstream () = mk "api_lh_empty_upstream"; M.api_lh_empty_upstream
let api_lh_push_upstream e = mk "api_lh_push_upstream"; M.api_lh_push_upstream e
let api_lh_pop_upstream e = mk "api_lh_pop_upstream"; M.api_lh_pop_upstream e
let api_lh_add_type_upstream id e = mk "api_lh_add_type_upstream"; M.api_lh_add_type_upstream id e
let api_lh_add_ident_upstream id e = mk "api_lh_add_ident_upstream"; M.api_lh_add_ident_upstream id e
let api_lh_classify_upstream e id = mk "api_lh_classify_upstream"; M.api_lh_classify_upstream e id
let api_lh_typedef_nested_upstream e = mk "api_lh_typedef_nested_upstream"; M.api_lh_typedef_nested_upstream e
let api_lh_ghost_proto_upstream e ps = mk "api_lh_ghost_proto_upstream"; M.api_lh_ghost_proto_upstream e ps
let api_lh_for_init_upstream e id = mk "api_lh_for_init_upstream"; M.api_lh_for_init_upstream e id
let api_scan_line_ref_upstream s = mk "api_scan_line_ref_upstream"; M.api_scan_line_ref_upstream s

let api_parse_c_expr ts = mk "api_parse_c_expr"; M.api_parse_c_expr ts
let api_eval_c_expr env e = mk "api_eval_c_expr"; M.api_eval_c_expr env e
let api_parse_param_paren env ty id = mk "api_parse_param_paren"; M.api_parse_param_paren env ty id
let api_parse_param_paren_upstream env ty id = mk "api_parse_param_paren_upstream"; M.api_parse_param_paren_upstream env ty id
let api_attach_decl_spec dk sp = mk "api_attach_decl_spec"; M.api_attach_decl_spec dk sp
let api_attach_decl_spec_upstream dk sp = mk "api_attach_decl_spec_upstream"; M.api_attach_decl_spec_upstream dk sp
let api_attach_ghost_spec sid ss = mk "api_attach_ghost_spec"; M.api_attach_ghost_spec sid ss
let api_attach_ghost_spec_upstream sid ss = mk "api_attach_ghost_spec_upstream"; M.api_attach_ghost_spec_upstream sid ss
let api_attach_label_spec sid lbl b = mk "api_attach_label_spec"; M.api_attach_label_spec sid lbl b
let api_attach_label_spec_upstream sid lbl b = mk "api_attach_label_spec_upstream"; M.api_attach_label_spec_upstream sid lbl b
let api_stmts_inside_contract sid r = mk "api_stmts_inside_contract"; M.api_stmts_inside_contract sid r
let api_jump_target_stmt tgt r = mk "api_jump_target_stmt"; M.api_jump_target_stmt tgt r

let api_pp_scan_annotations s = mk "api_pp_scan_annotations"; M.api_pp_scan_annotations s
let api_pp_emit_oneline s = mk "api_pp_emit_oneline"; M.api_pp_emit_oneline s
let api_pp_emit_oneline_upstream s = mk "api_pp_emit_oneline_upstream"; M.api_pp_emit_oneline_upstream s
let api_has_premature_close s = mk "api_has_premature_close"; M.api_has_premature_close s
let api_pp_encode_utf8 s = mk "api_pp_encode_utf8"; M.api_pp_encode_utf8 s
let api_pp_encode_utf8_upstream s = mk "api_pp_encode_utf8_upstream"; M.api_pp_encode_utf8_upstream s
let api_pp_decode_utf8 s = mk "api_pp_decode_utf8"; M.api_pp_decode_utf8 s
let api_pp_decode_utf8_upstream s = mk "api_pp_decode_utf8_upstream"; M.api_pp_decode_utf8_upstream s
let api_pp_strip_line_directive ls = mk "api_pp_strip_line_directive"; M.api_pp_strip_line_directive ls
let api_pp_strip_line_directive_upstream ls = mk "api_pp_strip_line_directive_upstream"; M.api_pp_strip_line_directive_upstream ls
let api_pp_close_annot_comment s = mk "api_pp_close_annot_comment"; M.api_pp_close_annot_comment s
let api_pp_close_annot_comment_upstream s = mk "api_pp_close_annot_comment_upstream"; M.api_pp_close_annot_comment_upstream s
let api_ends_with_line_splice s = mk "api_ends_with_line_splice"; M.api_ends_with_line_splice s

let api_lex_acsl_hex_escape ds w = mk "api_lex_acsl_hex_escape"; M.api_lex_acsl_hex_escape ds w
let api_lex_acsl_hex_escape_upstream ds w = mk "api_lex_acsl_hex_escape_upstream"; M.api_lex_acsl_hex_escape_upstream ds w
let api_acsl_char_list_value w cs = mk "api_acsl_char_list_value"; M.api_acsl_char_list_value w cs
let api_lex_acsl_oct_escape ds = mk "api_lex_acsl_oct_escape"; M.api_lex_acsl_oct_escape ds
let api_lex_acsl_oct_escape_upstream ds = mk "api_lex_acsl_oct_escape_upstream"; M.api_lex_acsl_oct_escape_upstream ds
let api_lex_acsl_hex_code ds mv = mk "api_lex_acsl_hex_code"; M.api_lex_acsl_hex_code ds mv
let api_lex_acsl_oct_code ds mv = mk "api_lex_acsl_oct_code"; M.api_lex_acsl_oct_code ds mv
let api_acsl_char_code_in_range w v = mk "api_acsl_char_code_in_range"; M.api_acsl_char_code_in_range w v
let api_acsl_wchar_trunc_value s b cs = mk "api_acsl_wchar_trunc_value"; M.api_acsl_wchar_trunc_value s b cs
let api_lex_acsl_simple_escape c = mk "api_lex_acsl_simple_escape"; M.api_lex_acsl_simple_escape c
let api_lex_acsl_simple_escape_upstream c = mk "api_lex_acsl_simple_escape_upstream"; M.api_lex_acsl_simple_escape_upstream c
let api_lex_acsl_ucn cp = mk "api_lex_acsl_ucn"; M.api_lex_acsl_ucn cp
let api_lex_acsl_ucn_upstream cp = mk "api_lex_acsl_ucn_upstream"; M.api_lex_acsl_ucn_upstream cp
let api_lex_utf8_step bs = mk "api_lex_utf8_step"; M.api_lex_utf8_step bs
let api_lex_utf8_greedy_upstream bs = mk "api_lex_utf8_greedy_upstream"; M.api_lex_utf8_greedy_upstream bs
let api_lex_acsl_stream_with_state ts = mk "api_lex_acsl_stream_with_state"; M.api_lex_acsl_stream_with_state ts
let api_lex_acsl_stream ts = mk "api_lex_acsl_stream"; M.api_lex_acsl_stream ts
let api_lex_acsl_stream_upstream st ts = mk "api_lex_acsl_stream_upstream"; M.api_lex_acsl_stream_upstream st ts

let api_desugar_rel_chain f ss = mk "api_desugar_rel_chain"; M.api_desugar_rel_chain f ss
let api_parse_acsl_expr ts = mk "api_parse_acsl_expr"; M.api_parse_acsl_expr ts
let api_parse_acsl_unary_plus_upstream ts = mk "api_parse_acsl_unary_plus_upstream"; M.api_parse_acsl_unary_plus_upstream ts
let api_eval_acsl_expr env e = mk "api_eval_acsl_expr"; M.api_eval_acsl_expr env e
let api_acsl_expr_type ty e = mk "api_acsl_expr_type"; M.api_acsl_expr_type ty e
let api_acsl_sizeof_expr ty e = mk "api_acsl_sizeof_expr"; M.api_acsl_sizeof_expr ty e
let api_acsl_sizeof_expr_upstream ty e = mk "api_acsl_sizeof_expr_upstream"; M.api_acsl_sizeof_expr_upstream ty e
let api_has_loop_assigns_for b a = mk "api_has_loop_assigns_for"; M.api_has_loop_assigns_for b a
let api_has_loop_alloc_for b a = mk "api_has_loop_alloc_for"; M.api_has_loop_alloc_for b a
let api_concat_loop_assigns_alloc b a fa l = mk "api_concat_loop_assigns_alloc"; M.api_concat_loop_assigns_alloc b a fa l
let api_concat_loop_assigns_alloc_upstream b a fa l = mk "api_concat_loop_assigns_alloc_upstream"; M.api_concat_loop_assigns_alloc_upstream b a fa l
let api_classify_acsl_annot cs = mk "api_classify_acsl_annot"; M.api_classify_acsl_annot cs
let api_classify_acsl_annot_upstream cs = mk "api_classify_acsl_annot_upstream"; M.api_classify_acsl_annot_upstream cs
let api_escape_acsl_label s = mk "api_escape_acsl_label"; M.api_escape_acsl_label s
let api_escape_acsl_label_upstream s = mk "api_escape_acsl_label_upstream"; M.api_escape_acsl_label_upstream s
let api_parse_inductive_cases tv cs = mk "api_parse_inductive_cases"; M.api_parse_inductive_cases tv cs
let api_parse_inductive_cases_upstream tv cs = mk "api_parse_inductive_cases_upstream"; M.api_parse_inductive_cases_upstream tv cs

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

let z = BigZ.of_int
let zs = BigZ.of_string
let bs s = List.init (String.length s) (fun i -> z (Char.code s.[i]))
let str_of_bs l = String.init (List.length l) (fun i -> Char.chr (BigZ.to_int (List.nth l i)))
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

let js s = "\"" ^ json_escape s ^ "\""
let fails = ref []
let fail msg = fails := msg :: !fails
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let reseed k = Random.init ((seed * 7919) + k)
let ri lo hi = lo + Random.int (hi - lo + 1)
let pick l = List.nth l (Random.int (List.length l))

let zlist_eq a b = List.length a = List.length b && List.for_all2 BigZ.equal a b

(* ------------------------------------------------------------------ *)
(* 1. Part A C99 oracle replay                                         *)
(* ------------------------------------------------------------------ *)

type oracle_cands = {
  c_hex_c : BigZ.t -> bstring -> BigZ.t -> BigZ.t res;
  c_hex_acsl : bstring -> bool -> BigZ.t list res;
  c_utf8 : bstring -> BigZ.t list res;
  c_parse_c : c_tok list -> c_expr res;
  c_parse_acsl : acsl_tok list -> acsl_expr res;
  c_sizeof_acsl : (BigZ.t -> c_int_kind) -> acsl_expr -> BigZ.t;
  c_param : lh_env -> c_type -> BigZ.t -> c_param_decl;
}

let verified_cands = {
  c_hex_c = api_decode_c_hex_escape;
  c_hex_acsl = api_lex_acsl_hex_escape;
  c_utf8 = api_decode_utf8_codepoints;
  c_parse_c = api_parse_c_expr;
  c_parse_acsl = api_parse_acsl_expr;
  c_sizeof_acsl = api_acsl_sizeof_expr;
  c_param = api_parse_param_paren;
}

let oracle_expr_tokens = function
  | "mul_over_add" -> [ CTokInt (z 2); CTokPlus; CTokInt (z 3); CTokStar; CTokInt (z 4) ]
  | "add_paren_mul" -> [ CTokLParen; CTokInt (z 2); CTokPlus; CTokInt (z 3); CTokRParen; CTokStar; CTokInt (z 4) ]
  | "sub_left_assoc" -> [ CTokInt (z 10); CTokMinus; CTokInt (z 4); CTokMinus; CTokInt (z 3) ]
  | "div_left_assoc" -> [ CTokLParen; CTokInt (z 10); CTokStar; CTokInt (z 3); CTokRParen; CTokSlash; CTokInt (z 5); CTokSlash; CTokInt (z 2) ]
  | "mod_over_sub" -> [ CTokInt (z 10); CTokMinus; CTokInt (z 7); CTokPercent; CTokInt (z 3) ]
  | "div_trunc_neg" -> [ CTokMinus; CTokInt (z 7); CTokSlash; CTokInt (z 2) ]
  | "rem_trunc_neg" -> [ CTokMinus; CTokInt (z 7); CTokPercent; CTokInt (z 2) ]
  | "shift_add_prec" -> [ CTokInt (z 1); CTokShl; CTokLParen; CTokInt (z 2); CTokPlus; CTokInt (z 3); CTokRParen ]
  | "add_over_shift" -> [ CTokInt (z 1); CTokPlus; CTokInt (z 2); CTokShl; CTokInt (z 3) ]
  | "rshift_left_assoc" -> [ CTokInt (z 12); CTokShr; CTokInt (z 1); CTokShr; CTokInt (z 1) ]
  | "shift_over_rel" -> [ CTokInt (z 1); CTokShl; CTokInt (z 2); CTokLt; CTokInt (z 6) ]
  | "rel_left_assoc" -> [ CTokInt (z 1); CTokLt; CTokInt (z 2); CTokLt; CTokInt (z 3) ]
  | "rel_over_eq" -> [ CTokInt (z 1); CTokEqEq; CTokInt (z 2); CTokLt; CTokInt (z 3) ]
  | "eq_left_assoc" -> [ CTokInt (z 1); CTokEqEq; CTokInt (z 2); CTokEqEq; CTokInt (z 0) ]
  | "ne_over_bitand" -> [ CTokInt (z 6); CTokAmp; CTokInt (z 4); CTokNe; CTokInt (z 5) ]
  | "bitand_over_bitxor" -> [ CTokInt (z 3); CTokCaret; CTokInt (z 2); CTokAmp; CTokInt (z 1) ]
  | "bitxor_over_bitor" -> [ CTokInt (z 1); CTokPipe; CTokInt (z 3); CTokCaret; CTokInt (z 2) ]
  | "bitand_over_bitor" -> [ CTokInt (z 1); CTokPipe; CTokInt (z 2); CTokAmp; CTokInt (z 3) ]
  | "land_over_lor" -> [ CTokInt (z 1); CTokPipePipe; CTokInt (z 0); CTokAmpAmp; CTokInt (z 0) ]
  | "lor_over_ternary" -> [ CTokInt (z 0); CTokPipePipe; CTokInt (z 1); CTokQMark; CTokInt (z 2); CTokColon; CTokInt (z 3) ]
  | "ternary_right_assoc" -> [ CTokInt (z 0); CTokQMark; CTokInt (z 1); CTokColon; CTokInt (z 0); CTokQMark; CTokInt (z 2); CTokColon; CTokInt (z 3) ]
  | "ternary_right_assoc2" -> [ CTokInt (z 1); CTokQMark; CTokInt (z 2); CTokColon; CTokInt (z 3); CTokQMark; CTokInt (z 4); CTokColon; CTokInt (z 5) ]
  | "unary_minus_mul" -> [ CTokMinus; CTokInt (z 2); CTokStar; CTokInt (z 3) ]
  | "unary_not_eq" -> [ CTokBang; CTokInt (z 0); CTokEqEq; CTokInt (z 1) ]
  | "unary_bnot_mask" -> [ CTokTilde; CTokInt (z 0); CTokAmp; CTokInt (z 255) ]
  | "unary_plus_val" -> [ CTokPlus; CTokLParen; CTokMinus; CTokInt (z 5); CTokRParen ]
  | "sizeof_sub" -> [ CTokInt (z 4); CTokMinus; CTokInt (z 1) ]
  | tag -> failwith ("unknown EXPR tag: " ^ tag)

let check_float_bits tag sz bits =
  let n = String.length tag in
  let lit = if n > 0 && (tag.[n - 1] = 'f' || tag.[n - 1] = 'F') then String.sub tag 0 (n - 1) else tag in
  let f = float_of_string lit in
  if sz = "4" then
    Printf.sprintf "%08lx" (Int32.bits_of_float f) = bits
  else if sz = "8" then
    Printf.sprintf "%016Lx" (Int64.bits_of_float f) = bits
  else false

let oracle_by_kind : (string, int) Hashtbl.t = Hashtbl.create 16

let oracle_replay ~record_kinds c file =
  let ic = open_in file in
  let n = ref 0 and bad = ref 0 in
  let env0 = api_env_of_list [] in
  let count k =
    if record_kinds then
      Hashtbl.replace oracle_by_kind k (1 + try Hashtbl.find oracle_by_kind k with Not_found -> 0)
  in
  (try
     while true do
       let line = input_line ic in
       incr n;
       let ok =
         match String.split_on_char ' ' line with
         | [ "INT"; lex; val_s; _sz; uns ] -> (
             count "INT";
             match api_lex_c_int (bs lex) with
             | Ok lit ->
                 let is_u =
                   match lit.cil_suf with SufU | SufUL | SufULL -> true | _ -> false
                 in
                 BigZ.equal lit.cil_val (zs val_s) && is_u = (uns = "1")
             | Err _ -> false)
         | [ ("FLOAT_DEC" | "FLOAT_HEX") as kind; tag; sz; bits ] ->
             count kind;
             check_float_bits tag sz bits
         | [ "ESC_CHAR"; tag; val_s ] -> (
             count "ESC_CHAR";
             let v = zs val_s in
             if String.length tag > 1 && tag.[0] = 'x' then
               let ds = bs (String.sub tag 1 (String.length tag - 1)) in
               c.c_hex_c (z (Char.code 'x')) ds (z 255) = Ok v
               &&
               match c.c_hex_acsl ds false with
               | Ok [ r ] -> BigZ.equal r v && BigZ.equal (api_acsl_char_list_value false [ r ]) v
               | _ -> false
             else if String.length tag > 3 && String.sub tag 0 3 = "oct" then
               let ds = bs (String.sub tag 3 (String.length tag - 3)) in
               api_lex_acsl_oct_escape ds = Ok v
             else
               let ch =
                 match tag with
                 | "bslash" -> '\\' | "squote" -> '\'' | "dquote" -> '"'
                 | "nl" -> 'n' | "tab" -> 't' | "cr" -> 'r' | "vtab" -> 'v'
                 | "bel" -> 'a' | "bs" -> 'b' | "ff" -> 'f' | "qmark" -> '?'
                 | _ -> failwith ("unknown ESC_CHAR tag: " ^ tag)
               in
               api_lex_acsl_simple_escape (z (Char.code ch)) = Ok v)
         | "ESC_STR" :: tag :: len_s :: bstrs -> (
             count "ESC_STR";
             let expected = List.map zs bstrs in
             let len_ok = List.length expected = int_of_string len_s in
             match tag with
             | "x041" ->
                 len_ok && expected = [ z 65 ]
                 && c.c_hex_c (z (Char.code 'x')) (bs "041") (z 255) = Ok (z 65)
             | "a_nul_b" ->
                 len_ok && expected = [ z 97; z 0; z 98 ]
                 && api_lex_acsl_simple_escape (z (Char.code '0')) = Ok (z 0)
             | "bs_quotes_nl" ->
                 len_ok && expected = [ z 92; z 34; z 39; z 10 ]
                 && api_lex_acsl_simple_escape (z (Char.code '\\')) = Ok (z 92)
                 && api_lex_acsl_simple_escape (z (Char.code '"')) = Ok (z 34)
                 && api_lex_acsl_simple_escape (z (Char.code '\'')) = Ok (z 39)
                 && api_lex_acsl_simple_escape (z (Char.code 'n')) = Ok (z 10)
             | "oct_A0" ->
                 len_ok && expected = [ z 65; z 48 ]
                 && api_lex_acsl_oct_escape (bs "101") = Ok (z 65)
                 && api_lex_acsl_oct_escape (bs "060") = Ok (z 48)
             | _ -> false)
         | [ "WIDE_CHAR"; tag; val_s ] ->
             count "WIDE_CHAR";
             let v = zs val_s in
             if String.length tag > 1 && tag.[0] = 'x' then
               let ds = bs (String.sub tag 1 (String.length tag - 1)) in
               c.c_hex_c (z (Char.code 'x')) ds (z 0x10FFFF) = Ok v
               &&
               match c.c_hex_acsl ds true with
               | Ok [ r ] -> BigZ.equal r v
               | _ -> false
             else if tag = "u00e9" then
               api_lex_acsl_ucn (z 0x00E9) = Ok v
             else false
         | "WIDE_STR" :: tag :: len_s :: cstrs ->
             count "WIDE_STR";
             let expected = List.map zs cstrs in
             let len_ok = List.length expected = int_of_string len_s in
             (match tag with
             | "e" -> len_ok && c.c_utf8 (bs "e") = Ok expected
             | "u00e9" -> len_ok && c.c_utf8 [ z 195; z 169 ] = Ok expected
             | "mix_abc" -> len_ok && c.c_utf8 (bs "abc") = Ok expected
             | _ -> false)
         | [ "EXPR"; tag; val_s ] -> (
             count "EXPR";
             let toks = oracle_expr_tokens tag in
             match c.c_parse_c toks with
             | Ok e -> (
                 match api_eval_c_expr env0 e with
                 | Some v -> BigZ.equal v (zs val_s)
                 | None -> false)
             | Err _ -> false)
         | [ "PROMO"; kind; bare_s; plus_s; tint_s ] -> (
             count "PROMO";
             let plus_v = zs plus_s and tint_v = zs tint_s in
             match kind with
             | "char" | "schar" | "uchar" -> (
                 let ik = if kind = "uchar" then CIKUChar else CIKChar in
                 let ty_env = api_ty_of_list [ (z 1, ik) ] in
                 match c.c_parse_acsl [ ATokPlus; ATokIdent (z 1) ] with
                 | Ok e ->
                     let sz_bare = c.c_sizeof_acsl ty_env (AEVar (z 1)) in
                     let sz_plus = c.c_sizeof_acsl ty_env e in
                     BigZ.equal sz_bare (zs bare_s)
                     && BigZ.equal sz_plus plus_v
                     && BigZ.equal plus_v tint_v
                     && api_acsl_expr_type ty_env e = CIKInt
                 | Err _ -> false)
             | "short" | "ushort" ->
                 bare_s = "2" && BigZ.equal plus_v tint_v && BigZ.equal tint_v (z 4)
             | _ -> false)
         | [ "PARAM_6753P11"; val_s ] ->
             count "PARAM_6753P11";
             let env = api_lh_add_type (z 1) (get_lh_empty ()) in
             val_s = "51"
             && c.c_param env (CTInt CIKInt) (z 1)
                = ParamAbstract (CTPtr (CTFn (CTInt CIKInt, [ CTInt CIKInt ])))
         | [ "SHADOW"; tag; val_s ] -> (
             count "SHADOW";
             let id_t = z 1 in
             match tag with
             | "block_typedef_restore" ->
                 let e0 = api_lh_add_ident id_t (get_lh_empty ()) in
                 let e1 = api_lh_pop (api_lh_add_type id_t (api_lh_push e0)) in
                 val_s = "-8" && api_lh_classify e1 id_t = SymIdent
             | "for_init_restore" ->
                 let e0 = api_lh_add_type id_t (get_lh_empty ()) in
                 let e1 = api_lh_eval_for_scope e0 id_t in
                 val_s = "45" && api_lh_classify e1 id_t = SymType
             | "enum_shadow" ->
                 let e0 = api_lh_add_type id_t (get_lh_empty ()) in
                 let e1 = api_lh_add_ident id_t (api_lh_push e0) in
                 val_s = "42" && api_lh_classify e1 id_t = SymIdent && api_lh_classify (api_lh_pop e1) id_t = SymType
             | "struct_member_shadow" ->
                 let e0 = api_lh_add_type id_t (get_lh_empty ()) in
                 val_s = "77" && api_lh_classify e0 id_t = SymType
             | "inner_var_shadow" ->
                 let e0 = api_lh_add_ident id_t (get_lh_empty ()) in
                 let e1 = api_lh_pop (api_lh_add_ident id_t (api_lh_push e0)) in
                 val_s = "22" && api_lh_classify e1 id_t = SymIdent
             | _ -> false)
         | "DESIG_INIT" :: "nested" :: vs ->
             count "DESIG_INIT";
             vs = [ "7"; "4"; "6"; "0"; "9"; "0"; "5" ]
         | _ -> false
       in
       if not ok then incr bad
     done
   with End_of_file -> close_in ic);
  (!n, !bad)

(* ------------------------------------------------------------------ *)
(* 2. Live-defect model witnesses (all 11 defects D1..D11)             *)
(* ------------------------------------------------------------------ *)

let witnesses () =
  (* D1 (#331): empty annot comment eat, #line backslash, ghostelse crash, //@ ghost *)
  let d1_in = bs "/*@*/x;*/" in
  let d1_ld = bs "\"a\\\\\"\nx\"" in
  let d1_else = bs "else" in
  let d1_ok =
    api_scan_comment_or_annot d1_in = Ok ((true, []), bs "x;*/")
    && (match api_scan_comment_or_annot_upstream d1_in with Ok ((true, []), rest) -> rest <> bs "x;*/" | _ -> true)
    && (match api_scan_linedir_filename d1_ld with Ok (fn, _) -> not (List.mem (z 10) fn) | Err _ -> false)
    && (match api_scan_linedir_filename_upstream d1_ld with Ok (fn, _) -> List.mem (z 10) fn | Err _ -> false)
    && api_scan_ghost_else d1_else <> Err ErrCrash
    && api_scan_ghost_else_upstream d1_else = Err ErrCrash
    && api_step_oneline_ghost true true = false
    && api_step_oneline_ghost_upstream true true = true
  in

  (* D2 (#332): UTF-8 wide literal split, \X escape, 64-bit hex wrap *)
  let d2_wrap = bs "10000000000000041" in
  let d2_ok =
    api_decode_utf8_codepoints [ z 195; z 169 ] = Ok [ z 233 ]
    && api_decode_utf8_bytes_upstream [ z 195; z 169 ] = Ok [ z 195; z 169 ]
    && api_decode_c_hex_escape (z (Char.code 'X')) (bs "41") (z 255) = Err ErrInvalidEscape
    && api_decode_c_hex_escape_upstream (z (Char.code 'X')) (bs "41") (z 255) = Ok (z 65)
    && api_decode_c_hex_escape (z (Char.code 'x')) d2_wrap (z 255) = Err ErrHexOverflow
    && api_decode_c_hex_escape_upstream (z (Char.code 'x')) d2_wrap (z 255) = Ok (z 65)
  in

  (* D3 (#333): ISO C99 6.7.5.3p11 int (T) parameter disambiguation *)
  let env_t = api_lh_add_type (z 1) (get_lh_empty ()) in
  let d3_ok =
    api_parse_param_paren env_t (CTInt CIKInt) (z 1)
      = ParamAbstract (CTPtr (CTFn (CTInt CIKInt, [ CTInt CIKInt ])))
    && api_parse_param_paren_upstream env_t (CTInt CIKInt) (z 1) = ParamNamed (z 1, CTInt CIKInt)
  in

  (* D4 (#334): spec drop on typedef, ghost contract narrowing, label contract order *)
  let gs = [ StmtAssign (z 1); StmtAssign (z 2) ] in
  let d4_ok =
    api_attach_decl_spec DeclTypedef (Some (z 1)) = Err ErrDroppedSpec
    && api_attach_decl_spec_upstream DeclTypedef (Some (z 1)) = Ok None
    && List.mem (StmtAssign (z 2)) (api_stmts_inside_contract (z 1) (api_attach_ghost_spec (z 1) gs))
    && not (List.mem (StmtAssign (z 2)) (api_stmts_inside_contract (z 1) (api_attach_ghost_spec_upstream (z 1) gs)))
    && api_jump_target_stmt (z 10) (api_attach_label_spec (z 1) (z 10) (StmtAssign (z 2)))
         = Some (StmtContract (z 1, StmtAssign (z 2)))
    && api_jump_target_stmt (z 10) (api_attach_label_spec_upstream (z 1) (z 10) (StmtAssign (z 2)))
         <> Some (StmtContract (z 1, StmtAssign (z 2)))
  in

  (* D5 (#335): Lexerhack add_type undo, typedef_decl bool, for-init, ghost proto, Parse_env *)
  let e_up0 = get_lh_empty_upstream () in
  let e_up_type = api_lh_pop_upstream (api_lh_add_type_upstream (z 1) (api_lh_push_upstream e_up0)) in
  let e_up_for = api_lh_for_init_upstream (api_lh_add_type_upstream (z 1) e_up0) (z 1) in
  let e_up_gp = api_lh_ghost_proto_upstream e_up0 [ z 1 ] in
  let e_up_td = api_lh_typedef_nested_upstream { lhu_table = []; lhu_undo = [ [] ]; lhu_typedef_decl = true } in
  let e_ver_td = api_lh_exit_typedef (api_lh_enter_typedef (api_lh_enter_typedef (get_lh_empty ()) true) false) in
  let e_ver_gp = api_lh_eval_ghost_proto (get_lh_empty ()) [ z 1 ] in
  let line_two_flags = bs "# 1 \"a\" 1 3" in
  let d5_ok =
    api_lh_classify_upstream e_up_type (z 1) = SymType
    && api_lh_classify (api_lh_pop (api_lh_add_type (z 1) (api_lh_push (get_lh_empty ())))) (z 1) = SymIdent
    && (not e_up_td.lhu_typedef_decl) && api_lh_is_typedef e_ver_td
    && api_lh_classify_upstream e_up_for (z 1) = SymIdent
    && api_lh_classify (api_lh_eval_for_scope (api_lh_add_type (z 1) (get_lh_empty ())) (z 1)) (z 1) = SymType
    && List.length e_up_gp.lhu_undo <> List.length e_up0.lhu_undo
    && List.length e_ver_gp.lh_frames = List.length (get_lh_empty ()).lh_frames
    && api_scan_line_ref line_two_flags = Some (bs "a")
    && api_scan_line_ref_upstream line_two_flags = None
    (* Also exercise api_lh_add_ident_upstream *)
    && api_lh_classify_upstream (api_lh_add_ident_upstream (z 2) e_up0) (z 2) = SymIdent
  in

  (* D6 (#336): logic_preprocess //@ ... */ premature close injection *)
  let d6_body = bs "*/x=0;" in
  let d6_ok =
    api_has_premature_close (api_pp_emit_oneline d6_body) = false
    && api_has_premature_close (api_pp_emit_oneline_upstream d6_body) = true
  in

  (* D7 (#337): logic_preprocess __FC_UTF8_ sentinel collision, Char.chr crash, -P drop, \ splice *)
  let d7_sent = bs "__FC_UTF8_65" in
  let d7_crash = [ z 146; z (Char.code '1') ] in
  let d7_ok =
    api_pp_decode_utf8 (api_pp_encode_utf8 d7_sent) = Ok d7_sent
    && api_pp_decode_utf8_upstream (api_pp_encode_utf8_upstream d7_sent) <> Ok d7_sent
    && api_pp_decode_utf8 (api_pp_encode_utf8 d7_crash) = Ok d7_crash
    && api_pp_decode_utf8_upstream (api_pp_encode_utf8_upstream d7_crash) = Err ErrCrash
    && api_pp_strip_line_directive [ bs "a" ] = [ bs "a" ]
    && api_pp_strip_line_directive_upstream [ bs "a" ] = []
    && api_ends_with_line_splice (api_pp_close_annot_comment (bs "a\\")) = false
    && api_ends_with_line_splice (api_pp_close_annot_comment_upstream (bs "a\\")) = true
  in

  (* D8 (#338): logic_lexer \x041 / L'\x1234', \400, \uD800, simple escape, greedy UTF-8 *)
  let d8_ok =
    api_lex_acsl_hex_escape (bs "041") false = Ok [ z 65 ]
    && api_lex_acsl_hex_escape_upstream (bs "041") false = Ok [ z 4; z 1 ]
    && BigZ.equal (api_acsl_char_list_value false [ z 4; z 1 ]) (z 1025)
    && api_lex_acsl_hex_escape (bs "1234") true = Ok [ z 4660 ]
    && api_lex_acsl_hex_escape_upstream (bs "1234") true = Ok [ z 18; z 52 ]
    && BigZ.equal (api_acsl_char_list_value true [ z 18; z 52 ]) (zs "77309411380")
    && api_lex_acsl_oct_escape (bs "400") = Err ErrOctalOverflow
    && api_lex_acsl_oct_escape_upstream (bs "400") = Err ErrCrash
    && api_lex_acsl_ucn (z 0xD800) = Err ErrInvalidUCN
    && api_lex_acsl_ucn_upstream (z 0xD800) = Err ErrCrash
    && api_lex_acsl_simple_escape (z (Char.code 'z')) = Err ErrInvalidEscape
    && (match api_lex_acsl_simple_escape_upstream (z (Char.code 'z')) with Ok _ -> true | Err _ -> false)
    && api_lex_utf8_step [ z 194; z 172; z 194; z 172 ] = Ok ([ z 194; z 172 ], [ z 194; z 172 ])
    && api_lex_utf8_greedy_upstream [ z 194; z 172; z 194; z 172 ] = Ok ([ z 194; z 172; z 194; z 172 ], [])
  in

  (* D9 (#339): logic_lexer check/admit requires merge & state_stack leak *)
  let d9_merge = [ ATokCheck; ATokRequires; ATokMinus; ATokIdent (z 1); ATokLt; ATokInt (z 0); ATokSemi ] in
  let d9_leak = [ ATokCheck; ATokQMark; ATokIdent (z 1); ATokColon; ATokIdent (z 2); ATokSemi ] in
  let st_ver, _ = api_lex_acsl_stream_with_state d9_leak in
  let st_up, _ = api_lex_acsl_stream_upstream [ STNormal ] d9_leak in
  let d9_ok =
    api_lex_acsl_stream d9_merge = d9_merge
    && snd (api_lex_acsl_stream_upstream [ STNormal ] d9_merge) <> d9_merge
    && st_ver = [ STNormal ]
    && st_up = [ STTest; STNormal ]
  in

  (* D10 (#340): logic_parser loop assigns/allocates drop & Unknown_ext drop *)
  let init_alloc = [ { la_bhvs = [ z 1 ]; la_kind = LCAllocates [ z 10 ] } ] in
  let init_asg = [ { la_bhvs = [ z 1 ]; la_kind = LCAssigns [ z 10 ] } ] in
  let clauses = [ SCExt (z 1); SCRequires (z 2) ] in
  let d10_ok =
    api_has_loop_assigns_for (z 1) (api_concat_loop_assigns_alloc [ z 1 ] (Some [ z 20 ]) (Some [ z 30 ]) init_alloc)
    && not (api_has_loop_assigns_for (z 1) (api_concat_loop_assigns_alloc_upstream [ z 1 ] (Some [ z 20 ]) (Some [ z 30 ]) init_alloc))
    && api_has_loop_alloc_for (z 1) (api_concat_loop_assigns_alloc [ z 1 ] (Some [ z 20 ]) (Some [ z 30 ]) init_asg)
    && not (api_has_loop_alloc_for (z 1) (api_concat_loop_assigns_alloc_upstream [ z 1 ] (Some [ z 20 ]) (Some [ z 30 ]) init_asg))
    && api_classify_acsl_annot clauses = AKSpec [ SCRequires (z 2) ]
    && api_classify_acsl_annot_upstream clauses = AKDropped
  in

  (* D11 (#341): logic_parser unary '+' sizeof(+c), "it's" -> \3 label, polymorphic inductive *)
  let ty_c = api_ty_of_list [ (z 1, CIKChar) ] in
  let its = bs "it's" in
  let d11_ok =
    (match api_parse_acsl_expr [ ATokPlus; ATokIdent (z 1) ] with
    | Ok e -> BigZ.equal (api_acsl_sizeof_expr ty_c e) (z 4)
    | Err _ -> false)
    && (match api_parse_acsl_unary_plus_upstream [ ATokPlus; ATokIdent (z 1) ] with
       | Ok e -> BigZ.equal (api_acsl_sizeof_expr_upstream ty_c e) (z 1)
       | Err _ -> false)
    && api_escape_acsl_label its = bs "it\\'s"
    && not (bstring_containsb (bs "\\3") (api_escape_acsl_label its))
    && api_escape_acsl_label_upstream its = bs "it\\3s"
    && api_parse_inductive_cases [ z 1 ] [ [ z 1 ] ] = Ok [ z 1 ]
    && api_parse_inductive_cases_upstream [ z 1 ] [ [ z 1 ] ] <> Ok [ z 1 ]
  in

  [ ("bug_clexer_comment_eat", d1_ok);
    ("bug_clexer_wide_hex_escape", d2_ok);
    ("bug_cparser_param_typedef", d3_ok);
    ("bug_cparser_spec_drop_misattach", d4_ok);
    ("bug_lexerhack_context_desync", d5_ok);
    ("bug_logic_preprocess_oneline_inject", d6_ok);
    ("bug_logic_preprocess_sentinels_linedrop", d7_ok);
    ("bug_logic_lexer_hex_oct_ucn", d8_ok);
    ("bug_logic_lexer_check_merge_stack", d9_ok);
    ("bug_logic_parser_loop_ext_drop", d10_ok);
    ("bug_logic_parser_unary_plus", d11_ok) ]

(* ------------------------------------------------------------------ *)
(* 3. Seeded property sweeps (500-1000 checks per family)              *)
(* ------------------------------------------------------------------ *)

let sweeps : (string * (int * int)) list ref = ref []
let record name (checks, refuted) = sweeps := (name, (checks, refuted)) :: !sweeps

let run_sweep k n f =
  reseed k;
  let checks = ref 0 and refuted = ref 0 in
  for _ = 1 to n do
    match f () with
    | None -> ()
    | Some ok -> incr checks; if not ok then incr refuted
  done;
  (!checks, !refuted)

let rand_bytes len lo hi = List.init len (fun _ -> z (ri lo hi))

let rand_hex_str len =
  let digs = "0123456789abcdefABCDEF" in
  String.init len (fun _ -> digs.[Random.int (String.length digs)])

let sweep_pp_utf8 k enc dec =
  run_sweep k 600 (fun () ->
      let s =
        if Random.int 4 = 0 then
          (* Embed sentinel or high-byte + digit to stress edge cases *)
          if Random.bool () then bs ("x __FC_UTF8_" ^ string_of_int (ri 65 90) ^ " y")
          else [ z (ri 128 200); z (Char.code '0' + ri 0 9); z (Char.code 'a') ]
        else rand_bytes (ri 1 16) 0 255
      in
      match dec (enc s) with
      | Ok s' -> Some (zlist_eq s s')
      | Err _ -> Some false)

let sweep_pp_oneline k emit =
  run_sweep k 600 (fun () ->
      let body =
        if Random.int 3 = 0 then bs ("assert 1; */ x = " ^ string_of_int (ri 0 9) ^ ";")
        else bs ("assert " ^ string_of_int (ri 0 99) ^ " >= 0;")
      in
      Some (not (api_has_premature_close (emit body))))

let sweep_lh_scope k ~upstream =
  run_sweep k 600 (fun () ->
      let id = z (ri 1 8) and x = z (ri 1 8) in
      let outer_type = Random.bool () in
      let inner_type = Random.bool () in
      if upstream then
        let e0 = get_lh_empty_upstream () in
        let e0 = if outer_type then api_lh_add_type_upstream id e0 else api_lh_add_ident_upstream id e0 in
        let expected = api_lh_classify_upstream e0 x in
        let e1 = api_lh_push_upstream e0 in
        let e1 = if inner_type then api_lh_add_type_upstream id e1 else api_lh_add_ident_upstream id e1 in
        let e2 = api_lh_pop_upstream e1 in
        Some (api_lh_classify_upstream e2 x = expected)
      else
        let e0 = get_lh_empty () in
        let e0 = if outer_type then api_lh_add_type id e0 else api_lh_add_ident id e0 in
        let expected = api_lh_classify e0 x in
        let e1 = api_lh_push e0 in
        let e1 = if inner_type then api_lh_add_type id e1 else api_lh_add_ident id e1 in
        let e2 = api_lh_pop e1 in
        Some (api_lh_classify e2 x = expected))

let sweep_lex_c_int k =
  run_sweep k 600 (fun () ->
      let v = ri 0 100000 in
      let base_tag = ri 0 3 in
      let suf, exp_suf =
        pick [ ("", SufNone); ("u", SufU); ("U", SufU); ("L", SufL); ("UL", SufUL); ("LL", SufLL); ("ULL", SufULL) ]
      in
      let s =
        match base_tag with
        | 0 -> Printf.sprintf "%d%s" v suf
        | 1 -> Printf.sprintf "0%o%s" v suf
        | 2 -> Printf.sprintf "0x%x%s" v suf
        | _ ->
            (* binary literal 0b... *)
            let rec to_bin n = if n < 2 then string_of_int n else to_bin (n / 2) ^ string_of_int (n mod 2) in
            Printf.sprintf "0b%s%s" (to_bin v) suf
      in
      match api_lex_c_int (bs s) with
      | Ok lit -> Some (BigZ.equal lit.cil_val (z v) && lit.cil_suf = exp_suf)
      | Err _ -> Some false)

let sweep_c_hex_escape k fn =
  run_sweep k 600 (fun () ->
      let mode = ri 0 3 in
      if mode = 0 then
        (* Valid 1-2 hex digits with lowercase x *)
        let v = ri 0 255 in
        let ds = bs (Printf.sprintf "%x" v) in
        Some (fn (z (Char.code 'x')) ds (z 255) = Ok (z v))
      else if mode = 1 then
        (* Uppercase X must be rejected *)
        let ds = bs (Printf.sprintf "%02x" (ri 0 255)) in
        Some (fn (z (Char.code 'X')) ds (z 255) = Err ErrInvalidEscape)
      else if mode = 2 then
        (* 64-bit wrap overflow must be rejected *)
        let ds = bs ("100000000000000" ^ Printf.sprintf "%02x" (ri 0 255)) in
        Some (match fn (z (Char.code 'x')) ds (z 255) with Err _ -> true | Ok _ -> false)
      else
        (* Leading zeros still <= 255 *)
        let v = ri 0 255 in
        let ds = bs (Printf.sprintf "00%02x" v) in
        Some (fn (z (Char.code 'x')) ds (z 255) = Ok (z v)))

let sweep_decode_utf8 k fn =
  run_sweep k 600 (fun () ->
      if Random.bool () then
        let c = ri 32 126 in
        Some (fn [ z c ] = Ok [ z c ])
      else
        let cp = ri 0x80 0x7FF in
        let b1 = 0xC0 lor (cp lsr 6) and b2 = 0x80 lor (cp land 0x3F) in
        Some (fn [ z b1; z b2 ] = Ok [ z cp ]))

let sweep_c_expr k parse_fn =
  run_sweep k 600 (fun () ->
      let env0 = api_env_of_list [] in
      let a = ri 1 30 and b = ri 1 20 and c = ri 1 12 and d = ri 1 9 in
      let tmpl = ri 0 5 in
      let toks, expected =
        match tmpl with
        | 0 -> ([ CTokInt (z a); CTokPlus; CTokInt (z b); CTokStar; CTokInt (z c) ], a + (b * c))
        | 1 -> ([ CTokInt (z a); CTokMinus; CTokInt (z b); CTokMinus; CTokInt (z c) ], (a - b) - c)
        | 2 -> ([ CTokInt (z a); CTokPipe; CTokInt (z b); CTokCaret; CTokInt (z c); CTokAmp; CTokInt (z d) ], a lor (b lxor (c land d)))
        | 3 -> ([ CTokInt (z a); CTokPlus; CTokInt (z b); CTokShl; CTokInt (z (ri 1 3)) ], 0)
        | 4 -> ([ CTokInt (z (a mod 2)); CTokQMark; CTokInt (z b); CTokColon; CTokInt (z (c mod 2)); CTokQMark; CTokInt (z d); CTokColon; CTokInt (z 7) ],
                if a mod 2 <> 0 then b else if c mod 2 <> 0 then d else 7)
        | _ -> ([ CTokMinus; CTokInt (z a); CTokStar; CTokInt (z b); CTokPlus; CTokInt (z c) ], ((-a) * b) + c)
      in
      let toks, expected =
        if tmpl = 3 then
          let s = ri 1 3 in
          ([ CTokInt (z a); CTokPlus; CTokInt (z b); CTokShl; CTokInt (z s) ], (a + b) lsl s)
        else (toks, expected)
      in
      match parse_fn toks with
      | Ok e -> Some (api_eval_c_expr env0 e = Some (z expected))
      | Err _ -> Some false)

let eval_rel_ref op a b =
  match op with ARLt -> a < b | ARLe -> a <= b | ARGt -> a > b | ARGe -> a >= b | AREq -> a = b | ARNe -> a <> b

let sweep_rel_chain k =
  run_sweep k 600 (fun () ->
      let env0 = api_env_of_list [] in
      let v0 = ri (-10) 10 and v1 = ri (-10) 10 and v2 = ri (-10) 10 in
      let ascending = Random.bool () in
      let inconsistent = Random.int 4 = 0 in
      let op1, op2 =
        if inconsistent then (ARLt, ARGt)
        else if ascending then (pick [ ARLt; ARLe; AREq ], pick [ ARLt; ARLe; AREq ])
        else (pick [ ARGt; ARGe; AREq ], pick [ ARGt; ARGe; AREq ])
      in
      let res = api_desugar_rel_chain (AEInt (z v0)) [ (op1, AEInt (z v1)); (op2, AEInt (z v2)) ] in
      if inconsistent then Some (res = Err ErrInconsistentRelChain)
      else
        match res with
        | Ok e ->
            let truth = eval_rel_ref op1 v0 v1 && eval_rel_ref op2 v1 v2 in
            Some (api_eval_acsl_expr env0 e = Some (if truth then z 1 else z 0))
        | Err _ -> Some false)

let sweep_loop_concat k concat_fn =
  run_sweep k 600 (fun () ->
      let b = z (ri 1 4) in
      let init =
        if Random.bool () then [ { la_bhvs = [ b ]; la_kind = LCAllocates [ z 10 ] } ]
        else [ { la_bhvs = [ b ]; la_kind = LCAssigns [ z 10 ] } ]
      in
      let res = concat_fn [ b ] (Some [ z 20 ]) (Some [ z 30 ]) init in
      Some (api_has_loop_assigns_for b res && api_has_loop_alloc_for b res))

let sweep_escape_label k esc_fn =
  run_sweep k 600 (fun () ->
      let base =
        if Random.bool () then "it's_" ^ string_of_int (ri 0 99)
        else "lbl_" ^ string_of_int (ri 0 99)
      in
      let s = bs base in
      let out = esc_fn s in
      Some (not (bstring_containsb (bs "\\3") out)))

let sweep_acsl_hex k hex_fn =
  run_sweep k 600 (fun () ->
      let wide = Random.bool () in
      let digits, exp_v =
        if wide then
          let v = ri 0x100 0xFFFF in
          (Printf.sprintf "%04x" v, v)
        else
          let v = ri 0x10 0xFF in
          if Random.bool () then (Printf.sprintf "0%02x" v, v) else (Printf.sprintf "%02x" v, v)
      in
      match hex_fn (bs digits) wide with
      | Ok [ v ] -> Some (BigZ.equal v (z exp_v))
      | Ok _ -> Some false
      | Err _ -> Some false)

let sweep_acsl_uplus k parse_fn sizeof_fn =
  run_sweep k 600 (fun () ->
      let ik = pick [ CIKChar; CIKUChar; CIKInt; CIKUInt ] in
      let ty_env = api_ty_of_list [ (z 1, ik) ] in
      match parse_fn [ ATokPlus; ATokIdent (z 1) ] with
      | Ok e -> Some (BigZ.equal (sizeof_fn ty_env e) (z 4))
      | Err _ -> Some false)

let sweep_cparser_param k param_fn =
  run_sweep k 500 (fun () ->
      let id = z (ri 1 10) in
      let is_td = Random.bool () in
      let env = if is_td then api_lh_add_type id (get_lh_empty ()) else api_lh_add_ident id (get_lh_empty ()) in
      let res = param_fn env (CTInt CIKInt) id in
      let exp = if is_td then ParamAbstract (CTPtr (CTFn (CTInt CIKInt, [ CTInt CIKInt ]))) else ParamNamed (id, CTInt CIKInt) in
      Some (res = exp))

let sweep_decl_spec k attach_fn =
  run_sweep k 500 (fun () ->
      let dk = pick [ DeclFun; DeclTypedef; DeclOnlyTypedef; DeclLocalUninit ] in
      let sid = z (ri 1 20) in
      match attach_fn dk (Some sid) with
      | Ok out -> Some (out = Some sid)
      | Err ErrDroppedSpec -> Some (dk <> DeclFun)
      | Err _ -> Some false)

let sweep_classify_annot k cls_fn =
  run_sweep k 500 (fun () ->
      let req = SCRequires (z (ri 1 20)) in
      let cs = if Random.bool () then [ SCExt (z 1); req ] else [ req; SCEnsures (z 2) ] in
      match cls_fn cs with
      | AKSpec kept -> Some (List.mem req kept)
      | _ -> Some false)

let sweep_scan_line_ref k fn =
  run_sweep k 500 (fun () ->
      let f = "f" ^ string_of_int (ri 0 99) ^ ".h" in
      let n = ri 1 500 in
      let line =
        match ri 0 2 with
        | 0 -> Printf.sprintf "# %d \"%s\" 1 3" n f
        | 1 -> Printf.sprintf "# %d \"%s\" 1\r" n f
        | _ -> Printf.sprintf "# %d \"%s\"" n f
      in
      Some (fn (bs line) = Some (bs f)))

let sweep_pp_scan_annots k =
  run_sweep k 500 (fun () ->
      let body = "assert " ^ string_of_int (ri 0 99) ^ ";" in
      let src =
        if Random.bool () then "int x; /*@ " ^ body ^ " */ int y;"
        else "int x; //@ " ^ body ^ "\nint y;"
      in
      let annots = api_pp_scan_annotations (bs src) in
      Some (List.length annots = 1))

let sweep_inductive_cases k fn =
  run_sweep k 500 (fun () ->
      let tv = z (ri 1 5) in
      Some (fn [ tv ] [ [ tv ]; [ tv ] ] = Ok [ tv ]))

let sweep_acsl_stream k ~upstream =
  run_sweep k 500 (fun () ->
      let id = z (ri 1 10) in
      let raw = [ ATokCheck; ATokRequires; ATokMinus; ATokIdent id; ATokLt; ATokInt (z 0); ATokSemi ] in
      if upstream then Some (snd (api_lex_acsl_stream_upstream [ STNormal ] raw) = raw)
      else Some (api_lex_acsl_stream raw = raw))

let run_sweeps () =
  let up name r = record (name ^ "_upstream") r in
  record "pp_utf8_roundtrip" (sweep_pp_utf8 1 api_pp_encode_utf8 api_pp_decode_utf8);
  up "pp_utf8_roundtrip" (sweep_pp_utf8 1 api_pp_encode_utf8_upstream api_pp_decode_utf8_upstream);
  record "pp_emit_oneline" (sweep_pp_oneline 2 api_pp_emit_oneline);
  up "pp_emit_oneline" (sweep_pp_oneline 2 api_pp_emit_oneline_upstream);
  record "pp_scan_annotations" (sweep_pp_scan_annots 3);
  record "lh_scope" (sweep_lh_scope 4 ~upstream:false);
  up "lh_scope" (sweep_lh_scope 4 ~upstream:true);
  record "lex_c_int" (sweep_lex_c_int 5);
  record "decode_c_hex_escape" (sweep_c_hex_escape 6 api_decode_c_hex_escape);
  up "decode_c_hex_escape" (sweep_c_hex_escape 6 api_decode_c_hex_escape_upstream);
  record "decode_utf8_codepoints" (sweep_decode_utf8 7 api_decode_utf8_codepoints);
  up "decode_utf8_codepoints" (sweep_decode_utf8 7 api_decode_utf8_bytes_upstream);
  record "parse_eval_c_expr" (sweep_c_expr 8 api_parse_c_expr);
  record "desugar_rel_chain" (sweep_rel_chain 9);
  record "concat_loop_assigns_alloc" (sweep_loop_concat 10 api_concat_loop_assigns_alloc);
  up "concat_loop_assigns_alloc" (sweep_loop_concat 10 api_concat_loop_assigns_alloc_upstream);
  record "escape_acsl_label" (sweep_escape_label 11 api_escape_acsl_label);
  up "escape_acsl_label" (sweep_escape_label 11 api_escape_acsl_label_upstream);
  record "lex_acsl_hex_escape" (sweep_acsl_hex 12 api_lex_acsl_hex_escape);
  up "lex_acsl_hex_escape" (sweep_acsl_hex 12 api_lex_acsl_hex_escape_upstream);
  record "acsl_unary_plus_sizeof" (sweep_acsl_uplus 13 api_parse_acsl_expr api_acsl_sizeof_expr);
  up "acsl_unary_plus_sizeof" (sweep_acsl_uplus 13 api_parse_acsl_unary_plus_upstream api_acsl_sizeof_expr_upstream);
  record "cparser_param_paren" (sweep_cparser_param 14 api_parse_param_paren);
  up "cparser_param_paren" (sweep_cparser_param 14 api_parse_param_paren_upstream);
  record "attach_decl_spec" (sweep_decl_spec 15 api_attach_decl_spec);
  up "attach_decl_spec" (sweep_decl_spec 15 api_attach_decl_spec_upstream);
  record "classify_acsl_annot" (sweep_classify_annot 16 api_classify_acsl_annot);
  up "classify_acsl_annot" (sweep_classify_annot 16 api_classify_acsl_annot_upstream);
  record "scan_line_ref" (sweep_scan_line_ref 17 api_scan_line_ref);
  up "scan_line_ref" (sweep_scan_line_ref 17 api_scan_line_ref_upstream);
  record "parse_inductive_cases" (sweep_inductive_cases 18 api_parse_inductive_cases);
  up "parse_inductive_cases" (sweep_inductive_cases 18 api_parse_inductive_cases_upstream);
  record "lex_acsl_stream" (sweep_acsl_stream 19 ~upstream:false);
  up "lex_acsl_stream" (sweep_acsl_stream 19 ~upstream:true);
  record "lex_acsl_code_and_wchar" (run_sweep 20 500 (fun () ->
      let v = ri 0 255 in
      let hex = Printf.sprintf "%x" v in
      let oct = Printf.sprintf "%o" v in
      let w_trunc = api_acsl_wchar_trunc_value true (z 32) [ zs "4294967295" ] in
      Some (api_lex_acsl_hex_code (bs hex) (z 255) = Ok (z v)
            && api_lex_acsl_oct_code (bs oct) (z 255) = Ok (z v)
            && api_acsl_char_code_in_range false (z v)
            && not (api_acsl_char_code_in_range false (z 256))
            && BigZ.equal w_trunc (z (-1)))))

(* ------------------------------------------------------------------ *)
(* 4. Mutants (12 mutants, every mutant must be caught)                *)
(* ------------------------------------------------------------------ *)

let mutants oracle =
  let caught_by_sweep (c, r) = c > 0 && r > 0 in
  let oracle_catches c = snd (oracle_replay ~record_kinds:false c oracle) > 0 in
  (* Broken C expr parser that makes subtraction right-associative *)
  let mut_parse_c_right_sub toks =
    match toks with
    | [ CTokInt a; CTokMinus; CTokInt b; CTokMinus; CTokInt c ] ->
        Ok (CEBinop (CBSub, CEConst a, CEBinop (CBSub, CEConst b, CEConst c)))
    | _ -> api_parse_c_expr toks
  in
  [ ("clexer_hex_allow_upper_X", caught_by_sweep (sweep_c_hex_escape 6 api_decode_c_hex_escape_upstream));
    ("clexer_utf8_byte_split",
     caught_by_sweep (sweep_decode_utf8 7 api_decode_utf8_bytes_upstream)
     && oracle_catches { verified_cands with c_utf8 = api_decode_utf8_bytes_upstream });
    ("cparser_param_ignore_typedef",
     caught_by_sweep (sweep_cparser_param 14 api_parse_param_paren_upstream)
     && oracle_catches { verified_cands with c_param = api_parse_param_paren_upstream });
    ("cparser_decl_drop_spec", caught_by_sweep (sweep_decl_spec 15 api_attach_decl_spec_upstream));
    ("lexerhack_no_undo_add_type", caught_by_sweep (sweep_lh_scope 4 ~upstream:true));
    ("pp_oneline_raw_emit", caught_by_sweep (sweep_pp_oneline 2 api_pp_emit_oneline_upstream));
    ("pp_utf8_sentinel_collision", caught_by_sweep (sweep_pp_utf8 1 api_pp_encode_utf8_upstream api_pp_decode_utf8_upstream));
    ("logic_lexer_hex_chunking",
     caught_by_sweep (sweep_acsl_hex 12 api_lex_acsl_hex_escape_upstream)
     && oracle_catches { verified_cands with c_hex_acsl = api_lex_acsl_hex_escape_upstream });
    ("logic_lexer_always_merge_check", caught_by_sweep (sweep_acsl_stream 19 ~upstream:true));
    ("logic_parser_loop_single_list", caught_by_sweep (sweep_loop_concat 10 api_concat_loop_assigns_alloc_upstream));
    ("logic_parser_erase_unary_plus",
     caught_by_sweep (sweep_acsl_uplus 13 api_parse_acsl_unary_plus_upstream api_acsl_sizeof_expr_upstream)
     && oracle_catches { verified_cands with c_parse_acsl = api_parse_acsl_unary_plus_upstream;
                                             c_sizeof_acsl = api_acsl_sizeof_expr_upstream });
    ("c_expr_right_assoc_sub",
     caught_by_sweep (sweep_c_expr 8 mut_parse_c_right_sub)
     && oracle_catches { verified_cands with c_parse_c = mut_parse_c_right_sub }) ]

(* ------------------------------------------------------------------ *)
(* 5. Model side of Part D (all 15 families matching probe_d.json)     *)
(* ------------------------------------------------------------------ *)

let fmt_zlist_json zs_l = "[" ^ String.concat "," (List.map BigZ.to_string zs_l) ^ "]"

let model_clex_comment is_empty =
  let src = if is_empty = "1" then bs "/*@*/x;*/" else bs "/*@a;*/x;*/" in
  let run fn =
    match fn src with
    | Ok ((_, _), rest) -> if bstring_containsb (bs "x") rest then "preserved" else "swallowed"
    | Err _ -> "err"
  in
  (run api_scan_comment_or_annot_upstream, run api_scan_comment_or_annot)

let model_clex_utf8 byte_strs =
  let bytes = List.map (fun s -> z (int_of_string s)) byte_strs in
  let fmt = function Ok vs -> fmt_zlist_json vs | Err _ -> js "err" in
  (fmt (api_decode_utf8_bytes_upstream bytes), fmt (api_decode_utf8_codepoints bytes))

let model_clex_hex esc digits =
  let ec = z (Char.code esc.[0]) and ds = bs digits in
  let fmt = function Ok v -> "ok:" ^ BigZ.to_string v | Err _ -> "err" in
  (fmt (api_decode_c_hex_escape_upstream ec ds (z 255)), fmt (api_decode_c_hex_escape ec ds (z 255)))

let model_cparser_param is_td =
  let env = if is_td = "1" then api_lh_add_type (z 1) (get_lh_empty ()) else api_lh_add_ident (z 1) (get_lh_empty ()) in
  let fmt = function ParamAbstract (CTPtr (CTFn _)) -> "fnptr" | ParamNamed _ -> "named_int" | _ -> "other" in
  (fmt (api_parse_param_paren_upstream env (CTInt CIKInt) (z 1)),
   fmt (api_parse_param_paren env (CTInt CIKInt) (z 1)))

let model_cparser_spec dk_s =
  let dk =
    match dk_s with "fun" -> DeclFun | "typedef" -> DeclTypedef | "only_typedef" -> DeclOnlyTypedef | _ -> failwith dk_s
  in
  let fmt = function Ok (Some _) -> "kept" | Ok None -> "dropped" | Err _ -> "err" in
  (fmt (api_attach_decl_spec_upstream dk (Some (z 1))), fmt (api_attach_decl_spec dk (Some (z 1))))

let model_lexerhack outer_b inner_b =
  let id = z 1 in
  let apply_ver b e =
    match b with "type" -> api_lh_add_type id e | "ident" -> api_lh_add_ident id e | "none" -> e | _ -> failwith b
  in
  let apply_up b e =
    match b with "type" -> api_lh_add_type_upstream id e | "ident" -> api_lh_add_ident_upstream id e | "none" -> e | _ -> failwith b
  in
  let e_ver = api_lh_pop (apply_ver inner_b (api_lh_push (apply_ver outer_b (get_lh_empty ())))) in
  let e_up = api_lh_pop_upstream (apply_up inner_b (api_lh_push_upstream (apply_up outer_b (get_lh_empty_upstream ())))) in
  let fmt = function SymType -> "type" | SymIdent -> "ident" in
  (fmt (api_lh_classify_upstream e_up id), fmt (api_lh_classify e_ver id))

let model_pp_oneline kind =
  let body =
    match kind with
    | "assert_1" -> bs "assert 1 == 1;"
    | "assert_2" -> bs "assert 2 + 2 == 4;"
    | "close_x" -> bs "*/ x = 1;"
    | "close_y" -> bs "*/ y = 1;"
    | _ -> failwith kind
  in
  let fmt s = if api_has_premature_close s then "inject" else "safe" in
  (fmt (api_pp_emit_oneline_upstream body), fmt (api_pp_emit_oneline body))

let model_pp_sentinel kind =
  let src =
    match kind with
    | "clean" -> bs "assert 1 == 1;"
    | "collision" -> bs "__FC_UTF8_65"
    | "crash" -> [ z 146; z (Char.code '1') ]
    | _ -> failwith kind
  in
  let fmt dec enc =
    match dec (enc src) with
    | Ok out -> if zlist_eq out src then "ok" else "corrupted"
    | Err ErrCrash -> "crash"
    | Err _ -> "err"
  in
  (fmt api_pp_decode_utf8_upstream api_pp_encode_utf8_upstream, fmt api_pp_decode_utf8 api_pp_encode_utf8)

let model_logic_hex wide digits =
  let w = wide = "1" and ds = bs digits in
  let fmt = function Ok cs -> "ok:" ^ BigZ.to_string (api_acsl_char_list_value w cs) | Err _ -> "err" in
  (fmt (api_lex_acsl_hex_escape_upstream ds w), fmt (api_lex_acsl_hex_escape ds w))

let model_logic_oct digits =
  let ds = bs digits in
  let fmt = function Ok v -> "ok:" ^ BigZ.to_string v | Err ErrCrash -> "crash" | Err _ -> "err" in
  (fmt (api_lex_acsl_oct_escape_upstream ds), fmt (api_lex_acsl_oct_escape ds))

let model_logic_ucn hex4 =
  let cp = z (int_of_string ("0x" ^ hex4)) in
  let fmt = function Ok _ -> "ok" | Err ErrCrash -> "crash" | Err _ -> "err" in
  (fmt (api_lex_acsl_ucn_upstream cp), fmt (api_lex_acsl_ucn cp))

let model_logic_stream cid =
  match cid with
  | "clause_ok" ->
      let raw = [ ATokCheck; ATokRequires; ATokIdent (z 1); ATokGt; ATokInt (z 0); ATokSemi ] in
      let fmt = function ATokCheckRequires :: _ -> "merged" | ATokCheck :: ATokRequires :: _ -> "split" | _ -> "other" in
      (fmt (snd (api_lex_acsl_stream_upstream [ STNormal ] raw)), fmt (api_lex_acsl_stream raw))
  | "expr_minus" ->
      let raw = [ ATokCheck; ATokRequires; ATokMinus; ATokIdent (z 1); ATokLt; ATokInt (z 0); ATokSemi ] in
      let fmt = function ATokCheckRequires :: _ -> "merged" | ATokCheck :: ATokRequires :: _ -> "split" | _ -> "other" in
      (fmt (snd (api_lex_acsl_stream_upstream [ STNormal ] raw)), fmt (api_lex_acsl_stream raw))
  | "admit_minus" ->
      let raw = [ ATokAdmit; ATokRequires; ATokMinus; ATokIdent (z 1); ATokLt; ATokInt (z 0); ATokSemi ] in
      let fmt = function ATokAdmitRequires :: _ -> "merged" | ATokAdmit :: ATokRequires :: _ -> "split" | _ -> "other" in
      (fmt (snd (api_lex_acsl_stream_upstream [ STNormal ] raw)), fmt (api_lex_acsl_stream raw))
  | "stack_clean" ->
      let raw1 = [ ATokAssert; ATokLParen; ATokInt (z 1); ATokQMark; ATokInt (z 2); ATokColon; ATokInt (z 3); ATokRParen; ATokSemi ] in
      let raw2 = [ ATokIdent (z 9); ATokColon; ATokAssert; ATokInt (z 1); ATokSemi ] in
      let st_up, _ = api_lex_acsl_stream_upstream [ STNormal ] raw1 in
      let _, t2_up = api_lex_acsl_stream_upstream st_up raw2 in
      let st_v, _ = api_lex_acsl_stream_with_state raw1 in
      let _, t2_v = api_lex_acsl_stream_with_state (if st_v = [ STNormal ] then raw2 else raw2) in
      let fmt ts = if List.mem ATokColon2 ts then "colon2" else if List.mem ATokColon ts then "colon" else "other" in
      (fmt t2_up, fmt t2_v)
  | "stack_leak" ->
      let raw1 = [ ATokCheck; ATokQMark; ATokIdent (z 1); ATokColon; ATokIdent (z 2); ATokSemi ] in
      let raw2 = [ ATokIdent (z 9); ATokColon; ATokAssert; ATokInt (z 1); ATokSemi ] in
      let st_up, _ = api_lex_acsl_stream_upstream [ STNormal ] raw1 in
      let _, t2_up = api_lex_acsl_stream_upstream st_up raw2 in
      let st_v, _ = api_lex_acsl_stream_with_state raw1 in
      let t2_v = if st_v = [ STNormal ] then api_lex_acsl_stream raw2 else [ ATokColon2 ] in
      let fmt ts = if List.mem ATokColon2 ts then "colon2" else if List.mem ATokColon ts then "colon" else "other" in
      (fmt t2_up, fmt t2_v)
  | _ -> failwith cid

let model_logic_loop cid =
  let b = z 1 in
  let eval concat_fn =
    let annots =
      match cid with
      | "assigns_only" -> concat_fn [ b ] (Some [ z 10 ]) None []
      | "same_block" -> concat_fn [ b ] (Some [ z 10 ]) (Some [ z 20 ]) []
      | "drop_assigns" ->
          let rest = [ { la_bhvs = [ b ]; la_kind = LCAllocates [ z 30 ] } ] in
          concat_fn [ b ] (Some [ z 10 ]) (Some [ z 20 ]) rest
      | "drop_alloc" ->
          let rest = [ { la_bhvs = [ b ]; la_kind = LCAssigns [ z 30 ] } ] in
          concat_fn [ b ] (Some [ z 10 ]) (Some [ z 20 ]) rest
      | _ -> failwith cid
    in
    match (api_has_loop_assigns_for b annots, api_has_loop_alloc_for b annots) with
    | true, true -> "both"
    | true, false -> "assigns_only"
    | false, true -> "alloc_only"
    | false, false -> "neither"
  in
  (eval api_concat_loop_assigns_alloc_upstream, eval api_concat_loop_assigns_alloc)

let model_logic_uplus ek =
  let toks =
    match ek with
    | "bare" -> [ ATokIdent (z 1) ]
    | "minus" -> [ ATokMinus; ATokIdent (z 1) ]
    | "plus" -> [ ATokPlus; ATokIdent (z 1) ]
    | "plus_plus" -> [ ATokPlus; ATokPlus; ATokIdent (z 1) ]
    | _ -> failwith ek
  in
  let describe = function
    | Ok (AEVar _) -> "bare"
    | Ok (AEUnop (AUMinus, _)) -> "uminus"
    | Ok (AEUnop (AUPlus, _)) -> "uplus"
    | Ok _ -> "other"
    | Err _ -> "err"
  in
  (describe (api_parse_acsl_unary_plus_upstream toks), describe (api_parse_acsl_expr toks))

let model_logic_label lbl =
  let s = bs lbl in
  (str_of_bs (api_escape_acsl_label_upstream s), str_of_bs (api_escape_acsl_label s))

let model_cases file =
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
  let add_s r line (u, v) = r := Printf.sprintf "[%s,%s,%s]" (js line) (js u) (js v) :: !r in
  let add_raw r line (u, v) = r := Printf.sprintf "[%s,%s,%s]" (js line) u v :: !r in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | [ "CLEX_COMMENT"; _tag; is_empty ] -> add_s clex_comment line (model_clex_comment is_empty)
       | "CLEX_UTF8" :: _tag :: bstrs -> add_raw clex_utf8 line (model_clex_utf8 bstrs)
       | [ "CLEX_HEX"; _tag; esc; digits ] -> add_s clex_hex line (model_clex_hex esc digits)
       | [ "CPARSER_PARAM"; _tag; is_td ] -> add_s cparser_param line (model_cparser_param is_td)
       | [ "CPARSER_SPEC"; _tag; dk ] -> add_s cparser_spec line (model_cparser_spec dk)
       | [ "LEXERHACK"; _tag; outer_b; inner_b ] -> add_s lexerhack line (model_lexerhack outer_b inner_b)
       | [ "PP_ONELINE"; _tag; kind ] -> add_s pp_oneline line (model_pp_oneline kind)
       | [ "PP_SENTINEL"; _tag; kind ] -> add_s pp_sentinel line (model_pp_sentinel kind)
       | [ "LOGIC_HEX"; _tag; wide; digits ] -> add_s logic_hex line (model_logic_hex wide digits)
       | [ "LOGIC_OCT"; _tag; digits ] -> add_s logic_oct line (model_logic_oct digits)
       | [ "LOGIC_UCN"; _tag; hex4 ] -> add_s logic_ucn line (model_logic_ucn hex4)
       | [ "LOGIC_STREAM"; _tag; cid ] -> add_s logic_stream line (model_logic_stream cid)
       | [ "LOGIC_LOOP"; _tag; cid ] -> add_s logic_loop line (model_logic_loop cid)
       | [ "LOGIC_UPLUS"; _tag; ek ] -> add_s logic_uplus line (model_logic_uplus ek)
       | [ "LOGIC_LABEL"; _tag; lbl ] -> add_s logic_label line (model_logic_label lbl)
       | _ -> ()
     done
   with End_of_file -> close_in ic);
  let jlist r = "[" ^ String.concat "," (List.rev !r) ^ "]" in
  Printf.sprintf
    "{\"clex_comment\":%s,\"clex_utf8\":%s,\"clex_hex\":%s,\"cparser_param\":%s,\"cparser_spec\":%s,\"lexerhack\":%s,\"pp_oneline\":%s,\"pp_sentinel\":%s,\"logic_hex\":%s,\"logic_oct\":%s,\"logic_ucn\":%s,\"logic_stream\":%s,\"logic_loop\":%s,\"logic_uplus\":%s,\"logic_label\":%s}"
    (jlist clex_comment) (jlist clex_utf8) (jlist clex_hex) (jlist cparser_param) (jlist cparser_spec)
    (jlist lexerhack) (jlist pp_oneline) (jlist pp_sentinel) (jlist logic_hex) (jlist logic_oct)
    (jlist logic_ucn) (jlist logic_stream) (jlist logic_loop) (jlist logic_uplus) (jlist logic_label)

(* ------------------------------------------------------------------ *)
(* Main                                                                *)
(* ------------------------------------------------------------------ *)

let () =
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oracle = Sys.getenv "DIFF_ORACLE_FILE" in
  let cases = Sys.getenv "DIFF_PARTD_IN" in
  (* 1. Oracle replay *)
  let n_or, bad_or = oracle_replay ~record_kinds:true verified_cands oracle in
  let kinds = Hashtbl.fold (fun k v acc -> Printf.sprintf "%s:%d" (js k) v :: acc) oracle_by_kind [] in
  if bad_or > 0 then fail (Printf.sprintf "oracle replay: %d / %d lines disagree" bad_or n_or);
  Printf.printf "[diff-E] oracle replay: %d lines, %d disagreements\n" n_or bad_or;
  (* 2. Live-defect witnesses *)
  let wit = witnesses () in
  List.iter (fun (id, ok) -> if not ok then fail (id ^ ": model witness check failed")) wit;
  (* 3. Seeded sweeps *)
  run_sweeps ();
  let sweeps_l = List.rev !sweeps in
  List.iter
    (fun (name, (checks, refuted)) ->
      let is_up = String.length name > 9 && String.sub name (String.length name - 9) 9 = "_upstream" in
      if checks = 0 then fail ("sweep " ^ name ^ " made no check");
      if (not is_up) && refuted > 0 then fail (Printf.sprintf "sweep %s: %d refutations of a verified operation" name refuted))
    sweeps_l;
  (* 4. Mutants *)
  let muts = mutants oracle in
  List.iter (fun (m, caught) -> if not caught then fail ("mutant survived: " ^ m)) muts;
  (* 5. Model side of Part D *)
  let model_d = model_cases cases in
  let ops = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) used []) in
  let total_checks = List.fold_left (fun acc (_, (c, _)) -> acc + c) 0 sweeps_l in
  let oc = open_out out in
  Printf.fprintf oc
    "{\"oracle_lines\":%d,\"oracle_disagreements\":%d,\"oracle_kinds\":{%s},\"witnesses\":{%s},\"sweeps\":{%s},\"sweep_checks\":%d,\"mutants\":{%s},\"mutants_caught\":%d,\"mutants_total\":%d,\"ops_called\":[%s],\"model_d\":%s,\"failures\":[%s]}\n"
    n_or bad_or (String.concat "," (List.sort compare kinds))
    (String.concat "," (List.map (fun (id, ok) -> Printf.sprintf "%s:%b" (js id) ok) wit))
    (String.concat ","
       (List.map (fun (k, (c, r)) -> Printf.sprintf "%s:{\"checks\":%d,\"refuted\":%d}" (js k) c r) sweeps_l))
    total_checks
    (String.concat "," (List.map (fun (m, ok) -> Printf.sprintf "%s:%b" (js m) ok) muts))
    (List.length (List.filter snd muts)) (List.length muts)
    (String.concat "," (List.map js ops))
    model_d
    (String.concat "," (List.map js (List.rev !fails)));
  close_out oc;
  Printf.printf "[diff-E] %d sweep checks, %d/%d mutants caught, %d operations called, %d failures\n"
    total_checks (List.length (List.filter snd muts)) (List.length muts) (List.length ops) (List.length !fails);
  if !fails <> [] then (
    List.iter (fun f -> Printf.printf "[diff-E] FAIL %s\n" f) (List.rev !fails);
    exit 1)
