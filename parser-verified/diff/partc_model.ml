(* Part C model side: evaluates every seeded Parser_core assertion in
   partc_corpus.txt using the extracted Parser_core_rocq operations.
   Produces four verdicts per program:
     ver       verified operations everywhere
     up_all    api_lex_acsl_hex_escape_upstream + api_parse_acsl_unary_plus_upstream
     up_hex    only api_lex_acsl_hex_escape_upstream       (D8, issue #338)
     up_uplus  only api_parse_acsl_unary_plus_upstream     (D11, issue #341)
   Prints one JSON line per program. *)

module BigZ = Z
open Parser_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string

let bstring_of_string s =
  List.init (String.length s) (fun i -> z (Char.code s.[i]))

let ikind_of = function
  | "char" -> CIKChar
  | "uchar" -> CIKUChar
  | "int" -> CIKInt
  | "uint" -> CIKUInt
  | "long" -> CIKLong
  | "ulong" -> CIKULong
  | s -> failwith ("ikind_of: " ^ s)

let acsl_rel_of = function
  | "lt" -> ARLt
  | "le" -> ARLe
  | "gt" -> ARGt
  | "ge" -> ARGe
  | "eq" -> AREq
  | "ne" -> ARNe
  | s -> failwith ("acsl_rel_of: " ^ s)

let c_tok_of s =
  match s with
  | "(" -> CTokLParen
  | ")" -> CTokRParen
  | "+" -> CTokPlus
  | "-" -> CTokMinus
  | "*" -> CTokStar
  | "/" -> CTokSlash
  | "%" -> CTokPercent
  | "<<" -> CTokShl
  | ">>" -> CTokShr
  | "<" -> CTokLt
  | "<=" -> CTokLe
  | ">" -> CTokGt
  | ">=" -> CTokGe
  | "==" -> CTokEqEq
  | "!=" -> CTokNe
  | "&" -> CTokAmp
  | "^" -> CTokCaret
  | "|" -> CTokPipe
  | "&&" -> CTokAmpAmp
  | "||" -> CTokPipePipe
  | "!" -> CTokBang
  | "~" -> CTokTilde
  | "?" -> CTokQMark
  | ":" -> CTokColon
  | lit -> (
      match api_lex_c_int (bstring_of_string lit) with
      | Ok cil -> CTokInt cil.cil_val
      | Err _ -> failwith ("lex_c_int failed: " ^ lit))

let rec parse_rel_steps = function
  | [] -> []
  | op :: v :: rest -> (acsl_rel_of op, AEInt (zs v)) :: parse_rel_steps rest
  | _ -> failwith "malformed REL_CHAIN"

let eval_line ~up_hex ~up_uplus toks =
  match toks with
  | [ "HEX_ESC"; digits; kind; offset; rhs ] -> (
      let bs = bstring_of_string digits in
      let v_opt =
        match kind with
        | "hex" -> (
            let res =
              if up_hex then api_lex_acsl_hex_escape_upstream bs false
              else api_lex_acsl_hex_escape bs false
            in
            match res with
            | Ok cs -> Some (api_acsl_char_list_value false cs)
            | Err _ -> None)
        | "oct" -> (
            match api_lex_acsl_oct_escape bs with
            | Ok v -> Some v
            | Err _ -> None)
        | _ -> failwith ("unknown escape kind: " ^ kind)
      in
      match v_opt with
      | Some v -> Some (BigZ.equal (BigZ.add v (zs offset)) (zs rhs))
      | None -> None)
  | [ "UPLUS_SIZEOF"; ik; has_plus; offset; rhs ] -> (
      let ty_env = api_ty_of_list [ (z 1, ikind_of ik) ] in
      let atoks =
        if has_plus = "1" then [ ATokPlus; ATokIdent (z 1) ]
        else [ ATokIdent (z 1) ]
      in
      let parsed =
        if up_uplus then api_parse_acsl_unary_plus_upstream atoks
        else api_parse_acsl_expr atoks
      in
      match parsed with
      | Ok e ->
          let sz =
            if up_uplus then api_acsl_sizeof_expr_upstream ty_env e
            else api_acsl_sizeof_expr ty_env e
          in
          Some (BigZ.equal (BigZ.add sz (zs offset)) (zs rhs))
      | Err _ -> None)
  | "REL_CHAIN" :: v0 :: rest -> (
      let steps = parse_rel_steps rest in
      match api_desugar_rel_chain (AEInt (zs v0)) steps with
      | Ok e -> (
          let env0 = api_env_of_list [] in
          match api_eval_acsl_expr env0 e with
          | Some v -> Some (not (BigZ.equal v BigZ.zero))
          | None -> None)
      | Err _ -> None)
  | "C_EXPR" :: rhs :: expr_toks -> (
      let ctoks = List.map c_tok_of expr_toks in
      match api_parse_c_expr ctoks with
      | Ok e -> (
          let env0 = api_env_of_list [] in
          match api_eval_c_expr env0 e with
          | Some v -> Some (BigZ.equal v (zs rhs))
          | None -> None)
      | Err _ -> None)
  | _ -> failwith "unrecognized Part C corpus line"

let fmt_opt = function Some b -> string_of_bool b | None -> "null"

let () =
  let file = Sys.argv.(1) in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | name :: toks when name <> "" ->
           Printf.printf
             "{\"name\":\"%s\",\"ver\":%s,\"up_all\":%s,\"up_hex\":%s,\"up_uplus\":%s}\n"
             name
             (fmt_opt (eval_line ~up_hex:false ~up_uplus:false toks))
             (fmt_opt (eval_line ~up_hex:true ~up_uplus:true toks))
             (fmt_opt (eval_line ~up_hex:true ~up_uplus:false toks))
             (fmt_opt (eval_line ~up_hex:false ~up_uplus:true toks))
       | _ -> ()
     done
   with End_of_file -> close_in ic)
