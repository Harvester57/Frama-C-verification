(* Part C model side: the verdict of the extracted AcslTyping_core on
   every seeded ACSL assertion (partc_corpus.txt, prefix syntax written by
   seeded_programs.py).  The assertion is built the way the kernel builds
   it: connectives through the smart constructors (api_pand, api_por,
   api_pxor, api_pnot, api_pimplies), a logic cast of a constant through
   api_numeric_coerce (then api_denote), a cast of an expression through
   api_wrap, integer / and % through api_teval; the verdict is api_peval.
   Four verdicts per program:
     ver        verified operations everywhere
     up_all     api_pxor_upstream and api_numeric_coerce_upstream
     up_xor     only api_pxor_upstream            (issue #237)
     up_coerce  only api_numeric_coerce_upstream  (issue #240)
   diff_driver.py uses ver as the model verdict (must equal the C ground
   truth) and the single-swap verdicts to attribute every live soundness
   disagreement to a known defect. Prints one JSON line per program. *)

module BigZ = Z
open Acsl_typing_core_rocq

let zs = BigZ.of_string
let env = api_env_of_list []

let ikind = function
  | "bool" -> IBool | "char" -> IChar | "schar" -> ISChar | "uchar" -> IUChar
  | "short" -> IShort | "ushort" -> IUShort
  | s -> failwith ("ikind " ^ s)

let binop = function
  | "add" -> OAdd | "sub" -> OSub | "mul" -> OMul | "div" -> ODiv | "mod" -> OMod
  | s -> failwith ("binop " ^ s)

let rel = function
  | "eq" -> REq | "ne" -> RNe | "lt" -> RLt | "le" -> RLe | "gt" -> RGt | "ge" -> RGe
  | s -> failwith ("rel " ^ s)

(* value of a rational that must be an integer *)
let int_of_q (v : q) =
  let n = v.qnum and d = v.qden in
  if not (BigZ.equal (BigZ.rem n d) BigZ.zero) then failwith "non-integral coerced value";
  BigZ.div n d

let rec term ~up_coerce toks =
  match toks with
  | "K" :: n :: rest -> (TK (zs n), rest)
  | "CAST" :: k :: "K" :: n :: rest ->
      let c = CTCastI (ikind k, zs n) in
      let r = if up_coerce then api_numeric_coerce_upstream ToInteger c else api_numeric_coerce ToInteger c in
      (TK (int_of_q (api_denote r)), rest)
  | "CAST" :: k :: rest ->
      let t, rest = term ~up_coerce rest in
      (TK (api_wrap (ikind k) (api_teval env t)), rest)
  | "BIN" :: op :: rest ->
      let a, rest = term ~up_coerce rest in
      let b, rest = term ~up_coerce rest in
      (TBin (binop op, a, b), rest)
  | _ -> failwith "term"

let rec pred ~up_xor ~up_coerce toks =
  let bin f rest =
    let a, rest = pred ~up_xor ~up_coerce rest in
    let b, rest = pred ~up_xor ~up_coerce rest in
    (f a b, rest)
  in
  match toks with
  | "T" :: rest -> (PT, rest)
  | "F" :: rest -> (PF, rest)
  | "REL" :: r :: rest ->
      let a, rest = term ~up_coerce rest in
      let b, rest = term ~up_coerce rest in
      (PRel (rel r, a, b), rest)
  | "NOT" :: rest ->
      let a, rest = pred ~up_xor ~up_coerce rest in
      (api_pnot a, rest)
  | "XOR" :: rest -> bin (if up_xor then api_pxor_upstream else api_pxor) rest
  | "AND" :: rest -> bin api_pand rest
  | "OR" :: rest -> bin api_por rest
  | "IMP" :: rest -> bin api_pimplies rest
  | _ -> failwith "pred"

let verdict ~up_xor ~up_coerce toks =
  match pred ~up_xor ~up_coerce toks with
  | p, [] -> (match api_peval env p with Some b -> string_of_bool b | None -> "null")
  | _ -> failwith "trailing tokens"

let () =
  let file = Sys.argv.(1) in
  let ic = open_in file in
  (try
     while true do
       match String.split_on_char ' ' (input_line ic) with
       | name :: toks when name <> "" ->
           Printf.printf "{\"name\":\"%s\",\"ver\":%s,\"up_all\":%s,\"up_xor\":%s,\"up_coerce\":%s}\n" name
             (verdict ~up_xor:false ~up_coerce:false toks)
             (verdict ~up_xor:true ~up_coerce:true toks)
             (verdict ~up_xor:true ~up_coerce:false toks)
             (verdict ~up_xor:false ~up_coerce:true toks)
       | _ -> ()
     done
   with End_of_file -> close_in ic)
