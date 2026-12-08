(* Part D: in-process probe of the live Frama-C kernel (frama-c.kernel),
   loaded with -load-module. Reads the generated case file
   $DIFF_PARTD_IN (written by seeded_programs.py) and writes JSON to
   $DIFF_UPSTREAM_OUT:
   - connectives: Logic_const.pand / por / pxor / pnot / pimplies / pif /
     piff on every combination of \true, \false, two atoms p, q and
     !p; the result is rendered as a shape (T, F, p, q, [op, ...]);
   - fold: Logic_utils.constFoldTermToInt on generated integer terms
     (TBinOp / TUnOp over constants, zero divisors included); an
     exception is reported as "crash:<name>";
   - coerce: Logic_utils.numeric_coerce on logic casts of constants
     ((_Bool)2, (unsigned char)300, (double)0.1, (float)0.5, ...);
   - same_behavior: Logic_utils.is_same_behavior on pairs of behaviors
     differing in exactly one field (allocation included).
   diff_driver.py compares every answer with the extracted model's
   [_upstream] and verified operations (Part E writes the model side). *)

open Frama_c_kernel
open Cil_types

let out_file = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json"
let in_file = try Sys.getenv "DIFF_PARTD_IN" with Not_found -> "partd_cases.txt"
let q s = "\"" ^ String.escaped s ^ "\""

(* ------------------------------------------------------------------ *)
(* Connectives                                                         *)
(* ------------------------------------------------------------------ *)

let atom_p = Logic_const.prel (Rlt, Logic_const.tinteger 1, Logic_const.tinteger 2)
let atom_q = Logic_const.prel (Req, Logic_const.tinteger 3, Logic_const.tinteger 4)
let not_p = Logic_const.unnamed (Pnot atom_p)
let inputs = [ ("T", Logic_const.ptrue); ("F", Logic_const.pfalse); ("p", atom_p); ("q", atom_q); ("np", not_p) ]

let rec shape p =
  match p.pred_content with
  | Ptrue -> q "T"
  | Pfalse -> q "F"
  | _ when p.pred_content = atom_p.pred_content -> q "p"
  | _ when p.pred_content = atom_q.pred_content -> q "q"
  | Pnot a -> Printf.sprintf "[\"not\",%s]" (shape a)
  | Pand (a, b) -> Printf.sprintf "[\"and\",%s,%s]" (shape a) (shape b)
  | Por (a, b) -> Printf.sprintf "[\"or\",%s,%s]" (shape a) (shape b)
  | Pxor (a, b) -> Printf.sprintf "[\"xor\",%s,%s]" (shape a) (shape b)
  | Pimplies (a, b) -> Printf.sprintf "[\"imp\",%s,%s]" (shape a) (shape b)
  | Piff (a, b) -> Printf.sprintf "[\"iff\",%s,%s]" (shape a) (shape b)
  | Pif (c, a, b) -> Printf.sprintf "[\"if\",%s,%s,%s]" (shape c) (shape a) (shape b)
  | _ -> q "other"

let connectives () =
  let rows = ref [] in
  let add op a b r = rows := Printf.sprintf "[%s,%s,%s,%s]" (q op) (q a) (q b) (shape r) :: !rows in
  List.iter
    (fun (na, a) ->
      add "not" na "-" (Logic_const.pnot a);
      List.iter
        (fun (nb, b) ->
          add "and" na nb (Logic_const.pand (a, b));
          add "or" na nb (Logic_const.por (a, b));
          add "xor" na nb (Logic_const.pxor (a, b));
          add "imp" na nb (Logic_const.pimplies (a, b));
          add "iff" na nb (Logic_const.piff (a, b));
          add "if" na nb (Logic_const.pif (atom_p, a, b)))
        inputs)
    inputs;
  String.concat "," (List.rev !rows)

(* ------------------------------------------------------------------ *)
(* Case file: prefix syntax shared with the Part E harness             *)
(* ------------------------------------------------------------------ *)

let binop = function
  | "add" -> PlusA | "sub" -> MinusA | "mul" -> Mult | "div" -> Div | "mod" -> Mod
  | "band" -> BAnd | "bor" -> BOr | "bxor" -> BXor | "shl" -> Shiftlt | "shr" -> Shiftrt
  | "eq" -> Eq | "ne" -> Ne | "le" -> Le | "ge" -> Ge | "lt" -> Lt | "gt" -> Gt
  | "land" -> LAnd | "lor" -> LOr
  | s -> failwith ("binop " ^ s)

let unop = function "neg" -> Neg | "bnot" -> BNot | "lnot" -> LNot | s -> failwith ("unop " ^ s)

let ikind = function
  | "bool" -> IBool | "char" -> IChar | "schar" -> ISChar | "uchar" -> IUChar
  | "short" -> IShort | "ushort" -> IUShort | "int" -> IInt | "uint" -> IUInt
  | "long" -> ILong | "ulong" -> IULong | "llong" -> ILongLong | "ullong" -> IULongLong
  | s -> failwith ("ikind " ^ s)

let cst z = Logic_const.term (TConst (Integer (z, None))) Linteger

let rec parse_term = function
  | "K" :: n :: rest -> (cst (Z.of_string n), rest)
  | "U" :: op :: rest ->
      let a, rest = parse_term rest in
      (Logic_const.term (TUnOp (unop op, a)) Linteger, rest)
  | "B" :: op :: rest ->
      let a, rest = parse_term rest in
      let b, rest = parse_term rest in
      (Logic_const.term (TBinOp (binop op, a, b)) Linteger, rest)
  | _ -> failwith "parse_term"

(* m * 10^e as the text of a C literal, e.g. 1 -1 -> "1e-1" *)
let lit_text m e = Printf.sprintf "%se%d" m e
let single f = Int32.float_of_bits (Int32.bits_of_float f)

let real_term fk m e =
  let s = lit_text m e in
  let f = float_of_string s in
  let fk', f' = match fk with "float" -> (FFloat, single f) | _ -> (FDouble, f) in
  (fk', Logic_utils.constant_to_lconstant (CReal (f', fk', Some s)))

let describe t =
  match t.term_node with
  | TConst (Integer (v, _)) -> Printf.sprintf "[\"int\",%s]" (q (Z.to_string v))
  | TConst (LReal r) -> Printf.sprintf "[\"real\",%s,%s]" (q r.r_literal) (q (Printf.sprintf "%h" r.r_nearest))
  | TCast (true, _, _) -> "[\"coerce\"]"
  | TCast (false, _, _) -> "[\"cast\"]"
  | _ -> "[\"other\"]"

let coerce_case = function
  | [ "CI"; k; v ] ->
      let ty = Cil_const.mk_tint (ikind k) in
      let t = Logic_const.term (TCast (false, Ctype ty, cst (Z.of_string v))) (Ctype ty) in
      describe (Logic_utils.numeric_coerce Linteger t)
  | [ "CF"; fk; m; e ] ->
      let fk', lc = real_term fk m (int_of_string e) in
      let ty = Cil_const.mk_tfloat fk' in
      let t = Logic_const.term (TCast (false, Ctype ty, Logic_const.term (TConst lc) Lreal)) (Ctype ty) in
      describe (Logic_utils.numeric_coerce Lreal t)
  | _ -> failwith "coerce case"

let fold_case toks =
  let t, rest = parse_term toks in
  if rest <> [] then failwith "trailing tokens";
  match Logic_utils.constFoldTermToInt t with
  | Some v -> q (Z.to_string v)
  | None -> "null"
  | exception e -> q ("crash:" ^ Printexc.to_string e)

(* ------------------------------------------------------------------ *)
(* is_same_behavior                                                    *)
(* ------------------------------------------------------------------ *)

let ip_of k = Logic_const.new_predicate (Logic_const.prel (Req, Logic_const.tinteger k, Logic_const.tinteger k))
let it_of k = Logic_const.new_identified_term (Logic_const.tinteger k)
let ips = Hashtbl.create 8
let its = Hashtbl.create 8
let memo tbl f k = match Hashtbl.find_opt tbl k with Some v -> v | None -> let v = f k in Hashtbl.add tbl k v; v

(* B name requires assigns alloc, e.g. "B 0 1 W- A-" ; assigns: WA (any)
   or W- (nothing); alloc: A- (any), F7 (frees 7), L7 (allocates 7). *)
let behavior = function
  | [ "B"; name; req; asg; al ] ->
      let assigns = if asg = "WA" then WritesAny else Writes [] in
      let allocation =
        match al.[0] with
        | 'F' -> FreeAlloc ([ memo its it_of (int_of_string (String.sub al 1 (String.length al - 1))) ], [])
        | 'L' -> FreeAlloc ([], [ memo its it_of (int_of_string (String.sub al 1 (String.length al - 1))) ])
        | _ -> FreeAllocAny
      in
      Cil.mk_behavior ~name:("b" ^ name) ~requires:[ memo ips ip_of (int_of_string req) ] ~assigns ~allocation ()
  | _ -> failwith "behavior"

let rec split_at n l = if n = 0 then ([], l) else match l with x :: r -> let a, b = split_at (n - 1) r in (x :: a, b) | [] -> ([], [])

let same_case toks =
  let b1, b2 = split_at 5 toks in
  string_of_bool (Logic_utils.is_same_behavior (behavior b1) (behavior b2))

let () =
  Boot.Main.extend (fun () ->
      (* the machdep (plain char signed on x86_64) comes from the AST of
         the trivial C file given on the command line *)
      ignore (Ast.get ());
      let folds = ref [] and coerces = ref [] and sames = ref [] in
      let ic = open_in in_file in
      (try
         while true do
           let line = input_line ic in
           match String.split_on_char ' ' line with
           | "FOLD" :: toks -> folds := Printf.sprintf "[%s,%s]" (q line) (fold_case toks) :: !folds
           | "COERCE" :: toks -> coerces := Printf.sprintf "[%s,%s]" (q line) (coerce_case toks) :: !coerces
           | "SAME" :: toks -> sames := Printf.sprintf "[%s,%s]" (q line) (same_case toks) :: !sames
           | _ -> ()
         done
       with End_of_file -> close_in ic);
      let oc = open_out out_file in
      Printf.fprintf oc "{\"connectives\":[%s],\"fold\":[%s],\"coerce\":[%s],\"same_behavior\":[%s]}\n"
        (connectives ())
        (String.concat "," (List.rev !folds))
        (String.concat "," (List.rev !coerces))
        (String.concat "," (List.rev !sames));
      close_out oc;
      Printf.printf "[diff-D] live connectives, %d folds, %d coercions, %d behavior pairs written to %s\n"
        (List.length !folds) (List.length !coerces) (List.length !sames) out_file)
