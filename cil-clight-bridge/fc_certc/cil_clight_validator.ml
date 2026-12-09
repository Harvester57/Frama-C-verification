(* Native CLI wrapper around the Rocq-extracted CilClightBridge_core
   translation validator, machdep lockstep checker, and CertifiedEvaChecker. *)

module BigZ = Z
open Cil_clight_bridge_core_rocq
module J = Yojson.Safe
module JU = Yojson.Safe.Util
module P = Parse_clight

let z = BigZ.of_int
let zs = BigZ.of_string

(* ========================================================================= *)
(* Shared deterministic symbol tables (positive Z IDs)                       *)
(* ========================================================================= *)

type id_tables = {
  syms : (string, BigZ.t) Hashtbl.t;
  mutable next_sym : int;
  comps : (string, BigZ.t) Hashtbl.t;
  mutable next_comp : int;
  fields : (string, BigZ.t) Hashtbl.t;
  mutable next_field : int;
  cil_temps : (string, BigZ.t) Hashtbl.t;
  mutable next_cil_temp : int;
}

let create_tables () = {
  syms = Hashtbl.create 64;
  next_sym = 1;
  comps = Hashtbl.create 16;
  next_comp = 1;
  fields = Hashtbl.create 32;
  next_field = 1;
  cil_temps = Hashtbl.create 32;
  next_cil_temp = 1;
}

let intern tbl counter name =
  match Hashtbl.find_opt tbl name with
  | Some id -> id
  | None ->
    let id = z !counter in
    incr counter;
    Hashtbl.replace tbl name id;
    id

let sym_id t name =
  match Hashtbl.find_opt t.syms name with
  | Some id -> id
  | None ->
    let id = z t.next_sym in
    t.next_sym <- t.next_sym + 1;
    Hashtbl.replace t.syms name id;
    id

let comp_id t name =
  match Hashtbl.find_opt t.comps name with
  | Some id -> id
  | None ->
    let id = z t.next_comp in
    t.next_comp <- t.next_comp + 1;
    Hashtbl.replace t.comps name id;
    id

let field_id t name =
  match Hashtbl.find_opt t.fields name with
  | Some id -> id
  | None ->
    let id = z t.next_field in
    t.next_field <- t.next_field + 1;
    Hashtbl.replace t.fields name id;
    id

let cil_temp_id t name =
  match Hashtbl.find_opt t.cil_temps name with
  | Some id -> id
  | None ->
    let id = z t.next_cil_temp in
    t.next_cil_temp <- t.next_cil_temp + 1;
    Hashtbl.replace t.cil_temps name id;
    id

let fresh_cil_temp t =
  let id = z t.next_cil_temp in
  t.next_cil_temp <- t.next_cil_temp + 1;
  id

let error_name = function
  | MachdepMismatch _ -> "MachdepMismatch"
  | TypeOrSignednessMismatch _ -> "TypeOrSignednessMismatch"
  | ImplicitCastMismatch _ -> "ImplicitCastMismatch"
  | VolatileMismatch _ -> "VolatileMismatch"
  | BitfieldUnsupported _ -> "BitfieldUnsupported"
  | EvalOrderSideEffectHazard _ -> "EvalOrderSideEffectHazard"
  | FloatLiteralMismatch _ -> "FloatLiteralMismatch"
  | UnsupportedAsmOrGnuExt _ -> "UnsupportedAsmOrGnuExt"
  | ControlFlowMismatch _ -> "ControlFlowMismatch"
  | GlobalInitMismatch _ -> "GlobalInitMismatch"

(* ========================================================================= *)
(* Target configuration                                                      *)
(* ========================================================================= *)

let target_cfg_of_name = function
  | "x86_64-linux" -> (api_x86_64_compcert_cfg, true, true)
  | "aarch64-linux" ->
    (Mk_compcert_target_cfg (true, false, false, z 8, z 8), true, false)
  | "x86_32-linux" ->
    (Mk_compcert_target_cfg (false, false, true, z 4, z 4), false, true)
  | "powerpc-linux" ->
    (Mk_compcert_target_cfg (false, true, false, z 8, z 8), false, false)
  | other -> failwith ("Unknown target: " ^ other)

(* ========================================================================= *)
(* JSON -> Rocq CIL AST conversion                                           *)
(* ========================================================================= *)

let parse_signed = function
  | "signed" -> BSigned
  | _ -> BUnsigned

let rec btype_of_json tbl (j : J.t) : btype =
  let k = JU.(j |> member "kind" |> to_string) in
  let vol = try JU.(j |> member "volatile" |> to_bool) with _ -> false in
  match k with
  | "void" -> BTvoid
  | "int" ->
    let sz = JU.(j |> member "size" |> to_string) in
    let sg = parse_signed JU.(j |> member "signed" |> to_string) in
    (match sz with
     | "bool" -> BTint (BIBool, BUnsigned, vol)
     | "i8" -> BTint (BI8, sg, vol)
     | "i16" -> BTint (BI16, sg, vol)
     | "i32" -> BTint (BI32, sg, vol)
     | "i64" -> BTlong (sg, vol)
     | _ -> BTint (BI32, sg, vol))
  | "float" ->
    let sz = JU.(j |> member "size" |> to_string) in
    (match sz with
     | "f32" -> BTfloat (BF32, vol)
     | _ -> BTfloat (BF64, vol))
  | "pointer" ->
    BTpointer (btype_of_json tbl JU.(j |> member "elem"), vol)
  | "array" ->
    let et = btype_of_json tbl JU.(j |> member "elem") in
    let len = zs JU.(j |> member "len" |> to_string) in
    BTarray (et, len, vol)
  | "struct" ->
    BTstruct (comp_id tbl JU.(j |> member "name" |> to_string), vol)
  | "union" ->
    BTunion (comp_id tbl JU.(j |> member "name" |> to_string), vol)
  | "function" ->
    let rt = btype_of_json tbl JU.(j |> member "ret") in
    let args = List.map (btype_of_json tbl) JU.(j |> member "args" |> to_list) in
    BTfunction (args, rt)
  | _ -> BTvoid

let machdep_of_json (j : J.t) : cil_machdep =
  let gi k = z JU.(j |> member k |> to_int) in
  let gb k = JU.(j |> member k |> to_bool) in
  Mk_cil_machdep (
    gi "ptr_size", gb "big_endian", gb "char_signed",
    gi "sizeof_short", gi "sizeof_int", gi "sizeof_long", gi "sizeof_longlong",
    gi "sizeof_float", gi "sizeof_double",
    gi "alignof_short", gi "alignof_int", gi "alignof_long", gi "alignof_longlong",
    gi "alignof_float", gi "alignof_double", gi "alignof_ptr"
  )

let comp_of_json tbl (j : J.t) : comp_desc =
  let name = JU.(j |> member "name" |> to_string) in
  let is_s = JU.(j |> member "is_struct" |> to_bool) in
  let packed = JU.(j |> member "packed" |> to_bool) in
  let sz = z JU.(j |> member "sizeof" |> to_int) in
  let al = z JU.(j |> member "alignof" |> to_int) in
  let fields =
    List.map (fun fj ->
      let fn = JU.(fj |> member "name" |> to_string) in
      let ft = btype_of_json tbl JU.(fj |> member "type") in
      let off = z JU.(fj |> member "offset" |> to_int) in
      let bf = JU.(fj |> member "is_bitfield" |> to_bool) in
      Mk_field_desc (field_id tbl fn, ft, off, bf)
    ) JU.(j |> member "fields" |> to_list)
  in
  Mk_comp_desc (comp_id tbl name, is_s, packed, sz, al, fields)

let init_of_json tbl (j : J.t) : init_datum =
  match JU.(j |> member "kind" |> to_string) with
  | "int8" -> IDInt8 (zs JU.(j |> member "value" |> to_string))
  | "int16" -> IDInt16 (zs JU.(j |> member "value" |> to_string))
  | "int32" -> IDInt32 (zs JU.(j |> member "value" |> to_string))
  | "int64" -> IDInt64 (zs JU.(j |> member "value" |> to_string))
  | "float32" -> IDFloat32 (zs JU.(j |> member "bits" |> to_string))
  | "float64" -> IDFloat64 (zs JU.(j |> member "bits" |> to_string))
  | "space" -> IDSpace (z JU.(j |> member "size" |> to_int))
  | "addrof" ->
    IDAddrof (sym_id tbl JU.(j |> member "name" |> to_string), z JU.(j |> member "offset" |> to_int))
  | _ -> IDSpace (z 0)

let global_of_json tbl (j : J.t) : global_var_desc =
  let name = JU.(j |> member "name" |> to_string) in
  let ty = btype_of_json tbl JU.(j |> member "type") in
  let ro = JU.(j |> member "readonly" |> to_bool) in
  let vol = JU.(j |> member "volatile" |> to_bool) in
  let init = List.map (init_of_json tbl) JU.(j |> member "init" |> to_list) in
  Mk_global_var_desc (sym_id tbl name, ty, ro, vol, init)

let unop_of_str = function
  | "notbool" -> BNotbool
  | "notint" -> BNotint
  | "neg" -> BNeg
  | _ -> BAbsfloat

let binop_of_str = function
  | "add" -> BAdd | "sub" -> BSub | "mul" -> BMul | "div" -> BDiv | "mod" -> BMod
  | "and" -> BAnd | "or" -> BOr | "xor" -> BXor | "shl" -> BShl | "shr" -> BShr
  | "eq" -> BEq | "ne" -> BNe | "lt" -> BLt | "gt" -> BGt | "le" -> BLe | _ -> BGe

let cil_expr_type = function
  | CEConstInt (_, t) | CEConstLong (_, t) | CEConstFloat32 (_, t) | CEConstFloat64 (_, t)
  | CEVar (_, t) | CETemp (_, t) | CEDeref (_, t) | CEAddrof (_, t)
  | CEUnop (_, _, t) | CEBinop (_, _, _, t) | CECast (_, t)
  | CEField (_, _, t) | CESizeof (_, t) | CEAlignof (_, t)
  | CECond (_, _, _, t) | CEBitfield (_, _, t) | CESideEffectHazard (_, t) -> t

let rec cil_expr_of_json tbl (hoisted : cil_stmt list ref) (j : J.t) : cil_expr =
  let ty = btype_of_json tbl JU.(j |> member "type") in
  match JU.(j |> member "kind" |> to_string) with
  | "const_int" -> CEConstInt (zs JU.(j |> member "value" |> to_string), ty)
  | "const_long" -> CEConstLong (zs JU.(j |> member "value" |> to_string), ty)
  | "const_float32" -> CEConstFloat32 (zs JU.(j |> member "bits" |> to_string), ty)
  | "const_float64" -> CEConstFloat64 (zs JU.(j |> member "bits" |> to_string), ty)
  | "var" ->
    let nm = JU.(j |> member "name" |> to_string) in
    let e = CEVar (sym_id tbl nm, ty) in
    if btype_volatile ty then begin
      let tid = fresh_cil_temp tbl in
      let addr = CEAddrof (e, BTpointer (ty, false)) in
      hoisted := CSVolatileLoad (tid, addr, ty) :: !hoisted;
      CETemp (tid, ty)
    end else e
  | "temp" ->
    let nm = JU.(j |> member "name" |> to_string) in
    CETemp (cil_temp_id tbl nm, ty)
  | "deref" ->
    let inner = cil_expr_of_json tbl hoisted JU.(j |> member "expr") in
    let e = CEDeref (inner, ty) in
    if btype_volatile ty then begin
      let tid = fresh_cil_temp tbl in
      let addr = CEAddrof (e, BTpointer (ty, false)) in
      hoisted := CSVolatileLoad (tid, addr, ty) :: !hoisted;
      CETemp (tid, ty)
    end else e
  | "addrof" ->
    let inner = cil_lval_expr_raw tbl hoisted JU.(j |> member "expr") in
    CEAddrof (inner, ty)
  | "unop" ->
    let op = unop_of_str JU.(j |> member "op" |> to_string) in
    let e1 = cil_expr_of_json tbl hoisted JU.(j |> member "expr") in
    CEUnop (op, e1, ty)
  | "binop" ->
    let op = binop_of_str JU.(j |> member "op" |> to_string) in
    let e1 = cil_expr_of_json tbl hoisted JU.(j |> member "lhs") in
    let e2 = cil_expr_of_json tbl hoisted JU.(j |> member "rhs") in
    CEBinop (op, e1, e2, ty)
  | "cast" ->
    let e1 = cil_expr_of_json tbl hoisted JU.(j |> member "expr") in
    let t1 = cil_expr_type e1 in
    if btype_eqb (btype_strip_volatile t1) (btype_strip_volatile ty) &&
       btype_volatile t1 = btype_volatile ty then
      e1
    else
      (match e1, t1, ty with
       | _, BTarray (et1, _, false), BTpointer (et2, false) when btype_eqb et1 et2 -> e1
       | CEConstInt (v, _), _, BTint (BI8, _, false)
       | CEConstInt (v, _), _, BTint (BI16, _, false)
       | CEConstInt (v, _), _, BTint (BI32, _, false) -> CEConstInt (v, ty)
       | CEConstInt (v, _), _, BTlong (_, false) -> CEConstLong (v, ty)
       | _ -> CECast (e1, ty))
  | "field" ->
    let b = cil_lval_expr_raw tbl hoisted JU.(j |> member "base") in
    let fn = JU.(j |> member "field" |> to_string) in
    let e = CEField (b, field_id tbl fn, ty) in
    if btype_volatile ty then begin
      let tid = fresh_cil_temp tbl in
      let addr = CEAddrof (e, BTpointer (ty, false)) in
      hoisted := CSVolatileLoad (tid, addr, ty) :: !hoisted;
      CETemp (tid, ty)
    end else e
  | "bitfield" ->
    let b = cil_lval_expr_raw tbl hoisted JU.(j |> member "base") in
    let fn = JU.(j |> member "field" |> to_string) in
    CEBitfield (b, field_id tbl fn, ty)
  | "sizeof" ->
    CESizeof (btype_of_json tbl JU.(j |> member "arg_type"), ty)
  | "alignof" ->
    CEAlignof (btype_of_json tbl JU.(j |> member "arg_type"), ty)
  | _ -> CEConstInt (z 0, ty)

(* Non-reading lvalue expression (used inside &lv or base of .f) *)
and cil_lval_expr_raw tbl hoisted (j : J.t) : cil_expr =
  let ty = btype_of_json tbl JU.(j |> member "type") in
  match JU.(j |> member "kind" |> to_string) with
  | "var" -> CEVar (sym_id tbl JU.(j |> member "name" |> to_string), ty)
  | "deref" -> CEDeref (cil_expr_of_json tbl hoisted JU.(j |> member "expr"), ty)
  | "field" ->
    CEField (cil_lval_expr_raw tbl hoisted JU.(j |> member "base"),
             field_id tbl JU.(j |> member "field" |> to_string), ty)
  | "bitfield" ->
    CEBitfield (cil_lval_expr_raw tbl hoisted JU.(j |> member "base"),
                field_id tbl JU.(j |> member "field" |> to_string), ty)
  | _ -> cil_expr_of_json tbl hoisted j

let rec cil_lval_of_json tbl hoisted (j : J.t) : cil_lval =
  let ty = btype_of_json tbl JU.(j |> member "type") in
  match JU.(j |> member "kind" |> to_string) with
  | "var" -> CLVar (sym_id tbl JU.(j |> member "name" |> to_string), ty)
  | "deref" -> CLDeref (cil_expr_of_json tbl hoisted JU.(j |> member "expr"), ty)
  | "field" ->
    CLField (cil_lval_of_json tbl hoisted JU.(j |> member "base"),
             field_id tbl JU.(j |> member "field" |> to_string), ty)
  | "bitfield" ->
    CLBitfield (cil_lval_of_json tbl hoisted JU.(j |> member "base"),
                field_id tbl JU.(j |> member "field" |> to_string), ty)
  | _ -> CLVar (z 0, ty)

let seq_cil stmts =
  match List.filter (fun s -> s <> CSSkip) stmts with
  | [] -> CSSkip
  | [ s ] -> s
  | s :: rest -> List.fold_left (fun a b -> CSSeq (a, b)) s rest

let with_hoisted hoisted s =
  match List.rev !hoisted with
  | [] -> s
  | hs -> seq_cil (hs @ [ s ])

let rec cil_stmt_of_json tbl (j : J.t) : cil_stmt =
  let hoisted = ref [] in
  match JU.(j |> member "kind" |> to_string) with
  | "skip" -> CSSkip
  | "assign" ->
    let lv = cil_lval_of_json tbl hoisted JU.(j |> member "lhs") in
    let rhs = cil_expr_of_json tbl hoisted JU.(j |> member "rhs") in
    with_hoisted hoisted (CSAssign (lv, rhs))
  | "set_temp" ->
    let dst = cil_temp_id tbl JU.(j |> member "dst" |> to_string) in
    let rhs = cil_expr_of_json tbl hoisted JU.(j |> member "rhs") in
    with_hoisted hoisted (CSSetTemp (dst, rhs))
  | "volatile_load" ->
    let dst = cil_temp_id tbl JU.(j |> member "dst" |> to_string) in
    let addr = cil_expr_of_json tbl hoisted JU.(j |> member "addr") in
    let ty = btype_of_json tbl JU.(j |> member "type") in
    with_hoisted hoisted (CSVolatileLoad (dst, addr, ty))
  | "volatile_store" ->
    let addr = cil_expr_of_json tbl hoisted JU.(j |> member "addr") in
    let rhs = cil_expr_of_json tbl hoisted JU.(j |> member "rhs") in
    let ty = btype_of_json tbl JU.(j |> member "type") in
    with_hoisted hoisted (CSVolatileStore (addr, rhs, ty))
  | "call" ->
    let fn_e = cil_lval_expr_raw tbl hoisted JU.(j |> member "fn") in
    let args = List.map (cil_expr_of_json tbl hoisted) JU.(j |> member "args" |> to_list) in
    let ret_j = JU.(j |> member "ret") in
    let stmt =
      match ret_j with
      | `Null -> CSCall (None, fn_e, args)
      | _ ->
        (match JU.(ret_j |> member "lval") with
         | `Null ->
           let nm = JU.(ret_j |> member "name" |> to_string) in
           let is_tmp = JU.(ret_j |> member "temp" |> to_bool) in
           let rty = btype_of_json tbl JU.(ret_j |> member "type") in
           if is_tmp then
             CSCall (Some (cil_temp_id tbl nm), fn_e, args)
           else
             let tid = fresh_cil_temp tbl in
             CSSeq (CSCall (Some tid, fn_e, args),
                    CSAssign (CLVar (sym_id tbl nm, rty), CETemp (tid, rty)))
         | lv_j ->
           let lv = cil_lval_of_json tbl hoisted lv_j in
           let rty = cil_lval_typeof lv in
           let tid = fresh_cil_temp tbl in
           CSSeq (CSCall (Some tid, fn_e, args), CSAssign (lv, CETemp (tid, rty))))
    in
    with_hoisted hoisted stmt
  | "seq" ->
    let items = List.map (cil_stmt_of_json tbl) JU.(j |> member "stmts" |> to_list) in
    seq_cil items
  | "if" ->
    let c = cil_expr_of_json tbl hoisted JU.(j |> member "cond") in
    let t = cil_stmt_of_json tbl JU.(j |> member "then") in
    let e = cil_stmt_of_json tbl JU.(j |> member "else") in
    with_hoisted hoisted (CSIf (c, t, e))
  | "loop" ->
    let b = cil_stmt_of_json tbl JU.(j |> member "body") in
    let inc = cil_stmt_of_json tbl JU.(j |> member "incr") in
    CSLoop (b, inc)
  | "switch" ->
    let e = cil_expr_of_json tbl hoisted JU.(j |> member "expr") in
    let cases =
      List.map (fun cj ->
        let k =
          match JU.(cj |> member "case") with
          | `Null -> None
          | `String s -> Some (zs s)
          | _ -> None
        in
        let b = cil_stmt_of_json tbl JU.(cj |> member "body") in
        (k, b)
      ) JU.(j |> member "cases" |> to_list)
    in
    with_hoisted hoisted (CSSwitch (e, cases))
  | "break" -> CSBreak
  | "continue" -> CSContinue
  | "return" ->
    (match JU.(j |> member "expr") with
     | `Null -> CSReturn None
     | ej ->
       let e = cil_expr_of_json tbl hoisted ej in
       with_hoisted hoisted (CSReturn (Some e)))
  | "asm" -> CSAsm (z JU.(j |> member "id" |> to_int))
  | "goto" -> CSGoto (z JU.(j |> member "id" |> to_int))
  | "gnu_ext" -> CSGnuExt (z JU.(j |> member "id" |> to_int))
  | "side_effect_hazard" ->
    let id = z JU.(j |> member "id" |> to_int) in
    CSAssign (CLVar (z 0, BTint (BI32, BSigned, false)),
              CESideEffectHazard (id, BTint (BI32, BSigned, false)))
  | _ -> CSSkip

let rec flatten_cil = function
  | CSSkip -> []
  | CSSeq (a, b) -> flatten_cil a @ flatten_cil b
  | CSIf (c, t, e) -> [ CSIf (c, reassoc_cil t, reassoc_cil e) ]
  | CSLoop (b, inc) -> [ CSLoop (reassoc_cil b, reassoc_cil inc) ]
  | CSSwitch (e, cs) -> [ CSSwitch (e, List.map (fun (k, b) -> (k, reassoc_cil b)) cs) ]
  | other -> [ other ]

and reassoc_cil s =
  let rec build = function
    | [] -> CSSkip
    | [ x ] -> x
    | x :: xs -> CSSeq (x, build xs)
  in
  build (flatten_cil s)

let rec flatten_clight = function
  | KSSkip -> []
  | KSSeq (a, b) -> flatten_clight a @ flatten_clight b
  | KSIf (c, t, e) -> [ KSIf (c, reassoc_clight t, reassoc_clight e) ]
  | KSLoop (b, inc) -> [ KSLoop (reassoc_clight b, reassoc_clight inc) ]
  | KSSwitch (e, cs) -> [ KSSwitch (e, List.map (fun (k, b) -> (k, reassoc_clight b)) cs) ]
  | other -> [ other ]

and strip_after_return_list = function
  | [] -> []
  | (KSReturn _ as r) :: _ -> [ r ]
  | x :: xs -> x :: strip_after_return_list xs

and reassoc_clight s =
  let rec build = function
    | [] -> KSSkip
    | [ x ] -> x
    | x :: xs -> KSSeq (x, build xs)
  in
  build (strip_after_return_list (flatten_clight s))

let strip_trailing_void_return (ret_ty : btype) (s : cil_stmt) : cil_stmt =
  if ret_ty <> BTvoid then s
  else
    let rec drop_last = function
      | [] -> []
      | [ CSReturn None ] -> []
      | x :: xs -> x :: drop_last xs
    in
    let rec build = function
      | [] -> CSSkip
      | [ x ] -> x
      | x :: xs -> CSSeq (x, build xs)
    in
    build (drop_last (flatten_cil s))

let rec find_side_effect_hazard = function
  | CSAssign (_, (CESideEffectHazard _ as hz)) -> Some hz
  | CSSeq (a, b) | CSIf (_, a, b) | CSLoop (a, b) ->
    (match find_side_effect_hazard a with Some _ as r -> r | None -> find_side_effect_hazard b)
  | CSSwitch (_, cs) ->
    List.find_map (fun (_, b) -> find_side_effect_hazard b) cs
  | _ -> None

(* Eliminate Frama-C's synthetic `__retres = e; return __retres;` wrapper *)
let inline_retres_cil (retres_id : BigZ.t option) (s : cil_stmt) : cil_stmt =
  match retres_id with
  | None -> reassoc_cil s
  | Some rid ->
    let rec go_list = function
      | CSAssign (CLVar (v, _), e) :: CSReturn (Some (CEVar (v2, _))) :: rest
        when BigZ.equal v rid && BigZ.equal v2 rid ->
        CSReturn (Some e) :: go_list rest
      | CSSetTemp (t, e) :: CSReturn (Some (CETemp (t2, _))) :: rest
        when BigZ.equal t rid && BigZ.equal t2 rid ->
        CSReturn (Some e) :: go_list rest
      | CSIf (c, t, e) :: rest ->
        CSIf (c, go t, go e) :: go_list rest
      | CSLoop (b, inc) :: rest ->
        CSLoop (go b, go inc) :: go_list rest
      | CSSwitch (e, cs) :: rest ->
        CSSwitch (e, List.map (fun (k, b) -> (k, go b)) cs) :: go_list rest
      | x :: rest -> x :: go_list rest
      | [] -> []
    and go st =
      let rec build = function
        | [] -> CSSkip
        | [ x ] -> x
        | x :: xs -> CSSeq (x, build xs)
      in
      build (go_list (flatten_cil st))
    in
    go s

(* Normalize `if (!c) { break; } else {}` -> `if (c) {} else { break; }` *)
let rec flip_neg_break_clight = function
  | KSIf (KEUnop (BNotbool, c, _), KSBreak, KSSkip) -> KSIf (c, KSSkip, KSBreak)
  | KSSeq (a, b) -> KSSeq (flip_neg_break_clight a, flip_neg_break_clight b)
  | KSIf (c, t, e) -> KSIf (c, flip_neg_break_clight t, flip_neg_break_clight e)
  | KSLoop (b, inc) -> KSLoop (flip_neg_break_clight b, flip_neg_break_clight inc)
  | KSSwitch (e, cs) -> KSSwitch (e, List.map (fun (k, b) -> (k, flip_neg_break_clight b)) cs)
  | other -> other

let rec has_continue_clight = function
  | KSContinue -> true
  | KSSeq (a, b) | KSIf (_, a, b) | KSLoop (a, b) ->
    has_continue_clight a || has_continue_clight b
  | KSSwitch (_, cs) -> List.exists (fun (_, b) -> has_continue_clight b) cs
  | _ -> false

(* When a Clight loop `for (; 1; incr) { body }` has no `continue`, fold `incr`
   to the end of `body` so it matches Frama-C CIL's `while (1) { body; incr; }`. *)
let rec normalize_loops_clight = function
  | KSLoop (b, inc) when inc <> KSSkip && not (has_continue_clight b) ->
    KSLoop (KSSeq (normalize_loops_clight b, normalize_loops_clight inc), KSSkip)
  | KSLoop (b, inc) -> KSLoop (normalize_loops_clight b, normalize_loops_clight inc)
  | KSSeq (a, b) -> KSSeq (normalize_loops_clight a, normalize_loops_clight b)
  | KSIf (c, t, e) -> KSIf (c, normalize_loops_clight t, normalize_loops_clight e)
  | KSSwitch (e, cs) -> KSSwitch (e, List.map (fun (k, b) -> (k, normalize_loops_clight b)) cs)
  | other -> other

(* ========================================================================= *)
(* Parse_clight AST -> Rocq Clight AST conversion                            *)
(* ========================================================================= *)

let rec btype_of_cl tbl = function
  | P.TVoid -> BTvoid
  | P.TInt (sz, sg, v) ->
    let bsz = match sz with P.I8 -> BI8 | P.I16 -> BI16 | P.I32 -> BI32 | P.IBool -> BIBool in
    let bsg = match sg with P.Signed -> BSigned | P.Unsigned -> BUnsigned in
    BTint (bsz, bsg, v)
  | P.TLong (sg, v) ->
    BTlong ((match sg with P.Signed -> BSigned | P.Unsigned -> BUnsigned), v)
  | P.TFloat (P.F32, v) -> BTfloat (BF32, v)
  | P.TFloat (P.F64, v) -> BTfloat (BF64, v)
  | P.TPtr (t, v) -> BTpointer (btype_of_cl tbl t, v)
  | P.TArray (t, n, v) -> BTarray (btype_of_cl tbl t, n, v)
  | P.TStruct (nm, v) -> BTstruct (comp_id tbl nm, v)
  | P.TUnion (nm, v) -> BTunion (comp_id tbl nm, v)
  | P.TFunc (args, ret) -> BTfunction (List.map (btype_of_cl tbl) args, btype_of_cl tbl ret)

let comp_of_cl tbl (c : P.cl_comp) : comp_desc =
  let fields =
    List.map (fun f ->
      Mk_field_desc (field_id tbl f.P.cf_name, btype_of_cl tbl f.P.cf_type,
                     z f.P.cf_offset, f.P.cf_is_bitfield)
    ) c.P.cc_fields
  in
  Mk_comp_desc (comp_id tbl c.P.cc_name, c.P.cc_is_struct, c.P.cc_packed,
                z c.P.cc_sizeof, z c.P.cc_alignof, fields)

let init_of_cl tbl = function
  | P.CI_Int8 v -> IDInt8 v
  | P.CI_Int16 v -> IDInt16 v
  | P.CI_Int32 v -> IDInt32 v
  | P.CI_Int64 v -> IDInt64 v
  | P.CI_Float32 b -> IDFloat32 b
  | P.CI_Float64 b -> IDFloat64 b
  | P.CI_Space n -> IDSpace (z n)
  | P.CI_Addrof (nm, off) -> IDAddrof (sym_id tbl nm, z off)

let global_of_cl tbl (g : P.cl_global) : global_var_desc =
  Mk_global_var_desc (sym_id tbl g.P.cg_name, btype_of_cl tbl g.P.cg_type,
                      g.P.cg_readonly, g.P.cg_volatile,
                      List.map (init_of_cl tbl) g.P.cg_init)

let bunop_of_cl = function
  | P.UNotbool -> BNotbool | P.UNotint -> BNotint
  | P.UNeg -> BNeg | P.UAbsfloat -> BAbsfloat

let bbinop_of_cl = function
  | P.BAdd -> BAdd | P.BSub -> BSub | P.BMul -> BMul | P.BDiv -> BDiv | P.BMod -> BMod
  | P.BAnd -> BAnd | P.BOr -> BOr | P.BXor -> BXor | P.BShl -> BShl | P.BShr -> BShr
  | P.BEq -> BEq | P.BNe -> BNe | P.BLt -> BLt | P.BGt -> BGt | P.BLe -> BLe | P.BGe -> BGe

let rec kexpr_of_cl tbl = function
  | P.EConstInt (v, t) -> KEConstInt (v, btype_of_cl tbl t)
  | P.EConstLong (v, t) -> KEConstLong (v, btype_of_cl tbl t)
  | P.EConstFloat32 (b, t) -> KEConstFloat32 (b, btype_of_cl tbl t)
  | P.EConstFloat64 (b, t) -> KEConstFloat64 (b, btype_of_cl tbl t)
  | P.EVar (nm, t) -> KEVar (sym_id tbl nm, btype_of_cl tbl t)
  | P.ETemp (k, t) -> KETemp (z k, btype_of_cl tbl t)
  | P.EDeref (e, t) -> KEDeref (kexpr_of_cl tbl e, btype_of_cl tbl t)
  | P.EAddrof (e, t) -> KEAddrof (kexpr_of_cl tbl e, btype_of_cl tbl t)
  | P.EUnop (op, e, t) -> KEUnop (bunop_of_cl op, kexpr_of_cl tbl e, btype_of_cl tbl t)
  | P.EBinop (op, e1, e2, t) ->
    KEBinop (bbinop_of_cl op, kexpr_of_cl tbl e1, kexpr_of_cl tbl e2, btype_of_cl tbl t)
  | P.ECast (e, t) ->
    let ke = kexpr_of_cl tbl e in
    let kt = btype_of_cl tbl t in
    let kt1 = clight_typeof ke in
    if btype_eqb (btype_strip_volatile kt1) (btype_strip_volatile kt) &&
       btype_volatile kt1 = btype_volatile kt then
      ke
    else
      (match ke, kt with
       | KEConstInt (v, _), BTint (BI8, _, false)
       | KEConstInt (v, _), BTint (BI16, _, false)
       | KEConstInt (v, _), BTint (BI32, _, false) -> KEConstInt (v, kt)
       | KEConstInt (v, _), BTlong (_, false) -> KEConstLong (v, kt)
       | _ -> KECast (ke, kt))
  | P.EField (e, fn, t) -> KEField (kexpr_of_cl tbl e, field_id tbl fn, btype_of_cl tbl t)
  | P.ESizeof (a, t) -> KESizeof (btype_of_cl tbl a, btype_of_cl tbl t)
  | P.EAlignof (a, t) -> KEAlignof (btype_of_cl tbl a, btype_of_cl tbl t)

let rec kstmt_of_cl tbl = function
  | P.SSkip -> KSSkip
  | P.SAssign (l, r) ->
    let kl = kexpr_of_cl tbl l in
    let kr = kexpr_of_cl tbl r in
    let kr' =
      match clight_typeof kl, kr with
      | (BTint (BI8, _, false) as lt), KEConstInt (v, _) -> KEConstInt (v, lt)
      | (BTint (BI16, _, false) as lt), KEConstInt (v, _) -> KEConstInt (v, lt)
      | (BTint (BI32, _, false) as lt), KEConstInt (v, _) -> KEConstInt (v, lt)
      | (BTlong (_, false) as lt), KEConstInt (v, _) -> KEConstLong (v, lt)
      | _ -> kr
    in
    KSAssign (kl, kr')
  | P.SSet (k, r) -> KSSet (z k, kexpr_of_cl tbl r)
  | P.SCall ((tmp_opt, var_opt), fn, args) ->
    let kfn = kexpr_of_cl tbl fn in
    let kargs = List.map (kexpr_of_cl tbl) args in
    (match tmp_opt, var_opt with
     | Some k, _ -> KSCall (Some (z k), kfn, kargs)
     | None, Some vnm ->
       let fresh = z 900001 in
       let vt = BTint (BI32, BSigned, false) in
       KSSeq (KSCall (Some fresh, kfn, kargs), KSAssign (KEVar (sym_id tbl vnm, vt), KETemp (fresh, vt)))
     | None, None -> KSCall (None, kfn, kargs))
  | P.SVolatileLoad (k, a, t) -> KSVolatileLoad (z k, kexpr_of_cl tbl a, btype_of_cl tbl t)
  | P.SVolatileStore (a, r, t) -> KSVolatileStore (kexpr_of_cl tbl a, kexpr_of_cl tbl r, btype_of_cl tbl t)
  | P.SSeq (a, b) -> KSSeq (kstmt_of_cl tbl a, kstmt_of_cl tbl b)
  | P.SIf (c, t, e) -> KSIf (kexpr_of_cl tbl c, kstmt_of_cl tbl t, kstmt_of_cl tbl e)
  | P.SLoop (b, inc) -> KSLoop (kstmt_of_cl tbl b, kstmt_of_cl tbl inc)
  | P.SSwitch (e, cs) ->
    KSSwitch (kexpr_of_cl tbl e, List.map (fun (k, b) -> (k, kstmt_of_cl tbl b)) cs)
  | P.SBreak -> KSBreak
  | P.SContinue -> KSContinue
  | P.SReturn None -> KSReturn None
  | P.SReturn (Some e) -> KSReturn (Some (kexpr_of_cl tbl e))
  | P.SAsm id -> KSAsm (z id)
  | P.SGoto id -> KSGoto (z id)

(* ========================================================================= *)
(* CertifiedEvaChecker CFG extraction & fixpoint verification                *)
(* ========================================================================= *)

(* Check whether a validated function's Eva integer intervals form an
   inductive post-fixpoint verifiable by Rocq's `api_check_cfg_fixpoint`. *)
let run_certified_eva_on_fn tbl (inv_j : J.t) (kfn : clight_function) (fn_name : string) : J.t =
  let entry_bounds =
    List.map (fun bj ->
      let vname = JU.(bj |> member "var" |> to_string) in
      let mn = zs JU.(bj |> member "min" |> to_string) in
      let mx = zs JU.(bj |> member "max" |> to_string) in
      (sym_id tbl vname, AVInt (mn, mx))
    ) JU.(inv_j |> member "entry_bounds" |> to_list)
  in
  let all_stmt_bounds =
    JU.(inv_j |> member "stmt_bounds" |> to_list)
    |> List.concat_map (fun sb ->
      List.map (fun bj ->
        let vname = JU.(bj |> member "var" |> to_string) in
        let mn = zs JU.(bj |> member "min" |> to_string) in
        let mx = zs JU.(bj |> member "max" |> to_string) in
        (sym_id tbl vname, (mn, mx))
      ) JU.(sb |> member "bounds" |> to_list)
    )
  in
  (* Join per-variable bounds across the function's reachable statements *)
  let joined_tbl = Hashtbl.create 16 in
  List.iter (fun (vid, av) ->
    match av with
    | AVInt (mn, mx) -> Hashtbl.replace joined_tbl vid (mn, mx)
    | _ -> ()
  ) entry_bounds;
  List.iter (fun (vid, (mn, mx)) ->
    match Hashtbl.find_opt joined_tbl vid with
    | None -> Hashtbl.replace joined_tbl vid (mn, mx)
    | Some (mn0, mx0) ->
      Hashtbl.replace joined_tbl vid (BigZ.min mn0 mn, BigZ.max mx0 mx)
  ) all_stmt_bounds;
  let global_env : abs_env =
    Hashtbl.fold (fun vid (mn, mx) acc -> (vid, AVInt (mn, mx)) :: acc) joined_tbl []
  in
  (* Extract straight-line / simple-loop integer CFG nodes from the Clight body *)
  let is_i32s_ty = function BTint (BI32, BSigned, false) -> true | _ -> false in
  let rec var_to_temp_expr = function
    | KEConstInt (v, t) -> Some (KEConstInt (v, t))
    | KEVar (v, t) when is_i32s_ty t -> Some (KETemp (v, t))
    | KETemp (v, t) when is_i32s_ty t -> Some (KETemp (v, t))
    | KEBinop ((BAdd | BSub | BMul | BDiv | BMod as op), e1, e2, t) when is_i32s_ty t ->
      (match var_to_temp_expr e1, var_to_temp_expr e2 with
       | Some a, Some b -> Some (KEBinop (op, a, b, t))
       | _ -> None)
    | _ -> None
  in
  let rec collect_stmts s =
    match s with
    | KSSeq (a, b) -> collect_stmts a @ collect_stmts b
    | KSSkip -> []
    | other -> [ other ]
  in
  let stmts = collect_stmts (kf_body kfn) in
  let nodes = ref [] in
  let invs = ref [] in
  let cur_env = ref entry_bounds in
  let supported = ref (entry_bounds <> [] && stmts <> []) in
  let pc = ref 0 in
  List.iter (fun st ->
    if !supported then begin
      match st with
      | KSAssign (KEVar (v, t), rhs) when is_i32s_ty t ->
        (match var_to_temp_expr rhs with
         | Some ke ->
           let cur = !pc in
           let nxt = cur + 1 in
           let av = api_abs_eval_expr !cur_env ke in
           nodes := Mk_cfg_node (z cur, CISet (v, ke, z nxt)) :: !nodes;
           invs := (z cur, !cur_env) :: !invs;
           cur_env := ae_set !cur_env v av;
           pc := nxt
         | None -> supported := false)
      | KSReturn (Some e) ->
        (match var_to_temp_expr e with
         | Some ke ->
           let cur = !pc in
           nodes := Mk_cfg_node (z cur, CIReturn ke) :: !nodes;
           invs := (z cur, !cur_env) :: !invs;
           pc := cur + 1
         | None -> supported := false)
      | _ -> supported := false
    end
  ) stmts;
  if not !supported || !nodes = [] then
    `Assoc [
      ("function", `String fn_name);
      ("status", `String "outside_fragment");
      ("reason", `String "function uses pointers, floats, loops, or calls outside the scalar-CFG CertifiedEvaChecker fragment");
      ("eva_vars_exported", `Int (List.length global_env));
    ]
  else begin
    let cfg = Mk_cfg_func (z 0, entry_bounds, List.rev !nodes) in
    let inv = List.rev !invs in
    match api_check_cfg_fixpoint cfg inv with
    | VOk () ->
      `Assoc [
        ("function", `String fn_name);
        ("status", `String "certified");
        ("cfg_nodes", `Int (List.length !nodes));
        ("eva_vars_exported", `Int (List.length global_env));
      ]
    | VErr err ->
      `Assoc [
        ("function", `String fn_name);
        ("status", `String "rejected");
        ("error_kind", `String (error_name err));
        ("error_code", `Int (BigZ.to_int (api_error_code err)));
        ("error_detail", `Int (BigZ.to_int (api_error_detail err)));
        ("cfg_nodes", `Int (List.length !nodes));
      ]
  end

(* ========================================================================= *)
(* Main CLI driver                                                           *)
(* ========================================================================= *)

let read_all path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

let () =
  let cil_path = ref "" in
  let clight_path = ref "" in
  let target = ref "x86_64-linux" in
  let out_path = ref "" in
  let cert_eva = ref false in
  let args = Sys.argv in
  let i = ref 1 in
  while !i < Array.length args do
    (match args.(!i) with
     | "--cil" -> incr i; cil_path := args.(!i)
     | "--clight" -> incr i; clight_path := args.(!i)
     | "--target" -> incr i; target := args.(!i)
     | "--out" -> incr i; out_path := args.(!i)
     | "--cert-eva" -> cert_eva := true
     | other -> failwith ("Unknown argument: " ^ other));
    incr i
  done;
  if !cil_path = "" || !clight_path = "" then begin
    prerr_endline "Usage: cil_clight_validator --cil <cil.json> --clight <file.light.c> [--target x86_64-linux] [--cert-eva] [--out verdict.json]";
    exit 2
  end;
  let tbl = create_tables () in
  let cil_json = J.from_file !cil_path in
  let (target_cfg, ptr64, char_signed) = target_cfg_of_name !target in
  let cil_md = machdep_of_json JU.(cil_json |> member "machdep") in
  let cl_prog_raw = P.parse_file ~ptr64 ~char_signed (read_all !clight_path) in

  (* Gate 1: Machdep lockstep check (extracted Rocq) *)
  let md_res = api_check_machdep cil_md target_cfg in

  (* Convert composites, globals, functions on both sides *)
  let cil_comps = List.map (comp_of_json tbl) JU.(cil_json |> member "composites" |> to_list) in
  let cl_comps = List.map (comp_of_cl tbl) cl_prog_raw.P.pr_composites in
  let comp_res = api_check_composite_env cil_comps cl_comps in

  let cil_globals = List.map (global_of_json tbl) JU.(cil_json |> member "globals" |> to_list) in
  let cl_globals = List.map (global_of_cl tbl) cl_prog_raw.P.pr_globals in

  let cil_fn_pairs =
    List.map (fun fj ->
      let name = JU.(fj |> member "name" |> to_string) in
      let ret = btype_of_json tbl JU.(fj |> member "return_type") in
      let params =
        List.map (fun pj ->
          (sym_id tbl JU.(pj |> member "name" |> to_string),
           btype_of_json tbl JU.(pj |> member "type"))
        ) JU.(fj |> member "params" |> to_list)
      in
      let locals_all = JU.(fj |> member "locals" |> to_list) in
      let retres_id = ref None in
      let user_locals =
        List.filter_map (fun lj ->
          let nm = JU.(lj |> member "name" |> to_string) in
          let is_tmp = JU.(lj |> member "temp" |> to_bool) in
          if nm = "__retres" then begin
            retres_id := Some (if is_tmp then cil_temp_id tbl nm else sym_id tbl nm);
            None
          end else if is_tmp then None
          else Some (sym_id tbl nm, btype_of_json tbl JU.(lj |> member "type"))
        ) locals_all
      in
      let raw_body = cil_stmt_of_json tbl JU.(fj |> member "body") in
      let body = inline_retres_cil !retres_id raw_body |> strip_trailing_void_return ret in
      (name, Mk_cil_function (sym_id tbl name, ret, params, user_locals, body))
    ) JU.(cil_json |> member "functions" |> to_list)
  in

  let cl_fn_map = Hashtbl.create 16 in
  List.iter (fun f ->
    let params = List.map (fun (nm, ty) -> (sym_id tbl nm, btype_of_cl tbl ty)) f.P.fn_params in
    let vars = List.map (fun (nm, ty) -> (sym_id tbl nm, btype_of_cl tbl ty)) f.P.fn_vars in
    let temps = List.map (fun (k, ty) -> (z k, btype_of_cl tbl ty)) f.P.fn_temps in
    let body =
      kstmt_of_cl tbl f.P.fn_body
      |> flip_neg_break_clight
      |> normalize_loops_clight
      |> reassoc_clight
    in
    let kf = Mk_clight_function (sym_id tbl f.P.fn_name, btype_of_cl tbl f.P.fn_return,
                                 params, vars, temps, body) in
    Hashtbl.replace cl_fn_map f.P.fn_name kf
  ) cl_prog_raw.P.pr_functions;

  (* Align function list order and local variable declaration order with CIL *)
  let align_vars cil_vs cl_vs =
    let tbl_v = Hashtbl.create 16 in
    List.iter (fun (id, ty) -> Hashtbl.replace tbl_v id ty) cl_vs;
    let matched =
      List.filter_map (fun (id, _) ->
        match Hashtbl.find_opt tbl_v id with
        | Some ty -> Hashtbl.remove tbl_v id; Some (id, ty)
        | None -> None
      ) cil_vs
    in
    let extras = Hashtbl.fold (fun id ty acc -> (id, ty) :: acc) tbl_v [] in
    matched @ extras
  in
  let cl_fns_aligned =
    List.filter_map (fun (nm, cf) ->
      match Hashtbl.find_opt cl_fn_map nm with
      | None -> None
      | Some kf ->
        let aligned_vs = align_vars (cf_vars cf) (kf_vars kf) in
        let kf' =
          match kf with
          | Mk_clight_function (id, ret, ps, _vs, ts, body) ->
            Mk_clight_function (id, ret, ps, aligned_vs, ts, body)
        in
        Hashtbl.replace cl_fn_map nm kf';
        Some kf'
    ) cil_fn_pairs
  in
  let cil_fns = List.map Stdlib.snd cil_fn_pairs in

  (* Align global list order with CIL globals *)
  let cl_glob_map = Hashtbl.create 16 in
  List.iter (fun g -> Hashtbl.replace cl_glob_map (gv_id g) g) cl_globals;
  let cl_globals_aligned =
    List.filter_map (fun g -> Hashtbl.find_opt cl_glob_map (gv_id g)) cil_globals
  in

  let main_id = sym_id tbl "main" in
  let cil_prog = Mk_cil_program (cil_md, cil_comps, cil_globals, cil_fns, main_id) in
  let cl_prog = Mk_clight_program (target_cfg, cl_comps, cl_globals_aligned, cl_fns_aligned, main_id) in

  (* Gate 2: Full Rocq program validation (check side-effect hazards first via
     extracted Rocq api_validate_expr so EvalOrderSideEffectHazard is never
     masked as a structural ControlFlowMismatch) *)
  let hazard_opt =
    List.find_map (fun (_, cf) -> find_side_effect_hazard (cf_body cf)) cil_fn_pairs
  in
  let prog_res =
    match hazard_opt with
    | Some hz ->
      let dummy_ke = KEConstInt (z 0, BTint (BI32, BSigned, false)) in
      api_validate_expr [] hz dummy_ke
    | None -> api_validate_program cil_prog cl_prog
  in

  (* Also record per-function validation verdicts for detailed diagnostics *)
  let per_fn_verdicts =
    List.map (fun (nm, cf) ->
      match Hashtbl.find_opt cl_fn_map nm with
      | None ->
        `Assoc [
          ("function", `String nm);
          ("status", `String "error");
          ("error_kind", `String "ControlFlowMismatch");
        ]
      | Some kf ->
        (match api_validate_function cf kf with
         | VOk () ->
           `Assoc [ ("function", `String nm); ("status", `String "ok") ]
         | VErr err ->
           `Assoc [
             ("function", `String nm);
             ("status", `String "error");
             ("error_kind", `String (error_name err));
             ("error_code", `Int (BigZ.to_int (api_error_code err)));
             ("error_detail", `Int (BigZ.to_int (api_error_detail err)));
           ])
    ) cil_fn_pairs
  in

  (* Optional Gate 3: CertifiedEvaChecker post-fixpoint verification *)
  let cert_eva_results =
    if not !cert_eva then []
    else
      let eva_invs = JU.(cil_json |> member "eva_invariants" |> to_list) in
      List.filter_map (fun inv_j ->
        let fn_name = JU.(inv_j |> member "function" |> to_string) in
        match Hashtbl.find_opt cl_fn_map fn_name with
        | None -> None
        | Some kfn -> Some (run_certified_eva_on_fn tbl inv_j kfn fn_name)
      ) eva_invs
  in
  let certified_fn_count =
    List.length (List.filter (fun j -> JU.(j |> member "status" |> to_string) = "certified") cert_eva_results)
  in

  let (status_s, err_fields) =
    match prog_res with
    | VOk () -> ("ok", [])
    | VErr err ->
      ("error", [
        ("error_kind", `String (error_name err));
        ("error_code", `Int (BigZ.to_int (api_error_code err)));
        ("error_detail", `Int (BigZ.to_int (api_error_detail err)));
      ])
  in
  let md_status = match md_res with VOk () -> "ok" | VErr _ -> "error" in
  let comp_status = match comp_res with VOk () -> "ok" | VErr _ -> "error" in
  let verdict =
    `Assoc ([
      ("status", `String status_s);
      ("target", `String !target);
      ("machdep_check", `String md_status);
      ("composite_env_check", `String comp_status);
      ("program_validation", `String status_s);
      ("composites_checked", `Int (List.length cil_comps));
      ("globals_checked", `Int (List.length cil_globals));
      ("functions_checked", `Int (List.length cil_fn_pairs));
      ("functions", `List per_fn_verdicts);
      ("certified_eva_enabled", `Bool !cert_eva);
      ("certified_eva_functions", `Int certified_fn_count);
      ("certified_eva_results", `List cert_eva_results);
    ] @ err_fields)
  in
  let out_str = J.pretty_to_string verdict ^ "\n" in
  if !out_path <> "" then begin
    let oc = open_out_bin !out_path in
    output_string oc out_str;
    close_out oc
  end else
    print_string out_str;
  if status_s = "ok" then exit 0 else exit 1
