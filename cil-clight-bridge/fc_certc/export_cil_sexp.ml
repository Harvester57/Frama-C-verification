(* Audited Frama-C 35.0 plugin: exports post-CIL AST, machdep parameters,
   composite layouts, consolidated RTE/Eva/WP/KernelSpec property statuses,
   and converged Eva post-fixpoint invariants to JSON (FC_CERTC_EXPORT_JSON). *)

open Frama_c_kernel
open Cil_types

module J = Yojson.Safe

let str s = `String s
let int_j i = `Int i
let z_j z = `String (Z.to_string z)
let bool_j b = `Bool b

let is_cil_temp (vi : varinfo) : bool =
  vi.vtemp || vi.vdescr <> None || vi.vname = "tmp" ||
  String.starts_with ~prefix:"tmp_" vi.vname || vi.vname = "__retres"

let is_volatile_attrs attrs = Ast_attributes.contains "volatile" attrs
let is_const_attrs attrs = Ast_attributes.contains "const" attrs
let is_packed_attrs attrs = Ast_attributes.contains "packed" attrs

let mk_typ tnode : typ = { tnode; tattr = [] }

let rec is_type_volatile (t : typ) : bool =
  is_volatile_attrs t.tattr ||
  match t.tnode with
  | TNamed ti -> is_type_volatile ti.ttype
  | _ -> false

let rec is_type_const (t : typ) : bool =
  is_const_attrs t.tattr ||
  match t.tnode with
  | TNamed ti -> is_type_const ti.ttype
  | TArray (et, _) -> is_type_const et
  | _ -> false

let rec export_type ?(vol = false) (t : typ) : J.t =
  let v = vol || is_volatile_attrs t.tattr in
  match t.tnode with
  | TVoid -> `Assoc [ ("kind", str "void") ]
  | TInt ik ->
    let (sz, sg) =
      match ik with
      | IBool -> ("bool", "unsigned")
      | IChar ->
        ("i8", if Machine.char_is_unsigned () then "unsigned" else "signed")
      | ISChar -> ("i8", "signed")
      | IUChar -> ("i8", "unsigned")
      | IShort -> ("i16", "signed")
      | IUShort -> ("i16", "unsigned")
      | IInt -> ("i32", "signed")
      | IUInt -> ("i32", "unsigned")
      | ILong ->
        if Machine.Sizeof.long () = 8 then ("i64", "signed")
        else ("i32", "signed")
      | IULong ->
        if Machine.Sizeof.long () = 8 then ("i64", "unsigned")
        else ("i32", "unsigned")
      | ILongLong | IInt128 -> ("i64", "signed")
      | IULongLong | IUInt128 -> ("i64", "unsigned")
    in
    `Assoc [ ("kind", str "int"); ("size", str sz); ("signed", str sg); ("volatile", bool_j v) ]
  | TFloat fk ->
    let sz =
      match fk with
      | FFloat | FFloat32 -> "f32"
      | FDouble | FFloat64 | FLongDouble -> "f64"
    in
    `Assoc [ ("kind", str "float"); ("size", str sz); ("volatile", bool_j v) ]
  | TPtr pt ->
    `Assoc [ ("kind", str "pointer"); ("elem", export_type pt); ("volatile", bool_j v) ]
  | TArray (et, len_opt) ->
    let len_z =
      match len_opt with
      | None -> Z.zero
      | Some e ->
        (match Cil.constFoldToInt e with
         | Some i -> i
         | None -> Z.zero)
    in
    `Assoc [ ("kind", str "array"); ("elem", export_type et); ("len", z_j len_z); ("volatile", bool_j v) ]
  | TComp ci ->
    let k = if ci.cstruct then "struct" else "union" in
    `Assoc [ ("kind", str k); ("name", str ci.cname); ("volatile", bool_j v) ]
  | TEnum ei ->
    export_type ~vol:v (mk_typ (TInt ei.ekind))
  | TNamed ti ->
    export_type ~vol:v ti.ttype
  | TFun (ret, args_opt, _) ->
    let args =
      match args_opt with
      | None -> []
      | Some lst -> List.map (fun (_, at, _) -> export_type at) lst
    in
    `Assoc [ ("kind", str "function"); ("ret", export_type ret); ("args", `List args) ]
  | TBuiltin_va_list ->
    `Assoc [ ("kind", str "pointer"); ("elem", `Assoc [ ("kind", str "void") ]); ("volatile", bool_j false) ]

let is_user_loc (loc : Fclib.Fileloc.t) : bool =
  let path = Format.asprintf "%a" Fclib.Fileloc.pretty loc in
  not (
    path = "" ||
    String.starts_with ~prefix:"FRAMAC_SHARE" path ||
    String.starts_with ~prefix:"/usr/" path ||
    String.contains path '<'
  )

let unop_name = function
  | Neg -> "neg"
  | BNot -> "notint"
  | LNot -> "notbool"

let binop_name = function
  | PlusA | PlusPI -> "add"
  | MinusA | MinusPI | MinusPP -> "sub"
  | Mult -> "mul"
  | Div -> "div"
  | Mod -> "mod"
  | Shiftlt -> "shl"
  | Shiftrt -> "shr"
  | Lt -> "lt"
  | Gt -> "gt"
  | Le -> "le"
  | Ge -> "ge"
  | Eq -> "eq"
  | Ne -> "ne"
  | BAnd -> "and"
  | BXor -> "xor"
  | BOr -> "or"
  | LAnd -> "and"
  | LOr -> "or"

let rec export_offset_expr base_expr base_ty off =
  match off with
  | NoOffset -> base_expr
  | Field (fi, rest) ->
    let fty = fi.ftype in
    let expr =
      match fi.fbitfield with
      | Some _ ->
        `Assoc [
          ("kind", str "bitfield");
          ("base", base_expr);
          ("field", str fi.fname);
          ("type", export_type fty);
        ]
      | None ->
        `Assoc [
          ("kind", str "field");
          ("base", base_expr);
          ("field", str fi.fname);
          ("type", export_type fty);
        ]
    in
    export_offset_expr expr fty rest
  | Index (idx_e, rest) ->
    let elem_ty =
      match (Ast_types.C.unroll base_ty).tnode with
      | TArray (et, _) | TPtr et -> et
      | _ -> base_ty
    in
    let ptr_ty = mk_typ (TPtr elem_ty) in
    let add_e =
      `Assoc [
        ("kind", str "binop");
        ("op", str "add");
        ("lhs", base_expr);
        ("rhs", export_exp idx_e);
        ("type", export_type ptr_ty);
      ]
    in
    let deref_e =
      `Assoc [
        ("kind", str "deref");
        ("expr", add_e);
        ("type", export_type elem_ty);
      ]
    in
    export_offset_expr deref_e elem_ty rest

and export_lval_as_expr (host, off) =
  let base_ty =
    match host with
    | Var vi -> vi.vtype
    | Mem e ->
      (match (Ast_types.C.unroll (Cil.typeOf e)).tnode with
       | TPtr pt -> pt
       | TArray (et, _) -> et
       | _ -> Cil.typeOf e)
  in
  let base_expr =
    match host with
    | Var vi ->
      let kind = if is_cil_temp vi then "temp" else "var" in
      `Assoc [
        ("kind", str kind);
        ("name", str vi.vname);
        ("vid", int_j vi.vid);
        ("type", export_type vi.vtype);
      ]
    | Mem e ->
      `Assoc [
        ("kind", str "deref");
        ("expr", export_exp e);
        ("type", export_type base_ty);
      ]
  in
  export_offset_expr base_expr base_ty off

and export_exp (e : exp) : J.t =
  let ety = Cil.typeOf e in
  match e.enode with
  | Const (CInt64 (i, ik, _)) ->
    let z = i in
    let is_long =
      match ik with
      | ILongLong | IULongLong | IInt128 | IUInt128 -> true
      | ILong | IULong -> Machine.Sizeof.long () = 8
      | _ -> false
    in
    `Assoc [
      ("kind", str (if is_long then "const_long" else "const_int"));
      ("value", z_j z);
      ("type", export_type ety);
    ]
  | Const (CChr c) ->
    `Assoc [
      ("kind", str "const_int");
      ("value", z_j (Z.of_int (Char.code c)));
      ("type", export_type ety);
    ]
  | Const (CReal (f, fk, _)) ->
    (match fk with
     | FFloat | FFloat32 ->
       let bits = Int32.bits_of_float f in
       let ubits = Z.logand (Z.of_int32 bits) (Z.of_string "4294967295") in
       `Assoc [ ("kind", str "const_float32"); ("bits", z_j ubits); ("type", export_type ety) ]
     | FDouble | FFloat64 | FLongDouble ->
       let bits = Int64.bits_of_float f in
       let mask = Z.sub (Z.shift_left Z.one 64) Z.one in
       let ubits = Z.logand (Z.of_int64 bits) mask in
       `Assoc [ ("kind", str "const_float64"); ("bits", z_j ubits); ("type", export_type ety) ])
  | Const (CEnum ei) ->
    export_exp ei.eival
  | Lval lv | StartOf lv -> export_lval_as_expr lv
  | AddrOf lv ->
    `Assoc [
      ("kind", str "addrof");
      ("expr", export_lval_as_expr lv);
      ("type", export_type ety);
    ]
  | UnOp (op, e1, t) ->
    (match op, e1.enode with
     | Neg, Const (CReal (f, (FDouble | FFloat64 | FLongDouble), _)) ->
       let nf = -. f in
       let mask = Z.sub (Z.shift_left Z.one 64) Z.one in
       let ubits = Z.logand (Z.of_int64 (Int64.bits_of_float nf)) mask in
       `Assoc [ ("kind", str "const_float64"); ("bits", z_j ubits); ("type", export_type t) ]
     | Neg, Const (CReal (f, (FFloat | FFloat32), _)) ->
       let nf = -. f in
       let ubits = Z.logand (Z.of_int32 (Int32.bits_of_float nf)) (Z.of_string "4294967295") in
       `Assoc [ ("kind", str "const_float32"); ("bits", z_j ubits); ("type", export_type t) ]
     | _ ->
       `Assoc [
         ("kind", str "unop");
         ("op", str (unop_name op));
         ("expr", export_exp e1);
         ("type", export_type t);
       ])
  | BinOp (op, e1, e2, t) ->
    `Assoc [
      ("kind", str "binop");
      ("op", str (binop_name op));
      ("lhs", export_exp e1);
      ("rhs", export_exp e2);
      ("type", export_type t);
    ]
  | CastE (t, e1) ->
    `Assoc [
      ("kind", str "cast");
      ("expr", export_exp e1);
      ("type", export_type t);
    ]
  | SizeOf t ->
    `Assoc [ ("kind", str "sizeof"); ("arg_type", export_type t); ("type", export_type ety) ]
  | SizeOfE e1 ->
    `Assoc [ ("kind", str "sizeof"); ("arg_type", export_type (Cil.typeOf e1)); ("type", export_type ety) ]
  | AlignOf (t, _) ->
    `Assoc [ ("kind", str "alignof"); ("arg_type", export_type t); ("type", export_type ety) ]
  | AlignOfE (e1, _) ->
    `Assoc [ ("kind", str "alignof"); ("arg_type", export_type (Cil.typeOf e1)); ("type", export_type ety) ]

let lval_is_volatile (lv : lval) : bool =
  is_type_volatile (Cil.typeOfLval lv)

let rec export_local_init (vi : varinfo) (off : offset) (init : init) : J.t list =
  match init with
  | SingleInit e ->
    let lv = (Var vi, off) in
    let lval_j = export_lval_as_expr lv in
    let rhs_j = export_exp e in
    let lv_ty = Cil.typeOfLval lv in
    if lval_is_volatile lv then
      [ `Assoc [
          ("kind", str "volatile_store");
          ("addr", `Assoc [ ("kind", str "addrof"); ("expr", lval_j); ("type", export_type (mk_typ (TPtr lv_ty))) ]);
          ("rhs", rhs_j);
          ("type", export_type lv_ty);
        ] ]
    else
      [ `Assoc [
          ("kind", str "assign");
          ("lhs", lval_j);
          ("rhs", rhs_j);
        ] ]
  | CompoundInit (_, items) ->
    List.concat_map (fun (sub_off, sub_init) ->
      export_local_init vi (Cil.addOffset sub_off off) sub_init
    ) items

let export_instr (instr : instr) : J.t list =
  match instr with
  | Set (lv, e, _) ->
    let lval_j = export_lval_as_expr lv in
    let rhs_j = export_exp e in
    let lv_ty = Cil.typeOfLval lv in
    if lval_is_volatile lv then
      [ `Assoc [
          ("kind", str "volatile_store");
          ("addr", `Assoc [ ("kind", str "addrof"); ("expr", lval_j); ("type", export_type (mk_typ (TPtr lv_ty))) ]);
          ("rhs", rhs_j);
          ("type", export_type lv_ty);
        ] ]
    else
      (match lv with
       | (Var vi, NoOffset) when is_cil_temp vi ->
         (match e.enode with
          | Lval rlv when lval_is_volatile rlv ->
            let rty = Cil.typeOfLval rlv in
            [ `Assoc [
                ("kind", str "volatile_load");
                ("dst", str vi.vname);
                ("dst_vid", int_j vi.vid);
                ("addr", `Assoc [ ("kind", str "addrof"); ("expr", export_lval_as_expr rlv); ("type", export_type (mk_typ (TPtr rty))) ]);
                ("type", export_type rty);
              ] ]
          | _ ->
            [ `Assoc [ ("kind", str "set_temp"); ("dst", str vi.vname); ("dst_vid", int_j vi.vid); ("rhs", rhs_j) ] ])
       | _ ->
         [ `Assoc [ ("kind", str "assign"); ("lhs", lval_j); ("rhs", rhs_j) ] ])
  | Call (ret_opt, fn_host, args, _) ->
    let fn_j = export_lval_as_expr (fn_host, NoOffset) in
    let ret_j =
      match ret_opt with
      | None -> `Null
      | Some (Var vi, NoOffset) ->
        `Assoc [ ("name", str vi.vname); ("vid", int_j vi.vid); ("temp", bool_j (is_cil_temp vi)); ("type", export_type vi.vtype) ]
      | Some lv ->
        `Assoc [ ("lval", export_lval_as_expr lv) ]
    in
    [ `Assoc [
        ("kind", str "call");
        ("ret", ret_j);
        ("fn", fn_j);
        ("args", `List (List.map export_exp args));
      ] ]
  | Local_init (vi, AssignInit init, _) ->
    export_local_init vi NoOffset init
  | Local_init (vi, ConsInit (fn_vi, args, _), _) ->
    [ `Assoc [
        ("kind", str "call");
        ("ret", `Assoc [ ("name", str vi.vname); ("vid", int_j vi.vid); ("temp", bool_j (is_cil_temp vi)); ("type", export_type vi.vtype) ]);
        ("fn", export_lval_as_expr (Var fn_vi, NoOffset));
        ("args", `List (List.map export_exp args));
      ] ]
  | Asm (_, _, _, loc) ->
    let line = Fclib.Fileloc.line loc in
    [ `Assoc [ ("kind", str "asm"); ("id", int_j line) ] ]
  | Skip _ | Code_annot _ -> []

let stmt_is_call (s : stmt) : bool =
  match s.skind with
  | Instr (Call _) | Instr (Local_init (_, ConsInit _, _)) -> true
  | _ -> false

let non_temp_lvals (lvs : lval list) : string list =
  List.filter_map (function
    | (Var vi, _) when not (is_cil_temp vi) -> Some vi.vname
    | (Mem _, _) -> Some "<mem>"
    | _ -> None
  ) lvs

let has_unsequenced_conflict items : bool =
  let call_count =
    List.length (List.filter (fun (st, _, _, _, _) -> stmt_is_call st) items)
  in
  if call_count >= 2 then true
  else
    (* Per Frama-C CIL UnspecifiedSequence spec: modifs may be read by another
       item (e.g. call result temp), whereas writes conflict with any read,
       write, or modif of the same non-temp lval in another item. *)
    let indexed = List.mapi (fun idx (_, modifs, writes, reads, _) ->
      (idx, non_temp_lvals modifs, non_temp_lvals writes, non_temp_lvals reads)
    ) items in
    List.exists (fun (i, _mi, wi, _ri) ->
      List.exists (fun (j, mj, wj, rj) ->
        i <> j &&
        List.exists (fun v -> List.mem v mj || List.mem v wj || List.mem v rj) wi
      ) indexed
    ) indexed

let rec export_stmt_list (stmts : stmt list) : J.t =
  let items = List.concat_map export_stmt stmts in
  match items with
  | [] -> `Assoc [ ("kind", str "skip") ]
  | [ x ] -> x
  | xs -> `Assoc [ ("kind", str "seq"); ("stmts", `List xs) ]

and export_stmt (s : stmt) : J.t list =
  match s.skind with
  | Instr i -> export_instr i
  | Return (e_opt, _) ->
    let ej = match e_opt with None -> `Null | Some e -> export_exp e in
    [ `Assoc [ ("kind", str "return"); ("expr", ej) ] ]
  | Goto (target_ref, loc) ->
    let line = Fclib.Fileloc.line loc in
    let _ = !target_ref in
    [ `Assoc [ ("kind", str "goto"); ("id", int_j line) ] ]
  | Break _ -> [ `Assoc [ ("kind", str "break") ] ]
  | Continue _ -> [ `Assoc [ ("kind", str "continue") ] ]
  | If (cond, tb, eb, _) ->
    [ `Assoc [
        ("kind", str "if");
        ("cond", export_exp cond);
        ("then", export_stmt_list tb.bstmts);
        ("else", export_stmt_list eb.bstmts);
      ] ]
  | Switch (e, blk, _case_stmts, _) ->
    let cases =
      List.fold_left (fun acc st ->
        let lbl_vals =
          List.filter_map (function
            | Case (ce, _) ->
              (match Cil.constFoldToInt ce with
               | Some i -> Some (`String (Z.to_string i))
               | None -> None)
            | Default _ -> Some `Null
            | Label _ -> None
          ) st.labels
        in
        match lbl_vals with
        | [] ->
          (match acc with
           | (k, body) :: rest -> (k, body @ export_stmt st) :: rest
           | [] -> acc)
        | [ k ] -> (k, export_stmt st) :: acc
        | ks ->
          let b = export_stmt st in
          List.fold_left (fun a k -> (k, b) :: a) acc ks
      ) [] blk.bstmts
      |> List.rev
    in
    let cases_j =
      List.map (fun (k, body) ->
        let b_j =
          match body with
          | [] -> `Assoc [ ("kind", str "skip") ]
          | [ x ] -> x
          | xs -> `Assoc [ ("kind", str "seq"); ("stmts", `List xs) ]
        in
        `Assoc [ ("case", k); ("body", b_j) ]
      ) cases
    in
    [ `Assoc [ ("kind", str "switch"); ("expr", export_exp e); ("cases", `List cases_j) ] ]
  | Loop (_, blk, _, _, _) ->
    [ `Assoc [ ("kind", str "loop"); ("body", export_stmt_list blk.bstmts); ("incr", `Assoc [ ("kind", str "skip") ]) ] ]
  | Block blk ->
    List.concat_map export_stmt blk.bstmts
  | UnspecifiedSequence items ->
    if has_unsequenced_conflict items then
      [ `Assoc [ ("kind", str "side_effect_hazard"); ("id", int_j s.sid) ] ]
    else
      List.concat_map (fun (st, _, _, _, _) -> export_stmt st) items
  | Throw _ | TryCatch _ | TryFinally _ | TryExcept _ ->
    [ `Assoc [ ("kind", str "gnu_ext"); ("id", int_j s.sid) ] ]

let rec export_global_init (ty : typ) (init_opt : init option) : J.t list =
  let zero_bytes () =
    let sz = try Cil.bytesSizeOf ty with _ -> 0 in
    if sz > 0 then [ `Assoc [ ("kind", str "space"); ("size", int_j sz) ] ] else []
  in
  match init_opt with
  | None -> zero_bytes ()
  | Some (SingleInit e) ->
    (match (Ast_types.C.unroll ty).tnode, (Cil.constFold true e).enode with
     | TInt ik, Const (CInt64 (i, _, _)) ->
       let z = i in
       let k =
         match ik with
         | IBool | IChar | ISChar | IUChar -> "int8"
         | IShort | IUShort -> "int16"
         | IInt | IUInt -> "int32"
         | ILong | IULong -> if Machine.Sizeof.long () = 8 then "int64" else "int32"
         | ILongLong | IULongLong | IInt128 | IUInt128 -> "int64"
       in
       [ `Assoc [ ("kind", str k); ("value", z_j z) ] ]
     | TFloat (FFloat | FFloat32), Const (CReal (f, _, _)) ->
       let ubits = Z.logand (Z.of_int32 (Int32.bits_of_float f)) (Z.of_string "4294967295") in
       [ `Assoc [ ("kind", str "float32"); ("bits", z_j ubits) ] ]
     | TFloat (FDouble | FFloat64 | FLongDouble), Const (CReal (f, _, _)) ->
       let mask = Z.sub (Z.shift_left Z.one 64) Z.one in
       let ubits = Z.logand (Z.of_int64 (Int64.bits_of_float f)) mask in
       [ `Assoc [ ("kind", str "float64"); ("bits", z_j ubits) ] ]
     | TPtr _, AddrOf (Var vi, NoOffset)
     | TPtr _, StartOf (Var vi, NoOffset) ->
       [ `Assoc [ ("kind", str "addrof"); ("name", str vi.vname); ("offset", int_j 0) ] ]
     | _ -> zero_bytes ())
  | Some (CompoundInit (cty, items)) ->
    (match (Ast_types.C.unroll cty).tnode with
     | TArray (et, Some len_e) ->
       let len =
         match Cil.constFoldToInt len_e with
         | Some n -> Z.to_int n
         | None -> List.length items
       in
       let tbl = Array.make len None in
       List.iter (fun (off, sub_i) ->
         match off with
         | Index (ie, NoOffset) ->
           (match Cil.constFoldToInt ie with
            | Some idx ->
              let idx_i = Z.to_int idx in
              if idx_i >= 0 && idx_i < len then tbl.(idx_i) <- Some sub_i
            | None -> ())
         | _ -> ()
       ) items;
       Array.to_list tbl |> List.concat_map (fun oi -> export_global_init et oi)
     | TComp ci when ci.cstruct ->
       let fields = Option.value ~default:[] ci.cfields in
       List.concat_map (fun fi ->
         let found =
           List.find_opt (fun (off, _) ->
             match off with Field (f2, NoOffset) -> f2.fname = fi.fname | _ -> false
           ) items
         in
         export_global_init fi.ftype (Option.map snd found)
       ) fields
     | _ -> zero_bytes ())

let feedback_to_string = function
  | Property_status.Feedback.Never_tried -> "never_tried"
  | Considered_valid -> "considered_valid"
  | Valid -> "valid"
  | Valid_under_hyp -> "valid_under_hyp"
  | Unknown -> "unknown"
  | Invalid -> "invalid"
  | Invalid_under_hyp -> "invalid_under_hyp"
  | Invalid_but_dead -> "invalid_but_dead"
  | Valid_but_dead -> "valid_but_dead"
  | Unknown_but_dead -> "unknown_but_dead"
  | Inconsistent -> "inconsistent"

let property_kind (p : Property.t) : string =
  match p with
  | Property.IPCodeAnnot { ica_ca; _ } ->
    (match Alarms.find ica_ca with
     | Some _ -> "alarm"
     | None -> "acsl_assert")
  | Property.IPPredicate { ip_kind; _ } ->
    (match ip_kind with
     | Property.PKRequires _ -> "acsl_requires"
     | Property.PKEnsures _ -> "acsl_ensures"
     | Property.PKAssumes _ -> "acsl_assumes"
     | Property.PKTerminates -> "acsl_terminates")
  | Property.IPAssigns _ -> "acsl_assigns"
  | Property.IPFrom _ -> "acsl_from"
  | Property.IPDecrease _ -> "acsl_variant"
  | Property.IPBehavior _ | Property.IPComplete _ | Property.IPDisjoint _ -> "acsl_behavior"
  | Property.IPAllocation _ -> "acsl_allocates"
  | Property.IPReachable _ -> "reachable"
  | _ -> "other"

let export_properties () : J.t =
  let props = ref [] in
  Property_status.iter (fun p ->
    let loc = Property.location p in
    let fb = Property_status.Feedback.get p in
    let desc = Format.asprintf "%a" Property.pretty p in
    let kf_name =
      match Property.get_kf p with
      | Some kf -> Kernel_function.get_name kf
      | None -> "<global>"
    in
    let line = Fclib.Fileloc.line loc in
    let file_s = Format.asprintf "%a" Fclib.Fileloc.pretty loc in
    let is_user = is_user_loc loc in
    props :=
      (`Assoc [
        ("kind", str (property_kind p));
        ("status", str (feedback_to_string fb));
        ("function", str kf_name);
        ("file", str file_s);
        ("line", int_j line);
        ("user_loc", bool_j is_user);
        ("description", str desc);
      ]) :: !props
  );
  `List (List.rev !props)

let export_eva_ival_for_var req vi : J.t option =
  match Eva.Results.(req |> eval_var vi |> as_ival) with
  | Ok ival ->
    (match Ival.min_and_max ival with
     | Some mn, Some mx ->
       Some (`Assoc [
         ("var", str vi.vname);
         ("vid", int_j vi.vid);
         ("kind", str "int");
         ("min", z_j mn);
         ("max", z_j mx);
       ])
     | _ -> None)
  | Error _ -> None

let export_eva_invariants (user_fns : fundec list) : J.t =
  if not (Eva.Analysis.is_computed ()) then `List []
  else
    let fn_entries =
      List.filter_map (fun fd ->
        let kf = Globals.Functions.get fd.svar in
        if not (Eva.Results.are_available kf) then None
        else
          let int_vars =
            List.filter (fun vi ->
              match (Ast_types.C.unroll vi.vtype).tnode with TInt _ -> true | _ -> false
            ) (fd.sformals @ fd.slocals)
          in
          let start_req = Eva.Results.at_start_of kf in
          let entry_bounds =
            List.filter_map (export_eva_ival_for_var start_req) fd.sformals
          in
          let stmt_bounds =
            List.filter_map (fun st ->
              if not (Eva.Results.is_reachable st) then None
              else
                let req = Eva.Results.before st in
                let bs = List.filter_map (export_eva_ival_for_var req) int_vars in
                Some (`Assoc [
                  ("sid", int_j st.sid);
                  ("reachable", bool_j true);
                  ("bounds", `List bs);
                ])
            ) fd.sallstmts
          in
          let reached = List.length stmt_bounds in
          let total = List.length fd.sallstmts in
          Some (`Assoc [
            ("function", str fd.svar.vname);
            ("reached_stmts", int_j reached);
            ("total_stmts", int_j total);
            ("entry_bounds", `List entry_bounds);
            ("stmt_bounds", `List stmt_bounds);
          ])
      ) user_fns
    in
    `List fn_entries

let export_all (out_path : string) =
  let file = Ast.get () in
  let machdep_j =
    `Assoc [
      ("name", str (Machine.machdep_name ()));
      ("ptr_size", int_j (Machine.Sizeof.ptr ()));
      ("big_endian", bool_j (not (Machine.little_endian ())));
      ("char_signed", bool_j (not (Machine.char_is_unsigned ())));
      ("sizeof_short", int_j (Machine.Sizeof.short ()));
      ("sizeof_int", int_j (Machine.Sizeof.int ()));
      ("sizeof_long", int_j (Machine.Sizeof.long ()));
      ("sizeof_longlong", int_j (Machine.Sizeof.longlong ()));
      ("sizeof_float", int_j (Machine.Sizeof.float ()));
      ("sizeof_double", int_j (Machine.Sizeof.double ()));
      ("alignof_short", int_j (Machine.Alignof.short ()));
      ("alignof_int", int_j (Machine.Alignof.int ()));
      ("alignof_long", int_j (Machine.Alignof.long ()));
      ("alignof_longlong", int_j (Machine.Alignof.longlong ()));
      ("alignof_float", int_j (Machine.Alignof.float ()));
      ("alignof_double", int_j (Machine.Alignof.double ()));
      ("alignof_ptr", int_j (Machine.Alignof.ptr ()));
    ]
  in
  let composites = ref [] in
  let globals = ref [] in
  let functions = ref [] in
  let user_fundecs = ref [] in
  List.iter (fun g ->
    match g with
    | GCompTag (ci, loc) when is_user_loc loc ->
      let fields = Option.value ~default:[] ci.cfields in
      let comp_ty = mk_typ (TComp ci) in
      let fields_j =
        List.map (fun fi ->
          let bit_off =
            try fst (Cil.bitsOffset comp_ty (Field (fi, NoOffset)))
            with _ -> 0
          in
          let is_bf = fi.fbitfield <> None || (bit_off mod 8 <> 0) in
          `Assoc [
            ("name", str fi.fname);
            ("type", export_type fi.ftype);
            ("offset", int_j (bit_off / 8));
            ("is_bitfield", bool_j is_bf);
          ]
        ) fields
      in
      let sz = try Cil.bytesSizeOf comp_ty with _ -> 0 in
      let al = try Cil.bytesAlignOf comp_ty with _ -> 1 in
      composites :=
        (`Assoc [
          ("name", str ci.cname);
          ("is_struct", bool_j ci.cstruct);
          ("packed", bool_j (is_packed_attrs ci.cattr));
          ("sizeof", int_j sz);
          ("alignof", int_j al);
          ("fields", `List fields_j);
        ]) :: !composites
    | GVar (vi, init_info, loc) when is_user_loc loc ->
      let readonly = is_type_const vi.vtype in
      let volatile = is_type_volatile vi.vtype in
      let init_opt =
        match init_info.init with
        | Some (CInit i) -> Some i
        | _ -> None
      in
      globals :=
        (`Assoc [
          ("name", str vi.vname);
          ("type", export_type vi.vtype);
          ("readonly", bool_j readonly);
          ("volatile", bool_j volatile);
          ("init", `List (export_global_init vi.vtype init_opt));
        ]) :: !globals
    | GFun (fd, loc) when is_user_loc loc ->
      user_fundecs := fd :: !user_fundecs;
      let ret_ty =
        match (Ast_types.C.unroll fd.svar.vtype).tnode with
        | TFun (rt, _, _) -> rt
        | _ -> mk_typ TVoid
      in
      let export_var vi =
        `Assoc [
          ("name", str vi.vname);
          ("vid", int_j vi.vid);
          ("temp", bool_j (is_cil_temp vi));
          ("type", export_type vi.vtype);
        ]
      in
      functions :=
        (`Assoc [
          ("name", str fd.svar.vname);
          ("return_type", export_type ret_ty);
          ("params", `List (List.map export_var fd.sformals));
          ("locals", `List (List.map export_var fd.slocals));
          ("body", export_stmt_list fd.sbody.bstmts);
        ]) :: !functions
    | _ -> ()
  ) file.globals;
  let root =
    `Assoc [
      ("machdep", machdep_j);
      ("composites", `List (List.rev !composites));
      ("globals", `List (List.rev !globals));
      ("functions", `List (List.rev !functions));
      ("properties", export_properties ());
      ("eva_invariants", export_eva_invariants (List.rev !user_fundecs));
    ]
  in
  let oc = open_out_bin out_path in
  J.pretty_to_channel oc root;
  output_char oc '\n';
  close_out oc

let () =
  Cmdline.at_normal_exit (fun () ->
    match Sys.getenv_opt "FC_CERTC_EXPORT_JSON" with
    | Some path when path <> "" && Ast.is_computed () -> export_all path
    | _ -> ())
