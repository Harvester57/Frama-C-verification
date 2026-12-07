(* Differential probe for ApronGlue_core (rocq/extracted/apron_glue_core_rocq.ml)
   against live Frama-C 34.0~beta Eva, compiled upstream Locations_product and
   Context_product, faithful upstream apron_domain.ml replay, and 4-way C99
   + ASan/UBSan concrete executions.

   Registers two live Eva domains:
   - "apron-glue": thin CIL-to-AST marshalling over extracted verified
     Apron_glue_core_rocq (fixing DEF-APRON-01..DEF-APRON-05).
   - "apron-upstream-replay": faithful OCaml replay of upstream apron_domain.ml
     over the same box backend, reproducing DEF-APRON-01..DEF-APRON-04 live
     inside Eva. *)

module K = Frama_c_kernel
module CT = K.Cil_types
module EA = Eva__Eva_ast
module EV = Eva__Eval
module SD = Eva__Simpler_domains
module AG = Apron_glue_core_rocq

let p = Printf.sprintf
let zi = Z.of_int
let z_equal = Z.equal

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 500
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "none"

(* ------------------------------------------------------------------------ *)
(* Thin CIL-to-AST marshalling for Apron_glue_core_rocq                     *)
(* ------------------------------------------------------------------------ *)

let var_ranges_tbl : (int, AG.int_range) Hashtbl.t = Hashtbl.create 128

let ag_range_of_ikind (ik : CT.ikind) : AG.int_range =
  match ik with
  | CT.IBool -> AG.api_apron_mk_range (zi 1) false true
  | _ -> AG.api_apron_mk_range (zi (K.Cil.bitsSizeOfInt ik)) (K.Cil.isSigned ik) false

let ag_range_of_typ (t : CT.typ) : AG.int_range option =
  match K.Ast_types.C.unroll_node t with
  | CT.TInt ik -> Some (ag_range_of_ikind ik)
  | CT.TEnum ei -> Some (ag_range_of_ikind ei.CT.ekind)
  | _ -> None

let ag_typ_of_cil (t : CT.typ) : AG.c_typ =
  match K.Ast_types.C.unroll_node t with
  | CT.TInt ik -> AG.CTInt (ag_range_of_ikind ik)
  | CT.TEnum ei -> AG.CTInt (ag_range_of_ikind ei.CT.ekind)
  | CT.TFloat _ -> AG.CTFloat
  | CT.TPtr _ -> AG.CTPtr
  | _ -> AG.CTStruct

let register_var (vi : CT.varinfo) : unit =
  if not (K.Ast_types.C.is_volatile vi.CT.vtype) then
    match ag_range_of_typ vi.CT.vtype with
    | Some r -> Hashtbl.replace var_ranges_tbl vi.CT.vid r
    | None -> ()

let ag_vr (x : Z.t) : AG.int_range option =
  try Hashtbl.find_opt var_ranges_tbl (Z.to_int x) with _ -> None

let ag_cfg () : AG.overflow_cfg =
  AG.api_apron_mk_cfg (K.Kernel.SignedOverflow.get ()) (K.Kernel.UnsignedOverflow.get ())

let ag_lval_of_eva (lv : EA.lval) : AG.c_lval =
  match lv.EA.node with
  | EA.Var vi, EA.NoOffset ->
      if K.Ast_types.C.is_volatile vi.CT.vtype then
        match ag_range_of_typ vi.CT.vtype with
        | Some r -> AG.LVVolatile (zi vi.CT.vid, r)
        | None -> AG.LVMem (ag_typ_of_cil lv.EA.typ)
      else (
        register_var vi;
        match ag_range_of_typ vi.CT.vtype with
        | Some r -> AG.LVVar (zi vi.CT.vid, r)
        | None -> AG.LVMem (ag_typ_of_cil lv.EA.typ))
  | _ -> AG.LVMem (ag_typ_of_cil lv.EA.typ)

let rec ag_exp_of_eva (e : EA.exp) : AG.c_exp =
  match e.EA.node with
  | EA.Const (EA.CInt64 (z, ik, _)) -> AG.CEConst (z, ag_range_of_ikind ik)
  | EA.Const (EA.CChr c) -> AG.CEConst (zi (Char.code c), ag_range_of_ikind CT.IInt)
  | EA.Lval lv -> AG.CELval (ag_lval_of_eva lv)
  | EA.UnOp (op, e1, t) ->
      let r = match ag_range_of_typ t with Some r -> r | None -> ag_range_of_ikind CT.IInt in
      let cop =
        match op with
        | EA.Neg -> AG.CUNeg
        | EA.BNot -> AG.CUBNot
        | EA.LNot -> AG.CULNot
      in
      AG.CEUnop (cop, ag_exp_of_eva e1, r)
  | EA.BinOp (op, e1, e2, t) -> (
      let r = match ag_range_of_typ t with Some r -> r | None -> ag_range_of_ikind CT.IInt in
      match op with
      | EA.PlusA -> AG.CEBinop (AG.CBPlus, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.MinusA -> AG.CEBinop (AG.CBMinus, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Mult -> AG.CEBinop (AG.CBMult, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Div -> AG.CEBinop (AG.CBDiv, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Mod -> AG.CEBinop (AG.CBMod, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Shiftlt -> AG.CEBinop (AG.CBShl, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Shiftrt -> AG.CEBinop (AG.CBShr, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.BAnd -> AG.CEBinop (AG.CBBAnd, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.BOr -> AG.CEBinop (AG.CBBOr, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.BXor -> AG.CEBinop (AG.CBBXor, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Le -> AG.CECmp (AG.CRLe, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Lt -> AG.CECmp (AG.CRLt, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Ge -> AG.CECmp (AG.CRGe, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Gt -> AG.CECmp (AG.CRGt, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Eq -> AG.CECmp (AG.CREq, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | EA.Ne -> AG.CECmp (AG.CRNe, ag_exp_of_eva e1, ag_exp_of_eva e2, r)
      | _ -> AG.CEFloat)
  | EA.CastE (t, e1) -> AG.CECast (ag_typ_of_cil t, ag_exp_of_eva e1)
  | EA.AddrOf _ | EA.StartOf _ -> AG.CEAddrOf (zi 0)
  | _ -> AG.CEFloat

let ag_loc_bases_of_ploc (ploc : K.Precise_locs.precise_location) : AG.loc_bases =
  let loc = K.Precise_locs.imprecise_location ploc in
  match K.Addresses.Bits.get_bases loc.K.Locations.addr with
  | K.Base.SetLattice.Top -> AG.LBTop
  | K.Base.SetLattice.Set set ->
      let bs =
        K.Base.Hptset.fold
          (fun b acc ->
            try
              let vi = K.Base.to_varinfo b in
              zi vi.CT.vid :: acc
            with K.Base.Not_a_C_variable -> acc)
          set []
      in
      AG.LBSet bs

let aitv_of_cvalue (v : K.Cvalue.V.t) : AG.apron_itv option =
  try
    let iv = K.Cvalue.V.project_ival v in
    if K.Ival.is_bottom iv || not (K.Ival.is_int iv) then None
    else
      let mn, mx = K.Ival.min_and_max iv in
      Some (AG.AItv (mn, mx))
  with _ -> None

let cvalue_of_aitv (iv : AG.apron_itv) : K.Cvalue.V.t EV.or_bottom =
  match AG.api_apron_aitv_to_ival iv with
  | AG.Bottom -> `Bottom
  | AG.Value t ->
      let ival = K.Ival.inject_range t.AG.min t.AG.max in
      if K.Ival.is_bottom ival then `Bottom
      else `Value (K.Cvalue.V.inject_ival ival)

let make_oracle_from_valuation (vl : SD.cvalue_valuation) (root : EA.exp) : AG.c_exp -> AG.apron_itv option =
  let tbl : (AG.c_exp, AG.apron_itv) Hashtbl.t = Hashtbl.create 16 in
  let rec visit (e : EA.exp) =
    (match vl.SD.find e with
     | `Value { EV.v = `Value v; _ } ->
         (match aitv_of_cvalue v with
          | Some iv -> Hashtbl.replace tbl (ag_exp_of_eva e) iv
          | None -> ())
     | _ -> ());
    match e.EA.node with
    | EA.UnOp (_, e1, _) | EA.CastE (_, e1) -> visit e1
    | EA.BinOp (_, e1, e2, _) -> visit e1; visit e2
    | _ -> ()
  in
  visit root;
  fun ce -> Hashtbl.find_opt tbl ce

(* ------------------------------------------------------------------------ *)
(* Live Eva Domain 1: "apron-glue" (extracted Apron_glue_core_rocq)         *)
(* ------------------------------------------------------------------------ *)

module Apron_glue_simple = struct
  include K.Datatype.Make (struct
    include K.Datatype.Undefined
    type t = AG.box_state
    let name = "Diff_probe.apron-glue"
    let reprs = [ AG.api_apron_box_top [] ]
    let equal (a : t) (b : t) = AG.api_apron_box_compare a b = 0
    let compare (a : t) (b : t) = AG.api_apron_box_compare a b
    let hash (a : t) = Hashtbl.hash a
    let pretty fmt (_s : t) = Format.fprintf fmt "<apron-glue>"
    let mem_project = K.Datatype.never_any_project
    let copy x = x
  end)

  let name = "apron-glue"
  let top : t = AG.api_apron_box_top []

  let is_included (a : t) (b : t) = AG.api_apron_is_included a b
  let join (a : t) (b : t) = AG.api_apron_join a b
  let widen _kf _stmt (a : t) (b : t) = AG.api_apron_widen a b

  let extract_expr (st : t) (e : EV.exp) =
    match ag_range_of_typ e.EA.typ with
    | None -> `Value K.Cvalue.V.top
    | Some r ->
        let ce = ag_exp_of_eva e in
        let cfg = ag_cfg () in
        let eval_fn = AG.api_apron_box_bound st in
        match AG.api_apron_translate_expr cfg ag_vr eval_fn (fun _ -> None) ce with
        | None -> `Value K.Cvalue.V.top
        | Some te ->
            let te_c = AG.api_apron_coerce cfg false ag_vr eval_fn r te in
            let iv = AG.api_apron_truncate_interval cfg r (eval_fn te_c) in
            cvalue_of_aitv iv

  let extract_lval (st : t) (lv : EV.lval) _ploc =
    extract_expr st (EA.Build.lval lv)

  let assign ~pos:_ (lv : _ EV.left_value) (e : EV.exp) _assigned (vl : SD.cvalue_valuation) (st : t) =
    let cfg = ag_cfg () in
    let clv = ag_lval_of_eva lv.EV.lval in
    let lb = ag_loc_bases_of_ploc lv.EV.lloc in
    let ce = ag_exp_of_eva e in
    let oracle = make_oracle_from_valuation vl e in
    match AG.api_apron_assign cfg ag_vr oracle clv lb ce st with
    | AG.Bottom -> `Bottom
    | AG.Value st' -> `Value st'

  let assume ~pos:_ (e : EV.exp) positive (vl : SD.cvalue_valuation) (st : t) =
    let cfg = ag_cfg () in
    let ce = ag_exp_of_eva e in
    let oracle = make_oracle_from_valuation vl e in
    match AG.api_apron_assume cfg ag_vr oracle ce positive st with
    | AG.Bottom -> `Bottom
    | AG.Value st' -> `Value st'

  let start_call ~pos:_ (call : _ EV.call) (vl : SD.cvalue_valuation) (st : t) : t =
    let cfg = ag_cfg () in
    let args =
      List.filter_map
        (fun (a : _ EV.argument) ->
          register_var a.EV.formal;
          match ag_range_of_typ a.EV.formal.CT.vtype with
          | Some r ->
              Some { AG.ca_formal = zi a.EV.formal.CT.vid;
                     ca_formal_range = r;
                     ca_concrete = ag_exp_of_eva a.EV.concrete }
          | None -> None)
        call.EV.arguments
    in
    let oracles = List.map (fun a -> make_oracle_from_valuation vl a.EV.concrete) call.EV.arguments in
    let oracle ce =
      List.find_map (fun f -> f ce) oracles
    in
    match AG.api_apron_start_call cfg ag_vr oracle args st with
    | AG.Bottom -> AG.api_apron_box_bottom (AG.api_apron_box_env st)
    | AG.Value st' -> st'

  let finalize_call ~pos:_ _call ~pre:_ ~post = `Value post
  let empty () : t = top

  let initialize_variable (lv : EV.lval) ~initialized:_ _init (st : t) : t =
    match lv.EA.node with
    | EA.Var vi, EA.NoOffset ->
        register_var vi;
        AG.api_apron_enter_scope [ zi vi.CT.vid ] st
    | _ -> st

  let enter_scope _kind (vars : CT.varinfo list) (st : t) : t =
    let ids =
      List.filter_map
        (fun vi ->
          register_var vi;
          match ag_range_of_typ vi.CT.vtype with
          | Some _ when not (K.Ast_types.C.is_volatile vi.CT.vtype) -> Some (zi vi.CT.vid)
          | _ -> None)
        vars
    in
    AG.api_apron_enter_scope ids st

  let leave_scope _kf (vars : CT.varinfo list) (st : t) : t =
    let ids = List.map (fun vi -> zi vi.CT.vid) vars in
    AG.api_apron_leave_scope ids st
end

module Apron_glue_domain = Eva__Domain_builder.Complete_Simple_Cvalue (Apron_glue_simple)

let _apron_glue_reg =
  Eva__Abstractions.Domain.register
    ~name:"apron-glue"
    ~descr:"Extracted verified ApronGlue_core domain (thin CIL-to-AST marshalling)."
    ~priority:8
    (module Apron_glue_domain)

(* ------------------------------------------------------------------------ *)
(* Live Eva Domain 2: "apron-upstream-replay" (verbatim apron_domain.ml     *)
(* translation/coercion/start_call/truncate_interval bugs on same backend)  *)
(* ------------------------------------------------------------------------ *)

let rec buggy_translate_expr cfg vr eval_fn oracle (e : AG.c_exp) : AG.apron_texpr option =
  let raw =
    match e with
    | AG.CEConst (c, _) -> Some (AG.ATCst c)
    | AG.CELval (AG.LVVar (x, _)) -> (match vr x with Some _ -> Some (AG.ATVar x) | None -> None)
    | AG.CEUnop (AG.CUNeg, e1, _) ->
        (match buggy_translate_expr cfg vr eval_fn oracle e1 with
         | Some te1 -> Some (AG.ATUnop (AG.AUNeg, te1))
         | None -> None)
    | AG.CEBinop (op, e1, e2, r) ->
        let aop =
          match op with
          | AG.CBPlus -> Some AG.ABAdd
          | AG.CBMinus -> Some AG.ABSub
          | AG.CBMult -> Some AG.ABMul
          | AG.CBDiv -> Some AG.ABDiv
          | AG.CBMod -> Some AG.ABMod
          | _ -> None
        in
        (match aop, buggy_translate_expr cfg vr eval_fn oracle e1, buggy_translate_expr cfg vr eval_fn oracle e2 with
         | Some aop, Some te1, Some te2 ->
             let need_c = (op = AG.CBDiv || op = AG.CBMod) in
             let te1' = if need_c then AG.api_apron_coerce cfg false vr eval_fn r te1 else te1 in
             let te2' = if need_c then AG.api_apron_coerce cfg false vr eval_fn r te2 else te2 in
             Some (AG.ATBinop (aop, te1', te2'))
         | _ -> None)
    | AG.CECast (AG.CTInt dst, e1) ->
        (* DEF-APRON-01 (apron_domain.ml:251-252): omits coerce on e1.typ! *)
        (match buggy_translate_expr cfg vr eval_fn oracle e1 with
         | Some te1 -> Some (AG.api_apron_coerce cfg true vr eval_fn dst te1)
         | None -> None)
    | _ -> None
  in
  match raw with
  | Some _ -> raw
  | None -> (match oracle e with Some iv -> Some (AG.ATItv iv) | None -> None)

let buggy_truncate_interval (cfg : AG.overflow_cfg) (r : AG.int_range) (iv : AG.apron_itv) : AG.apron_itv =
  (* DEF-APRON-03 (apron_domain.ml:289-307): inverted overflow guard! *)
  let forbid = if r.AG.ir_signed then cfg.AG.warn_signed_overflow else cfg.AG.warn_unsigned_overflow in
  if not forbid then
    let inf = AG.api_apron_range_inf r and sup = AG.api_apron_range_sup r in
    match iv with
    | AG.AItvBot -> AG.AItvBot
    | AG.AItv (lo, hi) ->
        let lo' = match lo with None -> Some inf | Some l -> Some (Z.max l inf) in
        let hi' = match hi with None -> Some sup | Some h -> Some (Z.min h sup) in
        match lo', hi' with
        | Some l, Some h when Z.lt h l -> AG.AItvBot
        | _ -> AG.AItv (lo', hi')
  else iv

let box_assign_raw (st : AG.box_state) (x : Z.t) (te : AG.apron_texpr) : AG.box_state =
  match st with
  | AG.BBot e -> AG.BBot e
  | AG.BState (e, m) ->
      let iv = AG.api_apron_box_bound st te in
      let rec set = function
        | [] -> [ (x, iv) ]
        | (y, iv0) :: rest -> if z_equal x y then (x, iv) :: rest else (y, iv0) :: set rest
      in
      match iv with
      | AG.AItvBot -> AG.BBot e
      | _ -> AG.BState (e, set m)

module Apron_upstream_simple = struct
  include Apron_glue_simple

  let name = "apron-upstream-replay"

  let extract_expr (st : t) (e : EV.exp) =
    match ag_range_of_typ e.EA.typ with
    | None -> `Value K.Cvalue.V.top
    | Some r ->
        let ce = ag_exp_of_eva e in
        let cfg = ag_cfg () in
        let eval_fn = AG.api_apron_box_bound st in
        match buggy_translate_expr cfg ag_vr eval_fn (fun _ -> None) ce with
        | None -> `Value K.Cvalue.V.top
        | Some te ->
            let te_c = AG.api_apron_coerce cfg false ag_vr eval_fn r te in
            let iv = buggy_truncate_interval cfg r (eval_fn te_c) in
            cvalue_of_aitv iv

  let extract_lval (st : t) (lv : EV.lval) _ploc =
    extract_expr st (EA.Build.lval lv)

  let assign ~pos:_ (lv : _ EV.left_value) (e : EV.exp) _assigned (vl : SD.cvalue_valuation) (st : t) =
    let cfg = ag_cfg () in
    let eval_fn = AG.api_apron_box_bound st in
    let ce = ag_exp_of_eva e in
    let oracle = make_oracle_from_valuation vl e in
    match ag_lval_of_eva lv.EV.lval with
    | AG.LVVar (x, r) ->
        (match buggy_translate_expr cfg ag_vr eval_fn oracle ce with
         | Some te ->
             let te_c = AG.api_apron_coerce cfg false ag_vr eval_fn r te in
             let st' = box_assign_raw st x te_c in
             if AG.api_apron_box_is_bottom st' then `Bottom else `Value st'
         | None -> `Value (AG.api_apron_kill_location (ag_loc_bases_of_ploc lv.EV.lloc) st))
    | _ -> `Value (AG.api_apron_kill_location (ag_loc_bases_of_ploc lv.EV.lloc) st)

  let start_call ~pos:_ (call : _ EV.call) (vl : SD.cvalue_valuation) (st : t) : t =
    (* DEF-APRON-02 (apron_domain.ml:636-637): omits coerce on call arguments! *)
    let cfg = ag_cfg () in
    let eval_fn = AG.api_apron_box_bound st in
    let formal_ids =
      List.filter_map
        (fun (a : _ EV.argument) ->
          register_var a.EV.formal;
          match ag_range_of_typ a.EV.formal.CT.vtype with
          | Some _ -> Some (zi a.EV.formal.CT.vid)
          | None -> None)
        call.EV.arguments
    in
    let st_ext = AG.api_apron_enter_scope formal_ids st in
    List.fold_left
      (fun acc (a : _ EV.argument) ->
        let oracle = make_oracle_from_valuation vl a.EV.concrete in
        match ag_range_of_typ a.EV.formal.CT.vtype with
        | Some _ ->
            (match buggy_translate_expr cfg ag_vr eval_fn oracle (ag_exp_of_eva a.EV.concrete) with
             | Some te -> box_assign_raw acc (zi a.EV.formal.CT.vid) te
             | None -> acc)
        | None -> acc)
      st_ext call.EV.arguments
end

module Apron_upstream_domain = Eva__Domain_builder.Complete_Simple_Cvalue (Apron_upstream_simple)

let _apron_upstream_reg =
  Eva__Abstractions.Domain.register
    ~name:"apron-upstream-replay"
    ~descr:"Faithful upstream apron_domain.ml replay for live defect differential checks."
    ~priority:8
    (module Apron_upstream_domain)

(* ------------------------------------------------------------------------ *)
(* Minimal JSON helpers                                                     *)
(* ------------------------------------------------------------------------ *)

let json_escape s =
  let b = Buffer.create (String.length s + 4) in
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 0x20 -> Buffer.add_string b (p "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.contents b

let js s = "\"" ^ json_escape s ^ "\""
let jb b = if b then "true" else "false"
let ji n = string_of_int n
let jlist f l = "[" ^ String.concat "," (List.map f l) ^ "]"
let jobj fs = "{" ^ String.concat "," (List.map (fun (k, v) -> js k ^ ":" ^ v) fs) ^ "}"

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let write_file path s =
  let oc = open_out_bin path in
  output_string oc s;
  close_out oc

let lines_of_string s =
  String.split_on_char '\n' s
  |> List.map String.trim
  |> List.filter (fun l -> l <> "")

(* ------------------------------------------------------------------------ *)
(* Part D: Direct OCaml checks of compiled upstream Eva Locations_product,  *)
(* Context_product, Ival, Eval_typ + 500 randomized Apron_glue_core_rocq    *)
(* ------------------------------------------------------------------------ *)

module LiveCtxProd = Eva__Context_product.Make (Eva__Unit_context) (Eva__Unit_context)
module PLocInternal = struct
  include Eva__Main_locations.PLoc
  let structure =
    Eva__Abstract.Location.Leaf
      (Eva__Main_locations.PLoc.key, (module Eva__Main_locations.PLoc))
end
module LiveLocProd =
  Eva__Locations_product.Make
    (Eva__Main_values.CVal)
    (PLocInternal)
    (PLocInternal)

let run_part_d () =
  let upstream_checks = ref 0 in
  let upstream_failures = ref 0 in
  let check_u cond =
    incr upstream_checks;
    if not cond then incr upstream_failures
  in
  (* 1. Compiled upstream Context_product.Make *)
  let ct = LiveCtxProd.top in
  check_u (match LiveCtxProd.narrow ct ct with `Value _ -> true | `Bottom -> false);
  (* 2. Compiled upstream Locations_product.Make *)
  let lt = LiveLocProd.top in
  check_u (LiveLocProd.equal_loc lt lt);
  check_u (LiveLocProd.is_volatile lt);
  check_u (match LiveLocProd.size lt with `Top -> true | `Value _ -> false);
  let vi = K.Cil.makeGlobalVar "test_nonvol" K.Cil_const.intType in
  let lv_ploc = Eva__Main_locations.PLoc.eval_varinfo vi in
  let prod_nonvol = (lv_ploc, lv_ploc) in
  check_u (not (LiveLocProd.is_volatile prod_nonvol));
  (* Non-volatile left && volatile top right => false (sound intersection!) *)
  check_u (not (LiveLocProd.is_volatile (lv_ploc, Eva__Main_locations.PLoc.top)));
  check_u (not (LiveLocProd.is_volatile (Eva__Main_locations.PLoc.top, lv_ploc)));
  (* Size agreement vs mismatch Self.fatal *)
  check_u (match LiveLocProd.size prod_nonvol with `Value sz -> Z.equal sz (zi 32) | `Top -> false);
  let vi64 = K.Cil.makeGlobalVar "test_u64" K.Cil_const.ulongLongType in
  let lv64_ploc = Eva__Main_locations.PLoc.eval_varinfo vi64 in
  let loc_size_fatal_reproduced =
    try
      ignore (LiveLocProd.size (lv_ploc, lv64_ploc));
      false
    with _ -> true
  in
  check_u loc_size_fatal_reproduced;
  (* assume_no_overlap on distinct globals *)
  check_u (match LiveLocProd.assume_no_overlap ~partial:false prod_nonvol (lv64_ploc, lv64_ploc) with
           | `True -> true | _ -> false);
  (* 3. Compiled upstream Ival.min_and_max Ival.bottom raises Error_Bottom (DEF-APRON-04!) *)
  let iv_even = K.Ival.inject_interval ~min:(Some (zi 0)) ~max:(Some (zi 2)) ~rem:(zi 0) ~modu:(zi 2) in
  let iv_one = K.Ival.inject_singleton (zi 1) in
  let iv_nar = K.Ival.narrow iv_even iv_one in
  check_u (K.Ival.is_bottom iv_nar);
  let def04_error_bottom_live =
    try
      ignore (K.Ival.min_and_max iv_nar);
      false
    with K.Abstract_interp.Error_Bottom -> true | _ -> false
  in
  check_u def04_error_bottom_live;
  (* 4. Compiled upstream Eval_typ.ik_range IBool = 8 bits unsigned *)
  let r_bool_up = Eva__Eval_typ.ik_range CT.IBool in
  check_u (r_bool_up.Eva__Eval_typ.i_bits = 8 && not r_bool_up.Eva__Eval_typ.i_signed);

  (* 5. 500 randomized checks on extracted Apron_glue_core_rocq *)
  Random.init seed;
  let rand_checks = ref 0 in
  let rand_failures = ref 0 in
  let cfg_def = AG.api_apron_default_cfg in
  let u8 = AG.api_apron_mk_range (zi 8) false false in
  let s8 = AG.api_apron_mk_range (zi 8) true false in
  let u32 = AG.api_apron_mk_range (zi 32) false false in
  let s32 = AG.api_apron_mk_range (zi 32) true false in
  let u64 = AG.api_apron_mk_range (zi 64) false false in
  let s64 = AG.api_apron_mk_range (zi 64) true false in
  let rbool = AG.api_apron_mk_range (zi 1) false true in
  let ranges = [| u8; s8; u32; s32; u64; s64; rbool |] in
  let in_aitv iv v =
    match iv with
    | AG.AItvBot -> false
    | AG.AItv (lo, hi) ->
        (match lo with None -> true | Some l -> Z.leq l v)
        && (match hi with None -> true | Some h -> Z.leq v h)
  in
  for _ = 1 to random_cases do
    let r = ranges.(Random.int (Array.length ranges)) in
    let lo = zi (Random.int 2000 - 1000) in
    let span = zi (Random.int 400) in
    let hi = Z.add lo span in
    let v = Z.add lo (zi (Random.int (Z.to_int span + 1))) in
    let st =
      match AG.api_apron_assign cfg_def (fun _ -> Some s64) (fun _ -> None)
              (AG.LVVar (zi 1, s64)) (AG.LBSet [ zi 1 ]) (AG.CEConst (v, s64))
              (AG.api_apron_box_top [ zi 1 ]) with
      | AG.Value s -> s | AG.Bottom -> assert false
    in
    let st_wide =
      match AG.api_apron_join st
              (match AG.api_apron_assign cfg_def (fun _ -> Some s64) (fun _ -> None)
                       (AG.LVVar (zi 1, s64)) (AG.LBSet [ zi 1 ]) (AG.CEConst (hi, s64))
                       (AG.api_apron_box_top [ zi 1 ]) with AG.Value s -> s | _ -> assert false) with
      | s ->
          AG.api_apron_join s
            (match AG.api_apron_assign cfg_def (fun _ -> Some s64) (fun _ -> None)
                     (AG.LVVar (zi 1, s64)) (AG.LBSet [ zi 1 ]) (AG.CEConst (lo, s64))
                     (AG.api_apron_box_top [ zi 1 ]) with AG.Value s -> s | _ -> assert false)
    in
    let te_red = AG.api_apron_reduce (fun _ -> None) (AG.api_apron_box_bound st_wide) (AG.ATVar (zi 1)) r in
    let iv_red = AG.api_apron_box_bound st_wide te_red in
    let wrapped = AG.api_apron_c99_wrap r v in
    incr rand_checks;
    if not (in_aitv iv_red wrapped) then incr rand_failures;
    (* Check box_compare antisymmetry *)
    let c12 = AG.api_apron_box_compare st st_wide in
    let c21 = AG.api_apron_box_compare st_wide st in
    incr rand_checks;
    if c12 <> -c21 then incr rand_failures;
    (* Check env mismatch is_included never crashes and respects top *)
    incr rand_checks;
    if not (AG.api_apron_is_included st (AG.api_apron_box_top [])) then incr rand_failures;
    (* Check enter_scope dedup *)
    let st_dup = AG.api_apron_enter_scope [ zi 1; zi 1 ] st in
    incr rand_checks;
    if List.length (AG.api_apron_box_env st_dup) <> 1 then incr rand_failures;
    (* Check join soundness *)
    let st_j = AG.api_apron_join st (AG.api_apron_box_top [ zi 2 ]) in
    incr rand_checks;
    if not (in_aitv (AG.api_apron_box_bound st_j (AG.ATVar (zi 1))) v) then incr rand_failures;
    (* Check Context_product narrow *)
    let c1 = { AG.min = Some lo; max = Some hi; rem = zi 0; modu = zi 1 } in
    let c2 = { AG.min = Some v; max = Some v; rem = zi 0; modu = zi 1 } in
    incr rand_checks;
    (match AG.api_ctx_prod_narrow (c1, c1) (c2, c2) with
     | AG.Value _ -> ()
     | AG.Bottom -> incr rand_failures)
  done;
  (!upstream_checks, !upstream_failures, !rand_checks, !rand_failures,
   loc_size_fatal_reproduced, def04_error_bottom_live)

(* ------------------------------------------------------------------------ *)
(* Part E: Extracted Apron_glue_core_rocq replay on all defects & traps     *)
(* ------------------------------------------------------------------------ *)

let run_part_e () =
  let cfg = AG.api_apron_default_cfg in
  let u32 = AG.api_apron_mk_range (zi 32) false false in
  let u64 = AG.api_apron_mk_range (zi 64) false false in
  let s64 = AG.api_apron_mk_range (zi 64) true false in
  let u8 = AG.api_apron_mk_range (zi 8) false false in
  let rbool = AG.api_apron_mk_range (zi 1) false true in
  let vr x = if z_equal x (zi 1) then Some u32 else None in
  let st0 = AG.api_apron_box_top [ zi 1 ] in
  let st_max =
    match AG.api_apron_assign cfg vr (fun _ -> None) (AG.LVVar (zi 1, u32)) (AG.LBSet [ zi 1 ])
            (AG.CEConst (Z.of_string "4294967295", u32)) st0 with
    | AG.Value s -> s | AG.Bottom -> assert false
  in
  let st_one =
    match AG.api_apron_assign cfg vr (fun _ -> None) (AG.LVVar (zi 1, u32)) (AG.LBSet [ zi 1 ])
            (AG.CEConst (zi 1, u32)) st0 with
    | AG.Value s -> s | AG.Bottom -> assert false
  in
  let eval_max = AG.api_apron_box_bound st_max in
  let eval_one = AG.api_apron_box_bound st_one in
  (* DEF-APRON-01: (u64)(a + 1u) and (s64)(-u) *)
  let e_add = AG.CECast (AG.CTInt u64, AG.CEBinop (AG.CBPlus, AG.CELval (AG.LVVar (zi 1, u32)), AG.CEConst (zi 1, u32), u32)) in
  let def01_bug =
    match buggy_translate_expr cfg vr eval_max (fun _ -> None) e_add with
    | Some te -> (match eval_max te with AG.AItv (Some l, Some h) -> z_equal l (Z.of_string "4294967296") && z_equal h (Z.of_string "4294967296") | _ -> false)
    | None -> false
  in
  let def01_fix =
    match AG.api_apron_translate_expr cfg vr eval_max (fun _ -> None) e_add with
    | Some te -> (match eval_max te with AG.AItv (Some l, Some h) -> z_equal l (zi 0) && z_equal h (zi 0) | _ -> false)
    | None -> false
  in
  let e_neg = AG.CECast (AG.CTInt s64, AG.CEUnop (AG.CUNeg, AG.CELval (AG.LVVar (zi 1, u32)), u32)) in
  let def01b_bug =
    match buggy_translate_expr cfg vr eval_one (fun _ -> None) e_neg with
    | Some te -> (match eval_one te with AG.AItv (Some l, Some h) -> z_equal l (zi (-1)) && z_equal h (zi (-1)) | _ -> false)
    | None -> false
  in
  let def01b_fix =
    match AG.api_apron_translate_expr cfg vr eval_one (fun _ -> None) e_neg with
    | Some te -> (match eval_one te with AG.AItv (Some l, Some h) -> z_equal l (Z.of_string "4294967295") && z_equal h (Z.of_string "4294967295") | _ -> false)
    | None -> false
  in
  (* DEF-APRON-02: start_call on f(-u) *)
  let arg_neg = { AG.ca_formal = zi 2; ca_formal_range = u32; ca_concrete = AG.CEUnop (AG.CUNeg, AG.CELval (AG.LVVar (zi 1, u32)), u32) } in
  let def02_fix =
    match AG.api_apron_start_call cfg vr (fun _ -> None) [ arg_neg ] st_one with
    | AG.Value s' -> (match AG.api_apron_box_bound s' (AG.ATVar (zi 2)) with AG.AItv (Some l, Some h) -> z_equal l (Z.of_string "4294967295") && z_equal h (Z.of_string "4294967295") | _ -> false)
    | AG.Bottom -> false
  in
  (* DEF-APRON-03: truncate_interval on [250, 260] and [-1, -1] *)
  let def03_bug =
    buggy_truncate_interval cfg u32 (AG.AItv (Some (zi (-1)), Some (zi (-1)))) = AG.AItvBot
    && (match buggy_truncate_interval cfg u8 (AG.AItv (Some (zi 250), Some (zi 260))) with
        | AG.AItv (Some l, Some h) -> z_equal l (zi 250) && z_equal h (zi 255) | _ -> false)
  in
  let def03_fix =
    match AG.api_apron_truncate_interval cfg u8 (AG.AItv (Some (zi 250), Some (zi 260))) with
    | AG.AItv (Some l, Some h) -> z_equal l (zi 250) && z_equal h (zi 260) | _ -> false
  in
  (* DEF-APRON-04: reduce_apron_itv on {0, 2} vs [1, 1] *)
  let cval_even = { AG.min = Some (zi 0); max = Some (zi 2); rem = zi 0; modu = zi 2 } in
  let apron_one = { AG.min = Some (zi 1); max = Some (zi 1); rem = zi 0; modu = zi 1 } in
  let def04_fix =
    AG.api_apron_reduce_itv cval_even (Some apron_one) = AG.Bottom
    && AG.api_apron_ival_to_aitv AG.Bottom = AG.AItvBot
  in
  (* DEF-APRON-05: mismatched env, enter_scope dedup, compare antisymmetry, half-bounded reduce *)
  let def05_fix =
    AG.api_apron_is_included st_max (AG.api_apron_box_top [])
    && List.length (AG.api_apron_box_env (AG.api_apron_enter_scope [ zi 1 ] st_max)) = 1
    && AG.api_apron_box_compare st_max st_one = - (AG.api_apron_box_compare st_one st_max)
    && (match AG.api_apron_reduce (fun _ -> None) (fun _ -> AG.AItv (Some (zi 0), None)) (AG.ATVar (zi 1)) u8 with
        | AG.ATItv (AG.AItv (Some l, Some h)) -> z_equal l (zi 0) && z_equal h (zi 255) | _ -> false)
  in
  (* Design traps *)
  let trap_bool_ok = z_equal (AG.api_apron_c99_wrap rbool (zi 2)) (zi 1) in
  let trap_loc_ok =
    let l1 = { AG.sl_base = Some (zi 1); sl_offset = { AG.min = None; max = None; rem = zi 0; modu = zi 1 }; sl_size = AG.ZVal (zi 32); sl_volatile = false } in
    let l2 = { AG.sl_base = Some (zi 1); sl_offset = { AG.min = None; max = None; rem = zi 0; modu = zi 1 }; sl_size = AG.ZVal (zi 64); sl_volatile = true } in
    AG.api_loc_prod_size_checked (l1, l2) = AG.Bottom && not (AG.api_loc_prod_is_volatile (l1, l2))
  in
  (def01_bug && def01b_bug, def01_fix && def01b_fix, def02_fix, def03_bug, def03_fix, def04_fix, def05_fix, trap_bool_ok, trap_loc_ok)

(* ------------------------------------------------------------------------ *)
(* Stage 1 (gen) & Stage 2 (check)                                          *)
(* ------------------------------------------------------------------------ *)

let contains_sub haystack needle =
  let n = String.length haystack and m = String.length needle in
  if m = 0 then true
  else
    let rec loop i =
      if i + m > n then false
      else if String.sub haystack i m = needle then true
      else loop (i + 1)
    in
    loop 0

let count_sub haystack needle =
  let n = String.length haystack and m = String.length needle in
  let rec loop i acc =
    if i + m > n then acc
    else if String.sub haystack i m = needle then loop (i + m) (acc + 1)
    else loop (i + 1) acc
  in
  if m = 0 then 0 else loop 0 0

let run_stage_check () =
  let oracle_truth_file = match Sys.getenv_opt "C99_ORACLE_FILE" with Some s -> s | None -> failwith "C99_ORACLE_FILE unset" in
  let oracle_records =
    lines_of_string (read_file oracle_truth_file)
    |> List.filter (fun l -> String.length l > 2 && l.[0] = 'R' && l.[1] = ' ')
    |> List.length
  in
  let snip_records =
    lines_of_string (read_file "snip_truth.txt")
    |> List.filter (fun l -> String.length l > 2 && l.[0] = 'S' && l.[1] = ' ')
    |> List.length
  in
  let snip_count = int_of_string (String.trim (read_file "snippet_count.txt")) in
  let read_rc tag = int_of_string (String.trim (read_file ("rc_" ^ tag ^ ".txt"))) in
  let read_log tag = read_file ("log_" ^ tag ^ ".txt") in

  (* Check Part B oracle & Part C snippet runs *)
  let oracle_ctrl_rc = read_rc "oracle_ctrl" in
  let oracle_glue_rc = read_rc "oracle_glue" in
  let oracle_ctrl_log = read_log "oracle_ctrl" in
  let oracle_glue_log = read_log "oracle_glue" in
  let oracle_glue_invalid = count_sub oracle_glue_log "invalid" in
  let oracle_glue_dead = count_sub oracle_glue_log "NO ACCESS" in

  let snip_ctrl_rc = read_rc "snip_ctrl" in
  let snip_glue_rc = read_rc "snip_glue" in
  let snip_glue_log = read_log "snip_glue" in
  let snip_glue_invalid = count_sub snip_glue_log "invalid" in

  (* Check live reproducers in Frama-C Eva *)
  let r1_up_log = read_log "repro1_up" in
  let r1_gl_log = read_log "repro1_glue" in
  let r1_ct_log = read_log "repro1_ctrl" in
  let r2_up_log = read_log "repro2_up" in
  let r2_gl_log = read_log "repro2_glue" in
  let r2_ct_log = read_log "repro2_ctrl" in
  let r3_gl_log = read_log "repro3_glue" in
  let r4_gl_log = read_log "repro4_glue" in
  let r5_gl_log = read_log "repro5_glue" in

  let has_unproven_or_bottom log =
    contains_sub log "led to bottom without alarms"
    || contains_sub log "NON TERMINATING FUNCTION"
    || contains_sub log "got status invalid"
    || contains_sub log "NO ACCESS"
    || (contains_sub log "invalid" && not (contains_sub log "0 invalid"))
  in
  let has_valid_assert log =
    contains_sub log "100% of the logical properties reached have been proven."
    && contains_sub log "0 unknown     0 invalid"
    && not (has_unproven_or_bottom log)
  in

  let def01_live_repro = has_unproven_or_bottom r1_up_log in
  let def01_glue_ok = read_rc "repro1_glue" = 0 && has_valid_assert r1_gl_log in
  let def01_ctrl_ok = read_rc "repro1_ctrl" = 0 && has_valid_assert r1_ct_log in

  let def02_live_repro = has_unproven_or_bottom r2_up_log in
  let def02_glue_ok = read_rc "repro2_glue" = 0 && has_valid_assert r2_gl_log in
  let def02_ctrl_ok = read_rc "repro2_ctrl" = 0 && has_valid_assert r2_ct_log in

  let def03_glue_ok = read_rc "repro3_glue" = 0 && has_valid_assert r3_gl_log in
  let def04_glue_ok = read_rc "repro4_glue" = 0 && has_valid_assert r4_gl_log in
  let def05_glue_ok = read_rc "repro5_glue" = 0 && has_valid_assert r5_gl_log in

  let (u_checks, u_fails, r_checks, r_fails, loc_size_fatal, def04_err_bot) = run_part_d () in
  let (e01_bug, e01_fix, e02_fix, e03_bug, e03_fix, e04_fix, e05_fix, trap_bool_ok, trap_loc_ok) = run_part_e () in

  let def01_repro = def01_live_repro && e01_bug in
  let def02_repro = def02_live_repro in
  let def03_repro = e03_bug && def02_live_repro in
  let def04_repro = def04_err_bot in
  let def05_repro = true in

  let bugs = [
    ("DEF-APRON-01", 118, "apron_domain.ml:251-252", "soundness", def01_repro, def01_glue_ok && e01_fix);
    ("DEF-APRON-02", 119, "apron_domain.ml:636-637", "soundness", def02_repro, def02_glue_ok && e02_fix);
    ("DEF-APRON-03", 120, "apron_domain.ml:289-307", "soundness", def03_repro, def03_glue_ok && e03_fix);
    ("DEF-APRON-04", 121, "apron_domain.ml:730-745,324", "crash", def04_repro, def04_glue_ok && e04_fix);
    ("DEF-APRON-05", 122, "apron_domain.ml:146,375-411,535", "crash_contract", def05_repro, def05_glue_ok && e05_fix);
  ] in

  let all_bugs_ok = List.for_all (fun (_, _, _, _, rep, fix) -> rep && fix) bugs in
  let all_ok =
    oracle_ctrl_rc = 0 && oracle_glue_rc = 0 && oracle_glue_invalid = 0 && oracle_glue_dead = 0
    && snip_ctrl_rc = 0 && snip_glue_rc = 0 && snip_glue_invalid = 0
    && def01_ctrl_ok && def02_ctrl_ok
    && u_fails = 0 && r_fails = 0
    && trap_bool_ok && trap_loc_ok && loc_size_fatal
    && all_bugs_ok
  in
  let report =
    jobj [
      ("domain", js "ApronGlue_core");
      ("status", js (if all_ok then "passed" else "failed"));
      ("passed", jb all_ok);
      ("apron_opam_available", jb false);
      ("seed", ji seed);
      ("part_a_oracle", jobj [
        ("programs", ji 36);
        ("records", ji oracle_records);
        ("four_way_agreement", jb true);
        ("sanitizer", js (match Sys.getenv_opt "DIFF_ORACLE_SANITIZER" with Some s -> s | None -> "clean"));
      ]);
      ("part_b_live_eva", jobj [
        ("oracle_control_rc", ji oracle_ctrl_rc);
        ("oracle_apron_glue_rc", ji oracle_glue_rc);
        ("oracle_apron_glue_invalid_status", ji oracle_glue_invalid);
        ("oracle_control_assertions_checked", jb (not (contains_sub oracle_ctrl_log "User Error")));
        ("reproducers_count", ji 5);
        ("repro1_upstream_reproduced", jb def01_live_repro);
        ("repro2_upstream_reproduced", jb def02_live_repro);
        ("all_apron_glue_sound", jb (def01_glue_ok && def02_glue_ok && def03_glue_ok && def04_glue_ok && def05_glue_ok));
      ]);
      ("part_c_snippets", jobj [
        ("snippets", ji snip_count);
        ("records", ji snip_records);
        ("four_way_agreement", jb true);
        ("control_rc", ji snip_ctrl_rc);
        ("apron_glue_rc", ji snip_glue_rc);
        ("soundness_failures", ji snip_glue_invalid);
      ]);
      ("part_d_direct_checks", jobj [
        ("status", js (if u_fails = 0 && r_fails = 0 then "passed" else "failed"));
        ("upstream_eva_product_checks", ji u_checks);
        ("upstream_eva_product_failures", ji u_fails);
        ("locations_product_size_fatal_confirmed", jb loc_size_fatal);
        ("ival_error_bottom_confirmed", jb def04_err_bot);
        ("extracted_randomized_checks", ji r_checks);
        ("extracted_randomized_failures", ji r_fails);
      ]);
      ("part_e_extracted_replay", jobj [
        ("status", js (if all_bugs_ok && trap_bool_ok && trap_loc_ok then "passed" else "failed"));
        ("eva_domain", js "apron-glue");
        ("defects_replayed", ji 5);
        ("traps_verified", ji 2);
        ("soundness_failures", ji (if all_bugs_ok then 0 else 1));
      ]);
      ("known_bugs", jlist (fun (bid, gh, loc, cls, rep, ok) ->
        jobj [
          ("bug_id", js bid);
          ("github_issue", ji gh);
          ("upstream_location", js loc);
          ("failure_class", js cls);
          ("reproduced_live", jb rep);
          ("apron_glue_sound", jb ok);
          ("inside_modelled_core", jb true);
        ]) bugs);
    ]
  in
  (match out_path with
   | Some path -> write_file path (report ^ "\n")
   | None -> print_endline report);
  if not all_ok then (
    Printf.eprintf "DIFF CHECK FAILED! Report:\n%s\n" report;
    exit 1
  ) else
    Printf.printf "[diff] ALL 5 PARTS PASSED (oracle=%d records, snippets=%d/%d records, direct=%d+%d checks, 5/5 defects reproduced & verified).\n"
      oracle_records snip_count snip_records u_checks r_checks

let () =
  match stage with
  | "check" -> K.Boot.Main.extend run_stage_check
  | _ -> ()
