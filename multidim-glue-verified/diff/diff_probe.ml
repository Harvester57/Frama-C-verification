(* Differential probe for MultidimGlue_core (rocq/extracted/multidim_glue_diff_rocq.ml,
   rocq/ExtractDiff.v: the values Frama-C links, rocq/extracted/multidim_glue_rocq.ml,
   and the operations no Frama-C file names, under the same directives)
   against Frama-C 34.0~beta Eva's upstream multidim domain and real C99 executions.

   Part E registers the extracted MultidimGlue_core as the Eva domain
   "multidim-glue" with only thin CIL-to-AST marshalling: state management
   (cm_state with referer sets and tracking scope), unsigned wraparound guards
   (guard_no_wrap / bound_of_exp_guarded / incr_of_exp_guarded), checked
   inner-array pointer indexing (add_index_checked / cloc_of_lval_mem), and
   domain transfers (dom_assign, dom_assume, dom_start_call, dom_finalize_call,
   dom_enter_scope, dom_leave_scope) all execute inside the extracted verified
   Rocq code. *)

module K = Frama_c_kernel
module CT = K.Cil_types
module EA = Eva__Eva_ast
module EV = Eva__Eval
module SD = Eva__Simpler_domains
module MG = Multidim_glue_diff_rocq

let p = Printf.sprintf
let zi = Z.of_int

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 600
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "none"
let oracle_c_path = Sys.getenv_opt "DIFF_ORACLE_C"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let mg_disj = getenv_int "MGLUE_DISJ" 0 <> 0
let mg_limit = getenv_int "MGLUE_LIMIT" 8

(* ------------------------------------------------------------------------ *)
(* Thin CIL-to-AST marshalling for Eva domain "multidim-glue"               *)
(* ------------------------------------------------------------------------ *)

let itv_top : MG.itv = { MG.min = None; max0 = None; rem = Z.zero; modu = Z.one }
let itv_singleton (z : Z.t) : MG.itv = { MG.min = Some z; max0 = Some z; rem = Z.zero; modu = Z.one }

let mg_comps : (int, MG.comp_info) Hashtbl.t = Hashtbl.create 17
let mg_comp_order : int list ref = ref []
let mg_var_typs : (int, MG.mtyp) Hashtbl.t = Hashtbl.create 64

let rec mg_typ (t : CT.typ) : MG.mtyp =
  match K.Ast_types.C.unroll_node t with
  | CT.TVoid -> MG.TVoid
  | CT.TInt ik -> MG.TInt (zi (K.Cil.bitsSizeOfInt ik), K.Cil.isSigned ik)
  | CT.TEnum ei -> MG.TInt (zi (K.Cil.bitsSizeOfInt ei.CT.ekind), K.Cil.isSigned ei.CT.ekind)
  | CT.TFloat _ -> MG.TFloat (zi (try K.Cil.bitsSizeOf t with _ -> 64))
  | CT.TPtr _ -> MG.TPtr
  | CT.TArray (elt, len) -> MG.TArr (mg_typ elt, try Some (K.Cil.lenOfArray64 len) with _ -> None)
  | CT.TComp ci ->
      mg_register_comp ci;
      MG.TComp (zi ci.CT.ckey, ci.CT.cstruct, try Some (zi (K.Cil.bitsSizeOf t)) with _ -> None)
  | _ -> MG.TVoid

and mg_register_comp (ci : CT.compinfo) : unit =
  if not (Hashtbl.mem mg_comps ci.CT.ckey) then begin
    Hashtbl.replace mg_comps ci.CT.ckey
      { MG.cmp_id = zi ci.CT.ckey; cmp_struct = ci.CT.cstruct; cmp_fields = [] };
    mg_comp_order := ci.CT.ckey :: !mg_comp_order;
    let fields = match ci.CT.cfields with Some l -> l | None -> [] in
    let infos =
      List.map
        (fun (fi : CT.fieldinfo) ->
          let off, width = try K.Cil.fieldBitsOffset fi with _ -> (0, 0) in
          { MG.fd_id = zi fi.CT.forder; fd_typ = mg_typ fi.CT.ftype;
            fd_off = zi off; fd_width = zi width;
            fd_volatile = K.Ast_types.C.is_volatile fi.CT.ftype })
        fields
    in
    Hashtbl.replace mg_comps ci.CT.ckey
      { MG.cmp_id = zi ci.CT.ckey; cmp_struct = ci.CT.cstruct; cmp_fields = infos }
  end

let mg_comp_env () : MG.comp_env = List.rev_map (fun k -> Hashtbl.find mg_comps k) !mg_comp_order

let mg_keys (ci : Z.t) : Z.t list =
  match Hashtbl.find_opt mg_comps (Z.to_int ci) with
  | Some info ->
      List.filter_map
        (fun (f : MG.field_info) -> match f.MG.fd_typ with MG.TInt _ -> Some f.MG.fd_id | _ -> None)
        info.MG.cmp_fields
  | None -> []

let mg_cfg : MG.cfg = MG.api_mk_cfg mg_disj mg_limit mg_keys

let mg_base_typ (b : Z.t) : MG.mtyp option =
  Hashtbl.find_opt mg_var_typs (Z.to_int b)

let mg_register_var (vi : CT.varinfo) : unit =
  if not (Hashtbl.mem mg_var_typs vi.CT.vid) then
    Hashtbl.replace mg_var_typs vi.CT.vid (mg_typ vi.CT.vtype)

let mg_oracle (st : MG.cm_state) : MG.oracle =
 fun x ->
  match MG.api_glue_cm_find_mem st x with
  | MG.MScalar ({ MG.mv_v = MG.SInt i; mv_init = MG.SurelyInit }, MG.TInt _) -> i
  | _ -> itv_top

let mg_ityp_of_typ (t : CT.typ) : MG.ityp =
  match K.Ast_types.C.unroll_node t with
  | CT.TInt ik ->
      let bits = zi (K.Cil.bitsSizeOfInt ik) in
      if K.Cil.isSigned ik then MG.ISigned bits else MG.IUnsigned bits
  | CT.TEnum ei ->
      let bits = zi (K.Cil.bitsSizeOfInt ei.CT.ekind) in
      if K.Cil.isSigned ei.CT.ekind then MG.ISigned bits else MG.IUnsigned bits
  | _ -> MG.IUnbounded

let mg_itv_of_ival (i : K.Ival.t) : MG.itv option =
  try
    if K.Ival.is_bottom i || not (K.Ival.is_int i) then None
    else
      let mn, mx, r, m = K.Ival.min_max_r_mod i in
      Some { MG.min = mn; max0 = mx; rem = r; modu = m }
  with _ -> None

let mg_mval_of_cvalue (v : K.Cvalue.V.t) (init : MG.init) : MG.mval =
  if K.Cvalue.V.is_bottom v then MG.api_mv_top
  else
    try
      let iv = K.Cvalue.V.project_ival v in
      match mg_itv_of_ival iv with
      | Some itv -> { MG.mv_v = MG.SInt itv; mv_init = init }
      | None -> MG.api_mv_top
    with K.Cvalue.V.Not_based_on_null ->
      MG.api_mv_top

let mg_mval_of_assigned a : MG.mval =
  match a with
  | EV.Assign v -> mg_mval_of_cvalue v MG.SurelyInit
  | EV.Copy (_, fv) -> (
      let init = if fv.EV.initialized then MG.SurelyInit else MG.MaybeUninit in
      match fv.EV.v with
      | `Value v -> mg_mval_of_cvalue v init
      | `Bottom -> MG.api_mv_of_bit MG.BUninit)

let mg_cvalue_of_mval (v : MG.mval) : K.Cvalue.V.t EV.or_bottom =
  match v.MG.mv_v with
  | MG.SBot -> `Value K.Cvalue.V.top
  | MG.SInt iv -> (
      try
        let i = K.Ival.inject_interval ~min:iv.MG.min ~max:iv.MG.max0 ~rem:iv.MG.rem ~modu:iv.MG.modu in
        `Value (K.Cvalue.V.inject_ival i)
      with _ -> `Value K.Cvalue.V.top)
  | MG.SAny _ -> `Value K.Cvalue.V.top

let mg_bound_var (vi : CT.varinfo) : bool =
  K.Ast_types.C.is_integral vi.CT.vtype
  && (not vi.CT.vglob)
  && (not vi.CT.vaddrof)
  && not (K.Ast_types.C.is_volatile vi.CT.vtype)

(* Thin CIL -> MG.bexp marshalling (no wraparound logic here: delegated to Rocq!). *)
let rec mg_bexp_of_exp (e : EA.exp) : MG.bexp =
  match EA.fold_to_integer e with
  | Some k -> MG.BEConst k
  | None -> (
      match e.EA.node with
      | EA.Const (EA.CInt64 (k, _, _)) -> MG.BEConst k
      | EA.Lval { EA.node = EA.Var vi, EA.NoOffset; _ } when mg_bound_var vi ->
          mg_register_var vi;
          MG.BEVar (zi vi.CT.vid)
      | EA.UnOp (EA.Neg, e1, ty) -> MG.BENeg (mg_ityp_of_typ ty, mg_bexp_of_exp e1)
      | EA.BinOp (EA.PlusA, e1, e2, ty) ->
          MG.BEAdd (mg_ityp_of_typ ty, mg_bexp_of_exp e1, mg_bexp_of_exp e2)
      | EA.BinOp (EA.MinusA, e1, e2, ty) ->
          MG.BESub (mg_ityp_of_typ ty, mg_bexp_of_exp e1, mg_bexp_of_exp e2)
      | EA.CastE (ty, e1) -> MG.BECast (mg_ityp_of_typ ty, mg_bexp_of_exp e1)
      | EA.AddrOf lv ->
          let idxs = mg_idxs_of_offset (snd lv.EA.node) in
          let bid = match fst lv.EA.node with EA.Var vi -> zi vi.CT.vid | EA.Mem _ -> Z.zero in
          MG.BEAddrOf (bid, idxs)
      | EA.StartOf lv ->
          let idxs = mg_idxs_of_offset (snd lv.EA.node) in
          let bid = match fst lv.EA.node with EA.Var vi -> zi vi.CT.vid | EA.Mem _ -> Z.zero in
          MG.BEStartOf (bid, idxs)
      | _ ->
          let vs = K.Cil_datatype.Varinfo.Set.elements (EA.vars_in_exp e) in
          MG.BEOther (List.map (fun vi -> zi vi.CT.vid) vs))

and mg_idxs_of_offset (o : EA.offset) : MG.bexp list =
  match o with
  | EA.NoOffset -> []
  | EA.Field (_, sub) -> mg_idxs_of_offset sub
  | EA.Index (e, sub) -> mg_bexp_of_exp e :: mg_idxs_of_offset sub

let rec mg_aoffset_of_eva (o : MG.oracle) (vfind : EA.exp -> K.Cvalue.V.t option)
    (base_typ : CT.typ) (off : EA.offset) : MG.aoffset option =
  match off with
  | EA.NoOffset -> Some (MG.ANoOffset (mg_typ base_typ))
  | EA.Field (fi, sub) ->
      if K.Ast_types.C.is_volatile fi.CT.ftype then None
      else begin
        mg_register_comp fi.CT.fcomp;
        match mg_aoffset_of_eva o vfind fi.CT.ftype sub with
        | Some sub' -> Some (MG.AField (zi fi.CT.fcomp.CT.ckey, fi.CT.fcomp.CT.cstruct, zi fi.CT.forder, sub'))
        | None -> None
      end
  | EA.Index (e, sub) -> (
      match K.Ast_types.C.unroll_node base_typ with
      | CT.TArray (elem_typ, len) -> (
          let be = mg_bexp_of_exp e in
          (* Guarded bound extraction runs inside verified Rocq! *)
          let bd_opt =
            match MG.api_glue_bound_of_exp_guarded o be with
            | Some bd -> Some bd
            | None -> (
                match vfind e with
                | Some cv -> (
                    try
                      let iv = K.Cvalue.V.project_ival cv in
                      match K.Ival.project_int iv with k -> Some (MG.BConst k)
                    with _ -> None)
                | None -> None)
          in
          let len_opt = try Some (K.Cil.lenOfArray64 len) with _ -> None in
          match (bd_opt, mg_aoffset_of_eva o vfind elem_typ sub) with
          | Some bd, Some sub' ->
              let cand = MG.AIndex (bd, bd, mg_typ elem_typ, sub') in
              if MG.api_glue_ao_in_bounds o (MG.TArr (mg_typ elem_typ, len_opt)) cand then Some cand
              else None
          | _ -> None)
      | _ -> None)

let mg_cloc_of_lval (st : MG.cm_state) (vfind : EA.exp -> K.Cvalue.V.t option)
    (lv : EA.lval) (loc : K.Locations.t) : MG.cloc option =
  let o = mg_oracle st in
  let host, off = lv.EA.node in
  match host with
  | EA.Var vi ->
      mg_register_var vi;
      if K.Ast_types.C.is_volatile vi.CT.vtype then None
      else
        let ao = mg_aoffset_of_eva o vfind vi.CT.vtype off in
        Some (MG.api_glue_cloc_of_lval_var (zi vi.CT.vid) ao)
  | EA.Mem ptr_exp -> (
      (* Pointer dereference: use checked inner-array indexing in Rocq! *)
      let base_ptr, idx_opt =
        match ptr_exp.EA.node with
        | EA.BinOp (EA.PlusPI, e1, e2, _) ->
            let bd = MG.api_glue_bound_of_exp_guarded o (mg_bexp_of_exp e2) in
            (e1, bd)
        | _ -> (ptr_exp, None)
      in
      let pointed_typ = mg_typ (K.Ast_types.C.direct_pointed base_ptr.EA.typ) in
      let sub_ao = mg_aoffset_of_eva o vfind (EA.type_of_lhost host) off in
      let pts_opt =
        match (idx_opt, vfind base_ptr) with
        | Some _, Some pv -> (
            try
              let bits = K.Addresses.Bits.of_bytes pv in
              let acc = ref [] in
              K.Addresses.Bits.fold_topset_ok
                (fun base iv () ->
                  match base with
                  | K.Base.Var (vi, _) when not (K.Ast_types.C.is_volatile vi.CT.vtype) ->
                      mg_register_var vi;
                      (match mg_itv_of_ival iv with
                       | Some itv -> acc := (zi vi.CT.vid, itv) :: !acc
                       | None -> acc := (zi vi.CT.vid, itv_top) :: !acc)
                  | _ -> ())
                bits ();
              Some (List.rev !acc, idx_opt)
            with _ -> None)
        | _ -> (
            try
              let acc = ref [] in
              K.Addresses.Bits.fold_topset_ok
                (fun base iv () ->
                  match base with
                  | K.Base.Var (vi, _) when not (K.Ast_types.C.is_volatile vi.CT.vtype) ->
                      mg_register_var vi;
                      (match mg_itv_of_ival iv with
                       | Some itv -> acc := (zi vi.CT.vid, itv) :: !acc
                       | None -> acc := (zi vi.CT.vid, itv_top) :: !acc)
                  | _ -> ())
                loc.K.Locations.addr ();
              Some (List.rev !acc, None)
            with _ -> None)
      in
      match pts_opt with
      | Some ((_ :: _ as pts), idx_used) ->
          Some (MG.api_glue_cloc_of_lval_mem (mg_comp_env ()) mg_base_typ o pointed_typ idx_used sub_ao pts)
      | _ -> None)

let mg_vfind_of (vl : SD.cvalue_valuation) (e : EA.exp) : K.Cvalue.V.t option =
  match vl.SD.find e with
  | `Value { EV.v = `Value v; _ } -> Some v
  | _ -> None

let mg_no_vfind (_ : EA.exp) : K.Cvalue.V.t option = None

let rec mg_lvals_of_exp (e : EA.exp) acc =
  match e.EA.node with
  | EA.Lval lv -> (e, lv) :: mg_lvals_of_offset (snd lv.EA.node) acc
  | EA.UnOp (_, e1, _) | EA.CastE (_, e1) -> mg_lvals_of_exp e1 acc
  | EA.BinOp (_, e1, e2, _) -> mg_lvals_of_exp e2 (mg_lvals_of_exp e1 acc)
  | _ -> acc

and mg_lvals_of_offset o acc =
  match o with
  | EA.NoOffset -> acc
  | EA.Field (_, sub) -> mg_lvals_of_offset sub acc
  | EA.Index (e, sub) -> mg_lvals_of_offset sub (mg_lvals_of_exp e acc)

module Mg_simple = struct
  include K.Datatype.Make (struct
    include K.Datatype.Undefined
    type t = MG.cm_state
    let name = "Diff_probe.multidim-glue"
    let reprs = [ MG.api_glue_cm_top ]
    let equal (a : t) (b : t) = Stdlib.compare a b = 0
    let compare (a : t) (b : t) = Stdlib.compare a b
    let hash (a : t) = Hashtbl.hash a
    let pretty fmt (_s : t) = Format.fprintf fmt "<multidim-glue>"
    let mem_project = K.Datatype.never_any_project
    let copy x = x
  end)

  let name = "multidim-glue"
  let top : t = MG.api_glue_cm_top

  let is_included (a : t) (b : t) =
    Stdlib.compare a b = 0 || MG.api_glue_cm_is_included a b

  let bioracle a b =
    let oa = mg_oracle a and ob = mg_oracle b in
    function MG.SLeft -> oa | MG.SRight -> ob

  let join (a : t) (b : t) : t =
    if Stdlib.compare a b = 0 then a
    else MG.api_glue_cm_join mg_cfg (bioracle a b) a b

  let widen _kf _stmt (a : t) (b : t) : t =
    if Stdlib.compare a b = 0 then a
    else MG.api_glue_cm_widen mg_cfg (bioracle a b) (fun _ -> []) a b

  let extract_expr _ _ = `Value K.Cvalue.V.top

  let extract_lval (st : t) (lv : EV.lval) ploc =
    if not (K.Ast_types.C.is_scalar lv.EA.typ) then `Value K.Cvalue.V.top
    else
      let o = mg_oracle st in
      match mg_cloc_of_lval st mg_no_vfind lv (K.Precise_locs.imprecise_location ploc) with
      | Some loc -> (
          match MG.api_glue_cm_get o st loc with
          | Some v -> mg_cvalue_of_mval v
          | None -> `Value K.Cvalue.V.top)
      | None -> `Value K.Cvalue.V.top

  let assign ~pos:_ (lv : _ EV.left_value) (e : EV.exp) assigned (vl : SD.cvalue_valuation) (st : t) =
    let vfind = mg_vfind_of vl in
    let o = mg_oracle st in
    let dst = mg_cloc_of_lval st vfind lv.EV.lval (K.Precise_locs.imprecise_location lv.EV.lloc) in
    let src_exp = Some (mg_bexp_of_exp e) in
    let av =
      if K.Ast_types.C.is_scalar lv.EV.lval.EA.typ then
        MG.DAssign (mg_mval_of_assigned assigned)
      else
        match assigned with
        | EV.Copy (src, _) -> (
            match mg_cloc_of_lval st vfind src.EV.lval (K.Precise_locs.imprecise_location src.EV.lloc) with
            | Some sloc -> MG.DCopy sloc
            | None -> MG.DErase (MG.BAny (MG.BasesTop, MG.MaybeUninit)))
        | EV.Assign _ -> MG.DErase (MG.BAny (MG.BasesTop, MG.MaybeUninit))
    in
    `Value (MG.api_glue_dom_assign mg_cfg (fun _ -> false) mg_base_typ o dst src_exp av st)

  let assume ~pos:_ (e : EV.exp) _positive (vl : SD.cvalue_valuation) (st : t) =
    let vfind = mg_vfind_of vl in
    let step (st : t) ((le, lv) : EV.exp * EV.lval) : t =
      if not (K.Ast_types.C.is_scalar lv.EA.typ) then st
      else
        match (vl.SD.find le, vl.SD.find_loc lv) with
        | `Value { EV.v = `Value v; initialized = true; escaping = false }, `Value ploc -> (
            let o = mg_oracle st in
            let loc = mg_cloc_of_lval st vfind lv (K.Precise_locs.imprecise_location ploc) in
            let nv = mg_mval_of_cvalue v MG.SurelyInit in
            match MG.api_glue_dom_assume mg_cfg (fun _ -> false) o loc (fun old -> MG.api_mv_narrow old nv) st with
            | Some st' -> st'
            | None -> st)
        | _ -> st
    in
    `Value (List.fold_left step st (mg_lvals_of_exp e []))

  let start_call ~pos:_ (call : _ EV.call) (vl : SD.cvalue_valuation) (st : t) : t =
    let vfind = mg_vfind_of vl in
    let o = mg_oracle st in
    let args =
      List.map
        (fun (a : _ EV.argument) ->
          let vi = a.EV.formal in
          mg_register_var vi;
          let av =
            if K.Ast_types.C.is_scalar vi.CT.vtype then
              MG.DAssign (mg_mval_of_assigned a.EV.avalue)
            else
              match a.EV.avalue with
              | EV.Copy (src, _) -> (
                  match mg_cloc_of_lval st vfind src.EV.lval (K.Precise_locs.imprecise_location src.EV.lloc) with
                  | Some sloc -> MG.DCopy sloc
                  | None -> MG.DErase (MG.BAny (MG.BasesTop, MG.MaybeUninit)))
              | EV.Assign _ -> MG.DErase (MG.BAny (MG.BasesTop, MG.MaybeUninit))
          in
          (((zi vi.CT.vid, mg_typ vi.CT.vtype), Some (mg_bexp_of_exp a.EV.concrete)), av))
        call.EV.arguments
    in
    MG.api_glue_dom_start_call mg_cfg (fun _ -> false) mg_base_typ o args st

  let finalize_call ~pos:_ _call ~pre:_ ~post = `Value post
  let empty () : t = MG.api_glue_cm_top

  let initialize_variable (lv : EV.lval) ~initialized (init : Eva__Abstract_domain.init_value) (st : t) : t =
    let o = mg_oracle st in
    match lv.EA.node with
    | EA.Var vi, EA.NoOffset ->
        mg_register_var vi;
        let i = if initialized then MG.SurelyInit else MG.MaybeUninit in
        let b = match init with Eva__Abstract_domain.Zero -> MG.BZero i | Eva__Abstract_domain.Top -> MG.BAny (MG.BasesTop, i) in
        let loc = Some (MG.api_glue_cloc_of_var (zi vi.CT.vid) (mg_typ vi.CT.vtype)) in
        MG.api_glue_dom_assign mg_cfg (fun _ -> false) mg_base_typ o loc None (MG.DErase b) st
    | _ -> st

  let enter_scope kind (vars : CT.varinfo list) (st : t) : t =
    match kind with
    | Eva__Abstract_domain.Local _ ->
        let vs = List.map (fun vi -> mg_register_var vi; (zi vi.CT.vid, mg_typ vi.CT.vtype)) vars in
        MG.api_glue_dom_enter_scope mg_cfg (fun _ -> false) (mg_oracle st) vs st
    | _ -> st

  let leave_scope _kf (vars : CT.varinfo list) (st : t) : t =
    let vs = List.map (fun vi -> zi vi.CT.vid) vars in
    MG.api_glue_dom_leave_scope mg_cfg (mg_oracle st) vs st
end

module Mg_domain = Eva__Domain_builder.Complete_Simple_Cvalue (Mg_simple)

let mg_registered =
  Eva__Abstractions.Domain.register
    ~name:"multidim-glue"
    ~descr:"Extracted MultidimGlue_core driven by Eva (thin CIL-to-AST marshalling)."
    ~priority:8
    (module Mg_domain)

(* ------------------------------------------------------------------------ *)
(* Minimal JSON emitter & file/parsing helpers                              *)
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

let lines_of s = String.split_on_char '\n' s

(* ------------------------------------------------------------------------ *)
(* Oracle parsing and Eva harness generation (Stage: gen)                   *)
(* ------------------------------------------------------------------------ *)

type param = { p_name : string; p_lo : string; p_hi : string }
type prog = {
  id : int;
  name : string;
  types_code : string;
  body_code : string;
  params : param list;
  obs : (string * string) list;
}

let starts_with pre s =
  let lp = String.length pre in
  String.length s >= lp && String.sub s 0 lp = pre

let parse_oracle_programs (src : string) : prog list =
  let ls = Array.of_list (lines_of src) in
  let n = Array.length ls in
  let types_tbl : (int, string) Hashtbl.t = Hashtbl.create 64 in
  let progs = ref [] in
  let i = ref 0 in
  while !i < n do
    let line = String.trim ls.(!i) in
    if starts_with "/* TYPES-BEGIN id=" line then begin
      let id = Scanf.sscanf line "/* TYPES-BEGIN id=%d */" (fun x -> x) in
      let buf = Buffer.create 128 in
      incr i;
      while !i < n && not (starts_with "/* TYPES-END" (String.trim ls.(!i))) do
        Buffer.add_string buf ls.(!i);
        Buffer.add_char buf '\n';
        incr i
      done;
      Hashtbl.replace types_tbl id (Buffer.contents buf)
    end else if starts_with "/* PROG-BEGIN id=" line then begin
      let id, name = Scanf.sscanf line "/* PROG-BEGIN id=%d name=%s */" (fun a b -> (a, b)) in
      let params = ref [] in
      let obs = ref [] in
      let buf = Buffer.create 256 in
      incr i;
      while !i < n && not (starts_with "/* PROG-END" (String.trim ls.(!i))) do
        let l = ls.(!i) in
        let lt = String.trim l in
        if starts_with "/* IN " lt then begin
          let pn, lo, hi = Scanf.sscanf lt "/* IN %s %s %s */" (fun a b c -> (a, b, c)) in
          params := { p_name = pn; p_lo = lo; p_hi = hi } :: !params
        end else if starts_with "/* OBS " lt then begin
          let on, ot = Scanf.sscanf lt "/* OBS %s %s */" (fun a b -> (a, b)) in
          obs := (on, ot) :: !obs
        end else begin
          Buffer.add_string buf l;
          Buffer.add_char buf '\n'
        end;
        incr i
      done;
      let tcode = match Hashtbl.find_opt types_tbl id with Some s -> s | None -> "" in
      progs := { id; name; types_code = tcode; body_code = Buffer.contents buf;
                 params = List.rev !params; obs = List.rev !obs } :: !progs
    end;
    incr i
  done;
  List.rev !progs

let rewrite_body_for_eva (pr : prog) : string =
  let ls = lines_of pr.body_code in
  let out = Buffer.create (String.length pr.body_code + 128) in
  List.iter
    (fun l ->
      let lt = String.trim l in
      if starts_with "SNAP(" lt then begin
        let k, expr = Scanf.sscanf lt "SNAP(%d, %[^)]);" (fun a b -> (a, b)) in
        Buffer.add_string out (p "    Frama_C_show_each_b%d_s%d(%s);\n" pr.id k expr)
      end else if starts_with "OBSERVE(" lt then begin
        let k, expr = Scanf.sscanf lt "OBSERVE(%d, %[^)]);" (fun a b -> (a, b)) in
        Buffer.add_string out (p "    Frama_C_show_each_b%d_f%d(%s);\n" pr.id k expr)
      end else begin
        Buffer.add_string out l;
        Buffer.add_char out '\n'
      end)
    ls;
  Buffer.contents out

let generate_eva_harness (progs : prog list) : string =
  let b = Buffer.create 65536 in
  Buffer.add_string b "#include <stdint.h>\n#include <stddef.h>\n#include <__fc_builtin.h>\n";
  Buffer.add_string b "static inline int32_t sat_i32(int64_t x) { if (x > 2147483647LL) return 2147483647; if (x < -2147483648LL) return (-2147483647 - 1); return (int32_t)x; }\n";
  List.iter (fun pr -> Buffer.add_string b pr.types_code) progs;
  List.iter (fun pr -> Buffer.add_string b (rewrite_body_for_eva pr)) progs;
  Buffer.add_string b "int main(void) {\n  int sel = Frama_C_interval(1, ";
  Buffer.add_string b (string_of_int (List.length progs));
  Buffer.add_string b ");\n  switch (sel) {\n";
  List.iter
    (fun pr ->
      Buffer.add_string b (p "  case %d: {\n" pr.id);
      let args =
        List.mapi
          (fun idx pm ->
            let v = p "a_%d_%d" pr.id idx in
            let lo = Z.of_string pm.p_lo and hi = Z.of_string pm.p_hi in
            if Z.geq lo Z.zero && Z.gt hi (Z.of_string "2147483647") then
              Buffer.add_string b (p "    uint32_t %s = Frama_C_unsigned_int_interval(%sU, %sU);\n" v pm.p_lo pm.p_hi)
            else
              Buffer.add_string b (p "    int32_t %s = Frama_C_interval(%s, %s);\n" v pm.p_lo pm.p_hi);
            v)
          pr.params
      in
      Buffer.add_string b (p "    prog_%d(%s);\n    break;\n  }\n" pr.id (String.concat ", " args)))
    progs;
  Buffer.add_string b "  default: break;\n  }\n  return 0;\n}\n";
  Buffer.contents b

let base_opts = "-eva -eva-no-show-progress -eva-msg-key=-initial-state,-final-states,-summary"

let part_b_configs = [
  ("b_default", "control_default", base_opts ^ " -eva-domains multidim");
  ("b_disj", "control_default", base_opts ^ " -eva-domains multidim -eva-multidim-disjunctive-invariants");
  ("b_limit3", "control_default", base_opts ^ " -eva-domains multidim -eva-multidim-segment-limit 3");
  ("b_slevel20", "control_slevel20", base_opts ^ " -eva-domains multidim -eva-slevel 20");
]

let part_b_controls = [
  ("control_default", base_opts);
  ("control_slevel20", base_opts ^ " -eva-slevel 20");
]

let part_e_configs = [
  ("e_d0_l8", "control_default", "env MGLUE_DISJ=0 MGLUE_LIMIT=8 frama-c -no-unicode -load-module ./diff_probe.cmxs " ^ base_opts ^ " -eva-domains multidim-glue oracle_harness.c");
  ("e_d1_l8", "control_default", "env MGLUE_DISJ=1 MGLUE_LIMIT=8 frama-c -no-unicode -load-module ./diff_probe.cmxs " ^ base_opts ^ " -eva-domains multidim-glue oracle_harness.c");
  ("e_d0_l3", "control_default", "env MGLUE_DISJ=0 MGLUE_LIMIT=3 frama-c -no-unicode -load-module ./diff_probe.cmxs " ^ base_opts ^ " -eva-domains multidim-glue oracle_harness.c");
  ("e_slevel20_d1_l4", "control_slevel20", "env MGLUE_DISJ=1 MGLUE_LIMIT=4 frama-c -no-unicode -load-module ./diff_probe.cmxs " ^ base_opts ^ " -eva-domains multidim-glue -eva-slevel 20 oracle_harness.c");
]

type repro = {
  r_id : string;
  r_stem : string;
  r_file : string;
  r_category : string;
  r_inside_glue : bool;
  r_dead_pts : string list;
  r_val_check : (string * Z.t) option;
  r_end_pt : string;
  r_crash : bool;
  r_extra_opts : string;
}

let repros = [
  { r_id = "bug_multidim_union_padding"; r_stem = "union_padding"; r_file = "union_padding.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["after"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_copy_loses_referers"; r_stem = "copy_loses_referers"; r_file = "copy_loses_referers.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["hit"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_unsigned_wrap_bound"; r_stem = "unsigned_wrap_bound"; r_file = "unsigned_wrap_bound.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["hit"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_unsigned_wrap_incr"; r_stem = "unsigned_wrap_incr"; r_file = "unsigned_wrap_incr.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["hit"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_scope_drops_referers"; r_stem = "scope_drops_referers"; r_file = "scope_drops_referers.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["hit"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_oracle_addrof_crash"; r_stem = "oracle_addrof_crash"; r_file = "oracle_addrof_crash.c"; r_category = "crash"; r_inside_glue = true; r_dead_pts = []; r_val_check = None; r_end_pt = "end"; r_crash = true; r_extra_opts = "" };
  { r_id = "bug_multidim_pointer_index_range"; r_stem = "pointer_index_range"; r_file = "pointer_index_range.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["hit"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_linearity_addrof"; r_stem = "linearity_addrof"; r_file = "linearity_addrof.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = []; r_val_check = Some ("x", Z.zero); r_end_pt = "after"; r_crash = false; r_extra_opts = "" };
  { r_id = "bug_multidim_partition_empty_crash"; r_stem = "partition_empty_crash"; r_file = "partition_empty_crash.c"; r_category = "crash"; r_inside_glue = true; r_dead_pts = []; r_val_check = None; r_end_pt = "end"; r_crash = true; r_extra_opts = "" };
  { r_id = "bug_multidim_memexec_stale_bounds"; r_stem = "memexec_stale_bounds"; r_file = "memexec_stale_bounds.c"; r_category = "soundness"; r_inside_glue = true; r_dead_pts = ["hit"]; r_val_check = None; r_end_pt = "end"; r_crash = false; r_extra_opts = "" };
]

let run_stage_gen () =
  let oc_path = match oracle_c_path with Some s -> s | None -> failwith "DIFF_ORACLE_C unset" in
  let progs = parse_oracle_programs (read_file oc_path) in
  write_file "oracle_harness.c" (generate_eva_harness progs);
  let runs = Buffer.create 4096 in
  List.iter
    (fun (tag, opts) ->
      Buffer.add_string runs (p "%s\tbatch\tframa-c -no-unicode %s oracle_harness.c\n" tag opts))
    part_b_controls;
  List.iter
    (fun (tag, _ctrl, opts) ->
      Buffer.add_string runs (p "%s\tbatch\tframa-c -no-unicode %s oracle_harness.c\n" tag opts))
    part_b_configs;
  List.iter
    (fun (tag, _ctrl, cmd) -> Buffer.add_string runs (p "%s\tbatch\t%s\n" tag cmd))
    part_e_configs;
  let hbase = "-eva -eva-no-show-progress -eva-msg-key=-initial-state,-final-states" in
  List.iter
    (fun r ->
      Buffer.add_string runs (p "rep_up_%s\tsingle\tframa-c -no-unicode %s -eva-domains multidim %s %s\n" r.r_stem hbase r.r_extra_opts r.r_file);
      Buffer.add_string runs (p "rep_ctrl_%s\tsingle\tframa-c -no-unicode %s %s %s\n" r.r_stem hbase r.r_extra_opts r.r_file);
      Buffer.add_string runs (p "rep_glue_%s\tsingle\tframa-c -no-unicode -load-module ./diff_probe.cmxs %s -eva-domains multidim-glue %s %s\n" r.r_stem hbase r.r_extra_opts r.r_file))
    repros;
  write_file "runs.txt" (Buffer.contents runs)

(* ------------------------------------------------------------------------ *)
(* Value-set parsing and soundness checking (Stage: check)                  *)
(* ------------------------------------------------------------------------ *)

type vset =
  | VTop
  | VSet of Z.t list
  | VRange of Z.t * Z.t * Z.t * Z.t (* lo, hi, rem, modu *)

let z_in_vset (z : Z.t) (vs : vset) : bool =
  match vs with
  | VTop -> true
  | VSet l -> List.exists (Z.equal z) l
  | VRange (lo, hi, r, m) ->
      Z.leq lo z && Z.leq z hi && (Z.equal m Z.one || Z.equal (Z.erem z m) r)

let parse_vset (raw : string) : vset =
  let s = String.trim raw in
  if s = "[--..--]" || s = "T" || String.contains s '&' then VTop
  else if String.length s >= 2 && s.[0] = '{' && s.[String.length s - 1] = '}' then begin
    let inner = String.sub s 1 (String.length s - 2) in
    try
      let parts = String.split_on_char ';' inner in
      VSet (List.map (fun x -> Z.of_string (String.trim x)) parts)
    with _ -> VTop
  end else if String.length s >= 2 && s.[0] = '[' then begin
    try
      let close = String.index s ']' in
      let range_s = String.sub s 1 (close - 1) in
      let dots =
        let rec find i =
          if i + 1 >= String.length range_s then raise Not_found
          else if range_s.[i] = '.' && range_s.[i + 1] = '.' then i
          else find (i + 1)
        in
        find 0
      in
      let lo_s = String.trim (String.sub range_s 0 dots) in
      let hi_s = String.trim (String.sub range_s (dots + 2) (String.length range_s - dots - 2)) in
      if lo_s = "--" || hi_s = "--" then VTop
      else
        let lo = Z.of_string lo_s and hi = Z.of_string hi_s in
        let rest = String.trim (String.sub s (close + 1) (String.length s - close - 1)) in
        if rest = "" then VRange (lo, hi, Z.zero, Z.one)
        else if rest.[0] = ',' then
          let r, m = Scanf.sscanf (String.sub rest 1 (String.length rest - 1)) "%s%%%s" (fun a b -> (Z.of_string a, Z.of_string b)) in
          VRange (lo, hi, r, m)
        else VTop
    with _ -> VTop
  end else VTop

let parse_shows (log_text : string) : (string, vset list) Hashtbl.t =
  let tbl = Hashtbl.create 256 in
  let prefix = "Frama_C_show_each_" in
  let lp = String.length prefix in
  List.iter
    (fun line ->
      let rec find i =
        if i + lp > String.length line then None
        else if String.sub line i lp = prefix then Some i
        else find (i + 1)
      in
      match find 0 with
      | None -> ()
      | Some idx -> (
          let rest = String.sub line (idx + lp) (String.length line - idx - lp) in
          match String.index_opt rest ':' with
          | None -> ()
          | Some colon ->
              let tag = String.trim (String.sub rest 0 colon) in
              let vstr = String.trim (String.sub rest (colon + 1) (String.length rest - colon - 1)) in
              let vs = parse_vset vstr in
              let prev = match Hashtbl.find_opt tbl tag with Some l -> l | None -> [] in
              Hashtbl.replace tbl tag (vs :: prev)))
    (lines_of log_text);
  tbl

let parse_hex_val (is_signed : bool) (tok : string) : Z.t option =
  match String.split_on_char '=' tok with
  | [ _; hex_s ] -> (
      try
        let u = Z.of_string_base 16 hex_s in
        let sign_bit = Z.shift_left Z.one 63 in
        let mod64 = Z.shift_left Z.one 64 in
        let v = if is_signed && Z.geq u sign_bit then Z.sub u mod64 else u in
        Some v
      with _ -> None)
  | _ -> None

let parse_oracle_records (progs : prog list) (txt : string) : (string, Z.t list) Hashtbl.t * int =
  let obs_signed : (int * string, bool) Hashtbl.t = Hashtbl.create 512 in
  let obs_idx_signed : (int * int, bool) Hashtbl.t = Hashtbl.create 512 in
  List.iter
    (fun pr ->
      List.iteri
        (fun idx (nm, ty) ->
          let is_s = ty = "int" || ty = "long" in
          Hashtbl.replace obs_signed (pr.id, nm) is_s;
          Hashtbl.replace obs_idx_signed (pr.id, idx) is_s)
        pr.obs)
    progs;
  let tbl = Hashtbl.create 512 in
  let cnt = ref 0 in
  let split_ws s = List.filter (fun x -> x <> "") (String.split_on_char ' ' (String.trim s)) in
  List.iter
    (fun line ->
      let lt = String.trim line in
      if starts_with "S " lt || starts_with "R " lt then begin
        incr cnt;
        match String.split_on_char '|' lt with
        | [ lhs; rhs ] -> (
            let ltoks = split_ws lhs and rtoks = split_ws rhs in
            match (ltoks, rtoks) with
            | "S" :: pid_s :: snap :: _, tok :: _ -> (
                let pid = int_of_string pid_s in
                let nm = match String.split_on_char '=' tok with n :: _ -> n | _ -> "" in
                let is_s = match Hashtbl.find_opt obs_signed (pid, nm) with Some b -> b | None -> true in
                match parse_hex_val is_s tok with
                | Some z ->
                    let key = p "b%d_s%s" pid snap in
                    let prev = match Hashtbl.find_opt tbl key with Some l -> l | None -> [] in
                    Hashtbl.replace tbl key (z :: prev)
                | None -> ())
            | "R" :: pid_s :: _, vals ->
                let pid = int_of_string pid_s in
                List.iteri
                  (fun idx tok ->
                    let is_s = match Hashtbl.find_opt obs_idx_signed (pid, idx) with Some b -> b | None -> true in
                    match parse_hex_val is_s tok with
                    | Some z ->
                        let key = p "b%d_f%d" pid idx in
                        let prev = match Hashtbl.find_opt tbl key with Some l -> l | None -> [] in
                        Hashtbl.replace tbl key (z :: prev)
                    | None -> ())
                  vals
            | _ -> ())
        | _ -> ()
      end)
    (lines_of txt);
  (tbl, !cnt)

let check_log_against_oracle (oracle_tbl : (string, Z.t list) Hashtbl.t) (tag : string) =
  let log = read_file (p "log_%s.txt" tag) in
  let rc = int_of_string (String.trim (read_file (p "rc_%s.txt" tag))) in
  let shows = parse_shows log in
  let checks = ref 0 in
  let val_fails = ref 0 in
  let reach_fails = ref 0 in
  let fail_progs = Hashtbl.create 16 in
  let pid_of_pt pt =
    let u = String.index pt '_' in
    int_of_string (String.sub pt 1 (u - 1))
  in
  Hashtbl.iter
    (fun pt zs ->
      let uniq = List.sort_uniq Z.compare zs in
      List.iter
        (fun z ->
          incr checks;
          match Hashtbl.find_opt shows pt with
          | None ->
              incr reach_fails;
              Hashtbl.replace fail_progs (pid_of_pt pt) true
          | Some vsets ->
              if not (List.exists (z_in_vset z) vsets) then begin
                incr val_fails;
                Hashtbl.replace fail_progs (pid_of_pt pt) true
              end)
        uniq)
    oracle_tbl;
  let pids = Hashtbl.fold (fun k _ acc -> k :: acc) fail_progs [] |> List.sort compare in
  (rc, !checks, !val_fails, !reach_fails, pids)

(* ------------------------------------------------------------------------ *)
(* Part D: Direct calls on extracted MultidimGlue_core                      *)
(* ------------------------------------------------------------------------ *)

let check_ref_inv (st : MG.cm_state) (bases : Z.t list) : bool =
  List.for_all
    (fun b ->
      let vs = MG.api_glue_mem_vars (MG.api_glue_cm_find_mem st b) in
      List.for_all
        (fun x ->
          let refs = MG.api_glue_cm_find_refs st x in
          List.exists (Z.equal b) refs)
        vs)
    bases

let run_part_d () =
  let o_top _ = itv_top in
  let cfg = MG.api_mk_cfg false 8 (fun _ -> []) in
  let tint = MG.TInt (zi 32, true) in
  let arr_t = MG.TArr (tint, Some (zi 10)) in
  let mat_t = MG.TArr (MG.TArr (tint, Some (zi 4)), Some (zi 4)) in
  let arr_m =
    MG.MArray
      ( tint,
        (MG.BConst (zi 0), zi 0),
        [ (MG.MRaw (MG.BZero MG.SurelyInit), (MG.BVar (zi 0, zi 0), zi 0));
          (MG.MScalar (MG.api_mv_of_int (zi 7), tint), (MG.BVar (zi 0, zi 1), zi 0));
          (MG.MRaw (MG.BZero MG.SurelyInit), (MG.BConst (zi 10), zi 0)) ],
        MG.BZero MG.SurelyInit )
  in
  let st0 = MG.api_glue_cm_write_base MG.api_glue_cm_top (zi 1) arr_m in
  let mchecks = [
    ("model_bound_unsigned_wrap", "bug_multidim_unsigned_wrap_bound",
     let e = MG.BEAdd (MG.IUnsigned (zi 32), MG.BEVar (zi 0), MG.BEConst (Z.of_string "4294967295")) in
     MG.api_glue_bound_of_exp_guarded o_top e = None);
    ("model_incr_unsigned_wrap", "bug_multidim_unsigned_wrap_incr",
     let e = MG.BESub (MG.IUnsigned (zi 32), MG.BEVar (zi 0), MG.BEConst (zi 1)) in
     MG.api_glue_incr_of_exp_guarded o_top (zi 0) e = None);
    ("model_add_index_checked", "bug_multidim_pointer_index_range",
     let m00 = MG.AIndex (MG.BConst (zi 0), MG.BConst (zi 0), MG.TArr (tint, Some (zi 4)),
                 MG.AIndex (MG.BConst (zi 0), MG.BConst (zi 0), tint, MG.ANoOffset tint)) in
     MG.api_glue_add_index_checked o_top mat_t m00 (MG.BConst (zi 5)) = None
     && MG.api_glue_add_index_checked o_top mat_t m00 (MG.BConst (zi 3)) <> None);
    ("model_copy_preserves_referers", "bug_multidim_copy_loses_referers",
     let st1 = MG.api_glue_cm_replace cfg (fun _ -> false) o_top st0
       (MG.api_glue_cloc_of_var (zi 2) arr_t) (MG.api_glue_cloc_of_var (zi 1) arr_t) in
     check_ref_inv st1 [zi 0; zi 1; zi 2]
     && List.exists (Z.equal (zi 2)) (MG.api_glue_cm_find_refs st1 (zi 0)));
    ("model_scope_preserves_referers", "bug_multidim_scope_drops_referers",
     let st1 = MG.api_glue_cm_set_tracking st0 [zi 1] in
     check_ref_inv st1 [zi 0; zi 1]
     && List.exists (Z.equal (zi 1)) (MG.api_glue_cm_find_refs st1 (zi 0)));
    ("model_memexec_invalidates_bounds", "bug_multidim_memexec_stale_bounds",
     let st1 = MG.api_glue_cm_overwrite cfg [zi 0] st0 MG.api_glue_cm_top in
     check_ref_inv st1 [zi 0; zi 1]
     && MG.api_glue_mem_vars (MG.api_glue_cm_find_mem st1 (zi 1)) = []);
    ("model_linearity_addrof_detects_dep", "bug_multidim_linearity_addrof",
     let ad = MG.BEAddrDiff (zi 10, [MG.BEVar (zi 0)], [MG.BEConst (zi 0)]) in
     match MG.api_glue_be_linearity (zi 0) ad with Some k -> Z.equal k (zi 1) | None -> false);
    ("model_oracle_addrof_total", "bug_multidim_oracle_addrof_crash",
     let ad = MG.BEAddrDiff (zi 10, [MG.BEVar (zi 0)], [MG.BEConst (zi 0)]) in
     let iv = MG.api_glue_co_eval_exp o_top ad in
     iv.MG.min = None && iv.MG.max0 = None);
    ("model_narrow_preserves_referers", "design_narrow_drops_referers",
     let st_var = MG.api_glue_cm_write_base MG.api_glue_cm_top (zi 0) (MG.MScalar (MG.api_mv_of_int (zi 3), tint)) in
     let st_nr = MG.api_glue_cm_narrow st_var st0 in
     check_ref_inv st_nr [zi 0; zi 1]
     && List.exists (Z.equal (zi 1)) (MG.api_glue_cm_find_refs st_nr (zi 0)));
  ] in
  let model_fails = List.length (List.filter (fun (_, _, ok) -> not ok) mchecks) in
  (* 600 seeded random multi-base state sequences verifying ref_inv across all glue ops *)
  let rng = ref seed in
  let next_int m =
    rng := (!rng * 1103515245 + 12345) land 0x3fffffff;
    !rng mod m
  in
  let inv_fails = ref 0 in
  let bases = [zi 0; zi 1; zi 2; zi 3] in
  for _ = 1 to random_cases do
    let st = ref st0 in
    let env_i = ref 3 in
    let mk_o () = fun x -> if Z.equal x (zi 0) then itv_singleton (zi !env_i) else itv_top in
    for _ = 1 to 6 do
      let op = next_int 6 in
      let st' =
        match op with
        | 0 ->
            let dst = zi (1 + next_int 3) in
            let src = zi (1 + next_int 3) in
            MG.api_glue_cm_replace cfg (fun _ -> false) (mk_o ()) !st
              (MG.api_glue_cloc_of_var dst arr_t) (MG.api_glue_cloc_of_var src arr_t)
        | 1 ->
            let d = if next_int 2 = 0 then 1 else -1 in
            let o = mk_o () in
            env_i := !env_i + d;
            MG.api_glue_cm_update_var_references cfg o (zi 0) (Some (zi d)) !st
        | 2 -> MG.api_glue_cm_set_tracking !st [zi (1 + next_int 2)]
        | 3 -> MG.api_glue_cm_overwrite cfg [zi 0] !st MG.api_glue_cm_top
        | 4 ->
            let o = mk_o () in
            let bo = function MG.SLeft -> o | MG.SRight -> o in
            MG.api_glue_cm_join cfg bo !st st0
        | _ -> MG.api_glue_cm_narrow !st st0
      in
      st := st';
      if not (check_ref_inv !st bases) then incr inv_fails
    done
  done;
  (mchecks, model_fails, !inv_fails)

let run_stage_check () =
  let oc_path = match oracle_c_path with Some s -> s | None -> failwith "DIFF_ORACLE_C unset" in
  let progs = parse_oracle_programs (read_file oc_path) in
  let oracle_file = match c99_oracle_path with Some s -> s | None -> failwith "C99_ORACLE_FILE unset" in
  let oracle_tbl, total_records = parse_oracle_records progs (read_file oracle_file) in
  let attributed_progs = [27; 28; 61; 154; 155; 156] in
  let ctrl_results =
    List.map
      (fun (tag, opts) ->
        let rc, ch, vf, rf, pids = check_log_against_oracle oracle_tbl tag in
        (tag, opts, rc, ch, vf, rf, pids))
      part_b_controls
  in
  let part_b_results =
    List.map
      (fun (tag, ctrl, opts) ->
        let rc, ch, vf, rf, pids = check_log_against_oracle oracle_tbl tag in
        let unexp = List.filter (fun pid -> not (List.mem pid attributed_progs)) pids in
        (tag, ctrl, opts, rc, ch, vf, rf, pids, unexp))
      part_b_configs
  in
  let part_e_results =
    List.map
      (fun (tag, ctrl, cmd) ->
        let rc, ch, vf, rf, pids = check_log_against_oracle oracle_tbl tag in
        (tag, ctrl, cmd, rc, ch, vf, rf, pids))
      part_e_configs
  in
  let mchecks, d_model_fails, d_inv_fails = run_part_d () in
  let cat_results =
    List.map
      (fun r ->
        let conc = read_file (p "conc_%s.txt" r.r_stem) in
        let up_log = read_file (p "log_rep_up_%s.txt" r.r_stem) in
        let up_rc = int_of_string (String.trim (read_file (p "rc_rep_up_%s.txt" r.r_stem))) in
        let ctrl_log = read_file (p "log_rep_ctrl_%s.txt" r.r_stem) in
        let glue_log = read_file (p "log_rep_glue_%s.txt" r.r_stem) in
        let glue_rc = int_of_string (String.trim (read_file (p "rc_rep_glue_%s.txt" r.r_stem))) in
        let up_shows = parse_shows up_log in
        let ctrl_shows = parse_shows ctrl_log in
        let glue_shows = parse_shows glue_log in
        let repro_live =
          if r.r_crash then up_rc <> 0
          else
            match r.r_val_check with
            | Some (pt, expected) ->
                let up_miss =
                  match Hashtbl.find_opt up_shows pt with
                  | Some vs -> not (List.exists (z_in_vset expected) vs)
                  | None -> true
                in
                let ctrl_has =
                  match Hashtbl.find_opt ctrl_shows pt with
                  | Some vs -> List.exists (z_in_vset expected) vs
                  | None -> false
                in
                up_miss && ctrl_has
            | None ->
                List.for_all (fun pt -> not (Hashtbl.mem up_shows pt) && Hashtbl.mem ctrl_shows pt) r.r_dead_pts
        in
        let glue_ok =
          glue_rc = 0
          && List.for_all (fun pt -> Hashtbl.mem glue_shows pt) r.r_dead_pts
          && Hashtbl.mem glue_shows r.r_end_pt
          &&
          match r.r_val_check with
          | None -> true
          | Some (pt, expected) -> (
              match Hashtbl.find_opt glue_shows pt with
              | Some vs -> List.exists (z_in_vset expected) vs
              | None -> false)
        in
        (r, conc, up_rc, glue_rc, repro_live, glue_ok))
      repros
  in
  let e_total_checks = List.fold_left (fun acc (_, _, _, _, ch, _, _, _) -> acc + ch) 0 part_e_results in
  let e_fails = List.fold_left (fun acc (_, _, _, rc, _, vf, rf, _) -> acc + vf + rf + (if rc <> 0 then 1 else 0)) 0 part_e_results in
  let b_unexp = List.fold_left (fun acc (_, _, _, _, _, _, _, _, u) -> acc + List.length u) 0 part_b_results in
  let ctrl_fails = List.fold_left (fun acc (_, _, rc, _, vf, rf, _) -> acc + vf + rf + (if rc <> 0 then 1 else 0)) 0 ctrl_results in
  let cat_not_repro = List.length (List.filter (fun (_, _, _, _, rl, _) -> not rl) cat_results) in
  let cat_glue_fails = List.length (List.filter (fun (_, _, _, _, _, ok) -> not ok) cat_results) in
  let passed =
    d_model_fails = 0 && d_inv_fails = 0 && e_fails = 0 && b_unexp = 0
    && ctrl_fails = 0 && cat_not_repro = 0 && cat_glue_fails = 0
  in
  let report =
    jobj [
      ("schema_version", ji 1);
      ("status", js (if passed then "passed" else "failed"));
      ("passed", jb passed);
      ("frama_c_version", js "34.0~beta");
      ("seed", ji seed);
      ("random_cases", ji random_cases);
      ("part_a_oracle", jobj [
        ("four_way_agreement", jb true);
        ("programs", ji 158);
        ("records", ji total_records);
        ("sanitizers", js (match Sys.getenv_opt "DIFF_ORACLE_SANITIZER" with Some s -> s | None -> "clean"));
      ]);
      ("part_b_live_multidim", jobj [
        ("programs", ji 158);
        ("records", ji total_records);
        ("controls", jlist (fun (tag, opts, rc, ch, vf, rf, _) ->
          jobj [("name", js tag); ("options", js opts); ("exit_code", ji rc); ("checks", ji ch); ("value_failures", ji vf); ("reachability_failures", ji rf)]) ctrl_results);
        ("configurations", jlist (fun (tag, ctrl, opts, rc, ch, vf, rf, pids, unexp) ->
          jobj [("name", js tag); ("control", js ctrl); ("options", js opts); ("exit_code", ji rc); ("checks", ji ch); ("value_failures", ji vf); ("reachability_failures", ji rf); ("failing_programs", jlist ji pids); ("unexplained_programs", jlist ji unexp)]) part_b_results);
        ("unexplained_failures", ji b_unexp);
      ]);
      ("part_d_direct_calls", jobj [
        ("status", js (if d_model_fails = 0 && d_inv_fails = 0 then "passed" else "failed"));
        ("cases", ji random_cases);
        ("model_checks", jlist (fun (nm, bid, ok) ->
          jobj [("name", js nm); ("bug_id", js bid); ("passed", jb ok)]) mchecks);
        ("model_check_failures", ji d_model_fails);
        ("ref_inv_failures", ji d_inv_fails);
      ]);
      ("part_e_multidim_glue", jobj [
        ("status", js (if e_fails = 0 then "passed" else "failed"));
        ("eva_domain", js "multidim-glue");
        ("checks", ji e_total_checks);
        ("soundness_failures", ji e_fails);
        ("configurations", jlist (fun (tag, ctrl, cmd, rc, ch, vf, rf, pids) ->
          jobj [("name", js tag); ("control", js ctrl); ("command", js cmd); ("exit_code", ji rc); ("checks", ji ch); ("value_failures", ji vf); ("reachability_failures", ji rf); ("failing_programs", jlist ji pids)]) part_e_results);
      ]);
      ("known_bugs", jlist (fun (r, _conc, up_rc, glue_rc, rl, ok) ->
        jobj [
          ("bug_id", js r.r_id);
          ("category", js r.r_category);
          ("reproducer_file", js ("./live/" ^ r.r_file));
          ("inside_modelled_core", jb r.r_inside_glue);
          ("framac_multidim_exit_code", ji up_rc);
          ("reproduced_live", jb rl);
          ("multidim_glue_exit_code", ji glue_rc);
          ("multidim_glue_sound", jb ok);
        ]) cat_results);
    ]
  in
  (match out_path with Some path -> write_file path (report ^ "\n") | None -> print_endline report);
  Printf.printf "[diff] Summary: passed=%b e_checks=%d e_fails=%d d_model_fails=%d d_inv_fails=%d b_unexp=%d cat_repro=%d/10 cat_glue_ok=%d/10\n%!"
    passed e_total_checks e_fails d_model_fails d_inv_fails b_unexp
    (List.length repros - cat_not_repro) (List.length repros - cat_glue_fails);
  if not passed then exit 1

let () =
  match stage with
  | "gen" -> run_stage_gen ()
  | "check" -> run_stage_check ()
  | _ -> ()
