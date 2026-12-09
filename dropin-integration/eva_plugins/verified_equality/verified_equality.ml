(* verified-equality: an Eva abstract domain whose state, lattice, kills,
   assignments, assumptions, scopes and call lifecycle are the extracted
   Equality_core (../../../equality-verified/rocq/extracted/, API in
   ../../../equality-verified/rocq/EqApi.v), backed by HptmapVerified
   Patricia trees with weak hash-consing and an incremental reverse base
   index.

   This file is unverified glue. It mirrors the structure of Frama-C's native
   equality domain (Frama-C 34.0~beta, src/plugins/eva/domains/equality/
   {equality,equality_domain}.ml and domains/hcexprs.ml, LGPL-2.1, CEA): same
   functor over the value abstraction, same reads of the valuation and of the
   cvalue component, same option -eva-equality-through-calls, same priority.
   Every decision about equalities (partition, transitive closure, inclusion,
   join, widening, narrowing, kills, the core's own guards of assignments
   and assumptions, scope entry and exit, call entry and exit) is made by
   the extracted core; the adapter keeps the native Eva-side preconditions
   read from the valuation (volatile, singleton, comparable pointers,
   indeterminate copies). See ./NOTES.md.

   Expressions. The native domain hash-conses Eva_ast expressions in
   Hcexprs; Eva_ast equality compares floating-point constants with OCaml's
   float [=], so [a * -0.] and [a * -(-0.)] are one HCE (issue #117). This
   adapter does not use Hcexprs at all. Each Eva_ast expression is translated
   into the core's own [sym_expr], whose floating-point constants are
   IEEE-754 bit patterns compared by the verified [sym_expr_cmp] /
   [sym_expr_eqb] (Int64.bits_of_float, -0. and +0. are distinct keys) and
   weakly hash-consed locally in [Sym_hc] preserving that bit-exact
   distinction. Addresses are translated to explicit bit-level arithmetic so
   that the key of an address expression mentions every lvalue its value
   depends on (issue #21). *)

open Frama_c_kernel
open Eva
module C = Equality_core_rocq
module G = Dropin_glue
module Alarmset = Eva__Alarmset
module Parameters = Eva__Parameters
module Cvalue_forward = Eva__Cvalue_forward

(* ------------------------------------------------------------------------ *)
(* Hash helpers and weak hash-consing tables (Weak.Make + Ephemeron.K1)     *)
(* ------------------------------------------------------------------------ *)

let mix acc h = (acc * 31) + h

let hash_bool b = if b then 1 else 0

let sty_equal (a : C.scalar_ty) (b : C.scalar_ty) =
  a == b
  || match a, b with
  | C.TyInt (b1, s1), C.TyInt (b2, s2) -> s1 = s2 && Z.equal b1 b2
  | C.TyFloat d1, C.TyFloat d2 -> d1 = d2
  | C.TyPtr, C.TyPtr -> true
  | _ -> false

let hash_sty = function
  | C.TyInt (b, s) -> mix (mix 1 (Z.hash b)) (hash_bool s)
  | C.TyFloat d -> mix 2 (hash_bool d)
  | C.TyPtr -> 3

let rec list_equal eq l1 l2 =
  l1 == l2
  || match l1, l2 with
  | [], [] -> true
  | x1 :: t1, x2 :: t2 -> eq x1 x2 && list_equal eq t1 t2
  | _ -> false

(* Bit-exact weak hash-consing for [C.sym_expr]: every constructor has
   arguments (heap block), and floating-point constants compare raw 64-bit
   IEEE-754 patterns via [Z.equal], strictly keeping -0.0 <> +0.0 (#117). *)
module Sym_hc = struct
  let sym_fast_eq (a : C.sym_expr) (b : C.sym_expr) =
    a == b || C.api_sym_expr_eqb a b

  module Tags = Ephemeron.K1.Make (struct
      type t = C.sym_expr
      let equal = ( == )
      let hash = Hashtbl.hash
    end)

  let tags : int Tags.t = Tags.create 4096
  let next_id = ref 1

  let assign_tag (e : C.sym_expr) =
    let id = !next_id in
    incr next_id;
    Tags.replace tags e id;
    id

  let tag_opt (e : C.sym_expr) = Tags.find_opt tags e

  let rec hash_sym_deep (e : C.sym_expr) =
    match tag_opt e with
    | Some id -> id
    | None ->
      match e with
      | C.EConstInt (v, b, s) -> mix (mix (mix 11 (Z.hash v)) (Z.hash b)) (hash_bool s)
      | C.EConstFloat (v, d) -> mix (mix 12 (Z.hash v)) (hash_bool d)
      | C.ELVar (v, t, vol) -> mix (mix (mix 13 (Z.hash v)) (hash_sty t)) (hash_bool vol)
      | C.ELMem (p, t, vol) -> mix (mix (mix 14 (hash_sym_deep p)) (hash_sty t)) (hash_bool vol)
      | C.EAddrOf l -> mix 15 (hash_sym_deep l)
      | C.EUnOp (o, a, t) ->
        mix (mix (mix 16 (Z.hash (C.unop_tag o))) (hash_sym_deep a)) (hash_sty t)
      | C.EBinOp (o, a, b, t) ->
        mix
          (mix (mix (mix 17 (Z.hash (C.binop_tag o))) (hash_sym_deep a)) (hash_sym_deep b))
          (hash_sty t)
      | C.ECast (t, a) -> mix (mix 18 (hash_sty t)) (hash_sym_deep a)

  let shallow_equal (a : C.sym_expr) (b : C.sym_expr) =
    a == b
    || match a, b with
    | C.EConstInt (v1, b1, s1), C.EConstInt (v2, b2, s2) ->
      s1 = s2 && Z.equal v1 v2 && Z.equal b1 b2
    | C.EConstFloat (v1, d1), C.EConstFloat (v2, d2) ->
      d1 = d2 && Z.equal v1 v2
    | C.ELVar (v1, t1, vol1), C.ELVar (v2, t2, vol2) ->
      vol1 = vol2 && Z.equal v1 v2 && sty_equal t1 t2
    | C.ELMem (p1, t1, vol1), C.ELMem (p2, t2, vol2) ->
      vol1 = vol2 && sym_fast_eq p1 p2 && sty_equal t1 t2
    | C.EAddrOf l1, C.EAddrOf l2 -> sym_fast_eq l1 l2
    | C.EUnOp (o1, a1, t1), C.EUnOp (o2, a2, t2) ->
      o1 = o2 && sym_fast_eq a1 a2 && sty_equal t1 t2
    | C.EBinOp (o1, a1, b1, t1), C.EBinOp (o2, a2, b2, t2) ->
      o1 = o2 && sym_fast_eq a1 a2 && sym_fast_eq b1 b2 && sty_equal t1 t2
    | C.ECast (t1, a1), C.ECast (t2, a2) ->
      sty_equal t1 t2 && sym_fast_eq a1 a2
    | _ -> false

  let shallow_hash (e : C.sym_expr) =
    match e with
    | C.EConstInt (v, b, s) -> mix (mix (mix 11 (Z.hash v)) (Z.hash b)) (hash_bool s)
    | C.EConstFloat (v, d) -> mix (mix 12 (Z.hash v)) (hash_bool d)
    | C.ELVar (v, t, vol) -> mix (mix (mix 13 (Z.hash v)) (hash_sty t)) (hash_bool vol)
    | C.ELMem (p, t, vol) -> mix (mix (mix 14 (hash_sym_deep p)) (hash_sty t)) (hash_bool vol)
    | C.EAddrOf l -> mix 15 (hash_sym_deep l)
    | C.EUnOp (o, a, t) ->
      mix (mix (mix 16 (Z.hash (C.unop_tag o))) (hash_sym_deep a)) (hash_sty t)
    | C.EBinOp (o, a, b, t) ->
      mix
        (mix (mix (mix 17 (Z.hash (C.binop_tag o))) (hash_sym_deep a)) (hash_sym_deep b))
        (hash_sty t)
    | C.ECast (t, a) -> mix (mix 18 (hash_sty t)) (hash_sym_deep a)

  module Tbl = Weak.Make (struct
      type t = C.sym_expr
      let equal = shallow_equal
      let hash = shallow_hash
    end)

  let tbl = Tbl.create 4096

  let intern (e : C.sym_expr) : C.sym_expr =
    let e' = Tbl.merge tbl e in
    if e' == e && not (Tags.mem tags e') then ignore (assign_tag e');
    e'

  let tag_of (e : C.sym_expr) : int =
    match Tags.find_opt tags e with
    | Some id -> id
    | None ->
      let e' = intern e in
      match Tags.find_opt tags e' with
      | Some id -> id
      | None -> assign_tag e'
end

let sym_fast_eq = Sym_hc.sym_fast_eq

let hash_itvs = function
  | C.IItvBot -> 1
  | C.IItvTop -> 2
  | C.IItvList l ->
    List.fold_left (fun acc (a, b) -> mix (mix acc (Z.hash a)) (Z.hash b)) 3 l

let hash_zone_raw = function
  | C.ZTop (C.BSTop, o) -> mix 5 (Z.hash o)
  | C.ZTop (C.BSFin l, o) ->
    List.fold_left (fun acc b -> mix acc (Z.hash b)) (mix 6 (Z.hash o)) l
  | C.ZMap m ->
    List.fold_left (fun acc (k, i) -> mix (mix acc (Z.hash k)) (hash_itvs i)) 7 m

(* Weak hash-consing for [C.zone] (both constructors carry arguments). *)
module Zone_hc = struct
  module Tags = Ephemeron.K1.Make (struct
      type t = C.zone
      let equal = ( == )
      let hash = Hashtbl.hash
    end)

  let tags : int Tags.t = Tags.create 4096
  let next_id = ref 1

  let assign_tag (z : C.zone) =
    let id = !next_id in
    incr next_id;
    Tags.replace tags z id;
    id

  module Tbl = Weak.Make (struct
      type t = C.zone
      let equal a b = a == b || C.api_zone_eqb a b
      let hash = hash_zone_raw
    end)

  let tbl = Tbl.create 4096

  let intern (z : C.zone) : C.zone =
    let z' = Tbl.merge tbl z in
    if z' == z && not (Tags.mem tags z') then ignore (assign_tag z');
    z'

  let tag_of (z : C.zone) : int =
    match Tags.find_opt tags z with
    | Some id -> id
    | None ->
      let z' = intern z in
      match Tags.find_opt tags z' with
      | Some id -> id
      | None -> assign_tag z'
end

let z_bottom_hc = Zone_hc.intern C.z_bottom
let z_top_hc = Zone_hc.intern C.z_top

(* Functor creating a weak hash-consing table + lazy Ephemeron.K1 unique tag
   table for [V.t C.ptree] nodes, matching [hptmap-verified/diff/hc_hptmap.ml]:
   - [C.Empty] is an unboxed constant constructor and always has tag 0;
   - [Branch] hashing is allocation-free O(1) using child tags;
   - [Branch] equality is O(1) via physical equality on already-interned children. *)
module Make_ptree_hc (V : sig
    type t
    val equal : t -> t -> bool
    val hash : t -> int
  end) =
struct
  module Tags = Ephemeron.K1.Make (struct
      type t = V.t C.ptree
      let equal = ( == )
      let hash = Hashtbl.hash
    end)

  let tags : int Tags.t = Tags.create 4096
  let next_id = ref 1

  let assign_tag (t : V.t C.ptree) =
    let id = !next_id in
    incr next_id;
    Tags.replace tags t id;
    id

  let tag_immediate (t : V.t C.ptree) =
    match t with
    | C.Empty -> 0
    | _ ->
      match Tags.find_opt tags t with
      | Some id -> id
      | None -> assign_tag t

  let node_hash = function
    | C.Empty -> 0
    | C.Leaf (k, v) -> mix (mix 1 (Z.hash k)) (V.hash v)
    | C.Branch (p, m, l, r) ->
      mix (mix (mix (mix 2 (Z.hash p)) (Z.hash m)) (tag_immediate l)) (tag_immediate r)

  let node_equal a b =
    a == b
    || match a, b with
    | C.Empty, C.Empty -> true
    | C.Leaf (k1, v1), C.Leaf (k2, v2) -> Z.equal k1 k2 && (v1 == v2 || V.equal v1 v2)
    | C.Branch (p1, m1, l1, r1), C.Branch (p2, m2, l2, r2) ->
      l1 == l2 && r1 == r2 && Z.equal m1 m2 && Z.equal p1 p2
    | _ -> false

  module Tbl = Weak.Make (struct
      type t = V.t C.ptree
      let equal = node_equal
      let hash = node_hash
    end)

  let tbl = Tbl.create 4096

  let intern (t : V.t C.ptree) : V.t C.ptree =
    match t with
    | C.Empty -> C.Empty
    | _ ->
      let t' = Tbl.merge tbl t in
      if t' == t && not (Tags.mem tags t') then ignore (assign_tag t');
      t'

  let tag_of (t : V.t C.ptree) : int =
    match t with
    | C.Empty -> 0
    | _ ->
      match Tags.find_opt tags t with
      | Some id -> id
      | None ->
        let t' = intern t in
        match Tags.find_opt tags t' with
        | Some id -> id
        | None -> assign_tag t'
end

let eq_class_equal (c1 : C.eq_class) (c2 : C.eq_class) =
  list_equal sym_fast_eq c1 c2

let eq_class_hash (c : C.eq_class) =
  List.fold_left (fun acc e -> mix acc (Sym_hc.tag_of e)) 7 c

module Eqs_hc = Make_ptree_hc (struct
    type t = C.eq_bucket
    let equal b1 b2 =
      list_equal (fun (e1, c1) (e2, c2) -> sym_fast_eq e1 e2 && eq_class_equal c1 c2) b1 b2
    let hash b =
      List.fold_left (fun acc (e, c) -> mix (mix acc (Sym_hc.tag_of e)) (eq_class_hash c)) 11 b
  end)

module Dep_hc = Make_ptree_hc (struct
    type t = C.dep_bucket
    let equal b1 b2 =
      list_equal
        (fun (e1, z1) (e2, z2) -> sym_fast_eq e1 e2 && (z1 == z2 || C.api_zone_eqb z1 z2))
        b1 b2
    let hash b =
      List.fold_left
        (fun acc (e, z) -> mix (mix acc (Sym_hc.tag_of e)) (Zone_hc.tag_of z))
        13 b
  end)

module Rev_hc = Make_ptree_hc (struct
    type t = C.sym_expr list
    let equal = eq_class_equal
    let hash = eq_class_hash
  end)

(* Verified parametric hash-consing & physical-equality hooks passed to all
   extracted [api_*_hc] operations. Physical equality [( == )] is proved sound
   in Rocq ([wf_hc_hooks]), so it is enabled unconditionally with no env gate. *)
let hooks : C.eq_hc_hooks =
  C.api_mk_eq_hc_hooks
    Eqs_hc.intern ( == ) ( == )
    Dep_hc.intern ( == ) ( == )
    Rev_hc.intern ( == ) ( == )
    Zone_hc.intern ( == )

(* O(1) Datatype operations on [eq_domain_state]: canonical tags of
   [(eds_eqs, eds_deps, eds_modified)], deliberately ignoring [eds_rev] so
   harmless stale entries in the derived reverse index never affect equality,
   ordering, or hashing. *)
let equal_state (s1 : C.eq_domain_state) (s2 : C.eq_domain_state) =
  s1 == s2
  || (Eqs_hc.tag_of s1.C.eds_eqs = Eqs_hc.tag_of s2.C.eds_eqs
      && Dep_hc.tag_of s1.C.eds_deps = Dep_hc.tag_of s2.C.eds_deps
      && Zone_hc.tag_of s1.C.eds_modified = Zone_hc.tag_of s2.C.eds_modified)

let cmp_state (s1 : C.eq_domain_state) (s2 : C.eq_domain_state) =
  if s1 == s2 then 0
  else
    let c = Int.compare (Eqs_hc.tag_of s1.C.eds_eqs) (Eqs_hc.tag_of s2.C.eds_eqs) in
    if c <> 0 then c
    else
      let c = Int.compare (Dep_hc.tag_of s1.C.eds_deps) (Dep_hc.tag_of s2.C.eds_deps) in
      if c <> 0 then c
      else Int.compare (Zone_hc.tag_of s1.C.eds_modified) (Zone_hc.tag_of s2.C.eds_modified)

let hash_state (s : C.eq_domain_state) =
  mix
    (mix (Eqs_hc.tag_of s.C.eds_eqs) (Dep_hc.tag_of s.C.eds_deps))
    (Zone_hc.tag_of s.C.eds_modified)

(* Reverse ephemeron table: for each live interned expression key, the first
   Eva_ast expression translated to it. Keyed weakly by the interned
   [C.sym_expr] so unreachable expressions and their Eva ASTs can be GC'd. *)
module RevSymTbl = Ephemeron.K1.Make (struct
    type t = C.sym_expr
    let equal = sym_fast_eq
    let hash = Sym_hc.tag_of
  end)

let reverse : Eva_ast.exp RevSymTbl.t = RevSymTbl.create 1024

let remember key (e : Eva_ast.exp) =
  if not (RevSymTbl.mem reverse key) then RevSymTbl.replace reverse key e

let eva_exp_of key = RevSymTbl.find_opt reverse key

let pretty_sty fmt = function
  | C.TyInt (b, s) -> Format.fprintf fmt "%sint%s" (if s then "" else "u") (Z.to_string b)
  | C.TyFloat d -> Format.pp_print_string fmt (if d then "double" else "float")
  | C.TyPtr -> Format.pp_print_string fmt "ptr"

let rec pretty_sym fmt (e : C.sym_expr) =
  match eva_exp_of e with
  | Some x -> Eva_ast.Exp.pretty fmt x
  | None ->
    match e with
    | C.EConstInt (v, _, _) -> Format.pp_print_string fmt (Z.to_string v)
    | C.EConstFloat (v, d) ->
      Format.fprintf fmt "float%s(0x%s)" (if d then "64" else "32") (Z.format "%x" v)
    | C.ELVar (v, _, _) -> G.pretty_zid fmt v
    | C.ELMem (p, t, _) -> Format.fprintf fmt "*(%a)(%a)" pretty_sty t pretty_sym p
    | C.EAddrOf l -> Format.fprintf fmt "&(%a)" pretty_sym l
    | C.EUnOp (_, a, _) -> Format.fprintf fmt "op(%a)" pretty_sym a
    | C.EBinOp (_, a, b, _) -> Format.fprintf fmt "op(%a, %a)" pretty_sym a pretty_sym b
    | C.ECast (t, a) -> Format.fprintf fmt "(%a)%a" pretty_sty t pretty_sym a

let pretty_class fmt (c : C.eq_class) =
  Format.fprintf fmt "@[<hov 1>{%a}@]"
    (Format.pp_print_list ~pp_sep:(fun fmt () -> Format.fprintf fmt "@ = ") pretty_sym)
    c

let pretty_state fmt (s : C.eq_domain_state) =
  if C.api_eqs_is_empty s.C.eds_eqs then Format.pp_print_string fmt "{}"
  else
    Format.fprintf fmt "@[<v>%a@]"
      (Format.pp_print_list pretty_class) (C.api_eqs_classes s.C.eds_eqs)

(* ------------------------------------------------------------------------ *)
(* Memory zones: Memory_zone.t to interned core zone (memoized)             *)
(* ------------------------------------------------------------------------ *)

let itvs_of (i : Int_Intervals.t) : C.int_intervals =
  if Int_Intervals.is_top i then C.IItvTop
  else C.itv_of_list (Int_Intervals.fold (fun (lo, hi) acc -> C.insert_itv lo hi acc) i [])

module ZoneMemo = Ephemeron.K1.Make (Memory_zone)

let zone_memo : C.zone ZoneMemo.t = ZoneMemo.create 2048

(* Every base is sorted in increasing [Z.compare] order with non-empty
   intervals, matching [wf_zone]; results are hash-consed via [Zone_hc] and
   memoized per [Memory_zone.t]. Origins are not modelled (0). *)
let zone_of_uncached (z : Memory_zone.t) : C.zone =
  match z with
  | Memory_zone.Top (Base.SetLattice.Top, _) -> z_top_hc
  | Memory_zone.Top (Base.SetLattice.Set s, _) ->
    Zone_hc.intern (C.ZTop (C.BSFin (List.sort_uniq Z.compare (G.zids_of_hptset s)), Z.zero))
  | Memory_zone.Map _ ->
    if Memory_zone.is_bottom z then z_bottom_hc
    else
      let pairs =
        Memory_zone.fold_i
          (fun b i acc ->
             match itvs_of i with
             | C.IItvBot -> acc
             | itvs -> (G.zid b, itvs) :: acc)
          z []
      in
      match pairs with
      | [] -> z_bottom_hc
      | [ _ ] -> Zone_hc.intern (C.ZMap pairs)
      | _ ->
        Zone_hc.intern (C.ZMap (List.sort (fun (k1, _) (k2, _) -> Z.compare k1 k2) pairs))

let zone_of (z : Memory_zone.t) : C.zone =
  match ZoneMemo.find_opt zone_memo z with
  | Some cz -> cz
  | None ->
    let cz = zone_of_uncached z in
    ZoneMemo.replace zone_memo z cz;
    cz

(* Scope sentinel of a variable: the bit at offset -1 of its base. No write
   (valid bits only) ever reaches it; scope operations on the variable add
   it to their zone. It is the footprint of the variable's address (see
   [Base] below), so that only the variable's scope exit (or a Mem_exec
   overwrite of the whole base) removes the addresses of a dead local, as
   the native domain does on Deleted kills. *)
let sentinel (vi : Cil_types.varinfo) : C.zone =
  Zone_hc.intern (C.ZMap [ (G.zid_of_varinfo vi, C.IItvList [ (Z.minus_one, Z.minus_one) ]) ])

(* Zone of variables entering or leaving the scope, sentinels included. *)
let zone_of_vars (vars : Cil_types.varinfo list) : C.zone =
  Zone_hc.intern
    (List.fold_left
       (fun acc vi -> C.z_join acc (sentinel vi))
       (zone_of
          (List.fold_left
             (fun acc vi -> Memory_zone.join acc (Locations.zone_of_varinfo vi))
             Memory_zone.bottom vars))
       vars)

(* ------------------------------------------------------------------------ *)
(* Expressions: Eva_ast.exp to interned core sym_expr                       *)
(* ------------------------------------------------------------------------ *)

exception Untranslatable

let mk_econst_int v bits signed = Sym_hc.intern (C.api_econst_int v bits signed)
let mk_econst_float bits d = Sym_hc.intern (C.api_econst_float bits d)
let mk_elvar vid t vol = Sym_hc.intern (C.api_elvar vid t vol)
let mk_elmem ptr t vol = Sym_hc.intern (C.api_elmem ptr t vol)
let mk_eunop op a t = Sym_hc.intern (C.api_eunop op a t)
let mk_ebinop op a b t = Sym_hc.intern (C.api_ebinop op a b t)
let mk_ecast t a = Sym_hc.intern (C.api_ecast t a)

(* Scalar type of address arithmetic. No C type is mapped to an integer type
   of 0 bits, so address nodes never share a key with a C expression. *)
let aty = C.TyInt (Z.zero, false)

let has_bitfield_attr (t : Cil_types.typ) =
  List.exists (fun (n, _) -> n = Ast_attributes.bitfield_attribute_name) t.Cil_types.tattr

let ity (ik : Cil_types.ikind) : C.scalar_ty =
  match ik with
  | Cil_types.IBool -> C.TyInt (Z.one, false) (* _Bool: two values; not uchar *)
  | _ -> C.TyInt (Z.of_int (Cil.bitsSizeOfInt ik), Cil.isSigned ik)

(* Scalar types whose values the core can tell apart. [long double] and
   bitfield-attributed types are not translated. *)
let sty_opt (t : Cil_types.typ) : C.scalar_ty option =
  if has_bitfield_attr t then None
  else
    match Ast_types.C.unroll_node t with
    | Cil_types.TInt ik | Cil_types.TEnum { Cil_types.ekind = ik; _ } -> Some (ity ik)
    | Cil_types.TFloat Cil_types.FFloat -> Some (C.TyFloat false)
    | Cil_types.TFloat Cil_types.FDouble -> Some (C.TyFloat true)
    | Cil_types.TPtr _ -> Some C.TyPtr
    | _ -> None

let sty t = match sty_opt t with Some s -> s | None -> raise Untranslatable

let bits_size (t : Cil_types.typ) : int =
  match Cil.bitsSizeOf t with
  | n when n > 0 -> n
  | _ -> raise Untranslatable
  | exception _ -> raise Untranslatable

let pointee (t : Cil_types.typ) : Cil_types.typ =
  match Ast_types.C.unroll_node t with
  | Cil_types.TPtr t' -> t'
  | _ -> raise Untranslatable

let array_elt (t : Cil_types.typ) : Cil_types.typ =
  match Ast_types.C.unroll_node t with
  | Cil_types.TArray (elt, _) -> elt
  | _ -> raise Untranslatable

(* What the dependency map records for a key: the footprint of a read
   lvalue, or the scope sentinel of a variable whose address is taken. *)
type dep_source =
  | Read of Eva_ast.lval
  | Base of Cil_types.varinfo

(* Address keys have pointer type, as the lvalues they are assigned to. *)
let as_ptr (a : C.sym_expr) : C.sym_expr =
  match C.api_expr_ty a with
  | C.TyPtr -> a
  | _ -> mk_ecast C.TyPtr a

let scaled (i : C.sym_expr) (bits : int) : C.sym_expr =
  mk_ebinop C.BMul i (mk_econst_int (Z.of_int bits) Z.zero false) aty

let unop_of = function
  | Eva_ast.Neg -> C.UNeg
  | Eva_ast.BNot -> C.UBitNot
  | Eva_ast.LNot -> C.ULNot

let binop_of (op : Eva_ast.binop) : C.binop =
  match op with
  | Eva_ast.PlusA -> C.BAdd
  | Eva_ast.MinusA -> C.BSub
  | Eva_ast.Mult -> C.BMul
  | Eva_ast.Div -> C.BDiv
  | Eva_ast.Mod -> C.BMod
  | Eva_ast.BAnd -> C.BBitAnd
  | Eva_ast.BOr -> C.BBitOr
  | Eva_ast.BXor -> C.BBitXor
  | Eva_ast.Shiftlt -> C.BShl
  | Eva_ast.Shiftrt -> C.BShr
  | Eva_ast.Eq -> C.BEq
  | Eva_ast.Ne -> C.BNe
  | Eva_ast.Lt -> C.BLt
  | Eva_ast.Le -> C.BLe
  | Eva_ast.Gt -> C.BGt
  | Eva_ast.Ge -> C.BGe
  | Eva_ast.PlusPI | Eva_ast.MinusPI | Eva_ast.MinusPP
  | Eva_ast.LAnd | Eva_ast.LOr -> raise Untranslatable

(* [lvals] accumulates every lvalue read by the expression, with its key, so
   that the adapter can register its memory footprint in the core's
   dependency map. *)
let rec tr_exp lvals (e : Eva_ast.exp) : C.sym_expr =
  match e.node with
  | Eva_ast.Const c -> tr_const c
  | Eva_ast.Lval lv -> tr_lval lvals lv
  | Eva_ast.UnOp (op, a, t) -> mk_eunop (unop_of op) (tr_exp lvals a) (sty t)
  | Eva_ast.BinOp ((Eva_ast.PlusPI | Eva_ast.MinusPI) as op, p, i, _) ->
    let bits = bits_size (pointee p.typ) in
    let op = match op with Eva_ast.MinusPI -> C.BSub | _ -> C.BAdd in
    as_ptr (mk_ebinop op (tr_exp lvals p) (scaled (tr_exp lvals i) bits) aty)
  | Eva_ast.BinOp (op, a, b, t) ->
    let op = binop_of op in
    mk_ebinop op (tr_exp lvals a) (tr_exp lvals b) (sty t)
  | Eva_ast.CastE (t, a) -> mk_ecast (sty t) (tr_exp lvals a)
  | Eva_ast.AddrOf lv | Eva_ast.StartOf lv -> as_ptr (tr_addr lvals lv)
  | Eva_ast.SizeOfArray _ -> raise Untranslatable

and tr_const (c : Eva_ast.constant) : C.sym_expr =
  match c with
  | Eva_ast.CInt64 (z, ik, _) ->
    (match ity ik with
     | C.TyInt (bits, signed) -> mk_econst_int z bits signed
     | _ -> raise Untranslatable)
  | Eva_ast.CReal (f, Cil_types.FDouble, _) ->
    mk_econst_float (Z.of_int64 (Int64.bits_of_float f)) true
  | Eva_ast.CReal (f, Cil_types.FFloat, _) ->
    mk_econst_float (Z.of_int64 (Int64.bits_of_float f)) false
  | Eva_ast.CReal (_, (Cil_types.FLongDouble | Cil_types.FFloat32 | Cil_types.FFloat64), _) ->
    raise Untranslatable
  | Eva_ast.CEnum (_, e) -> tr_const_exp e
  | Eva_ast.CTopInt _ | Eva_ast.CChr _ -> raise Untranslatable

(* The translated expression of an enumeration item is a constant. *)
and tr_const_exp (e : Eva_ast.exp) : C.sym_expr =
  match e.node with
  | Eva_ast.Const c -> tr_const c
  | Eva_ast.CastE (t, a) -> mk_ecast (sty t) (tr_const_exp a)
  | _ -> raise Untranslatable

(* An lvalue of scalar type. A plain variable is an [ELVar]; any other
   lvalue is a read [ELMem] at its explicit address. *)
and tr_lval lvals (lv : Eva_ast.lval) : C.sym_expr =
  let ty = sty lv.typ in
  let vol = Ast_types.C.is_volatile lv.typ in
  let key =
    match lv.node with
    | Eva_ast.Var vi, Eva_ast.NoOffset ->
      mk_elvar (G.zid_of_varinfo vi) ty (vol || Ast_types.C.is_volatile vi.vtype)
    | _ -> mk_elmem (tr_addr lvals lv) ty vol
  in
  lvals := (key, Read lv) :: !lvals;
  key

(* The address of an lvalue, in bits: base address plus field offsets plus
   index times element size. Its key contains every lvalue the address
   depends on (index variables, pointers). *)
and tr_addr lvals (lv : Eva_ast.lval) : C.sym_expr =
  let host, offset = lv.node in
  let base, t0 =
    match host with
    | Eva_ast.Var vi ->
      (* Base address of a variable: a marker key (0-bit type, never a C
         expression) whose dependency is the variable's scope sentinel, so
         that scope exit removes every address of the variable. *)
      let marker = mk_elvar (G.zid_of_varinfo vi) aty false in
      lvals := (marker, Base vi) :: !lvals;
      mk_ecast C.TyPtr marker, vi.vtype
    | Eva_ast.Mem p -> tr_exp lvals p, pointee p.typ
  in
  tr_offset lvals base t0 offset

and tr_offset lvals addr t (o : Eva_ast.offset) : C.sym_expr =
  match o with
  | Eva_ast.NoOffset -> addr
  | Eva_ast.Field (fi, o') ->
    if fi.Cil_types.fbitfield <> None then raise Untranslatable;
    let bits, _ = Cil.fieldBitsOffset fi in
    let addr' = mk_ebinop C.BAdd addr (mk_econst_int (Z.of_int bits) Z.zero false) aty in
    tr_offset lvals addr' fi.Cil_types.ftype o'
  | Eva_ast.Index (i, o') ->
    let elt = array_elt t in
    let addr' = mk_ebinop C.BAdd addr (scaled (tr_exp lvals i) (bits_size elt)) aty in
    tr_offset lvals addr' elt o'

(* Translation of a whole expression: [Some (key, read lvalues)] or [None]
   when some sub-expression is not represented in the core (the adapter then
   infers no equality, which is sound). *)
let translate_exp (e : Eva_ast.exp) =
  let lvals = ref [] in
  match tr_exp lvals e with
  | key -> remember key e; Some (key, !lvals)
  | exception Untranslatable -> None
  | exception Cil.Not_representable -> None

let translate_lval (lv : Eva_ast.lval) =
  let lvals = ref [] in
  match tr_lval lvals lv with
  | key -> remember key (Eva_ast.Build.lval lv); Some (key, !lvals)
  | exception Untranslatable -> None
  | exception Cil.Not_representable -> None

(* ------------------------------------------------------------------------ *)
(* State                                                                    *)
(* ------------------------------------------------------------------------ *)

let empty_state : C.eq_domain_state =
  { C.api_eqd_empty with C.eds_modified = z_bottom_hc }

let top_state : C.eq_domain_state =
  { C.api_eqd_top with C.eds_modified = z_top_hc }

type call_init_state = C.call_init_mode

let call_init_state kf : call_init_state =
  let str =
    try Parameters.EqualityCallFunction.find kf
    with Not_found -> Parameters.EqualityCall.get ()
  in
  match str with
  | "all" -> C.CallISCaller
  | "none" -> C.CallISEmpty
  | _ -> C.CallISFormals

module Internal = struct
  include Datatype.Make_with_collections (struct
      include Datatype.Serializable_undefined
      type t = C.eq_domain_state
      let name = "Verified_equality.State"
      let reprs = [ top_state ]
      let compare = cmp_state
      let equal = equal_state
      let hash = hash_state
      let pretty = pretty_state
    end)

  type state = t
  let name = "verified-equality"
  let top = top_state
  let is_included a b = a == b || C.api_eqd_is_included_hc hooks a b
  let join a b = if a == b then a else C.api_eqd_join_hc hooks a b
  let widen _kf _stmt a b = if a == b then a else C.api_eqd_widen_hc hooks a b
  let narrow a b = `Value (if a == b then a else C.api_eqd_narrow_hc hooks a b)
end

module Store = Domain_builder.Complete (Internal)

(* ------------------------------------------------------------------------ *)
(* The domain                                                               *)
(* ------------------------------------------------------------------------ *)

module Make (Context : Domain.Context) (Value : Domain.Value with type context = Context.t) =
struct
  include Internal
  include Store

  let get_cvalue = Value.get Main_values.CVal.key

  type context = Context.t
  type value = Value.t
  type location = Precise_locs.precise_location
  type origin

  let build_context _ = `Value Context.top

  exception Top_location

  let find_loc valuation lval =
    match valuation.Abstract_domain.find_loc lval with
    | `Top -> raise Top_location
    | `Value record -> record.Eval.loc

  (* Memory footprint of a read lvalue, computed by Frama-C as in the native
     [add_one_dep]: the variable itself, or the zone of the lvalue expression
     (cell plus pointer and index dependencies) in the current valuation. *)
  let lval_zone valuation (lv : Eva_ast.lval) : C.zone =
    match lv.node with
    | Eva_ast.Var vi, Eva_ast.NoOffset -> zone_of (Locations.zone_of_varinfo vi)
    | _ ->
      zone_of
        (Eva_ast.PreciseDepsOf.zone_of_exp (find_loc valuation) (Eva_ast.Build.lval lv))

  (* Incrementally registers in the core's dependency map (and reverse index)
     the footprint of every lvalue read by a translated expression via
     [api_eqd_add_dep_hc]. Unchanged or shrinking footprints skip any reverse
     index rebuild in O(log N). May raise [Top_location]. *)
  let register_deps valuation lvals (s : C.eq_domain_state) : C.eq_domain_state =
    List.fold_left
      (fun st (key, source) ->
         match source with
         | Read lv ->
           remember key (Eva_ast.Build.lval lv);
           C.api_eqd_add_dep_hc hooks key (lval_zone valuation lv) st
         | Base vi ->
           (* The address of a variable is constant: any zone is a sound
              footprint. Its scope sentinel is chosen, so that its scope
              exit kills the address as the native domain does, while no
              write to the variable does. *)
           C.api_eqd_add_dep_hc hooks key (sentinel vi) st)
      s lvals

  (* Remove all 'origin' information from the Cvalue component of a value
     (native code, unchanged). *)
  let imprecise_origin =
    match get_cvalue with
    | None -> fun v -> v
    | Some get ->
      fun v ->
        let c = get v in
        if Cvalue.V.is_imprecise c then
          let c' = Cvalue.V.topify_with_origin Origin.unknown c in
          Value.set Main_values.CVal.key c' v
        else v

  (* The equivalents of [key] are given by the core; each is evaluated by the
     oracle through an Eva expression with the same key, and the results are
     narrowed, as in the native [coop_eval].
     Alarms: [Alarmset.all], not the native [Alarmset.none] (issue #198). The
     domain product intersects the alarms of every domain, so [none] would
     erase the [!\dangling] and [\initialized] statuses that cvalue computes
     for [key]: equalities survive [free] and the end of the scope of a
     pointed local, which make pointer values indeterminate without writing
     them. [all] is neutral for the intersection (EvaGlue_core theorem
     [fixed_eq_coop_eval_preserves_alarms]); the narrowed value is kept. *)
  let coop_eval oracle state key =
    match C.api_eqd_find_equivalents key state with
    | [] -> `Value (Value.top, None), Alarmset.all
    | equivalents ->
      let exps = List.filter_map eva_exp_of equivalents in
      if exps = [] then `Value (Value.top, None), Alarmset.all
      else
        let aux acc e =
          let v', _alarms = oracle e in
          Lattice_bounds.Bottom.narrow Value.narrow acc v'
        in
        let v = List.fold_left aux (`Value Value.top) exps in
        let v = Lattice_bounds.Bottom.map (fun v -> imprecise_origin v, None) v in
        v, Alarmset.all

  let extract_expr ~oracle _context state expr =
    if C.api_eqs_is_empty state.C.eds_eqs then `Value (Value.top, None), Alarmset.all
    else
      let expr = Eva_ast.const_fold expr in
      match translate_exp expr with
      | None -> `Value (Value.top, None), Alarmset.all
      | Some (key, _) -> coop_eval oracle state key

  let extract_lval ~oracle _context state lval _location =
    if C.api_eqs_is_empty state.C.eds_eqs then `Value (Value.top, None), Alarmset.all
    else
      match translate_lval lval with
      | None -> `Value (Value.top, None), Alarmset.all
      | Some (key, _) -> coop_eval oracle state key

  let reduce_further state expr value =
    if C.api_eqs_is_empty state.C.eds_eqs then []
    else
      match translate_exp expr with
      | None -> []
      | Some (key, _) ->
        List.filter_map
          (fun k ->
             match eva_exp_of k with
             | Some e when not (Eva_ast.Exp.equal e expr) -> Some (e, value)
             | _ -> None)
          (C.api_eqd_find_equivalents key state)

  let kill kt (zone : Memory_zone.t) state =
    C.api_eqd_prune_empty_deps (C.api_eqd_kill_zone_hc hooks kt (zone_of zone) state)

  let find_val valuation expr =
    match valuation.Abstract_domain.find expr with
    | `Top -> Value.top
    | `Value record -> Lattice_bounds.Bottom.non_bottom record.Eval.value.Eval.v

  let minus_zero = Cvalue.V.inject_float Fval.minus_zero
  let plus_zero = Cvalue.V.inject_float Fval.plus_zero

  let incompatible_zeros v1 v2 =
    let aux v1 v2 = Cvalue.V.(is_included minus_zero v1 && is_included plus_zero v2) in
    aux v1 v2 || aux v2 v1

  (* Facts read from the cvalue component, passed to the core:
     [comparable] (pointer comparability, native guard kept in the adapter
     because the core does not model pointer provenance) and
     [no_signed_zero_conflict] (the core's float guard input). *)
  let cvalue_facts =
    match get_cvalue with
    | None -> fun _ _ _ -> false, false
    | Some get_cvalue ->
      fun valuation e1 e2 ->
        let c1 = get_cvalue (find_val valuation e1)
        and c2 = get_cvalue (find_val valuation e2) in
        Cvalue_forward.are_comparable Cil_types.Req c1 c2,
        not (incompatible_zeros c1 c2)

  let update _valuation state = `Value state

  let is_singleton =
    match get_cvalue with
    | None -> fun _ -> false
    | Some get ->
      (function
        | `Bottom -> true
        | `Value v -> Cvalue.V.cardinal_zero_or_one (get v))

  let expr_cardinal_zero_or_one valuation e =
    match valuation.Abstract_domain.find e with
    | `Top -> false
    | `Value { Eval.value = { Eval.v; _ }; _ } -> is_singleton v

  let expr_is_cardinal_zero_or_one_loc valuation (e : Eva_ast.exp) =
    match e.node with
    | Eva_ast.Lval lv -> begin
        match valuation.Abstract_domain.find_loc lv with
        | `Top -> false
        | `Value loc -> Precise_locs.cardinal_zero_or_one loc.Eval.loc
      end
    | _ -> false

  let indeterminate_copy = function
    | Eval.Assign _ -> false
    | Eval.Copy (_loc, value) -> not value.Eval.initialized || value.Eval.escaping

  let assign ~pos:_ (left_value : _ Eval.left_value) right_expr value valuation state =
    let left_loc = Precise_locs.imprecise_location left_value.Eval.lloc in
    let write_zone = zone_of (Locations.enumerate_valid_bits Locations.Write left_loc) in
    let killed () =
      `Value (C.api_eqd_prune_empty_deps (C.api_eqd_kill_zone_hc hooks C.KModified write_zone state))
    in
    let lval = left_value.Eval.lval in
    (* Native preconditions on the Eva side: aggregate destination,
       indeterminate copy, volatile accesses, singleton value at a singleton
       location (inferred by cvalue anyway). *)
    if not (Ast_types.C.is_scalar lval.typ) || indeterminate_copy value
       || valuation.Abstract_domain.is_volatile (`Lval lval)
       || valuation.Abstract_domain.is_volatile (`Expr right_expr)
       || (is_singleton (Eval.value_assigned value) && Locations.cardinal_zero_or_one left_loc)
    then killed ()
    else
      let right_expr = Eva_ast.const_fold right_expr in
      match translate_lval lval, translate_exp right_expr with
      | Some (lkey, llvals), Some (rkey, rlvals) -> begin
          try
            let state = register_deps valuation (llvals @ rlvals) state in
            (* The core kills [write_zone], then unites [lkey] and [rkey] only
               if neither the value of the right expression nor the address
               of the left lvalue depends on [write_zone]. *)
            `Value (C.api_eqd_prune_empty_deps (C.api_eqd_assign_hc hooks lkey rkey write_zone state))
          with Top_location -> killed ()
        end
      | _ -> killed ()

  (* Formal/actual pairs for the core's [start_call]. *)
  let formals_of valuation (call : (_, _) Eval.call) state =
    List.fold_left
      (fun (pairs, state) (arg : (_, _) Eval.argument) ->
         if is_singleton (Eval.value_assigned arg.Eval.avalue)
         || valuation.Abstract_domain.is_volatile (`Expr arg.Eval.concrete)
         then (pairs, state)
         else
           let actual = Eva_ast.const_fold arg.Eval.concrete in
           match translate_lval (Eva_ast.Build.var arg.Eval.formal), translate_exp actual with
           | Some (fkey, flvals), Some (akey, alvals) -> begin
               try
                 let state = register_deps valuation (flvals @ alvals) state in
                 let wz = zone_of (Locations.zone_of_varinfo arg.Eval.formal) in
                 (((fkey, akey), wz) :: pairs, state)
               with Top_location -> (pairs, state)
             end
           | _ -> (pairs, state))
      ([], state) call.Eval.arguments
    |> fun (pairs, state) -> List.rev pairs, state

  let assume ~pos:_ expr positive valuation state =
    match positive, (expr : Eva_ast.exp).node with
    | true, Eva_ast.BinOp (Eva_ast.Eq, e1, e2, _)
    | false, Eva_ast.BinOp (Eva_ast.Ne, e1, e2, _) ->
      let comparable, no_signed_zero_conflict = cvalue_facts valuation e1 e2 in
      if not comparable
      || valuation.Abstract_domain.is_volatile (`Expr e1)
      || valuation.Abstract_domain.is_volatile (`Expr e2)
      || not (Ast_types.C.is_scalar e1.typ)
      || (expr_is_cardinal_zero_or_one_loc valuation e1 && expr_cardinal_zero_or_one valuation e2)
      || (expr_is_cardinal_zero_or_one_loc valuation e2 && expr_cardinal_zero_or_one valuation e1)
      then `Value state
      else begin
        let e1 = Eva_ast.const_fold e1 and e2 = Eva_ast.const_fold e2 in
        match translate_exp e1, translate_exp e2 with
        | Some (k1, l1), Some (k2, l2) -> begin
            try
              let state = register_deps valuation (l1 @ l2) state in
              (* The core refuses volatile keys, mismatched scalar types and,
                 for floating-point types, a possible -0./+0. pair. *)
              `Value (C.api_eqd_assume_eq_hc hooks k1 k2 no_signed_zero_conflict state)
            with Top_location -> `Value state
          end
        | _ -> `Value state
      end
    | _ -> `Value state

  let subst_of (r : Eval.recursion) =
    List.map (fun (a, b) -> (G.zid_of_varinfo a, G.zid_of_varinfo b)) r.Eval.substitution

  let start_call ~pos:_ (call : (_, _) Eval.call) recursion valuation state =
    let mode = call_init_state call.Eval.kf in
    match recursion with
    | Some (r : Eval.recursion) ->
      let withdrawal = G.zids_of_hptset r.Eval.base_withdrawal in
      `Value
        (C.api_eqd_prune_empty_deps
           (C.api_eqd_start_recursive_call_hc hooks mode (subst_of r) withdrawal state))
    | None ->
      match mode with
      | C.CallISEmpty -> `Value empty_state
      | C.CallISFormals ->
        let formals, init_st = formals_of valuation call empty_state in
        `Value
          (C.api_eqd_prune_empty_deps
             (C.api_eqd_start_call_hc hooks C.CallISFormals formals init_st))
      | C.CallISCaller ->
        let formals, init_st = formals_of valuation call state in
        `Value
          (C.api_eqd_prune_empty_deps
             (C.api_eqd_start_call_hc hooks C.CallISCaller formals init_st))

  let finalize_call ~pos:_ (call : (_, _) Eval.call) recursion ~pre ~post =
    let mode = call_init_state call.Eval.kf in
    match recursion with
    | None -> `Value (C.api_eqd_prune_empty_deps (C.api_eqd_finalize_call_hc hooks mode pre post))
    | Some (r : Eval.recursion) ->
      let withdrawal = G.zids_of_hptset r.Eval.base_withdrawal in
      `Value
        (C.api_eqd_prune_empty_deps
           (C.api_eqd_finalize_recursive_call_hc hooks mode (subst_of r) withdrawal pre post))

  let show_expr _valuation state fmt expr =
    if not (C.api_eqs_is_empty state.C.eds_eqs) then
      match translate_exp expr with
      | None -> ()
      | Some (key, _) ->
        match C.api_eqs_find key state.C.eds_eqs with
        | Some c -> pretty_class fmt c
        | None -> ()

  let logic_assign _assigns location state =
    let loc = Precise_locs.imprecise_location location in
    kill C.KModified (Locations.enumerate_valid_bits Locations.Write loc) state

  let enter_scope _kind vars state =
    if C.api_eqs_is_empty state.C.eds_eqs then state
    else C.api_eqd_prune_empty_deps (C.api_eqd_enter_scope_hc hooks (zone_of_vars vars) state)

  let leave_scope _kf vars state =
    if C.api_eqs_is_empty state.C.eds_eqs then state
    else C.api_eqd_prune_empty_deps (C.api_eqd_leave_scope_hc hooks (zone_of_vars vars) state)

  let empty () = empty_state
  let initialize_variable _ _ ~initialized:_ _ state = state
  let initialize_variable_using_type _ _ state = state

  (* Mem_exec. [relate] is computed by the core ([api_eqd_relate]: empty when
     no equalities are tracked, top otherwise). [filter] and [reuse] are the
     identity and [previous_output] of Domain_builder.Complete, as in the
     native domain; [overwrite] is a core kill. *)
  let relate _bases state =
    match C.api_eqd_relate state with
    | C.BSTop -> Base.SetLattice.top
    | C.BSFin [] -> Base.SetLattice.empty
    | C.BSFin _ -> Base.SetLattice.top

  let overwrite bases ~on:state ~by:_ = kill C.KModified (Memory_zone.of_bases bases) state
end

module Functor = struct
  type location = Precise_locs.precise_location
  let location_dependencies = Main_locations.ploc
  module Make (Ctx : Domain.Context) (V : Domain.Value with type context = Ctx.t) = Make (Ctx) (V)
end

let registered =
  Eva.Domain.register_functor ~name:"verified-equality" ~priority:9
    ~descr:"Equality domain whose partition, lattice, kills, assignments, \
            assumptions, scopes and calls are the extracted, Rocq-verified \
            Equality_core; expressions keyed with bit-exact float constants."
    (module Functor)
