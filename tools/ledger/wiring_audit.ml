(* Static audit of how hand-written OCaml calls extracted Rocq code.

   It reads the typed trees that the OCaml compiler writes next to the object files (`.cmt`), so
   module aliases, `open` and local modules are already resolved by the type checker. A call is a
   core call when the module it resolves to has a name ending in the core suffix (default `_rocq`,
   the name of every extracted module).

   What it reports, per source file:

     constant_arguments   a core call whose arguments are all closed constants
     synthetic_arguments  a core call whose arguments are all closed constants or made-up data
                          (`List.map (fun _ -> c) xs`, `List.init n (fun _ -> c)`, `Option.map (fun _ -> c) o`)
     partly_synthetic_arguments   a core call with one such made-up argument next to a live one
     partly_constant_record       a core call given a record with constant fields next to live ones
     unit_argument        a core call whose only argument is `()`
     result_ignored       `ignore (...)` or `... |> ignore` over an expression holding a core call
     result_discarded     `let _ = ...`, or `e1; e2`, discarding an expression holding a core call
     result_unused        `let x = <core call> in body` where `body` never mentions `x`
     identical_branches   `if c then X else X`
     identical_arms       a `match` over a core call whose arms are all the same expression
     constant_probe       a function `unit -> bool` whose body is a closed constant
     dummy_identifier     a value whose name contains `dummy`
     shadowed_binding     a top-level value bound twice in one module, the later one calling a core

   and, for every top-level value that holds a core call, where its result expressions come from:
   `core` when the value returned is a core result (possibly converted), `native` otherwise. A value
   whose results are all `core` is a thin adapter; one with both has a hand-written path.

   `core_calls` lists, per source file and enclosing top-level value, every extracted value it names:
   `sites` counts the applications, `references` every occurrence (an application, a function passed
   as an argument, or a constant read).

   The audit says nothing about run time: a call it accepts may never execute, and a constant
   argument may be legitimate. Run it on the unpatched build as well and subtract, to drop what
   upstream already contains (`wiring_audit.py` does this).

     ocamlfind ocamlopt -package compiler-libs.common -linkpkg wiring_audit.ml -o wiring_audit
     wiring_audit --out report.json [--core-suffix _rocq] [--core-module M]... --cmt-list FILE *)

open Typedtree

let core_suffix = ref "_rocq"
let core_modules : string list ref = ref []

(* ------------------------------------------------------------------------- names *)

let aliases : (string, Path.t) Hashtbl.t = Hashtbl.create 64
let core_values : (string, string) Hashtbl.t = Hashtbl.create 64
let pass_through_candidates : (string, string) Hashtbl.t = Hashtbl.create 64
let pass_through_wrappers : (string, unit) Hashtbl.t = Hashtbl.create 64
let used_locally : (string, unit) Hashtbl.t = Hashtbl.create 64
let member_core_values : (string * string, string * string) Hashtbl.t = Hashtbl.create 64
let patched_added : (string, (int, unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 64
let constants : (string, unit) Hashtbl.t = Hashtbl.create 64
let key id = Ident.unique_name id

(* Modules declared inside a module of the file: (enclosing module, name) -> what the name stands for.
   The type checker leaves `Outer.Alias.f` as written; this resolves `Outer.Alias` to its target. *)
let members : (string * string, Path.t) Hashtbl.t = Hashtbl.create 64

let rec normalize (p : Path.t) : Path.t =
  match p with
  | Path.Pident id -> ( match Hashtbl.find_opt aliases (key id) with Some q -> q | None -> p)
  | Path.Pdot (q, s) -> (
      let q = normalize q in
      match q with
      | Path.Pident id -> ( match Hashtbl.find_opt members (key id, s) with Some target -> target | None -> Path.Pdot (q, s))
      | _ -> Path.Pdot (q, s))
  | Path.Papply (a, b) -> Path.Papply (normalize a, normalize b)
  | Path.Pextra_ty (q, e) -> Path.Pextra_ty (normalize q, e)

(* `Lib__Module` is how dune names the modules of a wrapped library. *)
let demangle component =
  let n = String.length component in
  let rec last i = if i < 1 then 0 else if component.[i] = '_' && component.[i - 1] = '_' then i + 1 else last (i - 1) in
  let start = last (n - 1) in
  if start > 0 && start < n then String.sub component start (n - start) else component

let components p = List.map demangle (String.split_on_char '.' (Path.name (normalize p)))
let display p = String.concat "." (components p)

let ends_with ~suffix s =
  let n = String.length s and m = String.length suffix in
  n >= m && String.lowercase_ascii (String.sub s (n - m) m) = String.lowercase_ascii suffix

let is_core_module name = ends_with ~suffix:!core_suffix name || List.mem name !core_modules

let is_core_path p =
  match List.rev (components p) with
  | [] | [ _ ] -> false
  | _value :: modules -> List.exists is_core_module modules

let last_two p =
  match List.rev (components p) with
  | value :: modul :: _ -> modul ^ "." ^ value
  | [ value ] -> value
  | [] -> ""

let pure_values =
  [ "Z.zero"; "Z.one"; "Z.minus_one"; "Integer.zero"; "Integer.one"; "Integer.minus_one"; "Integer.two";
    "Int64.zero"; "Int64.one"; "Int32.zero"; "Int32.one"; "Stdlib.max_int"; "Stdlib.min_int"; "Q.zero"; "Q.one" ]

let pure_functions =
  [ "Z.of_int"; "Z.of_string"; "Z.of_int64"; "Z.of_int32"; "Z.neg"; "Z.succ"; "Z.pred"; "Z.add"; "Z.sub"; "Z.mul";
    "Z.shift_left"; "Z.pow"; "Integer.of_int"; "Integer.of_string"; "Integer.neg"; "Integer.succ"; "Integer.pred";
    "Integer.add"; "Integer.sub"; "Integer.mul"; "Int64.of_int"; "Int32.of_int"; "Stdlib.~-"; "Stdlib.+";
    "Stdlib.-"; "Stdlib.*"; "Stdlib.not"; "Stdlib.float_of_int"; "Stdlib.@"; "List.rev"; "Q.of_int"; "Q.of_ints" ]

(* ---------------------------------------------------------------------- inspection *)

let head_path e = match e.exp_desc with Texp_ident (p, _, _) -> Some p | _ -> None

let callee_name e =
  match e.exp_desc with
  | Texp_ident (Path.Pident id, _, _) when Hashtbl.mem core_values (key id) -> Some (Hashtbl.find core_values (key id))
  | Texp_ident (Path.Pdot (q, s), _, _) -> (
      match normalize q with
      | Path.Pident outer when Hashtbl.mem member_core_values (key outer, s) ->
          let vid, c = Hashtbl.find member_core_values (key outer, s) in
          if Hashtbl.mem core_values vid then Some c else None
      | _ -> if is_core_path (Path.Pdot (q, s)) then Some (display (Path.Pdot (q, s))) else None)
  | Texp_ident (p, _, _) when is_core_path p -> Some (display p)
  | _ -> None

let arguments args = List.filter_map (fun (_, a) -> match a with Arg x -> Some x | Omitted _ -> None) args
let fully_applied args = List.for_all (fun (_, a) -> match a with Arg _ -> true | Omitted _ -> false) args
let is_unit e = match e.exp_desc with Texp_construct (_, c, []) -> c.Data_types.cstr_name = "()" | _ -> false

let is_core_call e =
  match e.exp_desc with Texp_apply (f, _) -> callee_name f <> None | _ -> callee_name e <> None

let contains_core e =
  let found = ref false in
  let expr sub x =
    if callee_name x <> None then found := true;
    if not !found then Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.expr it e;
  !found

let occurs id e =
  let found = ref false in
  let expr sub x =
    (match x.exp_desc with Texp_ident (Path.Pident other, _, _) when Ident.same id other -> found := true | _ -> ());
    if not !found then Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.expr it e;
  !found

let rec is_const e =
  match e.exp_desc with
  | Texp_constant _ -> true
  | Texp_construct (_, _, args) -> List.for_all is_const args
  | Texp_tuple items -> List.for_all (fun (_, x) -> is_const x) items
  | Texp_array (_, items) -> List.for_all is_const items
  | Texp_variant (_, None) -> true
  | Texp_variant (_, Some x) -> is_const x
  | Texp_record { fields; extended_expression = None; _ } ->
      Array.for_all (fun (_, def) -> match def with Overridden (_, x) -> is_const x | Kept _ -> false) fields
  | Texp_ident (Path.Pident id, _, _) -> Hashtbl.mem constants (key id)
  | Texp_ident (p, _, _) -> List.mem (last_two p) pure_values
  | Texp_apply (f, args) -> (
      fully_applied args
      && List.for_all is_const (arguments args)
      &&
      match head_path f with
      | Some p -> callee_name f <> None || List.mem (last_two p) pure_functions
      | None -> false)
  | _ -> false

let builders = [ "List.map"; "List.rev_map"; "List.init"; "Option.map"; "Array.map"; "Array.init"; "Array.make"; "List.mapi" ]

(* `List.map (fun _ -> c) xs` and its relatives: only the shape of the data is the caller's. *)
let is_synthetic e =
  match e.exp_desc with
  | Texp_apply (f, args) -> (
      match head_path f with
      | Some p when List.mem (last_two p) builders ->
          List.exists
            (fun a ->
              match a.exp_desc with
              | Texp_function ([ { fp_kind = Tparam_pat { pat_desc = Tpat_any; _ }; _ } ], Tfunction_body body) -> is_const body
              | Texp_function ([ { fp_kind = Tparam_pat { pat_desc = Tpat_var (id, _, _); _ }; _ } ], Tfunction_body body) ->
                  is_const body && not (occurs id body)
              | _ -> last_two p = "Array.make" && is_const a)
            (arguments args)
      | _ -> false)
  | _ -> false

let is_partly_constant_record e =
  match e.exp_desc with
  | Texp_record { fields; extended_expression = None; _ } ->
      let constant = ref 0 and live = ref 0 in
      Array.iter
        (fun (_, def) -> match def with Overridden (_, x) -> if is_const x then incr constant else incr live | Kept _ -> incr live)
        fields;
      !constant > 0 && !live > 0
  | _ -> false

let text e =
  let raw = try Format.asprintf "%a" Pprintast.expression (Untypeast.untype_expression e) with _ -> "<unprintable>" in
  let b = Buffer.create (String.length raw) in
  let space = ref false in
  String.iter
    (fun c ->
      if c = ' ' || c = '\n' || c = '\t' || c = '\r' then space := true
      else (
        if !space && Buffer.length b > 0 then Buffer.add_char b ' ';
        space := false;
        Buffer.add_char b c))
    raw;
  Buffer.contents b

let clip s = if String.length s > 200 then String.sub s 0 200 ^ " ..." else s

let returns_bool e =
  match Types.get_desc e.exp_type with Types.Tconstr (p, _, _) -> Path.same p Predef.path_bool | _ -> false

let rec returns_unit e =
  match e.exp_desc with
  | Texp_function (_, Tfunction_body b) -> returns_unit b
  | Texp_function (_, Tfunction_cases { cases = c :: _; _ }) -> returns_unit c.c_rhs
  | _ -> (
      match Types.get_desc e.exp_type with Types.Tconstr (p, [], _) -> Path.same p Predef.path_unit | _ -> false)

(* ------------------------------------------------------------------------ report *)

(* `applications`: the applications of extracted functions a site is about, as (callee, line, column).
   A site about one call names that call; a site about an enclosing expression (a discarded
   `let _ = ...`, a rebound value) names every application inside it. *)
type site = {
  rule : string;
  file : string;
  line : int;
  inside : string;
  callee : string;
  snippet : string;
  applications : (string * int * int) list;
}

type adapter = {
  a_file : string;
  a_line : int;
  a_name : string;
  a_calls : int;
  a_core : int;
  a_native : int;
  a_neutral : int;
  a_try : bool;
}

let sites : site list ref = ref []
let adapters : adapter list ref = ref []
let calls : (string * string * string, int) Hashtbl.t = Hashtbl.create 1024 (* (file, inside, callee) -> applications *)
let references : (string * string * string, int) Hashtbl.t = Hashtbl.create 1024 (* the same key -> occurrences *)
let current = ref "<module>"
let source = ref ""

let position (loc : Location.t) = (loc.loc_start.pos_lnum, loc.loc_start.pos_cnum - loc.loc_start.pos_bol)

let core_applications e =
  let found = ref [] in
  let value_binding sub vb =
    match vb.vb_pat.pat_desc with
    | Tpat_var (id, _, _) when Hashtbl.mem pass_through_wrappers (key id) -> ()
    | _ -> Tast_iterator.default_iterator.value_binding sub vb
  in
  let expr sub x =
    (match x.exp_desc with
    | Texp_apply (f, _) -> (
        match callee_name f with
        | Some c ->
            let line, column = position x.exp_loc in
            found := (c, line, column) :: !found
        | None -> ())
    | _ -> ());
    Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr; value_binding } in
  it.expr it e;
  List.sort_uniq compare !found

let report rule (loc : Location.t) ?(callee = "") ?inside ?within snippet =
  let file = if loc.loc_start.pos_fname = "" then !source else loc.loc_start.pos_fname in
  let inside = Option.value ~default:!current inside in
  let applications =
    match within with
    | Some e -> core_applications e
    | None ->
        if callee = "" then []
        else
          let line, column = position loc in
          [ (callee, line, column) ]
  in
  sites := { rule; file; line = loc.loc_start.pos_lnum; inside; callee; snippet = clip snippet; applications } :: !sites

(* --------------------------------------------------- where a value's results come from *)

type leaf = Core | Native | Neutral

let rec leaves derived e : leaf list =
  match e.exp_desc with
  | Texp_function (_, Tfunction_body b) -> leaves derived b
  | Texp_function (_, Tfunction_cases { cases; _ }) -> List.concat_map (fun c -> leaves derived c.c_rhs) cases
  | Texp_let (_, bindings, body) -> leaves (bind derived bindings) body
  | Texp_sequence (_, b) -> leaves derived b
  | Texp_ifthenelse (_, a, Some b) -> leaves derived a @ leaves derived b
  | Texp_ifthenelse (_, a, None) -> leaves derived a
  | Texp_match (scrutinee, cases, effects, _) ->
      let inner c = if is_derived derived scrutinee then pat_bound_idents c.c_lhs @ derived else derived in
      List.concat_map (fun c -> leaves (inner c) c.c_rhs) cases @ List.concat_map (fun c -> leaves derived c.c_rhs) effects
  | Texp_try (body, handlers, effects) ->
      leaves derived body
      @ List.concat_map (fun c -> leaves derived c.c_rhs) handlers
      @ List.concat_map (fun c -> leaves derived c.c_rhs) effects
  | Texp_struct_item (_, body) -> leaves derived body
  | Texp_assert _ -> [ Neutral ]
  | Texp_apply (f, _) when (match head_path f with
                            | Some p -> List.mem (last_two p) [ "Stdlib.raise"; "Stdlib.failwith"; "Stdlib.invalid_arg"; "Stdlib.raise_notrace" ]
                            | None -> false) -> [ Neutral ]
  | _ -> [ (if is_derived derived e then Core else Native) ]

and bind derived bindings =
  List.fold_left
    (fun acc vb -> if is_derived derived vb.vb_expr then pat_bound_idents vb.vb_pat @ acc else acc)
    derived bindings

and is_derived derived e =
  match e.exp_desc with
  | Texp_ident (Path.Pident id, _, _) -> List.exists (Ident.same id) derived || Hashtbl.mem core_values (key id)
  | Texp_ident (p, _, _) -> is_core_path p || callee_name e <> None
  | Texp_apply (f, args) -> callee_name f <> None || List.exists (is_derived derived) (arguments args)
  | Texp_construct (_, _, args) -> List.exists (is_derived derived) args
  | Texp_tuple items -> List.exists (fun (_, x) -> is_derived derived x) items
  | Texp_field (r, _, _) -> is_derived derived r
  | Texp_record { fields; extended_expression; _ } ->
      (match extended_expression with Some x -> is_derived derived x | None -> false)
      || Array.exists (fun (_, def) -> match def with Overridden (_, x) -> is_derived derived x | Kept _ -> false) fields
  | Texp_let _ | Texp_match _ | Texp_ifthenelse _ | Texp_sequence _ | Texp_try _ | Texp_struct_item _ ->
      List.mem Core (leaves derived e)
  | _ -> false

(* For a `unit`-returning wrapper that delivers its result by raising an exception (e.g., `Hptmap.comp_prefixes`
   raising `Found_prefix`), inspect uncaught `raise`/`raise_notrace` payloads across the body and local helpers. *)
let rec raised_leaves derived e : leaf list =
  match e.exp_desc with
  | Texp_function (_, Tfunction_body b) -> raised_leaves derived b
  | Texp_function (_, Tfunction_cases { cases; _ }) -> List.concat_map (fun c -> raised_leaves derived c.c_rhs) cases
  | Texp_let (_, bindings, body) ->
      let derived' = bind derived bindings in
      List.concat_map (fun vb -> raised_leaves derived' vb.vb_expr) bindings @ raised_leaves derived' body
  | Texp_sequence (a, b) -> raised_leaves derived a @ raised_leaves derived b
  | Texp_ifthenelse (c, a, Some b) -> raised_leaves derived c @ raised_leaves derived a @ raised_leaves derived b
  | Texp_ifthenelse (c, a, None) -> raised_leaves derived c @ raised_leaves derived a
  | Texp_match (scrutinee, cases, effects, _) ->
      let inner c = if is_derived derived scrutinee then pat_bound_idents c.c_lhs @ derived else derived in
      raised_leaves derived scrutinee
      @ List.concat_map (fun c -> raised_leaves (inner c) c.c_rhs) cases
      @ List.concat_map (fun c -> raised_leaves derived c.c_rhs) effects
  | Texp_try (_, handlers, effects) ->
      (* Exceptions raised in the `try` body may be caught locally, so only inspect uncaught handler/effect raises. *)
      List.concat_map (fun c -> raised_leaves derived c.c_rhs) handlers
      @ List.concat_map (fun c -> raised_leaves derived c.c_rhs) effects
  | Texp_struct_item (_, body) -> raised_leaves derived body
  | Texp_apply (f, args) -> (
      match head_path f with
      | Some p when List.mem (last_two p) [ "Stdlib.raise"; "Stdlib.raise_notrace" ] ->
          [ (if List.exists (is_derived derived) (arguments args) then Core else Native) ]
      | _ -> List.concat_map (raised_leaves derived) (arguments args))
  | _ -> []

let count_core_calls e =
  let n = ref 0 in
  let value_binding sub vb =
    match vb.vb_pat.pat_desc with
    | Tpat_var (id, _, _) when Hashtbl.mem pass_through_wrappers (key id) -> ()
    | _ -> Tast_iterator.default_iterator.value_binding sub vb
  in
  let expr sub x =
    (match x.exp_desc with Texp_apply (f, _) when callee_name f <> None -> incr n | _ -> ());
    Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr; value_binding } in
  it.expr it e;
  !n

let has_try e =
  let found = ref false in
  let expr sub x =
    (match x.exp_desc with Texp_try _ -> found := true | _ -> ());
    Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.expr it e;
  !found

(* --------------------------------------------------------------------- traversal *)

let strip_module me =
  let rec go me = match me.mod_desc with Tmod_constraint (inner, _, _, _) -> go inner | _ -> me in
  go me

let add_alias id me =
  match (strip_module me).mod_desc with Tmod_ident (p, _) -> Hashtbl.replace aliases (key id) (normalize p) | _ -> ()

let add_members outer me =
  match (strip_module me).mod_desc with
  | Tmod_structure str ->
      List.iter
        (fun item ->
          match item.str_desc with
          | Tstr_module { mb_id = Some inner; mb_expr; _ } ->
              let target =
                match (strip_module mb_expr).mod_desc with Tmod_ident (p, _) -> normalize p | _ -> Path.Pident inner
              in
              Hashtbl.replace members (key outer, Ident.name inner) target
          | _ -> ())
        str.str_items
  | _ -> ()

let pattern_name (p : pattern) = match p.pat_desc with Tpat_var (id, name, _) -> Some (id, name.txt) | _ -> None
let lowercase_contains s sub =
  let s = String.lowercase_ascii s and n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let note_binding vb =
  match pattern_name vb.vb_pat with
  | Some (_, name) -> if lowercase_contains name "dummy" then report "dummy_identifier" vb.vb_loc name
  | None -> ()

let is_arrow_type e = match Types.get_desc e.exp_type with Types.Tarrow _ -> true | _ -> false

let simple_param (fp : function_param) =
  match fp.fp_kind with
  | Tparam_pat { pat_desc = Tpat_var (id, _, _); _ } -> Some (Some id)
  | Tparam_pat { pat_desc = Tpat_construct (_, c, [], _); _ } when c.Data_types.cstr_name = "()" -> Some None
  | _ -> None

let is_param params e =
  match e.exp_desc with Texp_ident (Path.Pident id, _, _) -> List.exists (Ident.same id) params | _ -> false

let rec peel_wrapper has_fun params e =
  match e.exp_desc with
  | Texp_function (fps, Tfunction_body body) ->
      let rec collect acc = function
        | [] -> Some acc
        | fp :: rest -> (
            match simple_param fp with
            | Some (Some id) -> collect (id :: acc) rest
            | Some None -> collect acc rest
            | None -> None)
      in
      (match collect params fps with Some params' -> peel_wrapper true params' body | None -> None)
  | Texp_struct_item ({ str_desc = Tstr_module _ | Tstr_open _; _ }, body) -> peel_wrapper has_fun params body
  | _ -> Some (has_fun, params, e)

(* A pass-through forwarding wrapper: a point-free alias (`let f = Core.g`), a partial application
   with closed constants (`let f = Core.g c`), or an eta-expanded wrapper
   `let f p1 ... pk = [let module M = ... in] Core.g a1 ... am` whose arguments are parameters,
   closed constants, or core values, with no domain marshaling or control flow. *)
let pass_through_callee e =
  match peel_wrapper false [] e with
  | None -> None
  | Some (false, _, body) -> (
      match callee_name body with
      | Some c -> Some c
      | None -> (
          match body.exp_desc with
          | Texp_apply (fn, args) when is_arrow_type body -> (
              match callee_name fn with
              | Some c ->
                  let given = arguments args in
                  if given <> [] && List.for_all (fun a -> is_const a || callee_name a <> None) given then Some c
                  else None
              | None -> None)
          | _ -> None))
  | Some (true, params, body) -> (
      match body.exp_desc with
      | Texp_apply (fn, args) -> (
          match callee_name fn with
          | Some c ->
              let given = arguments args in
              let all_passthrough =
                given <> [] && List.for_all (fun a -> is_param params a || is_const a || callee_name a <> None) given
              in
              let forwards_input =
                List.exists (is_param params) given || (params = [] && List.for_all is_unit given)
              in
              if all_passthrough && forwards_input then Some c else None
          | None -> None)
      | _ -> None)

let add_member_core_values outer me =
  match (strip_module me).mod_desc with
  | Tmod_structure str ->
      List.iter
        (fun item ->
          match item.str_desc with
          | Tstr_value (_, bindings) ->
              List.iter
                (fun vb ->
                  match pattern_name vb.vb_pat with
                  | Some (id, name) -> (
                      match Hashtbl.find_opt pass_through_candidates (key id) with
                      | Some c -> Hashtbl.replace member_core_values (key outer, name) (key id, c)
                      | None -> ())
                  | None -> ())
                bindings
          | _ -> ())
        str.str_items
  | _ -> ()

let written_path path =
  let suf = ".pp.ml" in
  let n = String.length path and m = String.length suf in
  if n >= m && String.sub path (n - m) m = suf then String.sub path 0 (n - m) ^ ".ml" else path

let is_upstream_binding (loc : Location.t) =
  let file = written_path (if loc.loc_start.pos_fname = "" then !source else loc.loc_start.pos_fname) in
  match Hashtbl.find_opt patched_added file with
  | None -> false
  | Some lines -> not (Hashtbl.mem lines loc.loc_start.pos_lnum)

(* First pass over a file: module aliases, values that are another name or pass-through forwarding
   wrapper of a core function, and values bound to a closed constant. Bindings come before their
   uses, so one pass in order is enough, followed by a local-usage scan so only pass-through
   wrappers actually referenced within the file are inlined into their callers (leaving exported
   thin adapters that are not called locally, and pre-existing upstream Frama-C functions whose
   headers were not added by the fork, to be audited as adapters). *)
let learn =
  let value_binding sub vb =
    Tast_iterator.default_iterator.value_binding sub vb;
    match pattern_name vb.vb_pat with
    | Some (id, _) ->
        (if not (is_upstream_binding vb.vb_loc) then
           match pass_through_callee vb.vb_expr with
           | Some c ->
               Hashtbl.replace core_values (key id) c;
               Hashtbl.replace pass_through_candidates (key id) c
           | None -> ());
        if is_const vb.vb_expr then Hashtbl.replace constants (key id) ()
    | None -> ()
  in
  let module_binding sub mb =
    (match mb.mb_id with
    | Some id ->
        add_alias id mb.mb_expr;
        add_members id mb.mb_expr
    | None -> ());
    Tast_iterator.default_iterator.module_binding sub mb;
    match mb.mb_id with Some id -> add_member_core_values id mb.mb_expr | None -> ()
  in
  { Tast_iterator.default_iterator with value_binding; module_binding }

let mark_uses =
  let expr sub e =
    (match e.exp_desc with
    | Texp_ident (Path.Pident id, _, _) -> Hashtbl.replace used_locally (key id) ()
    | Texp_ident (Path.Pdot (q, s), _, _) -> (
        match normalize q with
        | Path.Pident outer -> (
            match Hashtbl.find_opt member_core_values (key outer, s) with
            | Some (vid, _) -> Hashtbl.replace used_locally vid ()
            | None -> ())
        | _ -> ())
    | _ -> ());
    Tast_iterator.default_iterator.expr sub e
  in
  { Tast_iterator.default_iterator with expr }

let finalize_pass_throughs () =
  Hashtbl.iter
    (fun k _ ->
      if Hashtbl.mem used_locally k then Hashtbl.replace pass_through_wrappers k ()
      else Hashtbl.remove core_values k)
    pass_through_candidates

let depth = ref 0

let expr sub e =
  (match callee_name e with
  | Some callee ->
      let file = if e.exp_loc.loc_start.pos_fname = "" then !source else e.exp_loc.loc_start.pos_fname in
      let k = (file, !current, callee) in
      Hashtbl.replace references k (1 + Option.value ~default:0 (Hashtbl.find_opt references k))
  | None -> ());
  (match e.exp_desc with
  | Texp_let (_, bindings, body) ->
      List.iter
        (fun vb ->
          note_binding vb;
          match vb.vb_pat.pat_desc with
          | Tpat_any when contains_core vb.vb_expr ->
              report "result_discarded" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
          | Tpat_var (id, _, _) when is_core_call vb.vb_expr && not (occurs id body) ->
              report "result_unused" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
          | _ -> ())
        bindings
  | Texp_apply (f, args) -> (
      let given = arguments args in
      match callee_name f with
      | Some callee ->
          let file = if e.exp_loc.loc_start.pos_fname = "" then !source else e.exp_loc.loc_start.pos_fname in
          let k = (file, !current, callee) in
          Hashtbl.replace calls k (1 + Option.value ~default:0 (Hashtbl.find_opt calls k));
          if given <> [] && fully_applied args && List.for_all is_const given then
            report (if List.for_all is_unit given then "unit_argument" else "constant_arguments") e.exp_loc ~callee (text e)
          else if given <> [] && fully_applied args && List.for_all (fun a -> is_const a || is_synthetic a) given then
            report "synthetic_arguments" e.exp_loc ~callee (text e)
          else (
            if List.exists is_synthetic given then report "partly_synthetic_arguments" e.exp_loc ~callee (text e);
            if List.exists is_partly_constant_record given then report "partly_constant_record" e.exp_loc ~callee (text e))
      | None -> (
          match (Option.map last_two (head_path f), given) with
          | Some "Stdlib.ignore", [ a ] when contains_core a -> report "result_ignored" e.exp_loc ~within:a (text e)
          | Some "Stdlib.|>", [ a; g ] when (match head_path g with Some p -> last_two p = "Stdlib.ignore" | None -> false)
                                            && contains_core a ->
              report "result_ignored" e.exp_loc ~within:a (text e)
          | _ -> ()))
  | Texp_sequence (first, _) when is_core_call first ->
      report "result_discarded" first.exp_loc ~within:first (text first)
  | Texp_ifthenelse (_, a, Some b) when text a = text b -> report "identical_branches" e.exp_loc (text e)
  | Texp_match (scrutinee, (first :: _ :: _ as cases), _, _)
    when contains_core scrutinee
         && List.for_all (fun c -> c.c_guard = None && text c.c_rhs = text first.c_rhs) cases ->
      report "identical_arms" e.exp_loc ~within:scrutinee (text e)
  | _ -> ());
  Tast_iterator.default_iterator.expr sub e

let value_binding sub vb =
  let outer = !current in
  let is_pt =
    match pattern_name vb.vb_pat with Some (id, _) -> Hashtbl.mem pass_through_wrappers (key id) | None -> false
  in
  if is_pt then (if !depth = 0 then note_binding vb)
  else (
    if !depth = 0 then (
      (match pattern_name vb.vb_pat with Some (_, name) -> current := name | None -> current := "_");
      note_binding vb;
      (match vb.vb_pat.pat_desc with
      | Tpat_any when contains_core vb.vb_expr -> report "result_discarded" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
      | _ -> ());
      (match vb.vb_expr.exp_desc with
      | Texp_function ([ { fp_kind = Tparam_pat { pat_desc = Tpat_construct (_, c, [], _); _ }; _ } ], Tfunction_body body)
        when c.Data_types.cstr_name = "()" && returns_bool body && is_const body ->
          report "constant_probe" vb.vb_loc (text vb.vb_expr)
      | _ -> ());
      let n = count_core_calls vb.vb_expr in
      if n > 0 then (
        let direct = leaves [] vb.vb_expr in
        let found =
          if returns_unit vb.vb_expr then
            match raised_leaves [] vb.vb_expr with
            | raised when List.mem Core raised -> raised
            | _ -> direct
          else direct
        in
        let count kind = List.length (List.filter (( = ) kind) found) in
        adapters :=
          {
            a_file = (if vb.vb_loc.loc_start.pos_fname = "" then !source else vb.vb_loc.loc_start.pos_fname);
            a_line = vb.vb_loc.loc_start.pos_lnum;
            a_name = !current;
            a_calls = n;
            a_core = count Core;
            a_native = count Native;
            a_neutral = count Neutral;
            a_try = has_try vb.vb_expr;
          }
          :: !adapters));
    incr depth;
    Tast_iterator.default_iterator.value_binding sub vb;
    decr depth;
    if !depth = 0 then current := outer)

let structure sub (str : structure) =
  let seen : (string, Location.t) Hashtbl.t = Hashtbl.create 64 in
  List.iter
    (fun item ->
      match item.str_desc with
      | Tstr_value (_, bindings) when !depth = 0 ->
          List.iter
            (fun vb ->
              match pattern_name vb.vb_pat with
              | Some (_, name) ->
                  (match Hashtbl.find_opt seen name with
                  | Some earlier when contains_core vb.vb_expr ->
                      report "shadowed_binding" vb.vb_loc ~inside:name ~within:vb.vb_expr
                        (Printf.sprintf "%s is also bound at line %d" name earlier.loc_start.pos_lnum)
                  | _ -> ());
                  Hashtbl.replace seen name vb.vb_loc
              | None -> ())
            bindings
      | _ -> ())
    str.str_items;
  Tast_iterator.default_iterator.structure sub str

let iterator = { Tast_iterator.default_iterator with expr; value_binding; structure }

(* -------------------------------------------------------------------------- JSON *)

let json_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let load_patched_added path =
  let ic = open_in path in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" then
         match String.split_on_char '\t' line with
         | [ file; nums ] ->
             let tbl = Hashtbl.create 32 in
             List.iter
               (fun s -> if s <> "" then Hashtbl.replace tbl (int_of_string s) ())
               (String.split_on_char ',' nums);
             Hashtbl.replace patched_added file tbl
         | [ file ] -> Hashtbl.replace patched_added file (Hashtbl.create 1)
         | _ -> ()
     done
   with End_of_file -> ());
  close_in ic

let () =
  let out = ref "" and list_file = ref "" and patched_added_file = ref "" and files = ref [] in
  Arg.parse
    [
      ("--out", Arg.Set_string out, "FILE  where to write the report (JSON)");
      ("--cmt-list", Arg.Set_string list_file, "FILE  one .cmt path per line");
      ("--patched-added", Arg.Set_string patched_added_file, "FILE  fork-added lines per patched upstream file");
      ("--core-suffix", Arg.Set_string core_suffix, "S  suffix of the names of extracted modules (default _rocq)");
      ("--core-module", Arg.String (fun m -> core_modules := m :: !core_modules), "M  a further extracted module");
    ]
    (fun f -> files := f :: !files)
    "wiring_audit --out FILE [--cmt-list FILE] [--patched-added FILE] [file.cmt ...]";
  if !patched_added_file <> "" then load_patched_added !patched_added_file;
  if !list_file <> "" then (
    let ic = open_in !list_file in
    (try
       while true do
         let line = String.trim (input_line ic) in
         if line <> "" then files := line :: !files
       done
     with End_of_file -> ());
    close_in ic);
  let read = ref 0 and unreadable = ref [] and audited = ref [] in
  List.iter
    (fun path ->
      match Cmt_format.read_cmt path with
      | exception e -> unreadable := (path ^ ": " ^ Printexc.to_string e) :: !unreadable
      | info -> (
          match info.cmt_annots with
          | Implementation str ->
              incr read;
              (* Identifier stamps restart in every compilation unit: what one file taught says nothing of the next. *)
              Hashtbl.reset aliases;
              Hashtbl.reset members;
              Hashtbl.reset core_values;
              Hashtbl.reset pass_through_candidates;
              Hashtbl.reset pass_through_wrappers;
              Hashtbl.reset used_locally;
              Hashtbl.reset member_core_values;
              Hashtbl.reset constants;
              source := Option.value ~default:path info.cmt_sourcefile;
              audited := !source :: !audited;
              current := "<module>";
              depth := 0;
              learn.structure learn str;
              mark_uses.structure mark_uses str;
              finalize_pass_throughs ();
              iterator.structure iterator str
          | _ -> ()))
    (List.sort compare !files);
  let oc = if !out = "" then stdout else open_out !out in
  let field k v = Printf.sprintf "%s: %s" (json_string k) v in
  let obj fields = "{" ^ String.concat ", " fields ^ "}" in
  let arr items = "[\n    " ^ String.concat ",\n    " items ^ "\n  ]" in
  let sites_json =
    List.sort compare !sites
    |> List.map (fun s ->
           obj
             [
               field "file" (json_string s.file);
               field "line" (string_of_int s.line);
               field "rule" (json_string s.rule);
               field "inside" (json_string s.inside);
               field "callee" (json_string s.callee);
               field "applications"
                 ("["
                 ^ String.concat ", "
                     (List.map
                        (fun (c, line, column) ->
                          obj [ field "callee" (json_string c); field "line" (string_of_int line); field "column" (string_of_int column) ])
                        s.applications)
                 ^ "]");
               field "text" (json_string s.snippet);
             ])
  in
  let adapters_json =
    List.sort compare !adapters
    |> List.map (fun a ->
           obj
             [
               field "file" (json_string a.a_file);
               field "line" (string_of_int a.a_line);
               field "value" (json_string a.a_name);
               field "core_calls" (string_of_int a.a_calls);
               field "results_core" (string_of_int a.a_core);
               field "results_native" (string_of_int a.a_native);
               field "results_neutral" (string_of_int a.a_neutral);
               field "has_try" (string_of_bool a.a_try);
             ])
  in
  let calls_json =
    Hashtbl.fold (fun (file, inside, callee) n acc -> (file, inside, callee, n) :: acc) references []
    |> List.sort compare
    |> List.map (fun (file, inside, callee, n) ->
           obj
             [
               field "file" (json_string file);
               field "inside" (json_string inside);
               field "callee" (json_string callee);
               field "sites" (string_of_int (Option.value ~default:0 (Hashtbl.find_opt calls (file, inside, callee))));
               field "references" (string_of_int n);
             ])
  in
  Printf.fprintf oc "{\n  %s,\n  %s,\n  %s,\n  %s,\n  %s,\n  %s,\n  %s\n}\n"
    (field "core_suffix" (json_string !core_suffix))
    (field "implementations_read" (string_of_int !read))
    (field "unreadable" (arr (List.map json_string (List.sort compare !unreadable))))
    (field "sources" (arr (List.map json_string (List.sort_uniq compare !audited))))
    (field "sites" (arr sites_json))
    (field "values_calling_a_core" (arr adapters_json))
    (field "core_calls" (arr calls_json));
  if !out <> "" then close_out oc
