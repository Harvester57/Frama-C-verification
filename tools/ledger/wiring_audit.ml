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
     result_logged_only   `let x = <core call> in body` (or direct expression) where `x` only flows to logging/printing
     hash_as_argument     a core call whose arguments directly or via local binding derive from a `*.hash` function
     option_payload_discarded  `Option.is_some` / `Option.is_none` or `match` discarding a structured `'a option` payload
     set_laundering       a call whose result is prepended to its own input list and fed to a deduplicating set constructor
     tautological_guard   a `bool`-returning core call whose structured record/ADT argument is constant-shape synthetic state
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
let used_as_value : (string, unit) Hashtbl.t = Hashtbl.create 64
let local_use_count : (string, int) Hashtbl.t = Hashtbl.create 64
let identity_fns : (string, unit) Hashtbl.t = Hashtbl.create 32
let decode_helpers : (string, expression) Hashtbl.t = Hashtbl.create 32
let core_forwarding_helpers : (string, int list * string) Hashtbl.t = Hashtbl.create 64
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

(* ------------------------------------------------------ anti-gaming predicates *)

let starts_with ~prefix s =
  let n = String.length s and m = String.length prefix in
  n >= m && String.sub s 0 m = prefix

let lowercase_contains s sub =
  let s = String.lowercase_ascii s and n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let rec apply_head e = match e.exp_desc with Texp_apply (f, _) -> apply_head f | _ -> e

let logging_mods = [ "Options"; "Self"; "Kernel"; "Log" ]
let logging_fns = [ "debug"; "feedback"; "result"; "warning"; "log"; "lfeedback"; "lresult" ]
let format_sink_fns = [ "printf"; "eprintf"; "ifprintf"; "dprintf"; "kdprintf" ]
let printf_sink_fns = [ "printf"; "eprintf"; "ifprintf" ]
let channel_printf_fns = [ "Format.fprintf"; "Format.kfprintf"; "Printf.fprintf"; "Printf.kfprintf" ]
let global_output_channels = [ "Format.std_formatter"; "Format.err_formatter"; "Stdlib.stdout"; "Stdlib.stderr" ]

let stdlib_print_fns =
  [ "print_string"; "print_int"; "print_float"; "print_char"; "print_endline"; "print_newline";
    "prerr_string"; "prerr_int"; "prerr_float"; "prerr_char"; "prerr_endline"; "prerr_newline" ]

let is_logging_path p =
  match List.rev (components p) with
  | fn :: modul :: _ ->
      fn = "debug"
      || (List.mem fn logging_fns
         && (List.mem modul logging_mods
            || ends_with ~suffix:"options" modul
            || ends_with ~suffix:"parameters" modul))
      || (modul = "Format" && List.mem fn format_sink_fns)
      || (modul = "Printf" && List.mem fn printf_sink_fns)
      || (modul = "Pretty_utils" && fn = "nullprintf")
      || (modul = "Stdlib" && List.mem fn stdlib_print_fns)
  | _ -> false

let is_global_channel e =
  match head_path e with Some p -> List.mem (last_two p) global_output_channels | None -> false

let is_logging_call f given =
  match head_path (apply_head f) with
  | Some p ->
      is_logging_path p
      || (List.mem (last_two p) channel_printf_fns && List.exists is_global_channel given)
  | None -> false

let format_or_proj_fns =
  [ "Printf.sprintf"; "Format.asprintf"; "Format.kasprintf"; "Pretty_utils.sfprintf"; "Pretty_utils.to_string";
    "Z.to_string"; "Z.to_int"; "Stdlib.string_of_int"; "Stdlib.string_of_bool"; "Stdlib.string_of_float";
    "List.length"; "Stdlib.fst"; "Stdlib.snd" ]

let is_pure_format_or_proj e =
  match e.exp_desc with
  | Texp_ident _ | Texp_field _ | Texp_tuple _ | Texp_construct _ -> true
  | Texp_apply (f, _) -> (
      match head_path (apply_head f) with Some p -> List.mem (last_two p) format_or_proj_fns | None -> false)
  | _ -> false

(* Check whether every occurrence of any id in [ids] inside [e] appears solely inside an argument to
   a logging/printing function. Returns (seen_in_log, seen_outside_log). *)
let logging_usage (ids : Ident.t list) (e : expression) : bool * bool =
  let seen_in_log = ref false and seen_outside_log = ref false in
  let rec walk in_log watched x =
    match x.exp_desc with
    | Texp_ident (Path.Pident other, _, _) when List.exists (Ident.same other) watched ->
        if in_log then seen_in_log := true else seen_outside_log := true
    | Texp_apply (f, args) ->
        let given = arguments args in
        let arg_in_log = in_log || is_logging_call f given in
        walk in_log watched f;
        List.iter (walk arg_in_log watched) given
    | Texp_let (_, bindings, body) when not in_log ->
        let extra = ref [] in
        List.iter
          (fun vb ->
            let mentions = List.exists (fun id -> occurs id vb.vb_expr) watched in
            if mentions && is_pure_format_or_proj vb.vb_expr && pat_bound_idents vb.vb_pat <> [] then
              extra := pat_bound_idents vb.vb_pat @ !extra
            else walk false watched vb.vb_expr)
          bindings;
        walk false (!extra @ watched) body
    | _ ->
        let it = { Tast_iterator.default_iterator with expr = (fun _ sub_e -> walk in_log watched sub_e) } in
        Tast_iterator.default_iterator.expr it x
  in
  walk false ids e;
  (!seen_in_log, !seen_outside_log)

let is_hash_path p =
  match List.rev (components p) with
  | fn :: _modul :: _ -> fn = "hash" || fn = "seeded_hash" || fn = "hash_param"
  | _ -> false

let contains_hash (hash_locals : Ident.t list) (e : expression) : bool =
  let found = ref false in
  let expr sub x =
    (match x.exp_desc with
    | Texp_ident (Path.Pident id, _, _) when List.exists (Ident.same id) hash_locals -> found := true
    | Texp_ident (p, _, _) when is_hash_path p -> found := true
    | Texp_apply (f, _) -> ( match head_path f with Some p when is_hash_path p -> found := true | _ -> ())
    | _ -> ());
    if not !found then Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.expr it e;
  !found

let option_payload_type (ty : Types.type_expr) : Types.type_expr option =
  match Types.get_desc ty with
  | Types.Tconstr (p, [ arg ], _) when Path.same p Predef.path_option -> Some arg
  | _ -> None

let is_structured_payload (ty : Types.type_expr) : bool =
  match Types.get_desc ty with
  | Types.Tconstr (p, _, _) ->
      not (Path.same p Predef.path_unit || Path.same p Predef.path_int || Path.same p Predef.path_bool)
  | Types.Ttuple _ | Types.Tvariant _ | Types.Tobject _ -> true
  | _ -> false

let rec peel_apply_head n_args e =
  match e.exp_desc with
  | Texp_apply (f, args) -> peel_apply_head (n_args + List.length (arguments args)) f
  | _ -> (e, n_args)

let rec declared_return_type n_args (ty : Types.type_expr) : Types.type_expr =
  match Types.get_desc ty with
  | Types.Tpoly (inner, _) -> declared_return_type n_args inner
  | Types.Tarrow (_, _, rhs, _) when n_args > 0 -> declared_return_type (n_args - 1) rhs
  | _ -> ty

let is_polymorphic_payload (ty : Types.type_expr) : bool =
  match Types.get_desc ty with
  | Types.Tvar _ | Types.Tunivar _ -> true
  | _ -> false

let has_structured_option_type (e : expression) : bool =
  match option_payload_type e.exp_type with
  | None -> false
  | Some inst_payload ->
      if not (is_structured_payload inst_payload) then false
      else
        let head, n_args = peel_apply_head 0 e in
        match head.exp_desc with
        | Texp_ident (_, _, vd) -> (
            let decl_ret = declared_return_type n_args vd.Types.val_type in
            let decl_payload_opt =
              match option_payload_type decl_ret with
              | Some _ as hit -> hit
              | None ->
                  let expanded = try Ctype.expand_head e.exp_env decl_ret with _ -> decl_ret in
                  option_payload_type expanded
            in
            match decl_payload_opt with
            | Some decl_payload ->
                not (is_polymorphic_payload decl_payload) && is_structured_payload decl_payload
            | None -> not (is_polymorphic_payload decl_ret))
        | _ -> true

let is_option_test_callee f =
  match head_path f with Some p -> List.mem (last_two p) [ "Option.is_some"; "Option.is_none" ] | None -> false

type some_usage = Not_some | Discarded | Used

let combine_some_usage a b =
  match (a, b) with Used, _ | _, Used -> Used | Discarded, _ | _, Discarded -> Discarded | Not_some, Not_some -> Not_some

let rec pat_some_usage : type k. k general_pattern -> expression option -> expression -> some_usage =
 fun p guard rhs ->
  match p.pat_desc with
  | Tpat_value p' -> pat_some_usage (p' :> value general_pattern) guard rhs
  | Tpat_construct (_, c, [ arg ], _) when c.Data_types.cstr_name = "Some" -> (
      match arg.pat_desc with
      | Tpat_any -> Discarded
      | Tpat_var (id, _, _) ->
          let used_in_guard = match guard with Some g -> occurs id g | None -> false in
          if used_in_guard || occurs id rhs then Used else Discarded
      | _ -> Used)
  | Tpat_or (p1, p2, _) -> combine_some_usage (pat_some_usage p1 guard rhs) (pat_some_usage p2 guard rhs)
  | Tpat_alias (inner, _, _, _, _) -> pat_some_usage inner guard rhs
  | _ -> Not_some

let match_discards_option_payload scrutinee cases =
  let scrut_id = match scrutinee.exp_desc with Texp_ident (Path.Pident id, _, _) -> Some id | _ -> None in
  let state =
    List.fold_left
      (fun acc c ->
        let u = pat_some_usage c.c_lhs c.c_guard c.c_rhs in
        let u =
          match (u, scrut_id) with
          | Discarded, Some sid when occurs sid c.c_rhs -> Used
          | _ -> u
        in
        combine_some_usage acc u)
      Not_some cases
  in
  state = Discarded

let only_option_discarded (id : Ident.t) (e : expression) : bool =
  let seen_discard = ref false and seen_other = ref false in
  let rec walk x =
    match x.exp_desc with
    | Texp_ident (Path.Pident other, _, _) when Ident.same id other -> seen_other := true
    | Texp_apply (f, args) -> (
        let given = arguments args in
        match (is_option_test_callee f, Option.map last_two (head_path f), given) with
        | true, _, [ { exp_desc = Texp_ident (Path.Pident other, _, _); _ } ] when Ident.same id other ->
            seen_discard := true
        | _, Some "Stdlib.|>", [ { exp_desc = Texp_ident (Path.Pident other, _, _); _ }; g ]
          when Ident.same id other && is_option_test_callee g ->
            seen_discard := true
        | _ ->
            walk f;
            List.iter walk given)
    | Texp_match (scrutinee, cases, effects, _) -> (
        match scrutinee.exp_desc with
        | Texp_ident (Path.Pident other, _, _) when Ident.same id other && match_discards_option_payload scrutinee cases ->
            seen_discard := true;
            List.iter
              (fun c ->
                Option.iter walk c.c_guard;
                walk c.c_rhs)
              cases;
            List.iter (fun c -> walk c.c_rhs) effects
        | _ ->
            walk scrutinee;
            List.iter
              (fun c ->
                Option.iter walk c.c_guard;
                walk c.c_rhs)
              cases;
            List.iter (fun c -> walk c.c_rhs) effects)
    | _ ->
        let it = { Tast_iterator.default_iterator with expr = (fun _ sub_e -> walk sub_e) } in
        Tast_iterator.default_iterator.expr it x
  in
  walk e;
  !seen_discard && not !seen_other

let is_set_module_name modul = modul = "Set" || lowercase_contains modul "set"

let is_set_of_list_path p =
  match List.rev (components p) with
  | "of_list" :: modul :: _ -> is_set_module_name modul
  | _ -> false

let is_set_add_path p =
  match List.rev (components p) with
  | "add" :: modul :: _ -> is_set_module_name modul
  | _ -> false

let is_set_add_fn e =
  match head_path e with
  | Some p -> is_set_add_path p
  | None -> (
      match e.exp_desc with
      | Texp_function (_, Tfunction_body body) -> (
          match body.exp_desc with
          | Texp_apply (f, _) -> ( match head_path f with Some p -> is_set_add_path p | None -> false)
          | _ -> false)
      | _ -> false)

let dedup_set_arg e =
  match e.exp_desc with
  | Texp_apply (f, args) -> (
      let given = arguments args in
      match (head_path f, given) with
      | Some p, [ list_arg ] when is_set_of_list_path p -> Some list_arg
      | Some p, [ add_fn; list_arg; _init ] when last_two p = "List.fold_right" && is_set_add_fn add_fn ->
          Some list_arg
      | Some p, [ step_fn; _init; list_arg ] when last_two p = "List.fold_left" && is_set_add_fn step_fn ->
          Some list_arg
      | _ -> None)
  | _ -> None

let rec cons_chain e =
  match e.exp_desc with
  | Texp_construct (_, c, [ hd; tl ]) when c.Data_types.cstr_name = "::" ->
      let more, tail = cons_chain tl in
      (hd :: more, tail)
  | Texp_apply (f, args) when (match head_path f with Some p -> last_two p = "Stdlib.@" | None -> false) -> (
      match arguments args with
      | [ a; b ] ->
          let more, tail = cons_chain b in
          (a :: more, tail)
      | _ -> ([], e))
  | _ -> ([], e)

let rec find_laundered_call (env : (Ident.t * expression) list) (depth : int) (orig : Ident.t) (e : expression) :
    expression option =
  if depth <= 0 then None
  else
    match e.exp_desc with
    | Texp_apply (_, args) ->
        if List.exists (occurs orig) (arguments args) then Some e else None
    | Texp_ident (Path.Pident id, _, _) -> (
        match List.find_opt (fun (k, _) -> Ident.same k id) env with
        | Some (_, rhs) -> find_laundered_call env (depth - 1) orig rhs
        | None -> None)
    | _ -> None

let rec check_set_laundering_list (env : (Ident.t * expression) list) (depth : int) (list_e : expression) :
    expression option =
  if depth <= 0 then None
  else
    match cons_chain list_e with
    | (_ :: _ as heads), { exp_desc = Texp_ident (Path.Pident orig_id, _, _); _ } ->
        List.find_map (find_laundered_call env 3 orig_id) heads
    | [], { exp_desc = Texp_ident (Path.Pident lid, _, _); _ } -> (
        match List.find_opt (fun (k, _) -> Ident.same k lid) env with
        | Some (_, rhs) -> check_set_laundering_list env (depth - 1) rhs
        | None -> None)
    | [], { exp_desc = Texp_match (scrutinee, cases, _, _); _ } ->
        List.find_map
          (fun c ->
            let env' = List.map (fun id -> (id, scrutinee)) (pat_bound_idents c.c_lhs) @ env in
            check_set_laundering_list env' (depth - 1) c.c_rhs)
          cases
    | [], { exp_desc = Texp_ifthenelse (_, a, Some b); _ } -> (
        match check_set_laundering_list env (depth - 1) a with
        | Some _ as hit -> hit
        | None -> check_set_laundering_list env (depth - 1) b)
    | _ -> None

let rec resolve_origin (env : (Ident.t * expression) list) (depth : int) (e : expression) : expression =
  if depth <= 0 then e
  else
    match e.exp_desc with
    | Texp_ident (Path.Pident id, _, _) -> (
        match List.find_opt (fun (k, _) -> Ident.same k id) env with
        | Some (_, rhs) -> resolve_origin env (depth - 1) rhs
        | None -> e)
    | Texp_field (r, _, lbl) -> (
        match (resolve_origin env (depth - 1) r).exp_desc with
        | Texp_record { fields; extended_expression = None; _ } -> (
            match
              Array.find_opt
                (fun (desc, def) ->
                  desc.Data_types.lbl_name = lbl.Data_types.lbl_name
                  && match def with Overridden _ -> true | Kept _ -> false)
                fields
            with
            | Some (_, Overridden (_, v)) -> resolve_origin env (depth - 1) v
            | _ -> e)
        | _ -> e)
    | _ -> e

let rec is_const_in (env : (Ident.t * expression) list) (depth : int) (e : expression) : bool =
  if is_const e then true
  else if depth <= 0 then false
  else
    let e' = resolve_origin env depth e in
    if e' != e then is_const_in env (depth - 1) e'
    else
      match e.exp_desc with
      | Texp_construct (_, _, args) -> List.for_all (is_const_in env (depth - 1)) args
      | Texp_tuple items -> List.for_all (fun (_, x) -> is_const_in env (depth - 1) x) items
      | Texp_array (_, items) -> List.for_all (is_const_in env (depth - 1)) items
      | Texp_variant (_, Some x) -> is_const_in env (depth - 1) x
      | Texp_record { fields; extended_expression = None; _ } ->
          Array.for_all
            (fun (_, def) -> match def with Overridden (_, x) -> is_const_in env (depth - 1) x | Kept _ -> false)
            fields
      | _ -> false

let is_core_type (ty : Types.type_expr) : bool =
  match Types.get_desc ty with Types.Tconstr (p, _, _) -> is_core_path p | _ -> false

let is_empty_list e =
  match e.exp_desc with Texp_construct (_, c, []) -> c.Data_types.cstr_name = "[]" | _ -> false

let is_scalar_id_type (ty : Types.type_expr) : bool =
  match Types.get_desc ty with
  | Types.Tconstr (p, [], _) ->
      Path.same p Predef.path_int
      || Path.same p Predef.path_int32
      || Path.same p Predef.path_int64
      || Path.same p Predef.path_nativeint
      || Path.same p Predef.path_string
      || Path.same p Predef.path_char
      || List.mem (last_two p) [ "Z.t"; "Zarith_shim.z"; "Integer.t" ]
  | _ -> false

let is_scalar_or_scalar_list_type (ty : Types.type_expr) : bool =
  is_scalar_id_type ty
  ||
  match Types.get_desc ty with
  | Types.Tconstr (p, [ elem ], _) when Path.same p Predef.path_list -> is_scalar_id_type elem
  | _ -> false

let has_branching (e : expression) : bool =
  let found = ref false in
  let expr sub x =
    (match x.exp_desc with
    | Texp_ifthenelse _ | Texp_match _ | Texp_try _ | Texp_function (_, Tfunction_cases _) -> found := true
    | _ -> ());
    if not !found then Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.expr it e;
  !found

let peel_fn_params (e : expression) : (Ident.t list * expression) option =
  let rec go acc x =
    match x.exp_desc with
    | Texp_function (fps, Tfunction_body body) ->
        let ids =
          List.concat_map
            (fun fp -> match fp.fp_kind with Tparam_pat p | Tparam_optional_default (p, _) -> pat_bound_idents p)
            fps
        in
        go (ids @ acc) body
    | Texp_function (_, Tfunction_cases _) -> None
    | _ -> if acc = [] then None else Some (acc, x)
  in
  go [] e

(* Returns `(is_all_synth_or_scalar, has_synth_core_struct)` for an expression resolved through local
   `let` bindings and record projections. Catches synthetic constant-shape records/ADTs built solely
   from closed constants, empty lists, core ADT constants, or branchless map/fold wrappers over
   scalar IDs (e.g., Wave 2 `cfgCalculus.ml` `api_wf_fd` / `api_wf`). *)
let rec analyze_synth (env : (Ident.t * expression) list) (depth : int) (local_ids : Ident.t list) (e : expression) :
    bool * bool =
  if depth <= 0 then (false, false)
  else
    let e = resolve_origin env depth e in
    if is_const_in env depth e then (true, is_core_type e.exp_type || is_empty_list e)
    else
      match e.exp_desc with
      | Texp_ident (Path.Pident id, _, _) when List.exists (Ident.same id) local_ids -> (true, false)
      | Texp_record { fields; extended_expression = None; _ } ->
          let all_ok = ref true and any_struct = ref false in
          Array.iter
            (fun (_, def) ->
              match def with
              | Kept _ -> all_ok := false
              | Overridden (_, v) ->
                  let ok, st = analyze_synth env (depth - 1) local_ids v in
                  if not ok then all_ok := false;
                  if st then any_struct := true)
            fields;
          (!all_ok, !all_ok && !any_struct)
      | Texp_construct (_, _, args) ->
          let res = List.map (analyze_synth env (depth - 1) local_ids) args in
          let all_ok = List.for_all fst res in
          let any_struct = List.exists snd res in
          let any_const = List.exists (is_const_in env (depth - 1)) args in
          if not all_ok then (false, false)
          else if is_core_type e.exp_type then
            (true, args = [] || any_struct || any_const || local_ids <> [])
          else (true, any_struct)
      | Texp_tuple items ->
          let res = List.map (fun (_, x) -> analyze_synth env (depth - 1) local_ids x) items in
          let all_ok = List.for_all fst res in
          (all_ok, all_ok && List.exists snd res)
      | Texp_apply (f, args) -> (
          let given = arguments args in
          match (head_path f, given) with
          | Some p, [ fn; init; _xs ] when last_two p = "List.fold_left" -> (
              match peel_fn_params fn with
              | Some (pids, body) when not (has_branching body) ->
                  let i_ok, i_st = analyze_synth env (depth - 1) local_ids init in
                  let b_ok, b_st = analyze_synth env (depth - 1) (pids @ local_ids) body in
                  if i_ok && b_ok && (i_st || b_st) then (true, true) else (false, false)
              | _ -> (false, false))
          | Some p, [ fn; _xs; init ] when last_two p = "List.fold_right" -> (
              match peel_fn_params fn with
              | Some (pids, body) when not (has_branching body) ->
                  let i_ok, i_st = analyze_synth env (depth - 1) local_ids init in
                  let b_ok, b_st = analyze_synth env (depth - 1) (pids @ local_ids) body in
                  if i_ok && b_ok && (i_st || b_st) then (true, true) else (false, false)
              | _ -> (false, false))
          | Some p, _ when List.mem (last_two p) builders ->
              let synth_builder =
                List.exists
                  (fun a ->
                    match peel_fn_params a with
                    | Some (pids, body) when List.length pids = 1 && is_core_type body.exp_type && not (has_branching body) ->
                        let b_ok, b_st = analyze_synth env (depth - 1) (pids @ local_ids) body in
                        b_ok && b_st
                    | _ -> false)
                  given
              in
              if synth_builder then (true, true)
              else if is_scalar_or_scalar_list_type e.exp_type && not (has_branching e) then (true, false)
              else (false, false)
          | _ ->
              if callee_name f <> None then
                let res = List.map (analyze_synth env (depth - 1) local_ids) given in
                if List.for_all fst res && List.exists snd res then (true, true)
                else if is_scalar_or_scalar_list_type e.exp_type && not (has_branching e) then (true, false)
                else (false, false)
              else if is_scalar_or_scalar_list_type e.exp_type && not (has_branching e) then (true, false)
              else (false, false))
      | _ ->
          if is_scalar_or_scalar_list_type e.exp_type && not (has_branching e) then (true, false)
          else (false, false)

let is_tautological_guard_call (env : (Ident.t * expression) list) (given : expression list) : bool =
  given <> []
  &&
  let res = List.map (analyze_synth env 8 []) given in
  List.for_all fst res && List.exists snd res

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

let rec is_core_adt_type (ty : Types.type_expr) : bool =
  match Types.get_desc ty with
  | Types.Tconstr (p, _, _) -> is_core_path p
  | Types.Ttuple items -> List.for_all (fun (_, t) -> is_core_adt_type t) items
  | _ -> false

let is_option_type (ty : Types.type_expr) : bool =
  match Types.get_desc ty with
  | Types.Tconstr (p, [ _ ], _) -> Path.same p Predef.path_option
  | _ -> false

let is_none_expr (e : expression) : bool =
  match e.exp_desc with
  | Texp_construct (_, c, []) -> c.Data_types.cstr_name = "None"
  | _ -> false

let is_diverging_call f =
  match head_path (apply_head f) with
  | Some p -> (
      List.mem (last_two p)
        [ "Stdlib.raise"; "Stdlib.failwith"; "Stdlib.invalid_arg"; "Stdlib.raise_notrace";
          "Error.not_yet"; "Warning.error" ]
      ||
      match List.rev (components p) with
      | fn :: _ :: _ -> List.mem fn [ "fatal"; "abort"; "not_yet" ]
      | _ -> false)
  | None -> false

let rec is_pure_adt_repr e =
  is_const e
  ||
  match e.exp_desc with
  | Texp_variant (_, None) -> true
  | Texp_variant (_, Some x) -> is_pure_adt_repr x
  | Texp_construct (_, _, args) -> List.for_all is_pure_adt_repr args
  | Texp_tuple items -> List.for_all (fun (_, x) -> is_pure_adt_repr x) items
  | Texp_ident (Path.Pdot _, _, _) -> (
      match Types.get_desc e.exp_type with Types.Tarrow _ -> false | _ -> true)
  | Texp_apply (f, _) -> (
      match head_path (apply_head f) with
      | Some p ->
          List.mem (last_two p)
            [ "Printf.sprintf"; "Format.asprintf"; "Format.kasprintf"; "Pretty_utils.sfprintf"; "Stdlib.^" ]
      | None -> false)
  | _ -> false

let case_leaves :
    type k.
    scrut_derived:bool ->
    scrut_is_core_adt:bool ->
    scrut_is_option:bool ->
    Ident.t list ->
    k case ->
    (Ident.t list -> expression -> leaf list) ->
    leaf list =
 fun ~scrut_derived ~scrut_is_core_adt ~scrut_is_option base_derived c leaves_fn ->
  let inner = if scrut_derived then pat_bound_idents c.c_lhs @ base_derived else base_derived in
  if scrut_derived && scrut_is_core_adt && is_pure_adt_repr c.c_rhs then [ Core ]
  else if scrut_derived && scrut_is_option && is_none_expr c.c_rhs then [ Core ]
  else leaves_fn inner c.c_rhs

let rec leaves ?(seen_decodes = []) derived e : leaf list =
  match e.exp_desc with
  | Texp_function (_, Tfunction_body b) -> leaves ~seen_decodes derived b
  | Texp_function (_, Tfunction_cases { cases; _ }) -> List.concat_map (fun c -> leaves ~seen_decodes derived c.c_rhs) cases
  | Texp_let (_, bindings, body) -> leaves ~seen_decodes (bind ~seen_decodes derived bindings) body
  | Texp_sequence (_, b) -> leaves ~seen_decodes derived b
  | Texp_ifthenelse (_, a, Some b) -> leaves ~seen_decodes derived a @ leaves ~seen_decodes derived b
  | Texp_ifthenelse (_, a, None) -> leaves ~seen_decodes derived a
  | Texp_match (scrutinee, cases, effects, _) ->
      let scrut_derived = is_derived ~seen_decodes derived scrutinee in
      let scrut_is_core_adt = is_core_adt_type scrutinee.exp_type in
      let scrut_is_option = is_option_type scrutinee.exp_type in
      List.concat_map
        (fun c -> case_leaves ~scrut_derived ~scrut_is_core_adt ~scrut_is_option derived c (leaves ~seen_decodes))
        cases
      @ List.concat_map (fun c -> leaves ~seen_decodes derived c.c_rhs) effects
  | Texp_try (body, handlers, effects) ->
      leaves ~seen_decodes derived body
      @ List.concat_map (fun c -> leaves ~seen_decodes derived c.c_rhs) handlers
      @ List.concat_map (fun c -> leaves ~seen_decodes derived c.c_rhs) effects
  | Texp_struct_item (_, body) -> leaves ~seen_decodes derived body
  | Texp_assert _ -> [ Neutral ]
  | Texp_apply (f, _) when is_diverging_call f -> [ Neutral ]
  | Texp_apply ({ exp_desc = Texp_ident (Path.Pident dec_id, _, _); _ }, args)
    when Hashtbl.mem decode_helpers (key dec_id)
         && Option.value ~default:0 (Hashtbl.find_opt local_use_count (key dec_id)) = 1
         && not (List.mem (key dec_id) seen_decodes)
         && List.exists (is_derived ~seen_decodes derived) (arguments args) ->
      let dec_expr = Hashtbl.find decode_helpers (key dec_id) in
      leaves_decode (key dec_id :: seen_decodes) derived (arguments args) dec_expr
  | _ -> [ (if is_derived ~seen_decodes derived e then Core else Native) ]

and leaves_decode seen_decodes derived given dec_expr =
  let rec apply_params acc args expr =
    match (args, expr.exp_desc) with
    | _, Texp_let (_, bindings, b) -> apply_params (bind ~seen_decodes acc bindings) args b
    | _, Texp_struct_item (_, b) -> apply_params acc args b
    | arg :: rest, Texp_function (fps, body) ->
        let rec consume acc args = function
          | [] -> (
              match body with
              | Tfunction_body b -> apply_params acc args b
              | Tfunction_cases { cases; _ } ->
                  let scrut_derived, scrut_is_core_adt, scrut_is_option =
                    match args with
                    | a :: _ ->
                        (is_derived ~seen_decodes derived a, is_core_adt_type a.exp_type, is_option_type a.exp_type)
                    | [] -> (false, false, false)
                  in
                  List.concat_map
                    (fun c ->
                      case_leaves ~scrut_derived ~scrut_is_core_adt ~scrut_is_option acc c (leaves ~seen_decodes))
                    cases)
          | fp :: more_fps -> (
              match args with
              | a :: more_args ->
                  let acc' =
                    if is_derived ~seen_decodes derived a then
                      match fp.fp_kind with
                      | Tparam_pat p | Tparam_optional_default (p, _) -> pat_bound_idents p @ acc
                    else acc
                  in
                  consume acc' more_args more_fps
              | [] -> leaves ~seen_decodes acc expr)
        in
        consume acc (arg :: rest) fps
    | _ -> leaves ~seen_decodes acc expr
  in
  apply_params derived given dec_expr

and bind ?(seen_decodes = []) derived bindings =
  List.fold_left
    (fun acc vb -> if is_derived ~seen_decodes derived vb.vb_expr then pat_bound_idents vb.vb_pat @ acc else acc)
    derived bindings

and is_derived ?(seen_decodes = []) derived e =
  match e.exp_desc with
  | Texp_ident (Path.Pident id, _, _) -> List.exists (Ident.same id) derived || Hashtbl.mem core_values (key id)
  | Texp_ident (p, _, _) -> is_core_path p || callee_name e <> None
  | Texp_apply (f, args) -> callee_name f <> None || List.exists (is_derived ~seen_decodes derived) (arguments args)
  | Texp_construct (_, _, args) -> List.exists (is_derived ~seen_decodes derived) args
  | Texp_variant (_, Some x) -> is_derived ~seen_decodes derived x
  | Texp_tuple items -> List.exists (fun (_, x) -> is_derived ~seen_decodes derived x) items
  | Texp_field (r, _, _) -> is_derived ~seen_decodes derived r
  | Texp_record { fields; extended_expression; _ } ->
      (match extended_expression with Some x -> is_derived ~seen_decodes derived x | None -> false)
      || Array.exists (fun (_, def) -> match def with Overridden (_, x) -> is_derived ~seen_decodes derived x | Kept _ -> false) fields
  | Texp_let _ | Texp_match _ | Texp_ifthenelse _ | Texp_sequence _ | Texp_try _ | Texp_struct_item _ ->
      List.mem Core (leaves ~seen_decodes derived e)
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

let note_binding vb =
  match pattern_name vb.vb_pat with
  | Some (_, name) -> if lowercase_contains name "dummy" then report "dummy_identifier" vb.vb_loc name
  | None -> ()

let is_arrow_type e = match Types.get_desc e.exp_type with Types.Tarrow _ -> true | _ -> false

let is_bool_const e =
  match e.exp_desc with
  | Texp_construct (_, c, []) -> c.Data_types.cstr_name = "true" || c.Data_types.cstr_name = "false"
  | _ -> false

let is_int_zero_or_one e =
  match e.exp_desc with Texp_constant (Const_int (0 | 1)) -> true | _ -> false

let is_z_zero_or_one e =
  match e.exp_desc with
  | Texp_ident (p, _, _) -> List.mem (last_two p) [ "Z.zero"; "Z.one"; "Integer.zero"; "Integer.one" ]
  | Texp_apply (f, args) -> (
      match (head_path f, arguments args) with
      | Some p, [ a ] when List.mem (last_two p) [ "Z.of_int"; "Integer.of_int" ] -> is_int_zero_or_one a
      | _ -> false)
  | _ -> false

let is_int_one e =
  match e.exp_desc with Texp_constant (Const_int 1 | Const_int64 1L | Const_int32 1l) -> true | _ -> false

let is_z_one e =
  match e.exp_desc with
  | Texp_ident (p, _, _) -> List.mem (last_two p) [ "Z.one"; "Integer.one"; "Int64.one"; "Int32.one" ]
  | Texp_apply (f, args) -> (
      match (head_path f, arguments args) with
      | Some p, [ a ] when List.mem (last_two p) [ "Z.of_int"; "Z.of_int64"; "Z.of_int32"; "Integer.of_int" ] ->
          is_int_one a
      | _ -> false)
  | _ -> false

let rec is_minus_one e =
  match e.exp_desc with
  | Texp_constant (Const_int -1 | Const_int64 -1L | Const_int32 -1l) -> true
  | Texp_ident (p, _, _) ->
      List.mem (last_two p) [ "Z.minus_one"; "Integer.minus_one"; "Int64.minus_one"; "Int32.minus_one" ]
  | Texp_apply (f, args) -> (
      match (head_path f, arguments args) with
      | Some p, [ a ] when List.mem (last_two p) [ "Z.of_int"; "Z.of_int64"; "Z.of_int32"; "Integer.of_int" ] ->
          is_minus_one a
      | Some p, [ a ] when List.mem (last_two p) [ "Z.neg"; "Integer.neg"; "Int64.neg"; "Int32.neg"; "Stdlib.~-" ] ->
          is_int_one a || is_z_one a
      | _ -> false)
  | _ -> false

let is_hex_all_ones_string s =
  let s = String.lowercase_ascii (String.trim s) in
  let body =
    if starts_with ~prefix:"0x" s then Some (String.sub s 2 (String.length s - 2)) else None
  in
  match body with
  | Some hex when String.length hex >= 2 ->
      let rest = if hex.[0] = '7' then String.sub hex 1 (String.length hex - 1) else hex in
      String.length rest >= 1 && String.for_all (fun c -> c = 'f' || c = '_') rest
  | _ -> false

let rec is_unsigned_bitmask e =
  match e.exp_desc with
  | Texp_constant (Const_int n) -> n >= 0xff && n land (n + 1) = 0
  | Texp_constant (Const_int64 n) -> n >= 0xffL && Int64.logand n (Int64.succ n) = 0L
  | Texp_constant (Const_int32 n) -> n >= 0xffl && Int32.logand n (Int32.succ n) = 0l
  | Texp_ident (p, _, _) -> List.mem (last_two p) [ "Int64.max_int"; "Int32.max_int"; "Stdlib.max_int"; "Int.max_int" ]
  | Texp_apply (f, args) -> (
      match (head_path f, arguments args) with
      | Some p, [ a ]
        when List.mem (last_two p) [ "Z.of_int"; "Z.of_int64"; "Z.of_int32"; "Integer.of_int"; "Integer.of_int64" ] ->
          is_unsigned_bitmask a
      | Some p, [ { exp_desc = Texp_constant (Const_string (s, _, _)); _ } ]
        when List.mem (last_two p) [ "Z.of_string"; "Integer.of_string" ] ->
          is_hex_all_ones_string s
      | _ -> false)
  | _ -> false

let is_logand_noop_mask e = is_minus_one e || is_unsigned_bitmask e

let is_identity_callee e =
  match e.exp_desc with
  | Texp_ident (Path.Pident id, _, _) when Hashtbl.mem identity_fns (key id) -> true
  | Texp_ident (p, _, _) -> last_two p = "Fun.id"
  | _ -> false

let rec is_noop_unary_fn e =
  if is_identity_callee e then true
  else
    match e.exp_desc with
    | Texp_apply (f, args) -> (
        match (head_path f, arguments args) with
        | Some p, [ c ] when List.mem (last_two p) [ "Stdlib.max"; "Int.max" ] -> is_int_zero_or_one c
        | Some p, [ c ] when last_two p = "Z.max" -> is_z_zero_or_one c
        | Some p, [ c ] when last_two p = "Bool.equal" -> is_bool_const c
        | _ -> false)
    | Texp_function ([ { fp_kind = Tparam_pat { pat_desc = Tpat_var (x, _, _); _ }; _ } ], Tfunction_body body) -> (
        match (strip_noop body).exp_desc with
        | Texp_ident (Path.Pident y, _, _) -> Ident.same x y
        | _ -> false)
    | _ -> false

and strip_noop e =
  match e.exp_desc with
  | Texp_apply (f, args) -> (
      let given = arguments args in
      match (is_identity_callee f, head_path f, given) with
      | true, _, [ a ] -> strip_noop a
      | _, Some p, [ a; b ] when last_two p = "Bool.equal" ->
          if is_bool_const a then strip_noop b else if is_bool_const b then strip_noop a else e
      | _, Some p, [ a; b ] when List.mem (last_two p) [ "Z.logand"; "Integer.logand" ] ->
          if is_logand_noop_mask a then strip_noop b else if is_logand_noop_mask b then strip_noop a else e
      | _, Some p, [ a; b ] when last_two p = "Z.max" ->
          if is_z_zero_or_one a then strip_noop b else if is_z_zero_or_one b then strip_noop a else e
      | _, Some p, [ a; b ] when List.mem (last_two p) [ "Stdlib.max"; "Int.max" ] ->
          if is_int_zero_or_one a then strip_noop b else if is_int_zero_or_one b then strip_noop a else e
      | _, Some p, [ g; xs ] when last_two p = "List.map" && is_noop_unary_fn g -> strip_noop xs
      | _ -> e)
  | _ -> e

let is_identity_fn e =
  match e.exp_desc with
  | Texp_ident (p, _, _) -> last_two p = "Fun.id"
  | Texp_function ([ { fp_kind = Tparam_pat { pat_desc = Tpat_var (x, _, _); _ }; _ } ], Tfunction_body body) -> (
      match (strip_noop body).exp_desc with Texp_ident (Path.Pident y, _, _) -> Ident.same x y | _ -> false)
  | _ -> false

let rec simple_pat_ids (p : pattern) : Ident.t list option =
  match p.pat_desc with
  | Tpat_var (id, _, _) -> Some [ id ]
  | Tpat_construct (_, c, [], _) when c.Data_types.cstr_name = "()" -> Some []
  | Tpat_tuple items ->
      List.fold_left
        (fun acc (_, sub) ->
          match (acc, simple_pat_ids sub) with Some a, Some b -> Some (b @ a) | _ -> None)
        (Some []) items
  | _ -> None

let simple_param (fp : function_param) =
  match fp.fp_kind with Tparam_pat p -> simple_pat_ids p | Tparam_optional_default _ -> None

let is_param params e =
  match e.exp_desc with Texp_ident (Path.Pident id, _, _) -> List.exists (Ident.same id) params | _ -> false

let rec peel_wrapper has_fun params local_consts e =
  match e.exp_desc with
  | Texp_function (fps, Tfunction_body body) ->
      let rec collect acc = function
        | [] -> Some acc
        | fp :: rest -> ( match simple_param fp with Some ids -> collect (ids @ acc) rest | None -> None)
      in
      (match collect params fps with Some params' -> peel_wrapper true params' local_consts body | None -> None)
  | Texp_struct_item ({ str_desc = Tstr_module _ | Tstr_open _; _ }, body) -> peel_wrapper has_fun params local_consts body
  | Texp_let (Asttypes.Nonrecursive, bindings, body) ->
      let rec step p c = function
        | [] -> peel_wrapper has_fun p c body
        | vb :: rest -> (
            match vb.vb_pat.pat_desc with
            | Tpat_var (id, _, _) when is_identity_fn vb.vb_expr ->
                Hashtbl.replace identity_fns (key id) ();
                step p c rest
            | Tpat_var (id, _, _) ->
                let rhs = strip_noop vb.vb_expr in
                if is_param p rhs then step (id :: p) c rest
                else if is_const rhs || List.exists (fun cid -> match rhs.exp_desc with Texp_ident (Path.Pident x, _, _) -> Ident.same cid x | _ -> false) c then
                  step p (id :: c) rest
                else None
            | _ -> None)
      in
      step params local_consts bindings
  | _ -> Some (has_fun, params, local_consts, e)

let is_local_const local_consts e =
  is_const e
  || match e.exp_desc with Texp_ident (Path.Pident id, _, _) -> List.exists (Ident.same id) local_consts | _ -> false

let rec is_passthrough_arg params local_consts e =
  let e = strip_noop e in
  is_param params e || is_local_const local_consts e || callee_name e <> None
  ||
  match e.exp_desc with
  | Texp_tuple items -> List.for_all (fun (_, x) -> is_passthrough_arg params local_consts x) items
  | Texp_construct (_, _, args) -> List.for_all (is_passthrough_arg params local_consts) args
  | Texp_record { fields; extended_expression = None; _ } ->
      Array.for_all
        (fun (_, def) -> match def with Overridden (_, x) -> is_passthrough_arg params local_consts x | Kept _ -> false)
        fields
  | Texp_apply (f, args) -> (
      let given = arguments args in
      match (head_path f, given) with
      | Some p, [ a ] when List.mem (last_two p) pure_functions -> is_passthrough_arg params local_consts a
      | _ -> false)
  | _ -> false

let rec contains_param params e =
  let e = strip_noop e in
  is_param params e
  ||
  match e.exp_desc with
  | Texp_tuple items -> List.exists (fun (_, x) -> contains_param params x) items
  | Texp_construct (_, _, args) -> List.exists (contains_param params) args
  | Texp_record { fields; extended_expression = None; _ } ->
      Array.exists
        (fun (_, def) -> match def with Overridden (_, x) -> contains_param params x | Kept _ -> false)
        fields
  | Texp_apply (_, args) -> List.exists (contains_param params) (arguments args)
  | _ -> false

(* A pass-through forwarding wrapper: a point-free alias (`let f = Core.g`), a partial application
   with closed constants (`let f = Core.g c`), an eta-expanded wrapper (possibly with no-op wrappers
   such as `id`, `Bool.equal true`, `Z.logand _ (-1)`, `Z.max Z.one`, `max 0`), or a thin wrapper
   that only passes a core result to a private `decode_*` / `handle_*` helper. *)
let pass_through_callee e =
  let match_core_call params local_consts call_expr =
    match (strip_noop call_expr).exp_desc with
    | Texp_apply (fn, args) -> (
        match callee_name fn with
        | Some c ->
            let given = arguments args in
            let all_passthrough = given <> [] && List.for_all (is_passthrough_arg params local_consts) given in
            let forwards_input =
              List.exists (contains_param params) given || (params = [] && List.for_all is_unit given)
            in
            if all_passthrough && forwards_input then Some c else None
        | None -> None)
    | _ -> None
  in
  match peel_wrapper false [] [] e with
  | None -> None
  | Some (false, _, local_consts, body) -> (
      let body = strip_noop body in
      match callee_name body with
      | Some c -> Some c
      | None -> (
          match body.exp_desc with
          | Texp_apply (fn, args) when is_arrow_type body -> (
              match callee_name fn with
              | Some c ->
                  let given = arguments args in
                  if given <> [] && List.for_all (fun a -> is_local_const local_consts (strip_noop a) || callee_name (strip_noop a) <> None) given then Some c
                  else None
              | None -> None)
          | _ -> None))
  | Some (true, params, local_consts, body) -> (
      match match_core_call params local_consts body with
      | Some c -> Some c
      | None -> (
          match (strip_noop body).exp_desc with
          | Texp_apply ({ exp_desc = Texp_ident (Path.Pident dec_id, _, _); _ }, dec_args)
            when Hashtbl.mem decode_helpers (key dec_id) -> (
              let given = arguments dec_args in
              let core_args = List.filter_map (fun a -> Option.map (fun c -> (a, c)) (match_core_call params local_consts a)) given in
              match core_args with
              | [ (core_a, c) ] ->
                  let others_ok =
                    List.for_all (fun a -> a == core_a || is_passthrough_arg params local_consts a) given
                  in
                  if others_ok then Some c else None
              | _ -> None)
          | _ -> None))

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

let collect_top_params e =
  let rec go acc expr =
    match expr.exp_desc with
    | Texp_function (fps, Tfunction_body b) ->
        let ids =
          List.map
            (fun fp -> match fp.fp_kind with Tparam_pat p | Tparam_optional_default (p, _) -> pat_bound_idents p)
            fps
        in
        go (acc @ ids) b
    | _ -> (acc, expr)
  in
  go [] e

let find_forwarded_core_params e =
  let param_groups, body = collect_top_params e in
  if param_groups = [] then None
  else
    let found_callee = ref None in
    let flows_into_core ids =
      let hit = ref false in
      let rec walk tainted x =
        if not !hit then
          match x.exp_desc with
          | Texp_let (_, bindings, b) ->
              let extra = ref [] in
              List.iter
                (fun vb ->
                  walk tainted vb.vb_expr;
                  if List.exists (fun id -> occurs id vb.vb_expr) tainted then
                    extra := pat_bound_idents vb.vb_pat @ !extra)
                bindings;
              walk (!extra @ tainted) b
          | Texp_apply (f, args) ->
              (match callee_name f with
              | Some c ->
                  if !found_callee = None then found_callee := Some c;
                  if List.exists (fun id -> List.exists (occurs id) (arguments args)) tainted then hit := true
              | None -> ());
              walk tainted f;
              List.iter (walk tainted) (arguments args)
          | _ ->
              let it = { Tast_iterator.default_iterator with expr = (fun _ sub_e -> walk tainted sub_e) } in
              Tast_iterator.default_iterator.expr it x
      in
      walk ids body;
      !hit
    in
    let forwarded = ref [] in
    List.iteri (fun idx ids -> if ids <> [] && flows_into_core ids then forwarded := idx :: !forwarded) param_groups;
    match (!found_callee, !forwarded) with
    | Some c, (_ :: _ as idxs) -> Some (idxs, c)
    | _ -> None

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
    | Some (id, name) ->
        if is_identity_fn vb.vb_expr then Hashtbl.replace identity_fns (key id) ();
        if not (is_upstream_binding vb.vb_loc) then (
          (match vb.vb_expr.exp_desc with
          | Texp_function _
            when name = "decode" || name = "handle"
                 || starts_with ~prefix:"decode_" name
                 || starts_with ~prefix:"handle_" name ->
              Hashtbl.replace decode_helpers (key id) vb.vb_expr
          | _ -> ());
          match pass_through_callee vb.vb_expr with
          | Some c ->
              Hashtbl.replace core_values (key id) c;
              Hashtbl.replace pass_through_candidates (key id) c
          | None -> (
              match find_forwarded_core_params vb.vb_expr with
              | Some fwd -> Hashtbl.replace core_forwarding_helpers (key id) fwd
              | None -> ()));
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
  let bump k =
    Hashtbl.replace used_locally k ();
    Hashtbl.replace local_use_count k (1 + Option.value ~default:0 (Hashtbl.find_opt local_use_count k))
  in
  let ident_key e =
    match e.exp_desc with
    | Texp_ident (Path.Pident id, _, _) -> Some (key id)
    | Texp_ident (Path.Pdot (q, s), _, _) -> (
        match normalize q with
        | Path.Pident outer -> Option.map fst (Hashtbl.find_opt member_core_values (key outer, s))
        | _ -> None)
    | _ -> None
  in
  let expr (sub : Tast_iterator.iterator) e =
    match e.exp_desc with
    | Texp_apply (f, args) ->
        let is_pipe = match head_path f with Some p -> last_two p = "Stdlib.|>" | None -> false in
        (match (is_pipe, arguments args) with
        | true, [ a; g ] -> (
            sub.expr sub a;
            match ident_key g with Some k -> bump k | None -> sub.expr sub g)
        | _ ->
            (match ident_key f with Some k -> bump k | None -> sub.expr sub f);
            List.iter (sub.expr sub) (arguments args))
    | Texp_ident _ -> (
        match ident_key e with
        | Some k ->
            bump k;
            Hashtbl.replace used_as_value k ()
        | None -> ())
    | _ -> Tast_iterator.default_iterator.expr sub e
  in
  { Tast_iterator.default_iterator with expr }

let finalize_pass_throughs () =
  Hashtbl.iter
    (fun k _ ->
      if Hashtbl.mem used_locally k && not (Hashtbl.mem used_as_value k) then
        Hashtbl.replace pass_through_wrappers k ()
      else Hashtbl.remove core_values k)
    pass_through_candidates

let depth = ref 0
let hash_locals : Ident.t list ref = ref []
let origin_env : (Ident.t * expression) list ref = ref []

let helper_callee_name e =
  match callee_name e with
  | Some _ as c -> c
  | None -> (
      match e.exp_desc with
      | Texp_ident (Path.Pident id, _, _) -> (
          match Hashtbl.find_opt core_forwarding_helpers (key id) with Some (_, c) -> Some c | None -> None)
      | _ -> None)

let first_core_or_helper_callee e =
  let found = ref None in
  let expr sub x =
    (match x.exp_desc with
    | Texp_apply (f, _) when !found = None -> found := helper_callee_name f
    | _ -> ());
    if !found = None then Tast_iterator.default_iterator.expr sub x
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.expr it e;
  !found

let rec expr (sub : Tast_iterator.iterator) e =
  (match callee_name e with
  | Some callee ->
      let file = if e.exp_loc.loc_start.pos_fname = "" then !source else e.exp_loc.loc_start.pos_fname in
      let k = (file, !current, callee) in
      Hashtbl.replace references k (1 + Option.value ~default:0 (Hashtbl.find_opt references k))
  | None -> ());
  match e.exp_desc with
  | Texp_let (rec_flag, bindings, body) ->
      List.iter
        (fun vb ->
          note_binding vb;
          (match vb.vb_pat.pat_desc with
          | Tpat_any when contains_core vb.vb_expr ->
              report "result_discarded" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
          | Tpat_var (id, _, _) when is_core_call vb.vb_expr && not (occurs id body) ->
              report "result_unused" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
          | _ -> ());
          let is_fn = match vb.vb_expr.exp_desc with Texp_function _ -> true | _ -> false in
          if not is_fn then (
            let ids = pat_bound_idents vb.vb_pat in
            if ids <> [] then (
              let logged_callee =
                if contains_core vb.vb_expr then Some None
                else Option.map (fun c -> Some c) (first_core_or_helper_callee vb.vb_expr)
              in
              match logged_callee with
              | Some helper_opt ->
                  let in_log, outside_log = logging_usage ids body in
                  if in_log && not outside_log then (
                    match helper_opt with
                    | None -> report "result_logged_only" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
                    | Some callee -> report "result_logged_only" vb.vb_loc ~callee (text vb.vb_expr))
              | None -> ()));
          match vb.vb_pat.pat_desc with
          | Tpat_var (id, _, _) when is_core_call vb.vb_expr && has_structured_option_type vb.vb_expr ->
              if only_option_discarded id body then
                report "option_payload_discarded" vb.vb_loc ~within:vb.vb_expr (text vb.vb_expr)
          | _ -> ())
        bindings;
      let saved_hash = !hash_locals and saved_orig = !origin_env in
      let extend_env () =
        let new_orig =
          List.concat_map (fun vb -> List.map (fun id -> (id, vb.vb_expr)) (pat_bound_idents vb.vb_pat)) bindings
        in
        origin_env := new_orig @ !origin_env;
        let rec propagate () =
          let added = ref false in
          List.iter
            (fun vb ->
              if contains_hash !hash_locals vb.vb_expr then
                List.iter
                  (fun id ->
                    if not (List.exists (Ident.same id) !hash_locals) then (
                      hash_locals := id :: !hash_locals;
                      added := true))
                  (pat_bound_idents vb.vb_pat))
            bindings;
          if !added then propagate ()
        in
        propagate ()
      in
      (match rec_flag with
      | Asttypes.Recursive ->
          extend_env ();
          List.iter (sub.value_binding sub) bindings;
          sub.expr sub body
      | Asttypes.Nonrecursive ->
          List.iter (sub.value_binding sub) bindings;
          extend_env ();
          sub.expr sub body);
      hash_locals := saved_hash;
      origin_env := saved_orig
  | Texp_match (scrutinee, cases, effects, _) ->
      let is_identical_arms =
        match cases with
        | first :: _ :: _ ->
            contains_core scrutinee
            && List.for_all (fun c -> c.c_guard = None && text c.c_rhs = text first.c_rhs) cases
        | _ -> false
      in
      if is_identical_arms then report "identical_arms" e.exp_loc ~within:scrutinee (text e)
      else if is_core_call scrutinee && has_structured_option_type scrutinee && match_discards_option_payload scrutinee cases then
        report "option_payload_discarded" e.exp_loc ~within:scrutinee (text e);
      sub.expr sub scrutinee;
      let scrut_has_hash = contains_hash !hash_locals scrutinee in
      List.iter
        (fun c ->
          sub.pat sub c.c_lhs;
          let saved_hash = !hash_locals and saved_orig = !origin_env in
          let bound = pat_bound_idents c.c_lhs in
          origin_env := List.map (fun id -> (id, scrutinee)) bound @ !origin_env;
          if scrut_has_hash then hash_locals := bound @ !hash_locals;
          Option.iter (sub.expr sub) c.c_guard;
          sub.expr sub c.c_rhs;
          hash_locals := saved_hash;
          origin_env := saved_orig)
        cases;
      List.iter (sub.case sub) effects
  | Texp_apply (f, args) ->
      let given = arguments args in
      (match callee_name f with
      | Some callee ->
          let file = if e.exp_loc.loc_start.pos_fname = "" then !source else e.exp_loc.loc_start.pos_fname in
          let k = (file, !current, callee) in
          Hashtbl.replace calls k (1 + Option.value ~default:0 (Hashtbl.find_opt calls k));
          if given <> [] && fully_applied args && List.for_all (is_const_in !origin_env 6) given then
            report (if List.for_all is_unit given then "unit_argument" else "constant_arguments") e.exp_loc ~callee (text e)
          else if given <> [] && fully_applied args && List.for_all (fun a -> is_const_in !origin_env 6 a || is_synthetic a) given then
            report "synthetic_arguments" e.exp_loc ~callee (text e)
          else (
            if List.exists is_synthetic given then report "partly_synthetic_arguments" e.exp_loc ~callee (text e);
            if List.exists is_partly_constant_record given then report "partly_constant_record" e.exp_loc ~callee (text e);
            if fully_applied args && returns_bool e && is_tautological_guard_call !origin_env given then
              report "tautological_guard" e.exp_loc ~callee (text e));
          if List.exists (contains_hash !hash_locals) given then
            report "hash_as_argument" e.exp_loc ~callee (text e)
      | None ->
          (match f.exp_desc with
          | Texp_ident (Path.Pident fid, _, _) -> (
              match Hashtbl.find_opt core_forwarding_helpers (key fid) with
              | Some (param_idxs, callee) ->
                  let hits_hash =
                    List.exists
                      (fun idx ->
                        match List.nth_opt given idx with Some a -> contains_hash !hash_locals a | None -> false)
                      param_idxs
                  in
                  if hits_hash then report "hash_as_argument" e.exp_loc ~callee (text e)
              | None -> ())
          | _ -> ());
          if is_logging_call f given then
            List.iter
              (fun a ->
                if contains_core a then report "result_logged_only" e.exp_loc ~within:a (text e)
                else
                  match first_core_or_helper_callee a with
                  | Some callee -> report "result_logged_only" e.exp_loc ~callee (text e)
                  | None -> ())
              given;
          (match (is_option_test_callee f, Option.map last_two (head_path f), given) with
          | true, _, [ a ] when is_core_call a && has_structured_option_type a ->
              report "option_payload_discarded" e.exp_loc ~within:a (text e)
          | _, Some "Stdlib.|>", [ a; g ] when is_option_test_callee g && is_core_call a && has_structured_option_type a ->
              report "option_payload_discarded" e.exp_loc ~within:a (text e)
          | _, Some "Stdlib.ignore", [ a ] when contains_core a -> report "result_ignored" e.exp_loc ~within:a (text e)
          | _, Some "Stdlib.|>", [ a; g ]
            when (match head_path g with Some p -> last_two p = "Stdlib.ignore" | None -> false) && contains_core a ->
              report "result_ignored" e.exp_loc ~within:a (text e)
          | _ -> ());
          (match dedup_set_arg e with
          | Some list_arg -> (
              match check_set_laundering_list !origin_env 4 list_arg with
              | Some call_e -> report "set_laundering" e.exp_loc ~within:call_e (text e)
              | None -> ())
          | None -> ()));
      Tast_iterator.default_iterator.expr sub e
  | Texp_sequence (first, _) when is_core_call first ->
      report "result_discarded" first.exp_loc ~within:first (text first);
      Tast_iterator.default_iterator.expr sub e
  | Texp_ifthenelse (_, a, Some b) when text a = text b ->
      report "identical_branches" e.exp_loc (text e);
      Tast_iterator.default_iterator.expr sub e
  | _ -> Tast_iterator.default_iterator.expr sub e

let value_binding sub vb =
  let outer = !current in
  let is_pt =
    match pattern_name vb.vb_pat with Some (id, _) -> Hashtbl.mem pass_through_wrappers (key id) | None -> false
  in
  if is_pt then (if !depth = 0 then note_binding vb)
  else (
    if !depth = 0 then (
      hash_locals := [];
      origin_env := [];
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
              Hashtbl.reset used_as_value;
              Hashtbl.reset local_use_count;
              Hashtbl.reset identity_fns;
              Hashtbl.reset decode_helpers;
              Hashtbl.reset core_forwarding_helpers;
              Hashtbl.reset member_core_values;
              Hashtbl.reset constants;
              hash_locals := [];
              origin_env := [];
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
