(* One top-level value per case. `expected.json` lists the rules the audit must report inside each. *)

(* The seven cases of dropin-integration/tests/test_glue_v10_patch.py, as code that compiles. *)
let probe_ok () : bool = Rte_core_rocq.api_probe ()
let check_foo () : bool = true
let ignored x = ignore (Rte_core_rocq.api_f2i x)
let piped x = Rte_core_rocq.api_f2i x |> ignore

let discarded a b c =
  let _ = Cil_core_rocq.api_eval_binop a b in
  c

let same_branches cond x = if cond then x else x
let used x z = match Rte_core_rocq.api_f2i x with Some y -> y | None -> z

(* The two call sites of plugins/callgraph in the fork at the baseline tag. *)
let nb_calls edges =
  let module SP = Specialized_plugins_core_rocq in
  let exact_edges = SP.api_cg_nb_calls { SP.dg_nodes = [ Z.zero; Z.one ]; dg_edges = [ (Z.zero, Z.one) ] } = 1 in
  if exact_edges then edges else edges / 2

let service_roots roots =
  let module SP = Specialized_plugins_core_rocq in
  let _ = SP.api_cg_service_roots { SP.dg_nodes = [ Z.zero ]; dg_edges = [] } [ Z.one ] in
  roots

(* What the line-based detector cannot see. *)
let typed_discard x =
  let _ : int option = Rte_core_rocq.api_f2i x in
  x

let same_arms x = match Rte_core_rocq.api_f2i x with Some _ -> x | None -> x

let unused x =
  let r = Rte_core_rocq.api_f2i x in
  x

let dummy_state = 0
let synthetic x = Cil_core_rocq.api_eval_binop 1 2 + x

let through_a_constant x =
  let seven = 7 in
  Cil_core_rocq.api_eval_binop seven 2 + x

let forward a b = a + b
let forward a b = Cil_core_rocq.api_eval_binop a b

(* Made-up data: only the length of `xs`, or one field of the record, is the caller's. *)
let made_up xs =
  Specialized_plugins_core_rocq.api_cg_service_roots { dg_nodes = []; dg_edges = [] } (List.map (fun _ -> 0) xs)

let partly_made_up g xs = Specialized_plugins_core_rocq.api_cg_service_roots g (List.map (fun _ -> 0) xs)
let one_live_field nodes = Specialized_plugins_core_rocq.api_cg_nb_calls { dg_nodes = nodes; dg_edges = [] }

(* A function passed on, not applied here: a reference, with no call site. *)
let passed_on xs = List.filter_map Rte_core_rocq.api_f2i xs

(* Accepted: the core receives the caller's data and its result is the value returned. *)
let thin x = Rte_core_rocq.api_f2i x

let through_an_alias x =
  let module R = Rte_core_rocq in
  R.api_f2i x

let converted x = match Rte_core_rocq.api_f2i x with Some y -> string_of_int y | None -> "none"

(* An alias declared inside a module of the file, as `CV_v.CV` in the fork's cvalue.ml. *)
module Outer = struct
  module Inner = struct
    module R = Rte_core_rocq
  end
end

let through_a_nested_alias x = Outer.Inner.R.api_f2i x

(* Exception-signaling `unit` wrappers (as `Hptmap.comp_prefixes` raising `Found_prefix`). *)
type exn_wrap = { res : int option; tag : int }

exception Found_wrap of exn_wrap

let exn_signaling_unit flag x =
  let rec go n =
    if n <= 0 then ()
    else if flag then (
      let w = { res = Rte_core_rocq.api_f2i x; tag = n } in
      raise (Found_wrap w))
    else go (n - 1)
  in
  go x

let exn_signaling_fallback flag x =
  if x < 0 then ()
  else if flag then raise (Found_wrap { res = Rte_core_rocq.api_f2i x; tag = x })
  else raise (Found_wrap { res = Some x; tag = x })

(* Pass-through forwarding wrappers: resolved into core_values so the real caller is audited. *)
let pt_wrapper x = Rte_core_rocq.api_f2i x
let pt_caller_fallback cond x = if cond then pt_wrapper x else Some x

let pt_alias_wrapper a b =
  let module C = Cil_core_rocq in
  C.api_eval_binop a b

let pt_caller_const x = pt_alias_wrapper 1 2 + x

let pt_partial_const a = Cil_core_rocq.api_eval_binop a 2
let pt_partial_const_caller x = pt_partial_const 1 + x

let pt_chain_inner x = Rte_core_rocq.api_f2i x
let pt_chain_outer x = pt_chain_inner x
let pt_chain_caller cond x = if cond then pt_chain_outer x else None
