(* Part C, model side: runs the extracted Rte_core on the generated corpus.

   For every statement: alarm codes and [invalid] statuses of the verified
   and upstream generators, and whether upstream crashes. For every input
   vector: executes the statements with the extracted semantics and
   records, before each statement, whether every C99-UB guard holds
   (verified and upstream predicates), and the first undefined behavior of
   the model.

   Output: one JSON object per line on stdout. *)

module Zt = Z
open Rte_core_rocq

let zs = Zt.to_string

let ub_name = function
  | UB_div_zero -> "div_zero" | UB_signed_overflow -> "signed_overflow"
  | UB_unsigned_overflow -> "unsigned_overflow" | UB_shift -> "shift"
  | UB_shift_neg_left -> "shift_neg_left" | UB_shift_neg_right -> "shift_neg_right"
  | UB_signed_downcast -> "signed_downcast" | UB_unsigned_downcast -> "unsigned_downcast"
  | UB_pointer_downcast -> "pointer_downcast" | UB_float_to_int -> "float_to_int"
  | UB_mem -> "mem" | UB_align -> "align" | UB_uninit -> "uninit" | UB_bool -> "bool"
  | UB_fptr -> "fptr" | UB_pointer_value -> "pointer_value" | UB_special_float -> "special_float"

(* Alarm codes guarding C99 undefined behavior: division_by_zero,
   mem_access, index_bound, shift, signed_overflow, float_to_int. *)
let c99_code c = List.mem (Zt.to_int c) [0; 1; 2; 3; 4; 9; 16]

(* Guards are generated with the program's trivial-removal setting and
   the C99 checks only: warnings for implementation-defined or wrapping
   behavior (unsigned overflow, downcasts, right shift of a negative
   value) and special floats are off, as the sanitizers check C99 UB. *)
let c99_flags fl = { fl with f_unsigned_overflow = false; f_signed_downcast = false;
  f_unsigned_downcast = false; f_pointer_downcast = false; f_right_shift_negative = false;
  f_finite_float = false }

let codes_json g =
  "[" ^ String.concat "," (List.map (fun (c, inv) ->
      Printf.sprintf "[%s,%b]" (zs c) inv) (api_codes g)) ^ "]"

module CM = Map.Make (struct
  type t = Zt.t * Zt.t
  let compare (a, b) (c, d) = let r = Zt.compare a c in if r <> 0 then r else Zt.compare b d
end)

let mk_mem (vars : (Zt.t * Zt.t) list) (cells : (Zt.t * Zt.t * val0) list) : mem =
  let cont = List.fold_left (fun m (b, o, v) -> CM.add (b, o) v m) CM.empty cells in
  { m_size = (fun b -> List.find_map (fun (v, s) -> if Zt.equal v b then Some s else None) vars);
    m_base = (fun b -> Zt.mul b (Zt.of_int 256));
    m_cont = (fun b o -> CM.find_opt (b, o) cont);
    m_fun = (fun _ -> None) }

let env : env = fun vid -> vid

(* Do the C99 guards of a statement hold in [m]? *)
let guards_hold fl m g =
  List.for_all (fun (a, _) ->
      if c99_code (api_alarm_code a) then
        (match api_holds fl env m a with Some true -> true | _ -> false)
      else true) g

let guards_hold_upstream fl m g =
  List.for_all (fun (a, _) ->
      if c99_code (api_alarm_code a) then
        (match api_holds_upstream fl env m a with Some true -> true | _ -> false)
      else true) g

(* The model executes with the C99 checks only (warning flags off), as the
   sanitizers do. *)
let exec_flags = { (c99_flags api_flags_default) with f_initialized = true }

let run_prog (p : Partc_corpus.prog) =
  List.iter (fun (k, i) ->
      Printf.printf "{\"prog\":%S,\"stmt\":%d,\"v\":%s,\"u\":%s,\"vcrash\":%b,\"ucrash\":%b}\n"
        p.name k (codes_json (api_rte_instr p.flags i)) (codes_json (api_rte_instr_upstream p.flags i))
        (api_crash_instr p.flags i) (api_crash_instr_upstream p.flags i)) p.stmts;
  List.iteri (fun j cells ->
      let m0 = mk_mem p.vars cells in
      let vfail = ref (-1) and ufail = ref (-1) and ub = ref "" and ubk = ref (-1)
      and stuck = ref (-1) in
      let rec go m = function
        | [] -> ()
        | (k, i) :: rest ->
            let gv = api_rte_instr (c99_flags p.flags) i in
            if !vfail < 0 && not (guards_hold exec_flags m gv) then vfail := k;
            let gu = api_rte_instr_upstream (c99_flags p.flags) i in
            if !ufail < 0 && not (guards_hold_upstream exec_flags m gu) then ufail := k;
            (match api_exec_instr exec_flags env m i with
             | Ok m' -> go m' rest
             | Ub kd -> ub := ub_name kd; ubk := k
             | Stuck -> stuck := k)
      in
      go m0 p.stmts;
      Printf.printf "{\"prog\":%S,\"run\":%d,\"vfail\":%d,\"ufail\":%d,\"ub\":%S,\"ubk\":%d,\"stuck\":%d}\n"
        p.name j !vfail !ufail !ub !ubk !stuck) p.runs

let () = List.iter run_prog Partc_corpus.corpus
