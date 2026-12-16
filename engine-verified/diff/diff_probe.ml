(* Differential verification harness comparing:
     - Verified track: Rocq-verified Engine_core, extracted to OCaml
       (`Engine_core_rocq`, used through its `api_*` surface only);
     - Reference: live Frama-C 34.0~beta Eva (`Eva__Alarmset` called directly,
       and whole analyses run in-process with `Eva.Analysis.compute`, read
       back with `Eva.Results`, `Alarms` and `Property_status`);
     - Ground truth: real C executions.  Part B replays the C99 oracle
       `c99_engine_oracle.c` (gcc/clang, -O2/-O0); Part C replays seeded
       generated snippets compiled with gcc and clang (plus sanitizers).

   The plugin has two stages, selected by DIFF_STAGE (see run_diff.sh):
     - `gen`: writes `eva_harness.c` (one `eva_main_<id>` per oracle program,
       parameters constrained to the declared IN ranges, SPECIALS built
       explicitly) and `snippets.c` (Part C programs, dual build: with
       -DSNIP_CONCRETE a driver that prints the concrete ground truth,
       without it the text analyzed by Eva and translated for Engine_core);
     - `run`: Part A (Alarmset API fuzzing), Part B (oracle programs),
       Part C (snippets), the live re-check of every catalogued defect, and
       the JSON report DIFF_OUT.

   Eva runs under three configurations (default; five more domains; the
   same with -eva-slevel 40).  Each configuration is one analysis of the
   oracle programs and one of the snippets, from an entry point that calls
   every program under a nondeterministic condition.  No Eva parameter is
   ever set back to an earlier value inside the process: doing so triggers
   the catalogued kernel defect bug_stale_status_after_tuning_revert, whose
   standalone reproducer `repro_stale_status.c` is written by stage `gen`
   and run by run_diff.sh.

   Soundness is decided from the concrete runs and from an independent
   reference model of alarm maps written below; the extracted code is never
   called to decide it (abstract values of Engine_core are decoded here from
   the extracted data types).  A concrete value outside Engine_core's final
   abstract value is a failure of the verified side and makes the report
   "failed".  A concrete value outside Eva's final value, a concretely
   reached statement that Eva marks dead, a concretely failing assertion
   that Eva proves, a concrete undefined behaviour without alarm, or an
   exception, is a Frama-C candidate: it must be attributed to a catalogued
   `known_bugs` entry, otherwise it is listed in `framac_unexplained_samples`
   and the report is "failed".

   Limits (stated in the report too): Engine_core analyses a translation of
   the Cil body to the mini-AST of `EngineApi.v`; programs using a construct
   outside that translation are skipped with a syntactic reason decided
   before any analysis.  Precision is compared on a neutral value form
   (finite set, or interval with congruence, or float interval with NaN
   flag); pointers are not compared. *)

module K = Frama_c_kernel
module AS = Eva__Alarmset
module E = Engine_diff_rocq
module Ival = K.Ival
module Fval = K.Fval
module Cv = K.Cvalue
open K.Cil_types

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON                                                *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> ( try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 150
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "run"
let gen_dir = match Sys.getenv_opt "DIFF_GEN_DIR" with Some s -> s | None -> "."
let oracle_c_path = Sys.getenv_opt "DIFF_ORACLE_C"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let snippet_truth_path = Sys.getenv_opt "DIFF_SNIPPET_TRUTH"
let engine_wfuel = getenv_int "DIFF_ENGINE_WFUEL" 40
let engine_nfuel = getenv_int "DIFF_ENGINE_NFUEL" 2
let engine_timeout = getenv_int "DIFF_ENGINE_TIMEOUT" 60

let rng_state = ref 0L

let rng_reset salt =
  rng_state := Int64.logxor (Int64.of_int (seed + (salt * 7919))) 0x9e3779b97f4a7c15L;
  if !rng_state = 0L then rng_state := 0x2545F4914F6CDD1DL

let next_u64 () =
  let x = !rng_state in
  let x = Int64.logxor x (Int64.shift_right_logical x 12) in
  let x = Int64.logxor x (Int64.shift_left x 25) in
  let x = Int64.logxor x (Int64.shift_right_logical x 27) in
  rng_state := x;
  Int64.mul x 0x2545F4914F6CDD1DL

let rng_int bound =
  if bound <= 0 then 0 else Int64.to_int (Int64.unsigned_rem (next_u64 ()) (Int64.of_int bound))

let rng_range lo hi = lo + rng_int (hi - lo + 1)
let rng_bool () = rng_int 2 = 0
let pick arr = arr.(rng_int (Array.length arr))
let pick_l l = List.nth l (rng_int (List.length l))

module J = struct
  let escape s =
    let buf = Buffer.create (String.length s + 8) in
    String.iter
      (fun c ->
        match c with
        | '"' -> Buffer.add_string buf "\\\""
        | '\\' -> Buffer.add_string buf "\\\\"
        | '\n' -> Buffer.add_string buf "\\n"
        | '\r' -> Buffer.add_string buf "\\r"
        | '\t' -> Buffer.add_string buf "\\t"
        | c when Char.code c < 0x20 || Char.code c > 0x7e -> Buffer.add_char buf '?'
        | c -> Buffer.add_char buf c)
      s;
    Buffer.contents buf

  let str s = p "\"%s\"" (escape s)
  let bool b = if b then "true" else "false"
  let int i = string_of_int i
  let float f = p "%.3f" f
  let list items = "[" ^ String.concat "," items ^ "]"
  let obj fields = "{" ^ String.concat "," (List.map (fun (k, v) -> p "%s:%s" (str k) v) fields) ^ "}"
end

let z = Z.of_int
let zs = Z.of_string
let two_pow n = Z.shift_left Z.one n

let read_lines path =
  let ic = open_in path in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> List.rev acc in
  let l = go [] in
  close_in ic;
  l

let write_file path contents =
  let oc = open_out_bin path in
  output_string oc contents;
  close_out oc

let clean_exn exn =
  let s = Printexc.to_string exn in
  let s = String.map (fun c -> if c = '\n' then ' ' else c) s in
  if String.length s > 300 then String.sub s 0 300 else s

let truncate n s = if String.length s > n then String.sub s 0 n ^ "..." else s

let has_prefix pre s = String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

let contains_sub s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in
  m = 0 || go 0

(* ------------------------------------------------------------------------ *)
(* C scalar types shared by the oracle parser and the snippet generator     *)
(* ------------------------------------------------------------------------ *)

type cty = SC | UC | SS | US | SI | UI | SL | UL | F32 | F64

let cty_name = function
  | SC -> "signed char"
  | UC -> "unsigned char"
  | SS -> "short"
  | US -> "unsigned short"
  | SI -> "int"
  | UI -> "unsigned int"
  | SL -> "long long"
  | UL -> "unsigned long long"
  | F32 -> "float"
  | F64 -> "double"

let cty_of_name s =
  match String.trim s with
  | "signed char" -> SC
  | "unsigned char" -> UC
  | "short" -> SS
  | "unsigned short" -> US
  | "int" -> SI
  | "unsigned int" -> UI
  | "long long" -> SL
  | "unsigned long long" -> UL
  | "float" -> F32
  | "double" -> F64
  | other -> failwith ("unknown C type in oracle: " ^ other)

let cty_bits = function SC | UC -> 8 | SS | US -> 16 | SI | UI | F32 -> 32 | SL | UL | F64 -> 64
let cty_signed = function SC | SS | SI | SL -> true | _ -> false
let cty_is_float = function F32 | F64 -> true | _ -> false

let cty_min t = if cty_signed t then Z.neg (two_pow (cty_bits t - 1)) else Z.zero

let cty_max t =
  if cty_signed t then Z.pred (two_pow (cty_bits t - 1)) else Z.pred (two_pow (cty_bits t))

let promote = function SC | UC | SS | US -> SI | t -> t
let cty_rank = function SI -> 1 | UI -> 2 | SL -> 3 | UL -> 4 | F32 -> 5 | F64 -> 6 | _ -> 0

let uac a b =
  let a = promote a and b = promote b in
  if cty_rank a >= cty_rank b then a else b

let is_narrow = function SC | UC | SS | US -> true | _ -> false
let int_min32 = zs "-2147483648"
let int_max32 = zs "2147483647"
let ll_min = zs "-9223372036854775808"
let ll_max = zs "9223372036854775807"

(* C literal of an integer and the type the literal has in C. *)
let c_lit (v : Z.t) : string =
  if Z.equal v int_min32 then "(-2147483647 - 1)"
  else if Z.geq v int_min32 && Z.leq v int_max32 then
    if Z.sign v < 0 then "(" ^ Z.to_string v ^ ")" else Z.to_string v
  else if Z.sign v > 0 && Z.leq v (zs "4294967295") then Z.to_string v ^ "U"
  else if Z.equal v ll_min then "(-9223372036854775807LL - 1)"
  else if Z.geq v ll_min && Z.leq v ll_max then
    if Z.sign v < 0 then "(" ^ Z.to_string v ^ "LL)" else Z.to_string v ^ "LL"
  else Z.to_string v ^ "ULL"

let lit_ty (v : Z.t) : cty =
  if Z.geq v int_min32 && Z.leq v int_max32 then SI
  else if Z.sign v > 0 && Z.leq v (zs "4294967295") then UI
  else if Z.geq v ll_min && Z.leq v ll_max then SL
  else UL

let f_lit (f : float) : string = if f < 0.0 then p "(%.2f)" f else p "%.2f" f

(* Typed argument for the Frama_C_*interval builtins. *)
let harness_decl (k : int) (ty : cty) (lo : string) (hi : string) (special : bool) : string list =
  let tn = cty_name ty in
  match ty with
  | F32 | F64 ->
      [ p "  double d%d = Frama_C_double_interval(%s, %s);" k lo hi ]
      @ (if special then
           [
             p "  int s%d = Frama_C_interval(0, 5);" k;
             p "  double z%d = 0.0;" k;
             p "  if (s%d == 1) { d%d = z%d; }" k k k;
             p "  if (s%d == 2) { d%d = -z%d; }" k k k;
             p "  if (s%d == 3) { d%d = 1.0 / z%d; }" k k k;
             p "  if (s%d == 4) { d%d = -1.0 / z%d; }" k k k;
             p "  if (s%d == 5) { d%d = z%d / z%d; }" k k k k;
           ]
         else [])
      @ [ p "  %s p%d = (%s)d%d;" tn k tn k ]
  | UL -> [ p "  %s p%d = Frama_C_unsigned_long_long_interval(%sULL, %sULL);" tn k lo hi ]
  | SL ->
      let l v = if v = "-9223372036854775808" then "(-9223372036854775807LL - 1)" else v ^ "LL" in
      [ p "  %s p%d = Frama_C_long_long_interval(%s, %s);" tn k (l lo) (l hi) ]
  | UI -> [ p "  %s p%d = Frama_C_unsigned_int_interval(%sU, %sU);" tn k lo hi ]
  | _ ->
      let l v = if v = "-2147483648" then "(-2147483647 - 1)" else v in
      [ p "  %s p%d = (%s)Frama_C_interval(%s, %s);" tn k tn (l lo) (l hi) ]

(* ------------------------------------------------------------------------ *)
(* Oracle source text: markers                                              *)
(* ------------------------------------------------------------------------ *)

type oparam = { op_name : string; op_ty : cty; op_lo : Z.t; op_hi : Z.t; op_special : bool }

type oprog = {
  o_id : int;
  o_name : string;
  o_group : string;
  o_params : oparam list;
  o_obs : (string * string) list;
  o_endian : bool;
  o_epilogue_line : int;
}

let split_ws s = List.filter (fun x -> x <> "") (String.split_on_char ' ' s)

let parse_oracle_source (path : string) : oprog list =
  let lines = Array.of_list (read_lines path) in
  let progs = ref [] in
  let group = ref "ungrouped" in
  let cur = ref None in
  Array.iteri
    (fun idx line ->
      let lnum = idx + 1 in
      let t = String.trim line in
      if has_prefix "Group " t && contains_sub t "(programs" then begin
        (* "Group 1: loops (programs 1 to 28)" *)
        match String.index_opt t ':' with
        | Some i ->
            let rest = String.sub t (i + 1) (String.length t - i - 1) in
            let name = match String.index_opt rest '(' with Some j -> String.sub rest 0 j | None -> rest in
            group := String.concat "_" (split_ws (String.trim name))
        | None -> ()
      end
      else if has_prefix "/* PROG-BEGIN " line then begin
        match split_ws line with
        | [ _; _; idf; namef; _ ] ->
            let id = int_of_string (String.sub idf 3 (String.length idf - 3)) in
            let name = String.sub namef 5 (String.length namef - 5) in
            cur :=
              Some
                { o_id = id; o_name = name; o_group = !group; o_params = []; o_obs = []; o_endian = false; o_epilogue_line = 0 }
        | _ -> failwith ("bad PROG-BEGIN line: " ^ line)
      end
      else
        match !cur with
        | None -> ()
        | Some pr ->
            if has_prefix "/* IN " line then begin
              match split_ws line with
              | [ _; _; name; lo; hi; _ ] ->
                  cur := Some { pr with o_params = pr.o_params @ [ { op_name = name; op_ty = SI; op_lo = zs lo; op_hi = zs hi; op_special = false } ] }
              | _ -> failwith ("bad IN line: " ^ line)
            end
            else if has_prefix "/* SPECIALS " line then begin
              match split_ws line with
              | [ _; _; name; _ ] ->
                  cur := Some { pr with o_params = List.map (fun q -> if q.op_name = name then { q with op_special = true } else q) pr.o_params }
              | _ -> failwith ("bad SPECIALS line: " ^ line)
            end
            else if has_prefix "/* ENDIAN little" line then cur := Some { pr with o_endian = true }
            else if has_prefix "/* OBS " line then begin
              match split_ws line with
              | [ _; _; name; kind; _ ] -> cur := Some { pr with o_obs = pr.o_obs @ [ (name, kind) ] }
              | _ -> failwith ("bad OBS line: " ^ line)
            end
            else if has_prefix (p "static void prog_%d(" pr.o_id) line then begin
              let i = String.index line '(' and j = String.rindex line ')' in
              let args = String.sub line (i + 1) (j - i - 1) in
              let parts = List.map String.trim (String.split_on_char ',' args) in
              let tys =
                List.map
                  (fun a ->
                    let k = String.rindex a ' ' in
                    (String.sub a (k + 1) (String.length a - k - 1), cty_of_name (String.sub a 0 k)))
                  parts
              in
              cur := Some { pr with o_params = List.map (fun q -> { q with op_ty = List.assoc q.op_name tys }) pr.o_params }
            end
            else if String.trim line = "/* EPILOGUE */" then cur := Some { pr with o_epilogue_line = lnum }
            else if has_prefix "/* PROG-END " line then begin
              progs := pr :: !progs;
              cur := None
            end)
    lines;
  List.rev !progs

let gen_oracle_harness (progs : oprog list) : string =
  let b = Buffer.create 65536 in
  let add s = Buffer.add_string b s; Buffer.add_char b '\n' in
  add "/* Generated by diff_probe.ml (stage gen): Eva entry points of the oracle programs. */";
  add "#include \"__fc_builtin.h\"";
  add "#include \"c99_engine_oracle.c\"";
  List.iter
    (fun pr ->
      add (p "void eva_main_%d(void)" pr.o_id);
      add "{";
      List.iteri
        (fun k q ->
          let lo, hi =
            if cty_is_float q.op_ty then (Z.to_string q.op_lo ^ ".0", Z.to_string q.op_hi ^ ".0")
            else (Z.to_string q.op_lo, Z.to_string q.op_hi)
          in
          List.iter add (harness_decl k q.op_ty lo hi q.op_special))
        pr.o_params;
      add (p "  prog_%d(%s);" pr.o_id (String.concat ", " (List.mapi (fun k _ -> p "p%d" k) pr.o_params)));
      add "}")
    progs;
  add "void eva_all(void)";
  add "{";
  List.iter
    (fun pr ->
      add (p "  if (Frama_C_interval(0, 1)) { eva_main_%d(); }" pr.o_id);
      add "  /*@ slevel merge; */")
    progs;
  add "  return;";
  add "}";
  Buffer.contents b

(* ------------------------------------------------------------------------ *)
(* Part C: seeded snippet generator                                         *)
(* ------------------------------------------------------------------------ *)

type sparam = {
  p_name : string;
  p_ty : cty;
  p_lo : Z.t;
  p_hi : Z.t;
  p_cands : Z.t list;
  p_fcands : float list; (* finite candidates of a floating parameter (multiples of 0.25) *)
  p_special : bool;
}

type snip = {
  sn_id : int;
  sn_family : string;
  sn_params : sparam list;
  mutable sn_obs : (string * cty) list;
  mutable sn_nreach : int;
  mutable sn_line0 : int;
  mutable sn_line1 : int;
}

let gbuf = Buffer.create (1 lsl 18)
let gline = ref 1

let emit s =
  Buffer.add_string gbuf s;
  Buffer.add_char gbuf '\n';
  incr gline

let snips : snip list ref = ref []
let cur_snip : snip option ref = ref None
let the_snip () = match !cur_snip with Some s -> s | None -> failwith "no current snippet"

let begin_snip id family params =
  let s = { sn_id = id; sn_family = family; sn_params = params; sn_obs = []; sn_nreach = 0; sn_line0 = !gline; sn_line1 = 0 } in
  cur_snip := Some s;
  emit (p "void snip_%d(%s)" id (String.concat ", " (List.map (fun q -> p "%s %s" (cty_name q.p_ty) q.p_name) params)));
  emit "{"

let decl name ty init = emit (p "    %s %s = %s;" (cty_name ty) name init)
let obs name ty = let s = the_snip () in s.sn_obs <- s.sn_obs @ [ (name, ty) ]
let decl_obs name ty init = decl name ty init; obs name ty

let reach () =
  let s = the_snip () in
  let j = s.sn_nreach in
  s.sn_nreach <- j + 1;
  emit (p "    REACH(%d);" j)

(* A statement that has undefined behaviour exactly when [cond] holds. *)
let ub cond stmt =
  emit (p "    UB(%d, %s);" (!gline + 1) cond);
  emit ("    " ^ stmt)

let guarded (c : string option) stmt = match c with Some c -> ub c stmt | None -> emit ("    " ^ stmt)

(* ACSL assertion and its concrete twin. *)
let chk_assert acsl ccond =
  emit (p "    /*@ assert %s; */" acsl);
  emit (p "    CHK(%d, %s);" (!gline - 1) ccond)

let end_snip () =
  let s = the_snip () in
  List.iteri
    (fun k (name, ty) -> emit (p "    %s(%d, %s);" (if cty_is_float ty then "OBS_F" else "OBS_I") k name))
    s.sn_obs;
  emit "}";
  s.sn_line1 <- !gline - 1;
  snips := s :: !snips;
  cur_snip := None

type atom = { a_txt : string; a_ty : cty }

let atom v t = { a_txt = v; a_ty = t }
let atom_lit v = { a_txt = c_lit v; a_ty = lit_ty v }
let ll x = p "(long long)(%s)" x

(* Undefined-behaviour condition of [a op b] (C text), [None] when the
   operation is always defined.  The classes are those Eva alarms on with
   the options of run_diff.sh: signed overflow, division by zero, invalid
   shift operands. *)
let ub_binop (op : string) (a : atom) (b : atom) : string option =
  let r = uac a.a_ty b.a_ty in
  let pa = promote a.a_ty in
  match op with
  | "+" | "-" | "*" -> (
      match r with
      | SI -> Some (p "(%s %s %s > 2147483647LL || %s %s %s < -2147483648LL)" (ll a.a_txt) op (ll b.a_txt) (ll a.a_txt) op (ll b.a_txt))
      | SL -> Some (p "ovf_%s(%s, %s)" (match op with "+" -> "add" | "-" -> "sub" | _ -> "mul") (ll a.a_txt) (ll b.a_txt))
      | _ -> None)
  | "/" | "%" -> (
      match r with
      | SI -> Some (p "((%s) == 0 || ((%s) == (-2147483647 - 1) && (%s) == -1))" b.a_txt a.a_txt b.a_txt)
      | SL -> Some (p "(%s == 0 || (%s == (-9223372036854775807LL - 1) && %s == -1))" (ll b.a_txt) (ll a.a_txt) (ll b.a_txt))
      | UI | UL -> Some (p "((%s)(%s) == 0)" (cty_name r) b.a_txt)
      | _ -> None)
  | "<<" ->
      let w = cty_bits pa in
      if cty_signed pa then
        Some
          (p "((%s) < 0 || (%s) >= %d || (%s) < 0 || (%s) > (%s >> (%s)))" b.a_txt b.a_txt w a.a_txt a.a_txt
             (if w = 32 then "2147483647" else "9223372036854775807LL")
             b.a_txt)
      else Some (p "((%s) < 0 || (%s) >= %d)" b.a_txt b.a_txt w)
  | ">>" -> Some (p "((%s) < 0 || (%s) >= %d)" b.a_txt b.a_txt (cty_bits pa))
  | _ -> None

let binop_ty op a b = match op with "<<" | ">>" -> promote a.a_ty | _ -> uac a.a_ty b.a_ty

let ub_neg (a : atom) : string option =
  match promote a.a_ty with
  | SI when a.a_ty = SI -> Some (p "((%s) == (-2147483647 - 1))" a.a_txt)
  | SL -> Some (p "((%s) == (-9223372036854775807LL - 1))" a.a_txt)
  | _ -> None

(* Undefined-behaviour condition of the conversion (T)d of a double. *)
let ub_float_to_int (t : cty) (d : string) : string =
  match t with
  | SL -> p "(!((%s) >= -9223372036854775808.0 && (%s) < 9223372036854775808.0))" d d
  | UL -> p "(!((%s) > -1.0 && (%s) < 18446744073709551616.0))" d d
  | _ -> p "(!((%s) > %s.0 - 1.0 && (%s) < %s.0 + 1.0))" d (Z.to_string (cty_min t)) d (Z.to_string (cty_max t))

let int_tys = [| SC; UC; SS; US; SI; SI; SI; UI; UI; SL; UL |]

let interesting (t : cty) : Z.t list =
  let cands =
    [ "0"; "1"; "-1"; "2"; "7"; "100"; "127"; "128"; "255"; "256"; "32767"; "32768"; "65535"; "65536"; "2147483647";
      "2147483648"; "4294967295"; "4294967296"; "-128"; "-129"; "-32768"; "-2147483648"; "9223372036854775807";
      "-9223372036854775808"; "18446744073709551615" ]
  in
  List.filter (fun c -> Z.geq c (cty_min t) && Z.leq c (cty_max t)) (List.map zs cands)

let z_range lo hi =
  let rec go v acc = if Z.gt v hi then List.rev acc else go (Z.succ v) (v :: acc) in
  go lo []

let sort_uniq_z l = List.sort_uniq Z.compare l

let mk_window name ty center r1 r2 =
  let lo = Z.max (cty_min ty) (Z.sub center (z r1)) and hi = Z.min (cty_max ty) (Z.add center (z r2)) in
  { p_name = name; p_ty = ty; p_lo = lo; p_hi = hi; p_cands = z_range lo hi; p_fcands = []; p_special = false }

let mk_param name ty =
  if rng_int 5 = 0 then begin
    let lo = cty_min ty and hi = cty_max ty in
    let extra = [ pick_l (interesting ty); pick_l (interesting ty); Z.of_int (rng_range 2 50) ] in
    let cands = [ lo; Z.succ lo; Z.pred hi; hi; Z.zero; Z.one ] @ (if cty_signed ty then [ Z.minus_one ] else []) @ extra in
    let cands = List.filter (fun c -> Z.geq c lo && Z.leq c hi) cands in
    { p_name = name; p_ty = ty; p_lo = lo; p_hi = hi; p_cands = sort_uniq_z cands; p_fcands = []; p_special = false }
  end
  else mk_window name ty (pick_l (interesting ty)) (rng_range 1 4) (rng_range 1 4)

let mk_fparam name ty =
  let ks = List.sort_uniq compare (0 :: List.init 4 (fun _ -> rng_range (-12) 12)) in
  let fc = List.map (fun k -> float_of_int k /. 4.0) ks in
  let lo = List.hd ks and hi = List.nth ks (List.length ks - 1) in
  { p_name = name; p_ty = ty; p_lo = z lo; p_hi = z hi; p_cands = []; p_fcands = fc; p_special = rng_int 10 < 7 }

let const_near (cands : Z.t list) : Z.t =
  let v = Z.add (pick_l cands) (z (rng_range (-1) 1)) in
  Z.max ll_min (Z.min (Z.pred (two_pow 64)) v)

let ll_lit (v : Z.t) : string = if Z.equal v ll_min then "(-9223372036854775807LL - 1)" else Z.to_string v ^ "LL"
let cmp_ops = [| "<"; "<="; ">"; ">="; "=="; "!=" |]

(* Integer term without undefined behaviour over the variables [vars]. *)
let gen_term (vars : (string * cty) list) (cands : Z.t list) : atom =
  let v, t = pick_l vars in
  match rng_int 14 with
  | 0 | 1 | 2 | 3 | 4 -> atom v t
  | 5 | 6 | 7 -> atom_lit (const_near cands)
  | 8 ->
      let ct = pick int_tys in
      atom (p "(%s)%s" (cty_name ct) v) ct
  | 9 ->
      let m = pick [| z 1; z 3; z 0x7f; z 0x80; z 0xff; zs "2147483648" |] in
      atom (p "(%s & %s)" v (c_lit m)) (uac t (lit_ty m))
  | 10 -> atom (p "(~%s)" v) (promote t)
  | 11 | 12 ->
      let w, tw = pick_l vars in
      if (is_narrow t && is_narrow tw) || not (cty_signed (uac t tw)) then
        atom (p "(%s %s %s)" v (if rng_bool () then "+" else "-") w) (uac t tw)
      else atom v t
  | _ ->
      let k = rng_range 1 3 in
      if is_narrow t || not (cty_signed (promote t)) then atom (p "(%s %s %d)" v (if rng_bool () then "+" else "-") k) (promote t)
      else atom v t

let rec gen_cond (d : int) (vars : (string * cty) list) (cands : Z.t list) : string =
  if d > 0 && rng_int 3 = 0 then begin
    let a = gen_cond (d - 1) vars cands and b = gen_cond (d - 1) vars cands in
    match rng_int 5 with
    | 0 | 1 -> p "(%s && %s)" a b
    | 2 | 3 -> p "(%s || %s)" a b
    | _ -> p "!(%s && %s)" a b
  end
  else
    match rng_int 12 with
    | 0 -> fst (pick_l vars)
    | 1 -> p "!%s" (fst (pick_l vars))
    | 2 -> (
        let v, t = pick_l vars and w, tw = pick_l vars in
        let safe = (is_narrow t && is_narrow tw) || not (cty_signed (uac t tw)) in
        if safe then p "(%s != 0 && %s %s %s %s %s)" w v (if rng_bool () then "/" else "%") w (pick cmp_ops) (c_lit (z (rng_range (-2) 3)))
        else p "%s %s %s" v (pick cmp_ops) w)
    | _ ->
        let l = gen_term vars cands and r = gen_term vars cands in
        let c = p "%s %s %s" l.a_txt (pick cmp_ops) r.a_txt in
        if rng_int 6 = 0 then p "!(%s)" c else c

(* Assertion on an integer variable whose truth depends on the inputs. *)
let gen_assert (v : string) (t : cty) (cands : Z.t list) =
  if t <> UL then begin
    let k = Z.min ll_max (const_near cands) in
    let op = pick cmp_ops in
    chk_assert (p "%s %s %s" v op (Z.to_string k)) (p "(long long)%s %s %s" v op (ll_lit k))
  end

let gen_guard id =
  let t1 = pick int_tys and t2 = pick int_tys in
  let pa = mk_param "a" t1 and pb = mk_param "b" t2 in
  begin_snip id "guard" [ pa; pb ];
  decl_obs "x" t1 "a";
  decl_obs "y" t2 "b";
  decl_obs "r" SI "0";
  decl_obs "xt" t1 "0";
  decl_obs "yt" t2 "0";
  decl_obs "xe" t1 "0";
  decl_obs "ye" t2 "0";
  let vars = [ ("x", t1); ("y", t2) ] in
  let cands = pa.p_cands @ pb.p_cands in
  emit (p "    if (%s) {" (gen_cond 2 vars cands));
  reach ();
  emit "    xt = x;";
  emit "    yt = y;";
  emit "    r = 1;";
  if rng_bool () then gen_assert "x" t1 pa.p_cands;
  if rng_bool () then begin
    emit (p "    if (%s) {" (gen_cond 1 vars cands));
    reach ();
    emit "    xt = x;";
    emit "    yt = y;";
    emit "    r = 3;";
    if rng_bool () then gen_assert "y" t2 pb.p_cands;
    emit "    }"
  end;
  emit "    } else {";
  reach ();
  emit "    xe = x;";
  emit "    ye = y;";
  emit "    r = 2;";
  if rng_bool () then gen_assert "y" t2 pb.p_cands;
  if rng_int 3 = 0 then begin
    emit (p "    if (%s) {" (gen_cond 1 vars cands));
    reach ();
    emit "    xe = x;";
    emit "    r = 4;";
    emit "    }"
  end;
  emit "    }";
  end_snip ()

let f_consts = [| "0.0"; "(-0.0)"; "1.0"; "(-1.0)"; "0.5"; "(-1.5)"; "2.0"; "3.0"; "0.25" |]

let gen_fterm (vars : string list) : string =
  let v = pick_l vars in
  match rng_int 12 with
  | 0 | 1 | 2 | 3 | 4 -> v
  | 5 | 6 | 7 -> pick f_consts
  | 8 -> p "(-%s)" v
  | 9 -> p "(%s %s %s)" v (pick [| "+"; "-"; "*"; "/" |]) (pick_l vars)
  | 10 -> p "(%s * %s)" v (pick f_consts)
  | _ -> p "(float)%s" v

let rec gen_fcond (d : int) (vars : string list) : string =
  if d > 0 && rng_int 3 = 0 then begin
    let a = gen_fcond (d - 1) vars and b = gen_fcond (d - 1) vars in
    match rng_int 5 with 0 | 1 -> p "(%s && %s)" a b | 2 | 3 -> p "(%s || %s)" a b | _ -> p "!(%s || %s)" a b
  end
  else
    match rng_int 10 with
    | 0 -> pick_l vars
    | 1 -> p "!%s" (pick_l vars)
    | 2 -> let v = pick_l vars in p "%s %s %s" v (pick [| "=="; "!=" |]) v
    | _ ->
        let c = p "%s %s %s" (gen_fterm vars) (pick cmp_ops) (gen_fterm vars) in
        if rng_int 4 = 0 then p "!(%s)" c else c

let gen_float id =
  let t1 = if rng_int 4 = 0 then F32 else F64 and t2 = if rng_int 4 = 0 then F32 else F64 in
  let pa = mk_fparam "a" t1 and pb = mk_fparam "b" t2 in
  begin_snip id "float" [ pa; pb ];
  decl_obs "x" t1 "a";
  decl_obs "y" t2 "b";
  decl_obs "z" F64 "0.0";
  decl_obs "r" SI "0";
  decl_obs "xt" t1 "0.0";
  decl_obs "yt" t2 "0.0";
  decl_obs "xe" t1 "0.0";
  decl_obs "ye" t2 "0.0";
  decl_obs "k" SI "0";
  let vars = [ "x"; "y" ] in
  if rng_bool () then emit (p "    z = x %s y;" (pick [| "+"; "-"; "*"; "/" |])) else emit (p "    z = %s;" (gen_fterm vars));
  let vars = [ "x"; "y"; "z" ] in
  emit (p "    if (%s) {" (gen_fcond 2 vars));
  reach ();
  emit "    xt = x;";
  emit "    yt = y;";
  emit "    r = 1;";
  if rng_bool () then begin
    emit (p "    if (%s) {" (gen_fcond 1 vars));
    reach ();
    emit "    xt = x;";
    emit "    r = 3;";
    emit "    }"
  end;
  emit "    } else {";
  reach ();
  emit "    xe = x;";
  emit "    ye = y;";
  emit "    r = 2;";
  emit "    }";
  if rng_bool () then begin
    let src = pick_l vars in
    let t = pick [| SI; SI; UC; SS; UI |] in
    ub (ub_float_to_int t src) (p "k = (int)(%s)%s;" (cty_name t) src)
  end;
  end_snip ()

let gen_loop id =
  let ct = pick [| SI; SI; UI; UC; SC; SS; US; SL |] in
  let nt = pick [| SI; ct; UI |] in
  let c0 = pick_l (interesting ct) in
  let pa = mk_window "a" ct c0 (rng_range 0 2) (rng_range 0 2) in
  let nc = Z.add c0 (z (rng_range (-1) 8)) in
  let nc = Z.max (cty_min nt) (Z.min (cty_max nt) nc) in
  let pn = mk_window "n" nt nc (rng_range 0 2) (rng_range 0 2) in
  let st = pick [| SI; UI; SL |] in
  begin_snip id "loop" [ pa; pn ];
  decl_obs "i" ct "a";
  decl_obs "s" st "0";
  decl_obs "c" SI "0";
  decl_obs "r" SI "0";
  let i = atom "i" ct and s = atom "s" st in
  let cmp = pick [| "<"; "<"; "<="; "!="; ">"; ">=" |] in
  let up = cmp = "<" || cmp = "<=" || (cmp = "!=" && rng_bool ()) in
  let k = rng_range 1 3 in
  let step_txt, step_ub =
    match rng_int 6 with
    | 0 | 1 | 2 -> if up then ("i++", ub_binop "+" i (atom "1" SI)) else ("i--", ub_binop "-" i (atom "1" SI))
    | 3 | 4 -> if up then (p "i += %d" k, ub_binop "+" i (atom_lit (z k))) else (p "i -= %d" k, ub_binop "-" i (atom_lit (z k)))
    | _ -> if up then ("i *= 2", ub_binop "*" i (atom "2" SI)) else ("i /= 2", None)
  in
  let body allow_continue =
    for _ = 1 to rng_range 1 3 do
      match rng_int 6 with
      | 0 | 1 -> guarded (ub_binop "+" s i) "s = s + i;"
      | 2 -> emit "    c++;"
      | 3 ->
          emit (p "    if (i == %s) {" (c_lit (const_near pn.p_cands)));
          reach ();
          emit "    break;";
          emit "    }"
      | 4 ->
          if allow_continue then begin
            emit "    if ((c & 1) == 0) {";
            emit "    c += 3;";
            emit "    continue;";
            emit "    }"
          end
          else emit "    c += 2;"
      | _ ->
          emit (p "    if (s > %d) {" (rng_range 1 20));
          reach ();
          emit "    s = 0;";
          emit "    }"
    done
  in
  (match rng_int 5 with
  | 0 | 1 ->
      let for_line = !gline in
      emit (p "    for (i = a; i %s n; %s) {" cmp step_txt);
      emit "    FUEL();";
      reach ();
      body false;
      (match step_ub with Some c -> emit (p "    UB(%d, %s);" for_line c) | None -> ());
      emit "    }"
  | 2 ->
      emit (p "    while (i %s n && c < %d) {" cmp (rng_range 3 30));
      emit "    FUEL();";
      reach ();
      body false;
      emit "    c++;";
      guarded step_ub (step_txt ^ ";");
      emit "    }"
  | 3 ->
      emit "    do {";
      emit "    FUEL();";
      reach ();
      body false;
      guarded step_ub (step_txt ^ ";");
      emit (p "    } while (i %s n);" cmp)
  | _ ->
      emit "    while (1) {";
      emit "    FUEL();";
      guarded step_ub (step_txt ^ ";");
      emit (p "    if (!(i %s n)) {" cmp);
      reach ();
      emit "    break;";
      emit "    }";
      body true;
      emit "    }");
  reach ();
  emit "    if (i == n) {";
  reach ();
  emit "    r = 1;";
  emit "    } else {";
  reach ();
  emit "    r = 2;";
  emit "    }";
  if rng_bool () then gen_assert "i" ct (pa.p_cands @ pn.p_cands);
  end_snip ()

let gen_nested id =
  let pn = mk_window "n" SI (z (rng_range 0 6)) 1 2 and pm = mk_window "m" SI (z (rng_range 0 6)) 1 2 in
  begin_snip id "nested" [ pn; pm ];
  decl_obs "i" SI "0";
  decl_obs "j" SI "0";
  decl_obs "c" SI "0";
  decl_obs "s" UI "0";
  let lim = rng_range 2 25 in
  emit "    for (i = 0; i < n; i++) {";
  emit (p "    for (j = %s; j %s m; j++) {" (pick [| "0"; "i"; "1" |]) (pick [| "<"; "<="; "!=" |]));
  emit "    FUEL();";
  emit "    c++;";
  emit "    s += (unsigned int)(i * j);";
  if rng_bool () then begin
    emit (p "    if (c > %d) {" lim);
    reach ();
    emit "    break;";
    emit "    }"
  end;
  emit "    }";
  if rng_bool () then begin
    emit (p "    if (c >= %d) {" (rng_range 1 30));
    reach ();
    emit "    break;";
    emit "    }"
  end;
  emit "    }";
  reach ();
  if rng_bool () then gen_assert "i" SI pn.p_cands;
  if rng_bool () then gen_assert "c" SI [ z lim; z 0; z 12 ];
  end_snip ()

let arith_ops = [| "+"; "-"; "*"; "/"; "%"; "<<"; ">>"; "&"; "|"; "^"; "+"; "-"; "/"; "%" |]

let gen_arith id =
  let t1 = pick int_tys and t2 = pick int_tys in
  let pa = mk_param "a" t1 and pb = mk_param "b" t2 in
  begin_snip id "arith" [ pa; pb ];
  decl_obs "x" t1 "a";
  decl_obs "y" t2 "b";
  let temps = List.init 4 (fun k -> (p "t%d" k, pick int_tys)) in
  List.iter (fun (n, t) -> decl_obs n t "0") temps;
  decl_obs "r" SI "0";
  let pool = [ ("x", t1); ("y", t2) ] @ temps in
  let cands = pa.p_cands @ pb.p_cands in
  let rand_atom () =
    match rng_int 6 with
    | 0 -> atom_lit (const_near cands)
    | 1 -> atom_lit (z (rng_range (-2) 33))
    | _ -> let v, t = pick_l pool in atom v t
  in
  let one_stmt () =
    let dst, dt = pick_l (temps @ temps @ [ ("x", t1); ("y", t2) ]) in
    match rng_int 10 with
    | 0 ->
        let a = rand_atom () in
        guarded (ub_neg a) (p "%s = -%s;" dst a.a_txt)
    | 1 ->
        let a = rand_atom () in
        emit (p "    %s = %s%s;" dst (pick [| "~"; "!" |]) a.a_txt)
    | 2 ->
        let a = rand_atom () in
        emit (p "    %s = (%s)%s;" dst (cty_name (pick int_tys)) a.a_txt)
    | _ ->
        let a = rand_atom () and b = rand_atom () in
        let op = pick arith_ops in
        ignore dt;
        guarded (ub_binop op a b) (p "%s = %s %s %s;" dst a.a_txt op b.a_txt)
  in
  for _ = 1 to rng_range 3 6 do one_stmt () done;
  emit (p "    if (%s) {" (gen_cond 1 temps cands));
  reach ();
  emit "    r = 1;";
  one_stmt ();
  if rng_bool () then (let v, t = pick_l temps in gen_assert v t cands);
  emit "    } else {";
  reach ();
  emit "    r = 2;";
  one_stmt ();
  emit "    }";
  end_snip ()

let gen_mem id =
  match rng_int 6 with
  | 0 ->
      (* array, index read / write, partial initialization *)
      let n = rng_range 2 6 in
      let m = rng_range 0 n in
      let et = pick [| SI; SI; UC; SS; UI; SC |] in
      let pa = mk_window "a" SI (z (rng_range 0 n)) 2 2 and pb = mk_window "b" SI (pick_l (interesting SI)) 1 2 in
      begin_snip id "mem_array" [ pa; pb ];
      emit (p "    %s arr[%d];" (cty_name et) n);
      emit (p "    SH_DECL(sh, %d);" n);
      decl_obs "i" SI "0";
      decl_obs "t" SI "0";
      decl_obs "u" SI "0";
      emit (p "    for (i = 0; i < %d; i++) {" m);
      emit (p "    arr[i] = (%s)(i * %d);" (cty_name et) (rng_range 1 9));
      emit "    SH_SET(sh, i);";
      emit "    }";
      if rng_int 4 > 0 then begin
        ub (p "(a < 0 || a >= %d)" n) (p "arr[a] = (%s)b;" (cty_name et));
        emit "    SH_SET(sh, a);"
      end;
      let idx = pick [| "a"; p "%d" (rng_range 0 (n - 1)); p "(%d - a)" (n - 1); "(a + 1)" |] in
      ub (p "((%s) < 0 || (%s) >= %d || !sh[%s])" idx idx n idx) (p "t = (int)arr[%s];" idx);
      emit (p "    if (t %s %s) {" (pick cmp_ops) (c_lit (const_near pb.p_cands)));
      reach ();
      ub "(!sh[0])" "u = (int)arr[0];";
      emit "    } else {";
      reach ();
      emit "    u = -1;";
      emit "    }";
      end_snip ()
  | 1 ->
      (* pointer walk over an array *)
      let n = rng_range 3 6 in
      let et = pick [| SI; UC; SS; UI |] in
      let pa = mk_window "a" SI (z (rng_range 0 n)) 2 2 and pb = mk_window "b" SI (z (rng_range (-1) 2)) 1 2 in
      begin_snip id "mem_ptr" [ pa; pb ];
      emit (p "    %s arr[%d];" (cty_name et) n);
      emit (p "    %s *q;" (cty_name et));
      emit (p "    %s *q2;" (cty_name et));
      decl_obs "i" SI "0";
      decl_obs "t" SI "0";
      decl_obs "k" SI "0";
      decl_obs "e0" SI "0";
      emit (p "    for (i = 0; i < %d; i++) {" n);
      emit (p "    arr[i] = (%s)(i + %d);" (cty_name et) (rng_range 0 5));
      emit "    }";
      ub (p "(a < 0 || a > %d)" n) "q = &arr[a];";
      ub (p "((q - arr) + b < 0 || (q - arr) + b > %d)" n) "q = q + b;";
      if rng_bool () then ub (p "((q - arr) >= %d)" n) (p "*q = (%s)77;" (cty_name et));
      emit (p "    q2 = &arr[%d];" (rng_range 0 (n - 1)));
      emit "    if (q == q2) {";
      reach ();
      emit "    t = 1;";
      emit "    } else {";
      emit "    if (q < q2) {";
      reach ();
      emit "    t = 2;";
      emit "    } else {";
      reach ();
      emit "    t = 3;";
      emit "    }";
      emit "    }";
      emit (p "    while (q < &arr[%d]) {" n);
      emit "    FUEL();";
      emit "    k = k + (int)*q;";
      emit "    q++;";
      emit "    }";
      emit "    e0 = (int)arr[0];";
      end_snip ()
  | 2 ->
      (* aliasing writes must invalidate reduced values *)
      let t = pick [| SI; SI; UC; SS; UI |] in
      let pa = mk_window "a" t (pick_l (interesting t)) 2 2 and pb = mk_window "b" t (pick_l (interesting t)) 2 2 in
      let pc = mk_window "c" SI (z 0) 1 1 in
      begin_snip id "mem_alias" [ pa; pb; pc ];
      decl_obs "x" t "a";
      decl_obs "y" t "b";
      emit (p "    %s *q;" (cty_name t));
      decl_obs "xt" t "0";
      decl_obs "yt" t "0";
      decl_obs "r" SI "0";
      let k1 = c_lit (const_near pa.p_cands) and k2 = c_lit (const_near pb.p_cands) in
      emit (p "    if (c %s 0) {" (pick [| ">"; ">="; "=="; "<" |]));
      emit "    q = &x;";
      emit "    } else {";
      emit "    q = &y;";
      emit "    }";
      emit (p "    if (x %s %s) {" (pick cmp_ops) k1);
      emit (p "    *q = (%s)%s;" (cty_name t) (c_lit (const_near pa.p_cands)));
      emit "    xt = x;";
      emit (p "    if (x %s %s) {" (pick cmp_ops) k1);
      reach ();
      emit "    r = 1;";
      emit "    } else {";
      reach ();
      emit "    r = 2;";
      emit "    }";
      emit "    }";
      emit (p "    if (y %s %s) {" (pick cmp_ops) k2);
      guarded (ub_binop "+" (atom "*q" t) (atom "1" SI)) (p "*q = (%s)(*q + 1);" (cty_name t));
      emit "    yt = y;";
      emit (p "    if (y %s %s) {" (pick cmp_ops) k2);
      reach ();
      emit "    r = r + 10;";
      emit "    }";
      emit "    }";
      end_snip ()
  | 3 ->
      (* byte access to an integer object (little-endian target) *)
      let t = pick [| UI; SI; US; SS; UL |] in
      let nb = cty_bits t / 8 in
      let pa = mk_param "a" t and pk = mk_window "k" SI (z (rng_range 0 (nb - 1))) 1 1 in
      let pc = mk_window "c" SI (pick_l [ z 0; z 0x7f; z 0x80; z 0xff ]) 1 1 in
      begin_snip id "mem_bytes" [ pa; pk; pc ];
      decl "v" t "a";
      emit "    unsigned char *q = (unsigned char *)&v;";
      decl_obs "b0" UC "0";
      decl_obs "b1" UC "0";
      decl_obs "r" t "0";
      decl_obs "w" SI "0";
      ub (p "(k < 0 || k >= %d)" nb) "b0 = q[k];";
      if rng_bool () then emit (p "    q[%d] = (unsigned char)c;" (rng_range 0 (nb - 1)))
      else ub (p "(k < 0 || k >= %d)" nb) "q[k] = (unsigned char)c;";
      emit (p "    b1 = q[%d];" (rng_range 0 (nb - 1)));
      emit "    r = v;";
      emit (p "    if (b0 %s %d) {" (pick cmp_ops) (rng_range 0 255));
      reach ();
      emit "    w = 1;";
      emit "    } else {";
      reach ();
      emit "    w = 2;";
      emit "    }";
      end_snip ()
  | 4 ->
      (* struct fields through the variable, a struct pointer and a field pointer *)
      let pa = mk_window "a" SI (pick_l (interesting SS)) 2 2 and pb = mk_window "b" SI (pick_l (interesting SI)) 1 2 in
      begin_snip id "mem_struct" [ pa; pb ];
      emit "    struct sp s;";
      emit "    struct sp *ps = &s;";
      emit "    int *q = &s.f_b;";
      decl_obs "t" SI "0";
      decl_obs "u" SI "0";
      decl_obs "w" SI "0";
      emit "    s.f_a = (short)a;";
      emit "    s.f_b = b;";
      emit "    s.f_c = (unsigned char)(a + 3);";
      emit "    s.f_d = (long long)b * 3LL;";
      if rng_bool () then guarded (ub_binop "+" (atom "ps->f_b" SI) (atom "1" SI)) "ps->f_b = ps->f_b + 1;";
      if rng_bool () then guarded (ub_binop "*" (atom "*q" SI) (atom "2" SI)) "*q = *q * 2;";
      emit (p "    if (s.f_a %s ps->f_b) {" (pick cmp_ops));
      reach ();
      emit "    t = (int)ps->f_c;";
      emit "    } else {";
      reach ();
      emit "    t = (int)s.f_a;";
      emit "    }";
      emit "    u = s.f_b;";
      emit "    w = (int)(s.f_d % 7LL);";
      end_snip ()
  | _ ->
      (* possibly uninitialized local *)
      let pa = mk_window "a" SI (z (rng_range (-2) 5)) 2 2 and pb = mk_window "b" SI (pick_l (interesting SI)) 1 2 in
      begin_snip id "mem_uninit" [ pa; pb ];
      emit "    int u;";
      emit "    SH_DECL(su, 1);";
      decl_obs "t" SI "0";
      decl_obs "w" SI "5";
      emit (p "    if (a %s %d) {" (pick cmp_ops) (rng_range (-1) 4));
      emit "    u = b;";
      emit "    SH_SET(su, 0);";
      emit "    }";
      if rng_bool () then begin
        emit (p "    if (b %s %s) {" (pick cmp_ops) (c_lit (const_near pb.p_cands)));
        emit "    u = 3;";
        emit "    SH_SET(su, 0);";
        emit "    }"
      end;
      ub (p "(!su[0] || %s)" (match ub_binop "+" (atom "u" SI) (atom "1" SI) with Some c -> c | None -> "0")) "t = u + 1;";
      emit (p "    if (t %s %s) {" (pick cmp_ops) (c_lit (const_near pb.p_cands)));
      reach ();
      emit "    w = 1;";
      emit "    } else {";
      reach ();
      emit "    w = 2;";
      emit "    }";
      end_snip ()

(* Hand-written snippets (fixed text): classic pitfalls of the three bug
   classes of the brief, and the minimized reproducers of the catalogue. *)
let fixed_snippets : (string * (int -> unit)) list =
  [
    ( "fixed_uchar_counter_wrap",
      fun id ->
        let pn = mk_window "n" SI (z 254) 1 3 in
        begin_snip id "fixed_uchar_counter_wrap" [ pn ];
        decl_obs "i" UC "250";
        decl_obs "c" SI "0";
        emit "    while (i < n) {";
        emit "    FUEL();";
        reach ();
        emit "    i++;";
        emit "    c++;";
        emit "    }";
        reach ();
        end_snip () );
    ( "fixed_signed_unsigned_cmp",
      fun id ->
        let pa = mk_window "a" SI (z 0) 3 3 and pb = mk_window "b" UI (z 2) 2 2 in
        begin_snip id "fixed_signed_unsigned_cmp" [ pa; pb ];
        decl_obs "r" SI "0";
        decl_obs "xt" SI "0";
        emit "    if (a < b) {";
        reach ();
        emit "    xt = a;";
        emit "    r = 1;";
        chk_assert "a >= 0" "a >= 0";
        emit "    } else {";
        reach ();
        emit "    xt = a;";
        emit "    r = 2;";
        emit "    }";
        end_snip () );
    ( "fixed_float_zero_sign",
      fun id ->
        let pa = { (mk_fparam "a" F64) with p_special = true } in
        begin_snip id "fixed_float_zero_sign" [ pa ];
        decl_obs "x" F64 "a";
        decl_obs "y" F64 "0.0";
        decl_obs "r" SI "0";
        emit "    if (x == 0.0) {";
        reach ();
        emit "    y = 1.0 / x;";
        emit "    if (y < 0.0) {";
        reach ();
        emit "    r = 1;";
        emit "    } else {";
        reach ();
        emit "    r = 2;";
        emit "    }";
        emit "    } else {";
        emit "    if (!(x < 0.0) && !(x > 0.0)) {";
        reach ();
        emit "    r = 3;";
        emit "    }";
        emit "    }";
        end_snip () );
    ( "fixed_narrow_after_widen",
      fun id ->
        let pn = mk_window "n" SI (z 10) 3 3 in
        begin_snip id "fixed_narrow_after_widen" [ pn ];
        decl_obs "i" SI "0";
        decl_obs "r" SI "0";
        emit "    while (i < n) {";
        emit "    FUEL();";
        emit "    i += 3;";
        emit "    }";
        emit "    if (i == n) {";
        reach ();
        emit "    r = 1;";
        emit "    } else {";
        reach ();
        emit "    r = 2;";
        emit "    }";
        chk_assert "i <= n + 1" "i <= n + 1";
        end_snip () );
    ( "fixed_div_reduce",
      fun id ->
        let pa = mk_window "a" SI (z 5) 2 2 and pb = mk_window "b" SI (z 0) 2 2 in
        begin_snip id "fixed_div_reduce" [ pa; pb ];
        decl_obs "x" SI "a";
        decl_obs "y" SI "b";
        decl_obs "r" SI "0";
        ub "(y == 0)" "x = x / y;";
        emit "    if (y == 0) {";
        reach ();
        emit "    r = 1;";
        emit "    } else {";
        reach ();
        emit "    r = 2;";
        emit "    }";
        end_snip () );
    ( "fixed_unsigned_down_wrap",
      fun id ->
        let pa = mk_window "a" UI (z 3) 3 3 in
        begin_snip id "fixed_unsigned_down_wrap" [ pa ];
        decl_obs "u" UI "a";
        decl_obs "c" SI "0";
        emit "    while (u < 100U) {";
        emit "    FUEL();";
        emit "    u -= 2U;";
        emit "    c++;";
        emit "    }";
        reach ();
        chk_assert "u >= 4294967294" "u >= 4294967294U";
        end_snip () );
    ( "fixed_mod_int_min",
      fun id ->
        let pa = mk_window "a" SI int_min32 0 2 and pb = mk_window "b" SI (z (-1)) 1 2 in
        begin_snip id "fixed_mod_int_min" [ pa; pb ];
        decl_obs "r" SI "0";
        decl_obs "q" SI "0";
        ub "(b == 0 || (a == (-2147483647 - 1) && b == -1))" "r = a % b;";
        ub "(b == 0 || (a == (-2147483647 - 1) && b == -1))" "q = a / b;";
        reach ();
        end_snip () );
    ( "fixed_shift_sign_bit",
      fun id ->
        let pa = mk_window "a" SI (z 1) 1 2 and pb = mk_window "b" SI (z 31) 2 1 in
        begin_snip id "fixed_shift_sign_bit" [ pa; pb ];
        decl_obs "r" SI "0";
        ub "(b < 0 || b >= 32 || a < 0 || a > (2147483647 >> b))" "r = a << b;";
        reach ();
        end_snip () );
  ]

let n_random_snippets = 4 * random_cases

let snippet_prelude =
  [
    "/* Generated by diff_probe.ml (stage gen). Dual build: -DSNIP_CONCRETE gives the";
    "   concrete driver; without it this is the text analyzed by Eva. */";
    "#ifdef SNIP_CONCRETE";
    "#include <stdio.h>";
    "#include <string.h>";
    "static int g_stop;";
    "static long long g_stop_line;";
    "static long g_fuel;";
    "static unsigned long long g_ob[16];";
    "static int ovf_add(long long a, long long b) { long long r; return __builtin_add_overflow(a, b, &r); }";
    "static int ovf_sub(long long a, long long b) { long long r; return __builtin_sub_overflow(a, b, &r); }";
    "static int ovf_mul(long long a, long long b) { long long r; return __builtin_mul_overflow(a, b, &r); }";
    "static unsigned long long fbits(double d) { unsigned long long u; if (d != d) return 0x7ff8000000000000ULL; memcpy(&u, &d, sizeof u); return u; }";
    "#define UB(line, cond) do { if (cond) { g_stop = 1; g_stop_line = (line); return; } } while (0)";
    "#define CHK(line, cond) do { if (!(cond)) { g_stop = 2; g_stop_line = (line); return; } } while (0)";
    "#define FUEL() do { if (++g_fuel > 20000) { g_stop = 3; return; } } while (0)";
    "#define OBS_I(slot, v) g_ob[slot] = (unsigned long long)(v)";
    "#define OBS_F(slot, v) g_ob[slot] = fbits((double)(v))";
    "#define SH_DECL(n, sz) unsigned char n[sz] = {0}";
    "#define SH_SET(n, i) n[i] = 1";
    "#else";
    "#include \"__fc_builtin.h\"";
    "#define UB(line, cond)";
    "#define CHK(line, cond)";
    "#define FUEL()";
    "#define OBS_I(slot, v)";
    "#define OBS_F(slot, v)";
    "#define SH_DECL(n, sz)";
    "#define SH_SET(n, i)";
    "#endif";
    "static int g_reach[16];";
    "#define REACH(j) g_reach[j] = 1";
    "struct sp { short f_a; int f_b; unsigned char f_c; long long f_d; };";
  ]

(* Generates the whole snippet file; deterministic for a fixed seed, so the
   run stage calls it again to recover the metadata. *)
let generate_snippets () : string * snip list =
  Buffer.clear gbuf;
  gline := 1;
  snips := [];
  rng_reset 3;
  List.iter emit snippet_prelude;
  for id = 1 to n_random_snippets do
    match id mod 8 with
    | 0 | 1 -> gen_guard id
    | 2 -> gen_float id
    | 3 | 4 -> gen_loop id
    | 5 -> if rng_int 3 = 0 then gen_nested id else gen_arith id
    | 6 -> gen_arith id
    | _ -> gen_mem id
  done;
  List.iteri (fun k (_, f) -> f (n_random_snippets + 1 + k)) fixed_snippets;
  let all = List.rev !snips in
  (* Eva entry points *)
  emit "#ifndef SNIP_CONCRETE";
  List.iter
    (fun s ->
      emit (p "void snip_main_%d(void)" s.sn_id);
      emit "{";
      List.iteri
        (fun k q ->
          let lo, hi =
            if cty_is_float q.p_ty then
              (f_lit (List.fold_left min infinity q.p_fcands), f_lit (List.fold_left max neg_infinity q.p_fcands))
            else (Z.to_string q.p_lo, Z.to_string q.p_hi)
          in
          List.iter emit (harness_decl k q.p_ty lo hi q.p_special))
        s.sn_params;
      emit (p "  snip_%d(%s);" s.sn_id (String.concat ", " (List.mapi (fun k _ -> p "p%d" k) s.sn_params)));
      emit "}")
    all;
  emit "void snip_all(void)";
  emit "{";
  List.iter
    (fun s ->
      emit (p "  if (Frama_C_interval(0, 1)) { snip_main_%d(); }" s.sn_id);
      emit "  /*@ slevel merge; */")
    all;
  emit "  return;";
  emit "}";
  emit "#else";
  emit "static volatile double g_vz = 0.0;";
  emit "static void reset(void) { g_stop = 0; g_stop_line = 0; g_fuel = 0; memset(g_reach, 0, sizeof g_reach); memset(g_ob, 0, sizeof g_ob); }";
  emit "static void report(int nobs, int nreach)";
  emit "{";
  emit "    int j;";
  emit "    printf(\" | %d %lld | \", g_stop, g_stop_line);";
  emit "    for (j = 0; j < nreach; j++) putchar(g_reach[j] ? '1' : '0');";
  emit "    if (nreach == 0) putchar('-');";
  emit "    printf(\" |\");";
  emit "    if (g_stop == 0) for (j = 0; j < nobs; j++) printf(\" %016llx\", g_ob[j]);";
  emit "    putchar('\\n');";
  emit "}";
  List.iter
    (fun s ->
      emit (p "static void drive_%d(void)" s.sn_id);
      emit "{";
      List.iteri
        (fun k q ->
          if cty_is_float q.p_ty then begin
            let n = List.length q.p_fcands + if q.p_special then 5 else 0 in
            emit (p "    double c%d[%d] = { %s };" k n (String.concat ", " (List.map f_lit q.p_fcands)));
            emit (p "    unsigned n%d = %d;" k n)
          end
          else begin
            let n = List.length q.p_cands in
            let lit v = if q.p_ty = UL then Z.to_string v ^ "ULL" else if Z.equal v ll_min then "(-9223372036854775807LL - 1)" else Z.to_string v ^ "LL" in
            emit
              (p "    static const %s c%d[%d] = { %s };" (if q.p_ty = UL then "unsigned long long" else "long long") k n
                 (String.concat ", " (List.map lit q.p_cands)));
            emit (p "    unsigned n%d = %d;" k n)
          end;
          emit (p "    unsigned i%d;" k))
        s.sn_params;
      List.iteri
        (fun k q ->
          if cty_is_float q.p_ty && q.p_special then begin
            let b = List.length q.p_fcands in
            emit (p "    c%d[%d] = g_vz; c%d[%d] = -g_vz; c%d[%d] = 1.0 / g_vz; c%d[%d] = -1.0 / g_vz; c%d[%d] = g_vz / g_vz;" k b k (b + 1) k (b + 2) k (b + 3) k (b + 4))
          end)
        s.sn_params;
      List.iteri (fun k _ -> emit (p "    for (i%d = 0; i%d < n%d; i%d++)" k k k k)) s.sn_params;
      emit "    {";
      emit "        reset();";
      emit (p "        printf(\"S %d\");" s.sn_id);
      List.iteri
        (fun k q ->
          if cty_is_float q.p_ty then emit (p "        printf(\" 0x%%016llx\", fbits(c%d[i%d]));" k k)
          else if q.p_ty = UL then emit (p "        printf(\" %%llu\", c%d[i%d]);" k k)
          else emit (p "        printf(\" %%lld\", c%d[i%d]);" k k))
        s.sn_params;
      emit (p "        snip_%d(%s);" s.sn_id (String.concat ", " (List.mapi (fun k q -> p "(%s)c%d[i%d]" (cty_name q.p_ty) k k) s.sn_params)));
      emit (p "        report(%d, %d);" (List.length s.sn_obs) s.sn_nreach);
      emit "    }";
      emit "}")
    all;
  emit "int main(void)";
  emit "{";
  List.iter (fun s -> emit (p "    drive_%d();" s.sn_id)) all;
  emit "    return 0;";
  emit "}";
  emit "#endif";
  (Buffer.contents gbuf, all)

(* ------------------------------------------------------------------------ *)
(* Neutral abstract values                                                  *)
(* ------------------------------------------------------------------------ *)

type nval =
  | NBot
  | NTop
  | NInt of { set : Z.t list option; lo : Z.t option; hi : Z.t option; rem : Z.t; modu : Z.t }
  | NFlt of { has : bool; flo : float; fhi : float; nan : bool }

let pp_oz = function None -> "--" | Some x -> Z.to_string x

let pp_nval = function
  | NBot -> "BOTTOM"
  | NTop -> "TOP"
  | NInt { set = Some l; _ } -> "{" ^ String.concat ";" (List.map Z.to_string l) ^ "}"
  | NInt { lo; hi; rem; modu; _ } ->
      if Z.equal modu Z.one then p "[%s..%s]" (pp_oz lo) (pp_oz hi) else p "[%s..%s],%s%%%s" (pp_oz lo) (pp_oz hi) (Z.to_string rem) (Z.to_string modu)
  | NFlt { has; flo; fhi; nan } -> (if has then p "[%h..%h]" flo fhi else "") ^ if nan then (if has then "+NaN" else "NaN") else ""

(* Total order on non-NaN floats that puts -0.0 below +0.0. *)
let cmp_f (a : float) (b : float) : int =
  if a < b then -1 else if a > b then 1 else compare (Int64.compare (Int64.bits_of_float a) 0L >= 0) (Int64.compare (Int64.bits_of_float b) 0L >= 0)

let mem_int (v : Z.t) = function
  | NBot -> false
  | NTop -> true
  | NInt { set = Some l; _ } -> List.exists (Z.equal v) l
  | NInt { lo; hi; rem; modu; _ } ->
      (match lo with None -> true | Some l -> Z.leq l v)
      && (match hi with None -> true | Some h -> Z.leq v h)
      && (Z.leq modu Z.one || Z.equal (Z.erem (Z.sub v rem) modu) Z.zero)
  | NFlt _ -> false

let mem_flt (f : float) = function
  | NBot -> false
  | NTop -> true
  | NFlt { has; flo; fhi; nan } -> if Float.is_nan f then nan else has && cmp_f flo f <= 0 && cmp_f f fhi <= 0
  | NInt _ -> false

let nint_enum = function
  | NInt { set = Some l; _ } -> Some l
  | NInt { lo = Some l; hi = Some h; rem; modu; _ } ->
      let m = if Z.leq modu Z.one then Z.one else modu in
      if Z.gt (Z.div (Z.sub h l) m) (z 64) then None
      else begin
        let first = Z.add l (Z.erem (Z.sub rem l) m) in
        let rec go v acc = if Z.gt v h then List.rev acc else go (Z.add v m) (v :: acc) in
        Some (go first [])
      end
  | _ -> None

let nval_incl (a : nval) (b : nval) : bool =
  match (a, b) with
  | NBot, _ -> true
  | _, NTop -> true
  | NTop, _ -> false
  | _, NBot -> false
  | NInt _, NInt _ -> (
      match nint_enum a with
      | Some l -> List.for_all (fun v -> mem_int v b) l
      | None -> (
          match (a, b) with
          | NInt { lo = la; hi = ha; rem = ra; modu = ma; _ }, NInt { set = None; lo = lb; hi = hb; rem = rb; modu = mb } ->
              let le_lo = match (lb, la) with None, _ -> true | Some _, None -> false | Some x, Some y -> Z.leq x y in
              let le_hi = match (ha, hb) with _, None -> true | None, Some _ -> false | Some x, Some y -> Z.leq x y in
              let ma = if Z.leq ma Z.one then Z.one else ma and mb = if Z.leq mb Z.one then Z.one else mb in
              le_lo && le_hi && Z.equal (Z.erem ma mb) Z.zero && Z.equal (Z.erem (Z.sub ra rb) mb) Z.zero
          | _ -> false))
  | NFlt x, NFlt y -> ((not x.nan) || y.nan) && ((not x.has) || (y.has && cmp_f y.flo x.flo <= 0 && cmp_f x.fhi y.fhi <= 0))
  | _ -> false

(* Does the value give no information for a variable of kind [kind]? *)
let nval_is_type_top (ty : cty) (v : nval) : bool =
  match v with
  | NTop -> true
  | NInt { set = None; lo; hi; modu; _ } ->
      Z.leq modu Z.one
      && (match lo with None -> true | Some l -> Z.leq l (cty_min ty))
      && (match hi with None -> true | Some h -> Z.geq h (cty_max ty))
  | NFlt { has; flo; fhi; nan } -> has && nan && flo = neg_infinity && fhi = infinity
  | _ -> false

(* Eva values in neutral form (exact conversions). *)
let nval_of_eva (isfloat : bool) (v : Cv.V.t) : nval =
  if Cv.V.is_bottom v then NBot
  else
    match Cv.V.project_ival v with
    | exception _ -> NTop
    | iv ->
        if Ival.is_bottom iv then NBot
        else if isfloat then begin
          if Ival.is_zero iv then NFlt { has = true; flo = 0.0; fhi = 0.0; nan = false }
          else if Ival.is_float iv then
            match Ival.min_and_max_float iv with
            | Some (lo, hi), nan -> NFlt { has = true; flo = Fval.F.to_float lo; fhi = Fval.F.to_float hi; nan }
            | None, nan -> NFlt { has = false; flo = 0.0; fhi = 0.0; nan }
            | exception _ -> NTop
          else NTop
        end
        else if not (Ival.is_int iv) then NTop
        else
          match Ival.project_small_set iv with
          | Some l -> NInt { set = Some (List.sort Z.compare l); lo = None; hi = None; rem = Z.zero; modu = Z.one }
          | None -> (
              match Ival.min_max_r_mod iv with
              | lo, hi, r, m -> NInt { set = None; lo; hi; rem = r; modu = m }
              | exception _ -> NTop)

(* Engine_core values, decoded here from the extracted data types. *)
let nval_of_ecval (cv : E.cval) : nval =
  match cv with
  | E.CVTop _ -> NTop
  | E.CVMap [] -> NBot
  | E.CVMap [ (b, iv) ] when Z.equal b Z.zero -> (
      let of_fval = function
        | E.FNaN -> NFlt { has = false; flo = 0.0; fhi = 0.0; nan = true }
        | E.FItv (lo, hi, nan) -> NFlt { has = true; flo = lo; fhi = hi; nan }
      in
      match iv with
      | E.ISet l -> if l = [] then NBot else NInt { set = Some (List.sort Z.compare l); lo = None; hi = None; rem = Z.zero; modu = Z.one }
      | E.ITop itv -> NInt { set = None; lo = itv.E.min; hi = itv.E.max; rem = itv.E.rem; modu = itv.E.modu }
      | E.IFloat32 f | E.IFloat64 f -> of_fval f)
  | E.CVMap _ -> NTop

(* ------------------------------------------------------------------------ *)
(* Concrete records                                                         *)
(* ------------------------------------------------------------------------ *)

(* Self-test of the checkers (never set by run_diff.sh): DIFF_MUTATE=value
   flips bit 20 of every concrete observation, DIFF_MUTATE=reach marks every
   reach marker as executed.  Both must turn the report to "failed". *)
let mutate = Sys.getenv_opt "DIFF_MUTATE"

let z_of_hex16 (s : string) : Z.t =
  let v = Z.of_string_base 16 s in
  if mutate = Some "value" then Z.logxor v (two_pow 20) else v

let signed64 (v : Z.t) : Z.t = if Z.geq v (two_pow 63) then Z.sub v (two_pow 64) else v

(* Concrete value of an observation printed as a 64-bit pattern. *)
type cval = CI of Z.t | CF of float

let conc_of_bits (ty : cty) (bits : Z.t) : cval =
  if cty_is_float ty then CF (Int64.float_of_bits (Z.to_int64 (signed64 bits)))
  else if cty_signed ty then CI (signed64 bits)
  else CI bits

let pp_conc = function CI v -> Z.to_string v | CF f -> p "%h" f
let mem_conc (c : cval) (v : nval) = match c with CI x -> mem_int x v | CF f -> mem_flt f v

let kind_cty = function
  | "int" -> SI
  | "uint" -> UI
  | "long" -> SL
  | "ulong" -> UL
  | "float" -> F32
  | "double" -> F64
  | k -> failwith ("unknown OBS kind " ^ k)

type orec = { or_inputs : string; or_obs : (string * Z.t) list }

let load_oracle_truth (path : string) : (int, orec list) Hashtbl.t * int =
  let tbl = Hashtbl.create 128 in
  let n = ref 0 in
  List.iter
    (fun line ->
      if has_prefix "R " line then begin
        incr n;
        match String.index_opt line '|' with
        | None -> failwith ("bad R line: " ^ line)
        | Some i ->
            let left = split_ws (String.sub line 0 i) and right = split_ws (String.sub line (i + 1) (String.length line - i - 1)) in
            let id = int_of_string (List.nth left 1) in
            let inputs = String.concat " " (List.tl (List.tl left)) in
            let obs =
              List.map
                (fun tok ->
                  let k = String.index tok '=' in
                  (String.sub tok 0 k, z_of_hex16 (String.sub tok (k + 1) (String.length tok - k - 1))))
                right
            in
            let prev = try Hashtbl.find tbl id with Not_found -> [] in
            Hashtbl.replace tbl id ({ or_inputs = inputs; or_obs = obs } :: prev)
      end)
    (read_lines path);
  (tbl, !n)

type srec = { sr_inputs : string; sr_stop : int; sr_line : int; sr_reach : string; sr_obs : Z.t list }

let load_snippet_truth (path : string) : (int, srec list) Hashtbl.t * int =
  let tbl = Hashtbl.create 1024 in
  let n = ref 0 in
  List.iter
    (fun line ->
      if has_prefix "S " line then begin
        incr n;
        match String.split_on_char '|' line with
        | [ a; b; c; d ] ->
            let left = split_ws a in
            let id = int_of_string (List.nth left 1) in
            let inputs = String.concat " " (List.tl (List.tl left)) in
            let stop, sline = match split_ws b with [ s; l ] -> (int_of_string s, int_of_string l) | _ -> failwith "bad S line" in
            let obs = List.map z_of_hex16 (split_ws d) in
            let prev = try Hashtbl.find tbl id with Not_found -> [] in
            Hashtbl.replace tbl id ({ sr_inputs = inputs; sr_stop = stop; sr_line = sline; sr_reach = (if mutate = Some "reach" then String.map (fun ch -> if ch = '0' then '1' else ch) (String.trim c) else String.trim c); sr_obs = obs } :: prev)
        | _ -> failwith ("bad S line: " ^ line)
      end)
    (read_lines path);
  (tbl, !n)

(* ------------------------------------------------------------------------ *)
(* Failure bookkeeping                                                      *)
(* ------------------------------------------------------------------------ *)

type failure = {
  f_track : string; (* engine_core | framac *)
  f_part : string; (* A | B | C *)
  f_kind : string; (* soundness | crash | wf | value | reach | missed_alarm | assert_true ... *)
  f_where : string;
  f_detail : string;
}

let failures : failure list ref = ref []
let add_failure f_track f_part f_kind f_where f_detail = failures := { f_track; f_part; f_kind; f_where; f_detail = truncate 600 f_detail } :: !failures

(* Frama-C events explained by a catalogued entry: count and first sample. *)
let attributions : (string * (int * string)) list ref = ref []

let attribute (id : string) (where : string) : unit =
  match List.assoc_opt id !attributions with
  | Some (n, w) -> attributions := (id, (n + 1, w)) :: List.remove_assoc id !attributions
  | None -> attributions := (id, (1, where)) :: !attributions

let attributed (id : string) : int = match List.assoc_opt id !attributions with Some (n, _) -> n | None -> 0

let json_failure f =
  J.obj [ ("track", J.str f.f_track); ("part", J.str f.f_part); ("kind", J.str f.f_kind); ("where", J.str f.f_where); ("detail", J.str f.f_detail) ]

(* ------------------------------------------------------------------------ *)
(* Part A: Alarmset                                                         *)
(* ------------------------------------------------------------------------ *)

type st3 = T3 | F3 | U3

let st3_name = function T3 -> "True" | F3 -> "False" | U3 -> "Unknown"
let st3_of_fc = function AS.True -> T3 | AS.False -> F3 | AS.Unknown -> U3
let st3_to_fc = function T3 -> AS.True | F3 -> AS.False | U3 -> AS.Unknown
let st3_of_en = function E.STTrue -> T3 | E.STFalse -> F3 | E.STUnknown -> U3
let st3_to_en = function T3 -> E.STTrue | F3 -> E.STFalse | U3 -> E.STUnknown
let st3_join a b = if a = b then a else U3
let st3_meet a b = match (a, b) with U3, y -> Some y | x, U3 -> Some x | x, y -> if x = y then Some x else None

(* [a] is at least as weak as [b]: every interpretation satisfying [b] satisfies [a]. *)
let st3_weaker a b = a = b || a = U3

type term =
  | TNone
  | TAll
  | TSingle of st3 * int
  | TSet of int * st3 * term
  | TUnion of term * term
  | TInter of term * term
  | TCombine of term * term

let rec pp_term = function
  | TNone -> "none"
  | TAll -> "all"
  | TSingle (s, a) -> p "(singleton ~status:%s a%d)" (st3_name s) a
  | TSet (a, s, t) -> p "(set a%d %s %s)" a (st3_name s) (pp_term t)
  | TUnion (a, b) -> p "(union %s %s)" (pp_term a) (pp_term b)
  | TInter (a, b) -> p "(inter %s %s)" (pp_term a) (pp_term b)
  | TCombine (a, b) -> p "(combine %s %s)" (pp_term a) (pp_term b)

let n_alarms = 6

(* Real Alarms.t values over small Cil expressions; index i of the universe
   is alarm [fc_alarms.(i)] and verified key [en_keys.(i)]; index
   [n_alarms] is a fresh alarm bound in no map. *)
let fc_alarms : K.Alarms.t array Lazy.t =
  lazy
    (let loc = K.Fileloc.generated "diff_probe" in
     let e0 = K.Cil.zero ~loc and e1 = K.Cil.integer ~loc 1 and e7 = K.Cil.integer ~loc 7 in
     let sum = K.Cil.new_exp ~loc (BinOp (PlusA, e1, e7, K.Cil_const.intType)) in
     [|
       K.Alarms.Division_by_zero e0;
       K.Alarms.Division_by_zero e1;
       K.Alarms.Overflow (K.Alarms.Signed, sum, Z.of_int 2147483647, K.Alarms.Upper_bound);
       K.Alarms.Invalid_shift (e7, Some 32);
       K.Alarms.Is_nan_or_infinite (e1, FDouble);
       K.Alarms.Pointer_comparison (None, e7);
       K.Alarms.Division_by_zero e7;
     |])

let en_keys : Z.t array =
  [|
    E.api_alarm_key E.AKDivisionByZero (z 3);
    E.api_alarm_key E.AKDivisionByZero (z 5);
    E.api_alarm_key E.AKSignedOverflow (z 3);
    E.api_alarm_key E.AKShift (z 2);
    E.api_alarm_key E.AKIsNanOrInfinite (z 9);
    E.api_alarm_key E.AKPointerComparison (z 4);
    E.api_alarm_key E.AKDivisionByZero (z 77);
  |]

(* Reference: the status of every alarm of the universe and of the fresh one. *)
type rset = RInc | RSet of st3 array

let rec ref_eval (t : term) : rset =
  let bin f a b =
    match (ref_eval a, ref_eval b) with
    | RSet x, RSet y -> f x y
    | _ -> RInc
  in
  match t with
  | TNone -> RSet (Array.make (n_alarms + 1) T3)
  | TAll -> RSet (Array.make (n_alarms + 1) U3)
  | TSingle (s, a) ->
      let r = Array.make (n_alarms + 1) T3 in
      r.(a) <- s;
      RSet r
  | TSet (a, s, t) -> (
      match ref_eval t with
      | RSet x ->
          let r = Array.copy x in
          r.(a) <- s;
          RSet r
      | RInc -> RInc)
  | TUnion (a, b) -> bin (fun x y -> RSet (Array.mapi (fun i s -> st3_join s y.(i)) x)) a b
  | TInter (a, b) | TCombine (a, b) ->
      bin
        (fun x y ->
          let ok = ref true in
          let r = Array.mapi (fun i s -> match st3_meet s y.(i) with Some m -> m | None -> ok := false; U3) x in
          if !ok then RSet r else RInc)
        a b

exception Inconsistent_term

let rec fc_eval (t : term) : AS.t =
  match t with
  | TNone -> AS.none
  | TAll -> AS.all
  | TSingle (s, a) -> AS.singleton ~status:(st3_to_fc s) (Lazy.force fc_alarms).(a)
  | TSet (a, s, t) -> AS.set (Lazy.force fc_alarms).(a) (st3_to_fc s) (fc_eval t)
  | TUnion (a, b) -> AS.union (fc_eval a) (fc_eval b)
  | TInter (a, b) -> ( match AS.inter (fc_eval a) (fc_eval b) with `Value v -> v | `Inconsistent -> raise Inconsistent_term)
  | TCombine (a, b) -> AS.combine (fc_eval a) (fc_eval b)

let rec en_eval (t : term) : E.alarmset =
  match t with
  | TNone -> E.api_as_none
  | TAll -> E.api_as_all
  | TSingle (s, a) -> E.api_as_singleton (st3_to_en s) en_keys.(a)
  | TSet (a, s, t) -> E.api_as_set en_keys.(a) (st3_to_en s) (en_eval t)
  | TUnion (a, b) -> E.api_as_union (en_eval a) (en_eval b)
  | TInter (a, b) -> ( match E.api_as_inter (en_eval a) (en_eval b) with Some v -> v | None -> raise Inconsistent_term)
  | TCombine (a, b) -> E.api_as_combine (en_eval a) (en_eval b)

let fc_vec (s : AS.t) : st3 array = Array.init (n_alarms + 1) (fun i -> st3_of_fc (AS.find (Lazy.force fc_alarms).(i) s))
let en_vec (s : E.alarmset) : st3 array = Array.init (n_alarms + 1) (fun i -> st3_of_en (E.api_as_find en_keys.(i) s))
let pp_vec v = String.concat "" (Array.to_list (Array.map (function T3 -> "T" | F3 -> "F" | U3 -> "U") v))
let pp_fc_as (s : AS.t) = String.concat " " (split_ws (String.map (fun c -> if c = '\n' then ' ' else c) (Format.asprintf "%a" AS.pretty s)))

let pp_en_as (s : E.alarmset) =
  let items l = String.concat "; " (List.map (fun (k, st) -> p "%s->%s" (Z.to_string k) (st3_name (st3_of_en st))) l) in
  match s with E.ASJust l -> p "Just {%s}" (items l) | E.ASAllBut l -> p "AllBut {%s}" (items l)

(* Canonical form of the verified side, checked on the extracted data. *)
let en_wf (s : E.alarmset) : bool =
  let l, d = match s with E.ASJust l -> (l, E.STTrue) | E.ASAllBut l -> (l, E.STUnknown) in
  let rec sorted = function (a, _) :: ((b, _) :: _ as r) -> Z.lt a b && sorted r | _ -> true in
  sorted l && List.for_all (fun (_, st) -> st <> d) l

(* An explicit binding equal to the default of the map (Frama-C side). *)
let fc_noncanonical (s : AS.t) : bool =
  match s with
  | AS.Just _ -> AS.exists (fun _ st -> st = AS.True) ~default:(fun _ -> false) s
  | AS.AllBut _ -> AS.exists (fun _ st -> st = AS.Unknown) ~default:(fun _ -> false) s

let fc_is_just (s : AS.t) = match s with AS.Just _ -> true | AS.AllBut _ -> false

type a_stats = {
  mutable a_cases : int;
  mutable a_inconsistent : int;
  mutable a_en_wf : int;
  mutable a_en_sound : int;
  mutable a_en_crash : int;
  mutable a_en_law : int;
  mutable a_fc_sound : int;
  mutable a_fc_crash : int;
  mutable a_fc_noncanonical : int;
  mutable a_fc_is_empty_false : int;
  mutable a_fc_equal_false : int;
  mutable a_fc_law : int;
  mutable a_eq : int;
  mutable a_en_tighter : int;
  mutable a_fc_tighter : int;
  mutable a_incomparable : int;
  mutable a_combine_vs_inter_fc : int;
  mutable a_combine_vs_inter_en : int;
  mutable a_fc_fatal_combine : int;
}

let a_stats =
  {
    a_cases = 0; a_inconsistent = 0; a_en_wf = 0; a_en_sound = 0; a_en_crash = 0; a_en_law = 0; a_fc_sound = 0; a_fc_crash = 0;
    a_fc_noncanonical = 0; a_fc_is_empty_false = 0; a_fc_equal_false = 0; a_fc_law = 0; a_eq = 0; a_en_tighter = 0; a_fc_tighter = 0;
    a_incomparable = 0; a_combine_vs_inter_fc = 0; a_combine_vs_inter_en = 0; a_fc_fatal_combine = 0;
  }

let a_combine_conflict_fc = ref 0
let a_combine_conflict_en = ref 0
let a_combine_conflict_fc_sample = ref ""
let a_combine_conflict_en_sample = ref ""

let rec term_has_tf_combine (t : term) : bool =
  (* a combine whose operands bind one alarm to True and False: Frama-C's documented precondition *)
  match t with
  | TNone | TAll | TSingle _ -> false
  | TSet (_, _, t) -> term_has_tf_combine t
  | TUnion (a, b) | TInter (a, b) -> term_has_tf_combine a || term_has_tf_combine b
  | TCombine (a, b) -> (
      term_has_tf_combine a || term_has_tf_combine b
      ||
      match (ref_eval a, ref_eval b) with
      | RSet x, RSet y -> Array.exists (fun i -> st3_meet x.(i) y.(i) = None) (Array.init (n_alarms + 1) (fun i -> i))
      | _ -> true)

(* Soundness of a result vector against the reference: for union the result
   must be at least as weak as the join; for the other operations at least
   as weak as the exact status. *)
let vec_sound (r : st3 array) (reference : st3 array) = Array.for_all (fun b -> b) (Array.mapi (fun i s -> st3_weaker s reference.(i)) r)

let alarm_case (t : term) : unit =
  a_stats.a_cases <- a_stats.a_cases + 1;
  let where = pp_term t in
  let reference = ref_eval t in
  let en = try Ok (Some (en_eval t)) with Inconsistent_term -> Ok None | exn -> Error (clean_exn exn) in
  let fc = try Ok (Some (fc_eval t)) with Inconsistent_term -> Ok None | exn -> Error (clean_exn exn) in
  (match reference with RInc -> a_stats.a_inconsistent <- a_stats.a_inconsistent + 1 | RSet _ -> ());
  (* verified side *)
  (match en with
  | Error msg ->
      a_stats.a_en_crash <- a_stats.a_en_crash + 1;
      add_failure "engine_core" "A" "crash" where msg
  | Ok None -> (
      match reference with
      | RInc -> ()
      | RSet _ ->
          a_stats.a_en_sound <- a_stats.a_en_sound + 1;
          add_failure "engine_core" "A" "soundness" where "inter is None on consistent maps")
  | Ok (Some s) -> (
      if not (en_wf s) then begin
        a_stats.a_en_wf <- a_stats.a_en_wf + 1;
        add_failure "engine_core" "A" "wf" where (pp_en_as s)
      end;
      let v = en_vec s in
      (match reference with
      | RSet r ->
          if not (vec_sound v r) then begin
            a_stats.a_en_sound <- a_stats.a_en_sound + 1;
            add_failure "engine_core" "A" "soundness" where (p "result %s reference %s" (pp_vec v) (pp_vec r))
          end
      | RInc -> ());
      (* laws of the verified side: is_empty <-> all True *)
      let all_true = Array.for_all (fun x -> x = T3) v in
      if E.api_as_is_empty s <> all_true then begin
        a_stats.a_en_law <- a_stats.a_en_law + 1;
        add_failure "engine_core" "A" "law" where "is_empty inconsistent with find"
      end));
  (* Frama-C side *)
  (match fc with
  | Error msg ->
      a_stats.a_fc_crash <- a_stats.a_fc_crash + 1;
      if term_has_tf_combine t && contains_sub msg "AbortFatal" then begin
        a_stats.a_fc_fatal_combine <- a_stats.a_fc_fatal_combine + 1;
        attribute "precond_alarmset_combine_inconsistent" where
      end
      else add_failure "framac" "A" "crash" where msg
  | Ok None -> (
      match reference with
      | RInc -> ()
      | RSet _ ->
          a_stats.a_fc_sound <- a_stats.a_fc_sound + 1;
          add_failure "framac" "A" "soundness" where "inter is Inconsistent on consistent maps")
  | Ok (Some s) -> (
      let v = fc_vec s in
      (match reference with
      | RSet r ->
          if not (vec_sound v r) then begin
            a_stats.a_fc_sound <- a_stats.a_fc_sound + 1;
            add_failure "framac" "A" "soundness" where (p "result %s reference %s" (pp_vec v) (pp_vec r))
          end
      | RInc -> ());
      if fc_noncanonical s then a_stats.a_fc_noncanonical <- a_stats.a_fc_noncanonical + 1;
      let all_true = Array.for_all (fun x -> x = T3) v in
      if fc_is_just s && all_true && not (AS.is_empty s) then begin
        a_stats.a_fc_is_empty_false <- a_stats.a_fc_is_empty_false + 1;
        if fc_noncanonical s then attribute "bug_alarmset_combine_noncanonical" where
        else add_failure "framac" "A" "is_empty" where (pp_fc_as s)
      end;
      if fc_is_just s && all_true && not (AS.equal s AS.none) then a_stats.a_fc_equal_false <- a_stats.a_fc_equal_false + 1));
  (* combine applied to maps whose meet does not exist: both sides answer *)
  (match (t, reference) with
  | TCombine _, RInc ->
      (match fc with
      | Ok (Some s) ->
          incr a_combine_conflict_fc;
          if !a_combine_conflict_fc_sample = "" then a_combine_conflict_fc_sample := p "%s = %s" where (pp_fc_as s)
      | _ -> ());
      (match en with
      | Ok (Some s) ->
          incr a_combine_conflict_en;
          if !a_combine_conflict_en_sample = "" then a_combine_conflict_en_sample := p "%s = %s" where (pp_en_as s)
      | _ -> ())
  | _ -> ());
  (* relative precision *)
  match (en, fc) with
  | Ok (Some a), Ok (Some b) ->
      let va = en_vec a and vb = fc_vec b in
      let a_le_b = vec_sound vb va and b_le_a = vec_sound va vb in
      if a_le_b && b_le_a then a_stats.a_eq <- a_stats.a_eq + 1
      else if a_le_b then a_stats.a_en_tighter <- a_stats.a_en_tighter + 1
      else if b_le_a then a_stats.a_fc_tighter <- a_stats.a_fc_tighter + 1
      else a_stats.a_incomparable <- a_stats.a_incomparable + 1
  | _ -> ()

(* Lattice laws on a pair / triple of terms (both sides). *)
let alarm_laws (x : term) (y : term) (w : term) : unit =
  let en_ok f = try f () with _ -> true and fc_ok f = try f () with _ -> true in
  let law_en name b = if not b then begin a_stats.a_en_law <- a_stats.a_en_law + 1; add_failure "engine_core" "A" "law" name (p "%s ; %s ; %s" (pp_term x) (pp_term y) (pp_term w)) end in
  let law_fc name b = if not b then begin a_stats.a_fc_law <- a_stats.a_fc_law + 1; add_failure "framac" "A" "law" name (p "%s ; %s ; %s" (pp_term x) (pp_term y) (pp_term w)) end in
  let ex = try Some (en_eval x) with _ -> None and ey = try Some (en_eval y) with _ -> None and ew = try Some (en_eval w) with _ -> None in
  (match (ex, ey, ew) with
  | Some a, Some b, Some c ->
      law_en "union_comm" (en_ok (fun () -> E.api_as_union a b = E.api_as_union b a));
      law_en "union_idem" (en_ok (fun () -> E.api_as_union a a = a));
      law_en "union_assoc" (en_ok (fun () -> E.api_as_union a (E.api_as_union b c) = E.api_as_union (E.api_as_union a b) c));
      law_en "union_upper" (en_ok (fun () -> E.api_as_is_included a (E.api_as_union a b) && E.api_as_is_included b (E.api_as_union a b)));
      law_en "inter_comm" (en_ok (fun () -> E.api_as_inter a b = E.api_as_inter b a));
      law_en "inter_lower" (en_ok (fun () -> match E.api_as_inter a b with Some i -> E.api_as_is_included i a && E.api_as_is_included i b | None -> true));
      law_en "set_true_canonical"
        (en_ok (fun () -> E.api_as_set en_keys.(0) E.STTrue (E.api_as_set en_keys.(0) E.STFalse a) = E.api_as_set en_keys.(0) E.STTrue a));
      if (try E.api_as_combine a b <> (match E.api_as_inter a b with Some i -> i | None -> E.api_as_combine a b) with _ -> false) then
        a_stats.a_combine_vs_inter_en <- a_stats.a_combine_vs_inter_en + 1
  | _ -> ());
  let fx = try Some (fc_eval x) with _ -> None and fy = try Some (fc_eval y) with _ -> None and fw = try Some (fc_eval w) with _ -> None in
  match (fx, fy, fw) with
  | Some a, Some b, Some c ->
      (* laws are stated on find vectors: Frama-C's equal is structural *)
      let veq s t = fc_vec s = fc_vec t in
      law_fc "union_comm" (fc_ok (fun () -> veq (AS.union a b) (AS.union b a)));
      law_fc "union_idem" (fc_ok (fun () -> veq (AS.union a a) a));
      law_fc "union_assoc" (fc_ok (fun () -> veq (AS.union a (AS.union b c)) (AS.union (AS.union a b) c)));
      law_fc "inter_comm"
        (fc_ok (fun () ->
             match (AS.inter a b, AS.inter b a) with
             | `Value s, `Value t -> veq s t
             | `Inconsistent, `Inconsistent -> true
             | _ -> false));
      (match (try Some (AS.combine a b) with _ -> None) with
      | Some cmb -> (
          match AS.inter a b with
          | `Value i -> if not (veq cmb i) then a_stats.a_combine_vs_inter_fc <- a_stats.a_combine_vs_inter_fc + 1
          | `Inconsistent -> ())
      | None -> ())
  | _ -> ()

let alarm_pool () : term list =
  let bases = [ TNone; TAll ] in
  let sts = [ T3; F3; U3 ] in
  let one = List.concat_map (fun b -> List.concat_map (fun a -> List.map (fun s -> TSet (a, s, b)) sts) [ 0; 1; 2 ]) bases in
  let two =
    List.concat_map
      (fun b ->
        List.concat_map
          (fun (a1, a2) -> List.concat_map (fun s1 -> List.map (fun s2 -> TSet (a2, s2, TSet (a1, s1, b))) sts) sts)
          [ (0, 1); (0, 2); (1, 2) ])
      bases
  in
  bases @ one @ two

let rec rand_term (d : int) : term =
  if d = 0 then
    match rng_int 4 with
    | 0 -> TNone
    | 1 -> TAll
    | _ -> TSingle (pick [| T3; F3; U3 |], rng_int n_alarms)
  else
    match rng_int 8 with
    | 0 | 1 -> TSet (rng_int n_alarms, pick [| T3; F3; U3 |], rand_term (d - 1))
    | 2 | 3 -> TUnion (rand_term (d - 1), rand_term (d - 1))
    | 4 -> TInter (rand_term (d - 1), rand_term (d - 1))
    | 5 | 6 -> TCombine (rand_term (d - 1), rand_term (d - 1))
    | _ -> rand_term (d - 1)

let run_part_a () : unit =
  rng_reset 1;
  let pool = alarm_pool () in
  List.iter alarm_case pool;
  List.iter (fun s -> List.iter (fun a -> alarm_case (TSingle (s, a))) [ 0; 3; 5 ]) [ T3; F3; U3 ];
  List.iter
    (fun x ->
      List.iter
        (fun y ->
          alarm_case (TUnion (x, y));
          alarm_case (TInter (x, y));
          alarm_case (TCombine (x, y)))
        pool)
    pool;
  let arr = Array.of_list pool in
  for _ = 1 to 20 * random_cases do
    alarm_laws (pick arr) (pick arr) (pick arr)
  done;
  for _ = 1 to 20 * random_cases do
    let t = rand_term (rng_range 1 4) in
    alarm_case t;
    if rng_int 4 = 0 then alarm_laws t (rand_term 2) (rand_term 2)
  done

(* ------------------------------------------------------------------------ *)
(* Eva runs                                                                 *)
(* ------------------------------------------------------------------------ *)

type evacfg = { c_name : string; c_slevel : int; c_domains : string list }

let extra_domains = [ "equality"; "symbolic-locations"; "octagon"; "gauges"; "bitwise" ]

let eva_configs =
  [
    { c_name = "default"; c_slevel = 0; c_domains = [] };
    { c_name = "domains"; c_slevel = 0; c_domains = extra_domains };
    { c_name = "domains_slevel"; c_slevel = 40; c_domains = extra_domains };
  ]

(* The configurations are applied in this order, each one for Part B then
   Part C, and no Eva parameter is ever set back to a value it had before:
   see the catalogue entry bug_stale_status_after_tuning_revert (a property
   status emitted before such a return survives every later analysis). *)

let apply_config (c : evacfg) : unit =
  Eva.Parameters.SLevel.set c.c_slevel;
  Eva.Parameters.Domains.set (K.Datatype.String.Set.of_list ("cvalue" :: c.c_domains))

let run_eva (main : string) : (unit, string) result =
  try
    K.Kernel.MainFunction.set main;
    Eva.Analysis.compute ();
    Ok ()
  with exn -> Error (clean_exn exn)

(* One analysis per configuration covers every program: the entry point
   [all_main] calls each per-program entry point under a nondeterministic
   condition (so that a program whose every path stops does not hide the
   following ones) and merges the states after each call.  When that
   analysis fails, every program is analyzed alone from its own entry point,
   so that the failure is attributed to a program. *)
let eva_group_ok = ref false
let eva_analyses = ref 0

let eva_group (cfg : evacfg) (part : string) (all_main : string) : unit =
  apply_config cfg;
  incr eva_analyses;
  match run_eva all_main with
  | Ok () -> eva_group_ok := true
  | Error msg ->
      eva_group_ok := false;
      prerr_endline (p "[diff] part %s, eva %s: analysis from %s failed (%s); falling back to one analysis per program" part cfg.c_name all_main msg)

let eva_item (_cfg : evacfg) (part : string) (where : string) (main : string) (on_crash : unit -> unit) (reader : unit -> unit) : unit =
  if !eva_group_ok then reader ()
  else begin
    incr eva_analyses;
    match run_eva main with
    | Ok () -> reader ()
    | Error msg ->
        on_crash ();
        add_failure "framac" part "crash" where msg
  end

let stmt_line (s : stmt) : int = K.Fileloc.line (K.Cil_datatype.Stmt.loc s)

type eva_alarm = { al_line : int; al_name : string; al_true : bool }

let eva_alarms (kf : kernel_function) : eva_alarm list =
  let l =
    K.Alarms.fold
      (fun _e kf' stmt ~rank:_ alarm annot acc ->
        if K.Kernel_function.equal kf kf' then begin
          let ip = K.Property.ip_of_code_annot_single kf' stmt annot in
          let is_true = match K.Property_status.get ip with K.Property_status.Best (K.Property_status.True, _) -> true | _ -> false in
          { al_line = stmt_line stmt; al_name = K.Alarms.get_name alarm; al_true = is_true } :: acc
        end
        else acc)
      []
  in
  List.sort compare l

let local_var (fd : fundec) (name : string) : varinfo option =
  List.find_opt (fun vi -> vi.vorig_name = name || vi.vname = name) (fd.slocals @ fd.sformals)

let eva_value_at_return (kf : kernel_function) (vi : varinfo) (isfloat : bool) : nval =
  let ret = K.Kernel_function.find_return kf in
  if not (Eva.Results.is_reachable ret) then NBot
  else nval_of_eva isfloat Eva.Results.(before ret |> eval_var vi |> as_cvalue)

(* ------------------------------------------------------------------------ *)
(* Cil -> mini-AST translation                                              *)
(* ------------------------------------------------------------------------ *)

exception Unsupported of string

let unsupported s = raise (Unsupported s)

type gsub = GContinue of int | GTail of stmt list * stmt

type tenv = {
  mutable t_temps : (int * (Z.t * E.mini_type)) list; (* vid -> temp id *)
  mutable t_vars : (int * (Z.t * E.mini_type * int * bool)) list; (* vid -> var id, type, bits, global *)
  mutable t_next_temp : int;
  mutable t_next_var : int;
  mutable t_consts : Z.t list;
  mutable t_structs : (string * int) list;
  mutable t_gsub : (stmt * gsub) list;
  mutable t_loop_depth : int;
  mutable t_tail_roots : stmt list;
  mutable t_goto_depth : int;
}

let new_tenv () =
  { t_temps = []; t_vars = []; t_next_temp = 1; t_next_var = 1; t_consts = []; t_structs = []; t_gsub = []; t_loop_depth = 0; t_tail_roots = []; t_goto_depth = 0 }

let fresh_temp env =
  let id = env.t_next_temp in
  env.t_next_temp <- id + 1;
  z id

let mty_of_int (bits : int) (signed : bool) : E.mini_type =
  match (bits, signed) with
  | 8, true -> E.MI8
  | 8, false -> E.MU8
  | 16, true -> E.MI16
  | 16, false -> E.MU16
  | 32, true -> E.MI32
  | 32, false -> E.MU32
  | 64, true -> E.MI64
  | 64, false -> E.MU64
  | _ -> unsupported "integer type of unusual size"

let rec sizeof_ok (t : typ) : bool =
  match K.Ast_types.unroll_node t with
  | TInt _ | TFloat _ | TPtr _ | TEnum _ -> true
  | TArray (t', _) -> sizeof_ok t'
  | _ -> false

let rec mty env (t : typ) : E.mini_type =
  match K.Ast_types.unroll_node t with
  | TInt IBool -> unsupported "_Bool"
  | TInt ik -> mty_of_int (8 * K.Cil.bytesSizeOfInt ik) (K.Cil.isSigned ik)
  | TEnum ei -> mty_of_int (8 * K.Cil.bytesSizeOfInt ei.ekind) (K.Cil.isSigned ei.ekind)
  | TFloat FFloat -> E.MF32
  | TFloat FDouble -> E.MF64
  | TFloat _ -> unsupported "long double"
  | TPtr t' -> (
      match K.Ast_types.unroll_node t' with
      | TVoid -> E.MPtr E.MU8
      | TFun _ -> unsupported "function pointer"
      | _ -> E.MPtr (obj_mty env t'))
  | _ -> unsupported "non-scalar type in a scalar position"

(* Type of an object designated by an lvalue or pointed to. *)
and obj_mty env (t : typ) : E.mini_type =
  match K.Ast_types.unroll_node t with
  | TArray (t', Some _) when sizeof_ok t' -> E.MArray (obj_mty env t', z (K.Cil.bytesSizeOf t / max 1 (K.Cil.bytesSizeOf t')))
  | TArray (_, Some _) -> E.MArray (E.MU8, z (K.Cil.bytesSizeOf t))
  | TArray (_, None) -> unsupported "array of unknown size"
  | TComp ci ->
      if not ci.cstruct then unsupported "union";
      let id =
        match List.assoc_opt ci.cname env.t_structs with
        | Some i -> i
        | None ->
            let i = List.length env.t_structs + 1 in
            env.t_structs <- (ci.cname, i) :: env.t_structs;
            i
      in
      E.MStruct (z id)
  | _ -> mty env t

(* Type of the variable node of a memory variable: never a struct (its
   Clight size would be 0 in the empty composite environment). *)
let var_mty env (t : typ) : E.mini_type =
  match K.Ast_types.unroll_node t with
  | TComp _ -> E.MArray (E.MU8, z (K.Cil.bytesSizeOf t))
  | _ -> obj_mty env t

let is_scalar_typ (t : typ) = match K.Ast_types.unroll_node t with TInt _ | TFloat _ | TPtr _ | TEnum _ -> true | _ -> false
let is_temp_var (v : varinfo) = (not v.vglob) && (not v.vaddrof) && is_scalar_typ v.vtype

let temp_of env (v : varinfo) : Z.t * E.mini_type =
  match List.assoc_opt v.vid env.t_temps with
  | Some r -> r
  | None ->
      let r = (fresh_temp env, mty env v.vtype) in
      env.t_temps <- (v.vid, r) :: env.t_temps;
      r

let var_of env (v : varinfo) : Z.t * E.mini_type =
  match List.assoc_opt v.vid env.t_vars with
  | Some (id, t, _, _) -> (id, t)
  | None ->
      let id = z env.t_next_var in
      env.t_next_var <- env.t_next_var + 1;
      let t = var_mty env v.vtype in
      env.t_vars <- (v.vid, (id, t, K.Cil.bitsSizeOf v.vtype, v.vglob)) :: env.t_vars;
      (id, t)

let note_const env (v : Z.t) = env.t_consts <- v :: env.t_consts
let i64 (v : Z.t) = E.MEint (v, E.MI64)
let byte_ptr = E.MPtr E.MU8

let rec tr_exp env (e : exp) : E.mini_expr =
  match e.enode with
  | Const (CInt64 (v, ik, _)) ->
      note_const env v;
      E.MEint (v, mty env (K.Cil.typeOf e) |> fun t -> ignore ik; t)
  | Const (CChr c) -> E.MEint (K.Cil.charConstToInt c, E.MI32)
  | Const (CReal (f, FFloat, _)) -> E.MEfloat (Z.logand (Z.of_int32 (Int32.bits_of_float f)) (zs "4294967295"), E.MF32)
  | Const (CReal (f, FDouble, _)) -> E.MEfloat (Z.logand (Z.of_int64 (Int64.bits_of_float f)) (Z.pred (two_pow 64)), E.MF64)
  | Const (CReal _) -> unsupported "long double constant"
  | Const (CEnum ei) -> tr_exp env ei.eival
  | Lval lv ->
      let t = K.Cil.typeOfLval lv in
      if not (is_scalar_typ t) then unsupported "aggregate read";
      tr_lval env ~write:false lv
  | UnOp (op, a, t) -> (
      match op with
      | Neg -> E.MEunop (E.MUneg, tr_exp env a, mty env t)
      | BNot -> E.MEunop (E.MUnotint, tr_exp env a, mty env t)
      | LNot -> E.MEunop (E.MUnotbool, tr_exp env a, E.MI32))
  | BinOp (op, a, b, t) -> (
      let simple bop = E.MEbinop (bop, tr_exp env a, tr_exp env b, mty env t) in
      let cmp bop = E.MEbinop (bop, tr_exp env a, tr_exp env b, E.MI32) in
      match op with
      | PlusA -> simple E.MBadd
      | MinusA -> simple E.MBsub
      | Mult -> simple E.MBmul
      | Div -> simple E.MBdiv
      | Mod -> simple E.MBmod
      | Shiftlt -> simple E.MBshl
      | Shiftrt -> simple E.MBshr
      | BAnd -> simple E.MBand
      | BXor -> simple E.MBxor
      | BOr -> simple E.MBor
      | Lt -> cmp E.MBlt
      | Gt -> cmp E.MBgt
      | Le -> cmp E.MBle
      | Ge -> cmp E.MBge
      | Eq -> cmp E.MBeq
      | Ne -> cmp E.MBne
      | LAnd | LOr -> unsupported "logical operator inside an expression"
      | PlusPI | MinusPI ->
          let pt = match K.Ast_types.unroll_node (K.Cil.typeOf a) with TPtr pt -> pt | _ -> unsupported "pointer arithmetic on a non-pointer" in
          if sizeof_ok pt then E.MEbinop ((if op = PlusPI then E.MBadd else E.MBsub), tr_exp env a, tr_exp env b, mty env t)
          else begin
            let size = z (K.Cil.bytesSizeOf pt) in
            let off = E.MEbinop (E.MBmul, E.MEcast (tr_exp env b, E.MI64), i64 size, E.MI64) in
            let off = if op = PlusPI then off else E.MEunop (E.MUneg, off, E.MI64) in
            E.MEcast (E.MEbinop (E.MBadd, E.MEcast (tr_exp env a, byte_ptr), off, byte_ptr), mty env t)
          end
      | MinusPP ->
          let pt = match K.Ast_types.unroll_node (K.Cil.typeOf a) with TPtr pt -> pt | _ -> unsupported "pointer difference on a non-pointer" in
          if not (sizeof_ok pt) then unsupported "pointer difference over struct elements";
          let d = E.MEbinop (E.MBsub, tr_exp env a, tr_exp env b, E.MI64) in
          if mty env t = E.MI64 then d else E.MEcast (d, mty env t))
  | CastE (t, a) ->
      if not (is_scalar_typ t) then unsupported "cast to a non-scalar type";
      E.MEcast (tr_exp env a, mty env t)
  | AddrOf lv ->
      let t = K.Cil.typeOfLval lv in
      E.MEcast (E.MEaddrof (tr_lval env ~write:true lv, E.MPtr (lv_node_mty env t)), mty env (K.Cil.typeOf e))
  | StartOf lv -> E.MEcast (tr_lval env ~write:true lv, mty env (K.Cil.typeOf e))
  | SizeOf _ | SizeOfE _ | AlignOf _ | AlignOfE _ -> (
      match K.Cil.constFoldToInt e with Some v -> E.MEint (v, E.MU64) | None -> unsupported "sizeof")

(* Mini type of the node that designates an object of C type [t]. *)
and lv_node_mty env (t : typ) : E.mini_type = if is_scalar_typ t then mty env t else var_mty env t

and tr_lval env ~(write : bool) ((host, off) : lval) : E.mini_expr =
  let t = K.Cil.typeOfLval (host, off) in
  (match host with
  | Var v when v.vglob ->
      (* a global is uninitialized in the abstract initial state: only direct writes are faithful *)
      if not write then unsupported "read of a global variable"
  | _ -> ());
  match (host, off) with
  | Var v, NoOffset when is_temp_var v ->
      let id, mt = temp_of env v in
      E.MEtemp (id, mt)
  | Var v, NoOffset ->
      let id, mt = var_of env v in
      E.MEvar (id, mt)
  | Var v, Index (i, NoOffset) when (match K.Ast_types.unroll_node v.vtype with TArray (et, _) -> is_scalar_typ et | _ -> false) ->
      let id, mt = var_of env v in
      E.MEindex (E.MEvar (id, mt), tr_exp env i, mty env t)
  | Mem a, NoOffset -> E.MEderef (tr_exp env a, lv_node_mty env t)
  | _ ->
      let base_ptr, host_t =
        match host with
        | Var v ->
            let id, mt = var_of env v in
            (E.MEaddrof (E.MEvar (id, mt), E.MPtr mt), v.vtype)
        | Mem a -> (
            match K.Ast_types.unroll_node (K.Cil.typeOf a) with TPtr pt -> (tr_exp env a, pt) | _ -> unsupported "dereference of a non-pointer")
      in
      let cst, dyn = offset_parts env host_t off in
      let off_e =
        List.fold_left
          (fun acc (ie, size) -> E.MEbinop (E.MBadd, acc, E.MEbinop (E.MBmul, E.MEcast (ie, E.MI64), i64 size, E.MI64), E.MI64))
          (i64 cst) dyn
      in
      let nt = lv_node_mty env t in
      E.MEderef (E.MEcast (E.MEbinop (E.MBadd, E.MEcast (base_ptr, byte_ptr), off_e, byte_ptr), E.MPtr nt), nt)

and offset_parts env (t : typ) (off : offset) : Z.t * (E.mini_expr * Z.t) list =
  match off with
  | NoOffset -> (Z.zero, [])
  | Field (fi, rest) ->
      if fi.fbitfield <> None then unsupported "bitfield";
      let bitoff, _ = K.Cil.fieldBitsOffset fi in
      let c, d = offset_parts env fi.ftype rest in
      (Z.add c (z (bitoff / 8)), d)
  | Index (i, rest) -> (
      match K.Ast_types.unroll_node t with
      | TArray (et, _) -> (
          let size = z (K.Cil.bytesSizeOf et) in
          let c, d = offset_parts env et rest in
          match K.Cil.constFoldToInt i with
          | Some v -> (Z.add c (Z.mul v size), d)
          | None -> (c, (tr_exp env i, size) :: d))
      | _ -> unsupported "index into a non-array")

let rec mseq (l : E.mini_stmt list) : E.mini_stmt =
  match l with [] -> E.MSskip | [ s ] -> s | s :: r -> E.MSseq (s, mseq r)

(* Labelled statements in tail position of [t], each with the statements
   executed from it to the end of [t]. *)
let tail_labels (t : stmt) : (stmt * stmt list) list =
  let rec tails (s : stmt) acc =
    match s.skind with
    | If (_, b1, b2, _) -> tails_block b1 (tails_block b2 acc)
    | Block b -> tails_block b acc
    | _ -> acc
  and tails_block (b : block) acc =
    let rec go l acc =
      match l with
      | [] -> acc
      | s :: rest ->
          let acc = if s.labels <> [] then (s, s :: rest) :: acc else acc in
          if rest = [] then tails s acc else go rest acc
    in
    go b.bstmts acc
  in
  tails t []

let rec tr_stmt_list env (roots : stmt list) (l : stmt list) : E.mini_stmt =
  let rec go = function
    | [] -> []
    | [ s ] ->
        env.t_tail_roots <- s :: roots;
        [ tr_stmt env s ]
    | s :: rest ->
        env.t_tail_roots <- [ s ];
        let m = tr_stmt env s in
        m :: go rest
  in
  let r = mseq (go l) in
  env.t_tail_roots <- roots;
  r

and tr_block env (b : block) : E.mini_stmt = tr_stmt_list env env.t_tail_roots b.bstmts

and tr_set env (lv : lval) (e : exp) : E.mini_stmt =
  let t = K.Cil.typeOfLval lv in
  if not (is_scalar_typ t) then unsupported "aggregate assignment";
  match lv with
  | Var v, NoOffset when is_temp_var v ->
      let id, _ = temp_of env v in
      E.MSset (id, tr_exp env e)
  | _ -> E.MSassign (tr_lval env ~write:true lv, tr_exp env e)

and tr_stmt env (s : stmt) : E.mini_stmt =
  let roots = env.t_tail_roots in
  match s.skind with
  | Instr (Set (lv, e, _)) -> tr_set env lv e
  | Instr (Local_init (v, AssignInit (SingleInit e), _)) -> tr_set env (Var v, NoOffset) e
  | Instr (Local_init _) -> unsupported "compound or constructor initializer"
  | Instr (Skip _) | Instr (Code_annot _) -> E.MSskip
  | Instr (Call _) -> unsupported "function call"
  | Instr (Asm _) -> unsupported "inline assembly"
  | Return (None, _) -> E.MSreturn None
  | Return (Some e, _) -> E.MSreturn (Some (tr_exp env e))
  | Goto (target, _) -> (
      match List.assq_opt !target env.t_gsub with
      | Some (GContinue d) when d = env.t_loop_depth -> E.MScontinue
      | Some (GTail (stmts, root)) when List.memq root roots ->
          if env.t_goto_depth > 6 then unsupported "goto (nested forward jumps)";
          env.t_goto_depth <- env.t_goto_depth + 1;
          let r = tr_stmt_list env roots stmts in
          env.t_goto_depth <- env.t_goto_depth - 1;
          r
      | _ -> unsupported "goto outside the structured patterns")
  | Break _ -> E.MSbreak
  | Continue _ -> E.MScontinue
  | If (c, b1, b2, _) ->
      let saved = env.t_gsub in
      let depth = env.t_loop_depth in
      ignore depth;
      List.iter (fun (l, tail) -> env.t_gsub <- (l, GTail (tail, s)) :: env.t_gsub) (tail_labels s);
      let c' = tr_exp env c in
      env.t_tail_roots <- roots;
      let m1 = tr_block env b1 in
      env.t_tail_roots <- roots;
      let m2 = tr_block env b2 in
      env.t_gsub <- saved;
      E.MSif (c', m1, m2)
  | Loop (_, body, _, _, _) ->
      let saved = env.t_gsub in
      env.t_loop_depth <- env.t_loop_depth + 1;
      let stmts = body.bstmts in
      let rec split pre = function
        | [] -> None
        | x :: rest when x.labels <> [] && pre <> [] -> Some (List.rev pre, x :: rest, x)
        | x :: rest -> split (x :: pre) rest
      in
      let r =
        match split [] stmts with
        | Some (s1, s2, target) ->
            env.t_gsub <- (target, GContinue env.t_loop_depth) :: env.t_gsub;
            let m1 = tr_stmt_list env [] s1 in
            env.t_gsub <- saved;
            let m2 = tr_stmt_list env [] s2 in
            E.MSloop (m1, m2)
        | None -> E.MSloop (tr_stmt_list env [] stmts, E.MSskip)
      in
      env.t_loop_depth <- env.t_loop_depth - 1;
      env.t_gsub <- saved;
      r
  | Block b ->
      env.t_tail_roots <- roots;
      tr_block env b
  | UnspecifiedSequence seq ->
      env.t_tail_roots <- roots;
      tr_block env (K.Cil.block_from_unspecified_sequence seq)
  | Switch _ -> unsupported "switch"
  | _ -> unsupported "statement kind"

(* Printer of mini-AST programs (failure details). *)
let rec pp_mty = function
  | E.MI8 -> "i8" | E.MU8 -> "u8" | E.MI16 -> "i16" | E.MU16 -> "u16" | E.MI32 -> "i32" | E.MU32 -> "u32" | E.MI64 -> "i64" | E.MU64 -> "u64"
  | E.MF32 -> "f32" | E.MF64 -> "f64" | E.MPtr t -> pp_mty t ^ "*" | E.MArray (t, n) -> p "%s[%s]" (pp_mty t) (Z.to_string n) | E.MStruct n -> p "struct%s" (Z.to_string n)

let pp_bop = function
  | E.MBadd -> "+" | E.MBsub -> "-" | E.MBmul -> "*" | E.MBdiv -> "/" | E.MBmod -> "%" | E.MBand -> "&" | E.MBor -> "|" | E.MBxor -> "^"
  | E.MBshl -> "<<" | E.MBshr -> ">>" | E.MBeq -> "==" | E.MBne -> "!=" | E.MBlt -> "<" | E.MBgt -> ">" | E.MBle -> "<=" | E.MBge -> ">="

let rec pp_mexp = function
  | E.MEint (v, t) -> p "%s:%s" (Z.to_string v) (pp_mty t)
  | E.MEfloat (v, t) -> p "fbits(%s):%s" (Z.format "%x" v) (pp_mty t)
  | E.MEtemp (id, t) -> p "t%s:%s" (Z.to_string id) (pp_mty t)
  | E.MEvar (id, t) -> p "v%s:%s" (Z.to_string id) (pp_mty t)
  | E.MEderef (a, t) -> p "*(%s):%s" (pp_mexp a) (pp_mty t)
  | E.MEaddrof (a, _) -> p "&(%s)" (pp_mexp a)
  | E.MEfield (a, f, _) -> p "(%s).f%s" (pp_mexp a) (Z.to_string f)
  | E.MEunop (op, a, t) -> p "%s(%s):%s" (match op with E.MUnotbool -> "!" | E.MUnotint -> "~" | E.MUneg -> "-" | E.MUabsfloat -> "abs") (pp_mexp a) (pp_mty t)
  | E.MEbinop (op, a, b, t) -> p "(%s %s %s):%s" (pp_mexp a) (pp_bop op) (pp_mexp b) (pp_mty t)
  | E.MEcast (a, t) -> p "(%s)(%s)" (pp_mty t) (pp_mexp a)
  | E.MEindex (a, i, t) -> p "%s[%s]:%s" (pp_mexp a) (pp_mexp i) (pp_mty t)

let rec pp_mstmt = function
  | E.MSskip -> "skip;"
  | E.MSassign (a, b) -> p "%s = %s;" (pp_mexp a) (pp_mexp b)
  | E.MSset (id, a) -> p "t%s := %s;" (Z.to_string id) (pp_mexp a)
  | E.MSseq (a, b) -> pp_mstmt a ^ " " ^ pp_mstmt b
  | E.MSif (c, a, b) -> p "if (%s) { %s } else { %s }" (pp_mexp c) (pp_mstmt a) (pp_mstmt b)
  | E.MSloop (a, b) -> p "loop { %s } incr { %s }" (pp_mstmt a) (pp_mstmt b)
  | E.MSwhile (c, a) -> p "while (%s) { %s }" (pp_mexp c) (pp_mstmt a)
  | E.MSdowhile (c, a) -> p "do { %s } while (%s);" (pp_mstmt a) (pp_mexp c)
  | E.MSfor (i, c, b, s) -> p "for (%s %s; %s) { %s }" (pp_mstmt i) (pp_mexp c) (pp_mstmt s) (pp_mstmt b)
  | E.MSbreak -> "break;"
  | E.MScontinue -> "continue;"
  | E.MSreturn None -> "return;"
  | E.MSreturn (Some a) -> p "return %s;" (pp_mexp a)

(* ------------------------------------------------------------------------ *)
(* Engine_core runs                                                         *)
(* ------------------------------------------------------------------------ *)

(* Abstract input of a parameter. *)
type pspec = { ps_ty : cty; ps_lo : Z.t; ps_hi : Z.t; ps_scale : int; ps_special : bool }

type eng_obs = { eo_val : nval; eo_signed : bool; eo_unbound : bool }

type eng_result = {
  er_obs : eng_obs list;
  er_bottom : bool;
  er_state_top : bool;
  er_mem_top : bool;
  er_alarms : int;
  er_allbut : bool;
  er_prog : string;
}

type eng_outcome = EngOk of eng_result | EngSkip of string | EngCrash of string | EngTimeout

exception Engine_timeout

let type_hints : Z.t list =
  List.concat_map (fun n -> [ two_pow n; Z.pred (two_pow n); Z.neg (two_pow n); Z.pred (Z.neg (two_pow n)) ]) [ 7; 8; 15; 16; 31; 32; 63; 64 ]
  @ [ Z.zero; Z.one; Z.minus_one ]

let float_bits64 (f : float) : Z.t = Z.logand (Z.of_int64 (Int64.bits_of_float f)) (Z.pred (two_pow 64))
let float_bits32 (f : float) : Z.t = Z.logand (Z.of_int32 (Int32.bits_of_float f)) (zs "4294967295")

let engine_translate (fd : fundec) (body : stmt list) (params : pspec list) (obs_names : string list) :
    E.api_config * E.api_temp list * E.mini_stmt * (Z.t option) list * tenv =
  let env = new_tenv () in
  let temps = ref [] and pre = ref [] in
  if List.length fd.sformals <> List.length params then unsupported "parameter count mismatch";
  List.iter2
    (fun (v : varinfo) (ps : pspec) ->
      let mt = mty env v.vtype in
      let target_set (e : E.mini_expr) : E.mini_stmt =
        if is_temp_var v then E.MSset (fst (temp_of env v), e) else E.MSassign (E.MEvar (fst (var_of env v), mt), e)
      in
      if cty_is_float ps.ps_ty then begin
        let aux = fresh_temp env in
        temps := { E.tp_id = aux; tp_signed = true; tp_lo = ps.ps_lo; tp_hi = ps.ps_hi } :: !temps;
        let d = E.MEcast (E.MEtemp (aux, E.MI64), E.MF64) in
        let d = if ps.ps_scale = 1 then d else E.MEbinop (E.MBdiv, d, E.MEfloat (float_bits64 (float_of_int ps.ps_scale), E.MF64), E.MF64) in
        let conv e = if mt = E.MF32 then E.MEcast (e, E.MF32) else e in
        pre := target_set (conv d) :: !pre;
        if ps.ps_special then begin
          let sel = fresh_temp env in
          temps := { E.tp_id = sel; tp_signed = true; tp_lo = Z.zero; tp_hi = z 5 } :: !temps;
          List.iteri
            (fun k f ->
              let c = if mt = E.MF32 then E.MEfloat (float_bits32 f, E.MF32) else E.MEfloat (float_bits64 f, E.MF64) in
              pre := E.MSif (E.MEbinop (E.MBeq, E.MEtemp (sel, E.MI32), E.MEint (z (k + 1), E.MI32), E.MI32), target_set c, E.MSskip) :: !pre)
            [ 0.0; -0.0; infinity; neg_infinity; nan ]
        end
      end
      else begin
        let signed = cty_signed ps.ps_ty in
        if is_temp_var v then temps := { E.tp_id = fst (temp_of env v); tp_signed = signed; tp_lo = ps.ps_lo; tp_hi = ps.ps_hi } :: !temps
        else begin
          let aux = fresh_temp env in
          temps := { E.tp_id = aux; tp_signed = signed; tp_lo = ps.ps_lo; tp_hi = ps.ps_hi } :: !temps;
          pre := target_set (E.MEtemp (aux, mt)) :: !pre
        end
      end)
    fd.sformals params;
  let body_m = tr_stmt_list env [] body in
  (* observed variables: temporaries are read directly, memory variables through a final load *)
  let epi = ref [] in
  let obs_ids =
    List.map
      (fun name ->
        match local_var fd name with
        | None -> None
        | Some v ->
            if is_temp_var v then Some (fst (temp_of env v))
            else begin
              let id, mt = var_of env v in
              let t = fresh_temp env in
              epi := E.MSset (t, E.MEvar (id, mt)) :: !epi;
              Some t
            end)
      obs_names
  in
  let prog = mseq (List.rev !pre @ [ body_m ] @ List.rev !epi) in
  let hints = List.sort_uniq Z.compare (type_hints @ List.concat_map (fun c -> [ c; Z.succ c; Z.pred c ]) env.t_consts) in
  let vars =
    List.map
      (fun (_, (id, _, bits, glob)) -> { E.av_id = id; av_base = id; av_size = z bits; av_global = glob; av_read_only = false })
      (List.sort compare env.t_vars)
  in
  let cfg = { E.ac_hints = hints; ac_wfuel = z engine_wfuel; ac_nfuel = z engine_nfuel; ac_vars = vars } in
  (cfg, List.rev !temps, prog, obs_ids, env)

let with_timeout (secs : int) (f : unit -> 'a) : 'a =
  let old = Sys.signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Engine_timeout)) in
  ignore (Unix.alarm secs);
  match f () with
  | r ->
      ignore (Unix.alarm 0);
      Sys.set_signal Sys.sigalrm old;
      r
  | exception e ->
      ignore (Unix.alarm 0);
      Sys.set_signal Sys.sigalrm old;
      raise e

let engine_run (fd : fundec) (body : stmt list) (params : pspec list) (obs_names : string list) : eng_outcome =
  match engine_translate fd body params obs_names with
  | exception Unsupported reason -> EngSkip reason
  | exception exn -> EngSkip ("translation error: " ^ clean_exn exn)
  | cfg, temps, prog, obs_ids, _env -> (
      try
        with_timeout engine_timeout (fun () ->
            let st0 = E.api_init_state cfg temps [] in
            let out = E.api_analyze cfg prog st0 in
            let fin = E.api_st_join cfg (E.api_out_normal out) (E.api_out_return out) in
            let al = E.api_out_alarms out in
            let obs =
              List.map
                (function
                  | None -> { eo_val = NTop; eo_signed = false; eo_unbound = true }
                  | Some id -> (
                      match E.api_state_temp fin id with
                      | None -> { eo_val = (if E.api_state_is_bottom fin then NBot else NTop); eo_signed = false; eo_unbound = true }
                      | Some tv -> { eo_val = nval_of_ecval tv.E.tv_val; eo_signed = tv.E.tv_signed; eo_unbound = false }))
                obs_ids
            in
            EngOk
              {
                er_obs = obs;
                er_bottom = E.api_state_is_bottom fin;
                er_state_top = E.api_state_is_top fin;
                er_mem_top = (not (E.api_state_is_bottom fin)) && E.api_mem_is_top fin;
                er_alarms = List.length (List.filter (fun (_, s) -> s <> E.STTrue) (E.api_alarm_list al));
                er_allbut = E.api_alarm_is_all_but al;
                er_prog = pp_mstmt prog;
              })
      with
      | Engine_timeout -> EngTimeout
      | Stack_overflow -> EngCrash "Stack_overflow"
      | exn -> EngCrash (clean_exn exn))

(* Concrete value of a C variable of type [ty], re-read at the signedness the
   engine attached to the temporary (Clight temporaries hold a Vint / Vlong). *)
let reread (ty : cty) (signed : bool) (v : Z.t) : Z.t =
  let bits = if cty_bits ty = 64 then 64 else 32 in
  let u = Z.erem v (two_pow bits) in
  if signed && Z.geq u (two_pow (bits - 1)) then Z.sub u (two_pow bits) else u

let eng_mem (ty : cty) (o : eng_obs) (c : cval) : bool =
  match c with
  | CF f -> mem_flt f o.eo_val
  | CI v -> ( match o.eo_val with NTop -> true | nv -> mem_int (reread ty o.eo_signed v) nv)

(* Engine value re-expressed at the C signedness, when that is exact. *)
let eng_nval_at_ctype (ty : cty) (o : eng_obs) : nval option =
  match o.eo_val with
  | NInt { set; lo; hi; _ } as nv when o.eo_signed <> cty_signed ty ->
      let nonneg_small v = Z.sign v >= 0 && Z.lt v (two_pow ((if cty_bits ty = 64 then 64 else 32) - 1)) in
      let ok =
        match set with
        | Some l -> List.for_all nonneg_small l
        | None -> ( match (lo, hi) with Some l, Some h -> nonneg_small l && nonneg_small h | _ -> false)
      in
      if ok then Some nv else None
  | nv -> Some nv

(* ------------------------------------------------------------------------ *)
(* Part B: the C99 oracle programs                                          *)
(* ------------------------------------------------------------------------ *)

type prec = { mutable pr_equal : int; mutable pr_engine : int; mutable pr_framac : int; mutable pr_incomparable : int; mutable pr_skipped : int }

let mk_prec () = { pr_equal = 0; pr_engine = 0; pr_framac = 0; pr_incomparable = 0; pr_skipped = 0 }
let json_prec q =
  J.obj
    [ ("equal", J.int q.pr_equal); ("engine_core_tighter", J.int q.pr_engine); ("framac_tighter", J.int q.pr_framac);
      ("incomparable", J.int q.pr_incomparable); ("not_compared", J.int q.pr_skipped) ]

type b_stats = {
  mutable b_programs : int;
  mutable b_records : int;
  mutable b_fc_checks : int;
  mutable b_fc_fail : int;
  mutable b_fc_crash : int;
  mutable b_fc_alarms : int;
  mutable b_fc_programs_with_alarms : int;
  mutable b_en_analyzed : int;
  mutable b_en_checks : int;
  mutable b_en_fail : int;
  mutable b_en_crash : int;
  mutable b_en_timeout : int;
  mutable b_en_alarms : int;
  mutable b_en_allbut : int;
  mutable b_en_programs_with_alarms : int;
  mutable b_en_vars : int;
  mutable b_en_top_vars : int;
  mutable b_en_top_float : int;
  mutable b_en_top_unbound : int;
  mutable b_en_top_state : int;
  mutable b_fc_top_vars : int;
  mutable b_skipped : (int * string * string) list;
  mutable b_extra_fc_checks : int;
}

let b_stats =
  {
    b_programs = 0; b_records = 0; b_fc_checks = 0; b_fc_fail = 0; b_fc_crash = 0; b_fc_alarms = 0; b_fc_programs_with_alarms = 0; b_en_analyzed = 0;
    b_en_checks = 0; b_en_fail = 0; b_en_crash = 0; b_en_timeout = 0; b_en_alarms = 0; b_en_allbut = 0; b_en_programs_with_alarms = 0; b_en_vars = 0;
    b_en_top_vars = 0; b_en_top_float = 0; b_en_top_unbound = 0; b_en_top_state = 0; b_fc_top_vars = 0; b_skipped = []; b_extra_fc_checks = 0;
  }

let b_en_top_value = ref 0
let b_prec_groups : (string * prec) list ref = ref []
let b_prec_total = mk_prec ()
let b_rows : string list ref = ref []

let group_prec g =
  match List.assoc_opt g !b_prec_groups with
  | Some q -> q
  | None ->
      let q = mk_prec () in
      b_prec_groups := !b_prec_groups @ [ (g, q) ];
      q

let record_prec (q : prec) (en : nval option) (fc : nval) =
  match en with
  | None -> q.pr_skipped <- q.pr_skipped + 1
  | Some en ->
      let a = nval_incl en fc and b = nval_incl fc en in
      if a && b then q.pr_equal <- q.pr_equal + 1
      else if a then q.pr_engine <- q.pr_engine + 1
      else if b then q.pr_framac <- q.pr_framac + 1
      else q.pr_incomparable <- q.pr_incomparable + 1

let oracle_body (fd : fundec) (epilogue_line : int) : stmt list = List.filter (fun s -> stmt_line s < epilogue_line) fd.sbody.bstmts

let eva_vals : (int, (string * nval) list) Hashtbl.t = Hashtbl.create 128

(* Eva on the oracle programs under one configuration: soundness of the
   final values; the default configuration also gives the values and alarm
   counts used by the comparison with Engine_core. *)
let part_b_eva (cfg : evacfg) (progs : oprog list) (truth : (int, orec list) Hashtbl.t) : unit =
      eva_group cfg "B" "eva_all";
      List.iter
        (fun pr ->
          let where = p "prog_%d %s [eva %s]" pr.o_id pr.o_name cfg.c_name in
          let recs = try Hashtbl.find truth pr.o_id with Not_found -> [] in
          eva_item cfg "B" where (p "eva_main_%d" pr.o_id) (fun () -> b_stats.b_fc_crash <- b_stats.b_fc_crash + 1) @@ fun () ->
              let kf = K.Globals.Functions.find_by_name (p "prog_%d" pr.o_id) in
              let fd = K.Kernel_function.get_definition kf in
              let vals =
                List.map
                  (fun (name, kind) ->
                    let ty = kind_cty kind in
                    match local_var fd name with
                    | Some vi -> (name, eva_value_at_return kf vi (cty_is_float ty))
                    | None -> (name, NTop))
                  pr.o_obs
              in
              if cfg.c_name = "default" then begin
                Hashtbl.replace eva_vals pr.o_id vals;
                let n = List.length (List.filter (fun a -> not a.al_true) (eva_alarms kf)) in
                b_stats.b_fc_alarms <- b_stats.b_fc_alarms + n;
                if n > 0 then b_stats.b_fc_programs_with_alarms <- b_stats.b_fc_programs_with_alarms + 1
              end;
              List.iter
                (fun r ->
                  List.iter
                    (fun (name, bits) ->
                      let ty = kind_cty (List.assoc name pr.o_obs) in
                      let c = conc_of_bits ty bits in
                      if cfg.c_name = "default" then b_stats.b_fc_checks <- b_stats.b_fc_checks + 1 else b_stats.b_extra_fc_checks <- b_stats.b_extra_fc_checks + 1;
                      let v = List.assoc name vals in
                      if not (mem_conc c v) then begin
                        b_stats.b_fc_fail <- b_stats.b_fc_fail + 1;
                        add_failure "framac" "B" "value" where (p "inputs %s: %s = %s not in %s" r.or_inputs name (pp_conc c) (pp_nval v))
                      end)
                    r.or_obs)
                recs)
        progs

let part_b_engine (progs : oprog list) (truth : (int, orec list) Hashtbl.t) : unit =
  List.iter
    (fun pr ->
      b_stats.b_programs <- b_stats.b_programs + 1;
      let where = p "prog_%d %s" pr.o_id pr.o_name in
      let recs = try Hashtbl.find truth pr.o_id with Not_found -> [] in
      b_stats.b_records <- b_stats.b_records + List.length recs;
      let kf = K.Globals.Functions.find_by_name (p "prog_%d" pr.o_id) in
      let fd = K.Kernel_function.get_definition kf in
      let params = List.map (fun q -> { ps_ty = q.op_ty; ps_lo = q.op_lo; ps_hi = q.op_hi; ps_scale = 1; ps_special = q.op_special }) pr.o_params in
      let fc_vals = try Hashtbl.find eva_vals pr.o_id with Not_found -> List.map (fun (n, _) -> (n, NTop)) pr.o_obs in
      List.iter (fun ((_, kind), (_, v)) -> if nval_is_type_top (kind_cty kind) v then b_stats.b_fc_top_vars <- b_stats.b_fc_top_vars + 1) (List.combine pr.o_obs fc_vals);
      let gq = group_prec pr.o_group in
      match engine_run fd (oracle_body fd pr.o_epilogue_line) params (List.map fst pr.o_obs) with
      | EngSkip reason ->
          b_stats.b_skipped <- (pr.o_id, pr.o_name, reason) :: b_stats.b_skipped;
          List.iter (fun _ -> gq.pr_skipped <- gq.pr_skipped + 1; b_prec_total.pr_skipped <- b_prec_total.pr_skipped + 1) pr.o_obs
      | EngCrash msg ->
          b_stats.b_en_crash <- b_stats.b_en_crash + 1;
          add_failure "engine_core" "B" "crash" where msg
      | EngTimeout ->
          b_stats.b_en_timeout <- b_stats.b_en_timeout + 1;
          b_stats.b_skipped <- (pr.o_id, pr.o_name, p "engine analysis exceeded %d s" engine_timeout) :: b_stats.b_skipped
      | EngOk er ->
          b_stats.b_en_analyzed <- b_stats.b_en_analyzed + 1;
          if er.er_allbut then b_stats.b_en_allbut <- b_stats.b_en_allbut + 1
          else begin
            b_stats.b_en_alarms <- b_stats.b_en_alarms + er.er_alarms;
            if er.er_alarms > 0 then b_stats.b_en_programs_with_alarms <- b_stats.b_en_programs_with_alarms + 1
          end;
          if er.er_bottom && recs <> [] then begin
            b_stats.b_en_fail <- b_stats.b_en_fail + 1;
            add_failure "engine_core" "B" "soundness" where ("final state is bottom although concrete runs terminate; program: " ^ er.er_prog)
          end;
          let row = Buffer.create 64 in
          List.iteri
            (fun k (name, kind) ->
              let ty = kind_cty kind in
              let o = List.nth er.er_obs k in
              let fc = List.assoc name fc_vals in
              b_stats.b_en_vars <- b_stats.b_en_vars + 1;
              let en_c = eng_nval_at_ctype ty o in
              let is_top = match en_c with Some v -> nval_is_type_top ty v | None -> false in
              if is_top then begin
                b_stats.b_en_top_vars <- b_stats.b_en_top_vars + 1;
                if er.er_state_top then b_stats.b_en_top_state <- b_stats.b_en_top_state + 1
                else if cty_is_float ty then b_stats.b_en_top_float <- b_stats.b_en_top_float + 1
                else if o.eo_unbound then b_stats.b_en_top_unbound <- b_stats.b_en_top_unbound + 1
                else if o.eo_val = NTop then incr b_en_top_value
              end;
              record_prec gq en_c fc;
              record_prec b_prec_total en_c fc;
              Buffer.add_string row (p "%s: engine %s%s / eva %s; " name (pp_nval o.eo_val) (if o.eo_unbound then "(unbound)" else "") (pp_nval fc));
              List.iter
                (fun r ->
                  let c = conc_of_bits ty (List.assoc name r.or_obs) in
                  b_stats.b_en_checks <- b_stats.b_en_checks + 1;
                  if not (er.er_bottom || eng_mem ty o c) then begin
                    b_stats.b_en_fail <- b_stats.b_en_fail + 1;
                    add_failure "engine_core" "B" "soundness" where
                      (p "inputs %s: %s = %s not in %s (signed reading %b); program: %s" r.or_inputs name (pp_conc c) (pp_nval o.eo_val) o.eo_signed er.er_prog)
                  end)
                recs)
            pr.o_obs;
          b_rows := p "prog_%d %s: %s" pr.o_id pr.o_name (Buffer.contents row) :: !b_rows)
    progs

(* ------------------------------------------------------------------------ *)
(* Part C: snippets                                                         *)
(* ------------------------------------------------------------------------ *)

type c_stats = {
  mutable c_snippets : int;
  mutable c_runs : int;
  mutable c_runs_ub : int;
  mutable c_runs_assert : int;
  mutable c_runs_fuel : int;
  mutable c_fc_checks : int;
  mutable c_fc_value : int;
  mutable c_fc_value_bug_fval_backward_cast : int;
  mutable c_fc_reach : int;
  mutable c_fc_missed_alarm : int;
  mutable c_fc_assert : int;
  mutable c_fc_crash : int;
  mutable c_en_analyzed : int;
  mutable c_en_checks : int;
  mutable c_en_fail : int;
  mutable c_en_crash : int;
  mutable c_en_timeout : int;
  mutable c_en_skipped : (string * int) list;
  mutable c_en_vars : int;
  mutable c_en_top_vars : int;
}

let c_stats =
  {
    c_snippets = 0; c_runs = 0; c_runs_ub = 0; c_runs_assert = 0; c_runs_fuel = 0; c_fc_checks = 0; c_fc_value = 0;
    c_fc_value_bug_fval_backward_cast = 0; c_fc_reach = 0; c_fc_missed_alarm = 0;
    c_fc_assert = 0; c_fc_crash = 0; c_en_analyzed = 0; c_en_checks = 0; c_en_fail = 0; c_en_crash = 0; c_en_timeout = 0; c_en_skipped = []; c_en_vars = 0;
    c_en_top_vars = 0;
  }

let c_prec = mk_prec ()
let c_families : (string * int) list ref = ref []
let bump_assoc (l : (string * int) list ref) (k : string) = l := (k, 1 + (try List.assoc k !l with Not_found -> 0)) :: List.remove_assoc k !l

let reach_stmts (fd : fundec) : (int * stmt) list =
  List.filter_map
    (fun s ->
      match s.skind with
      | Instr (Set ((Var v, Index (e, NoOffset)), _, _)) when v.vname = "g_reach" || v.vorig_name = "g_reach" -> (
          match K.Cil.constFoldToInt e with Some j -> Some (Z.to_int j, s) | None -> None)
      | _ -> None)
    fd.sallstmts

(* User assertions of the function: source line, "proved by Eva", the local
   status as printed by the kernel, and whether Eva reaches the statement. *)
let user_asserts_full (kf : kernel_function) (fd : fundec) : (int * bool * string * bool) list =
  List.concat_map
    (fun s ->
      K.Annotations.fold_code_annot
        (fun _e ca acc ->
          match ca.annot_content with
          | AAssert (_, tp) ->
              let ip = K.Property.ip_of_code_annot_single kf s ca in
              let st = K.Property_status.get ip in
              let proved = match st with K.Property_status.Best (K.Property_status.True, _) -> true | _ -> false in
              let txt = String.concat " " (split_ws (String.map (fun c -> if c = '\n' then ' ' else c) (Format.asprintf "%a" K.Property_status.pretty st))) in
              (K.Fileloc.line tp.tp_statement.pred_loc, proved, txt, Eva.Results.is_reachable s) :: acc
          | _ -> acc)
        s [])
    fd.sallstmts

let user_asserts (kf : kernel_function) (fd : fundec) : (int * bool) list = List.map (fun (l, b, _, _) -> (l, b)) (user_asserts_full kf fd)
let snippet_where (s : snip) = p "snip_%d (%s)" s.sn_id s.sn_family
let eva_default_vals : (int, nval list) Hashtbl.t = Hashtbl.create 1024

let part_c_counts (all : snip list) (truth : (int, srec list) Hashtbl.t) : unit =
  c_stats.c_snippets <- List.length all;
  List.iter
    (fun s ->
      bump_assoc c_families s.sn_family;
      let recs = try Hashtbl.find truth s.sn_id with Not_found -> [] in
      c_stats.c_runs <- c_stats.c_runs + List.length recs;
      List.iter
        (fun r ->
          match r.sr_stop with
          | 1 -> c_stats.c_runs_ub <- c_stats.c_runs_ub + 1
          | 2 -> c_stats.c_runs_assert <- c_stats.c_runs_assert + 1
          | 3 -> c_stats.c_runs_fuel <- c_stats.c_runs_fuel + 1
          | _ -> ())
        recs)
    all

(* Cross-stage catalogued soundness defect bug_fval_backward_cast (fval-verified,
   GitHub #4): on Frama-C 35.0~~dev snapshots where Fval.backward_cast ~src:Double
   ~dst:Single computes F.next_float Double (-inf) = -.max_float and
   F.prev_float Double (+inf) = max_float, backward reduction across a (float)x
   cast drops +/-infinity from a double interval. We probe Fval.backward_cast
   directly at runtime and attribute Part C float snippet failures ONLY when
   the host Frama-C exhibits this exact bug, the snippet contains a double->float
   cast, and the dropped value is +/-infinity against +/-max_float. *)
let fval_backward_cast_drops_inf =
  lazy
    (match Fval.backward_cast ~src:Fval.Double ~dst:Fval.Single (Fval.inject Fval.Single (Fval.F.of_float neg_infinity) (Fval.F.of_float infinity)) with
     | `Value f -> not (Fval.contains_neg_infinity f && Fval.contains_pos_infinity f)
     | `Bottom -> true)

let rec exp_has_double_to_float_cast (e : exp) : bool =
  match e.enode with
  | CastE (dst_ty, inner) ->
      (match (K.Ast_types.unroll_node dst_ty, K.Ast_types.unroll_node (K.Cil.typeOf inner)) with
       | TFloat FFloat, TFloat FDouble -> true
       | _ -> false)
      || exp_has_double_to_float_cast inner
  | UnOp (_, e1, _) -> exp_has_double_to_float_cast e1
  | BinOp (_, e1, e2, _) -> exp_has_double_to_float_cast e1 || exp_has_double_to_float_cast e2
  | Lval lv | AddrOf lv | StartOf lv -> lval_has_double_to_float_cast lv
  | _ -> false

and lval_has_double_to_float_cast (h, off) =
  (match h with Var _ -> false | Mem e -> exp_has_double_to_float_cast e)
  || offset_has_double_to_float_cast off

and offset_has_double_to_float_cast = function
  | NoOffset -> false
  | Field (_, o) -> offset_has_double_to_float_cast o
  | Index (e, o) -> exp_has_double_to_float_cast e || offset_has_double_to_float_cast o

let fundec_has_double_to_float_cast (fd : fundec) : bool =
  List.exists
    (fun s ->
      match s.skind with
      | If (e, _, _, _) | Switch (e, _, _, _) | Return (Some e, _) -> exp_has_double_to_float_cast e
      | Instr (Set (lv, e, _)) -> lval_has_double_to_float_cast lv || exp_has_double_to_float_cast e
      | Instr (Call (_, f, args, _)) -> lval_has_double_to_float_cast (f, NoOffset) || List.exists exp_has_double_to_float_cast args
      | _ -> false)
    fd.sallstmts

let is_bug_fval_backward_cast (s : snip) (has_d2f : bool) (c : cval) (v : nval) : bool =
  Lazy.force fval_backward_cast_drops_inf
  && s.sn_family = "float"
  && has_d2f
  && match (c, v) with
     | CF f, NFlt { has = true; flo; fhi; _ } ->
         (f = neg_infinity && flo = -.max_float) || (f = infinity && fhi = max_float)
     | _ -> false

(* Eva on the snippets under one configuration: Eva's own soundness
   obligations against the concrete runs. *)
let part_c_eva (cfg : evacfg) (all : snip list) (truth : (int, srec list) Hashtbl.t) : unit =
      eva_group cfg "C" "snip_all";
      List.iter
        (fun s ->
          let where = p "%s [eva %s]" (snippet_where s) cfg.c_name in
          let recs = try Hashtbl.find truth s.sn_id with Not_found -> [] in
          eva_item cfg "C" where (p "snip_main_%d" s.sn_id) (fun () -> c_stats.c_fc_crash <- c_stats.c_fc_crash + 1) @@ fun () ->
              let kf = K.Globals.Functions.find_by_name (p "snip_%d" s.sn_id) in
              let fd = K.Kernel_function.get_definition kf in
              let has_d2f = fundec_has_double_to_float_cast fd in
              let vals =
                List.map (fun (name, ty) -> match local_var fd name with Some vi -> eva_value_at_return kf vi (cty_is_float ty) | None -> NTop) s.sn_obs
              in
              if cfg.c_name = "default" then Hashtbl.replace eva_default_vals s.sn_id vals;
              let reach = reach_stmts fd in
              let alarms = eva_alarms kf in
              let asserts = user_asserts kf fd in
              let ret = K.Kernel_function.find_return kf in
              let seen = Hashtbl.create 16 in
              let once key f = if not (Hashtbl.mem seen key) then begin Hashtbl.replace seen key (); f () end in
              List.iter
                (fun r ->
                  (* reachability of every concretely executed marker *)
                  String.iteri
                    (fun j ch ->
                      if ch = '1' then begin
                        c_stats.c_fc_checks <- c_stats.c_fc_checks + 1;
                        List.iter
                          (fun (j', st) ->
                            if j' = j && not (Eva.Results.is_reachable st) then
                              once (p "reach%d" j) (fun () ->
                                  c_stats.c_fc_reach <- c_stats.c_fc_reach + 1;
                                  add_failure "framac" "C" "reach" where (p "inputs %s reach marker %d (line %d), marked dead by Eva" r.sr_inputs j (stmt_line st)))
                          )
                          reach
                      end)
                    r.sr_reach;
                  match r.sr_stop with
                  | 0 ->
                      c_stats.c_fc_checks <- c_stats.c_fc_checks + 1;
                      if not (Eva.Results.is_reachable ret) then
                        once "ret" (fun () ->
                            c_stats.c_fc_reach <- c_stats.c_fc_reach + 1;
                            add_failure "framac" "C" "reach" where (p "inputs %s terminate, the return statement is dead for Eva" r.sr_inputs))
                      else
                        List.iteri
                          (fun k (name, ty) ->
                            let c = conc_of_bits ty (List.nth r.sr_obs k) in
                            c_stats.c_fc_checks <- c_stats.c_fc_checks + 1;
                            let v = List.nth vals k in
                            if not (mem_conc c v) then
                              once ("val" ^ name) (fun () ->
                                  if is_bug_fval_backward_cast s has_d2f c v then begin
                                    c_stats.c_fc_value_bug_fval_backward_cast <- c_stats.c_fc_value_bug_fval_backward_cast + 1;
                                    attribute "bug_fval_backward_cast" (p "%s: %s = %s not in %s" where name (pp_conc c) (pp_nval v))
                                  end else begin
                                    c_stats.c_fc_value <- c_stats.c_fc_value + 1;
                                    add_failure "framac" "C" "value" where (p "inputs %s: %s = %s not in %s" r.sr_inputs name (pp_conc c) (pp_nval v))
                                  end))
                          s.sn_obs
                  | 1 ->
                      c_stats.c_fc_checks <- c_stats.c_fc_checks + 1;
                      let has_alarm = List.exists (fun a -> a.al_line = r.sr_line && not a.al_true) alarms in
                      let line_stmts = List.filter (fun st -> stmt_line st = r.sr_line) fd.sallstmts in
                      let dead = line_stmts <> [] && List.for_all (fun st -> not (Eva.Results.is_reachable st)) line_stmts in
                      if dead then
                        once (p "dead%d" r.sr_line) (fun () ->
                            c_stats.c_fc_reach <- c_stats.c_fc_reach + 1;
                            add_failure "framac" "C" "reach" where (p "inputs %s reach line %d (undefined behaviour there), marked dead by Eva" r.sr_inputs r.sr_line))
                      else if not has_alarm then
                        once (p "ub%d" r.sr_line) (fun () ->
                            c_stats.c_fc_missed_alarm <- c_stats.c_fc_missed_alarm + 1;
                            add_failure "framac" "C" "missed_alarm" where
                              (p "inputs %s: undefined behaviour at line %d, no alarm at that line (alarms: %s)" r.sr_inputs r.sr_line
                                 (String.concat "," (List.map (fun a -> p "%d:%s%s" a.al_line a.al_name (if a.al_true then "(valid)" else "")) alarms))))
                  | 2 ->
                      c_stats.c_fc_checks <- c_stats.c_fc_checks + 1;
                      if List.exists (fun (l, proved) -> l = r.sr_line && proved) asserts then
                        once (p "assert%d" r.sr_line) (fun () ->
                            c_stats.c_fc_assert <- c_stats.c_fc_assert + 1;
                            add_failure "framac" "C" "assert_true" where (p "inputs %s: assertion at line %d fails concretely, status valid" r.sr_inputs r.sr_line))
                  | _ -> ())
                recs)
        all

let part_c_engine (all : snip list) (truth : (int, srec list) Hashtbl.t) : unit =
  List.iter
    (fun s ->
      let where = snippet_where s in
      let recs = try Hashtbl.find truth s.sn_id with Not_found -> [] in
      let kf = K.Globals.Functions.find_by_name (p "snip_%d" s.sn_id) in
      let fd = K.Kernel_function.get_definition kf in
      let params =
        List.map
          (fun q ->
            if cty_is_float q.p_ty then
              let ks = List.map (fun f -> int_of_float (f *. 4.0)) q.p_fcands in
              { ps_ty = q.p_ty; ps_lo = z (List.fold_left min max_int ks); ps_hi = z (List.fold_left max min_int ks); ps_scale = 4; ps_special = q.p_special }
            else { ps_ty = q.p_ty; ps_lo = q.p_lo; ps_hi = q.p_hi; ps_scale = 1; ps_special = false })
          s.sn_params
      in
      match engine_run fd fd.sbody.bstmts params (List.map fst s.sn_obs) with
      | EngSkip reason ->
          let l = ref c_stats.c_en_skipped in
          bump_assoc l reason;
          c_stats.c_en_skipped <- !l
      | EngCrash msg ->
          c_stats.c_en_crash <- c_stats.c_en_crash + 1;
          add_failure "engine_core" "C" "crash" where msg
      | EngTimeout -> c_stats.c_en_timeout <- c_stats.c_en_timeout + 1
      | EngOk er ->
          c_stats.c_en_analyzed <- c_stats.c_en_analyzed + 1;
          let done_runs = List.filter (fun r -> r.sr_stop = 0) recs in
          if er.er_bottom && done_runs <> [] then begin
            c_stats.c_en_fail <- c_stats.c_en_fail + 1;
            add_failure "engine_core" "C" "soundness" where ("final state is bottom although concrete runs terminate; program: " ^ er.er_prog)
          end;
          let fc_vals = try Hashtbl.find eva_default_vals s.sn_id with Not_found -> List.map (fun _ -> NTop) s.sn_obs in
          List.iteri
            (fun k (name, ty) ->
              let o = List.nth er.er_obs k in
              c_stats.c_en_vars <- c_stats.c_en_vars + 1;
              let en_c = eng_nval_at_ctype ty o in
              (match en_c with Some v when nval_is_type_top ty v -> c_stats.c_en_top_vars <- c_stats.c_en_top_vars + 1 | _ -> ());
              record_prec c_prec en_c (List.nth fc_vals k);
              let reported = ref false in
              List.iter
                (fun r ->
                  let c = conc_of_bits ty (List.nth r.sr_obs k) in
                  c_stats.c_en_checks <- c_stats.c_en_checks + 1;
                  if (not (er.er_bottom || eng_mem ty o c)) && not !reported then begin
                    reported := true;
                    c_stats.c_en_fail <- c_stats.c_en_fail + 1;
                    add_failure "engine_core" "C" "soundness" where
                      (p "inputs %s: %s = %s not in %s (signed reading %b); program: %s" r.sr_inputs name (pp_conc c) (pp_nval o.eo_val) o.eo_signed er.er_prog)
                  end)
                done_runs)
            s.sn_obs)
    all

(* ------------------------------------------------------------------------ *)
(* Report                                                                   *)
(* ------------------------------------------------------------------------ *)

let take n l =
  let rec go n l acc = match l with [] -> List.rev acc | x :: r -> if n = 0 then List.rev acc else go (n - 1) r (x :: acc) in
  go n l []

(* Standalone reproducer of bug_stale_status_after_tuning_revert; run_diff.sh
   runs it with the frama-c command line below and with gcc (-DREPRO_CONCRETE)
   and the run stage reads the three outputs. *)
let repro_stale_c =
  String.concat "\n"
    [
      "/* frama-c -eva -main m1 repro_stale_status.c -then -eva-slevel 40 -then -eva-slevel 0 -then -main m2 -then -report */";
      "#ifdef REPRO_CONCRETE";
      "#include <stdio.h>";
      "static int nondet = 3;";
      "#else";
      "volatile int nondet;";
      "#endif";
      "int g;";
      "void f(int x)";
      "{";
      "    int i = x;";
      "#ifdef REPRO_CONCRETE";
      "    if (!(i != 3)) { printf(\"concrete: assertion i != 3 fails in f for x = %d\\n\", x); }";
      "#endif";
      "    /*@ assert i != 3; */";
      "    g = i;";
      "}";
      "void m1(void)";
      "{";
      "    g = 1;";
      "}";
      "void m2(void)";
      "{";
      "    int v = nondet;";
      "    if (v >= 0 && v <= 5) {";
      "        f(v);";
      "    }";
      "}";
      "#ifdef REPRO_CONCRETE";
      "int main(void) { m2(); return 0; }";
      "#endif";
      "";
    ]

let repro_stale_cmd = "frama-c -no-unicode -eva -main m1 repro_stale_status.c -then -eva-slevel 40 -then -eva-slevel 0 -then -main m2 -then -report"
let repro_stale_control_cmd = "frama-c -no-unicode -eva -main m1 repro_stale_status.c -then -main m2 -then -report"

let read_file_opt (path : string) : string list = try read_lines path with _ -> []

let excerpt (keys : string list) (lines : string list) : string =
  String.concat "\n" (take 40 (List.filter (fun l -> List.exists (contains_sub l) keys) (List.map (fun l -> String.concat " " (split_ws l)) lines)))

(* Catalogue: every entry is checked again in this run ([k_reproduced]); an
   entry that no longer reproduces makes the report "failed", so that the
   catalogue cannot silently go stale. *)
type entry = {
  k_id : string;
  k_class : string; (* known_bug | design | precondition | rejected *)
  k_category : string; (* soundness | crash | precision_defect | design | precondition | rejected *)
  k_part : string;
  k_location : string;
  k_description : string;
  k_reproducer : string;
  k_observed : string;
  k_expected : string;
  k_engine : string;
  k_engine_sound : bool;
  k_reproduced : bool;
}

let build_catalogue () : entry list =
  let al = Lazy.force fc_alarms in
  let st a s = st3_name (st3_of_fc (AS.find a s)) in
  let attempt f = match f () with s -> "returned " ^ s | exception exn -> "raised " ^ clean_exn exn in
  (* non-canonical result of combine *)
  let lhs = AS.set al.(0) AS.True AS.all in
  let c1 = AS.combine lhs AS.none in
  let obs_noncanon =
    p "set a0 True all = %s; combine (set a0 True all) none = %s: find a0 = %s, find a1 = %s, is_empty = %b, equal none = %b" (pp_fc_as lhs) (pp_fc_as c1)
      (st al.(0) c1) (st al.(1) c1) (AS.is_empty c1) (AS.equal c1 AS.none)
  in
  let rep_noncanon = (not (AS.is_empty c1)) && (not (AS.equal c1 AS.none)) && Array.for_all (fun x -> x = T3) (fc_vec c1) in
  let e1 = E.api_as_combine (E.api_as_set en_keys.(0) E.STTrue E.api_as_all) E.api_as_none in
  let eng_noncanon = p "api_as_combine (api_as_set k0 True api_as_all) api_as_none = %s, api_as_is_empty = %b" (pp_en_as e1) (E.api_as_is_empty e1) in
  (* fatal error of combine *)
  let obs_fatal = attempt (fun () -> pp_fc_as (AS.combine (AS.set al.(0) AS.False AS.none) (AS.set al.(0) AS.True AS.all))) in
  let eng_fatal = pp_en_as (E.api_as_combine (E.api_as_set en_keys.(0) E.STFalse E.api_as_none) (E.api_as_set en_keys.(0) E.STTrue E.api_as_all)) in
  (* iter and fold on AllBut *)
  let obs_iter = attempt (fun () -> AS.iter (fun _ _ -> ()) AS.all; "unit") in
  let obs_fold = attempt (fun () -> string_of_int (AS.fold (fun _ _ n -> n + 1) 0 AS.all)) in
  (* stale property status: outputs of the standalone command lines *)
  let bug_lines = read_file_opt (Filename.concat gen_dir "repro_stale_status.txt") in
  let ctl_lines = read_file_opt (Filename.concat gen_dir "repro_stale_status_control.txt") in
  let conc_lines = read_file_opt (Filename.concat gen_dir "repro_stale_status_concrete.txt") in
  let has lines sub = List.exists (fun l -> contains_sub l sub) lines in
  let rep_stale =
    has bug_lines "assertion got status unknown" && has bug_lines "Locally valid, but unreachable" && (not (has ctl_lines "Locally valid"))
    && has ctl_lines "tried with Eva" && has conc_lines "assertion i != 3 fails"
  in
  let keys = [ "Analyzing"; "repro_stale_status.c"; "Assertions "; "Locally valid"; "Eva (v"; "with Eva"; "Unreachable"; "Dead property" ] in
  let c_total = c_stats.c_fc_value + c_stats.c_fc_reach + c_stats.c_fc_missed_alarm + c_stats.c_fc_assert + c_stats.c_fc_crash in
  [
    {
      k_id = "bug_stale_status_after_tuning_revert";
      k_class = "known_bug";
      k_category = "soundness";
      k_part = "C";
      k_location =
        "src/kernel/services/ast_data/property_status.ml:65 (Emitter_with_properties.hash is the structural hash of the usable emitter, a record with the mutable fields used and version) together with src/kernel/services/plugin_entry_points/emitter.ml:266-295 and 334-346 (update_parameter returns an earlier usable emitter when a tuning parameter is set back to a value it had, and register_tuning_parameter then assigns it a new version); these line numbers are those of a local Frama-C source checkout (HEAD 6c188cdf51, a development branch on top of upstream master) and were not compared with the 34.0~beta sources; the cause was found by reading that source and the -kernel-msg-key emitter:clear,prop-status:emit traces of the reproducer, and is not confirmed by a patch";
      k_description =
        "After a tuning parameter of Eva (here -eva-slevel) is set back to a value it had during an earlier analysis, the statuses emitted by that earlier analysis are stored under a key whose hash has changed. They are neither replaced by later emissions nor removed when a correctness parameter (here -main) changes. An assertion that was dead code in the earlier analysis keeps the status 'valid, but unreachable' although the last analysis reaches it, reports 'assertion got status unknown' in its own log, and the assertion fails concretely. Eva's own summary of the last analysis counts the assertion as valid. Found by Part C of this probe: when the probe ran the configurations in an order that set -eva-slevel back to 0, 325 concretely failing assertions of the generated snippets had the status valid (seed 42); with the order used now (no parameter ever set back) there is none.";
      k_reproducer = repro_stale_cmd ^ "\n--- repro_stale_status.c ---\n" ^ repro_stale_c;
      k_observed = excerpt keys bug_lines;
      k_expected = "the same file with '" ^ repro_stale_control_cmd ^ "' (no -eva-slevel round trip): " ^ excerpt [ "Assertion"; "with Eva"; "Assertions " ] ctl_lines ^ "\nconcrete run (gcc -DREPRO_CONCRETE): " ^ String.concat " " conc_lines;
      k_engine = "not applicable: api_analyze is a pure function of the program and the abstract state; Engine_core keeps no property status between analyses";
      k_engine_sound = true;
      k_reproduced = rep_stale;
    };
    {
      k_id = "bug_alarmset_combine_noncanonical";
      k_class = "known_bug";
      k_category = "precision_defect";
      k_part = "A";
      k_location =
        "plugins/eva/src/alarmset.ml:124-128 (merge: with ~combine:true a binding present in one map only is returned as is, without the normalisation 'return' that drops bindings equal to the default status), observed through is_empty (lines 72-74) and equal (lines 65-68), both structural";
      k_description =
        "Alarmset.combine can return a closed map (Just) with an alarm explicitly bound to True, its default status. Such a set can denote the same statuses as none for every alarm, but is_empty is false and equal with none is false, while alarmset.mli (lines 56-57) documents is_empty by the statuses ('Is there an assertion with a non True status ?'). The operand AllBut {a -> True} is built by the exported 'set a True all'. Shown on the Alarmset API only; no analysis in parts B and C was found to depend on it.";
      k_reproducer = "Eva__Alarmset: let s = combine (set a True all) none in (find a s, is_empty s, equal s none), with a = Alarms.Division_by_zero (zero)";
      k_observed = obs_noncanon;
      k_expected = "combine (set a True all) none = none (is_empty true, equal none true)";
      k_engine = eng_noncanon;
      k_engine_sound = E.api_as_is_empty e1 && en_wf e1;
      k_reproduced = rep_noncanon && attributed "bug_alarmset_combine_noncanonical" > 0;
    };
    {
      k_id = "design_alarmset_combine_is_not_a_meet";
      k_class = "design";
      k_category = "design";
      k_part = "A";
      k_location = "plugins/eva/src/alarmset.ml:99-111 (comment of merge) and 145-153 (combine)";
      k_description =
        "combine is documented for two maps produced in the same state for different expressions: a binding present on one side only is kept without looking at the default status of the other side. It is therefore not the meet computed by inter: on maps that have no meet (inter answers Inconsistent) combine still returns a map whenever the conflict involves a default status. The verified as_combine is total as well and answers Unknown on a conflict.";
      k_reproducer = "all pairs of the Part A pool and seeded random terms, combine against inter and against the reference meet";
      k_observed =
        p "combine returned a value on %d cases whose operands have no meet (first: %s); combine and inter differ on %d of the law checks where inter is defined"
          !a_combine_conflict_fc !a_combine_conflict_fc_sample a_stats.a_combine_vs_inter_fc;
      k_expected = "documented behaviour";
      k_engine = p "api_as_combine returned a value on %d such cases (first: %s); differs from api_as_inter on %d law checks" !a_combine_conflict_en !a_combine_conflict_en_sample a_stats.a_combine_vs_inter_en;
      k_engine_sound = true;
      k_reproduced = !a_combine_conflict_fc > 0;
    };
    {
      k_id = "design_alarmset_combine_closes_open_maps";
      k_class = "design";
      k_category = "design";
      k_part = "A";
      k_location = "plugins/eva/src/alarmset.ml:112-132 (merge: the default status of the result is merge_status of the two defaults, also with ~combine:true) and alarmset.mli:64-68 (contract of combine)";
      k_description =
        "combine of an open map (AllBut, unbound alarms Unknown) with a closed map (Just, unbound alarms True) is closed: every alarm bound in neither map becomes True. This is the meet of the two maps when each is read as a statement about all alarms (alarmset.mli:18-23), and it is what the reference model of this probe and the verified as_combine (theorem as_combine_sound) compute. Read per expression, as in the contract of combine ('a sound alarm map for both evaluations of e1 and e2'), the Unknown default of the open operand is lost; whether an open map produced by a domain query (Alarmset.all) can reach combine with a closed map inside an analysis was not established. API-level observation only; no event of parts B and C is attributed to it.";
      k_reproducer = "Eva__Alarmset: combine all none, then find on an alarm bound in neither map";
      k_observed = (let c = AS.combine AS.all AS.none in p "combine all none = %s; find a6 (bound nowhere) = %s; is_empty = %b" (pp_fc_as c) (st al.(n_alarms) c) (AS.is_empty c));
      k_expected = "documented reading of closed maps; not classified as a defect";
      k_engine = (let c = E.api_as_combine E.api_as_all E.api_as_none in p "api_as_combine api_as_all api_as_none = %s (same behaviour)" (pp_en_as c));
      k_engine_sound = true;
      k_reproduced = AS.is_empty (AS.combine AS.all AS.none) = E.api_as_is_empty (E.api_as_combine E.api_as_all E.api_as_none);
    };
    {
      k_id = "design_alarmset_structural_equal_is_empty";
      k_class = "design";
      k_category = "design";
      k_part = "A";
      k_location = "plugins/eva/src/alarmset.ml:65-74 (equal, is_empty)";
      k_description =
        "equal and is_empty compare the maps structurally. They agree with the statuses given by find exactly on canonical maps; set, singleton, union and inter only build canonical maps (no case found otherwise), so the only disagreements are the results of combine catalogued as bug_alarmset_combine_noncanonical.";
      k_reproducer = "every Part A case: is_empty and equal none against find on the whole universe";
      k_observed =
        p "%d results with find = True for every alarm and is_empty false (%d with equal none false); all of them carry an explicit default binding produced by combine" a_stats.a_fc_is_empty_false
          a_stats.a_fc_equal_false;
      k_expected = "documented behaviour on canonical maps";
      k_engine = p "api_as_is_empty agrees with api_as_find on every case (%d law failures); every result is canonical (%d wf failures)" a_stats.a_en_law a_stats.a_en_wf;
      k_engine_sound = a_stats.a_en_law = 0 && a_stats.a_en_wf = 0;
      k_reproduced = a_stats.a_fc_is_empty_false = attributed "bug_alarmset_combine_noncanonical";
    };
    {
      k_id = "precond_alarmset_combine_inconsistent";
      k_class = "precondition";
      k_category = "precondition";
      k_part = "A";
      k_location = "plugins/eva/src/alarmset.ml:145-153 (combine: Self.fatal 'Inconsistent combination of two alarm maps')";
      k_description =
        "combine aborts with a fatal error when both maps bind one alarm explicitly, to True on one side and to False on the other. The comment of combine states the precondition (both maps come from the same state, so their statuses are consistent).";
      k_reproducer = "Eva__Alarmset: combine (set a False none) (set a True all)";
      k_observed = obs_fatal;
      k_expected = "documented precondition; no analysis of parts B and C raised it";
      k_engine = "api_as_combine on the same maps = " ^ eng_fatal;
      k_engine_sound = true;
      k_reproduced = has_prefix "raised" obs_fatal && attributed "precond_alarmset_combine_inconsistent" > 0;
    };
    {
      k_id = "precond_alarmset_iter_fold_all_but";
      k_class = "precondition";
      k_category = "precondition";
      k_part = "A";
      k_location = "plugins/eva/src/alarmset.ml:155-161 (iter, fold: 'AllBut _ -> assert false')";
      k_description =
        "iter and fold are only defined on Just maps and fail an assertion on AllBut maps. alarmset.mli (lines 85-86) states no precondition for them: an implicit precondition of an internal module, classified here rather than as a crash because no analysis of parts B and C reaches it.";
      k_reproducer = "Eva__Alarmset: iter (fun _ _ -> ()) all; fold (fun _ _ n -> n + 1) 0 all";
      k_observed = p "iter: %s; fold: %s" obs_iter obs_fold;
      k_expected = "documented precondition";
      k_engine = p "api_alarm_list api_as_all has %d bindings and api_alarm_is_all_but api_as_all = %b (total functions)" (List.length (E.api_alarm_list E.api_as_all)) (E.api_alarm_is_all_but E.api_as_all);
      k_engine_sound = true;
      k_reproduced = has_prefix "raised" obs_iter && has_prefix "raised" obs_fold;
    };
    {
      k_id = "design_eva_pointer_arithmetic_alarm_is_optional";
      k_class = "design";
      k_category = "design";
      k_part = "C";
      k_location = "kernel option -warn-invalid-pointer (off by default)";
      k_description =
        "Without -warn-invalid-pointer Eva emits no alarm when pointer arithmetic leaves the bounds of an object and the pointer is not dereferenced: 63 'undefined behaviour without alarm' events of the mem_ptr snippets in a run of this probe with the default options (seed 42). The probe now passes -warn-invalid-pointer, so that the undefined behaviours the concrete driver stops on are all alarm classes of the analysis.";
      k_reproducer = "mem_ptr snippets: q = &arr[a]; q = q + b; with a + b outside [0, length]";
      k_observed = p "with -warn-invalid-pointer (this run): %d undefined behaviours without alarm" c_stats.c_fc_missed_alarm;
      k_expected = "documented option";
      k_engine = "the mini-AST analysis raises no alarm for pointer arithmetic either; out-of-bounds runs are not checked against it (they stop before the observation)";
      k_engine_sound = true;
      k_reproduced = K.Kernel.InvalidPointer.get ();
    };
    {
      k_id = "cand_alarmset_union_inter_unsound";
      k_class = "rejected";
      k_category = "rejected";
      k_part = "A";
      k_location = "plugins/eva/src/alarmset.ml:112-143 (merge, union, inter)";
      k_description = "Candidate: union, inter, set, singleton or find give a status that is not implied by the reference model, or break commutativity, associativity or idempotence. Not observed.";
      k_reproducer = "all pairs of the Part A pool and seeded random terms";
      k_observed = p "%d cases: %d soundness failures, %d law failures, %d unattributed exceptions" a_stats.a_cases a_stats.a_fc_sound a_stats.a_fc_law (a_stats.a_fc_crash - a_stats.a_fc_fatal_combine);
      k_expected = "no failure";
      k_engine = p "%d soundness failures, %d law failures, %d exceptions" a_stats.a_en_sound a_stats.a_en_law a_stats.a_en_crash;
      k_engine_sound = a_stats.a_en_sound = 0;
      k_reproduced = true;
    };
    {
      k_id = "cand_eva_transfer_functions_on_snippets";
      k_class = "rejected";
      k_category = "rejected";
      k_part = "C";
      k_location = "plugins/eva/src/engine (transfer_stmt.ml, evaluation.ml, partitioned dataflow), plugins/eva/src/values";
      k_description =
        "Candidates of the three hunted classes: backward reduction on guards (mixed signed and unsigned comparisons, floating-point NaN and signed zeros, !e, && and ||), loop widening and narrowing (off-by-one, unsigned wrap-around, reachability after the loop), assignments and alarms (x = x / y, a[i] = e, uninitialized reads, pointer arithmetic, byte access, aliasing writes). No concrete value outside a final abstract value, no concretely reached statement marked dead, no undefined behaviour without alarm, no proved failing assertion, no crash, in any of the three configurations.";
      k_reproducer = "the generated snippets (seeded) and the hand-written ones, each analyzed under every configuration";
      k_observed =
        p "%d checks on %d concrete runs of %d snippets: %d unexplained value (%d attributed to cross-stage bug_fval_backward_cast #4), %d reachability, %d missed alarm, %d proved failing assertion, %d crash"
          c_stats.c_fc_checks c_stats.c_runs c_stats.c_snippets c_stats.c_fc_value c_stats.c_fc_value_bug_fval_backward_cast
          c_stats.c_fc_reach c_stats.c_fc_missed_alarm c_stats.c_fc_assert c_stats.c_fc_crash;
      k_expected = "no failure";
      k_engine = p "%d snippets analyzed, %d checks, %d soundness failures, %d crashes" c_stats.c_en_analyzed c_stats.c_en_checks c_stats.c_en_fail c_stats.c_en_crash;
      k_engine_sound = c_stats.c_en_fail = 0;
      k_reproduced = c_total = 0;
    };
    {
      k_id = "cand_eva_oracle_programs";
      k_class = "rejected";
      k_category = "rejected";
      k_part = "B";
      k_location = "plugins/eva (whole analysis)";
      k_description = "Candidate: a concrete record of the C99 engine oracle outside Eva's final values. Not observed in any configuration.";
      k_reproducer = "the 92 oracle programs from eva_main_<id> with the declared input ranges";
      k_observed = p "%d checks in the default configuration and %d in the two others: %d failures, %d crashes" b_stats.b_fc_checks b_stats.b_extra_fc_checks b_stats.b_fc_fail b_stats.b_fc_crash;
      k_expected = "no failure";
      k_engine = p "%d programs analyzed, %d checks, %d soundness failures, %d crashes" b_stats.b_en_analyzed b_stats.b_en_checks b_stats.b_en_fail b_stats.b_en_crash;
      k_engine_sound = b_stats.b_en_fail = 0;
      k_reproduced = b_stats.b_fc_fail = 0 && b_stats.b_fc_crash = 0;
    };
  ]

let run_gen () : unit =
  let oracle = match oracle_c_path with Some pth -> pth | None -> failwith "DIFF_ORACLE_C is not set" in
  let progs = parse_oracle_source oracle in
  write_file (Filename.concat gen_dir "eva_harness.c") (gen_oracle_harness progs);
  write_file (Filename.concat gen_dir "repro_stale_status.c") repro_stale_c;
  let text, all = generate_snippets () in
  write_file (Filename.concat gen_dir "snippets.c") text;
  Printf.printf "[diff] stage gen: %d oracle programs, %d snippets (%d lines)\n%!" (List.length progs) (List.length all) (!gline - 1)

let run_main () : unit =
  let t0 = Unix.gettimeofday () in
  let oracle = match oracle_c_path with Some pth -> pth | None -> failwith "DIFF_ORACLE_C is not set" in
  let progs = parse_oracle_source oracle in
  let _, all = generate_snippets () in
  let otruth, n_orecs = match c99_oracle_path with Some pth -> load_oracle_truth pth | None -> failwith "C99_ORACLE_FILE is not set" in
  let struth, n_srecs = match snippet_truth_path with Some pth -> load_snippet_truth pth | None -> failwith "DIFF_SNIPPET_TRUTH is not set" in
  run_part_a ();
  part_c_counts all struth;
  List.iter
    (fun cfg ->
      part_b_eva cfg progs otruth;
      part_c_eva cfg all struth)
    eva_configs;
  part_b_engine progs otruth;
  part_c_engine all struth;
  let catalogue = build_catalogue () in
  let fails = List.rev !failures in
  let en_fails = List.filter (fun f -> f.f_track = "engine_core") fails in
  let fc_fails = List.filter (fun f -> f.f_track = "framac") fails in
  let unreproduced = List.filter (fun e -> not e.k_reproduced) catalogue in
  let passed = en_fails = [] && fc_fails = [] && unreproduced = [] in
  List.iter (fun e -> prerr_endline (p "[diff] catalogued entry %s did not reproduce in this run: %s" e.k_id e.k_observed)) unreproduced;
  let kind_count part kind = List.length (List.filter (fun f -> f.f_track = "framac" && f.f_part = part && f.f_kind = kind) fails) in
  let json_entry e =
    J.obj
      [
        ("bug_id", J.str e.k_id); ("class", J.str e.k_class); ("category", J.str e.k_category); ("part", J.str e.k_part);
        ("location", J.str e.k_location); ("description", J.str e.k_description); ("reproducer", J.str e.k_reproducer);
        ("framac_out", J.str e.k_observed); ("expected", J.str e.k_expected); ("engine_core_out", J.str e.k_engine);
        ("engine_core_sound", J.bool e.k_engine_sound); ("reproduced_live", J.bool e.k_reproduced); ("attributed_events", J.int (attributed e.k_id));
      ]
  in
  let entries cls = J.list (List.map json_entry (List.filter (fun e -> e.k_class = cls) catalogue)) in
  let kernel_options =
    J.obj
      [
        ("warn_signed_overflow", J.bool (K.Kernel.SignedOverflow.get ()));
        ("warn_unsigned_overflow", J.bool (K.Kernel.UnsignedOverflow.get ()));
        ("warn_signed_downcast", J.bool (K.Kernel.SignedDowncast.get ()));
        ("warn_unsigned_downcast", J.bool (K.Kernel.UnsignedDowncast.get ()));
        ("warn_left_shift_negative", J.bool (K.Kernel.LeftShiftNegative.get ()));
        ("warn_right_shift_negative", J.bool (K.Kernel.RightShiftNegative.get ()));
        ("warn_invalid_pointer", J.bool (K.Kernel.InvalidPointer.get ()));
        ("warn_special_float", J.str (K.Kernel.SpecialFloat.get ()));
      ]
  in
  let report =
    [
      ("schema_version", J.int 1);
      ("status", J.str (if passed then "passed" else "failed"));
      ("passed", J.bool passed);
      ("frama_c_version", J.str K.System_config.Version.id);
      ("ocaml_version", J.str Sys.ocaml_version);
      ("seed", J.int seed);
      ("random_cases", J.int random_cases);
      ("elapsed_seconds", J.float (Unix.gettimeofday () -. t0));
      ( "config",
        J.obj
          [
            ( "eva_configurations",
              J.list
                (List.map
                   (fun c -> J.obj [ ("name", J.str c.c_name); ("slevel", J.int c.c_slevel); ("domains", J.list (List.map J.str ("cvalue" :: c.c_domains))) ])
                   eva_configs) );
            ("eva_analyses", J.int !eva_analyses);
            ("kernel_options", kernel_options);
            ( "engine_core",
              J.obj
                [
                  ("widening_fuel", J.int engine_wfuel); ("narrowing_fuel", J.int engine_nfuel); ("timeout_seconds", J.int engine_timeout);
                  ("widening_hints", J.str "bounds of the 8/16/32/64-bit integer types, and every integer constant of the program with its neighbours");
                  ("exit_state", J.str "join of the normal and return outcomes of api_analyze");
                  ("api_exported_ops", J.str (Z.to_string E.api_exported_ops));
                ] );
            ("ground_truth_compilers", J.str "gcc and clang, -O2 and -O0, bit-for-bit equal outputs");
            ("snippet_sanitizers", J.str (match Sys.getenv_opt "DIFF_SANITIZERS" with Some s -> s | None -> "not recorded"));
          ] );
      ("oracle", J.obj [ ("programs", J.int (List.length progs)); ("records", J.int n_orecs); ("snippets", J.int (List.length all)); ("snippet_records", J.int n_srecs) ]);
      ( "part_a_alarmset",
        J.obj
          [
            ("cases", J.int a_stats.a_cases);
            ("cases_without_meet", J.int a_stats.a_inconsistent);
            ( "engine_core",
              J.obj
                [
                  ("wf_failures", J.int a_stats.a_en_wf); ("soundness_failures", J.int a_stats.a_en_sound); ("crashes", J.int a_stats.a_en_crash);
                  ("law_failures", J.int a_stats.a_en_law); ("combine_differs_from_inter", J.int a_stats.a_combine_vs_inter_en);
                  ("combine_values_on_maps_without_meet", J.int !a_combine_conflict_en); ("combine_on_maps_without_meet_sample", J.str !a_combine_conflict_en_sample);
                ] );
            ( "framac",
              J.obj
                [
                  ("soundness_failures", J.int a_stats.a_fc_sound); ("crashes", J.int (a_stats.a_fc_crash - a_stats.a_fc_fatal_combine));
                  ("exceptions", J.int a_stats.a_fc_crash);
                  ("exceptions_attributed_to_precond_alarmset_combine_inconsistent", J.int a_stats.a_fc_fatal_combine);
                  ("precision_defects_attributed_to_bug_alarmset_combine_noncanonical", J.int (attributed "bug_alarmset_combine_noncanonical"));
                  ("law_failures", J.int a_stats.a_fc_law);
                  ("noncanonical_results", J.int a_stats.a_fc_noncanonical); ("is_empty_false_on_all_true_set", J.int a_stats.a_fc_is_empty_false);
                  ("equal_none_false_on_all_true_set", J.int a_stats.a_fc_equal_false); ("combine_differs_from_inter", J.int a_stats.a_combine_vs_inter_fc);
                  ("combine_values_on_maps_without_meet", J.int !a_combine_conflict_fc); ("combine_on_maps_without_meet_sample", J.str !a_combine_conflict_fc_sample);
                ] );
            ( "precision",
              J.obj
                [
                  ("equal", J.int a_stats.a_eq); ("engine_core_tighter", J.int a_stats.a_en_tighter); ("framac_tighter", J.int a_stats.a_fc_tighter);
                  ("incomparable", J.int a_stats.a_incomparable);
                ] );
          ] );
      ( "part_b_oracle_programs",
        J.obj
          [
            ("programs", J.int b_stats.b_programs);
            ("records", J.int b_stats.b_records);
            ( "framac",
              J.obj
                [
                  ("checks", J.int b_stats.b_fc_checks); ("checks_other_configurations", J.int b_stats.b_extra_fc_checks);
                  ("soundness_failures", J.int b_stats.b_fc_fail); ("crashes", J.int b_stats.b_fc_crash); ("alarms", J.int b_stats.b_fc_alarms);
                  ("programs_with_alarms", J.int b_stats.b_fc_programs_with_alarms); ("observed_variables_without_information", J.int b_stats.b_fc_top_vars);
                ] );
            ( "engine_core",
              J.obj
                [
                  ("analyzed", J.int b_stats.b_en_analyzed); ("skipped", J.int (List.length b_stats.b_skipped)); ("checks", J.int b_stats.b_en_checks);
                  ("soundness_failures", J.int b_stats.b_en_fail); ("crashes", J.int b_stats.b_en_crash); ("timeouts", J.int b_stats.b_en_timeout);
                  ("alarms", J.int b_stats.b_en_alarms); ("programs_with_alarms", J.int b_stats.b_en_programs_with_alarms);
                  ("programs_with_all_but_alarm_set", J.int b_stats.b_en_allbut); ("observed_variables", J.int b_stats.b_en_vars);
                  ("observed_variables_top", J.int b_stats.b_en_top_vars);
                  ( "top_reasons",
                    J.obj
                      [
                        ("whole_state_top", J.int b_stats.b_en_top_state); ("floating_point_variable", J.int b_stats.b_en_top_float);
                        ("unbound_temporary", J.int b_stats.b_en_top_unbound);
                        ("integer_temporary_bound_to_top_value", J.int !b_en_top_value);
                        ( "integer_interval_equal_to_the_type_range",
                          J.int (b_stats.b_en_top_vars - b_stats.b_en_top_state - b_stats.b_en_top_float - b_stats.b_en_top_unbound - !b_en_top_value) );
                      ] );
                ] );
            ("alarm_note", J.str "no oracle run has undefined behaviour, so every alarm counted here is a false alarm");
            ("precision", json_prec b_prec_total);
            ("precision_by_group", J.obj (List.map (fun (g, q) -> (g, json_prec q)) !b_prec_groups));
            ( "skipped_programs",
              J.list (List.map (fun (id, name, reason) -> J.obj [ ("id", J.int id); ("name", J.str name); ("reason", J.str reason) ]) (List.sort compare b_stats.b_skipped)) );
            ("values", J.list (List.map J.str (List.rev !b_rows)));
          ] );
      ( "part_c_snippets",
        J.obj
          [
            ("snippets", J.int c_stats.c_snippets);
            ("families", J.obj (List.map (fun (k, n) -> (k, J.int n)) (List.sort compare !c_families)));
            ("runs", J.int c_stats.c_runs);
            ("runs_stopped_before_undefined_behaviour", J.int c_stats.c_runs_ub);
            ("runs_stopped_at_failing_assertion", J.int c_stats.c_runs_assert);
            ("runs_stopped_by_step_limit", J.int c_stats.c_runs_fuel);
            ( "framac",
              J.obj
                [
                  ("checks", J.int c_stats.c_fc_checks); ("value_failures", J.int c_stats.c_fc_value);
                  ("value_failures_attributed_to_bug_fval_backward_cast", J.int c_stats.c_fc_value_bug_fval_backward_cast);
                  ("reachability_failures", J.int c_stats.c_fc_reach);
                  ("missed_alarms", J.int c_stats.c_fc_missed_alarm); ("proved_failing_assertions", J.int c_stats.c_fc_assert);
                  ("soundness_failures", J.int (kind_count "C" "value" + kind_count "C" "reach" + kind_count "C" "missed_alarm" + kind_count "C" "assert_true"));
                  ("crashes", J.int c_stats.c_fc_crash);
                ] );
            ( "engine_core",
              J.obj
                [
                  ("analyzed", J.int c_stats.c_en_analyzed);
                  ("skipped", J.obj (List.map (fun (k, n) -> (k, J.int n)) (List.sort compare c_stats.c_en_skipped)));
                  ("checks", J.int c_stats.c_en_checks); ("soundness_failures", J.int c_stats.c_en_fail); ("crashes", J.int c_stats.c_en_crash);
                  ("timeouts", J.int c_stats.c_en_timeout); ("observed_variables", J.int c_stats.c_en_vars); ("observed_variables_top", J.int c_stats.c_en_top_vars);
                ] );
            ("precision", json_prec c_prec);
          ] );
      ("known_bugs", entries "known_bug");
      ("design_assumptions", entries "design");
      ("documented_preconditions", entries "precondition");
      ("rejected_candidates", entries "rejected");
      ("engine_core_failure_samples", J.list (List.map json_failure (take 40 en_fails)));
      ("framac_unexplained_samples", J.list (List.map json_failure (take 40 fc_fails)));
    ]
  in
  let json = J.obj report in
  (match out_path with Some pth -> write_file pth (json ^ "\n") | None -> print_endline json);
  let summary =
    p "[diff] A: %d cases, engine wf/sound/crash/law %d/%d/%d/%d, framac sound/crash/noncanonical %d/%d/%d\n[diff] B: %d programs, %d records, eva checks %d fail %d crash %d alarms %d; engine analyzed %d checks %d fail %d crash %d skipped %d top vars %d/%d\n[diff] C: %d snippets, %d runs, eva checks %d value %d reach %d missed %d assert %d crash %d; engine analyzed %d checks %d fail %d crash %d\n"
      a_stats.a_cases a_stats.a_en_wf a_stats.a_en_sound a_stats.a_en_crash a_stats.a_en_law a_stats.a_fc_sound a_stats.a_fc_crash a_stats.a_fc_noncanonical
      b_stats.b_programs b_stats.b_records b_stats.b_fc_checks b_stats.b_fc_fail b_stats.b_fc_crash b_stats.b_fc_alarms b_stats.b_en_analyzed b_stats.b_en_checks
      b_stats.b_en_fail b_stats.b_en_crash (List.length b_stats.b_skipped) b_stats.b_en_top_vars b_stats.b_en_vars c_stats.c_snippets c_stats.c_runs
      c_stats.c_fc_checks c_stats.c_fc_value c_stats.c_fc_reach c_stats.c_fc_missed_alarm c_stats.c_fc_assert c_stats.c_fc_crash c_stats.c_en_analyzed
      c_stats.c_en_checks c_stats.c_en_fail c_stats.c_en_crash
  in
  prerr_string summary;
  prerr_endline
    (p "[diff] precision B (engine tighter/equal/eva tighter/incomparable/not compared): %d/%d/%d/%d/%d; engine alarms %d, eva alarms %d; catalogue: %d entries, %d not reproduced"
       b_prec_total.pr_engine b_prec_total.pr_equal b_prec_total.pr_framac b_prec_total.pr_incomparable b_prec_total.pr_skipped b_stats.b_en_alarms b_stats.b_fc_alarms
       (List.length catalogue) (List.length unreproduced));
  List.iter (fun (id, (n, w)) -> prerr_endline (p "[diff] attributed to %s: %d (first: %s)" id n w)) (List.sort compare !attributions);
  List.iter
    (fun part ->
      List.iter
        (fun f -> prerr_endline (p "[diff] FAIL %s %s %s %s: %s" f.f_track f.f_part f.f_kind f.f_where f.f_detail))
        (take 70 (List.filter (fun f -> f.f_part = part) fails)))
    [ "A"; "B"; "C" ];
  if not passed then exit 1

let run () = if stage = "gen" then run_gen () else run_main ()
let () = K.Boot.Main.extend run
