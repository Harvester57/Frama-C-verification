(* Differential probe for the multidim domain of Frama-C 34.0~beta
   (plugins/eva/src/domains/multidim/) and for the verified Multidim_core
   extraction (rocq/extracted/multidim_core_rocq.ml).

   Ground truth is always a real C execution:
     A. the C99 multidim oracle built four ways (gcc/clang, -O2/-O0) by
        run_diff.sh, byte-identical outputs required, plus sanitizer builds;
     B. live `frama-c -eva -eva-domains multidim` on the oracle programs:
        every snapshot and final value printed by the oracle must lie in the
        set Frama-C reports at the same program point (Frama_C_show_each),
        without and with -eva-multidim-disjunctive-invariants, for several
        -eva-multidim-segment-limit and -eva-slevel values, each paired with
        a control run without the domain;
     D. direct calls of the extracted Multidim_core on generated inputs: a
        concrete memory (arrays of integers, arrays of structs) and a
        concrete environment are carried along every abstract operation, and
        the concretization of the abstract memory is recomputed by an
        executable checker after each step; algebraic laws; model-level
        replays of the catalogued defects that lie inside the modelled core;
     E. the extracted Multidim_core, registered by this plug-in as the Eva
        domain "multidim-core", run by Eva on the oracle programs and on the
        reproducers and checked against the same concrete records.
   The catalogue replays the ten live defects found by the hunt on the
   reproducers of live/.

   The plug-in has two stages, selected by DIFF_STAGE (see run_diff.sh):
     gen    writes oracle_harness.c and runs.txt (one frama-c run per line);
     check  reads the concrete outputs and the frama-c logs, runs Part D,
            and writes the JSON report (DIFF_OUT).
   Without DIFF_STAGE the plug-in only registers the domain multidim-core.

   The report is "passed" when the four-way oracle agreed, Multidim_core
   shows no soundness or crash failure (Parts D and E), every catalogued
   live defect still reproduces, and every live discrepancy of Part B that
   the control run does not show is attributed to a catalogued defect. *)

module K = Frama_c_kernel

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON, text helpers                                  *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> ( try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 600
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "none"
let oracle_c_path = Sys.getenv_opt "DIFF_ORACLE_C"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let batch_timeout = getenv_int "DIFF_BATCH_TIMEOUT" 900
let single_timeout = getenv_int "DIFF_SINGLE_TIMEOUT" 120

(* Self-test of the comparison: DIFF_MUTATE=<k> adds k to every concrete value
   before it is compared, so a non-zero k must produce value failures in every
   run, control runs included. Never set in a normal run. *)
let mutate = Z.of_int (getenv_int "DIFF_MUTATE" 0)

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
  let list items = "[" ^ String.concat "," items ^ "]"
  let obj fields = "{" ^ String.concat "," (List.map (fun (k, v) -> p "%s:%s" (str k) v) fields) ^ "}"
  let opt f = function None -> "null" | Some x -> f x
end

let read_lines path =
  let ic = open_in_bin path in
  let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> List.rev acc in
  let l = go [] in
  close_in ic;
  l

let read_lines_opt path = if Sys.file_exists path then read_lines path else []

let write_file path contents =
  let oc = open_out_bin path in
  output_string oc contents;
  close_out oc

let starts_with pre s = String.length s >= String.length pre && String.sub s 0 (String.length pre) = pre

let find_sub (s : string) (sub : string) (from : int) : int =
  let n = String.length s and m = String.length sub in
  let rec go i = if i + m > n then -1 else if String.sub s i m = sub then i else go (i + 1) in
  if m = 0 then from else go from

let contains s sub = find_sub s sub 0 >= 0

let collapse_ws (s : string) : string =
  let buf = Buffer.create (String.length s) in
  let prev = ref true in
  String.iter
    (fun c ->
      if c = ' ' || c = '\t' || c = '\n' || c = '\r' then begin
        if not !prev then Buffer.add_char buf ' ';
        prev := true
      end
      else begin
        Buffer.add_char buf c;
        prev := false
      end)
    s;
  String.trim (Buffer.contents buf)

let words s = List.filter (fun w -> w <> "") (String.split_on_char ' ' (collapse_ws s))
let take n l = List.filteri (fun i _ -> i < n) l
let cut n s = if String.length s <= n then s else String.sub s 0 n ^ "..."

(* ------------------------------------------------------------------------ *)
(* Value sets printed by Frama-C                                            *)
(* ------------------------------------------------------------------------ *)

type aset =
  | Top (* garbled mix, several bases, or a form this parser does not know *)
  | Bot
  | Fin of Z.t list
  | Itv of Z.t option * Z.t option * Z.t * Z.t (* lo, hi, remainder, modulus *)
  | Ptr of string * aset (* one base and its byte offsets *)

let unparsed_values = ref 0

(* split on ';' outside braces and brackets *)
let split_top (s : string) : string list =
  let parts = ref [] and cur = Buffer.create 32 and depth = ref 0 in
  String.iter
    (fun c ->
      if c = '{' || c = '[' then incr depth;
      if c = '}' || c = ']' then decr depth;
      if c = ';' && !depth = 0 then begin
        parts := Buffer.contents cur :: !parts;
        Buffer.clear cur
      end
      else Buffer.add_char cur c)
    s;
  List.rev (Buffer.contents cur :: !parts)

let rec parse_aset (s : string) : aset =
  let s = String.trim s in
  let n = String.length s in
  let unknown () =
    incr unparsed_values;
    Top
  in
  if n = 0 then unknown ()
  else if s = "BOTTOM" then Bot
  else if n >= 4 && starts_with "{{" s && String.sub s (n - 2) 2 = "}}" then begin
    let inner = String.trim (String.sub s 2 (n - 4)) in
    if contains inner "garbled" || contains inner "ANYTHING" then Top
    else
      match split_top inner with
      | [ one ] ->
          let one = String.trim one in
          if starts_with "&" one then
            match find_sub one " + " 0 with
            | -1 -> Ptr (String.sub one 1 (String.length one - 1), Fin [ Z.zero ])
            | i -> Ptr (String.sub one 1 (i - 1), parse_aset (String.sub one (i + 3) (String.length one - i - 3)))
          else if starts_with "NULL + " one then parse_aset (String.sub one 7 (String.length one - 7))
          else unknown ()
      | _ -> Top
  end
  else if s.[0] = '{' && s.[n - 1] = '}' then begin
    let items = String.split_on_char ';' (String.sub s 1 (n - 2)) in
    try Fin (List.map (fun x -> Z.of_string (String.trim x)) items) with _ -> unknown ()
  end
  else if s.[0] = '[' then begin
    match String.index_opt s ']' with
    | None -> unknown ()
    | Some rb -> (
        let body = String.sub s 1 (rb - 1) in
        match find_sub body ".." 0 with
        | -1 -> unknown ()
        | d -> (
            let bound t = if String.trim t = "--" then None else Some (Z.of_string (String.trim t)) in
            try
              let lo = bound (String.sub body 0 d) in
              let hi = bound (String.sub body (d + 2) (String.length body - d - 2)) in
              let rest = String.sub s (rb + 1) (n - rb - 1) in
              if rest = "" then Itv (lo, hi, Z.zero, Z.one)
              else
                match String.index_opt rest '%' with
                | Some pc when rest.[0] = ',' ->
                    let r = Z.of_string (String.trim (String.sub rest 1 (pc - 1))) in
                    let m = Z.of_string (String.trim (String.sub rest (pc + 1) (String.length rest - pc - 1))) in
                    if Z.sign m <= 0 then unknown () else Itv (lo, hi, r, m)
                | _ -> unknown ()
            with _ -> unknown ()))
  end
  else unknown ()

let rec aset_mem (v : Z.t) (a : aset) : bool =
  match a with
  | Top -> true
  | Bot -> false
  | Fin l -> List.exists (Z.equal v) l
  | Itv (lo, hi, r, m) ->
      (match lo with None -> true | Some l -> Z.leq l v)
      && (match hi with None -> true | Some h -> Z.leq v h)
      && Z.equal (Z.erem (Z.sub v r) m) Z.zero
  | Ptr (_, s) -> aset_mem v s

let rec aset_str (a : aset) : string =
  match a with
  | Top -> "top"
  | Bot -> "BOTTOM"
  | Fin l -> "{" ^ String.concat "; " (List.map Z.to_string (take 12 l)) ^ (if List.length l > 12 then "; ..." else "") ^ "}"
  | Itv (lo, hi, r, m) ->
      let b = function None -> "--" | Some x -> Z.to_string x in
      p "[%s..%s]%s" (b lo) (b hi) (if Z.equal m Z.one then "" else p ",%s%%%s" (Z.to_string r) (Z.to_string m))
  | Ptr (b, s) -> p "&%s + %s" b (aset_str s)

type hull = HBot | HTop | HRange of Z.t option * Z.t option

let rec hull_of (a : aset) : hull =
  match a with
  | Top -> HTop
  | Bot -> HBot
  | Fin [] -> HBot
  | Fin (x :: l) -> HRange (Some (List.fold_left Z.min x l), Some (List.fold_left Z.max x l))
  | Itv (lo, hi, _, _) -> HRange (lo, hi)
  | Ptr (_, s) -> hull_of s

let hull_join h1 h2 =
  match (h1, h2) with
  | HBot, h | h, HBot -> h
  | HTop, _ | _, HTop -> HTop
  | HRange (l1, u1), HRange (l2, u2) ->
      let lo = match (l1, l2) with Some a, Some b -> Some (Z.min a b) | _ -> None in
      let hi = match (u1, u2) with Some a, Some b -> Some (Z.max a b) | _ -> None in
      HRange (lo, hi)

let hull_list l = List.fold_left (fun acc a -> hull_join acc (hull_of a)) HBot l

(* -1: h1 strictly tighter, 0: equal, 1: h2 strictly tighter, 2: incomparable *)
let hull_cmp h1 h2 =
  let norm = function HTop -> HRange (None, None) | h -> h in
  match (norm h1, norm h2) with
  | HBot, HBot -> 0
  | HBot, _ -> -1
  | _, HBot -> 1
  | HRange (l1, u1), HRange (l2, u2) ->
      let lo_le a b = match (a, b) with None, _ -> true | Some _, None -> false | Some x, Some y -> Z.leq x y in
      let hi_ge a b = match (a, b) with None, _ -> true | Some _, None -> false | Some x, Some y -> Z.geq x y in
      let in12 = lo_le l2 l1 && hi_ge u2 u1 and in21 = lo_le l1 l2 && hi_ge u1 u2 in
      if in12 && in21 then 0 else if in12 then -1 else if in21 then 1 else 2
  | HTop, _ | _, HTop -> 0

(* ------------------------------------------------------------------------ *)
(* Frama-C logs                                                             *)
(* ------------------------------------------------------------------------ *)

type flog = {
  fl_present : bool;
  fl_rc : int;
  fl_shows : (string, aset list ref) Hashtbl.t;
  mutable fl_alarms : int;
  mutable fl_crash : string option; (* decisive lines of an abnormal end *)
  mutable fl_error : string option; (* exit code 1: user error reported by Frama-C *)
  fl_lines : string array;
}

let crash_markers = [ "Unexpected error"; "Please report as 'crash'"; "Stack overflow"; "Out of memory"; "Fatal error"; "Assertion failed"; "Assert_failure" ]

let parse_log (base : string) : flog =
  let path = base ^ ".log" in
  let rc = match read_lines_opt (base ^ ".rc") with l :: _ -> ( try int_of_string (String.trim l) with _ -> -1) | [] -> -1 in
  let lines = Array.of_list (read_lines_opt path) in
  let fl = { fl_present = Sys.file_exists path; fl_rc = rc; fl_shows = Hashtbl.create 997; fl_alarms = 0; fl_crash = None; fl_error = None; fl_lines = lines } in
  let n = Array.length lines in
  let seen : (string * string, unit) Hashtbl.t = Hashtbl.create 4099 in
  let block i =
    let buf = Buffer.create 128 in
    Buffer.add_string buf lines.(i);
    let j = ref (i + 1) in
    while !j < n && starts_with "  " lines.(!j) do
      Buffer.add_char buf ' ';
      Buffer.add_string buf lines.(!j);
      incr j
    done;
    (collapse_ws (Buffer.contents buf), !j)
  in
  let i = ref 0 in
  while !i < n do
    let l = lines.(!i) in
    if starts_with "[eva:show]" l then begin
      let txt, j = block !i in
      (match find_sub txt "Frama_C_show_each_" 0 with
      | -1 -> ()
      | s -> (
          let s = s + String.length "Frama_C_show_each_" in
          match String.index_from_opt txt s ':' with
          | None -> ()
          | Some c ->
              let name = String.sub txt s (c - s) in
              let raw = String.sub txt (c + 1) (String.length txt - c - 1) in
              let fresh = not (Hashtbl.mem seen (name, raw)) in
              if fresh then Hashtbl.replace seen (name, raw) ();
              let v = if fresh then parse_aset raw else Bot in
              let cell =
                match Hashtbl.find_opt fl.fl_shows name with
                | Some r -> r
                | None ->
                    let r = ref [] in
                    Hashtbl.replace fl.fl_shows name r;
                    r
              in
              if fresh then cell := v :: !cell));
      i := j
    end
    else if starts_with "[" l then begin
      let txt, j = block !i in
      if starts_with "[eva:alarm]" l then fl.fl_alarms <- fl.fl_alarms + 1;
      if fl.fl_crash = None && List.exists (contains txt) crash_markers then fl.fl_crash <- Some (cut 600 txt);
      i := j
    end
    else begin
      if fl.fl_crash = None && List.exists (contains l) crash_markers then
        fl.fl_crash <- Some (cut 600 (String.concat " | " (Array.to_list (Array.sub lines !i (min 4 (n - !i))))));
      incr i
    end
  done;
  if fl.fl_crash = None then begin
    if not fl.fl_present then fl.fl_crash <- Some "no log file"
    else if rc = 124 || rc = 137 then fl.fl_crash <- Some (p "timeout (exit code %d)" rc)
    else if rc = 1 then fl.fl_error <- Some (p "exit code 1; last lines: %s" (cut 400 (String.concat " | " (Array.to_list (Array.sub lines (max 0 (n - 4)) (min 4 n))))))
    else if rc <> 0 then
      fl.fl_crash <- Some (p "exit code %d; last lines: %s" rc (cut 400 (String.concat " | " (Array.to_list (Array.sub lines (max 0 (n - 4)) (min 4 n))))))
  end;
  fl

let log_line_with (fl : flog) (text : string) : string option =
  let r = ref None in
  Array.iter (fun l -> if !r = None && contains l text then r := Some (cut 300 (collapse_ws l))) fl.fl_lines;
  !r

type verdict = VOk | VReach | VValue of string

let check_point (fl : flog) (name : string) (v : Z.t) : verdict =
  match Hashtbl.find_opt fl.fl_shows name with
  | None -> VReach
  | Some sets -> if List.exists (aset_mem v) !sets then VOk else VValue (String.concat " U " (List.map aset_str (take 4 !sets)))

(* ------------------------------------------------------------------------ *)
(* Option sets                                                              *)
(* ------------------------------------------------------------------------ *)

let base_opts = "-eva -eva-no-show-progress -eva-msg-key=-initial-state,-final-states,-summary"

(* Part B. c_eva: the options kept by the control run; c_md: the options of
   the multidim domain only. *)
type cfg = { c_name : string; c_eva : string; c_md : string }

let o_disj = "-eva-multidim-disjunctive-invariants"
let o_limit n = p "-eva-multidim-segment-limit %d" n

let cfgs_b =
  [
    { c_name = "default"; c_eva = ""; c_md = "" };
    { c_name = "disj"; c_eva = ""; c_md = o_disj };
    { c_name = "limit3"; c_eva = ""; c_md = o_limit 3 };
    { c_name = "limit4_disj"; c_eva = ""; c_md = o_limit 4 ^ " " ^ o_disj };
    { c_name = "limit16"; c_eva = ""; c_md = o_limit 16 };
    { c_name = "slevel20"; c_eva = "-eva-slevel 20"; c_md = "" };
    { c_name = "slevel20_limit3_disj"; c_eva = "-eva-slevel 20"; c_md = o_limit 3 ^ " " ^ o_disj };
    { c_name = "slevel100_disj"; c_eva = "-eva-slevel 100"; c_md = o_disj };
    { c_name = "nounroll"; c_eva = "-eva-auto-loop-unroll 0"; c_md = "" };
    { c_name = "nounroll_limit3_disj"; c_eva = "-eva-auto-loop-unroll 0"; c_md = o_limit 3 ^ " " ^ o_disj };
  ]

let controls_b =
  List.fold_left (fun acc c -> if List.mem c.c_eva acc then acc else acc @ [ c.c_eva ]) [] cfgs_b

let slug s = String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') then c else '_') (String.lowercase_ascii s)
let control_name eva = if eva = "" then "control_default" else "control" ^ slug eva
let control_opts eva = collapse_ws (p "%s %s" base_opts eva)
let control_base eva = "fc_b_" ^ control_name eva
let live_opts (c : cfg) = collapse_ws (p "%s -eva-domains multidim %s %s" base_opts c.c_md c.c_eva)
let live_base (c : cfg) = "fc_b_" ^ c.c_name ^ "_multidim"

(* Part E: the extracted core as the Eva domain multidim-core. The two
   options of the model are given through the environment. *)
type ecfg = { e_name : string; e_disj : bool; e_limit : int; e_eva : string }

let cfgs_e =
  [
    { e_name = "d0_l8"; e_disj = false; e_limit = 8; e_eva = "" };
    { e_name = "d1_l8"; e_disj = true; e_limit = 8; e_eva = "" };
    { e_name = "d0_l3"; e_disj = false; e_limit = 3; e_eva = "" };
    { e_name = "d1_l3"; e_disj = true; e_limit = 3; e_eva = "" };
    { e_name = "d1_l16"; e_disj = true; e_limit = 16; e_eva = "" };
    { e_name = "slevel20_d0_l8"; e_disj = false; e_limit = 8; e_eva = "-eva-slevel 20" };
    { e_name = "slevel20_d1_l3"; e_disj = true; e_limit = 3; e_eva = "-eva-slevel 20" };
    { e_name = "slevel100_d1_l4"; e_disj = true; e_limit = 4; e_eva = "-eva-slevel 100" };
    { e_name = "nounroll_d0_l8"; e_disj = false; e_limit = 8; e_eva = "-eva-auto-loop-unroll 0" };
    { e_name = "nounroll_d1_l3"; e_disj = true; e_limit = 3; e_eva = "-eva-auto-loop-unroll 0" };
  ]

let core_env (c : ecfg) = p "env MCORE_DISJ=%d MCORE_LIMIT=%d" (if c.e_disj then 1 else 0) c.e_limit
let core_opts (c : ecfg) = collapse_ws (p "-load-module ./diff_probe.cmxs %s -eva-domains multidim-core %s" base_opts c.e_eva)
let core_base (c : ecfg) = "fc_e_" ^ c.e_name

(* ------------------------------------------------------------------------ *)
(* The oracle programs                                                      *)
(* ------------------------------------------------------------------------ *)

type oprog = {
  o_id : int;
  o_name : string;
  o_ins : (string * string * string) list; (* parameter, lo, hi *)
  o_obs : (string * string) list; (* observed local, kind (int uint long ulong) *)
  o_header : string; (* static void prog_<n>(...) *)
  o_types : string list; (* the TYPES block *)
  o_body : string list; (* lines between the opening brace and the epilogue *)
}

let parse_oracle_source (path : string) : oprog list =
  let lines = read_lines path in
  let progs = ref [] in
  let cur = ref None in
  let types = ref [] and in_types = ref false in
  let in_body = ref false and in_epilogue = ref false in
  List.iter
    (fun raw ->
      let l = if String.length raw > 0 && raw.[String.length raw - 1] = '\r' then String.sub raw 0 (String.length raw - 1) else raw in
      if starts_with "/* TYPES-BEGIN id=" l then begin
        types := [];
        in_types := true
      end
      else if starts_with "/* TYPES-END" l then in_types := false
      else if !in_types then types := l :: !types
      else if starts_with "/* PROG-BEGIN id=" l then begin
        match words l with
        | _ :: _ :: id :: name :: _ ->
            let id = int_of_string (String.sub id 3 (String.length id - 3)) in
            let name = String.sub name 5 (String.length name - 5) in
            cur := Some { o_id = id; o_name = name; o_ins = []; o_obs = []; o_header = ""; o_types = List.rev !types; o_body = [] };
            types := [];
            in_body := false;
            in_epilogue := false
        | _ -> ()
      end
      else
        match !cur with
        | None -> ()
        | Some pr ->
            if starts_with "/* PROG-END" l then begin
              progs := { pr with o_ins = List.rev pr.o_ins; o_obs = List.rev pr.o_obs; o_body = List.rev pr.o_body } :: !progs;
              cur := None
            end
            else if starts_with "/* IN " l then (
              match words l with _ :: _ :: nm :: lo :: hi :: _ -> cur := Some { pr with o_ins = (nm, lo, hi) :: pr.o_ins } | _ -> ())
            else if starts_with "/* OBS " l then (
              match words l with _ :: _ :: nm :: kind :: _ -> cur := Some { pr with o_obs = (nm, kind) :: pr.o_obs } | _ -> ())
            else if starts_with "static void prog_" l then cur := Some { pr with o_header = l }
            else if (not !in_body) && (not !in_epilogue) && String.trim l = "{" then in_body := true
            else if !in_body && String.trim l = "/* EPILOGUE */" then begin
              in_body := false;
              in_epilogue := true
            end
            else if !in_body then cur := Some { pr with o_body = l :: pr.o_body })
    lines;
  List.rev !progs

let family_of (name : string) : string = match String.index_opt name '_' with Some i -> String.sub name 0 i | None -> name

let param_types (header : string) : string list =
  match (String.index_opt header '(', String.rindex_opt header ')') with
  | Some a, Some b ->
      List.map (fun prm -> match words prm with t :: _ -> t | [] -> "int32_t") (String.split_on_char ',' (String.sub header (a + 1) (b - a - 1)))
  | _ -> []

let gen_oracle_harness (progs : oprog list) : string =
  let b = Buffer.create 200000 in
  let add fmt = Printf.ksprintf (Buffer.add_string b) fmt in
  add "/* Generated by diff_probe.ml (stage gen) from c99_multidim_oracle.c. */\n#include <stdint.h>\n#include \"__fc_builtin.h\"\n\n";
  List.iter
    (fun pr ->
      List.iter (fun l -> add "%s\n" l) pr.o_types;
      add "%s\n{\n" pr.o_header;
      List.iter
        (fun l ->
          let t = String.trim l in
          if starts_with "SNAP(" t then begin
            let inner = String.sub t 5 (String.length t - 5) in
            match (String.index_opt inner ',', String.index_opt inner ')') with
            | Some c, Some e ->
                let pt = String.trim (String.sub inner 0 c) and nm = String.trim (String.sub inner (c + 1) (e - c - 1)) in
                add "    Frama_C_show_each_b%d_s%s(%s);\n" pr.o_id pt nm
            | _ -> add "%s\n" l
          end
          else add "%s\n" l)
        pr.o_body;
      List.iteri (fun k (nm, _) -> add "    Frama_C_show_each_b%d_f%d(%s);\n" pr.o_id k nm) pr.o_obs;
      add "}\n\n";
      let args =
        List.map2
          (fun (_, lo, hi) ty ->
            match ty with
            | "uint64_t" -> p "Frama_C_unsigned_long_long_interval(%sULL, %sULL)" lo hi
            | "uint32_t" -> p "Frama_C_unsigned_int_interval(%sU, %sU)" lo hi
            | "int64_t" -> p "Frama_C_long_long_interval(%sLL, %sLL)" lo hi
            | t -> p "(%s)Frama_C_interval(%s, %s)" t lo hi)
          pr.o_ins (param_types pr.o_header)
      in
      add "void b_main_%d(void)\n{\n    prog_%d(%s);\n}\n\n" pr.o_id pr.o_id (String.concat ", " args))
    progs;
  add "int main(void)\n{\n    int which = Frama_C_interval(1, %d);\n    switch (which) {\n" (List.length progs);
  List.iter (fun pr -> add "    case %d:\n        b_main_%d();\n        break;\n" pr.o_id pr.o_id) progs;
  add "    default:\n        break;\n    }\n    return 0;\n}\n";
  Buffer.contents b

let hex_value (kind : string) (h : string) : Z.t =
  let u = Z.of_string_base 16 h in
  match kind with "uint" | "ulong" -> u | _ -> if Z.geq u (Z.shift_left Z.one 63) then Z.sub u (Z.shift_left Z.one 64) else u

(* concrete values of every program point: "b<id>_s<pt>" and "b<id>_f<k>" *)
let parse_oracle_truth (progs : oprog list) (path : string) : (string, (Z.t, unit) Hashtbl.t) Hashtbl.t * int =
  let tbl = Hashtbl.create 4099 in
  let records = ref 0 in
  let by_id = Hashtbl.create 199 in
  List.iter (fun pr -> Hashtbl.replace by_id pr.o_id pr) progs;
  let add name v =
    let cell = match Hashtbl.find_opt tbl name with Some c -> c | None -> let c = Hashtbl.create 7 in Hashtbl.replace tbl name c; c in
    Hashtbl.replace cell v ()
  in
  List.iter
    (fun l ->
      match String.index_opt l '|' with
      | None -> ()
      | Some bar -> (
          let left = words (String.sub l 0 bar) and right = words (String.sub l (bar + 1) (String.length l - bar - 1)) in
          let nv w = match String.index_opt w '=' with Some e -> (String.sub w 0 e, String.sub w (e + 1) (String.length w - e - 1)) | None -> (w, "0") in
          match left with
          | "S" :: id :: pt :: _ -> (
              incr records;
              match Hashtbl.find_opt by_id (int_of_string id) with
              | None -> ()
              | Some pr ->
                  List.iter
                    (fun w ->
                      let nm, h = nv w in
                      let kind = try List.assoc nm pr.o_obs with Not_found -> "int" in
                      add (p "b%s_s%s" id pt) (Z.add mutate (hex_value kind h)))
                    right)
          | "R" :: id :: _ -> (
              incr records;
              match Hashtbl.find_opt by_id (int_of_string id) with
              | None -> ()
              | Some pr ->
                  List.iteri
                    (fun k w ->
                      let _, h = nv w in
                      let kind = match List.nth_opt pr.o_obs k with Some (_, kd) -> kd | None -> "int" in
                      add (p "b%s_f%d" id k) (Z.add mutate (hex_value kind h)))
                    right)
          | _ -> ()))
    (read_lines path);
  (tbl, !records)

(* the program id of a point name "b<id>_..." *)
let prog_of_point (point : string) : int =
  match String.index_opt point '_' with
  | Some i when i > 1 -> ( try int_of_string (String.sub point 1 (i - 1)) with _ -> -1)
  | _ -> -1

(* ------------------------------------------------------------------------ *)
(* Multidim_core: shared helpers                                            *)
(* ------------------------------------------------------------------------ *)

module MC = Multidim_core_rocq

let zi = Z.of_int
let itv_top : MC.itv = { MC.min = None; max0 = None; rem = Z.zero; modu = Z.one }
let itv_range lo hi : MC.itv = { MC.min = Some lo; max0 = Some hi; rem = Z.zero; modu = Z.one }

let itv_mem (i : MC.itv) (v : Z.t) : bool =
  (match i.MC.min with None -> true | Some l -> Z.leq l v)
  && (match i.MC.max0 with None -> true | Some h -> Z.leq v h)
  && (Z.sign i.MC.modu <= 0 || Z.equal (Z.erem (Z.sub v i.MC.rem) i.MC.modu) Z.zero)

let show_itv (i : MC.itv) : string =
  let b = function None -> "--" | Some x -> Z.to_string x in
  p "[%s..%s]%s" (b i.MC.min) (b i.MC.max0) (if Z.equal i.MC.modu Z.one then "" else p ",%s%%%s" (Z.to_string i.MC.rem) (Z.to_string i.MC.modu))

let show_init = function MC.SurelyInit -> "" | MC.MaybeUninit -> "?"
let show_bit = function MC.BUninit -> "UNINIT" | MC.BZero i -> "0" ^ show_init i | MC.BAny (_, i) -> "any" ^ show_init i
let show_mval (v : MC.mval) = (match v.MC.mv_v with MC.SBot -> "bot" | MC.SInt i -> show_itv i | MC.SAny _ -> "any") ^ show_init v.MC.mv_init
let show_bound = function MC.BConst c -> Z.to_string c | MC.BVar (x, c) -> p "v%s%s" (Z.to_string x) (if Z.sign c = 0 then "" else if Z.sign c > 0 then "+" ^ Z.to_string c else Z.to_string c)

let rec show_mem (m : MC.mem) : string =
  match m with
  | MC.MRaw b -> show_bit b
  | MC.MScalar (v, _) -> show_mval v
  | MC.MStruct (_, pad, flds) -> p "{%s | pad %s}" (String.concat "; " (List.map (fun (f, x) -> p ".%s=%s" (Z.to_string f) (show_mem x)) flds)) (show_bit pad)
  | MC.MDisj (_, cases) -> p "disj(%s)" (String.concat " || " (List.map (fun (_, x) -> show_mem x) cases))
  | MC.MUnion (f, pad, x) -> p "union(.%s=%s | pad %s)" (Z.to_string f) (show_mem x) (show_bit pad)
  | MC.MArray (_, (st, _), segs, pad) ->
      p "[%s%s | pad %s]" (show_bound st) (String.concat "" (List.map (fun (x, (ub, _)) -> p " <%s> %s" (show_mem x) (show_bound ub)) segs)) (show_bit pad)

let rec show_off (o : MC.aoffset) : string =
  match o with
  | MC.ANoOffset _ -> ""
  | MC.AIndex (l, u, _, sub) -> p "[%s..%s]%s" (show_bound l) (show_bound u) (show_off sub)
  | MC.AField (_, st, f, sub) -> p "%s%s%s" (if st then "." else ".u") (Z.to_string f) (show_off sub)

(* ------------------------------------------------------------------------ *)
(* Part E glue: Multidim_core as an Eva domain                              *)
(* ------------------------------------------------------------------------ *)

(* The extracted Multidim_core is plugged into the live Eva engine as a leaf
   domain. Eva drives it through its own fixpoint iteration, and whatever
   the domain claims appears in the Frama_C_show_each output of the run
   (Eva meets it with the value of its own cvalue domain), which is checked
   against the concrete records exactly like the upstream domain.

   The glue below is hand-written, unverified testing code. It plays the
   part of cell_memory.ml, cell_location.ml and of Bound.of_exp, and it is
   where the hypotheses of the theorems are established:
   - a state maps a variable to a memory of the model; a variable without
     binding is unknown. Integer variables whose address is not taken are
     stored like any other base, and the oracle of a state reads them there;
   - an index expression becomes the symbolic bound "x + c" only when the
     state proves that neither x + c nor any intermediate conversion wraps
     (the guard that Bound.of_exp of upstream does not have); otherwise the
     bounds are the constants that Eva's valuation gives for the index;
   - an assignment x = x + c shifts the bounds of every memory with
     incr_bound (Some c) under the same guard, any other assignment to x
     and the end of the scope of x use incr_bound None; there is no set of
     referers: every memory of the state is visited;
   - an access through a pointer is located with ao_of_ival from the bit
     offsets of Eva's location, so an index never leaves its dimension;
     ao_add_index is not used;
   - an update is strong only for one base and an offset that
     ao_is_singleton accepts;
   - a location the model cannot follow makes the base unknown (writes) or
     the answer top (reads). *)
module EA = Eva__Eva_ast_types
module EV = Eva__Eval
module SD = Eva__Simpler_domains
module CT = K.Cil_types

let mc_disj = getenv_int "MCORE_DISJ" 0 <> 0
let mc_limit = getenv_int "MCORE_LIMIT" 8
let mc_debug = Sys.getenv_opt "MCORE_DEBUG" <> None

(* Self-tests of Part E, which must make run_diff.sh fail: DIFF_CORE_FAULT=weak
   makes the glue break a hypothesis of the model (every update of one base
   is strong, even over a range of cells); any other value shifts every
   integer value the domain gives to Eva by one. *)
let mc_fault_kind = match Sys.getenv_opt "DIFF_CORE_FAULT" with Some s -> String.trim s | None -> ""
let mc_fault_weak = mc_fault_kind = "weak" (* every update of an array cell is strong, even over a range *)
let mc_fault = mc_fault_kind <> "" && not mc_fault_weak
let mc_fault_any = mc_fault_kind <> ""

let mc_comps : (int, MC.comp_info) Hashtbl.t = Hashtbl.create 17
let mc_comp_order : int list ref = ref []

let rec mc_typ (t : CT.typ) : MC.mtyp =
  match K.Ast_types.C.unroll_node t with
  | CT.TVoid -> MC.TVoid
  | CT.TInt ik -> MC.TInt (zi (K.Cil.bitsSizeOfInt ik), K.Cil.isSigned ik)
  | CT.TEnum ei -> MC.TInt (zi (K.Cil.bitsSizeOfInt ei.CT.ekind), K.Cil.isSigned ei.CT.ekind)
  | CT.TFloat _ -> MC.TFloat (zi (try K.Cil.bitsSizeOf t with _ -> 64))
  | CT.TPtr _ -> MC.TPtr
  | CT.TArray (elt, len) -> MC.TArr (mc_typ elt, try Some (K.Cil.lenOfArray64 len) with _ -> None)
  | CT.TComp ci ->
      mc_register_comp ci;
      MC.TComp (zi ci.CT.ckey, ci.CT.cstruct, try Some (zi (K.Cil.bitsSizeOf t)) with _ -> None)
  | _ -> MC.TVoid

and mc_register_comp (ci : CT.compinfo) : unit =
  if not (Hashtbl.mem mc_comps ci.CT.ckey) then begin
    Hashtbl.replace mc_comps ci.CT.ckey { MC.cmp_id = zi ci.CT.ckey; cmp_struct = ci.CT.cstruct; cmp_fields = [] };
    mc_comp_order := ci.CT.ckey :: !mc_comp_order;
    let fields = match ci.CT.cfields with Some l -> l | None -> [] in
    let infos =
      List.map
        (fun (fi : CT.fieldinfo) ->
          let off, width = try K.Cil.fieldBitsOffset fi with _ -> (0, 0) in
          { MC.fd_id = zi fi.CT.forder; fd_typ = mc_typ fi.CT.ftype; fd_off = zi off; fd_width = zi width;
            fd_volatile = K.Ast_types.C.is_volatile fi.CT.ftype })
        fields
    in
    Hashtbl.replace mc_comps ci.CT.ckey { MC.cmp_id = zi ci.CT.ckey; cmp_struct = ci.CT.cstruct; cmp_fields = infos }
  end

let mc_comp_env () : MC.comp_env = List.rev_map (fun k -> Hashtbl.find mc_comps k) !mc_comp_order

(* every integer field of a struct may be a key of a disjunction *)
let mc_keys (ci : Z.t) : Z.t list =
  match Hashtbl.find_opt mc_comps (Z.to_int ci) with
  | Some info -> List.filter_map (fun (f : MC.field_info) -> match f.MC.fd_typ with MC.TInt _ -> Some f.MC.fd_id | _ -> None) info.MC.cmp_fields
  | None -> []

let mc_cfg : MC.cfg = MC.api_mk_cfg mc_disj mc_limit mc_keys

type mstate = (int * MC.mem) list (* sorted by variable id; no binding: unknown *)

let rec st_set (st : mstate) (k : int) (m : MC.mem) : mstate =
  match st with
  | [] -> [ (k, m) ]
  | (k', m') :: q -> if k' = k then (k, m) :: q else if k' > k then (k, m) :: st else (k', m') :: st_set q k m

let st_remove (st : mstate) (k : int) : mstate = List.filter (fun (k', _) -> k' <> k) st
let st_find (st : mstate) (k : int) : MC.mem = match List.assoc_opt k st with Some m -> m | None -> MC.api_top

let mc_oracle (st : mstate) : MC.oracle =
 fun x ->
  match List.assoc_opt (Z.to_int x) st with
  | Some (MC.MScalar ({ MC.mv_v = MC.SInt i; mv_init = MC.SurelyInit }, MC.TInt _)) -> i
  | _ -> itv_top

(* integer variables that may appear in a symbolic bound *)
let mc_bound_var (vi : CT.varinfo) : bool =
  K.Ast_types.C.is_integral vi.CT.vtype && (not vi.CT.vglob) && (not vi.CT.vaddrof) && not (K.Ast_types.C.is_volatile vi.CT.vtype)

let mc_itv_of_ival (i : K.Ival.t) : MC.itv option =
  try
    if K.Ival.is_bottom i || not (K.Ival.is_int i) then None
    else
      let mn, mx, r, m = K.Ival.min_max_r_mod i in
      let singleton = match (mn, mx) with Some a, Some b -> Z.equal a b | _ -> false in
      if singleton || Z.sign m <= 0 then Some { MC.min = mn; max0 = mx; rem = Z.zero; modu = Z.one } else Some { MC.min = mn; max0 = mx; rem = r; modu = m }
  with _ -> None

let mc_ival_of_itv (i : MC.itv) : K.Ival.t =
  try K.Ival.inject_interval ~min:i.MC.min ~max:i.MC.max0 ~rem:i.MC.rem ~modu:i.MC.modu with _ -> K.Ival.inject_range i.MC.min i.MC.max0

let mc_mval_of_cvalue (v : K.Cvalue.V.t) (init : MC.init) : MC.mval =
  let sv =
    if K.Cvalue.V.is_bottom v then MC.SBot
    else
      match K.Cvalue.V.project_ival v with
      | i -> ( match mc_itv_of_ival i with Some itv -> MC.SInt itv | None -> MC.SAny (MC.BasesSet []))
      | exception K.Cvalue.V.Not_based_on_null -> (
          try MC.SAny (MC.BasesSet (K.Cvalue.V.fold_topset_ok (fun b _ acc -> if K.Base.is_null b then acc else zi (K.Base.id b) :: acc) v []))
          with K.Abstract_interp.Error_Top -> MC.SAny MC.BasesTop)
  in
  { MC.mv_v = sv; mv_init = init }

let mc_mval_of_assigned (a : (_, K.Cvalue.V.t) EV.assigned) : MC.mval =
  match a with
  | EV.Assign v -> mc_mval_of_cvalue v MC.SurelyInit
  | EV.Copy (_, { EV.v; initialized; escaping = _ }) -> (
      let init = if initialized then MC.SurelyInit else MC.MaybeUninit in
      match v with `Value v -> mc_mval_of_cvalue v init | `Bottom -> { MC.mv_v = MC.SBot; mv_init = init })

let mc_int_range (t : CT.typ) : (Z.t * Z.t) option =
  match Eva__Eval_typ.integer_range ~ptr:false t with
  | Some r ->
      let bits = r.Eva__Eval_typ.i_bits in
      if r.Eva__Eval_typ.i_signed then Some (Z.neg (Z.shift_left Z.one (bits - 1)), Z.pred (Z.shift_left Z.one (bits - 1)))
      else Some (Z.zero, Z.pred (Z.shift_left Z.one bits))
  | None -> None

let rec mc_const (e : EV.exp) : Z.t option =
  match e.EA.node with
  | EA.Const (EA.CInt64 (z, _, _)) -> Some z
  | EA.Const (EA.CChr c) -> Some (zi (Char.code c))
  | EA.Const (EA.CEnum (_, e1)) -> mc_const e1
  | EA.CastE (t, e1) -> (
      match (mc_const e1, mc_int_range t) with Some z, Some (lo, hi) when Z.leq lo z && Z.leq z hi -> Some z | _ -> None)
  | _ -> None

(* "x + c" when the value of the expression is the mathematical x + c for
   every value the state gives to x: no wrap, no truncating conversion *)
let rec mc_linear (st : mstate) (e : EV.exp) : (CT.varinfo * Z.t) option =
  let fits (vi, c) (t : CT.typ) =
    let i = mc_oracle st (zi vi.CT.vid) in
    match (i.MC.min, i.MC.max0, mc_int_range t) with
    | Some a, Some b, Some (lo, hi) -> if Z.leq lo (Z.add a c) && Z.leq (Z.add b c) hi then Some (vi, c) else None
    | _ -> None
  in
  match e.EA.node with
  | EA.Lval { EA.node = EA.Var vi, EA.NoOffset; _ } when mc_bound_var vi -> fits (vi, Z.zero) e.EA.typ
  | EA.CastE (t, e1) -> ( match mc_linear st e1 with Some (vi, c) -> fits (vi, c) t | None -> None)
  | EA.BinOp (EA.PlusA, e1, e2, t) -> (
      match (mc_linear st e1, mc_const e2, mc_const e1, mc_linear st e2) with
      | Some (vi, c), Some k, _, _ | _, _, Some k, Some (vi, c) -> fits (vi, Z.add c k) t
      | _ -> None)
  | EA.BinOp (EA.MinusA, e1, e2, t) -> ( match (mc_linear st e1, mc_const e2) with Some (vi, c), Some k -> fits (vi, Z.sub c k) t | _ -> None)
  | _ -> None

let mc_counts : (string, int) Hashtbl.t = Hashtbl.create 31
let mc_used = ref false
let bump what = Hashtbl.replace mc_counts what (1 + try Hashtbl.find mc_counts what with Not_found -> 0)

let mc_count_keys =
  [ "reads"; "reads_answered"; "reads_bottom"; "reads_unknown_location"; "writes_strong"; "writes_weak"; "writes_unknown_offset"; "writes_refused";
    "writes_unknown_bases"; "symbolic_bounds"; "constant_bounds"; "incr_shift"; "incr_forget"; "copies"; "copies_unknown"; "reinforce";
    "reinforce_refused"; "joins"; "widens" ]

let () =
  at_exit (fun () ->
      if !mc_used then
        Printf.printf "[mcore-stat] disj=%b limit=%d%s\n%!" mc_disj mc_limit
          (String.concat "" (List.map (fun k -> p " %s=%d" k (try Hashtbl.find mc_counts k with Not_found -> 0)) mc_count_keys)))

type vfind = EV.exp -> K.Ival.t option

let mc_vfind_of (vl : SD.cvalue_valuation) : vfind =
 fun e ->
  match vl.SD.find e with
  | `Value { EV.v = `Value v; _ } -> ( try Some (K.Cvalue.V.project_ival v) with K.Cvalue.V.Not_based_on_null -> None)
  | _ -> None

let mc_no_vfind : vfind = fun _ -> None

let mc_index_bounds (st : mstate) (vfind : vfind) (e : EV.exp) (len : Z.t option) : (MC.mbound * MC.mbound) option =
  match mc_linear st e with
  | Some (vi, c) ->
      bump "symbolic_bounds";
      let b = MC.BVar (zi vi.CT.vid, c) in
      Some (b, b)
  | None -> (
      let range =
        match mc_const e with
        | Some k -> Some (k, k)
        | None -> (
            match vfind e with
            | Some iv when (not (K.Ival.is_bottom iv)) && K.Ival.is_int iv -> ( match K.Ival.min_and_max iv with Some lo, Some hi -> Some (lo, hi) | _ -> None)
            | _ -> None)
      in
      (* an access outside the dimension raises an alarm in Eva and stops
         the execution: the index of a continuing execution is inside *)
      match (range, len) with
      | Some (lo, hi), Some n ->
          let lo = Z.max lo Z.zero and hi = Z.min hi (Z.pred n) in
          if Z.leq lo hi then (bump "constant_bounds"; Some (MC.BConst lo, MC.BConst hi)) else None
      | Some (lo, hi), None -> if Z.leq lo hi then (bump "constant_bounds"; Some (MC.BConst lo, MC.BConst hi)) else None
      | None, _ -> None)

let rec mc_syn_offset (st : mstate) (vfind : vfind) (t : CT.typ) (off : EA.offset) : MC.aoffset option =
  match off with
  | EA.NoOffset -> Some (MC.ANoOffset (mc_typ t))
  | EA.Field (fi, rest) -> (
      ignore (mc_typ t);
      if fi.CT.fbitfield <> None then None
      else
        match mc_syn_offset st vfind fi.CT.ftype rest with
        | Some sub -> Some (MC.AField (zi fi.CT.fcomp.CT.ckey, fi.CT.fcomp.CT.cstruct, zi fi.CT.forder, sub))
        | None -> None)
  | EA.Index (e, rest) -> (
      match K.Ast_types.C.unroll_node t with
      | CT.TArray (elt, len) -> (
          let n = try Some (K.Cil.lenOfArray64 len) with _ -> None in
          match mc_syn_offset st vfind elt rest with
          | Some sub -> ( match mc_index_bounds st vfind e n with Some (lo, hi) -> Some (MC.AIndex (lo, hi, mc_typ elt, sub)) | None -> None)
          | None -> None)
      | _ -> None)

let mc_ploc_offset (vi : CT.varinfo) (o : K.Ival.t) (typ : CT.typ) : MC.aoffset option =
  let bt = mc_typ vi.CT.vtype and rt = mc_typ typ in
  match mc_itv_of_ival o with Some itv -> MC.api_ao_of_ival (mc_comp_env ()) bt rt itv | None -> None

type target = { t_vi : CT.varinfo; t_off : MC.aoffset option }

(* the variables a location may touch, with the offset inside each when the
   model can express it; the boolean tells that other bases may be touched;
   None: any base *)
let mc_targets (st : mstate) (vfind : vfind) (lv : EV.lval) (loc : K.Locations.t) : (target list * bool) option =
  let by_loc () =
    try
      Some
        (K.Addresses.Bits.fold_topset_ok
           (fun b o (acc, others) ->
             match b with
             | K.Base.Var (vi, _) -> ({ t_vi = vi; t_off = mc_ploc_offset vi o lv.EA.typ } :: acc, others)
             | _ -> (acc, true))
           loc.K.Locations.addr ([], false))
    with K.Abstract_interp.Error_Top -> None
  in
  match lv.EA.node with
  | EA.Var vi, off -> (
      match mc_syn_offset st vfind vi.CT.vtype off with
      | Some o -> Some ([ { t_vi = vi; t_off = Some o } ], false)
      | None -> (
          match by_loc () with
          | Some (ts, _) -> Some ((match List.filter (fun t -> t.t_vi.CT.vid = vi.CT.vid) ts with [] -> [ { t_vi = vi; t_off = None } ] | l -> l), false)
          | None -> Some ([ { t_vi = vi; t_off = None } ], false)))
  | EA.Mem _, _ -> by_loc ()

let mc_cvalue_of_mval (v : MC.mval) =
  match v.MC.mv_v with
  | MC.SBot ->
      bump "reads_bottom";
      `Bottom
  | MC.SInt i ->
      bump "reads_answered";
      let i = if mc_fault then { MC.min = Option.map Z.succ i.MC.min; max0 = Option.map Z.succ i.MC.max0; rem = Z.zero; modu = Z.one } else i in
      `Value (K.Cvalue.V.inject_ival (mc_ival_of_itv i))
  | MC.SAny _ -> `Value K.Cvalue.V.top

let mc_map_others (st : mstate) (x : int) (f : MC.mem -> MC.mem) : mstate = List.map (fun (k, m) -> if k = x then (k, m) else (k, f m)) st

(* the variable changes in an unknown way: its bounds are forgotten *)
let mc_forget_var (st : mstate) (vi : CT.varinfo) : mstate =
  if mc_bound_var vi then begin
    let o = mc_oracle st in
    mc_map_others st vi.CT.vid (MC.api_incr_bound mc_cfg o (zi vi.CT.vid) None)
  end
  else st

let rec mc_lvals_of_exp (e : EV.exp) (acc : (EV.exp * EV.lval) list) : (EV.exp * EV.lval) list =
  match e.EA.node with
  | EA.Const _ | EA.SizeOfArray _ -> acc
  | EA.Lval lv -> mc_lvals_of_lval lv ((e, lv) :: acc)
  | EA.UnOp (_, e1, _) | EA.CastE (_, e1) -> mc_lvals_of_exp e1 acc
  | EA.BinOp (_, e1, e2, _) -> mc_lvals_of_exp e2 (mc_lvals_of_exp e1 acc)
  | EA.AddrOf lv | EA.StartOf lv -> mc_lvals_of_lval lv acc

and mc_lvals_of_lval (lv : EV.lval) acc =
  let host, off = lv.EA.node in
  let acc = match host with EA.Var _ -> acc | EA.Mem e -> mc_lvals_of_exp e acc in
  mc_lvals_of_offset off acc

and mc_lvals_of_offset off acc =
  match off with
  | EA.NoOffset -> acc
  | EA.Field (_, o) -> mc_lvals_of_offset o acc
  | EA.Index (e, o) -> mc_lvals_of_offset o (mc_lvals_of_exp e acc)

module Mc_simple = struct
  include K.Datatype.Make (struct
    include K.Datatype.Undefined

    type t = mstate

    let name = "Diff_probe.multidim-core"
    let reprs = [ [] ]
    let equal (a : t) (b : t) = Stdlib.compare a b = 0
    let compare (a : t) (b : t) = Stdlib.compare a b
    let hash (a : t) = Hashtbl.hash a
    let pretty fmt (s : t) = Format.fprintf fmt "%s" (String.concat "; " (List.map (fun (k, m) -> p "%d: %s" k (show_mem m)) s))
    let mem_project = K.Datatype.never_any_project
    let copy x = x
  end)

  let name = "multidim-core"
  let top : t = []

  let is_included (a : t) (b : t) =
    List.for_all (fun (k, mb) -> match List.assoc_opt k a with Some ma -> Stdlib.compare ma mb = 0 || MC.api_is_included ma mb | None -> MC.api_is_top mb) b

  let merge f (a : t) (b : t) : t =
    let oa = mc_oracle a and ob = mc_oracle b in
    let bo = function MC.SLeft -> oa | MC.SRight -> ob in
    List.filter_map (fun (k, ma) -> match List.assoc_opt k b with Some mb -> Some (k, if Stdlib.compare ma mb = 0 then ma else f bo ma mb) | None -> None) a

  let join a b =
    mc_used := true;
    bump "joins";
    merge (fun bo ma mb -> MC.api_join mc_cfg bo ma mb) a b

  let widen _kf _stmt a b =
    bump "widens";
    merge (fun bo ma mb -> MC.api_widen mc_cfg bo [] ma mb) a b

  let extract_expr _ _ = `Value K.Cvalue.V.top

  let extract_lval (st : t) (lv : EV.lval) ploc =
    if not (K.Ast_types.C.is_scalar lv.EA.typ) then `Value K.Cvalue.V.top
    else begin
      bump "reads";
      let o = mc_oracle st in
      match mc_targets st mc_no_vfind lv (K.Precise_locs.imprecise_location ploc) with
      | Some ((_ :: _ as ts), false) when List.for_all (fun t -> t.t_off <> None && List.mem_assoc t.t_vi.CT.vid st) ts ->
          let vals = List.map (fun t -> match t.t_off with Some off -> MC.api_get o (st_find st t.t_vi.CT.vid) off | None -> MC.api_mv_top) ts in
          let v = match vals with v :: q -> List.fold_left MC.api_mv_join v q | [] -> MC.api_mv_top in
          if mc_debug then Printf.printf "[mcore-dbg] read %s => %s\n%!" (String.concat "," (List.map (fun t -> p "%s%s" t.t_vi.CT.vname (match t.t_off with Some o -> show_off o | None -> "?")) ts)) (show_mval v);
          mc_cvalue_of_mval v
      | _ ->
          bump "reads_unknown_location";
          `Value K.Cvalue.V.top
    end

  let write_scalar (st : t) (ts : target list) (v : MC.mval) : t =
    let o = mc_oracle st in
    let strong = match ts with [ { t_off = Some off; _ } ] -> mc_fault_weak || MC.api_ao_is_singleton o off | _ -> false in
    List.fold_left
      (fun acc t ->
        let k = t.t_vi.CT.vid in
        let m = st_find st k in
        match t.t_off with
        | Some off -> (
            bump (if strong then "writes_strong" else "writes_weak");
            match MC.api_set mc_cfg o (not strong) m off v with
            | Some m' ->
                if mc_debug then Printf.printf "[mcore-dbg] write %s%s := %s (%s) : %s => %s\n%!" t.t_vi.CT.vname (show_off off) (show_mval v) (if strong then "strong" else "weak") (show_mem m) (show_mem m');
                st_set acc k m'
            | None ->
                bump "writes_refused";
                st_remove acc k)
        | None ->
            bump "writes_unknown_offset";
            st_remove acc k)
      st ts

  let assign ~pos:_ (lv : _ EV.left_value) (e : EV.exp) assigned (vl : SD.cvalue_valuation) (st : t) =
    mc_used := true;
    let lval = lv.EV.lval in
    let vfind = mc_vfind_of vl in
    let o = mc_oracle st in
    match lval.EA.node with
    | EA.Var x, EA.NoOffset when mc_bound_var x ->
        let incr =
          match mc_linear st e with
          | Some (y, c) when y.CT.vid = x.CT.vid -> (
              (* the new value is the mathematical x + c in the type of x too *)
              let i = o (zi x.CT.vid) in
              match (i.MC.min, i.MC.max0, mc_int_range x.CT.vtype) with
              | Some a, Some b, Some (lo, hi) when Z.leq lo (Z.add a c) && Z.leq (Z.add b c) hi -> Some c
              | _ -> None)
          | _ -> None
        in
        bump (if incr = None then "incr_forget" else "incr_shift");
        let st1 = mc_map_others st x.CT.vid (MC.api_incr_bound mc_cfg o (zi x.CT.vid) incr) in
        if mc_debug then Printf.printf "[mcore-dbg] %s %s => %s\n%!" x.CT.vname (match incr with Some c -> "+= " ^ Z.to_string c | None -> "changes") (String.concat "; " (List.map (fun (k, m) -> p "%d: %s" k (show_mem m)) st1));
        `Value (st_set st1 x.CT.vid (MC.api_of_value (mc_typ x.CT.vtype) (mc_mval_of_assigned assigned)))
    | _ -> (
        let loc = K.Precise_locs.imprecise_location lv.EV.lloc in
        match mc_targets st vfind lval loc with
        | None ->
            bump "writes_unknown_bases";
            `Value top
        | Some (ts, _) ->
            if K.Ast_types.C.is_scalar lval.EA.typ then `Value (write_scalar st ts (mc_mval_of_assigned assigned))
            else begin
              let unknown () =
                bump "copies_unknown";
                `Value (List.fold_left (fun acc t -> st_remove acc t.t_vi.CT.vid) st ts)
              in
              match assigned with
              | EV.Copy (src, _) -> (
                  let sloc = K.Precise_locs.imprecise_location src.EV.lloc in
                  match mc_targets st vfind src.EV.lval sloc with
                  | Some ([ { t_vi = sv; t_off = Some soff } ], false) when List.for_all (fun t -> t.t_off <> None) ts && ts <> [] ->
                      bump "copies";
                      let srcm = MC.api_extract mc_cfg o (st_find st sv.CT.vid) soff in
                      let strong = match ts with [ { t_off = Some off; _ } ] -> mc_fault_weak || MC.api_ao_is_singleton o off | _ -> false in
                      `Value
                        (List.fold_left
                           (fun acc t ->
                             let k = t.t_vi.CT.vid in
                             match t.t_off with
                             | Some off -> ( match MC.api_overwrite mc_cfg o (not strong) (st_find st k) off srcm with Some m' -> st_set acc k m' | None -> st_remove acc k)
                             | None -> st_remove acc k)
                           st ts)
                  | _ -> unknown ())
              | EV.Assign _ -> unknown ()
            end)

  (* every scalar lvalue of the condition is reduced to the value the
     valuation gives it after the reduction *)
  let assume ~pos:_ (e : EV.exp) _positive (vl : SD.cvalue_valuation) (st : t) =
    let vfind = mc_vfind_of vl in
    let step (st : t) ((le, lv) : EV.exp * EV.lval) : t =
      if not (K.Ast_types.C.is_scalar lv.EA.typ) then st
      else
        match (vl.SD.find le, vl.SD.find_loc lv) with
        | `Value { EV.v = `Value v; initialized = true; escaping = false }, `Value ploc -> (
            let o = mc_oracle st in
            match mc_targets st vfind lv (K.Precise_locs.imprecise_location ploc) with
            | Some ([ { t_vi; t_off = Some off } ], false) when MC.api_ao_is_singleton o off && List.mem_assoc t_vi.CT.vid st -> (
                let nv = mc_mval_of_cvalue v MC.SurelyInit in
                match MC.api_reinforce mc_cfg o (fun old -> MC.api_mv_narrow old nv) (st_find st t_vi.CT.vid) off with
                | Some m' ->
                    bump "reinforce";
                    st_set st t_vi.CT.vid m'
                | None ->
                    bump "reinforce_refused";
                    st)
            | _ -> st)
        | _ -> st
    in
    `Value (List.fold_left step st (mc_lvals_of_exp e []))

  let start_call ~pos:_ (call : _ EV.call) _vl (st : t) : t =
    mc_used := true;
    List.fold_left
      (fun st (a : _ EV.argument) ->
        let vi = a.EV.formal in
        let st = mc_forget_var st vi in
        if K.Ast_types.C.is_scalar vi.CT.vtype then st_set st vi.CT.vid (MC.api_of_value (mc_typ vi.CT.vtype) (mc_mval_of_assigned a.EV.avalue)) else st_remove st vi.CT.vid)
      st call.EV.arguments

  let finalize_call ~pos:_ _call ~pre:_ ~post = `Value post
  let empty () : t = []

  (* Eva gives the implicit zeros of an initializer (and the globals) here *)
  let initialize_variable (lv : EV.lval) ~initialized (init : Eva__Abstract_domain.init_value) (st : t) : t =
    match lv.EA.node with
    | EA.Var vi, EA.NoOffset ->
        if mc_debug then Printf.printf "[mcore-dbg] initialize_variable %s initialized=%b %s\n%!" vi.CT.vname initialized (match init with Eva__Abstract_domain.Zero -> "zero" | Eva__Abstract_domain.Top -> "top");
        let i = if initialized then MC.SurelyInit else MC.MaybeUninit in
        let b = match init with Eva__Abstract_domain.Zero -> MC.BZero i | Eva__Abstract_domain.Top -> MC.BAny (MC.BasesTop, i) in
        st_set (mc_forget_var st vi) vi.CT.vid (MC.api_of_raw b)
    | EA.Var vi, _ -> st_remove (mc_forget_var st vi) vi.CT.vid
    | EA.Mem _, _ -> top

  let enter_scope kind (vars : CT.varinfo list) (st : t) : t =
    match kind with
    | Eva__Abstract_domain.Local _ -> List.fold_left (fun st vi -> st_set (mc_forget_var st vi) vi.CT.vid (MC.api_of_raw MC.BUninit)) st vars
    | _ -> st

  let leave_scope _kf (vars : CT.varinfo list) (st : t) : t = List.fold_left (fun st vi -> st_remove (mc_forget_var st vi) vi.CT.vid) st vars
end

module Mc_domain = Eva__Domain_builder.Complete_Simple_Cvalue (Mc_simple)

let mc_registered =
  Eva__Abstractions.Domain.register ~name:"multidim-core" ~descr:"Extracted Multidim_core driven by Eva (differential probe)." ~priority:8 (module Mc_domain)

(* ------------------------------------------------------------------------ *)
(* The catalogue of live defects                                            *)
(* ------------------------------------------------------------------------ *)

type rkind =
  | Dead of string list (* points the concrete run reaches and the multidim run must not show *)
  | Crash of string (* text of the abnormal end *)

type repro = {
  r_id : string;
  r_hunt : string; (* identifier of the finding in the hunt *)
  r_file : string; (* under live/ *)
  r_opts : string; (* options of the hunt command, without the domain *)
  r_extra_control : (string * string) option; (* name and options of one more run with the domain *)
  r_kind : rkind;
  r_category : string;
  r_location : string;
  r_description : string;
  r_sound : string; (* what a sound analysis answers *)
  r_in_core : bool; (* the defect is inside the code Multidim_core models *)
  r_model_check : string option; (* direct check of Part D *)
  r_core_basis : string;
}

let hunt_base = "-eva -eva-no-show-progress -eva-msg-key=-initial-state,-final-states"

let repros =
  [
    {
      r_id = "bug_multidim_union_padding"; r_hunt = "F01"; r_file = "union_padding.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "after" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/typed_memory.ml:228 (raw, Union case); reached from read:440-444, to_value:236, unify:363-364, update:465-472";
      r_description =
        "raw (Union u) returns the bits of the active member only and drops union_padding. A test of the small member (if (u.c == 0)) switches the union node to that member; the later read of the larger member u.i is answered from the small member alone, and the branch the program takes is dead code for Eva, without alarm.";
      r_sound = "u.i keeps {16909056; 16909057} after the test of u.c; the points after and end are reachable (the binary prints 'after reached' for the input 1).";
      r_in_core = true; r_model_check = Some "model_raw_of_union_keeps_padding";
      r_core_basis = "direct calls (Part D): api_raw of a union joins the padding, and set .i / reinforce .c / get .i keeps the value of .i; Eva-driven run of the reproducer with multidim-core";
    };
    {
      r_id = "bug_multidim_copy_loses_referers"; r_hunt = "F02"; r_file = "copy_loses_referers.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "hit" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/cell_memory.ml:337-343 (replace), 310-326 (write'), 626-637 (start_call); typed_memory.ml:606-613 (overwrite)";
      r_description =
        "A struct copy copies the segmentation of the source with its symbolic bounds, but the destination base is not registered as a referer of the bound variables: a later write to the index variable leaves the bounds of the copy unchanged, so the copy claims the value at the new index.";
      r_sound = "After t = s; i = 5; the cell t.a[3] still holds 7: the point hit is reachable.";
      r_in_core = false; r_model_check = None;
      r_core_basis = "outside the modelled core (referer sets of cell_memory.ml); the Eva-driven glue of Part E visits every memory on an assignment, and its run of the reproducer shows the point";
    };
    {
      r_id = "bug_multidim_unsigned_wrap_bound"; r_hunt = "F03"; r_file = "unsigned_wrap_bound.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "hit" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/segmentation.ml:166-184 (Bound.of_exp), 199-202 (to_int_val), 253-271 (cmp)";
      r_description =
        "Bound.of_exp turns the C expression e + c into the mathematical bound e + c. For an unsigned type the C value is taken modulo 2^N, so a[i + 4294967295u] (that is a[i - 1]) is recorded at index i + 4294967295 and a[0] is believed unchanged.";
      r_sound = "a[i + 4294967295u] with i == 1 writes a[0]: the point hit is reachable.";
      r_in_core = true; r_model_check = Some "model_bound_unsigned_wrap_needs_guard";
      r_core_basis =
        "the bounds of the model are mathematical (BVar x c is x + c) and the extracted interface has no guarded translation: the no-wrap guard is a hypothesis that the caller establishes (guard_no_wrap exists in NegativeWitnesses.v only). Checked here: the glue of Part E applies that guard and its run of the reproducer shows the point; Part D shows that the guarded constant bound is sound and that the unguarded bound excludes the concrete memory";
    };
    {
      r_id = "bug_multidim_unsigned_wrap_incr"; r_hunt = "F04"; r_file = "unsigned_wrap_incr.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "hit" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/cell_memory.ml:234-249 (update_var_references, incr); segmentation.ml:224-240 (Bound.incr)";
      r_description =
        "i = i + c rewrites every bound i + j into i + j - c in unbounded integers. When the unsigned variable wraps (i-- at 0) the rewritten bounds no longer denote the same cells: a[0] is believed to be the cell i + 1.";
      r_sound = "After a[i] = 7 with i == 0 and i--, the cell a[0] still holds 7: the point hit is reachable.";
      r_in_core = true; r_model_check = Some "model_incr_unsigned_wrap_needs_guard";
      r_core_basis =
        "api_incr_bound with Some d is specified for the mathematical x + d only; the caller must pass None when the assignment may wrap. Checked here: the glue of Part E passes None, its run of the reproducer shows the point; Part D shows that None is sound on the wrapped environment and that Some (-1) excludes the concrete memory";
    };
    {
      r_id = "bug_multidim_scope_drops_referers"; r_hunt = "F05"; r_file = "scope_drops_referers.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "hit" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/cell_memory.ml:212-217 (set_tracking), 741-747 (eva_domain_scope)";
      r_description =
        "The annotation eva_domain_scope multidim, a; executed after a already has symbolic bounds removes the map entries of the bound variables together with their referer sets: later writes to those variables no longer update a.";
      r_sound = "After a[i] = 7 with i == 3 and i = 5, the cell a[3] still holds 7: the point hit is reachable.";
      r_in_core = false; r_model_check = None;
      r_core_basis = "outside the modelled core (tracking sets of cell_memory.ml and the annotation); not checked on Multidim_core beyond the Eva-driven run of the reproducer, in which the annotation of the upstream domain has no effect";
    };
    {
      r_id = "bug_multidim_oracle_addrof_crash"; r_hunt = "F06"; r_file = "oracle_addrof_crash.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Crash "This type of array index expression is not supported"; r_category = "crash";
      r_location = "plugins/eva/src/domains/multidim/cell_oracle.ml:42-45 (default_oracle, Self.fatal); accepted earlier by segmentation.ml:139-140 (linearity: AddrOf/StartOf -> 0)";
      r_description =
        "An index expression that contains &x or an array-to-pointer decay is accepted as a symbolic bound, but the oracle of the domain aborts as soon as that bound must be compared.";
      r_sound = "The analysis ends normally and reaches the point end (and hit).";
      r_in_core = false; r_model_check = None;
      r_core_basis = "outside the modelled core: a bound of the model is a constant or a variable plus a constant, and the oracle is a total function; the Eva-driven run of the reproducer ends normally";
    };
    {
      r_id = "bug_multidim_pointer_index_range"; r_hunt = "F07"; r_file = "pointer_index_range.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "hit" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/abstract_offset.ml:96-115 (add_index, 'TODO: is the new range inside bounds ?'), called from cell_location.ml:58-69, 83-86";
      r_description =
        "p[i] with p pointing into an inner array is located at inner[k + i] without checking the size of the inner array: a byte pointer walking over a two-dimensional unsigned char array writes to the wrong cell of the model.";
      r_sound = "p[5] on unsigned char m[2][4] is m[1][1]: the point hit is reachable.";
      r_in_core = true; r_model_check = Some "model_add_index_is_unchecked";
      r_core_basis =
        "the exported api_ao_add_index is the unchecked operation of upstream (the range-checked add_index_checked exists in NegativeWitnesses.v only), so the extraction cannot show the repair through that function. Checked here: api_ao_of_ival locates the byte at m[1][1], the glue of Part E uses it instead of ao_add_index, and its run of the reproducer shows the point; Part D records that api_ao_add_index answers m[0][5]";
    };
    {
      r_id = "bug_multidim_linearity_addrof"; r_hunt = "F08"; r_file = "linearity_addrof.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Dead [ "after" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/segmentation.ml:137-160 (Bound.linearity: AddrOf _ / StartOf _ -> Z.zero), 224-240 (Bound.incr)";
      r_description =
        "A bound such as &b[j] - &b[0] depends on j, but linearity j is 0 because the walk stops at AddrOf: assigning j keeps the bound unchanged, so the segment silently moves with j and the later read is bottom without alarm.";
      r_sound = "The read a[&b[j] - &b[0]] with j == 5 gives 0 and the point after is reachable.";
      r_in_core = false; r_model_check = None;
      r_core_basis = "outside the modelled core: a bound of the model cannot hold such an expression; the Eva-driven run of the reproducer shows the point";
    };
    {
      r_id = "bug_multidim_partition_empty_crash"; r_hunt = "F09"; r_file = "partition_empty_crash.c"; r_opts = "-eva-msg-key d-multidim"; r_extra_control = None;
      r_kind = Crash "Assertion failed"; r_category = "crash";
      r_location = "plugins/eva/src/domains/multidim/segmentation.ml:515-518 (check: [] -> assert false) via remove_empty_segments:521-534; created by typed_memory.ml:531-537 (add_segmentation_bounds on Raw)";
      r_description =
        "The annotation array_partition a, 0, i; on an array without segmentation, with bounds that are equal at that point, builds a segmentation whose only segment is empty; the next update removes it and the invariant check fails.";
      r_sound = "The analysis ends normally and reaches the point end.";
      r_in_core = true; r_model_check = Some "model_hint_with_equal_bounds_then_update";
      r_core_basis = "direct calls (Part D): api_segmentation_hint with two equal bounds on raw bits, then api_incr_bound and api_set, raise no exception and keep the concrete memory; Eva-driven run of the reproducer (the annotation of the upstream domain has no effect there)";
    };
    {
      r_id = "bug_multidim_memexec_stale_bounds"; r_hunt = "F10"; r_file = "memexec_stale_bounds.c"; r_opts = "-eva-msg-key=+progress,d-multidim";
      r_extra_control = Some ("multidim_nomemexec", "-eva-no-memexec -eva-msg-key=+progress,d-multidim");
      r_kind = Dead [ "hit"; "end2" ]; r_category = "soundness";
      r_location = "plugins/eva/src/domains/multidim/cell_memory.ml:774 (relate = empty), 779-780 (reuse), 446-452 (overwrite)";
      r_description =
        "With the default memexec cache, replaying a cached call that modifies a variable used in the bounds of an array of the caller restores the variable but not the array: the bounds are neither shifted nor made constant.";
      r_sound = "After g = 3; a[g] = 7; inc(); the cell a[3] still holds 7 on both branches: the points hit and end2 are reachable (they are with -eva-no-memexec).";
      r_in_core = false; r_model_check = None;
      r_core_basis = "outside the modelled core (memexec interface of cell_memory.ml); the simple-domain builder gives no cached state to multidim-core, and its run of the reproducer shows the points";
    };
  ]

let repro_base (r : repro) = Filename.remove_extension r.r_file
let repro_cmd (r : repro) ~(domain : bool) = collapse_ws (p "frama-c -no-unicode %s %s%s %s" hunt_base (if domain then "-eva-domains multidim " else "") r.r_opts r.r_file)
let repro_core_cmd (r : repro) = collapse_ws (p "frama-c -no-unicode -load-module ./diff_probe.cmxs %s -eva-domains multidim-core %s" hunt_base r.r_file)

(* ------------------------------------------------------------------------ *)
(* Stage gen                                                                *)
(* ------------------------------------------------------------------------ *)

let run_gen () : unit =
  let oracle = match oracle_c_path with Some pth -> pth | None -> failwith "DIFF_ORACLE_C is not set" in
  let progs = parse_oracle_source oracle in
  write_file "oracle_harness.c" (gen_oracle_harness progs);
  let runs = Buffer.create 4096 in
  let add base tmo cmd = Buffer.add_string runs (p "%s %d %s\n" base tmo cmd) in
  List.iter (fun eva -> add (control_base eva) batch_timeout (p "frama-c -no-unicode %s oracle_harness.c" (control_opts eva))) controls_b;
  List.iter (fun c -> add (live_base c) batch_timeout (p "frama-c -no-unicode %s oracle_harness.c" (live_opts c))) cfgs_b;
  List.iter (fun c -> add (core_base c) batch_timeout (p "%s frama-c -no-unicode %s oracle_harness.c" (core_env c) (core_opts c))) cfgs_e;
  List.iter
    (fun r ->
      let base = repro_base r in
      add (base ^ "_multidim") single_timeout (repro_cmd r ~domain:true);
      add (base ^ "_cvalue") single_timeout (repro_cmd r ~domain:false);
      (match r.r_extra_control with
      | Some (name, opts) -> add (p "%s_%s" base name) single_timeout (collapse_ws (p "frama-c -no-unicode %s -eva-domains multidim %s %s" hunt_base opts r.r_file))
      | None -> ());
      add (base ^ "_core") single_timeout (repro_core_cmd r))
    repros;
  write_file "runs.txt" (Buffer.contents runs);
  write_file "repro_files.txt" (String.concat "" (List.map (fun r -> r.r_file ^ "\n") repros));
  Printf.printf "[diff] stage gen: %d oracle programs, %d reproducers\n%!" (List.length progs) (List.length repros)

(* ------------------------------------------------------------------------ *)
(* Stage check: comparison of the logs with the concrete records            *)
(* ------------------------------------------------------------------------ *)

type failure = { f_part : string; f_cfg : string; f_kind : string; f_where : string; f_detail : string; f_in_control : bool }

let json_failure f =
  J.obj
    [
      ("part", J.str f.f_part); ("configuration", J.str f.f_cfg); ("kind", J.str f.f_kind); ("where", J.str f.f_where);
      ("detail", J.str f.f_detail); ("also_in_control_run", J.bool f.f_in_control);
    ]

type cstat = {
  mutable st_checks : int;
  mutable st_value : int;
  mutable st_reach : int;
  mutable st_crash : string option;
  mutable st_alarms : int;
  mutable st_in_control : int;
}

let new_stat () = { st_checks = 0; st_value = 0; st_reach = 0; st_crash = None; st_alarms = 0; st_in_control = 0 }

let json_stat ?(extra = []) name opts (s : cstat) =
  J.obj
    ([
       ("name", J.str name); ("options", J.str opts); ("checks", J.int s.st_checks); ("value_failures", J.int s.st_value);
       ("reachability_failures", J.int s.st_reach); ("failures_also_in_control_run", J.int s.st_in_control); ("alarms", J.int s.st_alarms);
       ("crash", J.opt J.str s.st_crash);
     ]
    @ extra)

let failures : failure list ref = ref []
let add_failure f = failures := f :: !failures

type truth = (string, (Z.t, unit) Hashtbl.t) Hashtbl.t

let run_cfg (truth : truth) ~(part : string) (name : string) (fl : flog) (ctl : flog option) : cstat =
  let st = new_stat () in
  st.st_alarms <- fl.fl_alarms;
  st.st_crash <- (match fl.fl_crash with Some c -> Some c | None -> Option.map (fun e -> "user error reported by Frama-C, not a crash: " ^ e) fl.fl_error);
  if fl.fl_crash <> None then
    add_failure { f_part = part; f_cfg = name; f_kind = "crash"; f_where = "oracle_harness.c"; f_detail = (match fl.fl_crash with Some c -> c | None -> ""); f_in_control = false }
  else
    Hashtbl.iter
      (fun point vals ->
        Hashtbl.iter
          (fun v () ->
            st.st_checks <- st.st_checks + 1;
            let bad kind detail =
              let inc = match ctl with Some c -> check_point c point v <> VOk | None -> false in
              if inc then st.st_in_control <- st.st_in_control + 1;
              add_failure { f_part = part; f_cfg = name; f_kind = kind; f_where = point; f_detail = detail; f_in_control = inc }
            in
            match check_point fl point v with
            | VOk -> ()
            | VReach ->
                st.st_reach <- st.st_reach + 1;
                bad "reachability" (p "concrete value %s recorded, point never shown" (Z.to_string v))
            | VValue sets ->
                st.st_value <- st.st_value + 1;
                bad "value" (p "concrete value %s not in %s" (Z.to_string v) sets))
          vals)
      truth;
  st

let prec_keys = [ "tighter"; "equal"; "other_tighter"; "incomparable"; "only_in_this_run" ]

let compare_precision (g : flog) (c : flog) : (string * int) list =
  let counts = Hashtbl.create 7 in
  let bump k = Hashtbl.replace counts k (1 + try Hashtbl.find counts k with Not_found -> 0) in
  Hashtbl.iter
    (fun name sets ->
      match Hashtbl.find_opt c.fl_shows name with
      | None -> bump "only_in_this_run"
      | Some csets -> (
          match hull_cmp (hull_list !sets) (hull_list !csets) with
          | -1 -> bump "tighter"
          | 0 -> bump "equal"
          | 1 -> bump "other_tighter"
          | _ -> bump "incomparable"))
    g.fl_shows;
  List.map (fun k -> (k, try Hashtbl.find counts k with Not_found -> 0)) prec_keys

let prec_json (this : string) (other : string) (l : (string * int) list) : string =
  J.obj
    (List.map
       (fun (k, n) ->
         let label =
           match k with "tighter" -> this ^ "_tighter" | "other_tighter" -> other ^ "_tighter" | "only_in_this_run" -> "only_in_" ^ this ^ "_run" | k -> k
         in
         (label, J.int n))
       l)

(* Live discrepancies of Part B are attributed to a catalogued defect only
   through this table, one line per oracle program, written from the logs of
   this harness: the program fails with the upstream domain, not in the
   control run and not with multidim-core, and its text has the trigger. *)
type attribution = { a_bug : string; a_trigger : string; a_evidence : string }

let attributions : (string * attribution) list =
  [
    ( "seg_idx_unsigned_wrap",
      {
        a_bug = "bug_multidim_unsigned_wrap_bound"; a_trigger = "a[(uint32_t)(i + 4294967295U)] =";
        a_evidence =
          "manual counterfactual runs (2026-12-06, not replayed by run_diff.sh), default and -eva-slevel 20: the program alone under -eva-domains multidim shows no point at all; the program has two wrapping indexes, the write a[(uint32_t)(i + 4294967295U)] and the read a[(uint32_t)(k + 4294967287U + 9U)]; with both spelled without wrap (a[i - 1U] and a[k], the same cells) every point is shown with [2..20],0%2 and i = {11}, which contain the concrete values; with the write alone rewritten the read still gives {20} under -eva-slevel 20";
      } );
    ( "md_idx_unsigned",
      {
        a_bug = "bug_multidim_unsigned_wrap_bound"; a_trigger = "m[(uint32_t)(i + 4294967295U)]";
        a_evidence =
          "manual counterfactual runs (2026-12-06, not replayed by run_diff.sh), default and -eva-slevel 20: the program alone under -eva-domains multidim shows no point at all; with the first index spelled m[i - 1U] every point is shown (x in [1..20] under slevel, i = {5}, j = {0} or {0; 1}), which contain the concrete values";
      } );
    ( "seg_idx_unsigned_down_wrap",
      {
        a_bug = "bug_multidim_unsigned_wrap_incr"; a_trigger = "for (i = 9U; i < 10U; i--)";
        a_evidence =
          "manual counterfactual runs (2026-12-06, not replayed by run_diff.sh): the program fails with -eva-slevel only, where the last i-- is analysed on the singleton i == 0 and wraps (the run alone reports 'led to bottom without alarms'); in a variant whose loop is left by a break at i == 0, so that i never wraps, every point is shown (x in [-3..27], the range of 3 * i - c)";
      } );
  ]

(* An attribution is accepted only when it can be checked on this run: the
   text of the program has the trigger, and the program has no failure with
   multidim-core (the control run is already excluded by the caller). *)
let attribution_of (progs : oprog list) (core_failing : int list) (id : int) : attribution option =
  match List.find_opt (fun pr -> pr.o_id = id) progs with
  | None -> None
  | Some pr -> (
      match List.assoc_opt pr.o_name attributions with
      | Some a when List.exists (fun l -> contains l a.a_trigger) pr.o_body && not (List.mem id core_failing) -> Some a
      | _ -> None)

let part_b (progs : oprog list) (truth : truth) (records : int) (core_failing : int list) =
  let ctl_logs = List.map (fun eva -> (eva, parse_log (control_base eva))) controls_b in
  let ctl_stats = List.map (fun (eva, fl) -> json_stat (control_name eva) (control_opts eva) (run_cfg truth ~part:"B-control" (control_name eva) fl None)) ctl_logs in
  let prec = ref [] in
  let stats =
    List.map
      (fun c ->
        let fl = parse_log (live_base c) in
        let ctl = List.assoc c.c_eva ctl_logs in
        if c.c_name = "default" then prec := compare_precision fl ctl;
        json_stat ~extra:[ ("control", J.str (control_name c.c_eva)) ] c.c_name (live_opts c) (run_cfg truth ~part:"B" c.c_name fl (Some ctl)))
      cfgs_b
  in
  (* failures of the upstream domain that the control run does not show, by program *)
  let by_prog : (int, failure list ref) Hashtbl.t = Hashtbl.create 31 in
  List.iter
    (fun f ->
      if f.f_part = "B" && (not f.f_in_control) && f.f_kind <> "crash" then begin
        let id = prog_of_point f.f_where in
        let cell = match Hashtbl.find_opt by_prog id with Some c -> c | None -> let c = ref [] in Hashtbl.replace by_prog id c; c in
        cell := f :: !cell
      end)
    !failures;
  let ids = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) by_prog []) in
  let unexplained = ref 0 and attributed = ref 0 in
  let entries =
    List.map
      (fun id ->
        let fs = List.rev !(Hashtbl.find by_prog id) in
        let name = match List.find_opt (fun pr -> pr.o_id = id) progs with Some pr -> pr.o_name | None -> "?" in
        let cfgs = List.sort_uniq compare (List.map (fun f -> f.f_cfg) fs) in
        let att = Option.map (fun a -> (a.a_bug, a.a_evidence)) (attribution_of progs core_failing id) in
        (match att with Some _ -> attributed := !attributed + List.length fs | None -> unexplained := !unexplained + List.length fs);
        let sample = List.hd fs in
        J.obj
          [
            ("program", J.int id); ("name", J.str name); ("family", J.str (family_of name)); ("failures", J.int (List.length fs));
            ("configurations", J.list (List.map J.str cfgs));
            ("sample", J.str (p "%s %s %s: %s" sample.f_cfg sample.f_kind sample.f_where sample.f_detail));
            ("attributed_to", J.opt (fun (b, _) -> J.str b) att); ("evidence", J.opt (fun (_, e) -> J.str e) att);
          ])
      ids
  in
  let json =
    J.obj
      [
        ("programs", J.int (List.length progs)); ("records", J.int records); ("program_points", J.int (Hashtbl.length truth));
        ("controls", J.list ctl_stats); ("configurations", J.list stats);
        ("what_multidim_adds", prec_json "multidim" "cvalue" !prec);
        ("programs_with_failures_not_in_control_run", J.list entries);
        ("failures_attributed_to_known_bugs", J.int !attributed); ("failures_unexplained", J.int !unexplained);
      ]
  in
  (json, !attributed, !unexplained, List.length ids)

let part_e (truth : truth) =
  let ctl = parse_log (control_base "") in
  let live = parse_log (live_base (List.hd cfgs_b)) in
  let checks = ref 0 and fails = ref 0 and crashes = ref 0 in
  let p_c = ref [] and p_m = ref [] in
  let stats =
    List.map
      (fun c ->
        let base = core_base c in
        let fl = parse_log base in
        let ctl_c = parse_log (control_base c.e_eva) in
        let st = run_cfg truth ~part:"E" c.e_name fl (Some ctl_c) in
        checks := !checks + st.st_checks;
        fails := !fails + st.st_value + st.st_reach - st.st_in_control;
        if fl.fl_crash <> None then incr crashes;
        if c.e_name = "d0_l8" then begin
          p_c := compare_precision fl ctl;
          p_m := compare_precision fl live
        end;
        let glue = match List.filter (starts_with "[mcore-stat]") (Array.to_list fl.fl_lines) with l :: _ -> l | [] -> "no counter line" in
        json_stat ~extra:[ ("control", J.str (control_name c.e_eva)); ("glue_counters", J.str glue) ] c.e_name (core_env c ^ " frama-c -no-unicode " ^ core_opts c) st)
      cfgs_e
  in
  let ok = !fails = 0 && !crashes = 0 && !checks > 0 in
  let json =
    J.obj
      [
        ("available", J.bool true); ("status", J.str (if ok then "passed" else "failed"));
        ( "method",
          J.str
            "the extracted Multidim_core is compiled into this plug-in and registered as the Eva domain multidim-core; Eva drives it through hand-written glue (locations, symbolic bounds, shifting of bounds, strong and weak updates), and the Frama_C_show_each output of the run, which is the meet of the cvalue domain and of the model, is checked against the concrete records" );
        ("eva_domain", J.str "multidim-core"); ("checks", J.int !checks); ("soundness_failures", J.int !fails); ("crashes", J.int !crashes);
        ("configurations", J.list stats); ("oracle_programs_against_cvalue", prec_json "multidim_core" "cvalue" !p_c);
        ("oracle_programs_against_upstream_multidim", prec_json "multidim_core" "upstream_multidim" !p_m);
      ]
  in
  (json, !checks, !fails, !crashes)

(* ------------------------------------------------------------------------ *)
(* Part D: direct calls of the extracted operations                         *)
(* ------------------------------------------------------------------------ *)

module PD = struct
  type cv = CU | CI of Z.t
  type ct = L of cv | A of ct array | S of ct array (* fields by identifier *)

  let rec copy = function L c -> L c | A a -> A (Array.map copy a) | S a -> S (Array.map copy a)
  let t_int = MC.TInt (zi 32, true)
  let t_u8 = MC.TInt (zi 8, false)
  let ty_pair = MC.TComp (zi 1, true, Some (zi 64))
  let fld id ty off w = { MC.fd_id = zi id; fd_typ = ty; fd_off = zi off; fd_width = zi w; fd_volatile = false }
  let ce : MC.comp_env = [ { MC.cmp_id = zi 1; cmp_struct = true; cmp_fields = [ fld 0 t_int 0 32; fld 1 t_int 32 32 ] } ]
  let keys (ci : Z.t) = if Z.equal ci Z.one then [ Z.zero; Z.one ] else []
  let bit_init = function MC.BUninit -> MC.MaybeUninit | MC.BZero i -> i | MC.BAny (_, i) -> i

  let leaf_bit (b : MC.bit) (c : cv) =
    match c with CU -> bit_init b = MC.MaybeUninit | CI z -> ( match b with MC.BUninit -> false | MC.BZero _ -> Z.sign z = 0 | MC.BAny _ -> true)

  let leaf_mv (v : MC.mval) (c : cv) =
    match c with CU -> v.MC.mv_init = MC.MaybeUninit | CI z -> ( match v.MC.mv_v with MC.SBot -> false | MC.SInt i -> itv_mem i z | MC.SAny _ -> true)

  let rec leaves f = function L c -> f c | A a | S a -> Array.for_all (leaves f) a
  let ev (env : Z.t array) = function MC.BConst c -> c | MC.BVar (x, c) -> Z.add env.(Z.to_int x) c

  let rec first_bindings seen = function
    | [] -> []
    | (k, v) :: q -> if List.exists (Z.equal k) seen then first_bindings seen q else (k, v) :: first_bindings (k :: seen) q

  (* the concretization of MultidimTypes.gamma on trees without union; an
     array tree gives the cells of its dimension only *)
  let rec gamma (env : Z.t array) (m : MC.mem) (t : ct) : bool =
    match m with
    | MC.MRaw b -> leaves (leaf_bit b) t
    | MC.MScalar (v, _) -> leaves (leaf_mv v) t
    | MC.MStruct (_, pad, flds) -> (
        match t with
        | S fs ->
            let ok = ref true in
            Array.iteri (fun i sub -> match List.assoc_opt (zi i) (List.map (fun (k, v) -> (k, v)) (first_bindings [] flds)) with Some fm -> if not (gamma env fm sub) then ok := false | None -> if not (leaves (leaf_bit pad) sub) then ok := false) fs;
            !ok
        | _ -> List.for_all (fun (_, fm) -> gamma env fm t) (first_bindings [] flds) && leaves (leaf_bit pad) t)
    | MC.MDisj (_, cases) -> List.exists (fun (_, cm) -> gamma env cm t) cases
    | MC.MUnion (_, pad, m') -> gamma env m' t && leaves (leaf_bit pad) t
    | MC.MArray (_, (st, _), segs, pad) -> (
        let l0 = ev env st in
        match t with
        | A cells ->
            let n = Array.length cells in
            let range_ok l u f =
              let ok = ref true in
              for i = max 0 (Z.to_int (Z.max l (zi (-1)))) to min (n - 1) (Z.to_int (Z.min (Z.pred u) (zi n))) do
                if not (f cells.(i)) then ok := false
              done;
              !ok
            in
            let rec go l = function
              | [] -> Some l
              | (sm, (ub, _)) :: q ->
                  let u = ev env ub in
                  if Z.lt u l then None else if range_ok l u (gamma env sm) then go u q else None
            in
            ( match go l0 segs with
            | None -> false
            | Some last ->
                let ok = ref true in
                Array.iteri (fun i c -> if (Z.lt (zi i) l0 || Z.leq last (zi i)) && not (leaves (leaf_bit pad) c) then ok := false) cells;
                !ok )
        | _ ->
            let rec go l = function
              | [] -> true
              | (sm, (ub, _)) :: q ->
                  let u = ev env ub in
                  Z.leq l u && (Z.equal l u || gamma env sm t) && go u q
            in
            go l0 segs && leaves (leaf_bit pad) t )

  type world = { env : Z.t array; orc : MC.itv array; conc : ct; mem : MC.mem }

  let oracle_of (w : world) : MC.oracle = fun x -> let i = Z.to_int x in if i >= 0 && i < Array.length w.orc then w.orc.(i) else itv_top
  let rand_itv (v : Z.t) : MC.itv = if rng_int 3 = 0 then itv_range (Z.sub v (zi (rng_int 3))) (Z.add v (zi (rng_int 3))) else itv_range v v

  let counters : (string, int) Hashtbl.t = Hashtbl.create 31
  let bump k = Hashtbl.replace counters k (1 + try Hashtbl.find counters k with Not_found -> 0)
  let get k = try Hashtbl.find counters k with Not_found -> 0

  type dfail = { d_case : int; d_cfg : string; d_op : string; d_detail : string; d_trace : string list }

  let fails : dfail list ref = ref []

  exception Stop

  (* one generated case: a sequence of operations applied to a concrete
     memory and to the abstract one *)
  let run_case (case : int) : unit =
    rng_reset (1000 + case);
    let disj = case mod 2 = 1 and limit = [| 3; 4; 8 |].(case / 2 mod 3) and shape = case / 6 mod 2 in
    let cfg = MC.api_mk_cfg disj limit keys in
    let cfgname = p "disj=%b limit=%d shape=%s" disj limit (if shape = 0 then "int[n]" else "struct{tag;val}[n]") in
    let n = rng_range 5 12 in
    let zero_init = rng_bool () in
    let cell0 () = if shape = 0 then L (if zero_init then CI Z.zero else CU) else S [| L (if zero_init then CI Z.zero else CU); L (if zero_init then CI Z.zero else CU) |] in
    let mk_env () = Array.init 3 (fun _ -> zi (rng_range 0 (n - 1))) in
    let env0 = mk_env () in
    let w = ref { env = env0; orc = Array.map rand_itv env0; conc = A (Array.init n (fun _ -> cell0 ())); mem = (if zero_init then MC.api_zero else MC.api_of_raw MC.BUninit) } in
    let alt : world option ref = ref None in
    let trace = ref [] in
    let fail op detail =
      fails := { d_case = case; d_cfg = cfgname; d_op = op; d_detail = detail; d_trace = take 12 !trace } :: !fails;
      raise Stop
    in
    let cells () = match !w.conc with A a -> a | _ -> [||] in
    let cell_off lo hi f = if shape = 0 then MC.AIndex (lo, hi, t_int, MC.ANoOffset t_int) else MC.AIndex (lo, hi, ty_pair, MC.AField (Z.one, true, zi f, MC.ANoOffset t_int)) in
    let leaf k f = match (cells ()).(k) with L c -> c | S fs -> ( match fs.(f) with L c -> c | _ -> CU) | A _ -> CU in
    let set_leaf k f c = match (cells ()).(k) with L _ -> (cells ()).(k) <- L c | S fs -> fs.(f) <- L c | A _ -> () in
    let sym_bound (v : int) : MC.mbound = if rng_bool () then MC.BConst (zi v) else let x = rng_int 3 in MC.BVar (zi x, Z.sub (zi v) !w.env.(x)) in
    let check op (m : MC.mem) =
      if not (gamma !w.env m !w.conc) then fail op (p "the concrete memory is not in the concretization of %s" (cut 400 (show_mem m)))
    in
    let steps = rng_range 20 45 in
    (try
       for _ = 1 to steps do
         let o = oracle_of !w in
         let k = rng_int n and f = rng_int 2 in
         match rng_int 14 with
         | 0 | 1 | 2 | 3 ->
             (* strong write of one cell *)
             let v = zi (rng_range (-3) 9) in
             let b = sym_bound k in
             let lo, hi = if rng_int 4 = 0 then (b, sym_bound k) else (b, b) in
             let off = cell_off lo hi f in
             if MC.api_ao_is_singleton o off then begin
               let nv = if rng_int 3 = 0 then MC.api_mv_of_itv (rand_itv v) else MC.api_mv_of_int v in
               trace := p "strong %s := %s" (show_off off) (show_mval nv) :: !trace;
               bump "strong_writes";
               match MC.api_set cfg o false !w.mem off nv with
               | None -> fail "set" "api_set refused a strong update"
               | Some m' ->
                   set_leaf k f (CI v);
                   check "set (strong)" m';
                   w := { !w with mem = m' };
                   let back = MC.api_get o m' off in
                   if not (leaf_mv back (CI v)) then fail "get after set" (p "read %s after writing %s" (show_mval back) (Z.to_string v));
                   bump "get_after_strong_set";
                   if Stdlib.compare back nv = 0 then bump "get_after_strong_set_exact"
             end
             else bump "strong_writes_skipped_not_singleton"
         | 4 | 5 ->
             (* weak write over a range that holds the cell *)
             let v = zi (rng_range (-3) 9) in
             let lo = rng_range 0 k and hi = rng_range k (n - 1) in
             let off = cell_off (sym_bound lo) (sym_bound hi) f in
             let nv = MC.api_mv_of_int v in
             trace := p "weak %s := %s (cell %d)" (show_off off) (show_mval nv) k :: !trace;
             bump "weak_writes";
             ( match MC.api_set cfg o true !w.mem off nv with
             | None -> fail "set" "api_set refused a weak update"
             | Some m' ->
                 (* the cells that are not written keep their contents: the same memory must also hold the old state *)
                 check "set (weak, cell not written)" m';
                 set_leaf k f (CI v);
                 check "set (weak)" m';
                 w := { !w with mem = m' } )
         | 6 ->
             (* x := x + d, or any new value *)
             let x = rng_int 3 in
             let env' = Array.copy !w.env and orc' = Array.copy !w.orc in
             if rng_int 3 > 0 then begin
               let d = zi (rng_range (-2) 2) in
               env'.(x) <- Z.add env'.(x) d;
               orc'.(x) <- (let i = orc'.(x) in { i with MC.min = Option.map (Z.add d) i.MC.min; max0 = Option.map (Z.add d) i.MC.max0 });
               trace := p "v%d += %s" x (Z.to_string d) :: !trace;
               bump "incr_shift";
               let m' = MC.api_incr_bound cfg o (zi x) (Some d) !w.mem in
               w := { !w with env = env'; orc = orc'; mem = m' }
             end
             else begin
               env'.(x) <- zi (rng_range (-2) (n + 1));
               orc'.(x) <- rand_itv env'.(x);
               trace := p "v%d := %s" x (Z.to_string env'.(x)) :: !trace;
               bump "incr_forget";
               let m' = MC.api_incr_bound cfg o (zi x) None !w.mem in
               w := { !w with env = env'; orc = orc'; mem = m' }
             end;
             check "incr_bound" !w.mem
         | 7 | 8 ->
             (* read a range that holds the cell *)
             let lo = if rng_bool () then k else rng_range 0 k and hi = if rng_bool () then k else rng_range k (n - 1) in
             let off = cell_off (sym_bound lo) (sym_bound hi) f in
             let v = MC.api_get o !w.mem off in
             bump "reads";
             for i = lo to hi do
               if not (leaf_mv v (leaf i f)) then fail "get" (p "read %s = %s, cell %d holds %s" (show_off off) (show_mval v) i (match leaf i f with CU -> "nothing" | CI z -> Z.to_string z))
             done
         | 9 ->
             (* erase one cell with bits *)
             let b, c = match rng_int 3 with 0 -> (MC.bit_zero, CI Z.zero) | 1 -> (MC.BUninit, CU) | _ -> (MC.bit_top, CI (zi (rng_range (-9) 9))) in
             let weak = rng_bool () in
             let lo, hi = if weak then (rng_range 0 k, rng_range k (n - 1)) else (k, k) in
             let off = if shape = 0 then cell_off (MC.BConst (zi lo)) (MC.BConst (zi hi)) f else MC.AIndex (MC.BConst (zi lo), MC.BConst (zi hi), ty_pair, MC.ANoOffset ty_pair) in
             trace := p "erase %s with %s (%s, cell %d)" (show_off off) (show_bit b) (if weak then "weak" else "strong") k :: !trace;
             bump "erases";
             ( match MC.api_erase cfg o weak !w.mem off b with
             | None -> fail "erase" "api_erase refused"
             | Some m' ->
                 (match (cells ()).(k) with L _ -> (cells ()).(k) <- L c | S fs -> Array.iteri (fun i _ -> fs.(i) <- L c) fs | A _ -> ());
                 check "erase" m';
                 w := { !w with mem = m' } )
         | 10 ->
             (* fork, or join / widen with the forked world *)
             ( match !alt with
             | None ->
                 trace := "fork" :: !trace;
                 alt := Some { !w with env = Array.copy !w.env; orc = Array.copy !w.orc; conc = copy !w.conc }
             | Some a ->
                 let bo = function MC.SLeft -> oracle_of !w | MC.SRight -> oracle_of a in
                 let widen = rng_int 3 = 0 in
                 let j = MC.api_join cfg bo !w.mem a.mem in
                 let r = if widen then MC.api_widen cfg bo [] !w.mem a.mem else j in
                 trace := (if widen then "widen with the fork" else "join with the fork") :: !trace;
                 bump (if widen then "widens" else "joins");
                 if not (gamma !w.env r !w.conc) then fail (if widen then "widen" else "join") (p "the left operand's concrete memory is not in %s" (cut 400 (show_mem r)));
                 if not (gamma a.env r a.conc) then fail (if widen then "widen" else "join") (p "the right operand's concrete memory is not in %s" (cut 400 (show_mem r)));
                 if MC.api_is_included !w.mem j then bump "join_operand_included_left";
                 if MC.api_is_included a.mem j then bump "join_operand_included_right";
                 bump "join_operands";
                 if widen then begin
                   bump "widen_vs_join";
                   if MC.api_is_included j r then bump "widen_includes_join"
                 end;
                 w := { !w with mem = r };
                 alt := None )
         | 11 ->
             (* inclusion is sound on the witnesses at hand *)
             ( match !alt with
             | Some a ->
                 bump "inclusion_tests";
                 if MC.api_is_included !w.mem a.mem then begin
                   bump "inclusion_true";
                   if not (gamma !w.env a.mem !w.conc) then fail "is_included" "api_is_included holds, the concrete memory of the smaller is not in the larger"
                 end
             | None -> if MC.api_is_included !w.mem !w.mem then bump "inclusion_reflexive" else bump "inclusion_not_reflexive" )
         | 12 ->
             (* segmentation hint: the memory keeps its meaning *)
             let bs = List.init (rng_range 1 3) (fun _ -> sym_bound (rng_int n)) in
             let off = MC.ANoOffset (MC.TArr ((if shape = 0 then t_int else ty_pair), Some (zi n))) in
             trace := p "hint %s" (String.concat ", " (List.map show_bound bs)) :: !trace;
             bump "hints";
             ( match MC.api_segmentation_hint cfg o !w.mem off bs with
             | None -> fail "segmentation_hint" "api_segmentation_hint refused"
             | Some m' ->
                 check "segmentation_hint" m';
                 w := { !w with mem = m' } )
         | _ ->
             (* struct copy s[k] = s[j], or cell copy for the integer array *)
             let j = rng_int n in
             if shape = 1 then begin
               let soff = MC.AIndex (MC.BConst (zi j), MC.BConst (zi j), ty_pair, MC.ANoOffset ty_pair) in
               let b = sym_bound k in
               let doff = MC.AIndex (b, b, ty_pair, MC.ANoOffset ty_pair) in
               let src = MC.api_extract cfg o !w.mem soff in
               if not (gamma !w.env src (cells ()).(j)) then fail "extract" (p "s[%d] is not in %s" j (cut 300 (show_mem src)));
               trace := p "s%s := s[%d]" (show_off doff) j :: !trace;
               bump "overwrites";
               match MC.api_overwrite cfg o false !w.mem doff src with
               | None -> fail "overwrite" "api_overwrite refused"
               | Some m' ->
                   (cells ()).(k) <- copy (cells ()).(j);
                   check "overwrite" m';
                   w := { !w with mem = m' }
             end
       done
     with
    | Stop -> ()
    | e -> fails := { d_case = case; d_cfg = cfgname; d_op = "exception"; d_detail = Printexc.to_string e; d_trace = take 12 !trace } :: !fails);
    bump "cases"

  (* ao_of_ival against path_bit_offset: every bit offset of the interval is
     the offset of a path of the abstract offset *)
  let rec paths (o : MC.aoffset) : MC.pstep list list =
    match o with
    | MC.ANoOffset _ -> [ [] ]
    | MC.AIndex (MC.BConst l, MC.BConst u, _, sub) ->
        let ps = paths sub in
        List.concat (List.init (max 0 (Z.to_int (Z.sub u l) + 1)) (fun i -> List.map (fun q -> MC.PIdx (Z.add l (zi i)) :: q) ps))
    | MC.AIndex (_, _, _, _) -> []
    | MC.AField (_, st, f, sub) -> List.map (fun q -> (if st then MC.PFld f else MC.PUFld f) :: q) (paths sub)

  let offset_checks () : unit =
    rng_reset 77;
    let o_top : MC.oracle = fun _ -> itv_top in
    for case = 0 to 299 do
      let n = rng_range 2 9 in
      let base, leaf, step =
        match case mod 3 with
        | 0 -> (MC.TArr (t_int, Some (zi n)), t_int, 32)
        | 1 -> (MC.TArr (ty_pair, Some (zi n)), t_int, 32)
        | _ -> (MC.TArr (MC.TArr (t_u8, Some (zi 4)), Some (zi n)), t_u8, 8)
      in
      let total = match MC.api_typ_size base with Some s -> Z.to_int s | None -> 0 in
      let cells = total / step in
      let a = rng_int cells in
      let b = rng_range a (cells - 1) in
      let modu = step * rng_range 1 3 in
      let lo = a * step in
      let hi = lo + ((b - a) * step / modu * modu) in
      let itv = { MC.min = Some (zi lo); max0 = Some (zi hi); rem = zi (lo mod modu); modu = zi modu } in
      bump "ao_of_ival_cases";
      match MC.api_ao_of_ival ce base leaf itv with
      | None -> bump "ao_of_ival_none"
      | Some off ->
          let offs = List.filter_map (fun pth -> MC.api_path_bit_offset ce base pth) (paths off) in
          let z = ref lo in
          while !z <= hi do
            if not (List.exists (Z.equal (zi !z)) offs) then
              fails := { d_case = case; d_cfg = "ao_of_ival"; d_op = "ao_of_ival"; d_detail = p "bit offset %d of %s is not a path of %s" !z (show_itv itv) (show_off off); d_trace = [] } :: !fails;
            z := !z + modu
          done;
          (* add_index moves the innermost index of a one-dimensional offset *)
          ( match off with
          | MC.AIndex (MC.BConst l, MC.BConst u, _, MC.ANoOffset _) -> (
              bump "ao_add_index_cases";
              match MC.api_ao_add_index o_top off (MC.BConst Z.one) with
              | Some (MC.AIndex (MC.BConst l', MC.BConst u', _, _)) when Z.equal l' (Z.succ l) && Z.equal u' (Z.succ u) -> ()
              | _ -> fails := { d_case = case; d_cfg = "ao_add_index"; d_op = "ao_add_index"; d_detail = p "unexpected answer on %s" (show_off off); d_trace = [] } :: !fails)
          | _ -> () )
    done

  (* model-level replays of the catalogued defects inside the modelled core *)
  type mcheck = { m_name : string; m_bug : string; m_statement : string; m_observed : string; m_pass : bool }

  let model_checks () : mcheck list =
    let cfg = MC.api_mk_cfg false 8 keys in
    let guard name f = try f () with e -> { m_name = name; m_bug = ""; m_statement = "no exception"; m_observed = "exception " ^ Printexc.to_string e; m_pass = false } in
    let arr10 = MC.TArr (t_int, Some (zi 10)) in
    let zero10 () = A (Array.init 10 (fun _ -> L (CI Z.zero))) in
    let cell b = MC.AIndex (b, b, t_int, MC.ANoOffset t_int) in
    let o1 v : MC.oracle = fun x -> if Z.sign x = 0 then itv_range v v else itv_top in
    ignore arr10;
    [
      guard "model_raw_of_union_keeps_padding" (fun () ->
          (* union U { char c; int i; }: identifiers 0 and 1 *)
          let t_c = MC.TInt (zi 8, true) in
          let w_union = MC.MUnion (Z.zero, MC.BUninit, MC.MRaw MC.bit_zero) in
          let fixed = MC.api_raw w_union and upstream = MC.raw_gen false w_union in
          let off_i = MC.AField (zi 2, false, Z.one, MC.ANoOffset t_int) and off_c = MC.AField (zi 2, false, Z.zero, MC.ANoOffset t_c) in
          let o : MC.oracle = fun _ -> itv_top in
          let vi = itv_range (zi 16909056) (zi 16909057) in
          let after =
            match MC.api_set cfg o false (MC.api_of_raw MC.BUninit) off_i (MC.api_mv_of_itv vi) with
            | Some m1 -> (
                match MC.api_reinforce cfg o (fun old -> MC.api_mv_narrow old (MC.api_mv_of_int Z.zero)) m1 off_c with
                | Some m2 -> Some (m2, MC.api_get o m2 off_i)
                | None -> None)
            | None -> None
          in
          let pad_ok = bit_init fixed = MC.MaybeUninit && bit_init upstream = MC.SurelyInit in
          let read_ok = match after with Some (_, v) -> leaf_mv v (CI (zi 16909056)) | None -> false in
          {
            m_name = "model_raw_of_union_keeps_padding"; m_bug = "bug_multidim_union_padding";
            m_statement =
              "api_raw (MUnion c UNINIT (MRaw 0)) admits an uninitialized byte (the padding), where raw_gen false, the transcription of typed_memory.ml:228, does not; and after set u.i := {16909056; 16909057} and reinforce u.c == 0, get u.i still admits 16909056";
            m_observed =
              p "api_raw = %s, raw_gen false = %s; %s" (show_bit fixed) (show_bit upstream)
                (match after with Some (m2, v) -> p "memory %s, get u.i = %s" (show_mem m2) (show_mval v) | None -> "an update was refused");
            m_pass = pad_ok && read_ok;
          });
      guard "model_bound_unsigned_wrap_needs_guard" (fun () ->
          (* int a[10] = {0}; unsigned i = 1; a[i + 4294967295u] = 7; *)
          let env = [| Z.one; Z.zero; Z.zero |] in
          let conc = zero10 () in
          (match conc with A c -> c.(0) <- L (CI (zi 7)) | _ -> ());
          let seven = MC.api_mv_of_int (zi 7) in
          let guarded = MC.api_set cfg (o1 Z.one) false MC.api_zero (cell (MC.BConst Z.zero)) seven in
          let unguarded = MC.api_set cfg (o1 Z.one) false MC.api_zero (cell (MC.BVar (Z.zero, Z.of_string "4294967295"))) seven in
          let g_ok = match guarded with Some m -> gamma env m conc | None -> false in
          let u_in = match unguarded with Some m -> gamma env m conc | None -> false in
          {
            m_name = "model_bound_unsigned_wrap_needs_guard"; m_bug = "bug_multidim_unsigned_wrap_bound";
            m_statement =
              "with the constant bound 0 (what the guarded translation of the glue gives for i + 4294967295u when i == 1), api_set keeps the concrete memory a[0] == 7; with the mathematical bound i + 4294967295 that Bound.of_exp builds, the result excludes it (the hypothesis gamma_off of tm_set_sound does not hold). The guard is not part of the extracted interface";
            m_observed =
              p "guarded: %s, concrete memory inside: %b; unguarded: %s, concrete memory inside: %b"
                (match guarded with Some m -> show_mem m | None -> "refused") g_ok (match unguarded with Some m -> cut 200 (show_mem m) | None -> "refused") u_in;
            m_pass = g_ok;
          });
      guard "model_incr_unsigned_wrap_needs_guard" (fun () ->
          (* int a[10] = {0}; unsigned i = 0; a[i] = 7; i--; *)
          let conc = zero10 () in
          (match conc with A c -> c.(0) <- L (CI (zi 7)) | _ -> ());
          let env' = [| Z.of_string "4294967295"; Z.zero; Z.zero |] in
          let m1 = MC.api_set cfg (o1 Z.zero) false MC.api_zero (cell (MC.BVar (Z.zero, Z.zero))) (MC.api_mv_of_int (zi 7)) in
          match m1 with
          | None -> { m_name = "model_incr_unsigned_wrap_needs_guard"; m_bug = "bug_multidim_unsigned_wrap_incr"; m_statement = ""; m_observed = "api_set refused"; m_pass = false }
          | Some m1 ->
              let forget = MC.api_incr_bound cfg (o1 Z.zero) Z.zero None m1 and shift = MC.api_incr_bound cfg (o1 Z.zero) Z.zero (Some Z.minus_one) m1 in
              let f_ok = gamma env' forget conc and s_in = gamma env' shift conc in
              {
                m_name = "model_incr_unsigned_wrap_needs_guard"; m_bug = "bug_multidim_unsigned_wrap_incr";
                m_statement =
                  "after a[i] = 7 with i == 0 and the wrapping i--, api_incr_bound None (what the guarded glue passes) keeps the concrete memory in the environment i == 4294967295; api_incr_bound (Some (-1)), what update_var_references does, excludes it (env_incr does not hold). The guard is not part of the extracted interface";
                m_observed = p "None: %s, concrete memory inside: %b; Some (-1): %s, concrete memory inside: %b" (show_mem forget) f_ok (show_mem shift) s_in;
                m_pass = f_ok;
              });
      guard "model_add_index_is_unchecked" (fun () ->
          (* unsigned char m[2][4]; unsigned char *p = (unsigned char * )&m; p[5] *)
          let ty = MC.TArr (MC.TArr (t_u8, Some (zi 4)), Some (zi 2)) in
          let by_ival = MC.api_ao_of_ival ce ty t_u8 (itv_range (zi 40) (zi 40)) in
          let m00 = MC.AIndex (MC.BConst Z.zero, MC.BConst Z.zero, MC.TArr (t_u8, Some (zi 4)), MC.AIndex (MC.BConst Z.zero, MC.BConst Z.zero, t_u8, MC.ANoOffset t_u8)) in
          let by_add = MC.api_ao_add_index (fun _ -> itv_top) m00 (MC.BConst (zi 5)) in
          let want = [ MC.PIdx Z.one; MC.PIdx Z.one ] in
          let ival_ok = match by_ival with Some off -> paths off = [ want ] | None -> false in
          {
            m_name = "model_add_index_is_unchecked"; m_bug = "bug_multidim_pointer_index_range";
            m_statement =
              "api_ao_of_ival locates bit 40 of unsigned char m[2][4] at m[1][1]. api_ao_add_index on m[0][0] with 5 is the unchecked operation of upstream: the extraction has no range-checked variant, so the repair cannot be shown through it";
            m_observed =
              p "api_ao_of_ival: %s; api_ao_add_index: %s" (match by_ival with Some off -> "m" ^ show_off off | None -> "none") (match by_add with Some off -> "m" ^ show_off off | None -> "none");
            m_pass = ival_ok;
          });
      guard "model_hint_with_equal_bounds_then_update" (fun () ->
          (* int a[8] (zero); int i = 0; array_partition a, 0, i; i = 1; *)
          let conc = A (Array.init 8 (fun _ -> L (CI Z.zero))) in
          let off = MC.ANoOffset (MC.TArr (t_int, Some (zi 8))) in
          let o = o1 Z.zero in
          match MC.api_segmentation_hint cfg o MC.api_zero off [ MC.BConst Z.zero; MC.BVar (Z.zero, Z.zero) ] with
          | None -> { m_name = "model_hint_with_equal_bounds_then_update"; m_bug = "bug_multidim_partition_empty_crash"; m_statement = ""; m_observed = "hint refused"; m_pass = false }
          | Some m1 ->
              let m2 = MC.api_incr_bound cfg o Z.zero None m1 in
              let env' = [| Z.one; Z.zero; Z.zero |] in
              let m3 = MC.api_set cfg (o1 Z.one) false m2 (cell (MC.BVar (Z.zero, Z.zero))) (MC.api_mv_of_int (zi 7)) in
              let ok2 = gamma env' m2 conc in
              let ok3 = match m3 with Some m -> (match conc with A c -> c.(1) <- L (CI (zi 7)) | _ -> ()); gamma env' m conc | None -> false in
              {
                m_name = "model_hint_with_equal_bounds_then_update"; m_bug = "bug_multidim_partition_empty_crash";
                m_statement =
                  "api_segmentation_hint with the bounds 0 and i (i == 0) on the raw zero array, then the assignment i = 1 (api_incr_bound None) and a[i] = 7 (api_set): no exception, and the concrete memory stays in the concretization";
                m_observed = p "after the hint: %s; after i = 1: %s (sound: %b); after a[i] = 7: %s (sound: %b)" (show_mem m1) (show_mem m2) ok2 (match m3 with Some m -> show_mem m | None -> "refused") ok3;
                m_pass = ok2 && ok3;
              });
    ]

  let run () : string * int * mcheck list =
    Hashtbl.reset counters;
    fails := [];
    for case = 0 to random_cases - 1 do
      run_case case
    done;
    offset_checks ();
    let mcs = model_checks () in
    let law_fail = List.length !fails in
    let model_fail = List.length (List.filter (fun m -> not m.m_pass) mcs) in
    let keys =
      [ "cases"; "strong_writes"; "strong_writes_skipped_not_singleton"; "get_after_strong_set"; "get_after_strong_set_exact"; "weak_writes"; "incr_shift"; "incr_forget"; "reads"; "erases";
        "joins"; "widens"; "join_operands"; "join_operand_included_left"; "join_operand_included_right"; "widen_vs_join"; "widen_includes_join"; "inclusion_tests"; "inclusion_true";
        "inclusion_reflexive"; "inclusion_not_reflexive"; "hints"; "overwrites"; "ao_of_ival_cases"; "ao_of_ival_none"; "ao_add_index_cases" ]
    in
    let json =
      J.obj
        [
          ("status", J.str (if law_fail + model_fail = 0 then "passed" else "failed"));
          ( "method",
            J.str
              "each generated case carries a concrete memory (an array of integers or of two-field structs), a concrete environment of three variables and an oracle that contains it through a random sequence of api_set (strong, weak, constant and symbolic bounds), api_get, api_erase, api_extract and api_overwrite, api_incr_bound (shift and forget), api_segmentation_hint, api_join and api_widen with a forked world, and api_is_included; after every step an executable transcription of the concretization (MultidimTypes.gamma, trees without union) checks that the concrete memory is in the abstract one" );
          ("cases", J.int random_cases); ("configurations", J.str "disjunctive invariants off and on; segment limits 3, 4 and 8; two memory shapes");
          ("soundness_failures", J.int law_fail); ("model_check_failures", J.int model_fail);
          ("counters", J.obj (List.map (fun k -> (k, J.int (get k))) keys));
          ( "notes",
            J.str
              "join_operand_included_* and widen_includes_join count the cases where api_is_included holds; it is a sound, incomplete test, so a count below the number of operands is not a failure. A weak update is checked twice: with and without the written cell." );
          ( "model_checks",
            J.list
              (List.map
                 (fun m -> J.obj [ ("name", J.str m.m_name); ("bug_id", J.str m.m_bug); ("statement", J.str m.m_statement); ("observed", J.str m.m_observed); ("passed", J.bool m.m_pass) ])
                 mcs) );
          ( "failure_samples",
            J.list
              (List.map
                 (fun d -> J.obj [ ("case", J.int d.d_case); ("configuration", J.str d.d_cfg); ("operation", J.str d.d_op); ("detail", J.str d.d_detail); ("last_operations", J.list (List.map J.str d.d_trace)) ])
                 (take 20 (List.rev !fails))) );
        ]
    in
    (json, law_fail + model_fail, mcs)
end

(* ------------------------------------------------------------------------ *)
(* Catalogue                                                                *)
(* ------------------------------------------------------------------------ *)

let concrete_reached (base : string) : string list =
  List.sort_uniq compare (List.filter_map (fun l -> match words l with [ id; "reached" ] -> Some id | _ -> None) (read_lines_opt (base ^ ".conc.txt")))

let shows_of (fl : flog) = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) fl.fl_shows [])

let catalogue (mcs : PD.mcheck list) : string list * int * int =
  let not_reproduced = ref 0 and core_unsound = ref 0 in
  let entries =
    List.map
      (fun r ->
        let base = repro_base r in
        let g = parse_log (base ^ "_multidim") and c = parse_log (base ^ "_cvalue") and core = parse_log (base ^ "_core") in
        let conc = concrete_reached base in
        let shown (fl : flog) id = Hashtbl.mem fl.fl_shows id in
        let reproduced, evidence, dead =
          match r.r_kind with
          | Dead ids ->
              let ok = g.fl_crash = None && c.fl_crash = None && g.fl_alarms = 0 && List.for_all (fun id -> List.mem id conc && (not (shown g id)) && shown c id) ids in
              ( ok,
                p "binary reaches [%s]; with -eva-domains multidim Eva shows [%s], %d alarms; without the domain Eva shows [%s]" (String.concat "; " conc)
                  (String.concat "; " (shows_of g)) g.fl_alarms (String.concat "; " (shows_of c)),
                ids )
          | Crash text ->
              let line = log_line_with g text in
              let ok = line <> None && g.fl_rc <> 0 && c.fl_crash = None && List.for_all (shown c) conc in
              ( ok,
                p "with -eva-domains multidim: exit code %d, %s; without the domain: exit code %d, Eva shows [%s]; binary reaches [%s]" g.fl_rc
                  (match line with Some l -> "log line: " ^ l | None -> "text not found in the log") c.fl_rc (String.concat "; " (shows_of c)) (String.concat "; " conc),
                [] )
        in
        if not reproduced then incr not_reproduced;
        let san = match read_lines_opt (base ^ ".san.txt") with l :: _ -> l | [] -> "not run" in
        let core_complete = core.fl_crash = None && core.fl_error = None && List.for_all (shown core) conc in
        let mc = match r.r_model_check with Some name -> List.find_opt (fun (m : PD.mcheck) -> m.PD.m_name = name) mcs | None -> None in
        let mc_ok = match mc with Some m -> m.PD.m_pass | None -> true in
        (* true only where direct calls of the extracted interface establish it; null: not
           decidable through the interface (guard in the caller, or outside the core) *)
        let core_ok = core_complete && mc_ok in
        if not core_ok then incr core_unsound;
        let api_checkable = List.mem r.r_id [ "bug_multidim_union_padding"; "bug_multidim_partition_empty_crash" ] in
        let core_sound = if not core_ok then Some false else if api_checkable then Some true else None in
        let extra =
          match r.r_extra_control with
          | Some (name, opts) ->
              let fl = parse_log (p "%s_%s" base name) in
              [ ("extra_run", J.obj [ ("command", J.str (collapse_ws (p "frama-c -no-unicode %s -eva-domains multidim %s %s" hunt_base opts r.r_file))); ("shows", J.list (List.map J.str (shows_of fl))) ]) ]
          | None -> []
        in
        J.obj
          ([
             ("bug_id", J.str r.r_id); ("hunt_id", J.str r.r_hunt); ("class", J.str "known_bug"); ("category", J.str r.r_category); ("part", J.str "catalogue");
             ("location", J.str r.r_location); ("description", J.str r.r_description); ("sound_behaviour", J.str r.r_sound);
             ("reproducer_file", J.str ("./live/" ^ r.r_file)); ("reproducer", J.str (String.concat "\n" (read_lines_opt r.r_file)));
             ("command", J.str (repro_cmd r ~domain:true)); ("control_command", J.str (repro_cmd r ~domain:false));
             ("concrete_reached", J.list (List.map J.str conc)); ("concrete_sanitizer", J.str san);
             ("framac_multidim_shows", J.list (List.map J.str (shows_of g))); ("framac_control_shows", J.list (List.map J.str (shows_of c)));
             ("framac_multidim_alarms", J.int g.fl_alarms); ("framac_multidim_exit_code", J.int g.fl_rc);
             ("points_dead_for_multidim_but_reached", J.list (List.map J.str dead)); ("observed", J.str evidence);
             ("reproduced_live", J.bool reproduced); ("status", J.str (if reproduced then "reproduced_live" else "not_reproduced_live"));
             ("inside_modelled_core", J.bool r.r_in_core); ("multidim_core_command", J.str (repro_core_cmd r));
             ("multidim_core_shows", J.list (List.map J.str (shows_of core))); ("multidim_core_shows_every_concrete_point", J.bool core_complete);
             ("multidim_core_model_check", J.opt J.str r.r_model_check); ("multidim_core_model_check_passed", J.opt (fun (m : PD.mcheck) -> J.bool m.PD.m_pass) mc);
             ("multidim_core_sound", J.opt J.bool core_sound); ("multidim_core_reproducer_run_ok", J.bool core_ok); ("multidim_core_sound_basis", J.str r.r_core_basis);
           ]
          @ extra))
      repros
  in
  (entries, !not_reproduced, !core_unsound)

(* Candidates the hunt tested and disproved. They rest on its manual
   container runs, which this harness does not replay. *)
let rejected () : string list =
  let entry id loc descr evidence =
    J.obj [ ("bug_id", J.str id); ("class", J.str "rejected"); ("category", J.str "rejected"); ("location", J.str loc); ("description", J.str descr); ("evidence", J.str evidence) ]
  in
  let hunt = "hunt, manual container runs not replayed by this script" in
  [
    entry "cand_multidim_typ_compatible_reinterpretation" "typed_memory.ml (are_typ_compatible), cell_location.ml (of_lval)"
      "Candidate: are_typ_compatible is 'same size', so a cell read through a pointer cast to another scalar type of that size returns an unconverted value. Rejected: Cell_location.of_lval builds a typed offset only when Bit_utils.type_compatible holds; the base goes to top for every cast view tried."
      (hunt ^ "; family pun of Part B under every option set");
    entry "cand_multidim_narrow_unsigned_index_wrap" "segmentation.ml:166-184 (Bound.of_exp)"
      "Candidate: unsigned char or unsigned short index variables that wrap. Rejected: integer promotion puts casts in the bound and in the increment, the bound is non-linear and is made constant at the assignment."
      (hunt ^ "; oracle programs with 8-bit counters in Part B");
    entry "cand_multidim_bound_variable_written_indirectly" "cell_memory.ml (update_var_references)"
      "Candidate: a bound variable modified where update_references does not see it (callee, pointer, assigns clause, memcpy, block exit). Rejected when the call is analysed; the memexec replay is bug_multidim_memexec_stale_bounds." hunt;
    entry "cand_multidim_disjunctive_invariants" "abstract_structure.ml (Disjunction)"
      "Candidate: strong or weak overwrite of a key, key written through a pointer, uninitialized or non-singleton key, struct copy, union inside the struct under -eva-multidim-disjunctive-invariants. No discrepancy."
      (hunt ^ "; family disj of Part B with the option");
    entry "cand_multidim_initialized_claims" "segmentation.ml (update, unify)"
      "Candidate: the domain claims \\initialized for a cell that is not, after loops that may run zero times, run backwards, break or continue. Rejected: every alarm removed concerns a cell written on all paths." hunt;
    entry "cand_multidim_segment_limit_below_three" "parameters.ml (MultidimSegmentLimit)"
      "Candidate: limit_size with a limit of 1 or 2. Rejected: the option parser refuses values below 3." (hunt ^ "; limits 3, 4 and 16 in Part B");
    entry "cand_multidim_degenerate_partition_hints" "typed_memory.ml:531-537 (add_segmentation_bounds)"
      "Candidate: inverted or degenerate array_partition hints on an array that already has a segmentation. Sound: an inverted hint only smashes segments; only the all-equal hint on a raw array crashes (bug_multidim_partition_empty_crash)." hunt;
  ]

(* ------------------------------------------------------------------------ *)
(* Stage check                                                              *)
(* ------------------------------------------------------------------------ *)

let run_check () : unit =
  let oracle = match oracle_c_path with Some pth -> pth | None -> failwith "DIFF_ORACLE_C is not set" in
  let progs = parse_oracle_source oracle in
  let truth_path = match c99_oracle_path with Some pth -> pth | None -> failwith "C99_ORACLE_FILE is not set" in
  let truth, records = parse_oracle_truth progs truth_path in
  let e_json, e_checks, e_fails, e_crashes = part_e truth in
  let core_failing = List.sort_uniq compare (List.filter_map (fun f -> if f.f_part = "E" then Some (prog_of_point f.f_where) else None) !failures) in
  let b_json, attributed, unexplained, failing_programs = part_b progs truth records core_failing in
  ignore unexplained;
  let d_json, d_fails, mcs = PD.run () in
  let cat, not_reproduced, core_unsound = catalogue mcs in
  let all_fails = List.rev !failures in
  let core_fails = List.filter (fun f -> f.f_part = "E" && not f.f_in_control) all_fails in
  let live = List.filter (fun f -> f.f_part = "B") all_fails in
  let live_only = List.filter (fun f -> not f.f_in_control) live in
  let control_fails = List.filter (fun f -> f.f_part = "B-control") all_fails in
  let crashes = List.filter (fun f -> f.f_kind = "crash" && f.f_part <> "E") all_fails in
  let live_unexplained =
    List.filter
      (fun f ->
        f.f_kind = "crash"
        || attribution_of progs core_failing (prog_of_point f.f_where) = None)
      live_only
  in
  let sanitizer = match Sys.getenv_opt "DIFF_ORACLE_SANITIZER" with Some s -> s | None -> "not run" in
  let passed =
    e_fails = 0 && e_crashes = 0 && e_checks > 0 && d_fails = 0 && core_unsound = 0 && not_reproduced = 0 && live_unexplained = [] && control_fails = []
    && Z.sign mutate = 0 && not mc_fault_any
  in
  let report =
    J.obj
      [
        ("schema_version", J.int 1); ("status", J.str (if passed then "passed" else "failed")); ("passed", J.bool passed);
        ("frama_c_version", J.str K.System_config.Version.id); ("ocaml_version", J.str Sys.ocaml_version); ("seed", J.int seed);
        ("random_cases", J.int random_cases);
        ( "config",
          J.obj
            [
              ("base_options", J.str base_opts);
              ("part_b_configurations", J.list (List.map (fun c -> J.str (live_opts c)) cfgs_b));
              ("part_b_controls", J.list (List.map (fun eva -> J.str (control_opts eva)) controls_b));
              ("part_e_configurations", J.list (List.map (fun c -> J.str (core_env c ^ " frama-c -no-unicode " ^ core_opts c)) cfgs_e));
              ("ground_truth_compilers", J.str "gcc and clang, -std=c99 -Wall -Wextra -Werror, -O2 and -O0, byte-identical outputs");
              ("unparsed_value_texts_counted_as_top", J.int !unparsed_values); ("self_test_mutation", J.str (Z.to_string mutate)); ("self_test_core_fault", J.str mc_fault_kind);
            ] );
        ( "part_a_oracle",
          J.obj [ ("four_way_agreement", J.bool true); ("records", J.int records); ("programs", J.int (List.length progs)); ("sanitizers", J.str sanitizer) ] );
        ("part_b_live_multidim", b_json); ("part_d_direct_calls", d_json); ("part_e_multidim_core", e_json);
        ( "framac",
          J.obj
            [
              ("failures_not_in_control_run", J.int (List.length live_only)); ("failures_attributed_to_known_bugs", J.int attributed);
              ("failures_unexplained", J.int (List.length live_unexplained)); ("oracle_programs_with_failures", J.int failing_programs);
              ("failures_also_in_control_run", J.int (List.length live - List.length live_only)); ("control_run_failures", J.int (List.length control_fails));
              ("crashes", J.int (List.length crashes)); ("catalogued_defects", J.int (List.length cat)); ("catalogued_defects_not_reproduced", J.int not_reproduced);
              ("catalogued_defects_where_multidim_core_fails", J.int core_unsound);
            ] );
        ("known_bugs", J.list cat); ("rejected_candidates", J.list (rejected ())); ("documented_preconditions", J.list []);
        ("framac_unexplained_samples", J.list (List.map json_failure (take 60 live_unexplained)));
        ("framac_attributed_samples", J.list (List.map json_failure (take 40 (List.filter (fun f -> not (List.memq f live_unexplained)) live_only))));
        ("framac_control_failure_samples", J.list (List.map json_failure (take 20 control_fails)));
        ("multidim_core_failure_samples", J.list (List.map json_failure (take 60 core_fails)));
      ]
  in
  (match out_path with Some pth -> write_file pth (report ^ "\n") | None -> print_endline report);
  prerr_endline
    (p "[diff] status %s: %d oracle records; live failures not in control %d (attributed %d, unexplained %d), control failures %d, crashes %d; catalogue %d (%d not reproduced); Multidim_core: %d checks, %d soundness failures, %d crashes; direct calls: %d failures"
       (if passed then "passed" else "failed") records (List.length live_only) attributed (List.length live_unexplained) (List.length control_fails) (List.length crashes)
       (List.length cat) not_reproduced e_checks e_fails e_crashes d_fails);
  if e_checks = 0 then prerr_endline "[diff] WARNING: Part E ran 0 checks";
  List.iter (fun f -> prerr_endline (p "[diff] MULTIDIM_CORE %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 40 core_fails);
  List.iter (fun f -> prerr_endline (p "[diff] LIVE %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 40 live_unexplained);
  List.iter (fun f -> prerr_endline (p "[diff] CONTROL %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 10 control_fails);
  List.iter (fun (d : PD.dfail) -> prerr_endline (p "[diff] DIRECT case %d (%s) %s: %s | %s" d.PD.d_case d.PD.d_cfg d.PD.d_op d.PD.d_detail (String.concat " <- " d.PD.d_trace))) (take 10 (List.rev !PD.fails));
  if not passed then exit 1

let run () = match stage with "gen" -> run_gen () | "check" -> run_check () | _ -> ()
let () = K.Boot.Main.extend run
