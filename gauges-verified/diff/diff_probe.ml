(* Differential probe for the gauges domain of Frama-C 34.0~beta
   (plugins/eva/src/domains/gauges/gauges_domain.ml) and for the verified
   Gauges_core extraction (rocq/extracted/gauges_core_rocq.ml).

   Ground truth is always a real C execution:
     A. the C99 gauges oracle built four ways (gcc/clang, -O2/-O0) by
        run_diff.sh, byte-identical outputs required;
     B. live `frama-c -eva -eva-domains gauges` on the oracle programs: every
        snapshot and final value printed by the oracle must lie in the set
        Frama-C reports at the same program point (Frama_C_show_each), for
        several option sets, with a cvalue-only run as control;
     C. seeded generated loop snippets (strides of both signs, nested loops,
        conditional updates, pointer stepping, unsigned wraparound, narrowing
        casts, guards on affine variables, break/continue, goto into and out
        of loops, calls, recursion), run concretely (four compilers, plus a
        sanitizer build per snippet that rejects undefined behaviour) and
        analysed under several kernel and Eva option sets, each paired with
        a control run without the gauges domain;
     D. direct calls of the installed Eva__Gauges_domain.D (loop-stack
        operations only: the state type is abstract in the installed .mli);
     E. the extracted Gauges_core, registered by this plug-in as the Eva
        domains "gauges-core" (verified operations) and
        "gauges-core-upstream" (faithful-upstream variants), run by Eva on
        the oracle programs and the snippets and checked against the same
        concrete records.

   The plugin has two stages, selected by DIFF_STAGE (see run_diff.sh):
     gen    writes oracle_harness.c, snippets.c, the reproducers of the
            catalogued defects and runs.txt (one frama-c run per line);
     check  reads the concrete outputs and the frama-c logs, runs Part D,
            and writes the JSON report (DIFF_OUT).
   Without DIFF_STAGE the plug-in only registers the Gauges_core domains.

   A record of a concrete run is compared under an option set only when the
   run met, before that record, no event the option set raises a true alarm
   on (unsigned wraparound, out-of-range conversion to a signed or unsigned
   type): Eva legitimately drops the executions that violate an alarm.
   A miss that the control run shows too is not attributed to the gauges
   domain.

   The report is "passed" when the four-way oracle agreed, every catalogued
   live defect still reproduces, and Gauges_core shows no soundness or crash
   failure. Live Frama-C defects never fail the report:
   they are recorded in it. *)

module K = Frama_c_kernel
module GD = Eva__Gauges_domain.D

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON, text helpers                                  *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> ( try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 150
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "none"
let oracle_c_path = Sys.getenv_opt "DIFF_ORACLE_C"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let batch_timeout = getenv_int "DIFF_BATCH_TIMEOUT" 240
let single_timeout = getenv_int "DIFF_SINGLE_TIMEOUT" 60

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
let pick arr = arr.(rng_int (Array.length arr))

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
  let rec same i j = j >= m || (String.unsafe_get s (i + j) = String.unsafe_get sub j && same i (j + 1)) in
  let rec go i = if i + m > n then -1 else if same i 0 then i else go (i + 1) in
  if m = 0 then from else go (max 0 from)

let contains s sub = find_sub s sub 0 >= 0

let collapse_ws (s : string) : string =
  let buf = Buffer.create (String.length s) in
  let sp = ref true in
  String.iter
    (fun c ->
      if c = ' ' || c = '\n' || c = '\r' || c = '\t' then begin
        if not !sp then Buffer.add_char buf ' ';
        sp := true
      end
      else begin
        Buffer.add_char buf c;
        sp := false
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

(* interval hull of a list of sets: None when empty or bottom only *)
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
  fl_unproved : (string, unit) Hashtbl.t; (* checks with a status other than valid *)
  mutable fl_alarms : int;
  mutable fl_crash : string option; (* decisive lines of an abnormal end *)
  mutable fl_error : string option; (* exit code 1: user error reported by Frama-C, the analysis itself ended *)
}

let crash_markers = [ "Unexpected error"; "Please report as 'crash'"; "Stack overflow"; "Out of memory"; "Fatal error"; "Assertion failed"; "Assert_failure" ]

let parse_log (base : string) : flog =
  let path = base ^ ".log" in
  let rc = match read_lines_opt (base ^ ".rc") with l :: _ -> ( try int_of_string (String.trim l) with _ -> -1) | [] -> -1 in
  let fl = { fl_present = Sys.file_exists path; fl_rc = rc; fl_shows = Hashtbl.create 997; fl_unproved = Hashtbl.create 97; fl_alarms = 0; fl_crash = None; fl_error = None } in
  let lines = Array.of_list (read_lines_opt path) in
  let n = Array.length lines in
  let seen : (string * string, unit) Hashtbl.t = Hashtbl.create 4099 in
  let block i =
    (* the message starting at line i with its indented continuation lines *)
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
      (match find_sub txt "check '" 0 with
      | -1 -> ()
      | s -> (
          let s = s + 7 in
          match String.index_from_opt txt s '\'' with
          | Some e when contains txt "got status" || contains txt "got final status" ->
              if not (contains txt "status valid") then Hashtbl.replace fl.fl_unproved (String.sub txt s (e - s)) ()
          | _ -> ()));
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

type verdict = VOk | VReach | VValue of string

let check_point (fl : flog) (name : string) (v : Z.t) : verdict =
  match Hashtbl.find_opt fl.fl_shows name with
  | None -> VReach
  | Some sets -> if List.exists (aset_mem v) !sets then VOk else VValue (String.concat " U " (List.map aset_str (take 4 !sets)))

(* ------------------------------------------------------------------------ *)
(* Option sets                                                              *)
(* ------------------------------------------------------------------------ *)

let ev_uwrap = 1 (* unsigned 32-bit addition, subtraction, negation wrapped *)
let ev_sdown = 2 (* out-of-range value converted to a signed type *)
let ev_udown = 4 (* out-of-range value converted to an unsigned type *)

type cfg = {
  c_name : string;
  c_opts : string; (* kernel and Eva options, without the domain selection *)
  c_excl : int; (* events on which this option set raises a true alarm *)
}

let base_opts = "-eva -eva-no-show-progress -eva-msg-key=-initial-state,-final-states,-summary -eva-unroll-recursive-calls 12"

(* Part B: the oracle programs contain intended wraparound and narrowing,
   so only option sets that raise no true alarm on them are used. *)
let cfgs_b =
  [
    { c_name = "default"; c_opts = ""; c_excl = 0 };
    { c_name = "slevel20"; c_opts = "-eva-slevel 20"; c_excl = 0 };
    { c_name = "nounroll"; c_opts = "-eva-auto-loop-unroll 0"; c_excl = 0 };
    { c_name = "nwso"; c_opts = "-no-warn-signed-overflow"; c_excl = 0 };
  ]

let cfgs_c =
  [
    { c_name = "default"; c_opts = ""; c_excl = 0 };
    { c_name = "wuo"; c_opts = "-warn-unsigned-overflow"; c_excl = ev_uwrap };
    { c_name = "nwso"; c_opts = "-no-warn-signed-overflow"; c_excl = 0 };
    { c_name = "wsd"; c_opts = "-warn-signed-downcast"; c_excl = ev_sdown };
    { c_name = "wud"; c_opts = "-warn-unsigned-downcast"; c_excl = ev_udown };
    { c_name = "nwpd"; c_opts = "-no-warn-pointer-downcast"; c_excl = 0 };
    { c_name = "slevel3"; c_opts = "-eva-slevel 3"; c_excl = 0 };
    { c_name = "slevel7"; c_opts = "-eva-slevel 7"; c_excl = 0 };
    { c_name = "slevel25"; c_opts = "-eva-slevel 25"; c_excl = 0 };
    { c_name = "nounroll"; c_opts = "-eva-auto-loop-unroll 0"; c_excl = 0 };
    { c_name = "minunroll2_slevel5"; c_opts = "-eva-min-loop-unroll 2 -eva-slevel 5"; c_excl = 0 };
    { c_name = "wdelay1_slevel2"; c_opts = "-eva-widening-delay 1 -eva-slevel 2"; c_excl = 0 };
    { c_name = "slevel12"; c_opts = "-eva-slevel 12"; c_excl = 0 };
    { c_name = "nounroll_slevel5"; c_opts = "-eva-auto-loop-unroll 0 -eva-slevel 5"; c_excl = 0 };
  ]

let cmd_opts (c : cfg) ~(gauges : bool) = p "%s %s%s" base_opts (if gauges then "-eva-domains gauges " else "") c.c_opts
let log_base part (c : cfg) ~(gauges : bool) = p "fc_%s_%s_%s" part c.c_name (if gauges then "gauges" else "cvalue")

(* Part E: Gauges_core runs as the Eva domains "gauges-core" (verified
   operations) and "gauges-core-upstream" (faithful-upstream variants), which
   this very plug-in registers when it is loaded. *)
let core_kinds = [ ("core", "gauges-core", "E"); ("coreup", "gauges-core-upstream", "E-upstream") ]
let cfgs_e_b = List.filter (fun c -> List.mem c.c_name [ "default"; "nounroll" ]) cfgs_b
let cfgs_e_c = List.filter (fun c -> List.mem c.c_name [ "default"; "wuo"; "nwso"; "slevel7"; "nounroll"; "nounroll_slevel5" ]) cfgs_c
let core_opts (c : cfg) (domain : string) = p "-load-module ./diff_probe.cmxs %s -eva-domains %s %s" base_opts domain c.c_opts
let core_log part (c : cfg) (kind : string) = p "fc_%s_%s_%s" part c.c_name kind

(* ------------------------------------------------------------------------ *)
(* Part B: the oracle programs                                              *)
(* ------------------------------------------------------------------------ *)

type oprog = {
  o_id : int;
  o_name : string;
  o_ins : (string * string * string) list; (* parameter, lo, hi *)
  o_obs : (string * string) list; (* observed local, kind (int uint long ulong ofs) *)
  o_header : string; (* static void prog_<n>(...) *)
  o_body : string list; (* lines between the opening brace and the epilogue *)
}

let parse_oracle_source (path : string) : oprog list =
  let lines = read_lines path in
  let progs = ref [] in
  let cur = ref None in
  let in_body = ref false and in_epilogue = ref false in
  List.iter
    (fun raw ->
      let l = if String.length raw > 0 && raw.[String.length raw - 1] = '\r' then String.sub raw 0 (String.length raw - 1) else raw in
      if starts_with "/* PROG-BEGIN id=" l then begin
        match words l with
        | _ :: _ :: id :: name :: _ ->
            let id = int_of_string (String.sub id 3 (String.length id - 3)) in
            let name = String.sub name 5 (String.length name - 5) in
            cur := Some { o_id = id; o_name = name; o_ins = []; o_obs = []; o_header = ""; o_body = [] };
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

let param_types (header : string) : string list =
  match (String.index_opt header '(', String.rindex_opt header ')') with
  | Some a, Some b ->
      List.map (fun prm -> match words prm with t :: _ -> t | [] -> "int32_t") (String.split_on_char ',' (String.sub header (a + 1) (b - a - 1)))
  | _ -> []

let gen_oracle_harness (progs : oprog list) : string =
  let b = Buffer.create 200000 in
  let add fmt = Printf.ksprintf (Buffer.add_string b) fmt in
  add "/* Generated by diff_probe.ml (stage gen) from c99_gauges_oracle.c. */\n#include <stdint.h>\n#include \"__fc_builtin.h\"\n\n";
  List.iter
    (fun pr ->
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

(* ------------------------------------------------------------------------ *)
(* Part C: generated snippets                                               *)
(* ------------------------------------------------------------------------ *)

type ty = I8 | U8 | I16 | U16 | I32 | U32 | I64

let cty = function I8 -> "int8_t" | U8 -> "uint8_t" | I16 -> "int16_t" | U16 -> "uint16_t" | I32 -> "int32_t" | U32 -> "uint32_t" | I64 -> "int64_t"
let cvm = function I8 -> "CV_I8" | U8 -> "CV_U8" | I16 -> "CV_I16" | U16 -> "CV_U16" | I32 -> "CV_I32" | U32 -> "CV_U32" | I64 -> "CV_I64"
let is_narrow = function I8 | U8 | I16 | U16 -> true | _ -> false

type sb = {
  s_k : int;
  s_buf : Buffer.t; (* body of snip_<k> *)
  s_pre : Buffer.t; (* helper functions emitted before it *)
  mutable s_pt : int;
  mutable s_ind : int;
  mutable s_ins : (int * int) list; (* inclusive input ranges, in IN index order *)
  mutable s_family : string;
}

let line sb fmt =
  Printf.ksprintf
    (fun s ->
      Buffer.add_string sb.s_buf (String.make (4 * sb.s_ind) ' ');
      Buffer.add_string sb.s_buf s;
      Buffer.add_char sb.s_buf '\n')
    fmt

let pre sb fmt = Printf.ksprintf (fun s -> Buffer.add_string sb.s_pre s; Buffer.add_char sb.s_pre '\n') fmt
let opn sb fmt = Printf.ksprintf (fun s -> line sb "%s" s; sb.s_ind <- sb.s_ind + 1) fmt
let cls sb = sb.s_ind <- sb.s_ind - 1; line sb "}"
let cls_with sb fmt = Printf.ksprintf (fun s -> sb.s_ind <- sb.s_ind - 1; line sb "%s" s) fmt
let newpt sb = sb.s_pt <- sb.s_pt + 1; sb.s_pt
let snap sb v = line sb "P(%d, %d, %s);" sb.s_k (newpt sb) v
let snap_ofs sb pv arr = line sb "PO(%d, %d, %s, %s);" sb.s_k (newpt sb) pv arr
let reach sb = snap sb "0"
let pre_snap sb v = pre sb "    P(%d, %d, %s);" sb.s_k (newpt sb) v

let check sb cond =
  let pt = newpt sb in
  line sb "/*@ check ck%d_%d: %s; */" sb.s_k pt cond;
  line sb "CK(%d, %d, %s);" sb.s_k pt cond

let input sb name hi =
  let idx = List.length sb.s_ins in
  sb.s_ins <- sb.s_ins @ [ (0, hi) ];
  line sb "int %s = IN(%d, 0, %d);" name idx hi

(* statement "name += s" in the syntax of the type *)
let upd ((name, t) : string * ty) (s : int) : string =
  let a = abs s in
  match t with
  | I32 | I64 -> (
      match rng_int 3 with
      | 0 -> if s > 0 then p "%s += %d;" name a else p "%s -= %d;" name a
      | 1 -> if s > 0 then p "%s = %s + %d;" name name a else p "%s = %s - %d;" name name a
      | _ -> if s = 1 then p "%s++;" name else if s = -1 then p "%s--;" name else if s > 0 then p "%s = %d + %s;" name a name else p "%s = -%d + %s;" name a name)
  | U32 -> if s > 0 then p "%s = U_ADD(%s, %dU);" name name a else p "%s = U_SUB(%s, %dU);" name name a
  | _ -> if s > 0 then p "%s = %s(%s + %d);" name (cvm t) name a else p "%s = %s(%s - %d);" name (cvm t) name a

let rels = [| "<"; "<="; ">"; ">="; "=="; "!=" |]
let strides = [| 1; 1; 2; 3; -1; -2; -3; 7; -7; 5 |]

let init_of (t : ty) : string =
  match t with
  | I32 | I64 -> string_of_int (rng_range (-20) 20)
  | U32 -> if rng_bool () then p "%dU" (rng_range 0 30) else p "%uU" (4294967295 - rng_range 0 12)
  | I8 -> string_of_int (if rng_bool () then rng_range (-10) 10 else pick [| 120; 125; -125; -128; 127 |])
  | U8 -> string_of_int (if rng_bool () then rng_range 0 20 else pick [| 250; 255; 0; 3 |])
  | I16 -> string_of_int (if rng_bool () then rng_range (-50) 50 else pick [| 32760; 32767; -32768; -32760 |])
  | U16 -> string_of_int (if rng_bool () then rng_range 0 50 else pick [| 65530; 65535; 0; 2 |])

let pick_ty () = pick [| I32; I32; I32; I32; I64; I8; U8; I16; U16; U32 |]

(* guard "v REL K" on a variable holding small values; K near its range *)
let guard_on (name : string) (init : int) (s : int) (n : int) : string =
  let k = init + (s * rng_range 0 n) + rng_range (-1) 1 in
  p "%s %s %d" name (pick rels) k

type lv = { v_name : string; v_ty : ty; v_init : string; v_stride : int }

let int_init (v : lv) = try int_of_string v.v_init with _ -> 0
let small (v : lv) = v.v_ty = I32 || v.v_ty = I64

(* loop over i from 0 to n-1 in one of several syntactic forms; [body]
   emits the statements; [can_continue] tells the body that the counter is
   stepped by the loop header *)
let loop_over sb ~(i : string) ~(n : string) (body : can_continue:bool -> unit) : unit =
  match rng_int 6 with
  | 0 ->
      opn sb "while (%s < %s) {" i n;
      body ~can_continue:false;
      line sb "%s++;" i;
      cls sb
  | 1 ->
      opn sb "for (%s = 0; %s < %s; %s++) {" i i n i;
      body ~can_continue:true;
      cls sb
  | 2 ->
      opn sb "if (%s > 0) {" n;
      opn sb "do {";
      body ~can_continue:false;
      line sb "%s++;" i;
      cls_with sb "} while (%s < %s);" i n;
      cls sb
  | 3 ->
      opn sb "while (1) {";
      opn sb "if (%s >= %s) {" i n;
      line sb "break;";
      cls sb;
      body ~can_continue:false;
      line sb "%s = %s + 1;" i i;
      cls sb
  | 4 ->
      opn sb "while (%s != %s) {" i n;
      body ~can_continue:false;
      line sb "%s += 1;" i;
      cls sb
  | _ ->
      opn sb "for (%s = 0; %s <= %s - 1; %s += 1) {" i i n i;
      body ~can_continue:true;
      cls sb

let declare sb (v : lv) = line sb "%s %s = %s;" (cty v.v_ty) v.v_name v.v_init

let mk_vars (names : string list) : lv list =
  List.map
    (fun nm ->
      let t = pick_ty () in
      { v_name = nm; v_ty = t; v_init = init_of t; v_stride = pick strides })
    names

let snap_all sb (vars : lv list) = List.iter (fun v -> snap sb v.v_name) vars

let after_checks sb (vars : lv list) (n : int) =
  List.iter
    (fun v ->
      if small v && rng_int 3 = 0 then check sb (guard_on v.v_name (int_init v) v.v_stride n))
    vars

let fam_affine sb =
  sb.s_family <- "affine";
  let nmax = rng_range 4 12 in
  input sb "n" nmax;
  let vars = mk_vars (take (rng_range 2 4) [ "x"; "y"; "z"; "w" ]) in
  List.iter (declare sb) vars;
  line sb "int i = 0;";
  line sb "int d = 0;";
  let smalls = List.filter small vars in
  let g = match smalls with [] -> None | l -> Some (List.nth l (rng_int (List.length l))) in
  loop_over sb ~i:"i" ~n:"n" (fun ~can_continue ->
      (match g with
      | Some g when rng_bool () ->
          opn sb "if (%s) {" (guard_on g.v_name (int_init g) g.v_stride nmax);
          List.iter (fun v -> if v.v_name <> g.v_name then snap sb v.v_name) vars;
          snap sb "i";
          if rng_bool () then begin
            cls_with sb "} else {";
            sb.s_ind <- sb.s_ind + 1;
            List.iter (fun v -> if v.v_name <> g.v_name then snap sb v.v_name) vars
          end;
          cls sb
      | _ -> ());
      List.iter
        (fun v ->
          match rng_int 7 with
          | 0 ->
              opn sb "if (i %% 2 == 0) {";
              line sb "%s" (upd (v.v_name, v.v_ty) v.v_stride);
              cls sb
          | 1 when g <> None ->
              let g = Option.get g in
              opn sb "if (%s) {" (guard_on g.v_name (int_init g) g.v_stride nmax);
              line sb "%s" (upd (v.v_name, v.v_ty) v.v_stride);
              cls_with sb "} else {";
              sb.s_ind <- sb.s_ind + 1;
              line sb "%s" (upd (v.v_name, v.v_ty) (pick strides));
              cls sb
          | _ -> line sb "%s" (upd (v.v_name, v.v_ty) v.v_stride))
        vars;
      (match g with
      | Some g when rng_bool () ->
          let a = pick [| 2; 3; -1; -2; 4 |] and b = rng_range (-9) 9 in
          (match rng_int 3 with
          | 0 -> line sb "d = %d * %s + %d;" a g.v_name b
          | 1 -> line sb "d = %d - %s * %d;" b g.v_name a
          | _ -> line sb "d = -%s + %d;" g.v_name b);
          snap sb "d"
      | _ -> ());
      if can_continue && rng_int 4 = 0 then begin
        opn sb "if (i %% 3 == 1) {";
        line sb "continue;";
        cls sb
      end;
      (match g with
      | Some g when rng_int 5 = 0 ->
          opn sb "if (%s) {" (guard_on g.v_name (int_init g) g.v_stride nmax);
          line sb "break;";
          cls sb
      | _ -> ());
      snap sb "i";
      List.iter (fun v -> if rng_bool () then snap sb v.v_name) vars);
  snap_all sb vars;
  snap sb "i";
  snap sb "d";
  (match g with
  | Some g ->
      opn sb "if (%s) {" (guard_on g.v_name (int_init g) g.v_stride nmax);
      snap_all sb vars;
      snap sb "i";
      cls_with sb "} else {";
      sb.s_ind <- sb.s_ind + 1;
      snap_all sb vars;
      cls sb
  | None -> ());
  after_checks sb vars nmax;
  reach sb

let fam_nested sb =
  sb.s_family <- "nested";
  let n1 = rng_range 3 6 and n2 = rng_range 2 5 in
  input sb "n" n1;
  input sb "m" n2;
  let x = { v_name = "x"; v_ty = I32; v_init = init_of I32; v_stride = pick strides } in
  let y = { v_name = "y"; v_ty = pick [| I32; I32; I64; I16; U8 |]; v_init = "0"; v_stride = pick strides } in
  let z = { v_name = "z"; v_ty = I32; v_init = init_of I32; v_stride = pick strides } in
  List.iter (declare sb) [ x; y; z ];
  line sb "int i = 0;";
  line sb "int j = 0;";
  line sb "int k = 0;";
  line sb "int w = 0;";
  let bound = pick [| "m"; "m"; "i"; "3"; "n - i"; "i + 1" |] in
  let depth3 = rng_int 3 = 0 in
  loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
      if rng_bool () then line sb "%s" (upd (x.v_name, x.v_ty) x.v_stride);
      line sb "j = 0;";
      loop_over sb ~i:"j" ~n:bound (fun ~can_continue ->
          line sb "%s" (upd (y.v_name, y.v_ty) y.v_stride);
          (match rng_int 4 with
          | 0 -> line sb "z = z + x;"
          | 1 -> line sb "%s" (upd (z.v_name, z.v_ty) z.v_stride)
          | 2 -> line sb "z = x + j;"
          | _ -> ());
          if rng_bool () then begin
            opn sb "if (%s) {" (guard_on (pick [| "z"; "x"; "j" |]) (int_init z) z.v_stride 6);
            snap sb "x";
            snap sb "y";
            snap sb "i";
            cls sb
          end;
          if depth3 then begin
            opn sb "for (k = 0; k < %d; k++) {" (rng_range 2 3);
            line sb "w += %d;" (pick [| 1; 2; -1; 3 |]);
            if rng_bool () then snap sb "w";
            cls sb
          end;
          if can_continue && rng_int 4 = 0 then begin
            opn sb "if (j == 1) {";
            line sb "continue;";
            cls sb
          end;
          if rng_int 5 = 0 then begin
            opn sb "if (%s) {" (guard_on "z" (int_init z) z.v_stride 6);
            line sb "break;";
            cls sb
          end;
          snap sb "y";
          snap sb "z";
          snap sb "j");
      (match rng_int 4 with
      | 0 -> line sb "%s" (upd (z.v_name, z.v_ty) (pick strides))
      | 1 -> line sb "%s" (upd (x.v_name, x.v_ty) x.v_stride)
      | 2 -> line sb "y = 0;"
      | _ -> ());
      snap sb "x";
      snap sb "z";
      snap sb "j");
  snap_all sb [ x; y; z ];
  snap sb "i";
  snap sb "j";
  snap sb "w";
  opn sb "if (%s) {" (guard_on "x" (int_init x) x.v_stride n1);
  snap_all sb [ y; z ];
  snap sb "i";
  cls sb;
  after_checks sb [ x; z ] n1;
  reach sb

let fam_ptr sb =
  sb.s_family <- "pointer";
  let t = pick [| I8; I16; I32; I64 |] in
  let s = rng_range 1 3 and nmax = rng_range 4 10 and c0 = rng_range 0 2 in
  let sz = c0 + (s * nmax) + 4 in
  input sb "n" nmax;
  line sb "%s a[%d] = {0};" (cty t) sz;
  line sb "%s b[8] = {0};" (cty t);
  line sb "%s *p = a + %d;" (cty t) c0;
  line sb "%s *q = a + %d + %d * n;" (cty t) c0 s;
  line sb "%s *e = &a[%d] + n * %d;" (cty t) c0 s;
  line sb "int i = 0;";
  line sb "int cnt = 0;";
  line sb "int d = 0;";
  let inner () =
    (match rng_int 6 with
    | 0 ->
        opn sb "if (p == b) {";
        reach sb;
        cls sb
    | 1 ->
        opn sb "if (p != 0) {";
        line sb "cnt++;";
        cls sb
    | 2 ->
        opn sb "if (p < a + %d) {" (rng_range 1 (sz - 2));
        snap sb "i";
        snap sb "cnt";
        cls sb
    | 3 ->
        opn sb "if (p == &a[%d]) {" (rng_range 0 (sz - 2));
        snap sb "i";
        cls_with sb "} else {";
        sb.s_ind <- sb.s_ind + 1;
        snap sb "cnt";
        cls sb
    | 4 ->
        opn sb "if (p >= e) {";
        snap sb "i";
        cls sb
    | _ -> ());
    snap_ofs sb "p" "a"
  in
  (match rng_int 6 with
  | 0 ->
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "*p = (%s)i;" (cty t);
          line sb "p += %d;" s;
          inner ())
  | 1 ->
      opn sb "for (p = a + %d; p < e; p += %d) {" c0 s;
      line sb "cnt++;";
      inner ();
      cls sb
  | 2 ->
      opn sb "while (p != e) {";
      line sb "p = p + %d;" s;
      line sb "cnt += 2;";
      inner ();
      cls sb
  | 3 ->
      opn sb "while (q > a + %d) {" c0;
      line sb "q -= %d;" s;
      line sb "cnt++;";
      line sb "*q = (%s)cnt;" (cty t);
      snap_ofs sb "q" "a";
      inner ();
      cls sb
  | 4 ->
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "p = p + %d;" s;
          line sb "q = q - %d;" s;
          opn sb "if (p < q) {";
          line sb "cnt++;";
          cls sb;
          snap_ofs sb "q" "a";
          inner ())
  | _ ->
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "p = (%s *)((uintptr_t)p + %d * sizeof(%s));" (cty t) s (cty t);
          line sb "cnt += 3;";
          inner ()));
  snap_ofs sb "p" "a";
  snap_ofs sb "q" "a";
  snap sb "cnt";
  snap sb "i";
  line sb "d = (int)(p - a);";
  snap sb "d";
  opn sb "if (p == e) {";
  snap sb "cnt";
  snap_ofs sb "p" "a";
  cls_with sb "} else {";
  sb.s_ind <- sb.s_ind + 1;
  snap sb "cnt";
  cls sb;
  opn sb "if (p <= a + %d) {" (rng_range 0 (sz - 2));
  snap sb "i";
  snap sb "cnt";
  cls sb;
  reach sb

let fam_goto sb =
  let nmax = rng_range 5 12 in
  input sb "n" nmax;
  let s1 = pick [| 1; 2; 3; -2; 5 |] and s2 = pick [| 1; 2; 3; -1; 4 |] in
  line sb "int i = 0;";
  line sb "int j = 0;";
  line sb "int x = %d;" (rng_range (-5) 5);
  line sb "int y = %d;" (rng_range (-5) 5);
  match rng_int 6 with
  | 0 ->
      sb.s_family <- "goto_into_loop";
      input sb "sel" 1;
      opn sb "if (sel) {";
      line sb "x = %d;" (rng_range 3 9);
      line sb "goto inside;";
      cls sb;
      opn sb "while (i < n) {";
      line sb "x += %d;" s1;
      sb.s_ind <- sb.s_ind - 1;
      line sb "inside:";
      sb.s_ind <- sb.s_ind + 1;
      line sb "i++;";
      line sb "y += %d;" s2;
      snap sb "i";
      snap sb "x";
      snap sb "y";
      cls sb;
      snap sb "i";
      snap sb "x";
      snap sb "y";
      reach sb
  | 1 ->
      sb.s_family <- "goto_out_of_nest";
      let lim = rng_range 5 30 in
      opn sb "for (i = 0; i < n; i++) {";
      opn sb "for (j = 0; j < n; j++) {";
      line sb "x += %d;" (abs s1);
      line sb "y += %d;" s2;
      opn sb "if (x > %d) {" lim;
      line sb "goto out;";
      cls sb;
      snap sb "x";
      cls sb;
      snap sb "y";
      cls sb;
      sb.s_ind <- sb.s_ind - 1;
      line sb "out:";
      sb.s_ind <- sb.s_ind + 1;
      snap sb "x";
      snap sb "y";
      snap sb "i";
      snap sb "j";
      reach sb
  | 2 ->
      sb.s_family <- "goto_irreducible";
      line sb "x = 0;";
      opn sb "if (n & 1) {";
      line sb "goto lb;";
      cls sb;
      sb.s_ind <- sb.s_ind - 1;
      line sb "la:";
      sb.s_ind <- sb.s_ind + 1;
      line sb "x += %d;" (abs s1);
      line sb "y += %d;" s2;
      snap sb "x";
      sb.s_ind <- sb.s_ind - 1;
      line sb "lb:";
      sb.s_ind <- sb.s_ind + 1;
      line sb "x += %d;" (abs s2);
      line sb "i++;";
      snap sb "x";
      snap sb "y";
      snap sb "i";
      opn sb "if (x < n) {";
      line sb "goto la;";
      cls sb;
      snap sb "x";
      snap sb "y";
      snap sb "i";
      reach sb
  | 3 ->
      sb.s_family <- "goto_between_loops";
      let at = rng_range 1 4 in
      opn sb "while (i < n) {";
      line sb "i++;";
      line sb "x += %d;" s1;
      opn sb "if (i == %d) {" at;
      line sb "goto second;";
      cls sb;
      cls sb;
      opn sb "for (i = 0; i < 3; i++) {";
      opn sb "for (j = 0; j < 4; j++) {";
      line sb "y += %d;" s2;
      sb.s_ind <- sb.s_ind - 1;
      line sb "second:";
      sb.s_ind <- sb.s_ind + 1;
      line sb "y += 1;";
      snap sb "y";
      snap sb "x";
      snap sb "i";
      snap sb "j";
      cls sb;
      cls sb;
      snap sb "x";
      snap sb "y";
      snap sb "i";
      snap sb "j";
      reach sb
  | 4 ->
      sb.s_family <- "goto_reenter_inner";
      let at = rng_range 2 7 in
      line sb "int w = 0;";
      opn sb "for (i = 0; i < n; i++) {";
      line sb "x += %d;" s1;
      sb.s_ind <- sb.s_ind - 1;
      line sb "again:";
      sb.s_ind <- sb.s_ind + 1;
      opn sb "for (j = 0; j < 3; j++) {";
      line sb "w++;";
      line sb "y += %d;" s2;
      opn sb "if (w == %d) {" at;
      line sb "goto again;";
      cls sb;
      snap sb "w";
      snap sb "y";
      cls sb;
      snap sb "x";
      cls sb;
      snap sb "w";
      snap sb "x";
      snap sb "y";
      snap sb "i";
      reach sb
  | _ ->
      sb.s_family <- "switch_into_loop";
      line sb "int cnt = n + 1;";
      line sb "int rounds = (cnt + 3) / 4;";
      opn sb "switch (cnt %% 4) {";
      line sb "case 0:";
      opn sb "do {";
      line sb "x += %d;" s1;
      line sb "case 3:";
      line sb "x += %d;" s1;
      line sb "y += %d;" s2;
      line sb "case 2:";
      line sb "x += %d;" s1;
      line sb "case 1:";
      line sb "x += %d;" s1;
      line sb "i++;";
      snap sb "x";
      snap sb "y";
      cls_with sb "} while (--rounds > 0);";
      cls sb;
      snap sb "x";
      snap sb "y";
      snap sb "i";
      snap sb "rounds";
      reach sb

let fam_call sb =
  sb.s_family <- "call";
  let k = sb.s_k in
  let nmax = rng_range 3 6 in
  let a0 = rng_range (-5) 5 and st = pick [| 1; 2; 3; -2; 4 |] and rs = pick [| 1; 2; 3 |] in
  let la = pick [| 2; 3; -1; 5 |] and lb = rng_range (-7) 7 in
  pre sb "static int h%d_sum(int size, int step)\n{\n    int k = 0;\n    int acc = %d;\n    while (k < size) {\n        acc += step;\n        k++;\n    }" k a0;
  pre_snap sb "acc";
  pre_snap sb "k";
  pre sb "    return acc;\n}\n";
  pre sb "static void h%d_bump(int *q, int d)\n{\n    *q += d;\n}\n" k;
  pre sb "static int h%d_lin(int v)\n{\n    return %d * v + %d;\n}\n" k la lb;
  pre sb "static int h%d_rec(int d, int acc)\n{\n    int l = 0;\n    int t = 0;\n    int r = 0;\n    while (l < d) {\n        t += %d;\n        l++;\n    }" k rs;
  pre_snap sb "t";
  pre sb "    if (d <= 0 || d > 6) {\n        return acc;\n    }\n    r = h%d_rec(d - 1, acc + t);" k;
  pre_snap sb "t";
  pre_snap sb "l";
  pre sb "    return r;\n}\n";
  pre sb "int h%d_ext(int v);\n" k;
  input sb "n" nmax;
  line sb "int i = 0;";
  line sb "int x = %d;" (rng_range (-9) 9);
  line sb "int y = 0;";
  line sb "int z = 0;";
  line sb "int r = 0;";
  line sb "int w = 0;";
  line sb "int t = 0;";
  let s = pick strides in
  loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
      line sb "x += %d;" s;
      line sb "t += 2;";
      (match rng_int 3 with
      | 0 -> line sb "y = h%d_sum(i, %d);" k st
      | 1 -> line sb "y = h%d_sum(n - i, %d);" k st
      | _ -> line sb "y += h%d_sum(2, i);" k);
      snap sb "y";
      if rng_bool () then line sb "z = h%d_lin(x);" k else line sb "z = h%d_lin(z) - z;" k;
      if rng_bool () then line sb "h%d_bump(&r, %d);" k (rng_range 1 4);
      if rng_bool () then line sb "w = h%d_rec(i, x);" k;
      if rng_int 3 = 0 then line sb "t = t + 0 * h%d_sum(1, 1);" k;
      snap sb "x";
      snap sb "z";
      snap sb "t");
  List.iter (snap sb) [ "x"; "y"; "z"; "r"; "w"; "i"; "t" ];
  opn sb "if (%s) {" (guard_on "x" 0 s nmax);
  List.iter (snap sb) [ "t"; "i"; "z" ];
  cls sb;
  reach sb

let fam_wrap sb =
  let nmax = rng_range 4 12 in
  input sb "n" nmax;
  line sb "int i = 0;";
  line sb "int x = %d;" (rng_range (-9) 9);
  match rng_int 6 with
  | 0 ->
      sb.s_family <- "wrap_u32_up";
      let s = rng_range 1 5 in
      line sb "uint32_t u = %uU;" (4294967295 - rng_range 0 20);
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "u = U_ADD(u, %dU);" s;
          line sb "x += 2;";
          opn sb "if (u < 100U) {";
          snap sb "i";
          snap sb "x";
          cls sb;
          snap sb "u");
      snap sb "u";
      snap sb "x";
      snap sb "i";
      reach sb
  | 1 ->
      sb.s_family <- "wrap_u32_down";
      line sb "uint32_t u = (uint32_t)n;";
      opn sb "while (u != 0U) {";
      line sb "u = U_SUB(u, 1U);";
      line sb "x += 3;";
      snap sb "u";
      cls sb;
      snap sb "x";
      line sb "u = U_SUB(u, %dU);" (rng_range 1 3);
      snap sb "u";
      opn sb "if (u > 1000U) {";
      snap sb "x";
      cls sb;
      reach sb
  | 2 ->
      sb.s_family <- "wrap_narrow";
      let s = rng_range 1 9 in
      line sb "uint8_t c = %d;" (250 - rng_range 0 30);
      line sb "int8_t d = %d;" (120 - rng_range 0 20);
      line sb "uint16_t g = %d;" (65500 - rng_range 0 100);
      line sb "int16_t h = %d;" (-32760 + rng_range 0 20);
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "c = CV_U8(c + %d);" s;
          line sb "d = CV_I8(d + %d);" s;
          line sb "g = CV_U16(g + %d);" (s * 7);
          line sb "h = CV_I16(h - %d);" s;
          line sb "x += 1;";
          opn sb "if (c < 10) {";
          snap sb "i";
          snap sb "x";
          cls sb;
          opn sb "if (d < 0) {";
          snap sb "x";
          cls sb;
          snap sb "c";
          snap sb "d");
      List.iter (snap sb) [ "c"; "d"; "g"; "h"; "x"; "i" ];
      reach sb
  | 3 ->
      sb.s_family <- "wrap_u32_postdec";
      line sb "uint32_t u = (uint32_t)n;";
      line sb "uint32_t old = 0U;";
      opn sb "while (1) {";
      line sb "old = u;";
      line sb "u = U_SUB(u, 1U);";
      opn sb "if (old == 0U) {";
      line sb "break;";
      cls sb;
      line sb "x += 2;";
      line sb "i++;";
      snap sb "u";
      cls sb;
      snap sb "u";
      snap sb "x";
      snap sb "i";
      reach sb
  | 4 ->
      sb.s_family <- "wrap_u32_neg";
      line sb "uint32_t u = 0U;";
      line sb "uint32_t v = 0U;";
      line sb "int y = 0;";
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "u = U_ADD(u, 3U);";
          line sb "v = U_NEG(u);";
          line sb "y = -x;";
          line sb "x += 2;";
          snap sb "v";
          snap sb "y");
      snap sb "u";
      snap sb "v";
      snap sb "y";
      opn sb "if (v > 100U) {";
      snap sb "i";
      cls sb;
      reach sb
  | _ ->
      sb.s_family <- "mixed_width";
      line sb "int64_t w = %d;" (rng_range (-5) 5);
      line sb "int16_t h = 0;";
      line sb "uint16_t g = 60000;";
      line sb "uint8_t c = 0;";
      line sb "int v = 0;";
      loop_over sb ~i:"i" ~n:"n" (fun ~can_continue:_ ->
          line sb "x += %d;" (pick [| 3; 5; -4; 7 |]);
          line sb "w += (int64_t)x * 100000;";
          line sb "h = CV_I16(x * 3000);";
          line sb "g = CV_U16(g + 4000);";
          line sb "c = CV_U8(i * 40);";
          line sb "v = (int)h + (int)g - (int)c;";
          snap sb "v";
          snap sb "w");
      List.iter (snap sb) [ "w"; "h"; "g"; "c"; "v"; "x"; "i" ];
      reach sb

type snip = { sn_id : int; sn_family : string; sn_ins : (int * int) list; sn_points : int }

let snippets_prelude =
  String.concat "\n"
    [
      "/* Generated by diff_probe.ml (stage gen). Analysed by Frama-C (__FRAMAC__) */";
      "/* and run concretely (any other compiler). */";
      "#include <stdint.h>";
      "#ifdef __FRAMAC__";
      "#include \"__fc_builtin.h\"";
      "#define IN(idx, lo, hi) Frama_C_interval(lo, hi)";
      "#define P(k, pt, x) Frama_C_show_each_c##k##_##pt(x)";
      "#define PO(k, pt, ptr, arr) Frama_C_show_each_c##k##_##pt(ptr)";
      "#define CK(k, pt, cond) ((void)0)";
      "#define U_ADD(a, b) ((a) + (b))";
      "#define U_SUB(a, b) ((a) - (b))";
      "#define U_NEG(a) (-(a))";
      "#define CV_I8(x) ((int8_t)(x))";
      "#define CV_U8(x) ((uint8_t)(x))";
      "#define CV_I16(x) ((int16_t)(x))";
      "#define CV_U16(x) ((uint16_t)(x))";
      "#define CV_I32(x) ((int32_t)(x))";
      "#define CV_U32(x) ((uint32_t)(x))";
      "#define CV_I64(x) ((int64_t)(x))";
      "#else";
      "#include <stdio.h>";
      "#include <stdlib.h>";
      "static long long g_in[4];";
      "static unsigned g_ev;";
      "#define IN(idx, lo, hi) ((int)g_in[idx])";
      "static void rec_val(int k, int pt, long long v) { printf(\"V %d %d %u %lld\\n\", k, pt, g_ev, v); }";
      "#define P(k, pt, x) rec_val(k, pt, (long long)(x))";
      "#define PO(k, pt, ptr, arr) rec_val(k, pt, (long long)((char *)(ptr) - (char *)(arr)))";
      "#define CK(k, pt, cond) printf(\"K %d %d %u %d\\n\", k, pt, g_ev, (cond) ? 1 : 0)";
      "static uint32_t u_add(uint32_t a, uint32_t b) { uint32_t r = a + b; if (r < a) g_ev |= 1u; return r; }";
      "static uint32_t u_sub(uint32_t a, uint32_t b) { if (b > a) g_ev |= 1u; return a - b; }";
      "static uint32_t u_neg(uint32_t a) { if (a != 0u) g_ev |= 1u; return 0u - a; }";
      "static long long cv_s(long long x, long long lo, long long hi) { if (x < lo || x > hi) g_ev |= 2u; return x; }";
      "static long long cv_u(long long x, long long hi) { if (x < 0 || x > hi) g_ev |= 4u; return x; }";
      "#define U_ADD(a, b) u_add((a), (b))";
      "#define U_SUB(a, b) u_sub((a), (b))";
      "#define U_NEG(a) u_neg(a)";
      "#define CV_I8(x) ((int8_t)cv_s((long long)(x), -128, 127))";
      "#define CV_U8(x) ((uint8_t)cv_u((long long)(x), 255))";
      "#define CV_I16(x) ((int16_t)cv_s((long long)(x), -32768, 32767))";
      "#define CV_U16(x) ((uint16_t)cv_u((long long)(x), 65535))";
      "#define CV_I32(x) ((int32_t)cv_s((long long)(x), -2147483647LL - 1, 2147483647LL))";
      "#define CV_U32(x) ((uint32_t)cv_u((long long)(x), 4294967295LL))";
      "#define CV_I64(x) ((int64_t)(x))";
      "#endif";
      "";
      "";
    ]

let families = [| fam_affine; fam_nested; fam_ptr; fam_goto; fam_call; fam_wrap; fam_affine; fam_nested |]

let generate_snippets () : string * snip list =
  let out = Buffer.create 400000 in
  Buffer.add_string out snippets_prelude;
  let all = ref [] in
  for k = 0 to random_cases - 1 do
    rng_reset (1000 + k);
    let sb = { s_k = k; s_buf = Buffer.create 2048; s_pre = Buffer.create 512; s_pt = 0; s_ind = 1; s_ins = []; s_family = "" } in
    families.(k mod Array.length families) sb;
    Buffer.add_buffer out sb.s_pre;
    Buffer.add_string out (p "void snip_%d(void)\n{\n" k);
    Buffer.add_buffer out sb.s_buf;
    Buffer.add_string out "}\n\n";
    all := { sn_id = k; sn_family = sb.s_family; sn_ins = sb.s_ins; sn_points = sb.s_pt } :: !all
  done;
  let all = List.rev !all in
  let add fmt = Printf.ksprintf (Buffer.add_string out) fmt in
  add "#ifdef __FRAMAC__\nint snip_main(void)\n{\n    int which = Frama_C_interval(0, %d);\n    switch (which) {\n" (max 0 (random_cases - 1));
  List.iter (fun s -> add "    case %d:\n        snip_%d();\n        break;\n" s.sn_id s.sn_id) all;
  add "    default:\n        break;\n    }\n    return 0;\n}\n#else\n";
  List.iter (fun s -> if s.sn_family = "call" then add "int h%d_ext(int v) { return v; }\n" s.sn_id) all;
  add "int main(int argc, char **argv)\n{\n    int only = argc > 1 ? atoi(argv[1]) : -1;\n";
  List.iter
    (fun s ->
      add "    if (only < 0 || only == %d) {\n" s.sn_id;
      List.iteri (fun i (lo, hi) -> add "        for (g_in[%d] = %d; g_in[%d] <= %d; g_in[%d]++)\n" i lo i hi i) s.sn_ins;
      add "        {\n            g_ev = 0;\n            snip_%d();\n        }\n    }\n" s.sn_id)
    all;
  add "    return 0;\n}\n#endif\n";
  (Buffer.contents out, all)

(* ------------------------------------------------------------------------ *)
(* Catalogue: reproducers of the confirmed live defects                     *)
(* ------------------------------------------------------------------------ *)

let repro_prelude =
  String.concat "\n"
    [
      "#include <stdint.h>";
      "#ifdef __FRAMAC__";
      "#include \"__fc_builtin.h\"";
      "#define REACH(id) Frama_C_show_each_##id(0)";
      "#else";
      "#include <stdio.h>";
      "#define REACH(id) printf(\"reached \" #id \"\\n\")";
      "#endif";
      "";
    ]

type repro = {
  r_id : string;
  r_file : string;
  r_source : string;
  r_opts : string; (* option set under which the defect shows, without the domain *)
  r_dead : string list; (* points the concrete run reaches and the gauges run must not show *)
  r_category : string;
  r_location : string;
  r_description : string;
}

let repros =
  [
    {
      r_id = "bug_gauges_pointer_narrow_cast";
      r_file = "repro_ptr_narrow.c";
      r_source =
        repro_prelude
        ^ String.concat "\n"
            [
              "char a[16];";
              "int main(void)";
              "{";
              "    char *p = a + 3;";
              "    unsigned char e = (unsigned char)(uintptr_t)p;";
              "    unsigned long u = e;";
              "    if (u == (uintptr_t)p) {";
              "        REACH(same);";
              "    } else {";
              "        REACH(diff);";
              "    }";
              "    REACH(end);";
              "    return 0;";
              "}";
              "";
            ];
      r_opts = "";
      r_dead = [ "diff" ];
      r_category = "soundness";
      r_location =
        "plugins/eva/src/domains/gauges/gauges_domain.ml:1031-1051 (fits_in_type: 'else g (* we consider pointers offsets never overflow *)' is taken for every destination type, casts to narrower integer types included) with 992-993 (CastE) and 1241-1253 (extract_lval returns the stored pointer value for the narrow variable)";
      r_description =
        "A cast of a tracked pointer to an integer type narrower than a pointer keeps the gauge of the pointer: the narrow variable is given the value &a + offset. A later widening conversion then yields the full address again, so a comparison of the truncated value with the pointer is evaluated as always true and the branch the concrete program takes is dead code for Eva, with no alarm (the conversion goes through uintptr_t, so -warn-pointer-downcast does not apply; the truncation is an unsigned downcast, not reported by default).";
    };
    {
      r_id = "bug_gauges_absolute_pointer_wrap";
      r_file = "repro_ptr_wrap.c";
      r_source =
        repro_prelude
        ^ String.concat "\n"
            [
              "int main(void)";
              "{";
              "    char *p = (char *)16;";
              "    int i = 0;";
              "    for (i = 0; i < 300; i++) {";
              "        p -= 1;";
              "    }";
              "    if ((uintptr_t)p > 100) {";
              "        REACH(wrapped);";
              "    } else {";
              "        REACH(small);";
              "    }";
              "    REACH(end);";
              "    return 0;";
              "}";
              "";
            ];
      r_opts = "-warn-unsigned-overflow";
      r_dead = [ "wrapped"; "end" ];
      r_category = "soundness_outside_iso_c";
      r_location =
        "plugins/eva/src/domains/gauges/gauges_domain.ml:1035-1039 (fits_in_type returns the gauge unchecked for TSPtr when Kernel.UnsignedOverflow is set, although pointer arithmetic raises no unsigned-overflow alarm) with 1011-1014 (PlusPI, MinusPI)";
      r_description =
        "With -warn-unsigned-overflow the range check of pointer-typed results is skipped, but Eva emits no alarm for pointer arithmetic and wraps absolute addresses modulo 2^64 in the cvalue domain. The gauge of a pointer stepped below address 0 denotes negative integers, its intersection with the wrapped cvalue is empty, and the code after the loop is dead for Eva with no alarm. The concrete program computes a pointer below address 0, which ISO C does not define (the sanitizer reports it); without the gauges domain, and with -warn-invalid-pointer, Eva handles the same program soundly with respect to its own semantics.";
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Stage gen                                                                *)
(* ------------------------------------------------------------------------ *)

(* ------------------------------------------------------------------------ *)
(* Part E glue: Gauges_core as an Eva domain                                *)
(* ------------------------------------------------------------------------ *)

(* The extracted Gauges_core is plugged into the live Eva engine as a leaf
   domain, built with the same glue as the wrapper D of gauges_domain.ml
   (loc_to_base, tracked_variable, translate_exp, start_call, extract_lval).
   Eva then drives it through its own fixpoint iteration, and whatever the
   domain claims appears in the Frama_C_show_each output of the run, which is
   checked against the concrete records exactly like the upstream domain.
   Two domains are registered: "gauges-core" calls the verified operations,
   "gauges-core-upstream" the faithful-upstream variants of join, widen,
   translate and assign. *)
module GC = Gauges_core_rocq
module EA = Eva__Eva_ast_types
module EV = Eva__Eval
module SD = Eva__Simpler_domains

let gc_base_tbl : (int, K.Base.t) Hashtbl.t = Hashtbl.create 97
let gc_base_shift = 16

let gc_id_of_base (b : K.Base.t) : Z.t =
  if K.Base.is_null b then GC.base_null0
  else begin
    let i = K.Base.id b in
    Hashtbl.replace gc_base_tbl i b;
    Z.of_int (i + gc_base_shift)
  end

let gc_itv_of_ival (i : K.Ival.t) : GC.itv option =
  try
    if K.Ival.is_bottom i || (K.Ival.is_float i && not (K.Ival.is_zero i)) then None
    else
      let mn, mx, r, m = K.Ival.min_max_r_mod i in
      let singleton = match (mn, mx) with Some a, Some b -> Z.equal a b | _ -> false in
      (* Ival gives its own value as modulus for a singleton; the model wants 0 modulo 1 *)
      if singleton || Z.sign m <= 0 then Some { GC.min = mn; max = mx; rem = Z.zero; modu = Z.one } else Some { GC.min = mn; max = mx; rem = r; modu = m }
  with _ -> None

let gc_gval_of_v (v : K.Cvalue.V.t) : GC.gval option =
  try
    let b, i = K.Cvalue.V.find_lonely_key v in
    match gc_itv_of_ival i with Some itv -> Some { GC.gv_base = gc_id_of_base b; gv_itv = itv } | None -> None
  with Not_found -> None

let gc_conversion_fallbacks = ref 0

let gc_ival_of_itv (i : GC.itv) : K.Ival.t =
  try K.Ival.inject_interval ~min:i.GC.min ~max:i.GC.max ~rem:i.GC.rem ~modu:i.GC.modu
  with _ ->
    incr gc_conversion_fallbacks;
    K.Ival.inject_range i.GC.min i.GC.max

(* Self-test of Part E: DIFF_CORE_FAULT shifts every value the Gauges_core
   domains give to Eva by one, which must make run_diff.sh fail. *)
let gc_fault = Sys.getenv_opt "DIFF_CORE_FAULT" <> None

let gc_v_of_gval (g : GC.gval) : K.Cvalue.V.t =
  let itv = g.GC.gv_itv in
  let itv = if gc_fault then { GC.min = Option.map Z.succ itv.GC.min; max = Option.map Z.succ itv.GC.max; rem = Z.zero; modu = Z.one } else itv in
  let i = gc_ival_of_itv itv in
  if Z.equal g.GC.gv_base GC.base_null0 then K.Cvalue.V.inject_ival i
  else
    match Hashtbl.find_opt gc_base_tbl (Z.to_int g.GC.gv_base - gc_base_shift) with
    | Some b -> K.Cvalue.V.inject b i
    | None -> K.Cvalue.V.top

(* tracked_variable under the shipped IntraproceduralNonReferenced mode *)
let gc_tracked (vi : K.Cil_types.varinfo) : bool =
  K.Ast_types.C.is_integral_or_pointer vi.vtype && (not vi.vglob) && (not vi.vaddrof) && not (K.Ast_types.C.is_volatile vi.vtype)

(* loc_to_base of gauges_domain.ml *)
let gc_loc_to_base loc (typ : K.Cil_types.typ) : K.Base.t option =
  try
    let b, o = K.Addresses.Bits.find_lonely_binding loc.K.Locations.addr in
    match b with
    | K.Base.Var (vi, K.Base.Known (_, max)) ->
        if gc_tracked vi && K.Cil_datatype.Typ.equal typ vi.vtype && K.Ival.is_zero o
           && (match loc.K.Locations.size with `Value size -> Z.equal size (Z.succ max) | `Top -> false)
        then Some b
        else None
    | _ -> None
  with Not_found -> None

let gc_typ (typ : K.Cil_types.typ) : GC.gtyp =
  match Eva__Eval_typ.classify_as_scalar typ with
  | Some (Eva__Eval_typ.TSInt ir) -> GC.api_typ_int (Z.of_int ir.i_bits) ir.i_signed
  | Some (Eva__Eval_typ.TSPtr _) -> GC.api_typ_ptr
  | Some (Eva__Eval_typ.TSFloat _) | None -> GC.api_typ_other

let gc_cfg () : GC.gconfig =
  GC.api_config_make (K.Kernel.SignedOverflow.get ()) (K.Kernel.UnsignedOverflow.get ()) (Z.of_int (Eva__Eval_typ.pointer_range ()).i_bits)

let gc_oracle (vl : SD.cvalue_valuation) (e : EV.exp) : GC.gval option =
  match vl.SD.find e with
  | `Value { EV.v = `Value v; initialized = true; escaping = false } -> gc_gval_of_v v
  | _ -> None

let gc_lval_base (vl : SD.cvalue_valuation) (lv : EV.lval) : K.Base.t option =
  match vl.SD.find_loc lv with
  | `Value ploc -> gc_loc_to_base (K.Precise_locs.imprecise_location ploc) lv.EA.typ
  | `Top -> None

(* aux_gauge of translate_exp: one gexp constructor per case *)
let rec gc_exp (vl : SD.cvalue_valuation) (e : EV.exp) : GC.gexp =
  let ty = gc_typ e.EA.typ and o = gc_oracle vl e in
  let leaf () = GC.api_exp_leaf ty o in
  match e.EA.node with
  | EA.Const _ | EA.AddrOf _ | EA.StartOf _ | EA.SizeOfArray _ -> leaf ()
  | EA.CastE (_, e1) -> GC.api_exp_cast ty o (gc_exp vl e1)
  | EA.Lval lv -> ( match gc_lval_base vl lv with Some b -> GC.api_exp_var ty o (gc_id_of_base b) | None -> leaf ())
  | EA.UnOp (EA.Neg, e1, _) -> GC.api_exp_neg (gc_typ e1.EA.typ) o (gc_exp vl e1)
  | EA.UnOp ((EA.BNot | EA.LNot), _, _) -> leaf ()
  | EA.BinOp (op, e1, e2, _) -> (
      let bin gop = GC.api_exp_bin ty o gop (gc_exp vl e1) (gc_exp vl e2) in
      let ptr_size () = try Some (Z.of_int (K.Cil.bytesSizeOf (K.Ast_types.C.direct_pointed e1.EA.typ))) with _ -> None in
      match op with
      | EA.PlusA -> bin GC.GPlusA
      | EA.MinusA -> bin GC.GMinusA
      | EA.Mult -> bin GC.GMult
      | EA.PlusPI -> ( match ptr_size () with Some s -> bin (GC.GPlusPI s) | None -> leaf ())
      | EA.MinusPI -> ( match ptr_size () with Some s -> bin (GC.GMinusPI s) | None -> leaf ())
      | _ -> leaf ())

(* every lvalue read by an expression, as expressions *)
let rec gc_lvals_of_exp (e : EV.exp) (acc : (EV.exp * EV.lval) list) : (EV.exp * EV.lval) list =
  match e.EA.node with
  | EA.Const _ | EA.SizeOfArray _ -> acc
  | EA.Lval lv -> gc_lvals_of_lval lv ((e, lv) :: acc)
  | EA.UnOp (_, e1, _) | EA.CastE (_, e1) -> gc_lvals_of_exp e1 acc
  | EA.BinOp (_, e1, e2, _) -> gc_lvals_of_exp e2 (gc_lvals_of_exp e1 acc)
  | EA.AddrOf lv | EA.StartOf lv -> gc_lvals_of_lval lv acc

and gc_lvals_of_lval (lv : EV.lval) acc =
  let host, off = lv.EA.node in
  let acc = match host with EA.Var _ -> acc | EA.Mem e -> gc_lvals_of_exp e acc in
  gc_lvals_of_offset off acc

and gc_lvals_of_offset off acc =
  match off with
  | EA.NoOffset -> acc
  | EA.Field (_, o) -> gc_lvals_of_offset o acc
  | EA.Index (e, o) -> gc_lvals_of_offset o (gc_lvals_of_exp e acc)

type gc_state = GTop | GS of GC.gstate

let gc_show (s : GC.gstate) : string =
  let po = function None -> "inf" | Some x -> Z.to_string x in
  let pb (b : GC.gbounds) = p "[%s..%s]" (po b.GC.gb_lo) (po b.GC.gb_hi) in
  let pv (v : GC.gval) =
    p "b%s:[%s..%s],%s%%%s" (Z.to_string v.GC.gv_base) (po v.GC.gv_itv.GC.min) (po v.GC.gv_itv.GC.max) (Z.to_string v.GC.gv_itv.GC.rem)
      (Z.to_string v.GC.gv_itv.GC.modu)
  in
  let pi = function
    | GC.PreciseIteration n -> "precise " ^ Z.to_string n
    | GC.MultipleIterations (nb, cs) -> p "multiple %s {%s}" (pb nb) (String.concat "; " (List.map (fun (b, c) -> Z.to_string b ^ ":" ^ pb c) (List.filteri (fun i (b, _) -> not (List.exists (fun (b2, _) -> Z.equal b b2) (List.filteri (fun j _ -> j < i) cs))) cs)))
  in
  p "values {%s} loops [%s]"
    (String.concat "; " (List.map (fun (b, v) -> Z.to_string b ^ "=" ^ pv v) (GC.api_state_values s)))
    (String.concat "; " (List.map (fun (l, i) -> Z.to_string l ^ " -> " ^ pi i) (GC.api_state_loops s)))

let gc_debug = Sys.getenv_opt "GCORE_DEBUG" <> None

(* The association lists of the extraction can hold a key several times (the
   first binding is the one every lookup returns) and in any order. The glue
   keeps the first binding of each key and sorts the keys, so that states
   stay small and equal states are structurally equal. *)
let gc_canon_map (l : (Z.t * 'a) list) : (Z.t * 'a) list =
  let seen = Hashtbl.create 17 in
  let firsts = List.filter (fun (k, _) -> let key = Z.to_string k in if Hashtbl.mem seen key then false else (Hashtbl.replace seen key (); true)) l in
  List.stable_sort (fun (a, _) (b, _) -> Z.compare a b) firsts

let gc_canon (s : GC.gstate) : GC.gstate =
  let iter = function
    | GC.PreciseIteration n -> GC.PreciseIteration n
    | GC.MultipleIterations (nb, cs) -> GC.MultipleIterations (nb, gc_canon_map cs)
  in
  { GC.gs_mv = gc_canon_map s.GC.gs_mv; gs_loops = List.map (fun (l, i) -> (l, iter i)) s.GC.gs_loops }

let gs (s : GC.gstate) : gc_state = GS (gc_canon s)

module type GC_VARIANT = sig
  val name : string
  val upstream : bool
end

module Gc_domain (V : GC_VARIANT) = struct
  let fallbacks : (string, int) Hashtbl.t = Hashtbl.create 7
  let used = ref false
  let joins = ref 0
  let joins_differing = ref 0

  let fallback what =
    Hashtbl.replace fallbacks what (1 + try Hashtbl.find fallbacks what with Not_found -> 0);
    GTop

  let () =
    at_exit (fun () ->
        if !used then
          Printf.printf "[gcore-stat] %s joins=%d joins_where_verified_and_upstream_variant_differ=%d fallbacks_to_top:%s conversion_fallbacks=%d\n%!" V.name !joins
            !joins_differing
            (String.concat "" (List.map (fun k -> p " %s=%d" k (try Hashtbl.find fallbacks k with Not_found -> 0)) [ "join"; "widen"; "inc"; "leave_loop" ]))
            !gc_conversion_fallbacks)

  let kill_bases (bases : K.Base.t list) (st : gc_state) : gc_state =
    match st with
    | GTop -> GTop
    | GS s -> gs (GC.api_kill_list (List.filter_map (fun b -> if K.Base.is_null b then None else Some (gc_id_of_base b)) bases) s)

  let dest_of loc (typ : K.Cil_types.typ) : GC.gdest =
    match gc_loc_to_base loc typ with
    | Some b -> GC.api_dest_var (gc_id_of_base b)
    | None -> (
        try
          GC.api_dest_bases
            (K.Addresses.Bits.fold_topset_ok (fun b _ acc -> if K.Base.is_null b then acc else gc_id_of_base b :: acc) loc.K.Locations.addr [])
        with K.Abstract_interp.Error_Top -> GC.api_dest_top)

  module Simple = struct
    include K.Datatype.Make (struct
      include K.Datatype.Undefined

      type t = gc_state

      let name = "Diff_probe." ^ V.name
      let reprs = [ GTop ]
      let equal (a : t) (b : t) = Stdlib.compare a b = 0
      let compare (a : t) (b : t) = Stdlib.compare a b
      let hash (a : t) = Hashtbl.hash a

      let pretty fmt = function
        | GTop -> Format.fprintf fmt "top"
        | GS s -> Format.fprintf fmt "%d values, %d loops" (List.length (GC.api_state_values s)) (List.length (GC.api_state_loops s))

      let mem_project = K.Datatype.never_any_project
      let copy x = x
    end)

    let name = V.name
    let top = GTop

    let is_included a b =
      match (a, b) with _, GTop -> true | GTop, GS _ -> false | GS x, GS y -> GC.api_is_included x y

    let join a b =
      used := true;
      match (a, b) with
      | GTop, _ | _, GTop -> GTop
      | GS x, GS y -> (
          let verified = GC.api_join x y and variant = GC.api_join_upstream x y in
          incr joins;
          if Stdlib.compare (Option.map gc_canon verified) (Option.map gc_canon variant) <> 0 then begin
            incr joins_differing;
            if gc_debug then
              Printf.printf "[gcore-dbg] joins differ: %s || %s => verified %s, upstream variant %s\n%!" (gc_show x) (gc_show y)
                (match verified with Some j -> gc_show (gc_canon j) | None -> "none")
                (match variant with Some j -> gc_show (gc_canon j) | None -> "none")
          end;
          match if V.upstream then variant else verified with
        | Some j -> gs j
        | None ->
            if gc_debug then Printf.printf "[gcore-dbg] join none: %s || %s\n%!" (gc_show x) (gc_show y);
            fallback "join")

    let widen _kf (stmt : K.Cil_types.stmt) a b =
      match (a, b) with
      | GTop, _ | _, GTop -> GTop
      | GS x, GS y -> (
          match (if V.upstream then GC.api_widen_upstream else GC.api_widen) (Z.of_int stmt.sid) x y with Some w -> gs w | None -> fallback "widen")

    let extract_expr _ _ = `Value K.Cvalue.V.top

    let extract_lval st (lv : EV.lval) ploc =
      match st with
      | GTop -> `Value K.Cvalue.V.top
      | GS s -> (
          match gc_loc_to_base (K.Precise_locs.imprecise_location ploc) lv.EA.typ with
          | None -> `Value K.Cvalue.V.top
          | Some b -> ( match GC.api_eval_var s (gc_id_of_base b) with Some g -> `Value (gc_v_of_gval g) | None -> `Value K.Cvalue.V.top))

    let assign ~pos:_ (lv : _ EV.left_value) (e : EV.exp) _assigned (vl : SD.cvalue_valuation) st =
      used := true;
      match st with
      | GTop -> `Value GTop
      | GS s ->
          let dest = dest_of (K.Precise_locs.imprecise_location lv.EV.lloc) lv.EV.lval.EA.typ in
          let s2 = (if V.upstream then GC.api_assign_upstream else GC.api_assign) (gc_cfg ()) s dest (gc_exp vl e) in
          if gc_debug then Printf.printf "[gcore-dbg] assign %s: %s => %s
%!" (match dest with GC.GDVar b -> Z.to_string b | GC.GDBases _ -> "bases" | GC.GDTop -> "top") (gc_show s) (gc_show s2);
          `Value (gs s2)

    (* the wrapper D reduces by every lvalue of the valuation that the
       condition reduced; here every lvalue of the condition is used with the
       value the valuation gives it after the reduction *)
    let assume ~pos:_ (e : EV.exp) _positive (vl : SD.cvalue_valuation) st =
      match st with
      | GTop -> `Value GTop
      | GS s ->
          let rec go s = function
            | [] -> `Value (gs s)
            | (le, lv) :: rest -> (
                match (gc_lval_base vl lv, gc_oracle vl le) with
                | Some b, Some gv -> ( match GC.api_assume s (gc_id_of_base b) gv with Some s' -> go s' rest | None -> `Bottom)
                | _ -> go s rest)
          in
          go s (gc_lvals_of_exp e [])

    let start_call ~pos:_ (call : _ EV.call) _vl _st =
      let arg (a : _ EV.argument) =
        if gc_tracked a.EV.formal then
          let v =
            match a.EV.avalue with
            | EV.Assign v -> gc_gval_of_v v
            | EV.Copy (_, { EV.v = `Value v; initialized = true; escaping = false }) -> gc_gval_of_v v
            | EV.Copy _ -> None
          in
          Some (gc_id_of_base (K.Base.of_varinfo a.EV.formal), v)
        else None
      in
      gs (GC.api_start_call (List.filter_map arg call.EV.arguments))

    let finalize_call ~pos:_ _call ~pre ~post:_ = `Value pre
    let empty () = GS GC.api_empty
    let initialize_variable _ ~initialized:_ _ st = st
    let enter_scope _ _ st = st
    let leave_scope _ vars st = kill_bases (List.map K.Base.of_varinfo vars) st
  end

  module D = struct
    include Eva__Domain_builder.Complete_Simple_Cvalue (Simple)

    (* the simple-domain builder rejects recursive calls; like the wrapper D
       in its shipped mode, the callee starts from the arguments alone and
       the caller resumes from its own state *)
    let start_call ~pos call _recursion _valuation st = `Value (Simple.start_call ~pos call { SD.find = (fun _ -> `Top); find_loc = (fun _ -> `Top) } st)
    let finalize_call ~pos:_ _call _recursion ~pre ~post:_ = `Value pre

    let enter_loop (stmt : K.Cil_types.stmt) st = match st with GTop -> GTop | GS s -> gs (GC.api_enter_loop (Z.of_int stmt.sid) s)
    let incr_loop_counter _ st = match st with GTop -> GTop | GS s -> ( match GC.api_inc s with Some s' -> gs s' | None -> fallback "inc")

    let leave_loop (stmt : K.Cil_types.stmt) st =
      match st with GTop -> GTop | GS s -> ( match GC.api_leave_loop (Z.of_int stmt.sid) s with Some s' -> gs s' | None -> fallback "leave_loop")
  end

  let registered =
    Eva__Abstractions.Domain.register ~name:V.name ~descr:"Extracted Gauges_core driven by Eva (differential probe)." ~priority:8 (module D)
end

module Gc_verified = Gc_domain (struct
  let name = "gauges-core"
  let upstream = false
end)

module Gc_upstream = Gc_domain (struct
  let name = "gauges-core-upstream"
  let upstream = true
end)

let run_gen () : unit =
  let oracle = match oracle_c_path with Some pth -> pth | None -> failwith "DIFF_ORACLE_C is not set" in
  let progs = parse_oracle_source oracle in
  write_file "oracle_harness.c" (gen_oracle_harness progs);
  let text, all = generate_snippets () in
  write_file "snippets.c" text;
  List.iter (fun r -> write_file r.r_file r.r_source) repros;
  let runs = Buffer.create 4096 in
  let add base file opts = Buffer.add_string runs (p "%s %d frama-c -no-unicode %s %s\n" base batch_timeout opts file) in
  add (log_base "b" (List.hd cfgs_b) ~gauges:false) "oracle_harness.c" (cmd_opts (List.hd cfgs_b) ~gauges:false);
  List.iter (fun c -> add (log_base "b" c ~gauges:true) "oracle_harness.c" (cmd_opts c ~gauges:true)) cfgs_b;
  List.iter
    (fun c ->
      add (log_base "c" c ~gauges:false) "snippets.c" (cmd_opts c ~gauges:false ^ " -main snip_main");
      add (log_base "c" c ~gauges:true) "snippets.c" (cmd_opts c ~gauges:true ^ " -main snip_main"))
    cfgs_c;
  List.iter
    (fun (kind, domain, _) ->
      List.iter (fun c -> add (core_log "b" c kind) "oracle_harness.c" (core_opts c domain)) cfgs_e_b;
      List.iter (fun c -> add (core_log "c" c kind) "snippets.c" (core_opts c domain ^ " -main snip_main")) cfgs_e_c)
    core_kinds;
  List.iter
    (fun r ->
      let base = Filename.remove_extension r.r_file in
      List.iter
        (fun (kind, domain, _) ->
          Buffer.add_string runs
            (p "%s_%s %d frama-c -no-unicode -load-module ./diff_probe.cmxs -eva -eva-domains %s %s %s\n" base kind single_timeout domain r.r_opts r.r_file))
        core_kinds;
      Buffer.add_string runs (p "%s_gauges %d frama-c -no-unicode -eva -eva-domains gauges %s %s\n" base single_timeout r.r_opts r.r_file);
      Buffer.add_string runs (p "%s_cvalue %d frama-c -no-unicode -eva %s %s\n" base single_timeout r.r_opts r.r_file))
    repros;
  write_file "runs.txt" (Buffer.contents runs);
  write_file "snippet_count.txt" (p "%d\n" (List.length all));
  write_file "repro_files.txt" (String.concat "" (List.map (fun r -> r.r_file ^ "\n") repros));
  Printf.printf "[diff] stage gen: %d oracle programs, %d snippets, %d reproducers\n%!" (List.length progs) (List.length all) (List.length repros)

(* ------------------------------------------------------------------------ *)
(* Stage check                                                              *)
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
  mutable st_check_fail : int;
  mutable st_excluded : int;
  mutable st_crash : string option;
  mutable st_alarms : int;
  mutable st_in_control : int;
}

let new_stat () = { st_checks = 0; st_value = 0; st_reach = 0; st_check_fail = 0; st_excluded = 0; st_crash = None; st_alarms = 0; st_in_control = 0 }

let json_stat name opts (s : cstat) =
  J.obj
    [
      ("name", J.str name); ("options", J.str opts); ("checks", J.int s.st_checks); ("value_failures", J.int s.st_value);
      ("reachability_failures", J.int s.st_reach); ("proved_false_checks", J.int s.st_check_fail);
      ("failures_also_in_control_run", J.int s.st_in_control); ("records_excluded_by_true_alarm", J.int s.st_excluded);
      ("alarms", J.int s.st_alarms); ("crash", match s.st_crash with None -> "null" | Some c -> J.str c);
    ]

let failures : failure list ref = ref []
let add_failure f = failures := f :: !failures

(* When a batch run ends abnormally, each entry point is analysed on its own
   to find the ones that crash or do not terminate. *)
let localise ~(part : string) ~(cfgname : string) ~(opts : string) ~(file : string) (mains : string list) : unit =
  if starts_with "E" part then
    (* a Gauges_core run that ends abnormally is a failure as a whole *)
    add_failure { f_part = part; f_cfg = cfgname; f_kind = "crash"; f_where = file; f_detail = "the run crashed or did not terminate in time"; f_in_control = false }
  else
  List.iter
    (fun m ->
      let base = p "single_%s_%s_%s" part cfgname m in
      let rc = Sys.command (p "timeout %d frama-c -no-unicode %s -main %s %s > %s.log 2>&1" single_timeout opts m file base) in
      write_file (base ^ ".rc") (p "%d\n" rc);
      let fl = parse_log base in
      match fl.fl_crash with
      | Some c -> add_failure { f_part = part; f_cfg = cfgname; f_kind = "crash"; f_where = m; f_detail = c; f_in_control = false }
      | None -> ())
    mains

let prec_counts = Hashtbl.create 7

let bump_prec part key =
  let k = (part, key) in
  Hashtbl.replace prec_counts k (1 + try Hashtbl.find prec_counts k with Not_found -> 0)

let get_prec part key = try Hashtbl.find prec_counts (part, key) with Not_found -> 0

let compare_precision part (g : flog) (c : flog) : unit =
  Hashtbl.iter
    (fun name sets ->
      match Hashtbl.find_opt c.fl_shows name with
      | None -> bump_prec part "only_in_gauges_run"
      | Some csets -> (
          match hull_cmp (hull_list !sets) (hull_list !csets) with
          | -1 -> bump_prec part "gauges_tighter"
          | 0 -> bump_prec part "equal"
          | 1 -> bump_prec part "cvalue_tighter"
          | _ -> bump_prec part "incomparable"))
    g.fl_shows

let part_b (progs : oprog list) =
  let truth_path = match c99_oracle_path with Some pth -> pth | None -> failwith "C99_ORACLE_FILE is not set" in
  let truth, records = parse_oracle_truth progs truth_path in
  let mains = List.map (fun pr -> p "b_main_%d" pr.o_id) progs in
  let control = parse_log (log_base "b" (List.hd cfgs_b) ~gauges:false) in
  let run_cfg ?(part = "B") name opts (fl : flog) (ctl : flog option) : cstat =
    let st = new_stat () in
    st.st_alarms <- fl.fl_alarms;
    st.st_crash <- (match fl.fl_crash with Some c -> Some c | None -> Option.map (fun e -> "user error reported by Frama-C, not a crash: " ^ e) fl.fl_error);
    if fl.fl_crash <> None then localise ~part ~cfgname:name ~opts ~file:"oracle_harness.c" mains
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
  in
  let c0 = List.hd cfgs_b in
  let ctl_stat = run_cfg "control_cvalue" (cmd_opts c0 ~gauges:false) control None in
  let stats =
    List.map
      (fun c ->
        let fl = parse_log (log_base "b" c ~gauges:true) in
        if c.c_name = "default" then compare_precision "B" fl control;
        json_stat c.c_name (cmd_opts c ~gauges:true) (run_cfg c.c_name (cmd_opts c ~gauges:true) fl (Some control)))
      cfgs_b
  in
  let json =
    J.obj
      [
        ("programs", J.int (List.length progs)); ("records", J.int records); ("program_points", J.int (Hashtbl.length truth));
        ("control", json_stat "control_cvalue" (cmd_opts c0 ~gauges:false) ctl_stat); ("configurations", J.list stats);
        ( "what_gauges_adds",
          J.obj
            (List.map (fun k -> (k, J.int (get_prec "B" k))) [ "gauges_tighter"; "equal"; "cvalue_tighter"; "incomparable"; "only_in_gauges_run" ]) );
      ]
  in
  (json, records, run_cfg)

let part_c (all : snip list) =
  (* concrete records: point -> (events, value), checks: point -> (events, truth) *)
  let vals : (string, (int * Z.t, unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 4099 in
  let cks : (string, (int * int, unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 499 in
  let runs = ref 0 in
  let cell tbl name = match Hashtbl.find_opt tbl name with Some c -> c | None -> let c = Hashtbl.create 7 in Hashtbl.replace tbl name c; c in
  let snip_of_point = Hashtbl.create 4099 in
  List.iter
    (fun l ->
      match words l with
      | [ "V"; k; pt; ev; v ] ->
          incr runs;
          Hashtbl.replace snip_of_point (p "c%s_%s" k pt) (int_of_string k);
          Hashtbl.replace (cell vals (p "c%s_%s" k pt)) (int_of_string ev, Z.add mutate (Z.of_string v)) ()
      | [ "K"; k; pt; ev; t ] ->
          Hashtbl.replace snip_of_point (p "ck%s_%s" k pt) (int_of_string k);
          Hashtbl.replace (cell cks (p "ck%s_%s" k pt)) (int_of_string ev, int_of_string t) ()
      | _ -> ())
    (read_lines_opt "snip_truth.txt");
  let dropped = Hashtbl.create 17 in
  List.iter (fun l -> match words l with k :: _ -> ( try Hashtbl.replace dropped (int_of_string k) () with _ -> ()) | [] -> ()) (read_lines_opt "snip_ub.txt");
  let live name = match Hashtbl.find_opt snip_of_point name with Some k -> not (Hashtbl.mem dropped k) | None -> false in
  let mains = List.filter_map (fun s -> if Hashtbl.mem dropped s.sn_id then None else Some (p "snip_%d" s.sn_id)) all in
  let run_cfg ?(part = "C") ?name ?opts (c : cfg) ~(gauges : bool) (fl : flog) (ctl : flog option) : cstat =
    let st = new_stat () in
    let name = match name with Some n -> n | None -> if gauges then c.c_name else c.c_name ^ "_control" in
    let opts = match opts with Some o -> o | None -> cmd_opts c ~gauges in
    st.st_alarms <- fl.fl_alarms;
    st.st_crash <- (match fl.fl_crash with Some c -> Some c | None -> Option.map (fun e -> "user error reported by Frama-C, not a crash: " ^ e) fl.fl_error);
    if fl.fl_crash <> None then localise ~part ~cfgname:name ~opts ~file:"snippets.c" mains
    else begin
      Hashtbl.iter
        (fun point recs ->
          if live point then
            Hashtbl.iter
              (fun (ev, v) () ->
                if ev land c.c_excl <> 0 then st.st_excluded <- st.st_excluded + 1
                else begin
                  st.st_checks <- st.st_checks + 1;
                  let bad kind detail =
                    let inc = match ctl with Some cl -> check_point cl point v <> VOk | None -> false in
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
                      bad "value" (p "concrete value %s not in %s" (Z.to_string v) sets)
                end)
              recs)
        vals;
      Hashtbl.iter
        (fun point recs ->
          if live point then
            Hashtbl.iter
              (fun (ev, t) () ->
                if ev land c.c_excl = 0 then begin
                  st.st_checks <- st.st_checks + 1;
                  if t = 0 && not (Hashtbl.mem fl.fl_unproved point) then begin
                    st.st_check_fail <- st.st_check_fail + 1;
                    let inc = match ctl with Some cl -> not (Hashtbl.mem cl.fl_unproved point) | None -> false in
                    if inc then st.st_in_control <- st.st_in_control + 1;
                    add_failure
                      { f_part = part; f_cfg = name; f_kind = "proved_false_check"; f_where = point; f_detail = "check false in a concrete run, no unknown or invalid status reported"; f_in_control = inc }
                  end
                end)
              recs)
        cks
    end;
    st
  in
  let stats =
    List.concat_map
      (fun c ->
        let ctl = parse_log (log_base "c" c ~gauges:false) in
        let g = parse_log (log_base "c" c ~gauges:true) in
        if c.c_name = "default" then compare_precision "C" g ctl;
        let sc = run_cfg c ~gauges:false ctl None in
        let sg = run_cfg c ~gauges:true g (Some ctl) in
        [ json_stat c.c_name (cmd_opts c ~gauges:true) sg; json_stat (c.c_name ^ "_control") (cmd_opts c ~gauges:false) sc ])
      cfgs_c
  in
  let fams = Hashtbl.create 17 in
  List.iter (fun s -> Hashtbl.replace fams s.sn_family (1 + try Hashtbl.find fams s.sn_family with Not_found -> 0)) all;
  let fam_list = List.sort compare (Hashtbl.fold (fun k v acc -> (k, J.int v) :: acc) fams []) in
  ( J.obj
    [
      ("snippets", J.int (List.length all)); ("families", J.obj fam_list);
      ("snippets_dropped_for_undefined_behaviour", J.int (Hashtbl.length dropped)); ("concrete_records", J.int !runs);
      ("program_points", J.int (Hashtbl.length vals)); ("acsl_checks", J.int (Hashtbl.length cks)); ("configurations", J.list stats);
      ( "what_gauges_adds",
        J.obj (List.map (fun k -> (k, J.int (get_prec "C" k))) [ "gauges_tighter"; "equal"; "cvalue_tighter"; "incomparable"; "only_in_gauges_run" ]) );
    ],
    run_cfg )

(* Part D. The installed interface exports module D with an abstract state
   type: states can only be built from D.empty by the loop operations, so
   only the loop-stack component is exercised (the value maps stay empty). *)
type dres = { d_name : string; d_outcome : string }

let part_d () : string * (string * string) list =
  let show s = collapse_ws (Format.asprintf "%a" GD.pretty s) in
  let st1 = K.Cil.mkEmptyStmt ~valid_sid:true () and st2 = K.Cil.mkEmptyStmt ~valid_sid:true () in
  let attempt name f = try (name, f ()) with e -> (name, "exception " ^ Printexc.to_string e) in
  let e0 = GD.empty () in
  let in1 = GD.enter_loop st1 e0 in
  let direct =
    [
      attempt "join_of_different_loop_depths" (fun () -> "returns " ^ show (GD.join e0 in1));
      attempt "incr_loop_counter_after_join_of_different_loop_depths" (fun () -> "returns " ^ show (GD.incr_loop_counter st1 (GD.join e0 in1)));
      attempt "leave_loop_after_join_of_different_loop_depths" (fun () -> "returns " ^ show (GD.leave_loop st1 (GD.join e0 in1)));
      attempt "is_included_of_different_loop_depths" (fun () -> p "returns %b" (GD.is_included e0 in1));
      attempt "widen_of_different_loop_depths" (fun () ->
          let kf = K.Globals.Functions.find_by_name "main" in
          "returns " ^ show (GD.widen kf st1 e0 in1));
      attempt "join_of_different_loops_at_same_depth" (fun () -> "returns " ^ show (GD.join in1 (GD.enter_loop st2 e0)));
      attempt "incr_loop_counter_outside_loop" (fun () -> "returns " ^ show (GD.incr_loop_counter st1 e0));
    ]
  in
  (* seeded laws on loop stacks with the same shape *)
  rng_reset 77;
  let cases = max 50 random_cases in
  let law_fail = ref 0 and incl_incomplete = ref 0 and exn = ref 0 and samples = ref [] in
  let rec incs n s = if n <= 0 then s else incs (n - 1) (GD.incr_loop_counter st1 s) in
  let build () =
    (* inner loop st1 inside outer loop st2, a random number of iterations,
       optionally generalised by a join of consecutive iterations *)
    let outer = GD.enter_loop st2 e0 in
    let outer = if rng_bool () then outer else GD.join outer (GD.incr_loop_counter st2 outer) in
    let s = incs (rng_int 3) (GD.enter_loop st1 outer) in
    if rng_int 3 = 0 then GD.join s (GD.incr_loop_counter st1 s) else s
  in
  for _ = 1 to cases do
    try
      let a = build () and b = build () in
      let j = GD.join a b in
      let note what = incr law_fail; if List.length !samples < 5 then samples := p "%s: a=%s b=%s join=%s" what (show a) (show b) (show j) :: !samples in
      if show (GD.join b a) <> show j then note "join not commutative";
      if show (GD.join a a) <> show a then note "join not idempotent";
      if not (GD.is_included a j && GD.is_included b j) then incr incl_incomplete;
      if not (GD.is_included j j) then note "is_included not reflexive"
    with _ -> incr exn
  done;
  let json =
    J.obj
      [
        ("reachable_interface", J.str "Eva__Gauges_domain.D (Abstract_domain.Leaf, abstract state type) and Eva__Gauges_domain.registered; module G is not exported");
        ("direct_calls", J.list (List.map (fun (n, o) -> J.obj [ ("call", J.str n); ("outcome", J.str o) ]) direct));
        ( "loop_stack_laws",
          J.obj
            [
              ("cases", J.int cases); ("law_failures", J.int !law_fail); ("exceptions", J.int !exn);
              ("operands_not_included_in_their_join", J.int !incl_incomplete);
              ("note", J.str "is_included answers false for a precise iteration count against a generalised one, so an operand need not be included in its join; this is incompleteness of the inclusion test, not unsoundness");
              ("samples", J.list (List.map J.str !samples));
            ] );
      ]
  in
  (json, direct)

(* Part E. The runs of the domains "gauges-core" and "gauges-core-upstream"
   are checked against the same concrete records, with the same checkers, as
   the runs of the upstream domain. A record missed by the verified domain and
   not by the cvalue-only control, or a crash of its run, is a Gauges_core
   failure and fails the report. The upstream-variant domain is reported
   only. Every operation of Gauges_core that returns None (a join, widening,
   increment or loop exit outside the domain of the verified operation) makes
   the glue fall back to an absorbing top state; these are counted. *)
type core_result = { e_json : string; e_failures : int; e_checks : int; e_crashes : int; e_upstream_failures : int }

let part_e (run_b : ?part:string -> string -> string -> flog -> flog option -> cstat)
    (run_c : ?part:string -> ?name:string -> ?opts:string -> cfg -> gauges:bool -> flog -> flog option -> cstat) : core_result =
  let prec_json part other =
    J.obj
      (List.map
         (fun (k, label) -> (label, J.int (get_prec part k)))
         [
           ("gauges_tighter", "gauges_core_tighter"); ("equal", "equal"); ("cvalue_tighter", other ^ "_tighter"); ("incomparable", "incomparable");
           ("only_in_gauges_run", "only_in_gauges_core_run");
         ])
  in
  let glue_stats base = List.filter (starts_with "[gcore-stat]") (read_lines_opt (base ^ ".log")) in
  let one (kind, domain, part) =
    let checks = ref 0 and fails = ref 0 and crashes = ref 0 and stats = ref [] and glue = ref [] in
    let account name opts base (fl : flog) (st : cstat) =
      checks := !checks + st.st_checks;
      fails := !fails + st.st_value + st.st_reach + st.st_check_fail - st.st_in_control;
      if fl.fl_crash <> None then incr crashes;
      glue := List.rev_append (List.map (fun l -> J.str (name ^ ": " ^ l)) (glue_stats base)) !glue;
      stats := json_stat name opts st :: !stats
    in
    let ctl_b = parse_log (log_base "b" (List.hd cfgs_b) ~gauges:false) in
    List.iter
      (fun c ->
        let base = core_log "b" c kind in
        let fl = parse_log base and name = p "oracle_%s" c.c_name and opts = core_opts c domain in
        if c.c_name = "default" then begin
          compare_precision (p "%s_B_cvalue" part) fl ctl_b;
          compare_precision (p "%s_B_gauges" part) fl (parse_log (log_base "b" c ~gauges:true))
        end;
        account name opts base fl (run_b ~part name opts fl (Some ctl_b)))
      cfgs_e_b;
    List.iter
      (fun c ->
        let base = core_log "c" c kind in
        let fl = parse_log base and ctl = parse_log (log_base "c" c ~gauges:false) in
        let name = p "snippets_%s" c.c_name and opts = core_opts c domain in
        if c.c_name = "default" then begin
          compare_precision (p "%s_C_cvalue" part) fl ctl;
          compare_precision (p "%s_C_gauges" part) fl (parse_log (log_base "c" c ~gauges:true))
        end;
        account name (opts ^ " -main snip_main") base fl (run_c ~part ~name ~opts c ~gauges:true fl (Some ctl)))
      cfgs_e_c;
    let json =
      J.obj
        [
          ("eva_domain", J.str domain); ("checks", J.int !checks); ("soundness_failures_not_in_control_run", J.int !fails); ("crashes", J.int !crashes);
          ("configurations", J.list (List.rev !stats));
          ("oracle_programs_against_cvalue", prec_json (p "%s_B_cvalue" part) "cvalue");
          ("oracle_programs_against_upstream_gauges", prec_json (p "%s_B_gauges" part) "upstream_gauges");
          ("snippets_against_cvalue", prec_json (p "%s_C_cvalue" part) "cvalue");
          ("snippets_against_upstream_gauges", prec_json (p "%s_C_gauges" part) "upstream_gauges"); ("glue_fallbacks", J.list (List.rev !glue));
        ]
    in
    (json, !checks, !fails, !crashes)
  in
  match List.map one core_kinds with
  | [ (vj, vchecks, vfails, vcrashes); (uj, _, ufails, ucrashes) ] ->
      {
        e_json =
          J.obj
            [
              ("available", J.bool true);
              ( "method",
                J.str
                  "the extracted Gauges_core is compiled into this plug-in and registered as Eva domains; Eva drives it with the glue of the wrapper D of gauges_domain.ml, and its Frama_C_show_each output is checked against the concrete records" );
              ("checks", J.int vchecks); ("soundness_failures", J.int vfails); ("crashes", J.int vcrashes); ("verified_operations", vj);
              ("upstream_variants", uj);
            ];
        e_failures = vfails + vcrashes;
        e_checks = vchecks;
        e_crashes = vcrashes;
        e_upstream_failures = ufails + ucrashes;
      }
  | _ -> failwith "part_e: two Gauges_core domains expected"

let concrete_reached (file : string) : string list =
  List.filter_map (fun l -> match words l with [ "reached"; id ] -> Some id | _ -> None) (read_lines_opt (Filename.remove_extension file ^ ".conc.txt"))

let catalogue () : string list * int * int =
  let not_reproduced = ref 0 and core_misses = ref 0 in
  let entries =
    List.map
      (fun r ->
        let base = Filename.remove_extension r.r_file in
        let g = parse_log (base ^ "_gauges") and c = parse_log (base ^ "_cvalue") in
        let conc = concrete_reached r.r_file in
        let shown (fl : flog) id = Hashtbl.mem fl.fl_shows id in
        let shows_of (fl : flog) = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) fl.fl_shows []) in
        let reproduced =
          g.fl_crash = None && c.fl_crash = None && g.fl_alarms = 0
          && List.for_all (fun id -> List.mem id conc && (not (shown g id)) && shown c id) r.r_dead
        in
        if not reproduced then incr not_reproduced;
        let san = match read_lines_opt (base ^ ".san.txt") with l :: _ -> l | [] -> "not run" in
        let core_complete = List.for_all (shown (parse_log (base ^ "_core"))) r.r_dead in
        (* only a reproducer free of undefined behaviour binds Gauges_core *)
        if san = "clean" && not core_complete then incr core_misses;
        J.obj
          [
            ("bug_id", J.str r.r_id); ("class", J.str "known_bug"); ("category", J.str r.r_category); ("part", J.str "catalogue");
            ("location", J.str r.r_location); ("description", J.str r.r_description); ("reproducer", J.str r.r_source);
            ("command", J.str (p "frama-c -no-unicode -eva -eva-domains gauges %s %s" r.r_opts r.r_file));
            ("control_command", J.str (p "frama-c -no-unicode -eva %s %s" r.r_opts r.r_file));
            ("concrete_reached", J.list (List.map J.str conc));
            ("framac_gauges_shows", J.list (List.map J.str (List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) g.fl_shows []))));
            ("framac_control_shows", J.list (List.map J.str (List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) c.fl_shows []))));
            ("framac_gauges_alarms", J.int g.fl_alarms); ("points_dead_for_gauges_but_reached", J.list (List.map J.str r.r_dead));
            ("concrete_sanitizer", J.str san); ("reproduced_live", J.bool reproduced);
            ("gauges_core_shows", J.list (List.map J.str (shows_of (parse_log (base ^ "_core")))));
            ("gauges_core_upstream_variant_shows", J.list (List.map J.str (shows_of (parse_log (base ^ "_coreup")))));
            ("gauges_core_shows_every_point_dead_for_gauges", J.bool core_complete);
            ("gauges_core_upstream_variant_reproduces", J.bool (List.for_all (fun id -> not (shown (parse_log (base ^ "_coreup")) id)) r.r_dead));
          ])
      repros
  in
  (entries, !not_reproduced, !core_misses)

let rejected (direct : (string * string) list) : string list =
  let entry id loc descr evidence =
    J.obj [ ("bug_id", J.str id); ("class", J.str "rejected"); ("category", J.str "rejected"); ("location", J.str loc); ("description", J.str descr); ("evidence", J.str evidence) ]
  in
  let d name = try List.assoc name direct with Not_found -> "not run" in
  [
    entry "cand_messy_join_live" "gauges_domain.ml:599-674, 692-732 (MessyJoin, widen, is_included)"
      "Candidate: states with different loop stacks are joined, widened or compared end to end (goto into loops, loops with two entries, switch into a loop, goto out of nested loops, recursion). No crash and no lost value live: Eva calls enter_loop on every edge that enters a loop, including goto edges, so the stacks agree at every join of the fixpoint iteration. The engine does join states of different loop depths once the fixpoint is reached, when it merges the states after a statement that has an edge leaving a loop: this call stack (Iterator.states_after_stmt) was observed on one program with the Gauges_core domain of Part E, whose join then returns None. For the upstream domain it is inferred from the source, not observed: D.join would catch MessyJoin there (lines 610 and 670) and store the empty state, which claims nothing."
      (p "goto families of Part C under every option set; direct calls: join -> %s; incr_loop_counter after it -> %s; is_included -> %s; widen -> %s" (d "join_of_different_loop_depths")
         (d "incr_loop_counter_after_join_of_different_loop_depths") (d "is_included_of_different_loop_depths") (d "widen_of_different_loop_depths"));
    entry "cand_unsigned_negation_unchecked" "gauges_domain.ml:999-1000, 1036-1039"
      "Candidate: unary minus on an unsigned operand is kept unchecked under -warn-unsigned-overflow. Rejected: Eva raises 'unsigned overflow. assert 0 <= -u' for it, so the executions are dropped by a true alarm."
      "family wrap_u32_neg of Part C under wuo; manual run";
    entry "cand_backward_loop_rounding" "gauges_domain.ml:191-256 (backward_nb), 896-941 (backward_loop)"
      "Candidate: floor and ceiling divisions of backward_nb are off by one for some stride, offset and comparison. Not observed." "guards of families affine and nested of Part C, oracle programs with guards";
    entry "cand_kill_without_error_top" "gauges_domain.ml:1126-1134 (D.kill, fold_topset_ok), 1169-1185 (D.assign)"
      "Candidate: a write through a completely imprecise address makes D.kill raise or keep stale gauges. Not reached live: writes through garbled-mix pointers, with possibly uninitialised values and through assigns clauses of undefined functions, neither crash nor lose a concrete value; no Top(Top) location could be built from C source."
      "manual container runs during the hunt (not replayed by this script): garbled-mix pointer stores and calls inside a loop, default options and -eva-slevel 10";
    entry "cand_backward_loop_other_base" "gauges_domain.ml:896-941 (backward_loop)"
      "Candidate: backward_loop refines the iteration count from a pointer value on another base than the gauge's. Not reached live: no crash and no lost value when a loop pointer is compared with a pointer to another array."
      "manual container runs during the hunt (not replayed by this script); pointer family of Part C";
    entry "cand_narrowing_wraparound" "gauges_domain.ml:992-993, 1031-1051 (CastE, fits_in_type)"
      "Candidate: integer gauges survive a narrowing cast or a wrapping operation. Rejected for integers: every difference found is covered by a true alarm of the option set or disappears in the default (wrapping) mode. The pointer case of the same code is a confirmed defect (bug_gauges_pointer_narrow_cast)."
      "wrap families of Part C under default, wuo, nwso, wsd, wud, nwpd";
    entry "cand_calls" "gauges_domain.ml:1187-1230 (finalize_call, start_call)"
      "Candidate: gauges of the caller are stale after a call that writes a tracked variable (by pointer, by global, in a recursive callee). Not observed."
      "call family of Part C (pointer writes, globals, loops in callees, bounded recursion with -eva-unroll-recursive-calls) under every option set";
    entry "cand_join_iterations_swap" "gauges_domain.ml:632-634 (join_iterations, branch | 1)"
      "Candidate from the Rocq model: the branch for a first argument with more outer iterations binds the two maps swapped, which is unsound when an asymmetric inner case follows. Not reached live: no concrete contradiction in any run. The domain gauges-core-upstream of Part E, which uses the faithful-upstream join, misses no record either; the number of joins on which it differs from the verified join is in part_e_gauges_core (glue_fallbacks lines)."
      "manual container runs during the hunt (not replayed by this script): triangular and triple nests, -eva-auto-loop-unroll 0 with -eva-slevel 0 to 30, -eva-slevel-merge-after-loop, -eva-widening-delay, -eva-partition-history; nested family of Part C under the slevel option sets";
  ]

let run_check () : unit =
  let oracle = match oracle_c_path with Some pth -> pth | None -> failwith "DIFF_ORACLE_C is not set" in
  let progs = parse_oracle_source oracle in
  let _, all = generate_snippets () in
  let b_json, records, run_b = part_b progs in
  let c_json, run_c = part_c all in
  let d_json, direct = part_d () in
  let e = part_e run_b run_c in
  let cat, not_reproduced, core_repro_misses = catalogue () in
  let all_fails = List.rev !failures in
  let core_fails = List.filter (fun f -> f.f_part = "E" && not f.f_in_control) all_fails in
  let core_upstream_fails = List.filter (fun f -> f.f_part = "E-upstream" && not f.f_in_control) all_fails in
  let fails = List.filter (fun f -> f.f_part <> "E" && f.f_part <> "E-upstream") all_fails in
  let gauges_only = List.filter (fun f -> not f.f_in_control) fails in
  let control_too = List.filter (fun f -> f.f_in_control) fails in
  let crashes = List.filter (fun f -> f.f_kind = "crash") fails in
  let passed = e.e_failures = 0 && core_repro_misses = 0 && not_reproduced = 0 in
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
              ("part_b_configurations", J.list (List.map (fun c -> J.str (cmd_opts c ~gauges:true)) cfgs_b));
              ("part_c_configurations", J.list (List.map (fun c -> J.str (cmd_opts c ~gauges:true)) cfgs_c));
              ("ground_truth_compilers", J.str "gcc and clang, -O2 and -O0, byte-identical outputs");
              ("snippet_sanitizers", J.str "clang -fsanitize=undefined,address, one process per snippet");
              ("unparsed_value_texts_counted_as_top", J.int !unparsed_values); ("self_test_mutation", J.str (Z.to_string mutate)); ("self_test_core_fault", J.bool gc_fault);
            ] );
        ("part_a_oracle", J.obj [ ("four_way_agreement", J.bool true); ("records", J.int records); ("programs", J.int (List.length progs)) ]);
        ("part_b_oracle_programs", b_json); ("part_c_snippets", c_json); ("part_d_direct_calls", d_json); ("part_e_gauges_core", e.e_json);
        ( "framac",
          J.obj
            [
              ("failures_not_in_control_run", J.int (List.length gauges_only)); ("failures_also_in_control_run", J.int (List.length control_too));
              ("crashes", J.int (List.length crashes)); ("catalogued_defects", J.int (List.length cat)); ("catalogued_defects_not_reproduced", J.int not_reproduced);
              ("defined_reproducers_missed_by_gauges_core", J.int core_repro_misses);
            ] );
        ("known_bugs", J.list cat); ("rejected_candidates", J.list (rejected direct));
        ("framac_unexplained_samples", J.list (List.map json_failure (take 60 gauges_only)));
        ("framac_control_failure_samples", J.list (List.map json_failure (take 20 control_too))); ("gauges_core_failure_samples", J.list (List.map json_failure (take 60 core_fails)));
        ("gauges_core_upstream_variant_failure_samples", J.list (List.map json_failure (take 60 core_upstream_fails)));
      ]
  in
  (match out_path with Some pth -> write_file pth (report ^ "\n") | None -> print_endline report);
  prerr_endline
    (p "[diff] status %s: %d oracle records, %d snippets; live failures not in control %d, also in control %d, crashes %d; catalogue %d (%d not reproduced); Gauges_core: %d checks, %d soundness or crash failures (upstream variants: %d)"
       (if passed then "passed" else "failed") records (List.length all) (List.length gauges_only) (List.length control_too) (List.length crashes) (List.length cat) not_reproduced
       e.e_checks (e.e_failures + core_repro_misses) e.e_upstream_failures);
  if e.e_checks = 0 then prerr_endline "[diff] WARNING: Part E ran 0 checks";
  List.iter (fun f -> prerr_endline (p "[diff] GAUGES_CORE %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 40 core_fails);
  List.iter (fun f -> prerr_endline (p "[diff] GAUGES_CORE_UPSTREAM_VARIANT %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 10 core_upstream_fails);
  List.iter (fun f -> prerr_endline (p "[diff] LIVE %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 40 gauges_only);
  List.iter (fun f -> prerr_endline (p "[diff] CONTROL %s %s %s %s: %s" f.f_part f.f_cfg f.f_kind f.f_where f.f_detail)) (take 10 control_too);
  if not passed then exit 1

let run () = match stage with "gen" -> run_gen () | "check" -> run_check () | _ -> ()
let () = K.Boot.Main.extend run
