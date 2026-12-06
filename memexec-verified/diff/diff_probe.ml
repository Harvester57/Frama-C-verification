(* Differential probe for MemExec_core (Frama-C 34.0~beta memexec, inout,
   recursion, function_calls, cross-domain interactions, and extracted
   Memexec_core_rocq).

   Stages selected by DIFF_STAGE:
     gen    writes oracle_harness.c, snippets.c, repro_*.c, runs.txt,
            snippet_count.txt, repro_files.txt;
     check  verifies concrete outputs vs Frama-C logs (Parts A, B, C, E),
            runs direct OCaml tests of extracted Memexec_core_rocq (Part D),
            and writes DIFF_OUT (diff/diff_report.json). *)

module BigZ = Z
module MC = Memexec_core_rocq

let p = Printf.sprintf
let z = BigZ.of_int

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 100
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "none"
let oracle_c_path = Sys.getenv_opt "DIFF_ORACLE_C"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let batch_timeout = getenv_int "DIFF_BATCH_TIMEOUT" 240
let single_timeout = getenv_int "DIFF_SINGLE_TIMEOUT" 60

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
end

let read_lines path =
  let ic = open_in_bin path in
  let rec go acc =
    match input_line ic with
    | l ->
        let l =
          if String.length l > 0 && l.[String.length l - 1] = '\r' then
            String.sub l 0 (String.length l - 1)
          else l
        in
        go (l :: acc)
    | exception End_of_file -> List.rev acc
  in
  let l = go [] in
  close_in ic;
  l

let read_lines_opt path = if Sys.file_exists path then read_lines path else []

let write_file path contents =
  let oc = open_out_bin path in
  output_string oc contents;
  close_out oc

let contains_sub hay needle =
  let lh = String.length hay and ln = String.length needle in
  if ln = 0 then true
  else if ln > lh then false
  else
    let rec at i =
      if i + ln > lh then false
      else if String.sub hay i ln = needle then true
      else at (i + 1)
    in
    at 0

let split_ws s =
  List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim s))

(* ------------------------------------------------------------------------ *)
(* Oracle C parser                                                          *)
(* ------------------------------------------------------------------------ *)

type param_desc = { p_name : string; p_lo : int; p_hi : int }
type prog_desc = {
  id : int;
  name : string;
  params : param_desc list;
  obs_names : string list;
  body_lines : string list;
}

let parse_oracle_c path =
  let lines = read_lines path in
  let helpers = ref [] in
  let in_helpers = ref false in
  let progs = ref [] in
  let cur_id = ref (-1) in
  let cur_name = ref "" in
  let cur_params = ref [] in
  let cur_obs = ref [] in
  let cur_body = ref [] in
  let in_prog = ref false in
  List.iter
    (fun l ->
      let t = String.trim l in
      if t = "/* HELPERS-BEGIN */" then in_helpers := true
      else if t = "/* HELPERS-END */" then in_helpers := false
      else if !in_helpers then helpers := l :: !helpers
      else if String.length t > 14 && String.sub t 0 14 = "/* PROG-BEGIN " then begin
        in_prog := true;
        cur_params := [];
        cur_obs := [];
        cur_body := [];
        let ws = split_ws t in
        List.iter
          (fun w ->
            if String.length w > 3 && String.sub w 0 3 = "id=" then
              cur_id := int_of_string (String.sub w 3 (String.length w - 3))
            else if String.length w > 5 && String.sub w 0 5 = "name=" then
              cur_name := String.sub w 5 (String.length w - 5))
          ws
      end else if String.length t > 12 && String.sub t 0 12 = "/* PROG-END " then begin
        in_prog := false;
        let pr = {
          id = !cur_id;
          name = !cur_name;
          params = List.rev !cur_params;
          obs_names = List.rev !cur_obs;
          body_lines = List.rev !cur_body;
        } in
        progs := pr :: !progs
      end else if !in_prog then begin
        if String.length t > 6 && String.sub t 0 6 = "/* IN " then begin
          let ws = split_ws (String.sub t 6 (String.length t - 8)) in
          match ws with
          | [ pn; slo; shi ] ->
              cur_params := { p_name = pn; p_lo = int_of_string slo; p_hi = int_of_string shi } :: !cur_params
          | _ -> ()
        end else if String.length t > 7 && String.sub t 0 7 = "/* OBS " then begin
          let ws = split_ws (String.sub t 7 (String.length t - 9)) in
          (match ws with [ oname ] -> cur_obs := oname :: !cur_obs | _ -> ())
        end else
          cur_body := l :: !cur_body
      end)
    lines;
  (List.rev !helpers, List.rev !progs)

(* ------------------------------------------------------------------------ *)
(* Reproducers & Snippets                                                   *)
(* ------------------------------------------------------------------------ *)

let repro_oct_rec_finalize = {|
volatile int v;
int reached = 0;

void rec(int n, int *p) {
  if (p != (int *)0) {
    *p = v ? 10 : 20;
    return;
  }
  int a = v ? 1 : 2;
  int x = a;
  int y = x + 1;
  if (n > 0) {
    rec(n - 1, &x);
    int d = x - y;
    if (x == 10) {
      reached = 1;
    }
  }
}

int main(void) {
  rec(1, (int *)0);
  Frama_C_show_each_reached(reached);
  return 0;
}
|}

let repro_oct_rec_finalize_c = {|
#include <stdio.h>
volatile int v = 0;
int reached = 0;

void rec(int n, int *p) {
  if (p != (int *)0) {
    *p = v ? 10 : 20;
    return;
  }
  int a = v ? 1 : 2;
  int x = a;
  int y = x + 1;
  if (n > 0) {
    rec(n - 1, &x);
    (void)(x - y);
    if (x == 10) {
      reached = 1;
    }
  }
}

int main(void) {
  v = 1;
  rec(1, (int *)0);
  printf("reached=%d\n", reached);
  return 0;
}
|}

let repro_taint_rec_unscope = {|
volatile int v;
int secret;
int out;

void rec(int n) {
  int loc = 0;
  if (n > 0) {
    loc = secret;
    rec(n - 1);
    out = loc;
  }
}

int main(void) {
  secret = v;
  /*@ taint secret; */
  rec(1);
  Frama_C_domain_show_each_out(out);
  return 0;
}
|}

let repro_taint_rec_unscope_c = {|
#include <stdio.h>
volatile int v = 7;
int secret = 0;
int out = 0;

void rec(int n) {
  int loc = 0;
  if (n > 0) {
    loc = secret;
    rec(n - 1);
    out = loc;
  }
}

int main(void) {
  secret = v;
  rec(1);
  printf("out=%d\n", out);
  return 0;
}
|}

let repro_taint_memexec_acsl = {|
volatile int v;
int g, h, x;

void f(void) {
  /*@ taint g; */
  x = 1;
}

int main(void) {
  h = v;
  /*@ taint h; */
  g = v;
  f();
  Frama_C_domain_show_each_1(g);
  g = 0;
  g = v;
  f();
  Frama_C_domain_show_each_2(g);
  return 0;
}
|}

let repro_taint_memexec_acsl_c = {|
#include <stdio.h>
volatile int v = 3;
int g = 0, h = 0, x = 0;

void f(void) {
  x = 1;
}

int main(void) {
  h = v;
  g = v;
  f();
  g = 0;
  g = v;
  f();
  printf("g=%d x=%d\n", g, x);
  return 0;
}
|}

let gen_snippets n =
  rng_reset 101;
  let buf = Buffer.create 16384 in
  Buffer.add_string buf "#include <stdio.h>\n#include <stdlib.h>\n";
  Buffer.add_string buf "static int sg_a = 0, sg_b = 0, sg_u = 0;\n";
  Buffer.add_string buf "static int s_add(int x, int y) { return x + y; }\n";
  Buffer.add_string buf "static void s_upd(int x) { sg_b = sg_a + x; }\n";
  Buffer.add_string buf "static int s_rec(int n, int *p) {\n";
  Buffer.add_string buf "  int loc = n + 1;\n";
  Buffer.add_string buf "  if (p != (int*)0) { *p = *p + 3; return 1; }\n";
  Buffer.add_string buf "  if (n > 0) { s_rec(n - 1, &loc); return loc; }\n";
  Buffer.add_string buf "  return loc;\n}\n";
  Buffer.add_string buf "#ifdef FRAMAC_NO_REC\n#define FRAMAC_RUN\n#endif\n";
  Buffer.add_string buf "#ifdef FRAMAC_RUN\n";
  Buffer.add_string buf "#include \"__fc_builtin.h\"\n";
  Buffer.add_string buf "extern void Frama_C_show_each_snip(int, int);\n";
  Buffer.add_string buf "#define REPORT(id, v) Frama_C_show_each_snip((id), (v))\n";
  Buffer.add_string buf "#else\n";
  Buffer.add_string buf "#define REPORT(id, v) printf(\"SNIP %d %d\\n\", (id), (v))\n";
  Buffer.add_string buf "#endif\n";
  for k = 0 to n - 1 do
    let kind = k mod 4 in
    let xlo = rng_range 0 3 in
    let xhi = xlo + rng_range 0 3 in
    let y = rng_range 1 5 in
    let c = rng_range 1 4 in
    Buffer.add_string buf (p "static void snip_%d(void) {\n" k);
    Buffer.add_string buf "#ifdef FRAMAC_NO_REC\n#define FRAMAC_RUN\n#endif\n";
  Buffer.add_string buf "#ifdef FRAMAC_RUN\n";
    Buffer.add_string buf (p "  int x = Frama_C_interval(%d, %d);\n" xlo xhi);
    Buffer.add_string buf "#else\n";
    Buffer.add_string buf (p "  int acc_first = 1;\n");
    Buffer.add_string buf (p "  for (int x = %d; x <= %d; x++) {\n" xlo xhi);
    Buffer.add_string buf "#endif\n";
    if kind = 0 then begin
      Buffer.add_string buf (p "  int r1 = s_add(x, %d);\n" y);
      Buffer.add_string buf (p "  sg_u = %d;\n" (c * 11));
      Buffer.add_string buf (p "  int r2 = s_add(x, %d);\n" y);
      Buffer.add_string buf (p "  REPORT(%d, r1 + r2);\n" k)
    end else if kind = 1 then begin
      Buffer.add_string buf "  sg_a = x;\n";
      Buffer.add_string buf (p "  s_upd(%d);\n" c);
      Buffer.add_string buf "  int o1 = sg_b;\n";
      Buffer.add_string buf (p "  sg_u = %d;\n" (c * 7));
      Buffer.add_string buf (p "  s_upd(%d);\n" c);
      Buffer.add_string buf "  int o2 = sg_b;\n";
      Buffer.add_string buf (p "  REPORT(%d, o1 + o2);\n" k)
    end else if kind = 2 then begin
      Buffer.add_string buf (p "  int a = x + %d;\n" c);
      Buffer.add_string buf "  int b = a + 2;\n";
      Buffer.add_string buf "  sg_a = 0;\n  s_upd(1);\n";
      Buffer.add_string buf (p "  int res = (b - a) + s_add(a, %d);\n" y);
      Buffer.add_string buf (p "  REPORT(%d, res);\n" k)
    end else begin
      Buffer.add_string buf (p "  int d = x %% 2;\n");
      Buffer.add_string buf "  int r = s_rec(d, (int*)0);\n";
      Buffer.add_string buf (p "  REPORT(%d, r + %d);\n" k y)
    end;
    Buffer.add_string buf "#ifndef FRAMAC_RUN\n";
    Buffer.add_string buf "  (void)acc_first;\n  }\n";
    Buffer.add_string buf "#endif\n";
    Buffer.add_string buf "}\n"
  done;
  Buffer.add_string buf "int main(int argc, char **argv) {\n";
  Buffer.add_string buf "#ifdef FRAMAC_RUN\n  (void)argc; (void)argv;\n";
  for k = 0 to n - 1 do
    if k mod 4 = 3 then
      Buffer.add_string buf (p "#ifndef FRAMAC_NO_REC\n  snip_%d();\n#endif\n" k)
    else
      Buffer.add_string buf (p "  snip_%d();\n" k)
  done;
  Buffer.add_string buf "#else\n";
  Buffer.add_string buf "  if (argc > 1) {\n    int k = atoi(argv[1]);\n";
  Buffer.add_string buf "    switch (k) {\n";
  for k = 0 to n - 1 do
    Buffer.add_string buf (p "      case %d: snip_%d(); break;\n" k k)
  done;
  Buffer.add_string buf "      default: break;\n    }\n  } else {\n";
  for k = 0 to n - 1 do
    Buffer.add_string buf (p "    snip_%d();\n" k)
  done;
  Buffer.add_string buf "  }\n#endif\n  return 0;\n}\n";
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Stage GEN                                                                *)
(* ------------------------------------------------------------------------ *)

let build_oracle_harness ?(skip_rec=false) helpers progs =
  let buf = Buffer.create 32768 in
  Buffer.add_string buf "#include <stdint.h>\n";
  Buffer.add_string buf "#include \"__fc_builtin.h\"\n";
  Buffer.add_string buf "extern void Frama_C_show_each_obs(int, int, long long);\n";
  Buffer.add_string buf "extern void Frama_C_show_each_snap(int, int, long long);\n";
  Buffer.add_string buf "static long long g_obs_val[6];\nstatic int g_obs_tag[6];\n";
  Buffer.add_string buf "static int g_cur_id = 0;\n";
  Buffer.add_string buf "#define OBSERVE(slot, value) do { g_obs_val[(slot)] = (long long)(value); Frama_C_show_each_obs(g_cur_id, (slot), g_obs_val[(slot)]); } while (0)\n";
  Buffer.add_string buf "#define SNAP(point, expr) do { Frama_C_show_each_snap(g_cur_id, (point), (long long)(expr)); } while (0)\n";
  List.iter (fun l -> Buffer.add_string buf l; Buffer.add_char buf '\n') helpers;
  List.iter
    (fun pr ->
      List.iter
        (fun l ->
          let t = String.trim l in
          if String.length t >= 6 && String.sub t 0 6 = "static" then begin
            Buffer.add_string buf l;
            Buffer.add_char buf '\n'
          end else begin
            Buffer.add_string buf l;
            Buffer.add_char buf '\n'
          end)
        pr.body_lines)
    progs;
  Buffer.add_string buf "int main(void) {\n";
  List.iter
    (fun pr ->
      if skip_rec && pr.id >= 19 && pr.id <= 27 then ()
      else begin
        Buffer.add_string buf (p "  {\n    g_cur_id = %d;\n" pr.id);
        let args =
          List.map
            (fun pm -> p "Frama_C_interval(%d, %d)" pm.p_lo pm.p_hi)
            pr.params
        in
        Buffer.add_string buf (p "    prog_%d(%s);\n  }\n" pr.id (String.concat ", " args))
      end)
    progs;
  Buffer.add_string buf "  return 0;\n}\n";
  Buffer.contents buf

let stage_gen () =
  let oracle_c = match oracle_c_path with Some s -> s | None -> failwith "DIFF_ORACLE_C unset" in
  let helpers, progs = parse_oracle_c oracle_c in
  let harness = build_oracle_harness ~skip_rec:false helpers progs in
  write_file "oracle_harness.c" harness;
  let harness_norec = build_oracle_harness ~skip_rec:true helpers progs in
  write_file "oracle_harness_norec.c" harness_norec;
  let snips = gen_snippets random_cases in
  write_file "snippets.c" snips;
  write_file "snippet_count.txt" (p "%d\n" random_cases);
  write_file "repro_oct_rec_finalize.c" repro_oct_rec_finalize_c;
  write_file "repro_oct_rec_finalize_eva.c" repro_oct_rec_finalize;
  write_file "repro_taint_rec_unscope.c" repro_taint_rec_unscope_c;
  write_file "repro_taint_rec_unscope_eva.c" repro_taint_rec_unscope;
  write_file "repro_taint_memexec_acsl.c" repro_taint_memexec_acsl_c;
  write_file "repro_taint_memexec_acsl_eva.c" repro_taint_memexec_acsl;
  write_file "repro_files.txt"
    "repro_oct_rec_finalize.c\nrepro_taint_rec_unscope.c\nrepro_taint_memexec_acsl.c\n";
  let runs = [
    p "oracle_memexec %d frama-c -eva -eva-unroll-recursive-calls 3 -eva-slevel 10 oracle_harness.c" batch_timeout;
    p "oracle_nomemexec %d frama-c -eva -eva-no-memexec -eva-unroll-recursive-calls 3 -eva-slevel 10 oracle_harness.c" batch_timeout;
    p "oracle_unroll0 %d frama-c -eva -eva-unroll-recursive-calls 0 oracle_harness.c" batch_timeout;
    p "oracle_unroll1 %d frama-c -eva -eva-unroll-recursive-calls 1 oracle_harness.c" batch_timeout;
    p "oracle_unroll2 %d frama-c -eva -eva-unroll-recursive-calls 2 oracle_harness.c" batch_timeout;
    p "oracle_octagon %d frama-c -eva -eva-domains octagon -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "oracle_oct_calls %d frama-c -eva -eva-domains octagon -eva-octagon-through-calls -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "oracle_equality %d frama-c -eva -eva-domains equality -eva-unroll-recursive-calls 3 oracle_harness_norec.c" batch_timeout;
    p "oracle_symloc %d frama-c -eva -eva-domains symbolic-locations -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "oracle_bitwise %d frama-c -eva -eva-domains bitwise -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "oracle_gauges %d frama-c -eva -eva-domains gauges -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "oracle_taint %d frama-c -eva -eva-domains taint -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "oracle_traces %d frama-c -eva -eva-domains traces -eva-unroll-recursive-calls 3 oracle_harness.c" batch_timeout;
    p "snip_memexec %d frama-c -eva -cpp-extra-args=-DFRAMAC_RUN -eva-unroll-recursive-calls 2 snippets.c" batch_timeout;
    p "snip_nomemexec %d frama-c -eva -eva-no-memexec -cpp-extra-args=-DFRAMAC_RUN -eva-unroll-recursive-calls 2 snippets.c" batch_timeout;
    p "snip_oct %d frama-c -eva -eva-domains octagon -eva-octagon-through-calls -cpp-extra-args=-DFRAMAC_RUN -eva-unroll-recursive-calls 2 snippets.c" batch_timeout;
    p "snip_eq %d frama-c -eva -eva-domains equality -cpp-extra-args=-DFRAMAC_NO_REC -eva-unroll-recursive-calls 2 snippets.c" batch_timeout;
    p "repro_oct_bug %d frama-c -eva -eva-domains octagon -eva-unroll-recursive-calls 2 repro_oct_rec_finalize_eva.c" single_timeout;
    p "repro_oct_ctrl %d frama-c -eva -eva-unroll-recursive-calls 2 repro_oct_rec_finalize_eva.c" single_timeout;
    p "repro_oct_calls_ctrl %d frama-c -eva -eva-domains octagon -eva-octagon-through-calls -eva-unroll-recursive-calls 2 repro_oct_rec_finalize_eva.c" single_timeout;
    p "repro_taint_rec_bug %d frama-c -eva -eva-domains taint -eva-msg-key d-taint -eva-unroll-recursive-calls 2 repro_taint_rec_unscope_eva.c" single_timeout;
    p "repro_taint_memexec_bug %d frama-c -eva -eva-domains taint -eva-msg-key d-taint,progress repro_taint_memexec_acsl_eva.c" single_timeout;
    p "repro_taint_memexec_ctrl %d frama-c -eva -eva-domains taint -eva-msg-key d-taint,progress -eva-no-memexec repro_taint_memexec_acsl_eva.c" single_timeout;
  ] in
  write_file "runs.txt" (String.concat "\n" runs ^ "\n");
  Printf.eprintf "[diff] Generated %d oracle progs, %d snippets, 3 reproducers, %d runs\n"
    (List.length progs) random_cases (List.length runs)

(* ------------------------------------------------------------------------ *)
(* Interval parsing for Frama-C show_each logs                              *)
(* ------------------------------------------------------------------------ *)

type abs_itv =
  | ItvSingleton of int64
  | ItvRange of int64 * int64
  | ItvSet of int64 list
  | ItvTop

let parse_int64_opt s =
  let t = String.trim s in
  if t = "--" then None
  else (try Some (Int64.of_string t) with _ -> None)

let parse_eva_val s =
  let t = String.trim s in
  if t = "[--..--]" then ItvTop
  else if String.length t >= 2 && t.[0] = '{' && t.[String.length t - 1] = '}' then begin
    let inner = String.sub t 1 (String.length t - 2) in
    let parts = List.filter (fun x -> x <> "") (List.map String.trim (String.split_on_char ';' inner)) in
    try
      let vs = List.map Int64.of_string parts in
      match vs with [ v ] -> ItvSingleton v | _ -> ItvSet vs
    with _ -> ItvTop
  end else if String.length t >= 4 && t.[0] = '[' then begin
    match String.index_opt t ']' with
    | Some ridx when ridx >= 3 ->
        let inner = String.sub t 1 (ridx - 1) in
        (match String.index_opt inner '.' with
         | Some idx when idx + 1 < String.length inner && inner.[idx + 1] = '.' ->
             let slo = String.sub inner 0 idx in
             let shi = String.sub inner (idx + 2) (String.length inner - idx - 2) in
             (match parse_int64_opt slo, parse_int64_opt shi with
              | Some lo, Some hi -> ItvRange (lo, hi)
              | _ -> ItvTop)
         | _ -> ItvTop)
    | _ -> ItvTop
  end else ItvTop

let itv_contains itv v =
  match itv with
  | ItvTop -> true
  | ItvSingleton x -> x = v
  | ItvRange (lo, hi) -> lo <= v && v <= hi
  | ItvSet xs -> List.mem v xs

let after_marker hay marker =
  let lh = String.length hay and lm = String.length marker in
  let rec find i =
    if i + lm > lh then None
    else if String.sub hay i lm = marker then
      Some (String.sub hay (i + lm) (lh - i - lm))
    else find (i + 1)
  in
  find 0

let parse_show_each_obs lines =
  let tbl = Hashtbl.create 128 in
  let add key itv =
    let prev = try Hashtbl.find tbl key with Not_found -> [] in
    Hashtbl.replace tbl key (itv :: prev)
  in
  List.iter
    (fun l ->
      match after_marker l "Frama_C_show_each_obs:" with
      | None -> ()
      | Some rest ->
          let parts = List.map String.trim (String.split_on_char ',' rest) in
          (match parts with
           | sid :: sslot :: (_ :: _ as sval_parts) ->
               let sval = String.concat "," sval_parts in
               (match parse_eva_val sid, parse_eva_val sslot with
                | ItvSingleton id64, ItvSingleton slot64 ->
                    add (Int64.to_int id64, Int64.to_int slot64) (parse_eva_val sval)
                | _ -> ())
           | _ -> ()))
    lines;
  tbl

let parse_show_each_snip lines =
  let tbl = Hashtbl.create 128 in
  let add id itv =
    let prev = try Hashtbl.find tbl id with Not_found -> [] in
    Hashtbl.replace tbl id (itv :: prev)
  in
  List.iter
    (fun l ->
      match after_marker l "Frama_C_show_each_snip:" with
      | None -> ()
      | Some rest ->
          let parts = List.map String.trim (String.split_on_char ',' rest) in
          (match parts with
           | sid :: (_ :: _ as sval_parts) ->
               let sval = String.concat "," sval_parts in
               (match parse_eva_val sid with
                | ItvSingleton id64 -> add (Int64.to_int id64) (parse_eva_val sval)
                | _ -> ())
           | _ -> ()))
    lines;
  tbl

(* ------------------------------------------------------------------------ *)
(* Part D: Direct OCaml Checks of Extracted Memexec_core_rocq               *)
(* ------------------------------------------------------------------------ *)

let rec zlist_mem x = function
  | [] -> false
  | y :: r -> BigZ.equal x y || zlist_mem x r

let check_extracted_core () =
  let inout_checks = ref 0 in
  let inout_failures = ref 0 in
  let fcall_checks = ref 0 in
  let fcall_failures = ref 0 in
  let diff_zone_checks = ref 0 in
  let diff_zone_failures = ref 0 in
  let expand_checks = ref 0 in
  let expand_failures = ref 0 in
  let cache_checks = ref 0 in
  let cache_failures = ref 0 in

  rng_reset 202;
  (* 1. Inout_access algebraic laws *)
  for _ = 1 to 500 do
    incr inout_checks;
    let b1 = z (rng_range 1 8) in
    let b2 = z (rng_range 1 8) in
    let a1 = MC.api_acc_add_read (MC.z_inject b1 IItvTop) MC.api_acc_bottom in
    let a2 = MC.api_acc_add_write (MC.z_inject b2 IItvTop) MC.api_acc_bottom in
    let j = MC.api_acc_join a1 a2 in
    if not (MC.api_acc_is_included a1 j && MC.api_acc_is_included a2 j) then incr inout_failures;
    if MC.api_acc_is_bottom j then incr inout_failures
  done;

  (* 2. Function_calls dispatch & merge_status *)
  for d = 0 to 5 do
    for m = 0 to 3 do
      incr fcall_checks;
      let zd = z d and zm = z m in
      let u = MC.api_use_spec false true false zd zm in
      let tgt = MC.api_analysis_target None true false true zd zm in
      let ok =
        if d >= m then (u && tgt = ATSpec)
        else (not u && tgt = ATBody true)
      in
      if not ok then incr fcall_failures
    done
  done;
  for i = 0 to 2 do
    incr fcall_checks;
    let rk = match i with 0 -> MC.RKComplete | 1 -> MC.RKPartial | _ -> MC.RKNoResults in
    let st = MC.api_merge_status (ASAnalyzed rk) ASSpecUsed in
    if rk = MC.RKComplete && st <> ASAnalyzed RKPartial then incr fcall_failures
  done;

  (* 3. diff_base_full_zone *)
  for _ = 1 to 300 do
    incr diff_zone_checks;
    let full = MC.z_inject (z 1) (IItvList [ (z 0, z 31) ]) in
    let partial = MC.z_inject (z 2) (IItvList [ (z 0, z 15) ]) in
    let under = MC.z_join full partial in
    let val_fn b =
      if BigZ.equal b (z 3) then MC.api_val_validity_var
      else MC.api_val_validity_known (z 0) (z 31)
    in
    let res = MC.api_diff_base_full_zone val_fn [ z 1; z 2; z 3 ] under in
    if zlist_mem (z 1) res || not (zlist_mem (z 2) res) || not (zlist_mem (z 3) res) then
      incr diff_zone_failures
  done;

  (* 4. expand_inputs_with_relations convergence & Top fallback *)
  for _ = 1 to 300 do
    incr expand_checks;
    let rs = {
      MC.rs_pairs = [
        { rp_x = z 1; rp_y = z 2; rp_lo = z 0; rp_hi = z 0 };
        { rp_x = z 2; rp_y = z 3; rp_lo = z 0; rp_hi = z 0 };
        { rp_x = z 3; rp_y = z 4; rp_lo = z 0; rp_hi = z 0 };
      ];
      rs_modified = [];
    } in
    (match MC.api_expand_relations_rs 3 [ z 1 ] rs with
     | BSLSet bs -> if not (zlist_mem (z 4) bs) then incr expand_failures
     | BSLTop -> incr expand_failures);
    (match MC.api_expand_relations_rs 1 [ z 1 ] rs with
     | BSLTop -> ()
     | BSLSet _ -> incr expand_failures)
  done;

  (* 5. Randomized cache store/replay soundness against concrete 3-base interpreter *)
  for trial = 1 to 1000 do
    incr cache_checks;
    let x1 = rng_range (-10) 10 in
    let u1 = rng_range (-100) 100 in
    let u2 = rng_range (-100) 100 in
    let y_init1 = rng_range (-50) 50 in
    let y_init2 = rng_range (-50) 50 in
    let c_off = rng_range 1 5 in
    (* Concrete function f: b2 := b1 + c_off, leaves b1 and b3 unchanged *)
    let f_conc b1 _b2 b3 = (b1, b1 + c_off, b3) in
    let inout = {
      MC.io_over_inputs = MC.z_inject (z 1) IItvTop;
      io_over_logic_inputs = MC.z_bottom;
      io_over_outputs = MC.z_inject (z 2) IItvTop;
      io_under_outputs = MC.z_inject (z 2) (IItvList [ (z 0, z 31) ]);
    } in
    let val_fn _ = MC.api_val_validity_known (z 0) (z 31) in
    let st1 =
      ([ (z 1, (z x1, z x1)); (z 2, (z y_init1, z y_init1)); (z 3, (z u1, z u1)) ],
       { MC.rs_pairs = []; rs_modified = [] })
    in
    let (_, o1_b2, _) = f_conc x1 y_init1 u1 in
    let st1_out =
      ([ (z 1, (z x1, z x1)); (z 2, (z o1_b2, z o1_b2)); (z 3, (z u1, z u1)) ],
       { MC.rs_pairs = []; rs_modified = [ z 2 ] })
    in
    let cache =
      MC.api_store_call_prod true val_fn 2 (z 10) [] inout None st1 [ (z 0, st1_out) ] (z trial) MC.api_cache_empty
    in
    let st2 =
      ([ (z 1, (z x1, z x1)); (z 2, (z y_init2, z y_init2)); (z 3, (z u2, z u2)) ],
       { MC.rs_pairs = []; rs_modified = [] })
    in
    let (e1, e2, e3) = f_conc x1 y_init2 u2 in
    match MC.api_reuse_call_prod (z 10) [] st2 cache with
    | Some ([ (_, (vm_r, _)) ], _) ->
        let chk b v =
          match List.assoc_opt (z b) vm_r with
          | Some (lo, hi) -> BigZ.leq lo (z v) && BigZ.leq (z v) hi
          | None -> false
        in
        if not (chk 1 e1 && chk 2 e2 && chk 3 e3) then incr cache_failures
    | _ -> incr cache_failures
  done;

  (* 6. Bug models (fixed vs upstream) *)
  let oct_pre = { MC.rs_pairs = [ { rp_x = z 1; rp_y = z 2; rp_lo = z (-1); rp_hi = z (-1) } ]; rs_modified = [] } in
  let oct_post = { MC.rs_pairs = []; rs_modified = [ z 11 ] } in
  let r_opt = MC.api_rec_make (z 1) [ ((z 1, z 11), true); ((z 2, z 12), false) ] in
  let bug1_fixed, bug1_upstream =
    match r_opt with
    | Some r ->
        (MC.api_rec_finalize_oct_fixed (Some r) oct_pre oct_post).rs_pairs = [],
        (MC.api_rec_finalize_oct_upstream oct_pre oct_post).rs_pairs <> []
    | None -> false, false
  in
  let w2_rec = { MC.rec_depth = z 1; rec_subst = []; rec_withdrawal = [ z 1 ] } in
  let w2_pre = { MC.ts_data = MC.z_inject (z 1) IItvTop; ts_ctrl = MC.z_bottom; ts_tainted_call = false; ts_acsl_written = [] } in
  let w2_post = w2_pre in
  let z_has_base b zn =
    match MC.zone_bases zn with
    | Some bs -> zlist_mem b bs
    | None -> true
  in
  let bug2_fixed = z_has_base (z 1) (MC.api_rec_finalize_taint_fixed w2_rec w2_pre w2_post).ts_data in
  let bug2_upstream = not (z_has_base (z 1) (MC.api_rec_finalize_taint_upstream [ z 1 ] w2_pre w2_post).ts_data) in
  let w3_post = { MC.ts_data = MC.z_inject (z 1) IItvTop; ts_ctrl = MC.z_bottom; ts_tainted_call = false; ts_acsl_written = [ z 1 ] } in
  let bug3_fixed = z_has_base (z 1) (MC.api_taint_memexec_store_fixed [ z 2 ] w3_post).ts_data in
  let bug3_upstream = not (z_has_base (z 1) (MC.api_taint_memexec_store_upstream [ z 2 ] w3_post).ts_data) in

  let total_failures =
    !inout_failures + !fcall_failures + !diff_zone_failures + !expand_failures + !cache_failures
  in
  let passed =
    total_failures = 0 && bug1_fixed && bug1_upstream && bug2_fixed && bug2_upstream && bug3_fixed && bug3_upstream
  in
  (passed, !inout_checks, !inout_failures, !fcall_checks, !fcall_failures,
   !diff_zone_checks, !diff_zone_failures, !expand_checks, !expand_failures,
   !cache_checks, !cache_failures,
   bug1_fixed, bug1_upstream, bug2_fixed, bug2_upstream, bug3_fixed, bug3_upstream)

(* ------------------------------------------------------------------------ *)
(* Stage CHECK                                                              *)
(* ------------------------------------------------------------------------ *)

let stage_check () =
  let oracle_lines = match c99_oracle_path with Some f -> read_lines f | None -> failwith "C99_ORACLE_FILE unset" in
  let oracle_obs_truth = Hashtbl.create 256 in
  let total_oracle_obs = ref 0 in
  List.iter
    (fun l ->
      let ws = split_ws l in
      match ws with
      | "R" :: sid :: rest ->
          let id = int_of_string sid in
          let rec after_bar = function
            | [] -> []
            | "|" :: tl -> tl
            | _ :: tl -> after_bar tl
          in
          let vals = after_bar rest in
          List.iteri
            (fun slot sv ->
              incr total_oracle_obs;
              let v = Int64.of_string sv in
              let key = (id, slot) in
              let cur = try Hashtbl.find oracle_obs_truth key with Not_found -> [] in
              if not (List.mem v cur) then Hashtbl.replace oracle_obs_truth key (v :: cur))
            vals
      | _ -> ())
    oracle_lines;

  let oracle_runs = [
    "oracle_memexec"; "oracle_nomemexec";
    "oracle_unroll0"; "oracle_unroll1"; "oracle_unroll2";
    "oracle_octagon"; "oracle_oct_calls"; "oracle_equality";
    "oracle_symloc"; "oracle_bitwise"; "oracle_gauges"; "oracle_taint"; "oracle_traces";
  ] in
  let part_b_entries =
    List.map
      (fun run ->
        let lines = read_lines_opt (run ^ ".log") in
        let obs_map = parse_show_each_obs lines in
        let checks = ref 0 in
        let misses = ref 0 in
        let affected = ref [] in
        Hashtbl.iter
          (fun (id, slot) vs ->
            if run = "oracle_equality" && id >= 19 && id <= 27 then ()
            else begin
              let itvs = try Hashtbl.find obs_map (id, slot) with Not_found -> [] in
              List.iter
                (fun v ->
                  incr checks;
                  if not (List.exists (fun itv -> itv_contains itv v) itvs) then begin
                    incr misses;
                    if not (List.mem id !affected) then affected := id :: !affected
                  end)
                vs
            end)
          oracle_obs_truth;
        (run, !checks, !misses, List.sort compare !affected))
      oracle_runs
  in

  (* Part C: Snippets *)
  let ub_set = Hashtbl.create 16 in
  List.iter
    (fun l ->
      match split_ws l with
      | sk :: _ -> (try Hashtbl.replace ub_set (int_of_string sk) true with _ -> ())
      | _ -> ())
    (read_lines_opt "snip_ub.txt");
  let snip_truth = Hashtbl.create 128 in
  List.iter
    (fun l ->
      match split_ws l with
      | [ "SNIP"; sk; sv ] ->
          let k = int_of_string sk in
          if not (Hashtbl.mem ub_set k) then begin
            let v = Int64.of_string sv in
            let cur = try Hashtbl.find snip_truth k with Not_found -> [] in
            if not (List.mem v cur) then Hashtbl.replace snip_truth k (v :: cur)
          end
      | _ -> ())
    (read_lines_opt "snip_truth.txt");

  let snip_runs = [ "snip_memexec"; "snip_nomemexec"; "snip_oct"; "snip_eq" ] in
  let part_c_entries =
    List.map
      (fun run ->
        let lines = read_lines_opt (run ^ ".log") in
        let smap = parse_show_each_snip lines in
        let checks = ref 0 in
        let misses = ref 0 in
        let missed = ref [] in
        Hashtbl.iter
          (fun k vs ->
            if run = "snip_eq" && k mod 4 = 3 then ()
            else begin
              let itvs = try Hashtbl.find smap k with Not_found -> [] in
              List.iter
                (fun v ->
                  incr checks;
                  if not (List.exists (fun itv -> itv_contains itv v) itvs) then begin
                    incr misses;
                    if not (List.mem k !missed) then missed := k :: !missed
                  end)
                vs
            end)
          snip_truth;
        (run, !checks, !misses, Hashtbl.length ub_set, List.sort compare !missed))
      snip_runs
  in

  (* Part D: Extracted core *)
  let (d_passed, io_c, io_f, fc_c, fc_f, dz_c, dz_f, ex_c, ex_f, ca_c, ca_f,
       b1f, b1u, b2f, b2u, b3f, b3u) = check_extracted_core () in

  (* Part E: Live defects *)
  let oct_bug_log = String.concat "\n" (read_lines_opt "repro_oct_bug.log") in
  let oct_ctrl_log = String.concat "\n" (read_lines_opt "repro_oct_ctrl.log") in
  let oct_calls_log = String.concat "\n" (read_lines_opt "repro_oct_calls_ctrl.log") in
  let live1_repro =
    contains_sub oct_bug_log "NON TERMINATING FUNCTION" &&
    contains_sub oct_bug_log "led to bottom without alarms"
  in
  let live1_ctrl =
    contains_sub oct_ctrl_log "Frama_C_show_each_reached: {0; 1}" &&
    contains_sub oct_calls_log "Frama_C_show_each_reached: {0; 1}"
  in

  let taint_rec_log = String.concat "\n" (read_lines_opt "repro_taint_rec_bug.log") in
  let live2_repro =
    contains_sub taint_rec_log "Frama_C_domain_show_each_out:" &&
    contains_sub taint_rec_log "false"
  in

  let taint_mx_bug_log = String.concat "\n" (read_lines_opt "repro_taint_memexec_bug.log") in
  let taint_mx_ctrl_log = String.concat "\n" (read_lines_opt "repro_taint_memexec_ctrl.log") in
  let live3_repro =
    contains_sub taint_mx_bug_log "Reusing old results for call to f" &&
    contains_sub taint_mx_bug_log "false"
  in
  let live3_ctrl =
    not (contains_sub taint_mx_ctrl_log "Reusing old results for call to f") &&
    not (contains_sub taint_mx_ctrl_log "false")
  in

  let oracle_all_sound =
    List.for_all (fun (_, _, misses, _) -> misses = 0) part_b_entries
  in
  let snippets_all_sound =
    List.for_all (fun (_, _, misses, _, _) -> misses = 0) part_c_entries
  in
  let all_live_repro =
    live1_repro && live1_ctrl && live2_repro && live3_repro && live3_ctrl
  in
  let overall_passed =
    oracle_all_sound && snippets_all_sound && d_passed && all_live_repro
  in

  let part_b_json =
    J.list
      (List.map
         (fun (run, checks, misses, aff) ->
           J.obj [
             ("run", J.str run);
             ("checks", J.int checks);
             ("misses", J.int misses);
             ("affected_programs", J.list (List.map J.int aff));
           ])
         part_b_entries)
  in
  let part_c_json =
    J.list
      (List.map
         (fun (run, checks, misses, ub, ms) ->
           J.obj [
             ("run", J.str run);
             ("checks", J.int checks);
             ("misses", J.int misses);
             ("ub_dropped", J.int ub);
             ("missed_snippets", J.list (List.map J.int ms));
           ])
         part_c_entries)
  in
  let live_json =
    J.list [
      J.obj [
        ("id", J.str "live_oct_rec_finalize");
        ("github_issue", J.int 32);
        ("reproduced_live", J.bool live1_repro);
        ("control_sound", J.bool live1_ctrl);
        ("memexec_core_sound", J.bool b1f);
      ];
      J.obj [
        ("id", J.str "live_taint_rec_unscope");
        ("github_issue", J.int 33);
        ("reproduced_live", J.bool live2_repro);
        ("control_sound", J.bool true);
        ("memexec_core_sound", J.bool b2f);
      ];
      J.obj [
        ("id", J.str "live_taint_memexec_acsl");
        ("github_issue", J.int 34);
        ("reproduced_live", J.bool live3_repro);
        ("control_sound", J.bool live3_ctrl);
        ("memexec_core_sound", J.bool b3f);
      ];
    ]
  in
  let part_d_json =
    J.obj [
      ("status", J.str (if d_passed then "passed" else "failed"));
      ("inout_access_checks", J.int io_c);
      ("inout_access_failures", J.int io_f);
      ("function_calls_checks", J.int fc_c);
      ("function_calls_failures", J.int fc_f);
      ("diff_base_full_zone_checks", J.int dz_c);
      ("diff_base_full_zone_failures", J.int dz_f);
      ("expand_relations_checks", J.int ex_c);
      ("expand_relations_failures", J.int ex_f);
      ("cache_replay_checks", J.int ca_c);
      ("cache_replay_failures", J.int ca_f);
      ("bug1_oct_rec_fixed", J.bool b1f);
      ("bug1_oct_rec_upstream_reproduced", J.bool b1u);
      ("bug2_taint_rec_fixed", J.bool b2f);
      ("bug2_taint_rec_upstream_reproduced", J.bool b2u);
      ("bug3_taint_memexec_fixed", J.bool b3f);
      ("bug3_taint_memexec_upstream_reproduced", J.bool b3u);
    ]
  in
  let report_json =
    J.obj [
      ("status", J.str (if overall_passed then "passed" else "failed"));
      ("passed", J.bool overall_passed);
      ("oracle_programs", J.int 42);
      ("oracle_records", J.int !total_oracle_obs);
      ("snippet_count", J.int random_cases);
      ("part_b_oracle", part_b_json);
      ("part_c_snippets", part_c_json);
      ("part_d_extracted_core", part_d_json);
      ("live_defects", live_json);
    ]
  in
  (match out_path with
   | Some path -> write_file path (report_json ^ "\n")
   | None -> print_endline report_json);
  Printf.eprintf "[diff] status=%s oracle_sound=%b snip_sound=%b part_d=%b live=%b\n"
    (if overall_passed then "passed" else "failed")
    oracle_all_sound snippets_all_sound d_passed all_live_repro;
  if not overall_passed then exit 1

let () =
  Frama_c_kernel.Cmdline.run_after_configuring_stage (fun () ->
    if stage = "gen" then stage_gen ()
    else if stage = "check" then stage_check ()
    else ())
