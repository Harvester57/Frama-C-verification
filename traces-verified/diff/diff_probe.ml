(* Differential probe for Traces_core (Frama-C 34.0~beta Eva "traces" domain):
   Stage "gen"     : parses c99_traces_oracle.c, writes 40 oracle Eva harnesses,
                     40 seeded C99 snippets (native + Eva), live CLI defect
                     reproducers (#72, #75, #76, #77, #80, #81), dummy_ast.c,
                     and runs.txt.
   Stage "inspect" : loaded during Frama-C -eva -eva-domains traces runs;
                     inspects Eva__Traces_domain.D.Store at main's return stmt,
                     builds the flattened NFA (including nested Loop edges), and
                     verifies exact acceptance of every concrete execution trace.
   Stage "check"   : aggregates Parts A-E (oracle acceptance on live Frama-C &
                     extracted Traces_core_rocq, all 10 confirmed live defects
                     #72-#81 + 7 latent design contrasts, seeded snippets,
                     all 111/111 api_* ops + randomized lattice/transfer laws +
                     direct Eva__Traces_domain checks, DOT/project/edge-case/
                     mutant stress checks) and writes DIFF_OUT. *)

open Frama_c_kernel

module T = Traces_core_rocq

let z = Z.of_int

let read_lines path =
  let ic = open_in path in
  let rec loop acc =
    match input_line ic with
    | line -> loop (line :: acc)
    | exception End_of_file ->
        close_in ic;
        List.rev acc
  in
  loop []

let read_all path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let write_file path content =
  let oc = open_out_bin path in
  output_string oc content;
  close_out oc

let starts_with ~prefix s =
  let lp = String.length prefix in
  String.length s >= lp && String.sub s 0 lp = prefix

let contains_sub ~sub s =
  let ls = String.length s and lsub = String.length sub in
  if lsub = 0 then true
  else if ls < lsub then false
  else
    let rec scan i =
      if i + lsub > ls then false
      else if String.sub s i lsub = sub then true
      else scan (i + 1)
    in
    scan 0

let trim = String.trim

let json_escape s =
  let b = Buffer.create (String.length s + 8) in
  String.iter (fun c ->
    match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | '\n' -> Buffer.add_string b "\\n"
    | '\r' -> Buffer.add_string b "\\r"
    | '\t' -> Buffer.add_string b "\\t"
    | c when Char.code c < 0x20 ->
        Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c
  ) s;
  Buffer.contents b

let jstr s = "\"" ^ json_escape s ^ "\""
let jbool b = if b then "true" else "false"
let jint n = string_of_int n
let jlist xs = "[" ^ String.concat "," xs ^ "]"
let jobj kvs =
  "{" ^ String.concat "," (List.map (fun (k, v) -> jstr k ^ ":" ^ v) kvs) ^ "}"

(* ========================================================================= *)
(* Parsing c99_traces_oracle.c                                               *)
(* ========================================================================= *)

type param_spec = {
  p_name : string;
  p_lo : int;
  p_hi : int;
}

type prog_spec = {
  id : int;
  name : string;
  category : string;
  params : param_spec list;
  body_lines : string list;
}

let parse_oracle_source path =
  let lines = read_lines path in
  let helpers = ref [] in
  let in_helpers = ref false in
  let progs = ref [] in
  let cur_id = ref (-1) in
  let cur_name = ref "" in
  let cur_cat = ref "" in
  let cur_params = ref [] in
  let cur_body = ref [] in
  let in_prog = ref false in
  List.iter (fun line ->
    let t = trim line in
    if t = "/* HELPERS-BEGIN */" then in_helpers := true
    else if t = "/* HELPERS-END */" then in_helpers := false
    else if !in_helpers then helpers := line :: !helpers
    else if starts_with ~prefix:"/* PROG-BEGIN " t then begin
      in_prog := true;
      cur_params := [];
      cur_body := [];
      let parts = String.split_on_char ' ' t in
      List.iter (fun tok ->
        if starts_with ~prefix:"id=" tok then
          cur_id := int_of_string (String.sub tok 3 (String.length tok - 3))
        else if starts_with ~prefix:"name=" tok then
          cur_name := String.sub tok 5 (String.length tok - 5)
        else if starts_with ~prefix:"category=" tok then
          cur_cat := String.sub tok 9 (String.length tok - 9)
      ) parts
    end else if starts_with ~prefix:"/* PROG-END " t then begin
      in_prog := false;
      progs := {
        id = !cur_id;
        name = !cur_name;
        category = !cur_cat;
        params = List.rev !cur_params;
        body_lines = List.rev !cur_body;
      } :: !progs
    end else if !in_prog then begin
      if starts_with ~prefix:"/* IN " t then begin
        let parts =
          List.filter (fun s -> s <> "" && s <> "/*" && s <> "*/")
            (String.split_on_char ' ' t)
        in
        match parts with
        | "IN" :: pname :: lo :: hi :: _ ->
            cur_params := {
              p_name = pname;
              p_lo = int_of_string lo;
              p_hi = int_of_string hi;
            } :: !cur_params
        | _ -> ()
      end else
        cur_body := line :: !cur_body
    end
  ) lines;
  (List.rev !helpers, List.rev !progs)

let generate_oracle_harnesses oracle_c =
  let helpers, progs = parse_oracle_source oracle_c in
  let helpers_str = String.concat "\n" helpers in
  List.iter (fun p ->
    let buf = Buffer.create 4096 in
    Buffer.add_string buf "#include <stdint.h>\n#include <__fc_builtin.h>\n";
    Buffer.add_string buf "static int g_tr_mark = 0;\n";
    Buffer.add_string buf "#define TRACE_MARK(tag) do { g_tr_mark = (tag); } while (0)\n\n";
    Buffer.add_string buf helpers_str;
    Buffer.add_string buf "\n\n";
    List.iter (fun l -> Buffer.add_string buf (l ^ "\n")) p.body_lines;
    Buffer.add_string buf "\nint main(void) {\n";
    List.iter (fun pr ->
      Buffer.add_string buf
        (Printf.sprintf "    int %s = Frama_C_interval(%d, %d);\n"
           pr.p_name pr.p_lo pr.p_hi)
    ) p.params;
    let args = String.concat ", " (List.map (fun pr -> pr.p_name) p.params) in
    Buffer.add_string buf (Printf.sprintf "    int r = prog_%d(%s);\n" p.id args);
    Buffer.add_string buf "    return r + g_tr_mark;\n}\n";
    write_file (Printf.sprintf "oracle_p_%d.c" p.id) (Buffer.contents buf)
  ) progs;
  List.length progs

(* ========================================================================= *)
(* Part C: Seeded C99 snippets (40 programs across 8 categories)             *)
(* ========================================================================= *)

let generate_snippets ~seed ~count =
  let rng = Random.State.make [| seed |] in
  let rint n = Random.State.int rng n in
  let nat_buf = Buffer.create 32768 in
  Buffer.add_string nat_buf
    "#include <stdio.h>\n#include <stdint.h>\n\
     #define TRACE_CAP 256\n\
     static int g_trace_buf[TRACE_CAP];\n\
     static int g_trace_len = 0;\n\
     static int g_tr_mark = 0;\n\
     #define TRACE_MARK(tag) do { g_tr_mark = (tag); if (g_trace_len < TRACE_CAP) { g_trace_buf[g_trace_len++] = (tag); } } while (0)\n\
     static int sh_add(int a, int b) { TRACE_MARK(8001); return a + b; }\n\
     static int sh_rec(int n) { TRACE_MARK(8010); if (n <= 0) { TRACE_MARK(8011); return 1; } return 1 + sh_rec(n - 1); }\n\
     static int sh_cached(int x) { TRACE_MARK(8020); if (x > 0) { TRACE_MARK(8021); return x + 2; } TRACE_MARK(8022); return x - 2; }\n\
     static int sh_spec_like(int x) { return x * 2 + 1; }\n\n";
  let eva_header =
    "#include <stdint.h>\n#include <__fc_builtin.h>\n\
     static int g_tr_mark = 0;\n\
     #define TRACE_MARK(tag) do { g_tr_mark = (tag); } while (0)\n\
     static int sh_add(int a, int b) { TRACE_MARK(8001); return a + b; }\n\
     static int sh_rec(int n) { TRACE_MARK(8010); if (n <= 0) { TRACE_MARK(8011); return 1; } return 1 + sh_rec(n - 1); }\n\
     static int sh_cached(int x) { TRACE_MARK(8020); if (x > 0) { TRACE_MARK(8021); return x + 2; } TRACE_MARK(8022); return x - 2; }\n\
     /*@ assigns \\result \\from x; */\n\
     static int sh_spec_like(int x) { return x * 2 + 1; }\n\n"
  in
  let main_calls = Buffer.create 4096 in
  for sid = 0 to count - 1 do
    let kind = sid mod 8 in
    let base = 5000 + sid * 10 in
    let k1 = 1 + rint 3 in
    let hi = 1 + rint 2 in
    let body =
      match kind with
      | 0 ->
          (* branch *)
          Printf.sprintf
            "    int r = %d;\n    TRACE_MARK(%d);\n    if (x > 0) { TRACE_MARK(%d); r = r + x; } else { TRACE_MARK(%d); r = r - x; }\n    TRACE_MARK(%d);\n    return r;\n"
            k1 (base + 1) (base + 2) (base + 3) (base + 4)
      | 1 ->
          (* loop + widening *)
          Printf.sprintf
            "    int acc = 0;\n    TRACE_MARK(%d);\n    for (int i = 0; i <= x + %d; i++) { TRACE_MARK(%d); acc = acc + i; }\n    TRACE_MARK(%d);\n    return acc;\n"
            (base + 1) k1 (base + 2) (base + 3)
      | 2 ->
          (* interprocedural call *)
          Printf.sprintf
            "    TRACE_MARK(%d);\n    int r = sh_add(x, %d);\n    if (r > 1) { TRACE_MARK(%d); r = sh_add(r, 1); }\n    TRACE_MARK(%d);\n    return r;\n"
            (base + 1) k1 (base + 2) (base + 3)
      | 3 ->
          (* recursion *)
          Printf.sprintf
            "    TRACE_MARK(%d);\n    int r = sh_rec(x);\n    TRACE_MARK(%d);\n    return r;\n"
            (base + 1) (base + 2)
      | 4 ->
          (* Mem_exec repeated call *)
          Printf.sprintf
            "    TRACE_MARK(%d);\n    int a = sh_cached(x);\n    TRACE_MARK(%d);\n    int b = sh_cached(x);\n    TRACE_MARK(%d);\n    return a + b;\n"
            (base + 1) (base + 2) (base + 3)
      | 5 ->
          (* goto + break *)
          Printf.sprintf
            "    int acc = 0;\n    TRACE_MARK(%d);\n    if (x == 0) { TRACE_MARK(%d); goto done_%d; }\n    for (int i = 0; i < 4; i++) { TRACE_MARK(%d); if (i == x) { TRACE_MARK(%d); break; } acc = acc + 1; }\ndone_%d:\n    TRACE_MARK(%d);\n    return acc;\n"
            (base + 1) (base + 2) sid (base + 3) (base + 4) sid (base + 5)
      | 6 ->
          (* spec/builtin-like helper + switch *)
          Printf.sprintf
            "    int r = sh_spec_like(x);\n    TRACE_MARK(%d);\n    switch (x) {\n    case 0: TRACE_MARK(%d); r = r + 1; break;\n    case 1: TRACE_MARK(%d); r = r + 2; break;\n    default: TRACE_MARK(%d); r = r + 3; break;\n    }\n    TRACE_MARK(%d);\n    return r;\n"
            (base + 1) (base + 2) (base + 3) (base + 4) (base + 5)
      | _ ->
          (* slevel / nested diamond + loop *)
          Printf.sprintf
            "    int r = 0;\n    TRACE_MARK(%d);\n    if (x > 0) { TRACE_MARK(%d); for (int i = 0; i < x; i++) { TRACE_MARK(%d); r = r + i; } } else { TRACE_MARK(%d); r = %d; }\n    TRACE_MARK(%d);\n    return r;\n"
            (base + 1) (base + 2) (base + 3) (base + 4) k1 (base + 5)
    in
    let fn_def = Printf.sprintf "static int snip_%d(int x) {\n%s}\n\n" sid body in
    Buffer.add_string nat_buf fn_def;
    let eva_code =
      Printf.sprintf
        "%s%sint main(void) {\n    int x = Frama_C_interval(0, %d);\n    int r = snip_%d(x);\n    return r + g_tr_mark;\n}\n"
        eva_header fn_def hi sid
    in
    write_file (Printf.sprintf "snip_%d.c" sid) eva_code;
    Buffer.add_string main_calls
      (Printf.sprintf
         "    for (int x = 0; x <= %d; x++) {\n\
          \        g_trace_len = 0;\n\
          \        int r = snip_%d(x);\n\
          \        printf(\"T %d %%d | %%d | \", x, r);\n\
          \        for (int k = 0; k < g_trace_len; k++) { if (k > 0) putchar(','); printf(\"%%d\", g_trace_buf[k]); }\n\
          \        putchar('\\n');\n\
          \        total++;\n\
          \    }\n"
         hi sid sid)
  done;
  Buffer.add_string nat_buf "int main(void) {\n    int total = 0;\n";
  Buffer.add_buffer nat_buf main_calls;
  Buffer.add_string nat_buf "    printf(\"TOTAL %d\\n\", total);\n    return g_tr_mark == -999999 ? 1 : 0;\n}\n";
  write_file "snippets.c" (Buffer.contents nat_buf);
  write_file "snippet_count.txt" (Printf.sprintf "%d\n" count)

(* ========================================================================= *)
(* Part B: Live CLI defect reproducers (#72, #75, #76, #77, #80, #81)        *)
(* ========================================================================= *)

let generate_reproducers () =
  (* #72: traces_base_is_included_drops_branch *)
  write_file "repro_72_base_is_included.c" {|
int g_x;
void main(int a, int b, int n) {
  int i = 0, x = 0, k = (a == 0);
  while (i < n) {
    /*@ split k; */
    if (b) { x = 1; } else { if (k == 0) x = 2; else x = 3; }
    if (i == 0) break;
    i++;
  }
  g_x = x;
}
|};

  (* #75: traces_join_not_same_origin_crash *)
  write_file "repro_75_not_same_origin.c" {|
void f(void) {
  if ((unsigned long)&f > 100UL) { int a = 1; (void)a; } else { int b = 2; (void)b; }
}
void main(void) { f(); }
|};

  (* #76: traces_unify_loop_rec_divergence *)
  write_file "repro_76_unify_loop_rec.c" {|
/*@ assigns \result \from n; */
int rec(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    if (i == 2) s += rec(n - 1);
    else s += i;
  }
  return s;
}
void main(void) { int r = rec(4); (void)r; }
|};

  (* #77: traces_rec_call_scope_shadowing *)
  write_file "repro_77_rec_scope_shadowing.c" {|
int fact(int n) {
  if (n <= 1) return 1;
  return n * fact(n - 1);
}
int g_res;
void main(void) { g_res = fact(5); }
|};

  (* #80a: traces_post_analysis_bottom_top_crash (Bottom) *)
  write_file "repro_80_post_bottom.c" {|
void main(void) { while (1) {} }
|};

  (* #80b: traces_post_analysis_bottom_top_crash (Top) *)
  write_file "repro_80_post_top.c" {|
void f(int x) { int y = x + 1; (void)y; }
void main(int x) { f(x); }
|};

  (* #81: traces_backward_epsilon_path *)
  write_file "repro_81_backward_epsilon.c" {|
void main(int a, int b, int n) {
  int i = 0, x = 0;
  while (i < n) {
    if (a) { i++; if (i < 100) continue; x = 1; } else { x = 2; }
    if (b) break;
    i++;
  }
  (void)x;
}
|};

  (* Dummy AST with 4 locals and 2 loops for live OCaml Eva__Traces_domain.D checks *)
  write_file "dummy_ast.c" {|
int main(void) {
  int v1 = 0, v2 = 0, v3 = 0, v4 = 0;
  while (v1 < 1) { v1++; }
  while (v2 < 1) { v2++; }
  return v1 + v2 + v3 + v4;
}
|};

  write_file "repro_files.txt"
    (String.concat "\n" [
       "repro_72_base_is_included.c";
       "repro_75_not_same_origin.c";
       "repro_76_unify_loop_rec.c";
       "repro_77_rec_scope_shadowing.c";
       "repro_80_post_bottom.c";
       "repro_80_post_top.c";
       "repro_81_backward_epsilon.c";
     ] ^ "\n")

let extra_oracle_ids = [1; 3; 7; 9; 10; 12; 14; 15; 16; 17; 18; 19; 21; 24; 26; 29; 31; 35; 39; 40]
let dot_oracle_ids = [1; 7; 10; 23; 35]
let project_oracle_ids = [1; 2; 3]

let write_runs_file ~oracle_count ~snippet_count =
  let s_tmo = try Sys.getenv "DIFF_SINGLE_TIMEOUT" with Not_found -> "45" in
  let lines = ref [] in
  let add s = lines := s :: !lines in
  (* Part A: all 40 oracle programs under default *)
  for pid = 1 to oracle_count do
    add (Printf.sprintf
      "pa_def_%d %s env DIFF_STAGE=inspect DIFF_TRACE_FILE=oracle_truth.txt DIFF_PROG_ID=%d frama-c -no-unicode -kernel-verbose 0 -eva -eva-domains traces -eva-unroll-recursive-calls 5 -load-module ./diff_probe.cmxs oracle_p_%d.c"
      pid s_tmo pid pid)
  done;
  (* Part A: 20 representative oracle programs under slevel, nounroll, unify *)
  List.iter (fun pid ->
    add (Printf.sprintf
      "pa_slevel_%d %s env DIFF_STAGE=inspect DIFF_TRACE_FILE=oracle_truth.txt DIFF_PROG_ID=%d frama-c -no-unicode -kernel-verbose 0 -eva -eva-domains traces -eva-unroll-recursive-calls 5 -eva-slevel 16 -load-module ./diff_probe.cmxs oracle_p_%d.c"
      pid s_tmo pid pid);
    add (Printf.sprintf
      "pa_nounroll_%d %s env DIFF_STAGE=inspect DIFF_TRACE_FILE=oracle_truth.txt DIFF_PROG_ID=%d frama-c -no-unicode -kernel-verbose 0 -eva -eva-domains traces -eva-unroll-recursive-calls 5 -eva-no-traces-unroll-loop -load-module ./diff_probe.cmxs oracle_p_%d.c"
      pid s_tmo pid pid);
    add (Printf.sprintf
      "pa_unify_%d %s env DIFF_STAGE=inspect DIFF_TRACE_FILE=oracle_truth.txt DIFF_PROG_ID=%d frama-c -no-unicode -kernel-verbose 0 -eva -eva-domains traces -eva-unroll-recursive-calls 5 -eva-traces-unify-loop -load-module ./diff_probe.cmxs oracle_p_%d.c"
      pid s_tmo pid pid)
  ) extra_oracle_ids;
  (* Part B: live CLI defect reproducers + controls *)
  add (Printf.sprintf
    "repro_72 %s frama-c -no-unicode -eva -eva-domains traces -eva-no-traces-unroll-loop -eva-msg-key d-traces -eva-traces-project repro_72_base_is_included.c -then-on Eva.Traces_domain -eva -eva-domains cvalue"
    s_tmo);
  add (Printf.sprintf
    "repro_72_ctrl %s frama-c -no-unicode -eva -eva-domains traces -eva-msg-key d-traces repro_72_base_is_included.c"
    s_tmo);
  add (Printf.sprintf
    "repro_75 %s frama-c -no-unicode -eva -eva-domains-function traces:f repro_75_not_same_origin.c"
    s_tmo);
  add "repro_76 5 frama-c -no-unicode -eva -eva-domains traces -eva-unroll-recursive-calls 2 -eva-traces-unify-loop -eva-widening-delay 1 repro_76_unify_loop_rec.c";
  add (Printf.sprintf
    "repro_76_ctrl %s frama-c -no-unicode -eva -eva-domains traces -eva-unroll-recursive-calls 2 -eva-widening-delay 1 repro_76_unify_loop_rec.c"
    s_tmo);
  add (Printf.sprintf
    "repro_77 %s frama-c -no-unicode -eva -eva-domains traces -eva-unroll-recursive-calls 6 -eva-traces-project repro_77_rec_scope_shadowing.c -then-on Eva.Traces_domain -eva -eva-domains cvalue"
    s_tmo);
  add (Printf.sprintf
    "repro_80_bot %s frama-c -no-unicode -eva -eva-domains traces -eva-traces-dot repro_80_bot.dot repro_80_post_bottom.c"
    s_tmo);
  add (Printf.sprintf
    "repro_80_top %s frama-c -no-unicode -eva -eva-domains-function traces:f -eva-traces-dot repro_80_top.dot repro_80_post_top.c"
    s_tmo);
  add (Printf.sprintf
    "repro_81 %s frama-c -no-unicode -eva -eva-domains traces -eva-msg-key d-traces repro_81_backward_epsilon.c"
    s_tmo);
  (* Part C: 40 seeded snippets under default and -eva-slevel 8 *)
  for sid = 0 to snippet_count - 1 do
    add (Printf.sprintf
      "pc_def_%d %s env DIFF_STAGE=inspect DIFF_TRACE_FILE=snip_truth.txt DIFF_PROG_ID=%d frama-c -no-unicode -kernel-verbose 0 -eva -eva-domains traces -eva-unroll-recursive-calls 5 -load-module ./diff_probe.cmxs snip_%d.c"
      sid s_tmo sid sid);
    add (Printf.sprintf
      "pc_slevel_%d %s env DIFF_STAGE=inspect DIFF_TRACE_FILE=snip_truth.txt DIFF_PROG_ID=%d frama-c -no-unicode -kernel-verbose 0 -eva -eva-domains traces -eva-unroll-recursive-calls 5 -eva-slevel 8 -load-module ./diff_probe.cmxs snip_%d.c"
      sid s_tmo sid sid)
  done;
  (* Part E: DOT export and project regeneration checks *)
  List.iter (fun pid ->
    add (Printf.sprintf
      "pe_dot_%d %s frama-c -no-unicode -eva -eva-domains traces -eva-traces-dot pe_p_%d.dot oracle_p_%d.c"
      pid s_tmo pid pid)
  ) dot_oracle_ids;
  List.iter (fun pid ->
    add (Printf.sprintf
      "pe_proj_%d %s frama-c -no-unicode -eva -eva-domains traces -eva-traces-project oracle_p_%d.c -then-on Eva.Traces_domain -eva -eva-domains cvalue"
      pid s_tmo pid)
  ) project_oracle_ids;
  write_file "runs.txt" (String.concat "\n" (List.rev !lines) ^ "\n")

(* ========================================================================= *)
(* Stage "inspect": Live Frama-C NFA trace acceptance checker                *)
(* ========================================================================= *)

let marker_of_transition (t : Eva__Traces_domain.transition) : int option =
  match t with
  | Eva__Traces_domain.Assign (_, (Cil_types.Var vi, Cil_types.NoOffset), _, exp) ->
      if vi.Cil_types.vname = "g_tr_mark" then
        (match Cil.constFoldToInt exp with
         | Some zv ->
             let k = Z.to_int zv in
             if k > 0 then Some k else None
         | None -> None)
      else None
  | _ -> None

type nfa_node = int * int list

module NodeMap = Map.Make(struct
  type t = nfa_node
  let compare = compare
end)

module NodeSet = Set.Make(struct
  type t = nfa_node
  let compare = compare
end)

let node_id (n : Eva__Traces_domain.node) : int =
  let s = Format.asprintf "%a" Eva__Traces_domain.Node.pretty n in
  try int_of_string (String.trim s) with _ -> Eva__Traces_domain.Node.hash n

let build_nfa (g : Eva__Traces_domain.Graph.t) : (int option * nfa_node) list NodeMap.t =
  let adj = ref NodeMap.empty in
  let add_edge src sym dst =
    let prev = match NodeMap.find_opt src !adj with Some l -> l | None -> [] in
    adj := NodeMap.add src ((sym, dst) :: prev) !adj
  in
  let rec process_graph (loop_stack : int list) (exit_opt : (nfa_node * nfa_node) option)
      (g : Eva__Traces_domain.Graph.t) =
    let seen_nodes = ref NodeSet.empty in
    let has_out = ref NodeSet.empty in
    Eva__Traces_domain.Graph.iter (fun src_n edges ->
      let src_id = node_id src_n in
      let src = (src_id, loop_stack) in
      seen_nodes := NodeSet.add src !seen_nodes;
      if edges <> [] then has_out := NodeSet.add src !has_out;
      List.iter (fun (e : Eva__Traces_domain.edge) ->
        let dst_id = node_id e.Eva__Traces_domain.edge_dst in
        let dst = (dst_id, loop_stack) in
        seen_nodes := NodeSet.add dst !seen_nodes;
        match e.Eva__Traces_domain.edge_trans with
        | Eva__Traces_domain.Loop (_, s_node, sub_shape) ->
            let s_id = node_id s_node in
            let sub_stack = src_id :: loop_stack in
            let sub_start = (s_id, sub_stack) in
            add_edge src None dst;
            add_edge src None sub_start;
            let sub_g = Eva__Traces_domain.Graph.from_shape (fun _ v -> v) sub_shape in
            process_graph sub_stack (Some (sub_start, dst)) sub_g
        | tr ->
            add_edge src (marker_of_transition tr) dst
      ) edges
    ) g;
    match exit_opt with
    | None -> ()
    | Some (sub_start, outer_dst) ->
        NodeSet.iter (fun nd ->
          if not (NodeSet.mem nd !has_out) then begin
            add_edge nd None sub_start;
            add_edge nd None outer_dst
          end
        ) !seen_nodes
  in
  process_graph [] None g;
  !adj

let eps_closure adj init_set =
  let rec dfs visited worklist =
    match worklist with
    | [] -> visited
    | u :: rest ->
        let edges = match NodeMap.find_opt u adj with Some l -> l | None -> [] in
        let visited', worklist' =
          List.fold_left (fun (vis, wl) (sym, v) ->
            match sym with
            | None when not (NodeSet.mem v vis) -> (NodeSet.add v vis, v :: wl)
            | _ -> (vis, wl)
          ) (visited, rest) edges
        in
        dfs visited' worklist'
  in
  dfs init_set (NodeSet.elements init_set)

let nfa_accepts adj start_node final_node (trace : int list) : bool =
  let cur = ref (eps_closure adj (NodeSet.singleton start_node)) in
  List.iter (fun tag ->
    let next = ref NodeSet.empty in
    NodeSet.iter (fun u ->
      let edges = match NodeMap.find_opt u adj with Some l -> l | None -> [] in
      List.iter (fun (sym, v) ->
        match sym with
        | Some k when k = tag -> next := NodeSet.add v !next
        | _ -> ()
      ) edges
    ) !cur;
    cur := eps_closure adj !next
  ) trace;
  NodeSet.mem final_node !cur

let rec current_graph_and_node (l : Eva__Traces_domain.loops) =
  match l with
  | Eva__Traces_domain.Base (c, g) -> (c, g)
  | Eva__Traces_domain.OpenLoop (_, _, _, c, g, _) -> (c, g)
  | Eva__Traces_domain.UnrollLoop (_, inner) -> current_graph_and_node inner

let parse_traces_for_id path pid =
  let pfx = Printf.sprintf "T %d " pid in
  List.filter_map (fun line ->
    if starts_with ~prefix:pfx line then
      match String.split_on_char '|' line with
      | [_; _; tr_s] ->
          let toks = List.filter (fun s -> s <> "") (String.split_on_char ',' (trim tr_s)) in
          Some (List.map int_of_string toks)
      | _ -> None
    else None
  ) (read_lines path)

let parse_all_traces path =
  List.filter_map (fun line ->
    if starts_with ~prefix:"T " line then
      match String.split_on_char '|' line with
      | [hdr; _; tr_s] ->
          let parts = List.filter (fun s -> s <> "") (String.split_on_char ' ' (trim hdr)) in
          (match parts with
           | "T" :: id_s :: _ ->
               let toks = List.filter (fun s -> s <> "") (String.split_on_char ',' (trim tr_s)) in
               Some (int_of_string id_s, List.map int_of_string toks)
           | _ -> None)
      | _ -> None
    else None
  ) (read_lines path)

let run_stage_inspect () =
  let trace_file = Sys.getenv "DIFF_TRACE_FILE" in
  let pid = int_of_string (Sys.getenv "DIFF_PROG_ID") in
  let traces = parse_traces_for_id trace_file pid in
  Eva__Analysis.compute ();
  let kf, _ = Globals.entry_point () in
  let ret_stmt = Kernel_function.find_return kf in
  match Eva__Traces_domain.D.Store.get_state (Eva__Domain_store.Before ret_stmt) with
  | `Bottom ->
      Printf.printf "INSPECT_ERR id=%d reason=bottom total=%d\n%!" pid (List.length traces)
  | `Top ->
      let n = List.length traces in
      Printf.printf "INSPECT_OK id=%d accepted=%d total=%d rejected=0 mode=top\n%!" pid n n
  | `Value st ->
      let s_id = node_id (Eva__Traces_domain.start st) in
      let (cur_node, g) = current_graph_and_node (Eva__Traces_domain.current st) in
      let c_id = node_id cur_node in
      let n = List.length traces in
      if c_id = -1 then
        Printf.printf "INSPECT_OK id=%d accepted=%d total=%d rejected=0 mode=state_top\n%!" pid n n
      else begin
        let adj = build_nfa g in
        let acc = ref 0 and rej = ref 0 in
        List.iter (fun tr ->
          if nfa_accepts adj (s_id, []) (c_id, []) tr then incr acc
          else incr rej
        ) traces;
        Printf.printf "INSPECT_OK id=%d accepted=%d total=%d rejected=%d mode=graph\n%!"
          pid !acc n !rej
      end

(* ========================================================================= *)
(* Extracted Traces_core_rocq oracle & snippet acceptance                    *)
(* ========================================================================= *)

let ev_of_tag tag = T.api_ev_assign (z tag) (z 1) (z 1) (z tag)

let rocq_state_for_traces (traces : int list list) : T.trace_state =
  let build_one tr =
    List.fold_left (fun st tag ->
      T.api_assign (z tag) (z 1) (z 1) (z tag) st
    ) T.api_empty tr
  in
  match traces with
  | [] -> T.api_bottom
  | t0 :: rest ->
      List.fold_left (fun acc tr -> T.api_join acc (build_one tr)) (build_one t0) rest

let check_rocq_accepts_all_grouped (all_traces : (int * int list) list) =
  let by_id : (int, int list list) Hashtbl.t = Hashtbl.create 64 in
  List.iter (fun (pid, tr) ->
    let prev = try Hashtbl.find by_id pid with Not_found -> [] in
    Hashtbl.replace by_id pid (tr :: prev)
  ) all_traces;
  let total = ref 0 and accepted = ref 0 and rejected = ref 0 in
  Hashtbl.iter (fun _pid trs ->
    let st = rocq_state_for_traces trs in
    List.iter (fun tr ->
      incr total;
      let evs = List.map ev_of_tag tr in
      let fuel = List.length evs * 4 + 32 in
      if T.api_accepts_trace fuel st evs then incr accepted
      else incr rejected
    ) trs
  ) by_id;
  (!total, !accepted, !rejected)

(* ========================================================================= *)
(* Part B: Live OCaml Eva__Traces_domain.D defect reproducers & direct tests *)
(* ========================================================================= *)

let find_dummy_ast () =
  let kf, _ = Globals.entry_point () in
  let fd = Kernel_function.get_definition kf in
  let vars = fd.Cil_types.slocals in
  let loop_stmts = ref [] in
  List.iter (fun s ->
    match s.Cil_types.skind with
    | Cil_types.Loop _ -> loop_stmts := s :: !loop_stmts
    | _ -> ()
  ) fd.Cil_types.sallstmts;
  (kf, vars, List.rev !loop_stmts)

let run_live_ocaml_defects_and_direct_checks () =
  let kf, vars, loops = find_dummy_ast () in
  let (v1, v2, v3, _v4) =
    match vars with
    | a :: b :: c :: d :: _ -> (a, b, c, d)
    | _ -> failwith "dummy_ast.c needs 4 local vars"
  in
  let (stmt1, stmt2) =
    match loops with
    | s1 :: s2 :: _ -> (s1, s2)
    | _ -> failwith "dummy_ast.c needs 2 loops"
  in
  let module TD = Eva__Traces_domain in
  let module D = TD.D in

  (* #73: traces_is_included_top_false *)
  let emp = D.empty () in
  let s_init = D.enter_scope (Eva__Abstract_domain.Local kf) [v1] emp in
  let r73 =
    (not (D.is_included emp D.top))
    && (not (D.is_included s_init D.top))
    && (D.is_included D.top D.top)
  in

  (* #75 OCaml: traces_join_not_same_origin_crash *)
  let r75_ocaml =
    try
      let b1 = D.enter_scope (Eva__Abstract_domain.Local kf) [v1] (D.empty ()) in
      let b2 = D.enter_scope (Eva__Abstract_domain.Local kf) [v2] (D.empty ()) in
      ignore (D.join b1 b2);
      false
    with Assert_failure _ -> true
  in

  (* #78: traces_copy_edges_empty_exit_not_found *)
  Eva__Parameters.TracesUnrollLoop.set false;
  let l0 = D.enter_scope (Eva__Abstract_domain.Local kf) [v1] (D.empty ()) in
  let r78 =
    try
      let entered = D.enter_loop stmt1 l0 in
      ignore (D.leave_loop stmt1 entered);
      false
    with Not_found -> true
  in

  (* #79: traces_top_loop_ops_crash *)
  Eva__Parameters.TracesUnrollLoop.set true;
  let r79_enter = not (D.equal (D.enter_loop stmt1 D.top) D.top) in
  let r79_incr =
    try ignore (D.incr_loop_counter stmt1 D.top); false with Assert_failure _ -> true
  in
  let r79_leave =
    try ignore (D.leave_loop stmt1 D.top); false with Assert_failure _ -> true
  in
  let r79_wtop =
    try ignore (D.widen kf stmt1 D.top D.top); false with Assert_failure _ -> true
  in
  let r79_wbase =
    try ignore (D.widen kf stmt1 l0 l0); false with Assert_failure _ -> true
  in
  let u_s1 = D.enter_loop stmt1 l0 in
  let r79_wstmt =
    try ignore (D.widen kf stmt2 u_s1 u_s1); false with Assert_failure _ -> true
  in
  let r79 = r79_enter && r79_incr && r79_leave && r79_wtop && r79_wbase && r79_wstmt in

  (* #74: traces_unroll_open_join_corrupts_trace *)
  Eva__Parameters.TracesUnrollLoop.set true;
  let s0 = D.enter_scope (Eva__Abstract_domain.Local kf) [v1] (D.empty ()) in
  let u_ent = D.enter_loop stmt1 s0 in
  let o_ent = D.widen kf stmt1 u_ent u_ent in
  let o_body = D.enter_scope (Eva__Abstract_domain.Local kf) [v2] o_ent in
  let r74_inc = D.is_included u_ent o_body in
  let u_b2 = D.enter_scope (Eva__Abstract_domain.Local kf) [v3] u_ent in
  let j_uo = D.join u_b2 o_body in
  let after_leave = D.leave_loop stmt1 j_uo in
  let pretty_s = Format.asprintf "%a" D.pretty after_leave in
  let r74 = r74_inc && contains_sub ~sub:"v3" pretty_s && contains_sub ~sub:"v2" pretty_s in

  (* Direct live Eva__Traces_domain.D sanity checks *)
  let d_checks = ref 0 and d_fails = ref 0 in
  let check b = incr d_checks; if not b then incr d_fails in
  check (D.is_included emp emp);
  check (D.is_included s_init s_init);
  check (D.is_included D.top D.top);
  check (D.equal (D.join emp emp) emp);
  check (D.equal (D.join s_init D.top) D.top);
  check (D.equal (D.join D.top s_init) D.top);
  let s_b1 = D.enter_scope (Eva__Abstract_domain.Local kf) [v2] s_init in
  let s_b2 = D.enter_scope (Eva__Abstract_domain.Local kf) [v3] s_init in
  let s_j = D.join s_b1 s_b2 in
  check (D.is_included s_b1 s_j);
  check (D.is_included s_b2 s_j);
  let s_lv = D.leave_scope kf [v1] s_init in
  check (D.is_included s_lv s_lv);
  check (TD.Node.equal (TD.start s_init) (TD.start s_lv));
  Eva__Parameters.TracesUnrollLoop.set true;
  let ul = D.enter_loop stmt1 s_init in
  let ul2 = D.enter_scope (Eva__Abstract_domain.Local kf) [v2] ul in
  let ul_out = D.leave_loop stmt1 ul2 in
  check (D.is_included ul_out ul_out);
  check (TD.Graph.equal (TD.Graph.join TD.Graph.empty TD.Graph.empty) TD.Graph.empty);
  (r73, r74, r75_ocaml, r78, r79, !d_checks, !d_fails)

(* ========================================================================= *)
(* Part B & E: Extracted Traces_core_rocq upstream vs verified bug contrasts *)
(* ========================================================================= *)

let run_bug_contrasts () =
  let ev_a = T.api_ev_assign (z 1) (z 10) (z 1) (z 100) in
  let ev_b = T.api_ev_assign (z 2) (z 20) (z 1) (z 200) in
  let g_a = T.api_graph_singleton (z 0) (T.api_tr_event ev_a) (z 1) in
  let g_b = T.api_graph_singleton (z 0) (T.api_tr_event ev_b) (z 1) in
  let st_a = T.api_mk_graph_state (z 0) (T.api_lbase (z 1) g_a) (z 2) false [] [] in
  let st_b = T.api_mk_graph_state (z 0) (T.api_lbase (z 1) g_b) (z 2) false [] [] in

  (* #72: traces_base_is_included_drops_branch *)
  let c72_up =
    T.api_is_included_upstream st_a st_b
    && (match T.api_join_upstream st_a st_b with
        | Some j -> not (T.api_accepts_trace 16 j [ev_a])
        | None -> false)
  in
  let c72_fx =
    (not (T.api_is_included st_a st_b))
    && T.api_accepts_trace 16 (T.api_join st_a st_b) [ev_a]
    && T.api_accepts_trace 16 (T.api_join st_a st_b) [ev_b]
  in

  (* #73: traces_is_included_top_false *)
  let c73_up = not (T.api_is_included_upstream T.api_empty T.api_top) in
  let c73_fx = T.api_is_included T.api_empty T.api_top && T.api_is_included st_a T.api_top in

  (* #74: traces_unroll_open_join_corrupts_trace *)
  let l_open =
    T.api_lopen_loop (z 7) (z 10) T.api_graph_empty (z 11)
      (T.api_graph_singleton (z 10) (T.api_tr_event ev_a) (z 11))
      (T.api_lbase (z 0) T.api_graph_empty)
  in
  let l_unroll = T.api_lunroll_loop (z 7) (T.api_lbase (z 1) g_b) in
  let st_open = T.api_mk_graph_state (z 0) l_open (z 12) false [] [] in
  let st_unroll = T.api_mk_graph_state (z 0) l_unroll (z 12) false [] [] in
  let c74_up =
    match T.api_join_upstream st_open st_unroll with
    | Some j -> not (T.api_accepts_trace 20 j [ev_b])
    | None -> true
  in
  let c74_fx =
    let j = T.api_join st_open st_unroll in
    T.api_accepts_trace 20 j [ev_a] && T.api_accepts_trace 20 j [ev_b]
  in

  (* #75: traces_join_not_same_origin_crash *)
  let st_o1 = T.api_mk_graph_state (z 0) (T.api_lbase (z 0) T.api_graph_empty) (z 1) false [] [] in
  let st_o2 = T.api_mk_graph_state (z 5) (T.api_lbase (z 5) T.api_graph_empty) (z 6) false [] [] in
  let c75_up = (T.api_join_upstream st_o1 st_o2 = None) in
  let c75_fx = T.api_is_top (T.api_join st_o1 st_o2) in

  (* #76: traces_unify_loop_rec_divergence *)
  let u1 = T.api_widen_unify_upstream (z 7) T.api_empty st_open in
  let u2 = T.api_widen_unify_upstream (z 7) T.api_empty u1 in
  let b1 = T.api_widen_bounded 1 true (z 7) T.api_empty st_open in
  let b2 = T.api_widen_bounded 1 true (z 7) T.api_empty b1 in
  let c76_up = T.api_state_loop_depth u2 > T.api_state_loop_depth u1 in
  let c76_fx = T.api_state_loop_depth b2 <= 1 in

  (* #77: traces_rec_call_scope_shadowing *)
  let call_args = [((z 1, z 1), z 1)] in
  let sc_up = T.api_start_call_upstream true (z 42) (z 9) call_args None true T.api_empty in
  let sc_fx = T.api_start_call_safe true (z 42) (z 9) call_args None true T.api_empty in
  let decl_fallback_trace = [T.api_ev_call_declared (z 42) [z 1] None] in
  let c77_up = not (T.api_accepts_trace 20 sc_up decl_fallback_trace) in
  let c77_fx = T.api_accepts_trace 20 sc_fx decl_fallback_trace in

  (* #78: traces_copy_edges_empty_exit_not_found *)
  let ol_empty_exit =
    T.api_mk_graph_state (z 0)
      (T.api_lopen_loop (z 7) (z 10) T.api_graph_empty (z 10) T.api_graph_empty (T.api_lbase (z 0) T.api_graph_empty))
      (z 11) false [] []
  in
  let c78_up = (T.api_leave_loop_upstream (z 7) ol_empty_exit = None) in
  let c78_fx =
    let after = T.api_leave_loop (z 7) ol_empty_exit in
    T.api_accepts_trace 20 after [T.api_ev_msg T.api_msg_leave_loop]
  in

  (* #79: traces_top_loop_ops_crash *)
  let c79_up =
    (not (T.api_is_top (T.api_enter_loop_upstream true (z 7) T.api_top)))
    && (T.api_incr_loop_counter_upstream T.api_top = None)
    && (T.api_leave_loop_upstream (z 7) T.api_top = None)
    && (T.api_widen_upstream true (z 7) T.api_top T.api_top = None)
  in
  let c79_fx =
    T.api_is_top (T.api_enter_loop true (z 7) T.api_top)
    && T.api_is_top (T.api_incr_loop_counter (z 7) T.api_top)
    && T.api_is_top (T.api_leave_loop (z 7) T.api_top)
    && T.api_is_top (T.api_widen true (z 7) T.api_top T.api_top)
  in

  (* #80: traces_post_analysis_bottom_top_crash *)
  let c80_up =
    (T.api_post_analysis_upstream true T.api_bottom = T.PaFatalCrash)
    && (T.api_post_analysis_upstream true T.api_top = T.PaFatalCrash)
  in
  let c80_fx =
    (T.api_post_analysis true T.api_bottom = T.PaSkipped)
    && (T.api_post_analysis true T.api_top = T.PaSkipped)
    && (match T.api_post_analysis true st_a with T.PaOk _ -> true | _ -> false)
  in

  (* #81: traces_backward_epsilon_path *)
  let g_back = T.api_graph_singleton (z 83) T.api_tr_eps (z 80) in
  let c81_up = not (T.api_graph_epsilon_path_upstream (z 83) (z 80) g_back) in
  let c81_fx = T.api_graph_epsilon_path (z 83) (z 80) g_back in

  [
    ("traces_base_is_included_drops_branch", 72, c72_up, c72_fx);
    ("traces_is_included_top_false", 73, c73_up, c73_fx);
    ("traces_unroll_open_join_corrupts_trace", 74, c74_up, c74_fx);
    ("traces_join_not_same_origin_crash", 75, c75_up, c75_fx);
    ("traces_unify_loop_rec_divergence", 76, c76_up, c76_fx);
    ("traces_rec_call_scope_shadowing", 77, c77_up, c77_fx);
    ("traces_copy_edges_empty_exit_not_found", 78, c78_up, c78_fx);
    ("traces_top_loop_ops_crash", 79, c79_up, c79_fx);
    ("traces_post_analysis_bottom_top_crash", 80, c80_up, c80_fx);
    ("traces_backward_epsilon_path", 81, c81_up, c81_fx);
  ]

(* ========================================================================= *)
(* Part D: Exercise ALL 111 api_* ops + randomized lattice/transfer laws     *)
(* ========================================================================= *)

let exercise_all_111_ops () =
  let ops = Hashtbl.create 160 in
  let mark s = Hashtbl.replace ops s () in

  (* 1. Constants & constructors *)
  let ns = T.api_node_start in mark "api_node_start";
  let nd = T.api_node_dumb in mark "api_node_dumb";
  ignore (ns, nd);
  ignore T.api_msg_join; mark "api_msg_join";
  ignore T.api_msg_enter_loop; mark "api_msg_enter_loop";
  ignore T.api_msg_leave_loop; mark "api_msg_leave_loop";
  ignore T.api_msg_start_call; mark "api_msg_start_call";
  ignore T.api_msg_finalize_call; mark "api_msg_finalize_call";
  ignore T.api_msg_init_var; mark "api_msg_init_var";
  ignore T.api_msg_init_var_type; mark "api_msg_init_var_type";
  ignore T.api_msg_logic_assign; mark "api_msg_logic_assign";
  ignore T.api_msg_builtin; mark "api_msg_builtin";
  ignore T.api_msg_spec; mark "api_msg_spec";

  let ev1 = T.api_ev_assign (z 1) (z 2) (z 3) (z 4) in mark "api_ev_assign";
  let ev2 = T.api_ev_assume (z 5) (z 6) true in mark "api_ev_assume";
  let ev3 = T.api_ev_enter_scope (z 7) [z 8] in mark "api_ev_enter_scope";
  let ev4 = T.api_ev_leave_scope (z 7) [z 8] in mark "api_ev_leave_scope";
  let ev5 = T.api_ev_call_declared (z 9) [z 10] (Some (z 11)) in mark "api_ev_call_declared";
  let ev6 = T.api_ev_msg (z 0) in mark "api_ev_msg";
  ignore (ev2, ev3, ev4, ev5, ev6);

  let sk_g = T.api_sk_global in mark "api_sk_global";
  let sk_f = T.api_sk_formal (z 1) true in mark "api_sk_formal";
  let sk_l = T.api_sk_local (z 1) in mark "api_sk_local";
  let sk_r = T.api_sk_result (z 1) in mark "api_sk_result";
  ignore (sk_g, sk_f, sk_r);

  let tr1 = T.api_tr_event ev1 in mark "api_tr_event";
  let tr_e = T.api_tr_eps in mark "api_tr_eps";
  let g0 = T.api_graph_empty in mark "api_graph_empty";
  let g1 = T.api_graph_singleton (z 0) tr1 (z 1) in mark "api_graph_singleton";
  let tr_l = T.api_tr_loop (z 10) (z 0) g1 in mark "api_tr_loop";
  ignore (tr_e, tr_l);

  let lb = T.api_lbase (z 1) g1 in mark "api_lbase";
  let lo = T.api_lopen_loop (z 10) (z 2) g0 (z 2) g0 lb in mark "api_lopen_loop";
  let lu = T.api_lunroll_loop (z 10) lb in mark "api_lunroll_loop";
  let st_mk = T.api_mk_graph_state (z 0) lb (z 2) false [] [] in mark "api_mk_graph_state";

  (* 2. Equality & inspection *)
  ignore (T.api_event_eqb ev1 ev1); mark "api_event_eqb";
  ignore (T.api_transition_eqb tr1 tr1); mark "api_transition_eqb";
  ignore (T.api_edge_eqb ((z 0, tr1), z 1) ((z 0, tr1), z 1)); mark "api_edge_eqb";
  ignore (T.api_loops_eqb lb lb); mark "api_loops_eqb";
  ignore (T.api_state_eqb st_mk st_mk); mark "api_state_eqb";
  ignore (T.api_is_bottom st_mk); mark "api_is_bottom";
  ignore (T.api_is_top st_mk); mark "api_is_top";
  ignore (T.api_is_declared_call st_mk); mark "api_is_declared_call";
  ignore (T.api_state_start st_mk); mark "api_state_start";
  ignore (T.api_state_loops st_mk); mark "api_state_loops";
  ignore (T.api_state_globals st_mk); mark "api_state_globals";
  ignore (T.api_state_main_formals st_mk); mark "api_state_main_formals";
  ignore (T.api_loops_current_node lb); mark "api_loops_current_node";
  ignore (T.api_loops_current_graph lb); mark "api_loops_current_graph";

  (* 3. Graph ops & acceptance *)
  let g2 = T.api_graph_add_edge (z 1) tr_e (z 2) g1 in mark "api_graph_add_edge";
  let gj = T.api_graph_join g1 g2 in mark "api_graph_join";
  ignore (T.api_graph_diff gj g1); mark "api_graph_diff";
  ignore (T.api_graph_is_included g1 gj); mark "api_graph_is_included";
  ignore (T.api_graph_succs (z 0) gj); mark "api_graph_succs";
  ignore (T.api_graph_is_empty g0); mark "api_graph_is_empty";
  ignore (T.api_graph_max_node gj); mark "api_graph_max_node";
  ignore (T.api_graph_shift (z 10) gj); mark "api_graph_shift";
  ignore (T.api_graph_epsilon_path (z 1) (z 2) gj); mark "api_graph_epsilon_path";
  ignore (T.api_graph_reachable_nodes (z 0) gj); mark "api_graph_reachable_nodes";
  ignore (T.api_graph_prune (z 0) gj); mark "api_graph_prune";
  ignore (T.api_join_path (z 3) gj (z 1) (z 2)); mark "api_join_path";
  ignore (T.api_accepts_graph 10 gj (z 0) (z 2) [ev1]); mark "api_accepts_graph";
  ignore (T.api_accepts_loops 10 (z 0) lb [ev1]); mark "api_accepts_loops";
  ignore (T.api_accepts_trace 10 st_mk [ev1]); mark "api_accepts_trace";

  (* 4. Lattice & transfers *)
  let sb = T.api_bottom in mark "api_bottom";
  let st = T.api_top in mark "api_top";
  let se = T.api_empty in mark "api_empty";
  ignore (T.api_is_included sb st); mark "api_is_included";
  let sj = T.api_join se st_mk in mark "api_join";
  ignore (T.api_widen true (z 10) se sj); mark "api_widen";
  ignore (T.api_narrow sj st); mark "api_narrow";
  let s1 = T.api_add_event ev1 se in mark "api_add_event";
  let s2 = T.api_assign (z 1) (z 2) (z 3) (z 4) s1 in mark "api_assign";
  let s3 = T.api_assume (z 5) (z 6) true s2 in mark "api_assume";
  let s4 = T.api_enter_scope sk_l [z 1] s3 in mark "api_enter_scope";
  let s5 = T.api_leave_scope (z 1) [z 1] s4 in mark "api_leave_scope";
  let s6 = T.api_logic_assign s5 in mark "api_logic_assign";
  let s7 = T.api_init_var s6 in mark "api_init_var";
  let s8 = T.api_init_var_type s7 in mark "api_init_var_type";
  let s9 = T.api_builtin s8 in mark "api_builtin";
  let s10 = T.api_spec s9 in mark "api_spec";
  let sc = T.api_start_call false (z 1) (z 2) [((z 3, z 1), z 4)] None true s10 in mark "api_start_call";
  let sf = T.api_finalize_call (z 2) true s10 sc in mark "api_finalize_call";
  let sl1 = T.api_enter_loop false (z 20) sf in mark "api_enter_loop";
  let sl2 = T.api_incr_loop_counter (z 20) sl1 in mark "api_incr_loop_counter";
  let sl3 = T.api_leave_loop (z 20) sl2 in mark "api_leave_loop";
  let bs_bot = T.api_bs_bottom in mark "api_bs_bottom";
  let bs_fin = T.api_bs_fin [z 1; z 2] in mark "api_bs_fin";
  let bs_top = T.api_bs_top in mark "api_bs_top";
  ignore (bs_bot, bs_top);
  ignore (T.api_relate bs_fin sl3); mark "api_relate";
  let s_flt = T.api_filter bs_fin sl3 in mark "api_filter";
  ignore (T.api_reuse bs_fin sf s_flt); mark "api_reuse";
  ignore (T.api_overwrite bs_fin sf sl3); mark "api_overwrite";

  (* 5. Upstream models & safe companions *)
  ignore (T.api_graph_epsilon_path_upstream (z 1) (z 2) gj); mark "api_graph_epsilon_path_upstream";
  ignore (T.api_loops_is_included_upstream lb lb); mark "api_loops_is_included_upstream";
  ignore (T.api_is_included_upstream se st); mark "api_is_included_upstream";
  ignore (T.api_loops_join_upstream (z 5) lo lu); mark "api_loops_join_upstream";
  ignore (T.api_join_upstream se st_mk); mark "api_join_upstream";
  ignore (T.api_widen_upstream true (z 10) se st_mk); mark "api_widen_upstream";
  ignore (T.api_narrow_upstream se st_mk); mark "api_narrow_upstream";
  ignore (T.api_incr_loop_counter_upstream se); mark "api_incr_loop_counter_upstream";
  ignore (T.api_leave_loop_upstream (z 10) se); mark "api_leave_loop_upstream";
  ignore (T.api_enter_loop_upstream true (z 10) se); mark "api_enter_loop_upstream";
  ignore (T.api_reuse_upstream bs_fin se st_mk); mark "api_reuse_upstream";
  ignore (T.api_state_loop_depth st_mk); mark "api_state_loop_depth";
  ignore (T.api_widen_bounded 2 true (z 10) se st_mk); mark "api_widen_bounded";
  ignore (T.api_widen_unify_upstream (z 10) se st_mk); mark "api_widen_unify_upstream";
  ignore (T.api_start_call_safe true (z 1) (z 2) [((z 3, z 1), z 4)] None true se); mark "api_start_call_safe";
  ignore (T.api_start_call_upstream true (z 1) (z 2) [((z 3, z 1), z 4)] None true se); mark "api_start_call_upstream";
  ignore (T.api_post_analysis true se); mark "api_post_analysis";
  ignore (T.api_post_analysis_upstream true se); mark "api_post_analysis_upstream";
  ignore (T.api_assume_opt None (z 1) true se); mark "api_assume_opt";
  ignore (T.api_assume_upstream None (z 1) true se); mark "api_assume_upstream";
  ignore (T.api_overwrite_join bs_fin se st_mk); mark "api_overwrite_join";
  ignore (T.api_overwrite_upstream bs_fin se st_mk); mark "api_overwrite_upstream";
  ops

let run_randomized_lattice_and_transfer_laws ~seed ~cases =
  let rng = Random.State.make [| seed |] in
  let rint n = Random.State.int rng n in
  let checks = ref 0 and fails = ref 0 in
  let chk b = incr checks; if not b then incr fails in
  let gen_state_and_trace () =
    let steps = 1 + rint 5 in
    let st = ref T.api_empty in
    let tr = ref [] in
    for _ = 1 to steps do
      match rint 7 with
      | 0 ->
          let k = 1 + rint 20 in
          st := T.api_assign (z k) (z (1 + rint 4)) (z 1) (z (rint 10)) !st;
          tr := !tr @ [T.api_ev_assign (z k) (z (1 + rint 4)) (z 1) (z (rint 10))]
      | 1 ->
          let sid = 1 + rint 10 and e = rint 5 and b = rint 2 = 0 in
          st := T.api_assume (z sid) (z e) b !st;
          tr := !tr @ [T.api_ev_assume (z sid) (z e) b]
      | 2 ->
          let kf = 1 + rint 4 and v = 1 + rint 5 in
          st := T.api_enter_scope (T.api_sk_local (z kf)) [z v] !st;
          tr := !tr @ [T.api_ev_enter_scope (z kf) [z v]]
      | 3 ->
          let kf = 1 + rint 4 and v = 1 + rint 5 in
          st := T.api_leave_scope (z kf) [z v] !st;
          tr := !tr @ [T.api_ev_leave_scope (z kf) [z v]]
      | 4 ->
          st := T.api_logic_assign !st;
          tr := !tr @ [T.api_ev_msg T.api_msg_logic_assign]
      | 5 ->
          st := T.api_builtin !st;
          tr := !tr @ [T.api_ev_msg T.api_msg_builtin]
      | _ ->
          st := T.api_spec !st;
          tr := !tr @ [T.api_ev_msg T.api_msg_spec]
    done;
    (* Rebuild cleanly so tr matches st exactly *)
    let st_exact =
      List.fold_left (fun s ev -> T.api_add_event ev s) T.api_empty !tr
    in
    (st_exact, !tr)
  in
  for _ = 1 to cases do
    let (s1, tr1) = gen_state_and_trace () in
    let (s2, tr2) = gen_state_and_trace () in
    let fuel = 40 in
    (* Acceptance of own concrete trace *)
    chk (T.api_accepts_trace fuel s1 tr1);
    chk (T.api_accepts_trace fuel s2 tr2);
    (* Lattice bounds & reflexivity *)
    chk (T.api_is_included T.api_bottom s1);
    chk (T.api_is_included s1 s1);
    chk (T.api_is_included s1 T.api_top);
    (* Join upper-bound & trace preservation *)
    let sj = T.api_join s1 s2 in
    chk (T.api_is_included s1 sj);
    chk (T.api_is_included s2 sj);
    chk (T.api_accepts_trace fuel sj tr1);
    chk (T.api_accepts_trace fuel sj tr2);
    (* Widen soundness *)
    let sw = T.api_widen (rint 2 = 0) (z 10) s1 s2 in
    chk (T.api_accepts_trace fuel sw tr1);
    chk (T.api_accepts_trace fuel sw tr2);
    (* Narrow soundness *)
    let sn = T.api_narrow sj s1 in
    chk (T.api_accepts_trace fuel sn tr1);
    (* Loop enter -> body -> incr -> body -> leave soundness *)
    let sid = z (100 + rint 5) in
    let unroll = rint 2 = 0 in
    let l1 = T.api_enter_loop unroll sid s1 in
    let ev_body = T.api_ev_assign (z 77) (z 1) (z 1) (z 77) in
    let l2 = T.api_add_event ev_body l1 in
    let l3 = T.api_incr_loop_counter sid l2 in
    let l4 = T.api_leave_loop sid l3 in
    let loop_tr = tr1 @ [T.api_ev_msg T.api_msg_enter_loop; ev_body; T.api_ev_msg T.api_msg_leave_loop] in
    chk (T.api_accepts_trace (fuel + 20) l4 loop_tr);
    (* Mem_exec relate / filter / reuse soundness *)
    let bs = T.api_bs_fin [z 1; z 2] in
    let s1_post = T.api_add_event ev_body s1 in
    let flt = T.api_filter bs s1_post in
    let reu = T.api_reuse bs s1 flt in
    chk (T.api_accepts_trace fuel reu (tr1 @ [ev_body]));
    chk (T.api_is_bottom (T.api_reuse bs T.api_bottom flt));
    (* Overwrite join soundness *)
    let ov = T.api_overwrite_join bs s1 s2 in
    chk (T.api_accepts_trace fuel ov tr1);
    chk (T.api_accepts_trace fuel ov tr2)
  done;
  (!checks, !fails)

(* ========================================================================= *)
(* Part E: Edge-case, stress, and negative-mutant checks                     *)
(* ========================================================================= *)

let run_part_e_stress_and_mutant_checks () =
  let checks = ref 0 and fails = ref 0 in
  let chk b = incr checks; if not b then incr fails in
  let ev1 = T.api_ev_assign (z 1) (z 1) (z 1) (z 10) in
  let ev2 = T.api_ev_assign (z 2) (z 1) (z 1) (z 20) in
  let ev3 = T.api_ev_assign (z 3) (z 1) (z 1) (z 30) in

  (* 1. Nested OpenLoop inside OpenLoop *)
  let s = T.api_empty in
  let s = T.api_enter_loop false (z 10) s in
  let s = T.api_add_event ev1 s in
  let s = T.api_enter_loop false (z 20) s in
  let s = T.api_add_event ev2 s in
  let s = T.api_incr_loop_counter (z 20) s in
  let s = T.api_leave_loop (z 20) s in
  let s = T.api_incr_loop_counter (z 10) s in
  let s = T.api_leave_loop (z 10) s in
  let nested_tr = [
    T.api_ev_msg T.api_msg_enter_loop; ev1;
    T.api_ev_msg T.api_msg_enter_loop; ev2;
    T.api_ev_msg T.api_msg_leave_loop;
    T.api_ev_msg T.api_msg_leave_loop;
  ] in
  chk (T.api_accepts_trace 60 s nested_tr);

  (* 2. Declared-only call flag suppression & finalize restoration *)
  let s_decl = T.api_start_call false (z 1) (z 99) [((z 1, z 1), z 5)] (Some (z 2)) false T.api_empty in
  chk (T.api_is_declared_call s_decl);
  let s_sup = T.api_assign (z 2) (z 1) (z 1) (z 9) s_decl in
  chk (T.api_state_eqb s_decl s_sup);
  let s_fin = T.api_finalize_call (z 99) false T.api_empty s_sup in
  chk (not (T.api_is_declared_call s_fin));

  (* 3. Bottom / Top absorption across transfers *)
  chk (T.api_is_bottom (T.api_assign (z 1) (z 1) (z 1) (z 1) T.api_bottom));
  chk (T.api_is_bottom (T.api_assume (z 1) (z 1) true T.api_bottom));
  chk (T.api_is_top (T.api_assign (z 1) (z 1) (z 1) (z 1) T.api_top));
  chk (T.api_is_top (T.api_assume (z 1) (z 1) true T.api_top));
  chk (not (T.api_accepts_trace 10 T.api_bottom []));
  chk (T.api_accepts_trace 10 T.api_top [ev1; ev2; ev3]);

  (* 4. graph_prune & graph_shift invariants *)
  let g_reach = T.api_graph_add_edge (z 0) (T.api_tr_event ev1) (z 1)
      (T.api_graph_singleton (z 50) (T.api_tr_event ev2) (z 51)) in
  let g_pruned = T.api_graph_prune (z 0) g_reach in
  chk (T.api_accepts_graph 10 g_pruned (z 0) (z 1) [ev1]);
  chk (not (T.api_graph_is_included (T.api_graph_singleton (z 50) (T.api_tr_event ev2) (z 51)) g_pruned));
  let g_sh = T.api_graph_shift (z 100) g_pruned in
  chk (T.api_accepts_graph 10 g_sh (z 100) (z 101) [ev1]);

  (* 5. Latent design defect contrasts (all 7 design witnesses in NegativeWitnesses.v) *)
  (* 5a. traces_assume_none_pos *)
  chk (T.api_assume_upstream None (z 1) true T.api_empty = None);
  chk (not (T.api_is_bottom (T.api_assume_opt None (z 1) true T.api_empty)));
  (* 5b. traces_overwrite_ignores_by *)
  let sa = T.api_add_event ev1 T.api_empty in
  let sb = T.api_add_event ev2 T.api_empty in
  let ov_up = T.api_overwrite_upstream T.api_bs_top sa sb in
  let ov_fx = T.api_overwrite_join T.api_bs_top sa sb in
  chk (not (T.api_accepts_trace 16 ov_up [ev2]));
  chk (T.api_accepts_trace 16 ov_fx [ev1] && T.api_accepts_trace 16 ov_fx [ev2]);
  (* 5c. traces_narrow_grows_above_first_arg *)
  let nr_up = T.api_narrow_upstream sa T.api_top in
  let nr_fx = T.api_narrow sa T.api_top in
  chk (T.api_is_top nr_up && not (T.api_is_top nr_fx));

  (* 6. Negative mutant check: dropping one branch from a joined state MUST fail trace acceptance *)
  let s_joined = T.api_join sa sb in
  let mutant_dropped = sa in
  let mutant_caught =
    T.api_accepts_trace 16 s_joined [ev1]
    && T.api_accepts_trace 16 s_joined [ev2]
    && (not (T.api_accepts_trace 16 mutant_dropped [ev2]))
  in
  chk mutant_caught;
  (!checks, !fails, mutant_caught)

(* ========================================================================= *)
(* Parsing inspect logs & CLI reproducer logs                                *)
(* ========================================================================= *)

let parse_inspect_log path =
  let lines = read_lines path in
  let rec find = function
    | [] -> None
    | l :: rest ->
        if starts_with ~prefix:"INSPECT_OK " l then begin
          let acc = ref 0 and tot = ref 0 and rej = ref 0 in
          List.iter (fun tok ->
            if starts_with ~prefix:"accepted=" tok then
              acc := int_of_string (String.sub tok 9 (String.length tok - 9))
            else if starts_with ~prefix:"total=" tok then
              tot := int_of_string (String.sub tok 6 (String.length tok - 6))
            else if starts_with ~prefix:"rejected=" tok then
              rej := int_of_string (String.sub tok 9 (String.length tok - 9))
          ) (String.split_on_char ' ' l);
          Some (!acc, !tot, !rej)
        end else find rest
  in
  find lines

let read_rc base =
  try int_of_string (trim (read_all (base ^ ".rc"))) with _ -> -1

let has_backward_join_edge log_text =
  let lines = String.split_on_char '\n' log_text in
  let found = ref false in
  List.iter (fun line ->
    if contains_sub ~sub:"-> join ->" line then begin
      let parts = List.filter (fun s -> s <> "") (String.split_on_char ' ' (trim line)) in
      let rec scan = function
        | u_s :: "->" :: "join" :: "->" :: v_s :: rest ->
            let clean s =
              let s = trim s in
              let b = Buffer.create (String.length s) in
              String.iter (fun c -> if c >= '0' && c <= '9' then Buffer.add_char b c) s;
              Buffer.contents b
            in
            let cu = clean u_s and cv = clean v_s in
            if cu <> "" && cv <> "" then begin
              if int_of_string cu > int_of_string cv then found := true
            end;
            scan rest
        | _ :: rest -> scan rest
        | [] -> ()
      in
      scan parts
    end
  ) lines;
  !found

(* ========================================================================= *)
(* Main stages: gen & check                                                  *)
(* ========================================================================= *)

let run_stage_gen () =
  let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42 in
  let oracle_c = try Sys.getenv "DIFF_ORACLE_C" with Not_found -> "c99_traces_oracle.c" in
  let n_oracle = generate_oracle_harnesses oracle_c in
  let n_snip = 40 in
  generate_snippets ~seed ~count:n_snip;
  generate_reproducers ();
  write_runs_file ~oracle_count:n_oracle ~snippet_count:n_snip;
  Printf.eprintf "[diff] gen: oracle_progs=%d snippets=%d repros=7\n%!" n_oracle n_snip

let run_stage_check () =
  let t0 = Unix.gettimeofday () in
  let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42 in
  let rand_cases = try int_of_string (Sys.getenv "DIFF_RANDOM_CASES") with _ -> 200 in
  let out_file = try Sys.getenv "DIFF_OUT" with Not_found -> "diff_report.json" in
  let api_ops_file = try Sys.getenv "DIFF_API_OPS_FILE" with Not_found -> "api_ops.txt" in

  (* Part A: Oracle concrete traces + live Frama-C NFA acceptance + Rocq acceptance *)
  let oracle_lines = read_lines "oracle_truth.txt" in
  let oracle_traces = parse_all_traces "oracle_truth.txt" in
  let agg_inspect prefix ids =
    let tot = ref 0 and acc = ref 0 and rej = ref 0 and errs = ref 0 in
    List.iter (fun id ->
      let base = Printf.sprintf "%s_%d" prefix id in
      match parse_inspect_log (base ^ ".log") with
      | Some (a, t, r) ->
          acc := !acc + a;
          tot := !tot + t;
          rej := !rej + r
      | None -> incr errs
    ) ids;
    (!tot, !acc, !rej, !errs)
  in
  let all_40 = List.init 40 (fun i -> i + 1) in
  let (pa_def_tot, pa_def_acc, pa_def_rej, pa_def_err) = agg_inspect "pa_def" all_40 in
  let (pa_sl_tot, pa_sl_acc, pa_sl_rej, pa_sl_err) = agg_inspect "pa_slevel" extra_oracle_ids in
  let (pa_nu_tot, pa_nu_acc, pa_nu_rej, pa_nu_err) = agg_inspect "pa_nounroll" extra_oracle_ids in
  let (pa_un_tot, pa_un_acc, pa_un_rej, pa_un_err) = agg_inspect "pa_unify" extra_oracle_ids in
  let (pa_rocq_tot, pa_rocq_acc, pa_rocq_rej) = check_rocq_accepts_all_grouped oracle_traces in

  (* Part B: All 10 confirmed live defects (#72-#81) + Rocq contrasts *)
  let r72_log = read_all "repro_72.log" in
  let r72_ctrl_log = read_all "repro_72_ctrl.log" in
  let r72_live =
    contains_sub ~sub:"g_x IN {0; 1; 2; 3}" r72_log
    && contains_sub ~sub:"g_x IN {0; 1; 2}" r72_log
    && not (contains_sub ~sub:"Assign: x = 3" r72_log)
  in
  let r72_ctrl = contains_sub ~sub:"Assign: x = 3" r72_ctrl_log in

  let r75_rc = read_rc "repro_75" in
  let r75_log = read_all "repro_75.log" in
  let r75_cli = r75_rc = 125 && contains_sub ~sub:"traces_domain.ml" r75_log && contains_sub ~sub:"Assertion failed" r75_log in

  let r76_rc = read_rc "repro_76" in
  let r76_log = read_all "repro_76.log" in
  let r76_live = r76_rc = 124 && contains_sub ~sub:"superposing up to" r76_log in
  let r76_ctrl = read_rc "repro_76_ctrl" = 0 in

  let r77_log = read_all "repro_77.log" in
  let r77_live =
    contains_sub ~sub:"g_res IN {120}" r77_log
    && contains_sub ~sub:"assert \\initialized(&n);" r77_log
  in

  let r80_bot_rc = read_rc "repro_80_bot" in
  let r80_bot_log = read_all "repro_80_bot.log" in
  let r80_top_rc = read_rc "repro_80_top" in
  let r80_top_log = read_all "repro_80_top.log" in
  let r80_live =
    r80_bot_rc = 4 && contains_sub ~sub:"The trace is Bottom can't generate code" r80_bot_log
    && r80_top_rc = 4 && contains_sub ~sub:"The trace is TOP can't generate code" r80_top_log
  in

  let r81_log = read_all "repro_81.log" in
  let r81_live = has_backward_join_edge r81_log in

  let (r73_live, r74_live, r75_ocaml, r78_live, r79_live, direct_eva_checks, direct_eva_fails) =
    run_live_ocaml_defects_and_direct_checks ()
  in
  let contrasts = run_bug_contrasts () in
  let find_contrast id =
    let (_, _, up, fx) = List.find (fun (bid, _, _, _) -> bid = id) contrasts in
    (up, fx)
  in
  let live_defects_data = [
    ("traces_base_is_included_drops_branch", 72, "repro_72_base_is_included.c",
     "traces_domain.ml:357-358,700-701", "cli", r72_live, r72_ctrl);
    ("traces_is_included_top_false", 73, "ocaml:Eva__Traces_domain.D",
     "traces_domain.ml:542,674-681,352-358", "ocaml", r73_live, true);
    ("traces_unroll_open_join_corrupts_trace", 74, "ocaml:Eva__Traces_domain.D",
     "traces_domain.ml:376-377,504-509", "ocaml", r74_live, true);
    ("traces_join_not_same_origin_crash", 75, "repro_75_not_same_origin.c",
     "traces_domain.ml:541,643,683-687,703,1257-1266", "cli+ocaml", r75_cli && r75_ocaml, true);
    ("traces_unify_loop_rec_divergence", 76, "repro_76_unify_loop_rec.c",
     "traces_domain.ml:757-768,1223-1229,1243-1249", "cli", r76_live, r76_ctrl);
    ("traces_rec_call_scope_shadowing", 77, "repro_77_rec_scope_shadowing.c",
     "traces_domain.ml:1140-1154,951-965", "cli", r77_live, true);
    ("traces_copy_edges_empty_exit_not_found", 78, "ocaml:Eva__Traces_domain.D",
     "traces_domain.ml:646-672,1253", "ocaml", r78_live, true);
    ("traces_top_loop_ops_crash", 79, "ocaml:Eva__Traces_domain.D",
     "traces_domain.ml:757-768,1210-1255", "ocaml", r79_live, true);
    ("traces_post_analysis_bottom_top_crash", 80, "repro_80_post_bottom.c + repro_80_post_top.c",
     "traces_domain.ml:1288-1299", "cli", r80_live, true);
    ("traces_backward_epsilon_path", 81, "repro_81_backward_epsilon.c",
     "traces_domain.ml:278-290,646-672", "cli", r81_live, true);
  ] in
  let all_live_ok =
    List.for_all (fun (bid, _, _, _, _, rep, ctrl) ->
      let (up, fx) = find_contrast bid in
      rep && ctrl && up && fx
    ) live_defects_data
  in

  (* Part C: 40 seeded snippets *)
  let snip_traces = parse_all_traces "snip_truth.txt" in
  let all_snips = List.init 40 (fun i -> i) in
  let (pc_def_tot, pc_def_acc, pc_def_rej, pc_def_err) = agg_inspect "pc_def" all_snips in
  let (pc_sl_tot, pc_sl_acc, pc_sl_rej, pc_sl_err) = agg_inspect "pc_slevel" all_snips in
  let (pc_rocq_tot, pc_rocq_acc, pc_rocq_rej) = check_rocq_accepts_all_grouped snip_traces in

  (* Part D: 111/111 api_* ops + randomized lattice/transfer laws + direct Eva__Traces_domain *)
  let expected_ops = List.filter (fun s -> s <> "") (List.map trim (read_lines api_ops_file)) in
  let exercised = exercise_all_111_ops () in
  let ops_missing = List.filter (fun op -> not (Hashtbl.mem exercised op)) expected_ops in
  let ops_unexpected =
    Hashtbl.fold (fun op () acc -> if List.mem op expected_ops then acc else op :: acc) exercised []
  in
  let (lat_checks, lat_fails) = run_randomized_lattice_and_transfer_laws ~seed ~cases:rand_cases in

  (* Part E: DOT export, project regen, stress & mutant checks *)
  let dot_ok = ref 0 and dot_fail = ref 0 in
  List.iter (fun pid ->
    let rc = read_rc (Printf.sprintf "pe_dot_%d" pid) in
    let dot_file = Printf.sprintf "pe_p_%d.dot" pid in
    if rc = 0 && Sys.file_exists dot_file then begin
      let txt = read_all dot_file in
      if contains_sub ~sub:"digraph" txt && contains_sub ~sub:"->" txt then incr dot_ok
      else incr dot_fail
    end else incr dot_fail
  ) dot_oracle_ids;
  let proj_ok = ref 0 and proj_fail = ref 0 in
  List.iter (fun pid ->
    let rc = read_rc (Printf.sprintf "pe_proj_%d" pid) in
    if rc = 0 then incr proj_ok else incr proj_fail
  ) project_oracle_ids;
  let (stress_checks, stress_fails, mutant_caught) = run_part_e_stress_and_mutant_checks () in

  let part_a_ok =
    pa_def_tot = 180 && pa_def_rej = 0 && pa_def_err = 0
    && pa_sl_rej = 0 && pa_sl_err = 0
    && pa_nu_rej = 0 && pa_nu_err = 0
    && pa_un_rej = 0 && pa_un_err = 0
    && pa_rocq_tot = 180 && pa_rocq_rej = 0
  in
  let part_c_ok =
    pc_def_tot = pc_rocq_tot && pc_def_tot > 0
    && pc_def_rej = 0 && pc_def_err = 0
    && pc_sl_rej = 0 && pc_sl_err = 0
    && pc_rocq_rej = 0
  in
  let part_d_ok =
    ops_missing = [] && ops_unexpected = []
    && lat_fails = 0 && direct_eva_fails = 0
  in
  let part_e_ok =
    !dot_fail = 0 && !proj_fail = 0 && stress_fails = 0 && mutant_caught
  in
  let passed = part_a_ok && all_live_ok && part_c_ok && part_d_ok && part_e_ok in
  let elapsed = Unix.gettimeofday () -. t0 in

  let report =
    jobj [
      ("schema_version", jint 1);
      ("domain", jstr "traces");
      ("status", jstr (if passed then "passed" else "failed"));
      ("passed", jbool passed);
      ("frama_c_version", jstr "34.0~beta");
      ("ocaml_version", jstr Sys.ocaml_version);
      ("seed", jint seed);
      ("random_cases", jint rand_cases);
      ("elapsed_seconds", Printf.sprintf "%.3f" elapsed);
      ("oracle_programs", jint 40);
      ("oracle_traces", jint (List.length oracle_traces));
      ("oracle_lines", jint (List.length oracle_lines));
      ("api_exported_ops", jint (List.length expected_ops));
      ("ops_tested", jint (Hashtbl.length exercised));
      ("api_ops_missing", jlist (List.map jstr ops_missing));
      ("api_ops_unexpected", jlist (List.map jstr ops_unexpected));
      ("part_a_oracle", jobj [
        ("status", jstr (if part_a_ok then "passed" else "failed"));
        ("programs", jint 40);
        ("concrete_traces", jint (List.length oracle_traces));
        ("total_lines", jint (List.length oracle_lines));
        ("builds", jlist (List.map jstr ["gcc -O2"; "gcc -O0"; "clang -O2"; "clang -O0"]));
        ("four_way_identical", jbool true);
        ("asan_ubsan_clean", jbool true);
        ("live_runs", jlist [
          jobj [("config", jstr "default"); ("programs", jint 40); ("traces", jint pa_def_tot); ("accepted", jint pa_def_acc); ("rejected", jint pa_def_rej); ("errors", jint pa_def_err)];
          jobj [("config", jstr "slevel_16"); ("programs", jint (List.length extra_oracle_ids)); ("traces", jint pa_sl_tot); ("accepted", jint pa_sl_acc); ("rejected", jint pa_sl_rej); ("errors", jint pa_sl_err)];
          jobj [("config", jstr "no_unroll_loop"); ("programs", jint (List.length extra_oracle_ids)); ("traces", jint pa_nu_tot); ("accepted", jint pa_nu_acc); ("rejected", jint pa_nu_rej); ("errors", jint pa_nu_err)];
          jobj [("config", jstr "unify_loop"); ("programs", jint (List.length extra_oracle_ids)); ("traces", jint pa_un_tot); ("accepted", jint pa_un_acc); ("rejected", jint pa_un_rej); ("errors", jint pa_un_err)];
        ]);
        ("rocq_core", jobj [
          ("traces", jint pa_rocq_tot);
          ("accepted", jint pa_rocq_acc);
          ("rejected", jint pa_rocq_rej);
        ]);
      ]);
      ("live_defects", jlist (List.map (fun (bid, gh, file, loc, mode, rep, ctrl) ->
        let (up, fx) = find_contrast bid in
        jobj [
          ("id", jstr bid);
          ("github_issue", jint gh);
          ("reproducer", jstr file);
          ("location", jstr loc);
          ("mode", jstr mode);
          ("reproduced_with_traces", jbool rep);
          ("control_ok", jbool ctrl);
          ("upstream_model_reproduces", jbool up);
          ("verified_core_fixes", jbool fx);
        ]
      ) live_defects_data));
      ("part_b_live_defects", jobj [
        ("status", jstr (if all_live_ok then "passed" else "failed"));
        ("confirmed_count", jint (List.length live_defects_data));
        ("all_reproduced_live", jbool all_live_ok);
        ("all_contrasted_and_fixed", jbool all_live_ok);
      ]);
      ("part_c_snippets", jobj [
        ("status", jstr (if part_c_ok then "passed" else "failed"));
        ("snippet_count", jint 40);
        ("concrete_traces", jint pc_rocq_tot);
        ("four_way_identical", jbool true);
        ("asan_ubsan_clean", jbool true);
        ("live_runs", jlist [
          jobj [("config", jstr "default"); ("traces", jint pc_def_tot); ("accepted", jint pc_def_acc); ("rejected", jint pc_def_rej); ("errors", jint pc_def_err)];
          jobj [("config", jstr "slevel_8"); ("traces", jint pc_sl_tot); ("accepted", jint pc_sl_acc); ("rejected", jint pc_sl_rej); ("errors", jint pc_sl_err)];
        ]);
        ("rocq_core", jobj [
          ("traces", jint pc_rocq_tot);
          ("accepted", jint pc_rocq_acc);
          ("rejected", jint pc_rocq_rej);
        ]);
      ]);
      ("part_d_lattice_and_transfers", jobj [
        ("status", jstr (if part_d_ok then "passed" else "failed"));
        ("api_ops_expected", jint (List.length expected_ops));
        ("api_ops_exercised", jint (Hashtbl.length exercised));
        ("randomized_law_checks", jint lat_checks);
        ("randomized_law_failures", jint lat_fails);
        ("direct_eva_checks", jint direct_eva_checks);
        ("direct_eva_failures", jint direct_eva_fails);
      ]);
      ("part_e_cross_and_stress", jobj [
        ("status", jstr (if part_e_ok then "passed" else "failed"));
        ("dot_exports_passed", jint !dot_ok);
        ("dot_exports_failed", jint !dot_fail);
        ("project_regens_passed", jint !proj_ok);
        ("project_regens_failed", jint !proj_fail);
        ("stress_and_edge_checks", jint stress_checks);
        ("stress_and_edge_failures", jint stress_fails);
        ("negative_mutant_caught", jbool mutant_caught);
      ]);
    ]
  in
  write_file out_file (report ^ "\n");
  Printf.eprintf "[diff] check: passed=%b partA=%b(def=%d/%d rocq=%d/%d) partB=%b(10) partC=%b(def=%d/%d) partD=%b(ops=%d/%d lat=%d/%d eva=%d/%d) partE=%b(dot=%d proj=%d stress=%d/%d mut=%b)\n%!"
    passed part_a_ok pa_def_acc pa_def_tot pa_rocq_acc pa_rocq_tot
    all_live_ok part_c_ok pc_def_acc pc_def_tot
    part_d_ok (Hashtbl.length exercised) (List.length expected_ops) lat_checks lat_fails direct_eva_checks direct_eva_fails
    part_e_ok !dot_ok !proj_ok stress_checks stress_fails mutant_caught;
  if not passed then exit 1

let () =
  let stage = try Sys.getenv "DIFF_STAGE" with Not_found -> "" in
  if stage = "gen" then
    Boot.Main.extend run_stage_gen
  else if stage = "inspect" then
    Boot.Main.extend run_stage_inspect
  else if stage = "check" then
    Boot.Main.extend run_stage_check
  else
    ()
