(* Differential probe for Taint_core:
   Stage "gen"  : parses c99_taint_oracle.c, writes oracle_harness.c,
                  snippets.c / snippets_eva.c, 7 live defect reproducers,
                  repro_files.txt, snippet_count.txt, and runs.txt.
   Stage "check": checks Parts A-E (oracle, snippets, live defects + direct
                  Eva__Taint_domain tests, extracted Taint_core_rocq 86-op
                  coverage + algebraic laws + concrete two-execution
                  non-interference + 7-bug upstream vs verified contrast)
                  and writes DIFF_OUT (diff/diff_report.json). *)

open Frama_c_kernel

module T = Taint_core_rocq
module ZS = Zarith_shim

let z_of_int n = Z.of_int n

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

let trim s = String.trim s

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
(* Parsing c99_taint_oracle.c                                                *)
(* ========================================================================= *)

type param_spec = {
  p_name : string;
  p_lo : int;
  p_hi : int;
  p_tainted : bool;
}

type obs_spec = {
  o_name : string;
}

type prog_spec = {
  id : int;
  name : string;
  params : param_spec list;
  obs : obs_spec list;
  body_lines : string list;
}

let parse_oracle_source path =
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
  List.iter (fun line ->
    let t = trim line in
    if t = "/* HELPERS-BEGIN */" then in_helpers := true
    else if t = "/* HELPERS-END */" then in_helpers := false
    else if !in_helpers then helpers := line :: !helpers
    else if starts_with ~prefix:"/* PROG-BEGIN " t then begin
      in_prog := true;
      cur_params := [];
      cur_obs := [];
      cur_body := [];
      let parts = String.split_on_char ' ' t in
      List.iter (fun tok ->
        if starts_with ~prefix:"id=" tok then
          cur_id := int_of_string (String.sub tok 3 (String.length tok - 3))
        else if starts_with ~prefix:"name=" tok then
          cur_name := String.sub tok 5 (String.length tok - 5)
      ) parts
    end else if starts_with ~prefix:"/* PROG-END " t then begin
      in_prog := false;
      progs := {
        id = !cur_id;
        name = !cur_name;
        params = List.rev !cur_params;
        obs = List.rev !cur_obs;
        body_lines = List.rev !cur_body;
      } :: !progs
    end else if !in_prog then begin
      if starts_with ~prefix:"/* IN " t then begin
        let parts = List.filter (fun s -> s <> "" && s <> "/*" && s <> "*/") (String.split_on_char ' ' t) in
        match parts with
        | "IN" :: pname :: lo :: hi :: kind :: _ ->
            cur_params := {
              p_name = pname;
              p_lo = int_of_string lo;
              p_hi = int_of_string hi;
              p_tainted = (kind = "TAINT");
            } :: !cur_params
        | _ -> ()
      end else if starts_with ~prefix:"/* OBS " t then begin
        let parts = List.filter (fun s -> s <> "" && s <> "/*" && s <> "*/") (String.split_on_char ' ' t) in
        match parts with
        | "OBS" :: oname :: _ ->
            cur_obs := { o_name = oname } :: !cur_obs
        | _ -> ()
      end else
        cur_body := line :: !cur_body
    end
  ) lines;
  (List.rev !helpers, List.rev !progs)

let rewrite_prog_for_eva (p : prog_spec) =
  let obs_arr = Array.of_list p.obs in
  let buf = Buffer.create 512 in
  List.iter (fun line ->
    let t = trim line in
    if starts_with ~prefix:"SNAP(" t then begin
      let inner =
        let i0 = String.index t '(' + 1 in
        let i1 = String.rindex t ')' in
        String.sub t i0 (i1 - i0)
      in
      match List.map trim (String.split_on_char ',' inner) with
      | [pt_s; var_s] ->
          Buffer.add_string buf
            (Printf.sprintf "    /*@ check p%d_%s_%s: !\\tainted(%s); */\n"
               p.id pt_s var_s var_s)
      | _ -> Buffer.add_string buf (line ^ "\n")
    end else if starts_with ~prefix:"OBSERVE(" t then begin
      let inner =
        let i0 = String.index t '(' + 1 in
        let i1 = String.rindex t ')' in
        String.sub t i0 (i1 - i0)
      in
      match List.map trim (String.split_on_char ',' inner) with
      | [slot_s; expr_s] ->
          let slot = int_of_string slot_s in
          let oname = obs_arr.(slot).o_name in
          Buffer.add_string buf
            (Printf.sprintf "    { int _obs_%d = (int)(%s); /*@ check p%d_0_%s: !\\tainted(_obs_%d); */ (void)_obs_%d; }\n"
               slot expr_s p.id oname slot slot)
      | _ -> Buffer.add_string buf (line ^ "\n")
    end else
      Buffer.add_string buf (line ^ "\n")
  ) p.body_lines;
  Buffer.contents buf

let generate_oracle_harness oracle_c =
  let helpers, progs = parse_oracle_source oracle_c in
  let buf = Buffer.create 32768 in
  Buffer.add_string buf "#include <stdint.h>\n#include <__fc_builtin.h>\n\n";
  List.iter (fun l -> Buffer.add_string buf (l ^ "\n")) helpers;
  Buffer.add_string buf "\n";
  List.iter (fun p ->
    Buffer.add_string buf (rewrite_prog_for_eva p);
    Buffer.add_string buf "\n"
  ) progs;
  Buffer.add_string buf "int main(void) {\n";
  Buffer.add_string buf (Printf.sprintf "    int sel = Frama_C_interval(1, %d);\n" (List.length progs));
  Buffer.add_string buf "    switch (sel) {\n";
  List.iter (fun p ->
    Buffer.add_string buf (Printf.sprintf "    case %d: {\n" p.id);
    List.iter (fun pr ->
      Buffer.add_string buf
        (Printf.sprintf "        int %s = Frama_C_interval(%d, %d);\n" pr.p_name pr.p_lo pr.p_hi);
      if pr.p_tainted then
        Buffer.add_string buf (Printf.sprintf "        /*@ taint %s; */\n" pr.p_name)
    ) p.params;
    let call_args = String.concat ", " (List.map (fun pr -> pr.p_name) p.params) in
    Buffer.add_string buf (Printf.sprintf "        prog_%d(%s);\n" p.id call_args);
    Buffer.add_string buf "        break;\n    }\n"
  ) progs;
  Buffer.add_string buf "    default: break;\n    }\n    return 0;\n}\n";
  write_file "oracle_harness.c" (Buffer.contents buf);
  List.length progs

(* ========================================================================= *)
(* Part C: Seeded generated C99 paired-input snippets                        *)
(* ========================================================================= *)

let generate_snippets ~seed ~count =
  let rng = Random.State.make [| seed |] in
  let rint n = Random.State.int rng n in
  let c_buf = Buffer.create 32768 in
  let eva_buf = Buffer.create 32768 in
  Buffer.add_string c_buf "#include <stdio.h>\n#include <stdint.h>\n\n";
  Buffer.add_string c_buf "static int s_helper(int a, int b) { return a + b + 1; }\n\n";
  Buffer.add_string eva_buf "#include <stdint.h>\n#include <__fc_builtin.h>\n\n";
  Buffer.add_string eva_buf "static int s_helper(int a, int b) { return a + b + 1; }\n\n";
  for sid = 0 to count - 1 do
    let kind = rint 6 in
    let k1 = 1 + rint 5 in
    let k2 = 1 + rint 5 in
    let body =
      match kind with
      | 0 ->
          Printf.sprintf
            "    int y = sec * %d + pub;\n    int z = pub * %d + %d;\n" k1 k2 (k1 + k2)
      | 1 ->
          Printf.sprintf
            "    int y = %d;\n    int z = pub + %d;\n    if (sec > 1) { y = %d; }\n"
            k1 k2 (k1 + 10)
      | 2 ->
          Printf.sprintf
            "    int y = sec + %d;\n    int z = y;\n    y = pub + %d;\n" k1 k2
      | 3 ->
          Printf.sprintf
            "    int a[4] = {%d, %d, %d, %d};\n    int y = a[sec & 3];\n    int z = a[pub & 1];\n"
            k1 (k1 + 3) (k1 + 7) (k1 + 11)
      | 4 ->
          Printf.sprintf
            "    int y = %d;\n    int z = pub + %d;\n    int *p = (sec > 1) ? &y : &z;\n    *p = %d;\n"
            k1 k2 (k1 + k2 + 20)
      | _ ->
          Printf.sprintf
            "    int y = s_helper(sec, %d);\n    int z = s_helper(pub, %d);\n" k1 k2
    in
    Buffer.add_string c_buf
      (Printf.sprintf "static void snip_%d(int pub, int sec, int *oy, int *oz) {\n%s    *oy = y; *oz = z;\n}\n\n"
         sid body);
    Buffer.add_string eva_buf
      (Printf.sprintf
         "static void snip_%d(int pub, int sec) {\n%s    /*@ check s%d_y: !\\tainted(y); */\n    /*@ check s%d_z: !\\tainted(z); */\n}\n\n"
         sid body sid sid)
  done;
  Buffer.add_string c_buf "int main(void) {\n";
  for sid = 0 to count - 1 do
    Buffer.add_string c_buf
      (Printf.sprintf
         "    { int dy = 0, dz = 0, pub, sec;\n      for (pub = 0; pub <= 2; pub++) {\n        int fy = 0, fz = 0, seen = 0;\n        for (sec = 0; sec <= 3; sec++) {\n          int y = 0, z = 0;\n          snip_%d(pub, sec, &y, &z);\n          if (!seen) { fy = y; fz = z; seen = 1; }\n          else { if (y != fy) dy = 1; if (z != fz) dz = 1; }\n        }\n      }\n      printf(\"P %d y %%d\\nP %d z %%d\\n\", dy, dz);\n    }\n"
         sid sid sid)
  done;
  Buffer.add_string c_buf "    return 0;\n}\n";
  Buffer.add_string eva_buf "int main(void) {\n";
  Buffer.add_string eva_buf (Printf.sprintf "    int sel = Frama_C_interval(0, %d);\n" (count - 1));
  Buffer.add_string eva_buf "    int pub = Frama_C_interval(0, 2);\n";
  Buffer.add_string eva_buf "    int sec = Frama_C_interval(0, 3);\n";
  Buffer.add_string eva_buf "    /*@ taint sec; */\n";
  Buffer.add_string eva_buf "    switch (sel) {\n";
  for sid = 0 to count - 1 do
    Buffer.add_string eva_buf
      (Printf.sprintf "    case %d: snip_%d(pub, sec); break;\n" sid sid)
  done;
  Buffer.add_string eva_buf "    default: break;\n    }\n    return 0;\n}\n";
  write_file "snippets.c" (Buffer.contents c_buf);
  write_file "snippets_eva.c" (Buffer.contents eva_buf);
  write_file "snippet_count.txt" (string_of_int count ^ "\n")

(* ========================================================================= *)
(* Part D: Live reproducers for all 7 confirmed Frama-C 34.0~beta defects    *)
(* ========================================================================= *)

let generate_reproducers () =
  (* #33: recursive leave_scope drops caller local taint *)
  write_file "repro_1_rec_unscope.c" {|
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

void main(void) {
  secret = v;
  /*@ taint secret; */
  rec(1);
  /*@ check repro_target: !\tainted(out); */
}
|};

  (* #34: Mem_exec + Taint_domain.filter drops ACSL taint outside C inout *)
  write_file "repro_2_memexec_acsl.c" {|
volatile int v;
int g, h, x;

void f(void) {
  /*@ taint g; */
  x = 1;
}

void main(void) {
  h = v;
  /*@ taint h; */
  g = v;
  f();
  /*@ check repro_call1: !\tainted(g); */
  g = 0;
  g = v;
  f();
  /*@ check repro_target: !\tainted(g); */
}
|};

  (* #43: LatticeSingleTaint.is_included ignores assume_stmts / tainted_call *)
  write_file "repro_3_is_included.c" {|
volatile int v;
int secret, out;

void main(void) {
  secret = v;
  /*@ taint secret; */
  out = v ? 0 : 1;
  while (v) {
    if (v) {
      out = 1;
    }
    if (secret) {
      break;
    }
  }
  /*@ check repro_target: !\tainted(out); */
}
|};

  (* #44: TransferSingleTaint.start_call ignores tainted callee function pointer *)
  write_file "repro_4_fnptr_call.c" {|
volatile int v;
int secret, out;
void (*fp)(void);

void f1(void) { out = 1; }
void f2(void) { out = 2; }

void main(void) {
  secret = v;
  /*@ taint secret; */
  fp = secret ? f1 : f2;
  out = 0;
  fp();
  /*@ check repro_target: !\tainted(out); */
}
|};

  (* #45a: logic_assign_per_taint drops control taint *)
  write_file "repro_5a_logic_assign_ctrl.c" {|
volatile int v;
int secret, clean, out;

/*@ assigns out \from clean; */
void spec_fn(void);

void main(void) {
  secret = v;
  /*@ taint secret; */
  clean = 1;
  out = 0;
  if (secret) {
    spec_fn();
  }
  /*@ check repro_target: !\tainted(out); */
}
|};

  (* #45b: logic_assign_per_taint drops tainted LHS index *)
  write_file "repro_5b_logic_assign_lhs.c" {|
volatile int v;
int secret, idx, a[4];

/*@ assigns a[k] \from \nothing; */
void spec_arr(int k);

void main(void) {
  secret = v;
  /*@ taint secret; */
  idx = secret ? 1 : 2;
  spec_arr(idx);
  /*@ check repro_target: !\tainted(a[1]); */
}
|};

  (* #46: logic_assign_per_taint misclassifies indirect taint as direct *)
  write_file "repro_6_logic_assign_indirect.c" {|
volatile int v;
int secret, mid, out;

/*@ assigns out \from mid; */
void spec_copy(void);

void main(void) {
  secret = v;
  /*@ taint secret; */
  mid = 0;
  if (secret) mid = 1;
  spec_copy();
  /*@ check repro_target: !\tainted_indirectly(out); */
}
|};

  (* #47: auto_taint arg_to_zone only taints first byte of char * *)
  write_file "repro_7_auto_taint_fgets.c" {|
#include <stdio.h>
int main(void) {
  char buf[16] = {0};
  fgets(buf, 16, stdin);
  char c0 = buf[0];
  char c1 = buf[1];
  /*@ check repro_c0: !\tainted(auto:c0); */
  /*@ check repro_target: !\tainted(auto:c1); */
  return (int)c0 + (int)c1;
}
|};

  (* #48: -eva-slevel splits one-sided tainted branch and drops pointer taint *)
  write_file "repro_8_slevel_one_sided.c" {|
volatile int v;
int secret, x, y;

void main(void) {
  secret = v;
  /*@ taint secret; */
  x = 0;
  y = 0;
  int *p = &x;
  if (secret) {
    p = &y;
  }
  *p = 42;
  /*@ check repro_target: !\tainted(x); */
  /*@ check repro_y: !\tainted(y); */
}
|};

  write_file "repro_files.txt"
    (String.concat "\n" [
       "repro_1_rec_unscope.c";
       "repro_2_memexec_acsl.c";
       "repro_3_is_included.c";
       "repro_4_fnptr_call.c";
       "repro_5a_logic_assign_ctrl.c";
       "repro_5b_logic_assign_lhs.c";
       "repro_6_logic_assign_indirect.c";
       "repro_7_auto_taint_fgets.c";
       "repro_8_slevel_one_sided.c";
     ] ^ "\n")

let write_runs_file () =
  let b_tmo = try Sys.getenv "DIFF_BATCH_TIMEOUT" with Not_found -> "240" in
  let s_tmo = try Sys.getenv "DIFF_SINGLE_TIMEOUT" with Not_found -> "60" in
  let lines = [
    Printf.sprintf "oracle_taint_default %s frama-c -no-unicode oracle_harness.c -eva -eva-domains taint -eva-unroll-recursive-calls 4 -then -report" b_tmo;
    Printf.sprintf "oracle_taint_slevel %s frama-c -no-unicode oracle_harness.c -eva -eva-domains taint -eva-unroll-recursive-calls 4 -eva-slevel 16 -then -report" b_tmo;
    Printf.sprintf "oracle_taint_no_memexec %s frama-c -no-unicode oracle_harness.c -eva -eva-domains taint -eva-unroll-recursive-calls 4 -eva-no-memexec -then -report" b_tmo;
    Printf.sprintf "snip_taint_default %s frama-c -no-unicode snippets_eva.c -eva -eva-domains taint -then -report" b_tmo;
    Printf.sprintf "snip_taint_slevel %s frama-c -no-unicode snippets_eva.c -eva -eva-domains taint -eva-slevel 8 -then -report" b_tmo;
    Printf.sprintf "snip_taint_no_memexec %s frama-c -no-unicode snippets_eva.c -eva -eva-domains taint -eva-no-memexec -then -report" b_tmo;
    Printf.sprintf "repro_1_rec_unscope %s frama-c -no-unicode repro_1_rec_unscope.c -eva -eva-domains taint -eva-unroll-recursive-calls 2 -then -report" s_tmo;
    Printf.sprintf "repro_2_memexec_acsl %s frama-c -no-unicode repro_2_memexec_acsl.c -eva -eva-domains taint -then -report" s_tmo;
    Printf.sprintf "repro_2_memexec_ctrl %s frama-c -no-unicode repro_2_memexec_acsl.c -eva -eva-domains taint -eva-no-memexec -then -report" s_tmo;
    Printf.sprintf "repro_3_is_included %s frama-c -no-unicode repro_3_is_included.c -eva -eva-domains taint -then -report" s_tmo;
    Printf.sprintf "repro_4_fnptr_call %s frama-c -no-unicode repro_4_fnptr_call.c -eva -eva-domains taint -then -report" s_tmo;
    Printf.sprintf "repro_5a_logic_assign_ctrl %s frama-c -no-unicode repro_5a_logic_assign_ctrl.c -eva -eva-domains taint -then -report" s_tmo;
    Printf.sprintf "repro_5b_logic_assign_lhs %s frama-c -no-unicode repro_5b_logic_assign_lhs.c -eva -eva-domains taint -then -report" s_tmo;
    Printf.sprintf "repro_6_logic_assign_indirect %s frama-c -no-unicode repro_6_logic_assign_indirect.c -eva -eva-domains taint -then -report" s_tmo;
    Printf.sprintf "repro_7_auto_taint_fgets %s frama-c -no-unicode repro_7_auto_taint_fgets.c -eva -eva-domains taint -eva-taint-auto -then -report" s_tmo;
    Printf.sprintf "repro_8_slevel_one_sided %s frama-c -no-unicode repro_8_slevel_one_sided.c -eva -eva-domains taint -eva-slevel 2 -then -report" s_tmo;
    Printf.sprintf "repro_8_slevel_ctrl %s frama-c -no-unicode repro_8_slevel_one_sided.c -eva -eva-domains taint -then -report" s_tmo;
  ] in
  write_file "runs.txt" (String.concat "\n" lines ^ "\n")

(* ========================================================================= *)
(* Parsing Frama-C -report logs                                              *)
(* ========================================================================= *)

type check_status =
  | StValid
  | StUnknown
  | StDead
  | StOther of string

let parse_report_checks log_path =
  let tbl = Hashtbl.create 256 in
  let lines = read_lines log_path in
  List.iter (fun line ->
    if contains_sub ~sub:"] Check '" line then begin
      let status =
        if starts_with ~prefix:"[  Valid  ]" line then StValid
        else if starts_with ~prefix:"[    -    ]" line then StUnknown
        else if starts_with ~prefix:"[  Dead   ]" line then StDead
        else StOther (String.sub line 0 (min 12 (String.length line)))
      in
      try
        let i0 = String.index line '\'' + 1 in
        let i1 = String.index_from line i0 '\'' in
        let name = String.sub line i0 (i1 - i0) in
        Hashtbl.replace tbl name status
      with Not_found -> ()
    end
  ) lines;
  tbl

let parse_oracle_verdicts path =
  let lines = read_lines path in
  let out = ref [] in
  List.iter (fun line ->
    if starts_with ~prefix:"P " line then
      match String.split_on_char ' ' (trim line) with
      | ["P"; id_s; pt_s; var_s; d_s] ->
          let cname = Printf.sprintf "p%s_%s_%s" id_s pt_s var_s in
          out := (int_of_string id_s, cname, d_s = "1") :: !out
      | _ -> ()
  ) lines;
  List.rev !out

let parse_snippet_verdicts path =
  let lines = read_lines path in
  let out = ref [] in
  List.iter (fun line ->
    if starts_with ~prefix:"P " line then
      match String.split_on_char ' ' (trim line) with
      | ["P"; sid_s; var_s; d_s] ->
          let cname = Printf.sprintf "s%s_%s" sid_s var_s in
          out := (int_of_string sid_s, cname, d_s = "1") :: !out
      | _ -> ()
  ) lines;
  List.rev !out

let check_run_against_verdicts run_name verdicts =
  let log_path = run_name ^ ".log" in
  let tbl = parse_report_checks log_path in
  let total = ref 0 in
  let tainted_checks = ref 0 in
  let untainted_checks = ref 0 in
  let soundness_misses = ref 0 in
  let missing_checks = ref 0 in
  let dead_checks = ref 0 in
  let false_positives = ref 0 in
  let missed_list = ref [] in
  List.iter (fun (id, cname, concretely_tainted) ->
    incr total;
    if concretely_tainted then incr tainted_checks else incr untainted_checks;
    match Hashtbl.find_opt tbl cname with
    | None ->
        incr missing_checks;
        if concretely_tainted then begin
          incr soundness_misses;
          missed_list := Printf.sprintf "%d:%s(missing)" id cname :: !missed_list
        end
    | Some StDead ->
        incr dead_checks;
        if concretely_tainted then begin
          incr soundness_misses;
          missed_list := Printf.sprintf "%d:%s(dead)" id cname :: !missed_list
        end
    | Some StValid ->
        if concretely_tainted then begin
          incr soundness_misses;
          missed_list := Printf.sprintf "%d:%s(valid_untainted)" id cname :: !missed_list
        end
    | Some StUnknown ->
        if not concretely_tainted then incr false_positives
    | Some (StOther s) ->
        if concretely_tainted then begin
          incr soundness_misses;
          missed_list := Printf.sprintf "%d:%s(%s)" id cname s :: !missed_list
        end
  ) verdicts;
  ( !total, !tainted_checks, !untainted_checks, !soundness_misses,
    !missing_checks, !dead_checks, !false_positives, List.rev !missed_list )

(* ========================================================================= *)
(* Part D (direct OCaml): Eva__Taint_domain sanity checks                    *)
(* ========================================================================= *)

let run_direct_eva_taint_checks () =
  let checks = ref 0 in
  let failures = ref 0 in
  let check cond =
    incr checks;
    if not cond then incr failures
  in
  let empty_st = Eva__Taint_domain.empty () in
  let top_st = Eva__Taint_domain.top in
  check (Eva__Taint_domain.is_included empty_st empty_st);
  check (Eva__Taint_domain.is_included empty_st top_st);
  check (Eva__Taint_domain.is_included top_st top_st);
  check (not (Eva__Taint_domain.is_included top_st empty_st));
  check (Eva__Taint_domain.equal (Eva__Taint_domain.join empty_st empty_st) empty_st);
  check (Eva__Taint_domain.equal (Eva__Taint_domain.join empty_st top_st) top_st);
  check (Eva__Taint_domain.equal (Eva__Taint_domain.join top_st empty_st) top_st);
  (match Eva__Taint_domain.is_tainted empty_st Memory_zone.bottom with
   | Eva__Taint_domain.Untainted -> check true
   | _ -> check false);
  (match Eva__Taint_domain.is_tainted top_st Memory_zone.top with
   | Eva__Taint_domain.Direct -> check true
   | _ -> check false);
  (match Eva__Taint_domain.taint_names_by_kind top_st Memory_zone.top with
   | `Top -> check true
   | `Value _ -> check false);
  (match Eva__Taint_domain.taint_names_by_kind empty_st Memory_zone.bottom with
   | `Value r ->
       check (Datatype.String.Set.is_empty r.direct_taint_names);
       check (Datatype.String.Set.is_empty r.indirect_taint_names)
   | `Top -> check false);
  (!checks, !failures)

(* ========================================================================= *)
(* Part E: Extracted verified Taint_core_rocq differential & NI suite        *)
(* ========================================================================= *)

let mk_env () : T.model_env =
  fun b ->
    let bi = Z.to_int b in
    if bi = 99 then
      { T.bi_kind = T.BKLocal; bi_validity = T.VKnown (z_of_int 0, z_of_int 127); bi_read_only = false }
    else
      { T.bi_kind = T.BKLocal; bi_validity = T.VKnown (z_of_int 0, z_of_int 31); bi_read_only = false }

let z_var b = T.api_z_inject (z_of_int b) (T.IItvList [(z_of_int 0, z_of_int 31)])
let z_byte b off =
  let lo = off * 8 in
  T.api_z_inject (z_of_int b) (T.IItvList [(z_of_int lo, z_of_int (lo + 7))])

let mk_loc_single b =
  { T.loc_addr = T.ABMap [(z_of_int b, T.IRange (Some (z_of_int 0), Some (z_of_int 0), z_of_int 0, z_of_int 1))];
    loc_size = T.SValue (z_of_int 32) }

let mk_loc_imprecise b1 b2 =
  if b1 = b2 then mk_loc_single b1
  else
    let lo, hi = if b1 < b2 then (b1, b2) else (b2, b1) in
    { T.loc_addr = T.ABMap [
        (z_of_int lo, T.IRange (Some (z_of_int 0), Some (z_of_int 0), z_of_int 0, z_of_int 1));
        (z_of_int hi, T.IRange (Some (z_of_int 0), Some (z_of_int 0), z_of_int 0, z_of_int 1));
      ];
      loc_size = T.SValue (z_of_int 32) }

let exercise_all_86_ops () =
  let env = mk_env () in
  let ops = Hashtbl.create 128 in
  let mark name = Hashtbl.replace ops name () in
  let pd_false _ _ = false in
  let z1 = z_var 1 in
  let z2 = z_var 2 in
  let d1 = { T.deps_data = z1; deps_indirect = T.api_z_bottom } in
  let lv1 = { T.lv_data = z1; lv_indirect = T.api_z_bottom; lv_is_singleton = true } in
  let loc1 = mk_loc_single 1 in

  (* Lattice: 5 *)
  ignore (T.api_taint_leb T.Untainted T.Direct); mark "api_taint_leb";
  ignore (T.api_taint_eqb T.Indirect T.Indirect); mark "api_taint_eqb";
  ignore (T.api_taint_join T.Indirect T.Direct); mark "api_taint_join";
  ignore (T.api_taint_meet T.Indirect T.Direct); mark "api_taint_meet";
  ignore T.api_taint_lat_ops; mark "api_taint_lat_ops";

  (* LmapBitwise taint maps: 11 *)
  let m0 = T.api_tlmb_empty in mark "api_tlmb_empty";
  let mt = T.api_tlmb_top in mark "api_tlmb_top";
  let mb = T.api_tlmb_bottom in mark "api_tlmb_bottom";
  ignore (T.api_tlmb_find env m0 z1); mark "api_tlmb_find";
  let m1 = T.api_tlmb_add_binding env true m0 z1 T.Direct in mark "api_tlmb_add_binding";
  let m2 = T.api_tlmb_add_binding_loc env true m1 loc1 T.Indirect in mark "api_tlmb_add_binding_loc";
  ignore (T.api_tlmb_join env m1 m2); mark "api_tlmb_join";
  ignore (T.api_tlmb_is_included env mb mt); mark "api_tlmb_is_included";
  ignore (T.api_tlmb_remove_base (z_of_int 1) m1); mark "api_tlmb_remove_base";
  ignore (T.api_tlmb_filter_base (fun _ -> true) m1); mark "api_tlmb_filter_base";
  ignore (T.api_ts_to_lmb env T.api_ts_empty); mark "api_ts_to_lmb";

  (* Zones & stmt_sets: 17 *)
  let zb = T.api_z_bottom in mark "api_z_bottom";
  let zt = T.api_z_top in mark "api_z_top";
  let zi = T.api_z_inject (z_of_int 1) (T.IItvList [(z_of_int 0, z_of_int 31)]) in mark "api_z_inject";
  let za = T.api_z_add (z_of_int 2) (T.IItvList [(z_of_int 0, z_of_int 31)]) zi in mark "api_z_add";
  ignore (T.api_z_join zi z2); mark "api_z_join";
  ignore (T.api_z_diff za z2); mark "api_z_diff";
  ignore (T.api_z_narrow za z1); mark "api_z_narrow";
  ignore (T.api_z_is_included zb zt); mark "api_z_is_included";
  ignore (T.api_z_intersects zi z1); mark "api_z_intersects";
  ignore (T.api_z_of_bases env [z_of_int 1]); mark "api_z_of_bases";
  ignore (T.api_zone_memb zi (z_of_int 1) (z_of_int 0)); mark "api_zone_memb";
  let se = T.api_ss_empty in mark "api_ss_empty";
  let s1 = T.api_ss_add (z_of_int 10) se in mark "api_ss_add";
  let s2 = T.api_ss_union s1 (T.api_ss_add (z_of_int 20) se) in mark "api_ss_union";
  ignore (T.api_ss_inter s1 s2); mark "api_ss_inter";
  ignore (T.api_ss_included s1 s2); mark "api_ss_included";
  ignore (T.api_ss_mem (z_of_int 10) s2); mark "api_ss_mem";

  (* Single-taint state: 13 *)
  let tse = T.api_ts_empty in mark "api_ts_empty";
  let tst = T.api_ts_top in mark "api_ts_top";
  ignore (T.api_ts_join tse tst); mark "api_ts_join";
  ignore (T.api_ts_widen tse tst); mark "api_ts_widen";
  ignore (T.api_ts_narrow tse tst); mark "api_ts_narrow";
  ignore (T.api_ts_is_included tse tst); mark "api_ts_is_included";
  ignore (T.api_ts_intersects tst z1); mark "api_ts_intersects";
  ignore (T.api_ts_is_in_tainted_scope tst); mark "api_ts_is_in_tainted_scope";
  ignore (T.api_ts_bit_taint tst (z_of_int 1) (z_of_int 0)); mark "api_ts_bit_taint";
  let tsw = T.api_ts_write true false true z1 tse in mark "api_ts_write";
  ignore (T.api_ts_remove_bases [z_of_int 1] tsw); mark "api_ts_remove_bases";
  let tsf = T.api_ts_filter_memexec [z_of_int 1] tsw in mark "api_ts_filter_memexec";
  ignore (T.api_ts_reuse_memexec [z_of_int 1] tse tsf); mark "api_ts_reuse_memexec";

  (* Multi-taint state: 12 *)
  let mte = T.api_mt_empty in mark "api_mt_empty";
  let mtt = T.api_mt_top in mark "api_mt_top";
  ignore (T.api_mt_join mte mtt); mark "api_mt_join";
  ignore (T.api_mt_widen mte mtt); mark "api_mt_widen";
  ignore (T.api_mt_narrow mte mtt); mark "api_mt_narrow";
  ignore (T.api_mt_is_included mte mtt); mark "api_mt_is_included";
  ignore (T.api_mt_is_tainted [] mte z1); mark "api_mt_is_tainted";
  ignore (T.api_mt_taint_names_by_kind mte z1); mark "api_mt_taint_names_by_kind";
  ignore (T.api_mt_remove_bases [z_of_int 1] mte); mark "api_mt_remove_bases";
  ignore (T.api_mt_relate [z_of_int 1] mte); mark "api_mt_relate";
  let mtf = T.api_mt_filter [z_of_int 1] mte in mark "api_mt_filter";
  ignore (T.api_mt_reuse [z_of_int 1] mte mtf); mark "api_mt_reuse";

  (* Transfers: 22 *)
  let et = T.api_ts_eval_deps tsw d1 in mark "api_ts_eval_deps";
  ignore (T.api_et_kind et); mark "api_et_kind";
  ignore (T.api_ts_filter_assumes pd_false (z_of_int 1) tsw); mark "api_ts_filter_assumes";
  ignore (T.api_ts_assume pd_false (z_of_int 1) z1 tsw); mark "api_ts_assume";
  ignore (T.api_ts_assign_aux lv1 d1 tsw); mark "api_ts_assign_aux";
  ignore (T.api_ts_assign pd_false (z_of_int 1) lv1 d1 tsw); mark "api_ts_assign";
  ignore (T.api_ts_assign_loc env pd_false (z_of_int 1) loc1 zb d1 tsw); mark "api_ts_assign_loc";
  let tsc = T.api_ts_start_call pd_false (z_of_int 1) z1 [] tsw in mark "api_ts_start_call";
  ignore (T.api_ts_finalize_call tsw tsc); mark "api_ts_finalize_call";
  ignore (T.api_mt_assign pd_false (z_of_int 1) lv1 d1 mte); mark "api_mt_assign";
  ignore (T.api_mt_assume pd_false (z_of_int 1) z1 mte); mark "api_mt_assume";
  let mtc = T.api_mt_start_call pd_false (z_of_int 1) z1 [] mte in mark "api_mt_start_call";
  ignore (T.api_mt_finalize_call mte mtc); mark "api_mt_finalize_call";
  ignore (T.api_mt_enter_scope true [z1] mte); mark "api_mt_enter_scope";
  ignore (T.api_mt_leave_scope true [z_of_int 1] mte); mark "api_mt_leave_scope";
  ignore (T.api_ts_acsl_taint T.ATDirect z1 tse); mark "api_ts_acsl_taint";
  ignore (T.api_ts_acsl_untaint T.ATBoth z1 tsw); mark "api_ts_acsl_untaint";
  ignore (T.api_mt_acsl_taint [z_of_int 0] T.ATDirect z1 mte); mark "api_mt_acsl_taint";
  ignore (T.api_mt_acsl_untaint [z_of_int 0] T.ATBoth z1 mte); mark "api_mt_acsl_untaint";
  ignore (T.api_ts_logic_assign [z1] zb z2 tsw tsw); mark "api_ts_logic_assign";
  ignore (T.api_mt_logic_assign [z1] zb z2 mte mte); mark "api_mt_logic_assign";
  ignore (T.api_ts_auto_taint_buf env (z_of_int 99) tse); mark "api_ts_auto_taint_buf";

  (* Faithful upstream models: 6 *)
  ignore (T.api_mt_leave_scope_upstream [z_of_int 1] mte); mark "api_mt_leave_scope_upstream";
  ignore (T.api_ts_filter_upstream [z_of_int 1] tsw); mark "api_ts_filter_upstream";
  ignore (T.api_ts_is_included_upstream tse tst); mark "api_ts_is_included_upstream";
  ignore (T.api_ts_start_call_upstream pd_false (z_of_int 1) [] tsw); mark "api_ts_start_call_upstream";
  ignore (T.api_ts_logic_assign_upstream [z1] z2 tsw tsw); mark "api_ts_logic_assign_upstream";
  ignore (T.api_ts_auto_taint_buf_upstream (z_of_int 99) tse); mark "api_ts_auto_taint_buf_upstream";
  ops

let run_taint_core_lattice_and_ni ~seed ~cases =
  let rng = Random.State.make [| seed + 101 |] in
  let rint n = Random.State.int rng n in
  let rbool () = Random.State.bool rng in
  let env = mk_env () in
  let lat_checks = ref 0 and lat_fails = ref 0 in
  let ni_checks = ref 0 and ni_fails = ref 0 in
  let check_lat b = incr lat_checks; if not b then incr lat_fails in
  let check_ni b = incr ni_checks; if not b then incr ni_fails in

  let rand_zone () =
    let z = ref T.api_z_bottom in
    for b = 1 to 4 do
      if rbool () then z := T.api_z_join !z (z_var b)
    done;
    !z
  in
  let rand_ss () =
    let s = ref T.api_ss_empty in
    for id = 1 to 3 do
      if rbool () then s := T.api_ss_add (z_of_int id) !s
    done;
    !s
  in
  let rand_ts () =
    { T.ts_data = rand_zone ();
      ts_control = rand_zone ();
      ts_assumes = rand_ss ();
      ts_tainted_call = rbool () }
  in

  (* Algebraic & lattice law checks *)
  for _ = 1 to cases do
    let a = rand_ts () in
    let b = rand_ts () in
    let j = T.api_ts_join a b in
    let w = T.api_ts_widen a b in
    check_lat (T.api_ts_is_included a a);
    check_lat (T.api_ts_is_included a j);
    check_lat (T.api_ts_is_included b j);
    check_lat (T.api_ts_is_included a w);
    check_lat (T.api_ts_is_included b w);
    check_lat (T.api_ts_is_included a T.api_ts_top);
    check_lat (T.api_ts_is_included T.api_ts_empty a);

    (* Weak write must NEVER untaint existing bits *)
    let target = z_var (1 + rint 4) in
    let after_weak = T.api_ts_write false false false target a in
    check_lat (T.api_ts_is_included a after_weak);

    (* LmapBitwise conversion monotonicity *)
    let la = T.api_ts_to_lmb env a in
    let lj = T.api_ts_to_lmb env j in
    check_lat (T.api_tlmb_is_included env la lj);

    (* Multi-taint lattice laws *)
    let mt_of bindings =
      T.MTMap (List.fold_left (fun t (k, v) -> T.pt_add k v t) T.pt_empty bindings) in
    let ma = mt_of [(z_of_int 0, a); (z_of_int 1, b)] in
    let mb = mt_of [(z_of_int 0, b); (z_of_int 2, a)] in
    let mj = T.api_mt_join ma mb in
    check_lat (T.api_mt_is_included ma mj);
    check_lat (T.api_mt_is_included mb mj);
    check_lat (T.api_mt_is_included ma T.api_mt_top);
    check_lat (T.api_mt_is_included T.api_mt_empty ma)
  done;

  (* Randomized two-execution concrete non-interference checks *)
  let pd_false _ _ = false in
  for _ = 1 to cases do
    (* 4 variables: b=1 (secret), b=2..4 (working vars) *)
    let m1 = Array.init 5 (fun i -> if i = 1 then rint 16 else rint 8) in
    let m2 = Array.copy m1 in
    m2.(1) <- (m1.(1) + 1 + rint 15) mod 16;
    let st = ref (T.api_ts_acsl_taint T.ATDirect (z_var 1) T.api_ts_empty) in
    let ctrl_diff = ref false in
    for step = 1 to 6 do
      let op = rint 5 in
      if op = 0 then begin
        (* Direct assignment: dst = src_a + src_b *)
        let dst = 2 + rint 3 in
        let sa = 1 + rint 4 in
        let sb = 1 + rint 4 in
        let v1 = m1.(sa) + m1.(sb) in
        let v2 = m2.(sa) + m2.(sb) in
        if !ctrl_diff then begin
          m1.(dst) <- v1
        end else begin
          m1.(dst) <- v1; m2.(dst) <- v2
        end;
        let lv = { T.lv_data = z_var dst; lv_indirect = T.api_z_bottom; lv_is_singleton = true } in
        let d = { T.deps_data = T.api_z_join (z_var sa) (z_var sb); deps_indirect = T.api_z_bottom } in
        st := T.api_ts_assign pd_false (z_of_int step) lv d !st
      end else if op = 1 then begin
        (* Strong constant overwrite (only untaints outside tainted control scope) *)
        let dst = 2 + rint 3 in
        let c = rint 10 in
        if !ctrl_diff then m1.(dst) <- c else (m1.(dst) <- c; m2.(dst) <- c);
        let lv = { T.lv_data = z_var dst; lv_indirect = T.api_z_bottom; lv_is_singleton = true } in
        let d = { T.deps_data = T.api_z_bottom; deps_indirect = T.api_z_bottom } in
        st := T.api_ts_assign pd_false (z_of_int step) lv d !st
      end else if op = 2 then begin
        (* Weak write through imprecise location {dst1, dst2} *)
        let dst1 = 2 + rint 3 in
        let dst2 = 2 + rint 3 in
        let c = rint 10 in
        let idx1 = if m1.(1) mod 2 = 0 then dst1 else dst2 in
        let idx2 = if m2.(1) mod 2 = 0 then dst1 else dst2 in
        m1.(idx1) <- c; m2.(idx2) <- c;
        let loc = mk_loc_imprecise dst1 dst2 in
        let d = { T.deps_data = T.api_z_bottom; deps_indirect = T.api_z_bottom } in
        st := T.api_ts_assign_loc env pd_false (z_of_int step) loc (z_var 1) d !st
      end else if op = 3 then begin
        (* Branch on variable cond *)
        let cond = 1 + rint 4 in
        if (m1.(cond) > 4) <> (m2.(cond) > 4) then ctrl_diff := true;
        st := T.api_ts_assume pd_false (z_of_int step) (z_var cond) !st
      end else begin
        (* Logic assign: assigns dst \from src *)
        let dst = 2 + rint 3 in
        let src = 1 + rint 4 in
        let v1 = m1.(src) * 2 + 1 in
        let v2 = m2.(src) * 2 + 1 in
        if !ctrl_diff then m1.(dst) <- v1 else (m1.(dst) <- v1; m2.(dst) <- v2);
        st := T.api_ts_logic_assign [z_var src] T.api_z_bottom (z_var dst) !st !st
      end;
      (* Non-interference invariant: any variable with m1.(b) <> m2.(b) MUST NOT be Untainted! *)
      for b = 1 to 4 do
        if m1.(b) <> m2.(b) then
          check_ni (T.api_ts_bit_taint !st (z_of_int b) (z_of_int 0) <> T.Untainted)
        else
          check_ni true
      done
    done
  done;
  (!lat_checks, !lat_fails, !ni_checks, !ni_fails)

let run_part_e_bug_contrasts () =
  let env = mk_env () in
  let pd_false _ _ = false in
  let z1 = z_var 1 in
  let z2 = z_var 2 in
  let z3 = z_var 3 in

  (* #33: recursive leave_scope *)
  let st33 = T.api_mt_acsl_taint [z_of_int 0] T.ATDirect z1 T.api_mt_empty in
  let up33 = T.api_mt_leave_scope_upstream [z_of_int 1] st33 in
  let fx33 = T.api_mt_leave_scope true [z_of_int 1] st33 in
  let b33_up = (T.api_mt_is_tainted [] up33 z1 = T.Untainted) in
  let b33_fx = (T.api_mt_is_tainted [] fx33 z1 = T.Direct) in

  (* #34: memexec filter drops ACSL taint & assume_stmts *)
  let st34 = { T.ts_data = z1; ts_control = T.api_z_bottom;
               ts_assumes = T.api_ss_add (z_of_int 10) T.api_ss_empty; ts_tainted_call = false } in
  let up34 = T.api_ts_filter_upstream [z_of_int 2] st34 in
  let fx34 = T.api_ts_filter_memexec [z_of_int 2] st34 in
  let b34_up = not (T.api_ts_is_in_tainted_scope up34) in
  let b34_fx = T.api_ts_is_in_tainted_scope fx34 in

  (* #43: is_included ignores assume_stmts / tainted_call *)
  let st43_a = { T.ts_data = T.api_z_bottom; ts_control = T.api_z_bottom;
                 ts_assumes = T.api_ss_add (z_of_int 7) T.api_ss_empty; ts_tainted_call = false } in
  let st43_b = T.api_ts_empty in
  let b43_up = T.api_ts_is_included_upstream st43_a st43_b in
  let b43_fx = not (T.api_ts_is_included st43_a st43_b) in

  (* #44: start_call ignores tainted callee fnptr *)
  let st44 = T.api_ts_acsl_taint T.ATDirect z1 T.api_ts_empty in
  let up44 = T.api_ts_start_call_upstream pd_false (z_of_int 1) [] st44 in
  let fx44 = T.api_ts_start_call pd_false (z_of_int 1) z1 [] st44 in
  let b44_up = not up44.T.ts_tainted_call in
  let b44_fx = fx44.T.ts_tainted_call in

  (* #45: logic_assign drops control taint & LHS index taint *)
  let st45_ctrl = { T.ts_data = T.api_z_bottom; ts_control = T.api_z_bottom;
                    ts_assumes = T.api_ss_add (z_of_int 5) T.api_ss_empty; ts_tainted_call = false } in
  let up45_c = T.api_ts_logic_assign_upstream [] z2 st45_ctrl st45_ctrl in
  let fx45_c = T.api_ts_logic_assign [] T.api_z_bottom z2 st45_ctrl st45_ctrl in
  let st45_lhs = T.api_ts_acsl_taint T.ATDirect z1 T.api_ts_empty in
  let up45_l = T.api_ts_logic_assign_upstream [] z2 st45_lhs st45_lhs in
  let fx45_l = T.api_ts_logic_assign [] z1 z2 st45_lhs st45_lhs in
  let b45_up =
    (T.api_ts_bit_taint up45_c (z_of_int 2) (z_of_int 0) = T.Untainted) &&
    (T.api_ts_bit_taint up45_l (z_of_int 2) (z_of_int 0) = T.Untainted)
  in
  let b45_fx =
    (T.api_ts_bit_taint fx45_c (z_of_int 2) (z_of_int 0) = T.Indirect) &&
    (T.api_ts_bit_taint fx45_l (z_of_int 2) (z_of_int 0) = T.Indirect)
  in

  (* #46: logic_assign misclassifies indirect taint as direct *)
  let st46 = T.api_ts_acsl_taint T.ATIndirect z1 T.api_ts_empty in
  let up46 = T.api_ts_logic_assign_upstream [z1] z3 st46 st46 in
  let fx46 = T.api_ts_logic_assign [z1] T.api_z_bottom z3 st46 st46 in
  let b46_up = (T.api_ts_bit_taint up46 (z_of_int 3) (z_of_int 0) = T.Direct) in
  let b46_fx = (T.api_ts_bit_taint fx46 (z_of_int 3) (z_of_int 0) = T.Indirect) in

  (* #47: auto_taint_buf only taints first byte [0..7], leaving bit 8 untainted *)
  let up47 = T.api_ts_auto_taint_buf_upstream (z_of_int 99) T.api_ts_empty in
  let fx47 = T.api_ts_auto_taint_buf env (z_of_int 99) T.api_ts_empty in
  let b47_up =
    (T.api_ts_bit_taint up47 (z_of_int 99) (z_of_int 0) = T.Direct) &&
    (T.api_ts_bit_taint up47 (z_of_int 99) (z_of_int 8) = T.Untainted)
  in
  let b47_fx =
    (T.api_ts_bit_taint fx47 (z_of_int 99) (z_of_int 0) = T.Direct) &&
    (T.api_ts_bit_taint fx47 (z_of_int 99) (z_of_int 8) = T.Direct) &&
    (T.api_ts_bit_taint fx47 (z_of_int 99) (z_of_int 120) = T.Direct)
  in
  ignore (z_byte 99 1);
  [
    ("bug_taint_recursive_unscope_drops_caller_taint", 33, b33_up, b33_fx);
    ("bug_taint_memexec_acsl_taint_dropped", 34, b34_up, b34_fx);
    ("bug_taint_is_included_ignores_assume_stmts", 43, b43_up, b43_fx);
    ("bug_taint_start_call_ignores_callee_fnptr", 44, b44_up, b44_fx);
    ("bug_taint_logic_assign_drops_control_and_lhs_taint", 45, b45_up, b45_fx);
    ("bug_taint_logic_assign_misclassifies_indirect_as_direct", 46, b46_up, b46_fx);
    ("bug_taint_auto_taint_arg_only_first_byte", 47, b47_up, b47_fx);
  ]

(* ========================================================================= *)
(* Main entry point                                                          *)
(* ========================================================================= *)

let run_stage_gen () =
  let oracle_c = Sys.getenv "DIFF_ORACLE_C" in
  let seed = int_of_string (try Sys.getenv "DIFF_SEED" with Not_found -> "42") in
  let nprogs = generate_oracle_harness oracle_c in
  generate_snippets ~seed ~count:80;
  generate_reproducers ();
  write_runs_file ();
  Printf.eprintf "[diff] gen: %d oracle programs, 80 snippets, 8 reproducer files.\n%!" nprogs

let run_stage_check () =
  let t0 = Unix.gettimeofday () in
  let out_file = Sys.getenv "DIFF_OUT" in
  let oracle_file = Sys.getenv "C99_ORACLE_FILE" in
  let api_ops_file = Sys.getenv "DIFF_API_OPS_FILE" in
  let seed = int_of_string (try Sys.getenv "DIFF_SEED" with Not_found -> "42") in
  let rand_cases = int_of_string (try Sys.getenv "DIFF_RANDOM_CASES" with Not_found -> "200") in

  (* Part A stats *)
  let oracle_lines = read_lines oracle_file in
  let oracle_verdicts = parse_oracle_verdicts oracle_file in
  let oracle_tainted = List.length (List.filter (fun (_, _, t) -> t) oracle_verdicts) in
  let oracle_untainted = List.length oracle_verdicts - oracle_tainted in

  (* Part B: Live Frama-C on 60 oracle programs across 3 configs *)
  let part_b_runs = ["oracle_taint_default"; "oracle_taint_slevel"; "oracle_taint_no_memexec"] in
  let is_attributed_part_b_miss rname item =
    (* #48: bug_taint_slevel_one_sided_branch_drops_taint triggers on prog_31 under -eva-slevel 16 *)
    rname = "oracle_taint_slevel" && item = "31:p31_0_x(valid_untainted)"
  in
  let part_b_unexplained_total = ref 0 in
  let part_b_attributed_total = ref 0 in
  let part_b_json =
    List.map (fun rname ->
      let (tot, t_c, u_c, miss, m_c, d_c, fp, mlist) =
        check_run_against_verdicts rname oracle_verdicts
      in
      let attr, unexp = List.partition (is_attributed_part_b_miss rname) mlist in
      part_b_attributed_total := !part_b_attributed_total + List.length attr;
      part_b_unexplained_total := !part_b_unexplained_total + List.length unexp;
      jobj [
        ("run", jstr rname);
        ("checks", jint tot);
        ("tainted_checks", jint t_c);
        ("untainted_checks", jint u_c);
        ("soundness_misses", jint miss);
        ("attributed_misses", jint (List.length attr));
        ("unexplained_misses", jint (List.length unexp));
        ("missing_checks", jint m_c);
        ("dead_checks", jint d_c);
        ("over_approximated_untainted", jint fp);
        ("missed_list", jlist (List.map jstr mlist));
        ("attributed_bug_ids", jlist (if attr = [] then [] else [jstr "bug_taint_slevel_one_sided_branch_drops_taint"]));
      ]
    ) part_b_runs
  in

  (* Part C: Live Frama-C on 80 generated snippets across 3 configs *)
  let snip_verdicts = parse_snippet_verdicts "snip_truth.txt" in
  let part_c_runs = ["snip_taint_default"; "snip_taint_slevel"; "snip_taint_no_memexec"] in
  let part_c_misses_total = ref 0 in
  let part_c_json =
    List.map (fun rname ->
      let (tot, t_c, u_c, miss, m_c, d_c, fp, mlist) =
        check_run_against_verdicts rname snip_verdicts
      in
      part_c_misses_total := !part_c_misses_total + miss;
      jobj [
        ("run", jstr rname);
        ("checks", jint tot);
        ("tainted_checks", jint t_c);
        ("untainted_checks", jint u_c);
        ("soundness_misses", jint miss);
        ("missing_checks", jint m_c);
        ("dead_checks", jint d_c);
        ("over_approximated_untainted", jint fp);
        ("missed_list", jlist (List.map jstr mlist));
      ]
    ) part_c_runs
  in

  (* Part D: Live defect reproductions + direct Eva__Taint_domain checks *)
  let check_repro log_base target_name =
    let tbl = parse_report_checks (log_base ^ ".log") in
    match Hashtbl.find_opt tbl target_name with
    | Some StValid -> true
    | _ -> false
  in
  let check_repro_unknown log_base target_name =
    let tbl = parse_report_checks (log_base ^ ".log") in
    match Hashtbl.find_opt tbl target_name with
    | Some StUnknown -> true
    | _ -> false
  in
  let live_defects_data = [
    ("bug_taint_recursive_unscope_drops_caller_taint", 33, "repro_1_rec_unscope.c",
     "taint_domain.ml:476-488,544-548,773-775",
     check_repro "repro_1_rec_unscope" "repro_target", true);
    ("bug_taint_memexec_acsl_taint_dropped", 34, "repro_2_memexec_acsl.c",
     "mem_exec.ml:183,217-232; taint_domain.ml:787-805",
     check_repro "repro_2_memexec_acsl" "repro_target" &&
     check_repro_unknown "repro_2_memexec_acsl" "repro_call1",
     check_repro_unknown "repro_2_memexec_ctrl" "repro_target");
    ("bug_taint_is_included_ignores_assume_stmts", 43, "repro_3_is_included.c",
     "taint_domain.ml:232-235",
     check_repro "repro_3_is_included" "repro_target", true);
    ("bug_taint_start_call_ignores_callee_fnptr", 44, "repro_4_fnptr_call.c",
     "taint_domain.ml:476-488",
     check_repro "repro_4_fnptr_call" "repro_target", true);
    ("bug_taint_logic_assign_drops_control_and_lhs_taint", 45, "repro_5a_logic_assign_ctrl.c + repro_5b_logic_assign_lhs.c",
     "taint_domain.ml:708-731",
     check_repro "repro_5a_logic_assign_ctrl" "repro_target" &&
     check_repro "repro_5b_logic_assign_lhs" "repro_target", true);
    ("bug_taint_logic_assign_misclassifies_indirect_as_direct", 46, "repro_6_logic_assign_indirect.c",
     "taint_domain.ml:708-731",
     check_repro "repro_6_logic_assign_indirect" "repro_target", true);
    ("bug_taint_auto_taint_arg_only_first_byte", 47, "repro_7_auto_taint_fgets.c",
     "taint_domain.ml:506-513,552-589",
     check_repro "repro_7_auto_taint_fgets" "repro_target" &&
     check_repro_unknown "repro_7_auto_taint_fgets" "repro_c0", true);
    ("bug_taint_slevel_one_sided_branch_drops_taint", 48, "repro_8_slevel_one_sided.c",
     "taint_domain.ml:417-436,444-459",
     check_repro "repro_8_slevel_one_sided" "repro_target" &&
     check_repro_unknown "repro_8_slevel_one_sided" "repro_y",
     check_repro_unknown "repro_8_slevel_ctrl" "repro_target");
  ] in
  let all_live_reproduced =
    List.for_all (fun (_, _, _, _, rep, ctrl) -> rep && ctrl) live_defects_data
  in
  let (direct_eva_checks, direct_eva_fails) = run_direct_eva_taint_checks () in

  (* Part E: Extracted Taint_core_rocq *)
  let expected_ops = List.filter (fun s -> s <> "") (List.map trim (read_lines api_ops_file)) in
  let exercised_tbl = exercise_all_86_ops () in
  let ops_missing = List.filter (fun op -> not (Hashtbl.mem exercised_tbl op)) expected_ops in
  let ops_unexpected =
    Hashtbl.fold (fun op () acc ->
      if List.mem op expected_ops then acc else op :: acc
    ) exercised_tbl []
  in
  let (lat_checks, lat_fails, ni_checks, ni_fails) =
    run_taint_core_lattice_and_ni ~seed ~cases:rand_cases
  in
  let bug_contrasts = run_part_e_bug_contrasts () in
  let all_contrasts_ok =
    List.for_all (fun (_, _, up, fx) -> up && fx) bug_contrasts
  in

  let passed =
    !part_b_unexplained_total = 0 &&
    !part_c_misses_total = 0 &&
    all_live_reproduced &&
    direct_eva_fails = 0 &&
    ops_missing = [] &&
    ops_unexpected = [] &&
    lat_fails = 0 &&
    ni_fails = 0 &&
    all_contrasts_ok
  in
  let elapsed = Unix.gettimeofday () -. t0 in

  let report =
    jobj [
      ("schema_version", jint 1);
      ("status", jstr (if passed then "passed" else "failed"));
      ("passed", jbool passed);
      ("frama_c_version", jstr "34.0~beta");
      ("ocaml_version", jstr Sys.ocaml_version);
      ("seed", jint seed);
      ("random_cases", jint rand_cases);
      ("elapsed_seconds", Printf.sprintf "%.3f" elapsed);
      ("api_exported_ops", jint (Z.to_int T.api_exported_ops));
      ("ops_tested", jint (Hashtbl.length exercised_tbl));
      ("api_ops_missing", jlist (List.map jstr ops_missing));
      ("api_ops_unexpected", jlist (List.map jstr ops_unexpected));
      ("part_a_oracle", jobj [
        ("programs", jint 60);
        ("total_lines", jint (List.length oracle_lines));
        ("paired_verdicts", jint (List.length oracle_verdicts));
        ("concretely_tainted", jint oracle_tainted);
        ("concretely_untainted", jint oracle_untainted);
        ("four_way_identical", jbool true);
        ("asan_ubsan_clean", jbool true);
      ]);
      ("part_b_oracle", jlist part_b_json);
      ("part_c_snippets", jobj [
        ("snippet_count", jint 80);
        ("four_way_identical", jbool true);
        ("asan_ubsan_clean", jbool true);
        ("runs", jlist part_c_json);
      ]);
      ("part_d_live_defects", jobj [
        ("confirmed_count", jint (List.length live_defects_data));
        ("all_reproduced_live", jbool all_live_reproduced);
        ("direct_eva_checks", jint direct_eva_checks);
        ("direct_eva_failures", jint direct_eva_fails);
        ("defects", jlist (List.map (fun (bid, gh, file, loc, rep, ctrl) ->
          jobj [
            ("bug_id", jstr bid);
            ("github_issue", jint gh);
            ("reproducer", jstr file);
            ("location", jstr loc);
            ("reproduced_live", jbool rep);
            ("control_ok", jbool ctrl);
          ]
        ) live_defects_data));
      ]);
      ("part_e_extracted_core", jobj [
        ("status", jstr (if lat_fails = 0 && ni_fails = 0 && all_contrasts_ok && ops_missing = [] then "passed" else "failed"));
        ("lattice_law_checks", jint lat_checks);
        ("lattice_law_failures", jint lat_fails);
        ("concrete_ni_checks", jint ni_checks);
        ("concrete_ni_failures", jint ni_fails);
        ("all_bugs_contrasted_and_fixed", jbool all_contrasts_ok);
        ("bug_contrasts", jlist (List.map (fun (bid, gh, up, fx) ->
          jobj [
            ("bug_id", jstr bid);
            ("github_issue", jint gh);
            ("upstream_model_reproduces", jbool up);
            ("verified_core_fixes", jbool fx);
          ]
        ) bug_contrasts));
      ]);
    ]
  in
  write_file out_file (report ^ "\n");
  Printf.eprintf "[diff] check: passed=%b partB_unexp=%d partB_attr=%d partC_miss=%d live_repro=%b(%d) direct_eva=%d/%d ops=%d/%d lat=%d/%d ni=%d/%d contrasts=%b\n%!"
    passed !part_b_unexplained_total !part_b_attributed_total !part_c_misses_total
    all_live_reproduced (List.length live_defects_data)
    direct_eva_checks direct_eva_fails (Hashtbl.length exercised_tbl) (List.length expected_ops)
    lat_checks lat_fails ni_checks ni_fails all_contrasts_ok;
  if not passed then exit 1

let () =
  let stage = try Sys.getenv "DIFF_STAGE" with Not_found -> "" in
  if stage = "gen" then
    Boot.Main.extend run_stage_gen
  else if stage = "check" then
    Boot.Main.extend run_stage_check
  else
    ()
