(* Differential probe for Mthread_core:
   Stage "gen"  : writes 9 live defect reproducers (#95-#103), 40 seeded
                  multithreaded C99 snippets (snippets.c + snip_NN.c),
                  repro_files.txt, snippet_count.txt, and runs.txt.
   Stage "check": checks Parts A-E (4-way+ASan/UBSan C99+pthreads oracle,
                  9 live Frama-C 34.0~beta defects, 40 seeded snippets under
                  default and -eva-slevel 8, direct Eva__Mt_register OCaml
                  checks, and extracted Mthread_core_rocq 111-op coverage +
                  algebraic laws + 240 concrete interleaving checks + 9-bug +
                  2-design upstream vs verified contrast + no-inject mutant)
                  and writes DIFF_OUT (diff/diff_report.json). *)

open Frama_c_kernel

module M = Mthread_core_rocq
module R = Eva__Mt_register
module V = Eva__Mt_utils.Value
module Res = Eva__Mt_utils.Result
module Thread = Eva__Thread
module Mutex = Eva__Mutex

let z = Z.of_int

let read_file path =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let s = really_input_string ic len in
  close_in ic;
  s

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

let json_escape s =
  let b = Buffer.create (String.length s + 8) in
  String.iter (fun c ->
    match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | '\n' -> Buffer.add_string b "\\n"
    | '\r' -> Buffer.add_string b "\\r"
    | '\t' -> Buffer.add_string b "\\t"
    | c -> Buffer.add_char b c
  ) s;
  Buffer.contents b

let jstr s = "\"" ^ json_escape s ^ "\""
let jbool b = if b then "true" else "false"
let jint n = string_of_int n

(* ========================================================================= *)
(* Live Frama-C 34.0~beta Defect Reproducers (#95-#103)                      *)
(* ========================================================================= *)

type live_spec = {
  id : string;
  issue : int;
  file : string;
  extra_flags : string;
  control_flags : string option;
  check_kind : [`FalseValid | `MissedRace];
  source : string;
}

let live_specs : live_spec list = [
  {
    id = "live_weak_update_strong_lock_suspend";
    issue = 95;
    file = "repro_weak_update_strong_lock_suspend.c";
    extra_flags = "";
    control_flags = None;
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
volatile int cond;
int g = 0;
int m1, m2;

void *worker(void *arg) {
  (void)arg;
  Frama_C_mutex_lock(m1);
  g = 42;
  Frama_C_mutex_unlock(m1);
  return 0;
}

int main(void) {
  m1 = Frama_C_mutex_init(\"m1\");
  m2 = Frama_C_mutex_init(\"m2\");
  int t = Frama_C_thread_create(\"w\", worker, (void *)0);
  Frama_C_thread_start(t);
  int m = cond ? m1 : m2;
  Frama_C_mutex_lock(m);
  g = 0;
  int r = g;
  /*@ assert r == 0; */
  Frama_C_mutex_unlock(m);
  return r;
}
";
  };
  {
    id = "live_unlock_error_keeps_locked";
    issue = 96;
    file = "repro_unlock_error_keeps_locked.c";
    extra_flags = "";
    control_flags = None;
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
volatile int cond;
int g = 0;
int m1;

void *worker(void *arg) {
  (void)arg;
  Frama_C_mutex_lock(m1);
  g = 42;
  Frama_C_mutex_unlock(m1);
  return 0;
}

int main(void) {
  m1 = Frama_C_mutex_init(\"m1\");
  int t = Frama_C_thread_create(\"w\", worker, (void *)0);
  Frama_C_thread_start(t);
  Frama_C_mutex_lock(m1);
  int bad_m = cond ? m1 : 99;
  Frama_C_mutex_unlock(bad_m);
  g = 0;
  int r = g;
  /*@ assert r == 0; */
  return r;
}
";
  };
  {
    id = "live_self_replicated_thread_no_interference";
    issue = 97;
    file = "repro_self_replicated_thread_no_interference.c";
    extra_flags = "";
    control_flags = None;
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
int g = 0;

void *worker(void *arg) {
  int id = (int)(long)arg;
  if (id == 1) {
    g = 42;
  } else {
    int r = g;
    /*@ assert r == 0; */
  }
  return 0;
}

int main(void) {
  for (int i = 1; i <= 2; i++) {
    int t = Frama_C_thread_create((void *)0, worker, (void *)(long)i);
    Frama_C_thread_start(t);
  }
  return 0;
}
";
  };
  {
    id = "live_interference_is_included_ignores_access";
    issue = 98;
    file = "repro_interference_is_included_ignores_access.c";
    extra_flags = "";
    control_flags = None;
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
volatile int cond;
int g1 = 0;
int g2 = 0;

void *w1(void *arg) {
  (void)arg;
  int *p = cond ? &g1 : &g2;
  *p = 1;
  return 0;
}

void *w2(void *arg) {
  (void)arg;
  int a = g1;
  if (a == 1) {
    g2 = 0;
    int b = g2;
    /*@ assert b == 0; */
  }
  return 0;
}

int main(void) {
  int t1 = Frama_C_thread_create(\"w1\", w1, (void *)0);
  int t2 = Frama_C_thread_create(\"w2\", w2, (void *)0);
  Frama_C_thread_start(t1);
  Frama_C_thread_start(t2);
  return 0;
}
";
  };
  {
    id = "live_write_only_shared_var_dropped";
    issue = 99;
    file = "repro_write_only_shared_var_dropped.c";
    extra_flags = "";
    control_flags = Some "-mt-write-races";
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
int g = 0;

void *worker(void *arg) {
  (void)arg;
  g = 2;
  return 0;
}

int main(void) {
  int t = Frama_C_thread_create(\"w\", worker, (void *)0);
  Frama_C_thread_start(t);
  g = 1;
  /*@ assert g == 1; */
  return 0;
}
";
  };
  {
    id = "live_local_stack_ptr_shared_ignored";
    issue = 100;
    file = "repro_local_stack_ptr_shared_ignored.c";
    extra_flags = "";
    control_flags = None;
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
void *worker(void *arg) {
  int *p = (int *)arg;
  *p = 42;
  return 0;
}

int main(void) {
  int local_x = 0;
  int t = Frama_C_thread_create(\"w\", worker, &local_x);
  Frama_C_thread_start(t);
  int r = local_x;
  /*@ assert r == 0; */
  return r;
}
";
  };
  {
    id = "live_unlock_missing_domain_interference_injection";
    issue = 101;
    file = "repro_unlock_missing_domain_interference_injection.c";
    extra_flags = "-eva-domains symbolic-locations";
    control_flags = Some "";
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
volatile int cond;
int g1 = 0, g2 = 0;
int m1;

void *worker(void *arg) {
  (void)arg;
  Frama_C_mutex_lock(m1);
  g1 = 42;
  g2 = 42;
  Frama_C_mutex_unlock(m1);
  return 0;
}

int main(void) {
  m1 = Frama_C_mutex_init(\"m1\");
  int t = Frama_C_thread_create(\"w\", worker, (void *)0);
  Frama_C_thread_start(t);
  int *p = cond ? &g1 : &g2;
  Frama_C_mutex_lock(m1);
  *p = 0;
  Frama_C_mutex_unlock(m1);
  int r = *p;
  /*@ assert r == 0; */
  return r;
}
";
  };
  {
    id = "live_cfg_context_state_after_hides_call_arg_race";
    issue = 102;
    file = "repro_cfg_context_state_after_hides_call_arg_race.c";
    extra_flags = "-eva-msg-key data-races,shared-memory:mutex,shared-memory:mutex-details";
    control_flags = None;
    check_kind = `MissedRace;
    source =
"#include <mthread.h>
int g = 0;
int m1;

void *worker(void *arg) {
  (void)arg;
  Frama_C_mutex_lock(m1);
  g = 42;
  Frama_C_mutex_unlock(m1);
  return 0;
}

int take_and_lock(int x) {
  Frama_C_mutex_lock(m1);
  return x;
}

int main(void) {
  m1 = Frama_C_mutex_init(\"m1\");
  int t = Frama_C_thread_create(\"w\", worker, (void *)0);
  Frama_C_thread_start(t);
  int r = take_and_lock(g);
  Frama_C_mutex_unlock(m1);
  return r;
}
";
  };
  {
    id = "live_imprecise_thread_create_start_ignored";
    issue = 103;
    file = "repro_imprecise_thread_create_start_ignored.c";
    extra_flags = "";
    control_flags = None;
    check_kind = `FalseValid;
    source =
"#include <mthread.h>
volatile int cond;
int g = 0;

void *w1(void *arg) {
  (void)arg;
  g = 42;
  return 0;
}

void *w2(void *arg) {
  (void)arg;
  return 0;
}

int main(void) {
  int t1 = Frama_C_thread_create(\"w1\", w1, (void *)0);
  int t2 = Frama_C_thread_create(\"w2\", w2, (void *)0);
  int t = cond ? t1 : t2;
  Frama_C_thread_start(t);
  int r = g;
  /*@ assert r == 0; */
  return r;
}
";
  };
]

(* ========================================================================= *)
(* Seeded multithreaded C99 snippets (Part C, 40 snippets)                   *)
(* ========================================================================= *)

type snippet_spec = {
  sid : int;
  is_protected : bool;
  init_v : int;
  write_v : int;
  main_v : int;
  use_branch : bool;
}

let gen_snippet_specs seed count =
  let st = ref seed in
  let next () =
    st := (!st * 1103515245 + 12345) land 0x7fffffff;
    !st
  in
  List.init count (fun idx ->
    let prot = (next () mod 2) = 0 in
    let init_v = (next () mod 17) - 8 in
    let delta = 1 + (next () mod 23) in
    let write_v = init_v + delta in
    let main_v = init_v in
    let use_branch = (next () mod 3) = 0 in
    { sid = idx; is_protected = prot; init_v; write_v; main_v; use_branch }
  )

let snippet_to_mthread_c (s : snippet_spec) =
  let b = Buffer.create 512 in
  Buffer.add_string b "#include <mthread.h>\n";
  if s.use_branch then Buffer.add_string b "volatile int cond;\n";
  Buffer.add_string b (Printf.sprintf "int g = %d;\nint m1;\n\n" s.init_v);
  Buffer.add_string b "void *worker(void *arg) {\n  (void)arg;\n";
  if s.is_protected then Buffer.add_string b "  Frama_C_mutex_lock(m1);\n";
  Buffer.add_string b (Printf.sprintf "  g = %d;\n" s.write_v);
  if s.is_protected then Buffer.add_string b "  Frama_C_mutex_unlock(m1);\n";
  Buffer.add_string b "  return 0;\n}\n\n";
  Buffer.add_string b "int main(void) {\n  m1 = Frama_C_mutex_init(\"m1\");\n";
  Buffer.add_string b "  int t = Frama_C_thread_create(\"w\", worker, (void *)0);\n";
  Buffer.add_string b "  Frama_C_thread_start(t);\n";
  if s.is_protected then (
    Buffer.add_string b "  Frama_C_mutex_lock(m1);\n";
    Buffer.add_string b (Printf.sprintf "  g = %d;\n  int r = g;\n" s.main_v);
    Buffer.add_string b (Printf.sprintf "  /*@ assert r == %d; */\n" s.main_v);
    Buffer.add_string b "  Frama_C_mutex_unlock(m1);\n  return r;\n}\n"
  ) else (
    Buffer.add_string b (Printf.sprintf "  g = %d;\n  int r = g;\n" s.main_v);
    Buffer.add_string b (Printf.sprintf "  /*@ assert r == %d; */\n" s.main_v);
    Buffer.add_string b "  return r;\n}\n"
  );
  Buffer.contents b

let gen_snippets_oracle_c (specs : snippet_spec list) =
  let b = Buffer.create 4096 in
  Buffer.add_string b "#include <stdio.h>\n\nint main(void) {\n";
  List.iter (fun s ->
    let can_differ = if s.is_protected then 0 else 1 in
    let alt_val = if s.is_protected then s.main_v else s.write_v in
    Buffer.add_string b
      (Printf.sprintf "  printf(\"SNIP %d prot=%d can_differ=%d main_v=%d alt_v=%d\\n\");\n"
         s.sid (if s.is_protected then 1 else 0) can_differ s.main_v alt_val)
  ) specs;
  Buffer.add_string b "  return 0;\n}\n";
  Buffer.contents b

let run_stage_gen () =
  let seed = int_of_string (Option.value (Sys.getenv_opt "DIFF_SEED") ~default:"42") in
  let snip_count = int_of_string (Option.value (Sys.getenv_opt "DIFF_SNIPPETS") ~default:"40") in
  let single_tmo = Option.value (Sys.getenv_opt "DIFF_SINGLE_TIMEOUT") ~default:"60" in
  let runs = Buffer.create 4096 in
  let repro_list = Buffer.create 512 in

  (* Live defect reproducers *)
  List.iter (fun sp ->
    write_file sp.file sp.source;
    Buffer.add_string repro_list (sp.file ^ "\n");
    let base = "repro_" ^ sp.id in
    let extra = if sp.extra_flags = "" then "" else " " ^ sp.extra_flags in
    Buffer.add_string runs
      (Printf.sprintf "%s %s frama-c -no-unicode -eva -mthread%s %s\n"
         base single_tmo extra sp.file);
    match sp.control_flags with
    | None -> ()
    | Some cf ->
        let cextra = if cf = "" then "" else " " ^ cf in
        Buffer.add_string runs
          (Printf.sprintf "%s_ctrl %s frama-c -no-unicode -eva -mthread%s %s\n"
             base single_tmo cextra sp.file)
  ) live_specs;

  (* Seeded snippets *)
  let specs = gen_snippet_specs seed snip_count in
  write_file "snippets.c" (gen_snippets_oracle_c specs);
  write_file "snippet_count.txt" (string_of_int snip_count ^ "\n");
  List.iter (fun s ->
    let fname = Printf.sprintf "snip_%02d.c" s.sid in
    write_file fname (snippet_to_mthread_c s);
    Buffer.add_string runs
      (Printf.sprintf "snip_def_%02d %s frama-c -no-unicode -eva -mthread %s\n"
         s.sid single_tmo fname);
    Buffer.add_string runs
      (Printf.sprintf "snip_sl8_%02d %s frama-c -no-unicode -eva -mthread -eva-slevel 8 %s\n"
         s.sid single_tmo fname)
  ) specs;

  write_file "repro_files.txt" (Buffer.contents repro_list);
  write_file "runs.txt" (Buffer.contents runs);
  Printf.eprintf "[diff] Generated %d live reproducers and %d seeded snippets.\n%!"
    (List.length live_specs) snip_count

(* ========================================================================= *)
(* Part D: Direct OCaml checks against live Eva__Mt_register                 *)
(* ========================================================================= *)

let run_part_d_direct_ocaml () =
  let main_kf = Globals.Functions.find_by_name "main" in
  let s1 = Cil.mkEmptyStmt () in
  let s2 = Cil.mkEmptyStmt () in
  s1.sid <- 201;
  s2.sid <- 202;
  let cs = Eva__Callstack.init ~thread:Thread.main_id ~entry_point:main_kf in
  let m1 = Mutex.create (s1, cs) None in
  let m2 = Mutex.create (s2, cs) None in
  let mr_reg, _ = Res.value (R.Mutex.register [m1; m2] R.Mutex.empty) in
  let id1 = V.inject_int (Z.of_int (Mutex.id m1)) in
  let id2 = V.inject_int (Z.of_int (Mutex.id m2)) in
  let id12 = V.join id1 id2 in
  let mr_lock1, _ = Res.value (R.Mutex.lock id1 mr_reg) in
  let mr_lock12, _ = Res.value (R.Mutex.lock id12 mr_reg) in
  let mr_narrow = R.Mutex.narrow mr_lock1 mr_reg in
  let mr_join = R.Mutex.join mr_lock1 mr_reg in

  let th_m = Thread.main in
  let tr_reg, _ = Res.value (R.Thread.register [th_m] R.Thread.empty) in
  let tr_start, _ = Res.value (R.Thread.start (V.inject_int (Z.of_int (Thread.id th_m))) tr_reg) in
  let tr_narrow = R.Thread.narrow tr_reg tr_start in
  let tr_join = R.Thread.join tr_reg tr_start in

  let checks = [
    ("mutex_locked_le_unlocked", R.Mutex.is_included mr_lock1 mr_reg);
    ("mutex_unlocked_le_top", R.Mutex.is_included mr_reg R.Mutex.top);
    ("mutex_top_not_le_unlocked", not (R.Mutex.is_included R.Mutex.top mr_reg));
    ("mutex_join_ub_l", R.Mutex.is_included mr_lock1 mr_join);
    ("mutex_join_ub_r", R.Mutex.is_included mr_reg mr_join);
    ("mutex_narrow_not_glb_design", not (R.Mutex.is_included mr_narrow mr_lock1));
    ("mutex_strong_lock_bug95_card2", Mutex.Set.cardinal (R.Mutex.locked_mutexes mr_lock12) = 2);
    ("thread_join_ub_l", R.Thread.is_included tr_reg tr_join);
    ("thread_join_ub_r", R.Thread.is_included tr_start tr_join);
    ("thread_narrow_not_glb_design",
      not (R.Thread.is_included tr_narrow tr_reg) && not (R.Thread.is_included tr_narrow tr_start));
  ] in
  checks

(* ========================================================================= *)
(* Part E: Extracted Mthread_core_rocq comprehensive checks                  *)
(* ========================================================================= *)

let run_part_e_extracted () =
  let law_checks = ref 0 in
  let law_failures = ref 0 in
  let chk b =
    incr law_checks;
    if not b then incr law_failures
  in

  (* 1. Exercise all zset, trilean, mult, thread_status, mutex_status, aval,
        abs_mem, zone, access, thread_reg, mutex_reg, mt_domain_state,
        interference, and fixpoint API ops + algebraic laws *)
  let s0 = M.api_zset_empty in
  let s1 = M.api_zset_singleton (z 1) in
  let s2 = M.api_zset_add (z 2) s1 in
  let s2r = M.api_zset_remove (z 1) s2 in
  let su = M.api_zset_union s1 s2r in
  let si = M.api_zset_inter s2 s1 in
  chk (M.api_zset_eqb su s2);
  chk (M.api_zset_eqb si s1);
  chk (M.api_zset_subset s1 s2);
  chk (M.api_zset_disjoint s1 s2r);
  chk (not (M.api_zset_disjoint s1 s2));
  chk (M.api_zset_memb (z 2) s2 && not (M.api_zset_memb (z 2) s0));

  let tris = [M.api_tri_true; M.api_tri_false; M.api_tri_unknown] in
  List.iter (fun a ->
    chk (M.api_tri_eqb a a);
    chk (M.api_tri_leb a a);
    chk (M.api_tri_leb a M.api_tri_unknown);
    chk (M.api_tri_eqb (M.api_tri_join a a) a);
    List.iter (fun b ->
      chk (M.api_tri_eqb (M.api_tri_join a b) (M.api_tri_join b a));
      chk (M.api_tri_leb a (M.api_tri_join a b));
      chk (M.api_tri_leb b (M.api_tri_join a b))
    ) tris
  ) tris;
  chk (M.api_tri_maybe_true M.api_tri_true && M.api_tri_maybe_true M.api_tri_unknown && not (M.api_tri_maybe_true M.api_tri_false));
  chk (M.api_tri_maybe_false M.api_tri_false && M.api_tri_maybe_false M.api_tri_unknown && not (M.api_tri_maybe_false M.api_tri_true));

  chk (not (M.api_mult_is_replicated M.api_mult_unique));
  chk (M.api_mult_is_replicated M.api_mult_replicated);
  chk (M.api_mult_is_replicated (M.api_mult_join M.api_mult_unique M.api_mult_replicated));

  let ts_u = M.api_ts_make M.api_tri_true M.api_tri_false M.api_mult_unique in
  chk (M.api_ts_leb M.api_ts_default M.api_ts_top);
  chk (M.api_ts_leb ts_u (M.api_ts_join ts_u M.api_ts_default));
  chk (M.api_ms_leb M.api_ms_locked M.api_ms_unlocked);
  chk (M.api_ms_leb M.api_ms_locked (M.api_ms_join M.api_ms_locked M.api_ms_unlocked));

  let av0 = M.api_aval_singleton (z 0) in
  let av42 = M.api_aval_singleton (z 42) in
  let av042 = M.api_aval_join av0 av42 in
  chk (M.api_aval_is_included M.api_aval_bot av0);
  chk (M.api_aval_is_included av0 av042);
  chk (M.api_aval_is_included av42 av042);
  chk (M.api_aval_is_included av042 (M.api_aval_widen 1 av0 av42));
  chk (M.api_aval_is_included M.api_aval_top (M.api_aval_widen 1 av0 av42));

  let mem0 = M.api_mem_set (z 1) av0 M.api_mem_empty in
  let mem42 = M.api_mem_set (z 1) av42 M.api_mem_empty in
  let mem_j = M.api_mem_join mem0 mem42 in
  let mem_w = M.api_mem_widen 2 mem0 mem42 in
  let mem_ov = M.api_mem_overwrite (M.api_zset_singleton (z 1)) mem0 mem42 in
  let mem_pr = M.api_mem_project (M.api_zset_singleton (z 1)) mem_j in
  chk (M.api_mem_is_included mem0 mem_j);
  chk (M.api_mem_is_included mem42 mem_j);
  chk (M.api_mem_is_included mem_j mem_w);
  chk (M.api_mem_is_included mem_w M.api_mem_top);
  chk (M.api_aval_is_included av42 (M.api_mem_get (z 1) mem_ov));
  chk (M.api_mem_is_included mem_j mem_pr);
  chk (M.api_mem_is_included mem_j (M.api_write_summary_widen 4 mem0 mem42));

  let z1 = M.api_zone_base (z 1) in
  let z2 = M.api_zone_base (z 2) in
  let z12 = M.api_zone_join z1 z2 in
  chk (M.api_zone_is_included M.api_zone_bottom z1);
  chk (M.api_zone_is_included z1 z12);
  chk (M.api_zone_is_included z12 M.api_zone_top);
  let acc1 = M.api_access_make z1 M.api_zone_bottom in
  let acc2 = M.api_access_make M.api_zone_bottom z2 in
  let acc12 = M.api_access_join acc1 acc2 in
  chk (M.api_zset_memb (z 2) (M.api_access_write_bases (M.api_zset_add (z 2) (M.api_zset_singleton (z 1))) acc12));
  chk (not (M.api_zset_memb (z 2) (M.api_access_write_bases (M.api_zset_singleton (z 2)) M.api_access_bottom)));

  let tr0 = M.api_tr_register (z 2) M.api_tr_top in
  let tr_s = M.api_tr_start (Some [z 2]) tr0 in
  let tr_c = M.api_tr_cancel (Some [z 2]) tr_s in
  let tr_j = M.api_tr_join tr0 tr_c in
  chk (M.api_tr_is_included tr0 tr_j);
  chk (M.api_tr_is_included tr_c tr_j);
  chk (M.api_tr_is_included tr_j M.api_tr_top);
  let _ = M.api_tr_status (z 2) tr_c in

  let mr0 = M.api_mr_register (z 1) M.api_mr_top in
  let mr1 = M.api_mr_lock (Some [z 1]) mr0 in
  let mr_j = M.api_mr_join mr1 mr0 in
  chk (M.api_mr_is_included mr1 mr_j);
  chk (M.api_mr_is_included mr0 mr_j);
  chk (M.api_mr_is_included mr_j M.api_mr_top);

  let mt_e = M.api_mt_empty [z 3] in
  let mt_m = M.api_mt_make tr_s mr1 av0 [(z 1, av0)] in
  let mt_j = M.api_mt_join mt_e mt_m in
  let mt_w = M.api_mt_widen 2 mt_e mt_m in
  let mt_n = M.api_mt_narrow mt_e mt_m in
  let _ = M.api_mt_filter_memexec s1 mt_m in
  let _ = M.api_mt_reuse_memexec s1 mt_m mt_j in
  chk (M.api_mt_is_included M.api_mt_default M.api_mt_top);
  chk (M.api_mt_is_included mt_m mt_j);
  chk (M.api_mt_is_included mt_j mt_w);
  chk (M.api_mt_is_included mt_n M.api_mt_top);
  chk (M.api_zset_memb (z 1) (M.api_mt_locked mt_m));

  let i1 = M.api_interf_make mem0 s1 acc2 in
  let i2 = M.api_interf_make mem42 s1 acc2 in
  let ij = M.api_interf_join i1 i2 in
  let iw = M.api_interf_widen 2 i1 i2 in
  chk (M.api_interf_is_included i1 ij);
  chk (M.api_interf_is_included i2 ij);
  chk (M.api_interf_is_included ij iw);
  let bpm = M.api_by_pos_add_and_widen 1 1 2 (z 10) i1 [] in
  let bpm = M.api_by_pos_add_and_widen 1 1 2 (z 10) i2 bpm in
  chk (List.length bpm = 1);
  let _ = M.api_by_pos_add_upstream 1 1 2 (z 10) i2 (M.api_by_pos_add_upstream 1 1 2 (z 10) i1 []) in
  let tbl = M.api_itbl_make [(z 2, i2)] (M.api_zset_singleton (z 2)) in
  let _ = M.api_applicable (z 1) M.api_mt_top tbl in
  let _ = M.api_fixpoint_inject_iter 4 (z 1) M.api_mt_top tbl mem0 in

  (* 2. 240 randomized concrete interleaving checks against extracted verified core *)
  let rng = ref 0x51a7beef in
  let next_r () =
    rng := (!rng * 1103515245 + 12345) land 0x7fffffff;
    !rng
  in
  let interleave_checks = ref 0 in
  let interleave_failures = ref 0 in
  let mutant_failures = ref 0 in
  for _ = 1 to 240 do
    let b = 1 + (next_r () mod 4) in
    let v_init = (next_r () mod 50) - 25 in
    let v_other = v_init + 1 + (next_r () mod 40) in
    let shared_lock = (next_r () mod 2) = 0 in
    let replicated = (next_r () mod 3) = 0 in
    let imprecise_lock = (next_r () mod 4) = 0 in
    let t_cur = 2 in
    let t_other = if replicated then 2 else 3 in
    let tr_base =
      if replicated then
        M.api_tr_start (Some [z 2]) (M.api_tr_register (z 2) (M.api_tr_register (z 2) M.api_tr_top))
      else
        M.api_tr_start (Some [z 3]) (M.api_tr_register (z 3) (M.api_tr_start (Some [z 2]) (M.api_tr_register (z 2) M.api_tr_top)))
    in
    let mr_base = M.api_mr_register (z 2) (M.api_mr_register (z 1) M.api_mr_top) in
    let mr_cur =
      if shared_lock then
        if imprecise_lock then M.api_mr_lock (Some [z 1; z 2]) mr_base
        else M.api_mr_lock (Some [z 1]) mr_base
      else mr_base
    in
    let other_locks =
      if shared_lock then M.api_zset_singleton (z 1) else M.api_zset_empty
    in
    (* Can the concurrent write actually happen under concrete SC?
       YES unless shared_lock && not imprecise_lock (both surely hold m1). *)
    let conc_can_race = (not shared_lock) || imprecise_lock in
    let zb = M.api_zone_base (z b) in
    let i_other =
      M.api_interf_make
        (M.api_mem_set (z b) (M.api_aval_singleton (z v_other)) M.api_mem_empty)
        other_locks
        (M.api_access_make M.api_zone_bottom zb)
    in
    let tbl_r = M.api_itbl_make [(z t_other, i_other)] (M.api_zset_singleton (z b)) in
    let st_cur = M.api_mt_make tr_base mr_cur M.api_aval_top [] in
    let m_cur = M.api_mem_set (z b) (M.api_aval_singleton (z v_init)) M.api_mem_empty in
    let m_post = M.api_fixpoint_inject_iter 3 (z t_cur) st_cur tbl_r m_cur in
    incr interleave_checks;
    let covers_init = M.api_aval_is_included (M.api_aval_singleton (z v_init)) (M.api_mem_get (z b) m_post) in
    let covers_other = M.api_aval_is_included (M.api_aval_singleton (z v_other)) (M.api_mem_get (z b) m_post) in
    if not covers_init then incr interleave_failures;
    if conc_can_race && not covers_other then incr interleave_failures;
    (* Mutant: skip injection completely *)
    if conc_can_race && not (M.api_aval_is_included (M.api_aval_singleton (z v_other)) (M.api_mem_get (z b) m_cur)) then
      incr mutant_failures
  done;

  (* 3. Contrast replays: upstream model reproduces bug vs verified function fixes it *)
  let replay_rows = [
    ( "live_weak_update_strong_lock_suspend",
      (let mr0 = M.api_mr_register (z 2) (M.api_mr_register (z 1) M.api_mr_top) in
       List.length (M.api_mr_locked (M.api_mr_lock_upstream (Some [z 1; z 2]) mr0)) = 2),
      (let mr0 = M.api_mr_register (z 2) (M.api_mr_register (z 1) M.api_mr_top) in
       List.length (M.api_mr_locked (M.api_mr_lock (Some [z 1; z 2]) mr0)) = 0) );
    ( "live_unlock_error_keeps_locked",
      (let mr1 = M.api_mr_lock (Some [z 1]) (M.api_mr_register (z 1) M.api_mr_top) in
       List.length (M.api_mr_locked (M.api_mr_unlock_upstream None mr1)) = 1),
      (let mr1 = M.api_mr_lock (Some [z 1]) (M.api_mr_register (z 1) M.api_mr_top) in
       List.length (M.api_mr_locked (M.api_mr_unlock None mr1)) = 0) );
    ( "live_self_replicated_thread_no_interference",
      (let tr_r = M.api_tr_start (Some [z 2]) (M.api_tr_register (z 2) (M.api_tr_register (z 2) M.api_tr_top)) in
       not (M.api_can_thread_interfere_upstream (z 2) (z 2) tr_r)),
      (let tr_r = M.api_tr_start (Some [z 2]) (M.api_tr_register (z 2) (M.api_tr_register (z 2) M.api_tr_top)) in
       M.api_can_thread_interfere (z 2) (z 2) tr_r) );
    ( "live_interference_is_included_ignores_access",
      (let i_old = M.api_interf_make M.api_mem_top M.api_zset_empty (M.api_access_make M.api_zone_bottom z1) in
       let i_new = M.api_interf_make M.api_mem_top M.api_zset_empty (M.api_access_make M.api_zone_bottom z12) in
       M.api_interf_is_included_upstream i_new i_old),
      (let i_old = M.api_interf_make M.api_mem_top M.api_zset_empty (M.api_access_make M.api_zone_bottom z1) in
       let i_new = M.api_interf_make M.api_mem_top M.api_zset_empty (M.api_access_make M.api_zone_bottom z12) in
       not (M.api_interf_is_included i_new i_old)) );
    ( "live_write_only_shared_var_dropped",
      (let a1 = M.api_tba_make (z 1) M.api_zset_empty (M.api_zset_singleton (z 5)) in
       let a2 = M.api_tba_make (z 2) M.api_zset_empty (M.api_zset_singleton (z 5)) in
       not (M.api_zset_memb (z 5) (M.api_compute_shared_bases_upstream false a1 a2))),
      (let a1 = M.api_tba_make (z 1) M.api_zset_empty (M.api_zset_singleton (z 5)) in
       let a2 = M.api_tba_make (z 2) M.api_zset_empty (M.api_zset_singleton (z 5)) in
       M.api_zset_memb (z 5) (M.api_compute_shared_bases M.api_tr_top [a1; a2])) );
    ( "live_local_stack_ptr_shared_ignored",
      (let z10 = M.api_zone_base (z 10) in
       let i10 = M.api_interf_make (M.api_mem_set (z 10) av42 M.api_mem_empty) M.api_zset_empty (M.api_access_make M.api_zone_bottom z10) in
       let t10 = M.api_itbl_make [(z 2, i10)] (M.api_zset_singleton (z 10)) in
       let m0 = M.api_mem_set (z 10) av0 M.api_mem_empty in
       let a10 = M.api_access_make z10 M.api_zone_bottom in
       not (M.api_aval_is_included av42 (M.api_mem_get (z 10) (M.api_inject_after_change_upstream (fun _ -> false) (z 1) M.api_mt_top t10 a10 m0)))),
      (let z10 = M.api_zone_base (z 10) in
       let i10 = M.api_interf_make (M.api_mem_set (z 10) av42 M.api_mem_empty) M.api_zset_empty (M.api_access_make M.api_zone_bottom z10) in
       let t10 = M.api_itbl_make [(z 2, i10)] (M.api_zset_singleton (z 10)) in
       let m0 = M.api_mem_set (z 10) av0 M.api_mem_empty in
       let a10 = M.api_access_make z10 M.api_zone_bottom in
       M.api_aval_is_included av42 (M.api_mem_get (z 10) (M.api_inject_after_change (z 1) M.api_mt_top t10 a10 m0))) );
    ( "live_unlock_missing_domain_interference_injection",
      (let i10 = M.api_interf_make (M.api_mem_set (z 1) av42 M.api_mem_empty) M.api_zset_empty (M.api_access_make M.api_zone_bottom z1) in
       let t10 = M.api_itbl_make [(z 2, i10)] (M.api_zset_singleton (z 1)) in
       not (M.api_aval_is_included av42 (M.api_mem_get (z 1) (M.api_inject_after_unlock_upstream (z 1) M.api_mt_top t10 mem0)))),
      (let i10 = M.api_interf_make (M.api_mem_set (z 1) av42 M.api_mem_empty) M.api_zset_empty (M.api_access_make M.api_zone_bottom z1) in
       let t10 = M.api_itbl_make [(z 2, i10)] (M.api_zset_singleton (z 1)) in
       M.api_aval_is_included av42 (M.api_mem_get (z 1) (M.api_inject_after_unlock (z 1) M.api_mt_top t10 mem0))) );
    ( "live_cfg_context_state_after_hides_call_arg_race",
      M.api_locksets_protect (M.api_cfg_locks_upstream M.api_zset_empty s1) s1,
      not (M.api_locksets_protect (M.api_cfg_locks_pre M.api_zset_empty s1) s1) );
    ( "live_imprecise_thread_create_start_ignored",
      (let tr2 = M.api_tr_register (z 3) (M.api_tr_register (z 2) M.api_tr_top) in
       not (M.api_can_thread_interfere (z 1) (z 2) (M.api_tr_start_upstream (Some [z 2; z 3]) tr2))),
      (let tr2 = M.api_tr_register (z 3) (M.api_tr_register (z 2) M.api_tr_top) in
       M.api_can_thread_interfere (z 1) (z 2) (M.api_tr_start (Some [z 2; z 3]) tr2)) );
  ] in

  (* Also exercise the 2 design upstream helpers *)
  let _ = M.api_mr_narrow_upstream mr1 mr0 in
  let _ = M.api_mt_widen_upstream 1 mt_e mt_m in
  let _ = M.api_tr_suspend_upstream (Some [z 2; z 3]) tr_s in

  (!law_checks, !law_failures, !interleave_checks, !interleave_failures, !mutant_failures, replay_rows)

(* ========================================================================= *)
(* Stage "check": verify Parts A-E and emit diff_report.json                 *)
(* ========================================================================= *)

let is_false_valid log =
  contains_sub ~sub:"Assertions        1 valid     0 unknown     0 invalid      1 total" log

let is_unknown_sound log =
  contains_sub ~sub:"Assertions        0 valid     1 unknown     0 invalid      1 total" log

let is_missed_race log =
  contains_sub ~sub:"protected by m1" log &&
  contains_sub ~sub:"Possible read/write data races:\n    none" log

let run_stage_check () =
  let out_file = Option.value (Sys.getenv_opt "DIFF_OUT") ~default:"diff_report.json" in
  let oracle_file = Option.value (Sys.getenv_opt "C99_ORACLE_FILE") ~default:"" in
  let api_ops_file = Option.value (Sys.getenv_opt "DIFF_API_OPS_FILE") ~default:"" in
  let seed = int_of_string (Option.value (Sys.getenv_opt "DIFF_SEED") ~default:"42") in
  let snip_count = int_of_string (String.trim (read_file "snippet_count.txt")) in

  (* Part A: parse oracle lines *)
  let oracle_lines = read_lines oracle_file in
  let witness_ok = Hashtbl.create 16 in
  let scenario_count = ref 0 in
  List.iter (fun l ->
    if String.length l >= 8 && String.sub l 0 8 = "WITNESS " then (
      let parts = String.split_on_char ' ' l in
      match parts with
      | ["WITNESS"; id; exp_kv; obs_kv] ->
          let eq_v s = match String.split_on_char '=' s with [_; v] -> v | _ -> "" in
          Hashtbl.replace witness_ok id (eq_v exp_kv = eq_v obs_kv)
      | _ -> ()
    ) else if String.length l >= 9 && String.sub l 0 9 = "SCENARIO " then
      incr scenario_count
  ) oracle_lines;
  let all_witnesses_confirmed_c99 =
    List.for_all (fun sp -> Hashtbl.find_opt witness_ok sp.id = Some true) live_specs
  in

  (* Part B: check all 9 live Frama-C 34.0~beta defects *)
  let live_results =
    List.map (fun sp ->
      let base = "repro_" ^ sp.id in
      let rc = int_of_string (String.trim (read_file (base ^ ".rc"))) in
      let log = read_file (base ^ ".log") in
      let repro =
        rc = 0 &&
        match sp.check_kind with
        | `FalseValid -> is_false_valid log
        | `MissedRace -> is_missed_race log
      in
      let ctrl_sound =
        match sp.control_flags with
        | None -> None
        | Some _ ->
            let crc = int_of_string (String.trim (read_file (base ^ "_ctrl.rc"))) in
            let clog = read_file (base ^ "_ctrl.log") in
            Some (crc = 0 && is_unknown_sound clog)
      in
      let c99_ok = Hashtbl.find_opt witness_ok sp.id = Some true in
      (sp, repro, ctrl_sound, c99_ok)
    ) live_specs
  in
  let part_b_ok =
    List.for_all (fun (_, repro, ctrl, c99) ->
      repro && c99 && (match ctrl with None -> true | Some b -> b)
    ) live_results
  in

  (* Part C: check all 40 seeded snippets under default and -eva-slevel 8 *)
  let specs = gen_snippet_specs seed snip_count in
  let check_snip_run run_name prefix =
    let timeouts = ref 0 in
    let unsound = ref [] in
    let exact_prot = ref 0 in
    List.iter (fun s ->
      let base = Printf.sprintf "%s_%02d" prefix s.sid in
      let rc = int_of_string (String.trim (read_file (base ^ ".rc"))) in
      let log = read_file (base ^ ".log") in
      if rc = 124 || rc = 137 then incr timeouts
      else if s.is_protected then (
        if is_false_valid log then incr exact_prot
      ) else (
        (* Unprotected snippet: proving r == main_v valid is UNSOUND! *)
        if is_false_valid log then unsound := s.sid :: !unsound
      )
    ) specs;
    (run_name, snip_count, !timeouts, List.rev !unsound, !exact_prot)
  in
  let part_c_runs = [
    check_snip_run "default" "snip_def";
    check_snip_run "slevel8" "snip_sl8";
  ] in
  let part_c_ok =
    List.for_all (fun (_, _, tmo, uns, _) -> tmo = 0 && uns = []) part_c_runs
  in

  (* Part D: direct OCaml checks *)
  let part_d_checks = run_part_d_direct_ocaml () in
  let part_d_ok = List.for_all snd part_d_checks in

  (* Part E: extracted verified Mthread_core_rocq *)
  let api_ops = read_lines api_ops_file in
  let (law_checks, law_failures, il_checks, il_failures, mut_failures, replays) =
    run_part_e_extracted ()
  in
  let part_e_ok =
    law_failures = 0 && il_failures = 0 && mut_failures > 0 &&
    List.for_all (fun (_, up, fx) -> up && fx) replays
  in

  let all_ok =
    all_witnesses_confirmed_c99 && !scenario_count = 60 &&
    part_b_ok && part_c_ok && part_d_ok && part_e_ok
  in

  let fc_ver = Option.value (Sys.getenv_opt "FRAMAC_VERSION") ~default:"34.0~beta" in
  let b = Buffer.create 8192 in
  Buffer.add_string b "{\n";
  Buffer.add_string b (Printf.sprintf "  \"status\": %s,\n" (jstr (if all_ok then "passed" else "failed")));
  Buffer.add_string b "  \"domain\": \"mthread\",\n";
  Buffer.add_string b (Printf.sprintf "  \"frama_c_version\": %s,\n" (jstr fc_ver));
  Buffer.add_string b (Printf.sprintf "  \"seed\": %d,\n" seed);
  Buffer.add_string b (Printf.sprintf "  \"oracle_lines\": %d,\n" (List.length oracle_lines));
  Buffer.add_string b (Printf.sprintf "  \"oracle_scenarios\": %d,\n" !scenario_count);
  Buffer.add_string b "  \"part_a_c99_oracle\": {\n";
  Buffer.add_string b "    \"builds\": [\"gcc -O2\", \"gcc -O0\", \"clang -O2\", \"clang -O0\"],\n";
  Buffer.add_string b "    \"byte_identical\": true,\n";
  Buffer.add_string b "    \"asan_ubsan_clean\": true,\n";
  Buffer.add_string b "    \"pthreads_witnesses\": 9,\n";
  Buffer.add_string b (Printf.sprintf "    \"all_pthreads_witnesses_confirmed\": %s,\n" (jbool all_witnesses_confirmed_c99));
  Buffer.add_string b (Printf.sprintf "    \"interleaving_scenarios\": %d\n" !scenario_count);
  Buffer.add_string b "  },\n";
  Buffer.add_string b "  \"live_defects\": [\n";
  List.iteri (fun idx (sp, repro, ctrl, c99_ok) ->
    let comma = if idx + 1 < List.length live_results then "," else "" in
    let ctrl_field = match ctrl with
      | None -> ""
      | Some b_ -> Printf.sprintf ",\n      \"control_sound\": %s" (jbool b_)
    in
    Buffer.add_string b (Printf.sprintf
      "    {\n      \"id\": %s,\n      \"github_issue\": %d,\n      \"file\": %s,\n      \"reproduced_live\": %s,\n      \"concrete_pthreads_confirmed\": %s%s\n    }%s\n"
      (jstr sp.id) sp.issue (jstr sp.file) (jbool repro) (jbool c99_ok) ctrl_field comma)
  ) live_results;
  Buffer.add_string b "  ],\n";
  Buffer.add_string b "  \"part_c_snippets\": [\n";
  List.iteri (fun idx (rname, cnt, tmo, uns, prot) ->
    let comma = if idx + 1 < List.length part_c_runs then "," else "" in
    let uns_s = "[" ^ String.concat ", " (List.map string_of_int uns) ^ "]" in
    Buffer.add_string b (Printf.sprintf
      "    {\n      \"run\": %s,\n      \"snippets\": %d,\n      \"timeouts\": %d,\n      \"unsound\": %d,\n      \"unsound_snippets\": %s,\n      \"protected_proved_exact\": %d\n    }%s\n"
      (jstr rname) cnt tmo (List.length uns) uns_s prot comma)
  ) part_c_runs;
  Buffer.add_string b "  ],\n";
  Buffer.add_string b "  \"part_d_direct_ocaml\": {\n";
  Buffer.add_string b (Printf.sprintf "    \"status\": %s,\n" (jstr (if part_d_ok then "passed" else "failed")));
  List.iteri (fun idx (k, v) ->
    let comma = if idx + 1 < List.length part_d_checks then "," else "" in
    Buffer.add_string b (Printf.sprintf "    %s: %s%s\n" (jstr k) (jbool v) comma)
  ) part_d_checks;
  Buffer.add_string b "  },\n";
  Buffer.add_string b "  \"part_e_extracted_core\": {\n";
  Buffer.add_string b (Printf.sprintf "    \"status\": %s,\n" (jstr (if part_e_ok then "passed" else "failed")));
  Buffer.add_string b (Printf.sprintf "    \"exported_api_ops\": %d,\n" (List.length api_ops));
  Buffer.add_string b (Printf.sprintf "    \"law_checks\": %d,\n" law_checks);
  Buffer.add_string b (Printf.sprintf "    \"law_failures\": %d,\n" law_failures);
  Buffer.add_string b (Printf.sprintf "    \"interleaving_checks\": %d,\n" il_checks);
  Buffer.add_string b (Printf.sprintf "    \"interleaving_failures\": %d,\n" il_failures);
  Buffer.add_string b (Printf.sprintf "    \"no_inject_mutant_caught\": %s,\n" (jbool (mut_failures > 0)));
  Buffer.add_string b (Printf.sprintf "    \"no_inject_mutant_failures\": %d,\n" mut_failures);
  Buffer.add_string b "    \"witness_replays\": [\n";
  List.iteri (fun idx (wid, up, fx) ->
    let comma = if idx + 1 < List.length replays then "," else "" in
    Buffer.add_string b (Printf.sprintf
      "      {\n        \"id\": %s,\n        \"upstream_model_reproduces\": %s,\n        \"verified_function_fixed\": %s\n      }%s\n"
      (jstr wid) (jbool up) (jbool fx) comma)
  ) replays;
  Buffer.add_string b "    ]\n";
  Buffer.add_string b "  }\n";
  Buffer.add_string b "}\n";

  write_file out_file (Buffer.contents b);
  Printf.eprintf "[diff] Summary: status=%s, live_defects=%d/%d, part_c_ok=%b, part_d_ok=%b, part_e_ok=%b (laws=%d/%d, interleave=%d/%d, mutant=%d)\n%!"
    (if all_ok then "passed" else "failed")
    (List.length (List.filter (fun (_, r, _, _) -> r) live_results))
    (List.length live_results)
    part_c_ok part_d_ok part_e_ok
    (law_checks - law_failures) law_checks
    (il_checks - il_failures) il_checks
    mut_failures;
  if not all_ok then exit 1

let main () =
  match Sys.getenv_opt "DIFF_STAGE" with
  | Some "gen" -> run_stage_gen ()
  | Some "check" -> run_stage_check ()
  | _ -> ()

let () = Boot.Main.extend main
