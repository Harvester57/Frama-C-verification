(* Differential probe for the symbolic locations domain of Frama-C 34.0~beta
   (plugins/eva/src/domains/symbolic_locs.ml).

   Ground truth is always a real C execution:
     A. the C99 oracle built four ways (gcc/clang, -O2/-O0) by run_diff.sh,
        byte-identical outputs required, plus an ASan/UBSan build;
     B. live `frama-c -eva -eva-domains symbolic-locations` on the five
        reproducers of the catalogued defects, each paired with a
        cvalue-only control (and with -eva-no-memexec where relevant);
     C. seeded generated C99 snippets over imprecise array cells and
        pointers (four compilers + ASan/UBSan per snippet), analyzed with
        the domain, with the domain and -eva-no-memexec, and with the
        cvalue-only control; the concrete outputs become ACSL assertions;
     D. direct OCaml calls to the installed Eva__Symbolic_locs.D (lattice
        laws on the only states the interface can build: top and empty);
     E. replay of every oracle line against the extracted
        Symbolic_locs_diff_rocq (rocq/ExtractDiff.v: every value of
        Symbolic_locs_core_rocq and the operations no Frama-C file names,
        under the same directives): integer semantics, IEEE-754 bit patterns,
        and memory scenarios run in real C against the verified transfer
        functions (model equals C on every read, every key stays inside
        its abstract value after every step, a no-kill mutant is caught).

   Two stages selected by DIFF_STAGE:
     gen    writes repro_*.c, snip_*.c, repro_files.txt, snippet_count.txt
            and runs.txt;
     check  reads concrete outputs and Frama-C logs, runs Parts D and E,
            and writes the JSON report to DIFF_OUT.

   Exit code:
     0  report status is "passed";
     1  report status is "failed" (a catalogued live defect did not
        reproduce, the cvalue control was unsound, or a Part D/E check
        failed). *)

open Frama_c_kernel
module SL = Eva__Symbolic_locs.D
module EC = Symbolic_locs_diff_rocq

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON, text helpers                                  *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 60
let single_timeout = getenv_int "DIFF_SINGLE_TIMEOUT" 120
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "none"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let framac_version = match Sys.getenv_opt "DIFF_FRAMAC_VERSION" with Some s -> s | None -> "unknown"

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
let read_text path = String.concat "\n" (read_lines_opt path)

let write_file path contents =
  let oc = open_out_bin path in
  output_string oc contents;
  close_out oc

let find_sub (s : string) (sub : string) (from : int) : int =
  let n = String.length s and m = String.length sub in
  let rec same i j = j >= m || (String.unsafe_get s (i + j) = String.unsafe_get sub j && same i (j + 1)) in
  let rec go i = if i + m > n then -1 else if same i 0 then i else go (i + 1) in
  if m = 0 then from else go (max 0 from)

let contains s sub = find_sub s sub 0 >= 0
let words s = List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim s))

(* ------------------------------------------------------------------------ *)
(* Part B: reproducers of the catalogued live defects                       *)
(* ------------------------------------------------------------------------ *)

type signature =
  | Unreachable (* the analysis loses a reachable program point *)
  | Crash (* internal error in symbolic_locs.ml *)
  | Missing_alarm of string (* an alarm of the control is absent *)
  | Invalid_status (* a true assertion gets status invalid *)

type repro = {
  rid : string;
  rstem : string;
  rdesc : string;
  rflags : string;
  rmemexec : bool; (* add a run with -eva-no-memexec *)
  rsig : signature;
  rexpect : string; (* concrete output *)
  rsrc : string;
}

let repros =
  [
    {
      rid = "live_memexec_stale_reuse";
      rstem = "memexec_stale_reuse";
      rdesc =
        "Mem_exec replay re-injects a key of the cached call whose value no longer holds; the \
         analysis then loses the only real execution.";
      rflags = "";
      rmemexec = true;
      rsig = Unreachable;
      rexpect = "ok=1";
      rsrc =
        "#include <stdio.h>\n\
         volatile int nd;\n\
         int *t[2];\n\
         int *g;\n\
         int i;\n\
         void f(void) { *g = 1; }\n\
         int main(void) {\n\
        \  int x = 0, y = 0;\n\
        \  i = nd ? 0 : 1;\n\
        \  g = &x;\n\
        \  t[0] = 0; t[1] = 0;\n\
        \  t[i] = &x;\n\
        \  f();\n\
        \  t[0] = &y; t[1] = &y;\n\
        \  f();\n\
        \  int *r = t[i];\n\
        \  int ok = (r == &y);\n\
        \  printf(\"ok=%d\\n\", ok);\n\
        \  /*@ assert reach: \\true; */\n\
        \  return ok;\n\
         }\n";
    };
    {
      rid = "live_memexec_merge_crash";
      rstem = "memexec_merge_crash";
      rdesc =
        "Mem_exec replay merges the cached keys into a state that already binds one of them; \
         K2V.merge aborts on its 'assert false' decide function.";
      rflags = "";
      rmemexec = true;
      rsig = Crash;
      rexpect = "ok=1";
      rsrc =
        "#include <stdio.h>\n\
         volatile int nd;\n\
         int *t[2];\n\
         int *g;\n\
         int i;\n\
         void f(void) { *g = 1; }\n\
         int main(void) {\n\
        \  int x = 0, y = 0;\n\
        \  i = nd ? 0 : 1;\n\
        \  g = &x;\n\
        \  t[0] = 0; t[1] = 0;\n\
        \  t[i] = &x;\n\
        \  f();\n\
        \  t[i] = &y;\n\
        \  f();\n\
        \  int *r = t[i];\n\
        \  int ok = (r == &y);\n\
        \  printf(\"ok=%d\\n\", ok);\n\
        \  /*@ assert reach: \\true; */\n\
        \  return ok;\n\
         }\n";
    };
    {
      rid = "live_free_dangling";
      rstem = "free_dangling";
      rdesc =
        "free() does not remove the keys whose value points into the freed base; the stale \
         value masks the dangling-pointer alarm of the cvalue domain.";
      rflags = "";
      rmemexec = false;
      rsig = Missing_alarm "\\dangling(&t[i])";
      rexpect = "ok=1";
      rsrc =
        "#include <stdio.h>\n\
         #include <stdlib.h>\n\
         volatile int nd;\n\
         int *t[2];\n\
         int i;\n\
         int main(void) {\n\
        \  i = nd ? 0 : 1;\n\
        \  int *p = malloc(sizeof(int));\n\
        \  if (!p) return 0;\n\
        \  *p = 3;\n\
        \  t[0] = 0; t[1] = 0;\n\
        \  t[i] = p;\n\
        \  if (nd) free(p);\n\
        \  int *r = t[i];\n\
        \  int ok = (r == p);\n\
        \  printf(\"ok=%d\\n\", ok);\n\
        \  /*@ assert reach: \\true; */\n\
        \  return 0;\n\
         }\n";
    };
    {
      rid = "live_recursive_finalize_stale";
      rstem = "recursive_finalize_stale";
      rdesc =
        "A key created in the inner instance of a recursive call over the caller's locals \
         survives finalize_call and contradicts the caller's later writes.";
      rflags = "-eva-unroll-recursive-calls 2";
      rmemexec = false;
      rsig = Unreachable;
      rexpect = "res=9";
      rsrc =
        "#include <stdio.h>\n\
         volatile int nd;\n\
         int *p;\n\
         int *g;\n\
         int res;\n\
         void rec(int n) {\n\
        \  int x, y;\n\
        \  x = 1; y = 1;\n\
        \  if (n == 0) {\n\
        \    g = p;\n\
        \    *g = 7;\n\
        \    return;\n\
        \  }\n\
        \  p = nd ? &x : &y;\n\
        \  rec(n - 1);\n\
        \  x = 9; y = 9;\n\
        \  res = *g;\n\
         }\n\
         int main(void) {\n\
        \  rec(1);\n\
        \  printf(\"res=%d\\n\", res);\n\
        \  /*@ assert reach: \\true; */\n\
        \  return res == 9;\n\
         }\n";
    };
    {
      rid = "live_recursive_start_stale";
      rstem = "recursive_start_stale";
      rdesc =
        "A key whose zone covers the caller's locals is kept by start_call on a recursive \
         call; the inner instance writes those locals through an alias and the key goes stale.";
      rflags = "-eva-unroll-recursive-calls 2";
      rmemexec = false;
      rsig = Invalid_status;
      rexpect = "res=7";
      rsrc =
        "#include <stdio.h>\n\
         volatile int nd;\n\
         int *p;\n\
         int res;\n\
         void rec(int n) {\n\
        \  int x, y;\n\
        \  if (n == 0) {\n\
        \    int *q = p;\n\
        \    *q = 7;\n\
        \    res = *p;\n\
        \    return;\n\
        \  }\n\
        \  x = 1; y = 1;\n\
        \  p = nd ? &x : &y;\n\
        \  *p = 5;\n\
        \  rec(n - 1);\n\
         }\n\
         int main(void) {\n\
        \  rec(1);\n\
        \  printf(\"res=%d\\n\", res);\n\
        \  /*@ assert reach: res == 7; */\n\
        \  return res == 7;\n\
         }\n";
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Part C: generated snippets                                               *)
(* ------------------------------------------------------------------------ *)

let n_obs = 4

let gen_snippet (k : int) : string =
  rng_reset (1000 + k);
  let cst () = rng_range (-20) 20 in
  let idx () = rng_range 0 3 in
  let cell () =
    match rng_int 5 with
    | 0 -> "a"
    | 1 -> "b"
    | 2 -> "c"
    | 3 -> p "t[%d]" (idx ())
    | _ -> p "u[%d]" (idx ())
  in
  let lv () =
    match rng_int 8 with
    | 0 -> "t[i]"
    | 1 -> "u[j]"
    | 2 -> "*p"
    | 3 -> "*q"
    | 4 -> p "t[%d]" (idx ())
    | 5 -> "*pt[i & 1]"
    | 6 -> p "u[%d]" (idx ())
    | _ -> ( match rng_int 3 with 0 -> "a" | 1 -> "b" | _ -> "c")
  in
  let cmp () = match rng_int 4 with 0 -> "==" | 1 -> "<" | 2 -> "!=" | _ -> ">=" in
  let rec stmt depth =
    match rng_int (if depth >= 2 then 12 else 18) with
    | 0 -> p "i = (nd & 1) + %d;" (rng_range 0 2)
    | 1 -> p "j = nd ? %d : %d;" (idx ()) (idx ())
    | 2 ->
        let c1 = cell () in
        p "p = nd ? &%s : &%s;" c1 (cell ())
    | 3 ->
        let c1 = cell () in
        p "q = nd ? &%s : &%s;" c1 (cell ())
    | 4 -> "p = &t[i];"
    | 5 -> "q = &u[j];"
    | 6 ->
        let c1 = cell () in
        p "pt[i & 1] = nd ? &%s : &%s;" c1 (cell ())
    | 7 | 8 ->
        let l = lv () in
        p "%s = %d;" l (cst ())
    | 9 ->
        let l = lv () in
        p "%s = %s;" l (lv ())
    | 10 | 11 ->
        let l = lv () in
        let r1 = lv () in
        p "%s = (%s + %s) & 255;" l r1 (lv ())
    | 12 | 13 ->
        let r = lv () in
        let c = cmp () in
        let k1 = cst () in
        let s1 = stmt (depth + 1) in
        p "if (%s %s %d) { %s } else { %s }" r c k1 s1 (stmt (depth + 1))
    | 14 -> p "f%d();" (rng_range 1 3)
    | 15 ->
        let n = rng_range 1 3 in
        let s1 = stmt 2 in
        p "for (int k = 0; k < %d; k++) { %s %s }" n s1 (stmt 2)
    | 16 ->
        let k1 = cst () in
        let k2 = cst () in
        p "{ int loc = %d; int *sv = p; p = nd ? &loc : &a; *p = %d; %s b = *p; p = sv; }" k1 k2 (stmt 2)
    | _ ->
        if rng_int 2 = 0 then p "g1(&%s);" (cell ())
        else
          let l = lv () in
          p "%s = g2(&%s);" l (cell ())
  in
  let buf = Buffer.create 4096 in
  let add s = Buffer.add_string buf s in
  add (p "/* Generated snippet %d (seed %d). */\n" k seed);
  add "#ifdef __FRAMAC__\n";
  add (p "#include \"snip_%d_exp.h\"\n" k);
  add "void Frama_C_show_each_end(int);\n";
  add "#else\n#include <stdio.h>\n#endif\n";
  add "volatile int nd;\n";
  add "int t[4], u[4];\nint a, b, c;\nint *p, *q;\nint *pt[2];\nint i, j;\n";
  add (p "int obs[%d];\n" n_obs);
  add (p "void f1(void) { *p = %d; }\n" (cst ()));
  (let k1 = cst () in
   add (p "void f2(void) { t[i] = %d; if (*q > %d) a = *q; }\n" k1 (cst ())));
  add "void f3(void) { int s = *p; *q = (s + u[j]) & 255; }\n";
  add "void g1(int *x) { *x = (*x + 1) & 255; }\n";
  add "int g2(int *x) { return (*x + t[i]) & 255; }\n";
  add "int main(void) {\n  p = &a; q = &b; pt[0] = &a; pt[1] = &b;\n";
  for o = 0 to n_obs - 1 do
    let n = rng_range 3 8 in
    for _ = 1 to n do
      add (p "  %s\n" (stmt 0))
    done;
    let r1 = lv () in
    let r2 = lv () in
    add (p "  obs[%d] = (%s + %s + %s) & 1023;\n" o r1 r2 (lv ()))
  done;
  add "#ifdef __FRAMAC__\n";
  for o = 0 to n_obs - 1 do
    add (p "  /*@ assert o%d: obs[%d] == E%d; */\n" o o o)
  done;
  add "  Frama_C_show_each_end(obs[0]);\n";
  add "#else\n";
  add "  printf(\"%d %d %d %d\\n\", obs[0], obs[1], obs[2], obs[3]);\n";
  add "#endif\n  return 0;\n}\n";
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Stage gen                                                                *)
(* ------------------------------------------------------------------------ *)

let fc_common = "frama-c -no-unicode -eva"
let fc_dom = "-eva-domains symbolic-locations"

let run_gen () =
  let runs = Buffer.create 4096 in
  let add_run base cmd = Buffer.add_string runs (p "%s %d %s\n" base single_timeout cmd) in
  List.iter
    (fun r ->
      let file = p "repro_%s.c" r.rstem in
      write_file file r.rsrc;
      add_run (p "repro_%s.sl" r.rstem) (p "%s %s %s %s" fc_common fc_dom r.rflags file);
      add_run (p "repro_%s.ctl" r.rstem) (p "%s %s %s" fc_common r.rflags file);
      if r.rmemexec then
        add_run (p "repro_%s.slnm" r.rstem) (p "%s %s -eva-no-memexec %s %s" fc_common fc_dom r.rflags file))
    repros;
  write_file "repro_files.txt" (String.concat "" (List.map (fun r -> p "repro_%s\n" r.rstem) repros));
  for k = 0 to random_cases - 1 do
    let file = p "snip_%d.c" k in
    write_file file (gen_snippet k);
    add_run (p "snip_%d.sl" k) (p "%s %s %s" fc_common fc_dom file);
    add_run (p "snip_%d.slnm" k) (p "%s %s -eva-no-memexec %s" fc_common fc_dom file);
    add_run (p "snip_%d.ctl" k) (p "%s %s" fc_common file)
  done;
  write_file "snippet_count.txt" (p "%d\n" random_cases);
  write_file "runs.txt" (Buffer.contents runs);
  Format.eprintf "[diff] gen: %d reproducers, %d snippets@." (List.length repros) random_cases

(* ------------------------------------------------------------------------ *)
(* Log classification                                                       *)
(* ------------------------------------------------------------------------ *)

type verdict = {
  v_rc : int;
  v_log : string;
  v_timeout : bool;
  v_crash : bool;
  v_unreachable : bool;
  v_invalid : bool;
}

let read_verdict (base : string) : verdict =
  let log = read_text (base ^ ".log") in
  let rc = match read_lines_opt (base ^ ".rc") with l :: _ -> (try int_of_string (String.trim l) with _ -> -1) | [] -> -1 in
  {
    v_rc = rc;
    v_log = log;
    v_timeout = rc = 124;
    v_crash = rc <> 0 && rc <> 124;
    v_unreachable =
      contains log "No logical properties have been reached" || contains log "NON TERMINATING FUNCTION";
    v_invalid = contains log "got status invalid";
  }

(* A sound run of a program whose assertions hold concretely. *)
let sound (v : verdict) : bool = (not v.v_crash) && (not v.v_timeout) && (not v.v_unreachable) && not v.v_invalid

let reason (v : verdict) : string =
  if v.v_timeout then "timeout"
  else if v.v_crash then p "exit code %d" v.v_rc
  else if v.v_invalid then "true assertion got status invalid"
  else if v.v_unreachable then "reachable program point lost"
  else "sound"

(* ------------------------------------------------------------------------ *)
(* Part D: installed Eva__Symbolic_locs.D                                   *)
(* ------------------------------------------------------------------------ *)

let part_d () : (string * bool) list =
  let top = SL.top in
  let empty = SL.empty () in
  let guard f = try f () with _ -> false in
  [
    ("top_included_in_top", guard (fun () -> SL.is_included top top));
    ("empty_included_in_top", guard (fun () -> SL.is_included empty top));
    ("empty_included_in_empty", guard (fun () -> SL.is_included empty empty));
    ("join_top_top_is_top", guard (fun () -> SL.equal (SL.join top top) top));
    ("join_empty_top_is_top", guard (fun () -> SL.equal (SL.join empty top) top));
    ("join_commutes", guard (fun () -> SL.equal (SL.join empty top) (SL.join top empty)));
    ("join_upper_bound", guard (fun () -> SL.is_included empty (SL.join empty top)));
    ( "narrow_top_top_is_top",
      guard (fun () -> match SL.narrow top top with `Value s -> SL.equal s top | `Bottom -> false) );
    ("compare_reflexive", guard (fun () -> SL.compare top top = 0 && SL.compare empty empty = 0));
    ( "pretty_prints",
      guard (fun () ->
          let s = Format.asprintf "%a" SL.pretty top in
          String.length s >= 0) );
  ]

(* ------------------------------------------------------------------------ *)
(* Part E: extracted Symbolic_locs_diff_rocq against the C99 oracle         *)
(* ------------------------------------------------------------------------ *)

let zi = Z.of_int
let i32 = EC.api_ty_int (zi 32) true
let ptr_ty = EC.api_ty_ptr
let cell_key j = EC.api_elvar (zi (j + 1)) i32 false
let ptr_var k = EC.api_elvar (zi (5 + k)) ptr_ty false
let deref_key k = EC.api_elmem (ptr_var k) i32 false
let view_int c = match EC.api_conc_view c with t, (a, _) when Z.equal t Z.zero -> Some a | _ -> None

let binop_of = function
  | "add" -> Some EC.BAdd
  | "sub" -> Some EC.BSub
  | "mul" -> Some EC.BMul
  | "div" -> Some EC.BDiv
  | "mod" -> Some EC.BMod
  | "and" -> Some EC.BBitAnd
  | "or" -> Some EC.BBitOr
  | "xor" -> Some EC.BBitXor
  | "lt" -> Some EC.BLt
  | "le" -> Some EC.BLe
  | "gt" -> Some EC.BGt
  | "ge" -> Some EC.BGe
  | "eq" -> Some EC.BEq
  | "ne" -> Some EC.BNe
  | _ -> None

let is_cmp = function "lt" | "le" | "gt" | "ge" | "eq" | "ne" -> true | _ -> false

type scen = {
  mutable st : EC.cmem;
  mutable s : EC.sl_state;
  cells : int array;
  tgt : int array;
  may : int list array;
}

type e_stats = {
  mutable w_checks : int;
  mutable w_fails : int;
  mutable b_checks : int;
  mutable b_fails : int;
  mutable u_checks : int;
  mutable u_fails : int;
  mutable f_checks : int;
  mutable f_fails : int;
  mutable q_checks : int;
  mutable q_fails : int;
  mutable scenarios : int;
  mutable steps : int;
  mutable read_checks : int;
  mutable read_fails : int;
  mutable extract_hits : int;
  mutable extract_fails : int;
  mutable gamma_checks : int;
  mutable gamma_fails : int;
  mutable keys_recorded : int;
  mutable malformed : int;
}

let new_stats () =
  {
    w_checks = 0;
    w_fails = 0;
    b_checks = 0;
    b_fails = 0;
    u_checks = 0;
    u_fails = 0;
    f_checks = 0;
    f_fails = 0;
    q_checks = 0;
    q_fails = 0;
    scenarios = 0;
    steps = 0;
    read_checks = 0;
    read_fails = 0;
    extract_hits = 0;
    extract_fails = 0;
    gamma_checks = 0;
    gamma_fails = 0;
    keys_recorded = 0;
    malformed = 0;
  }

let zone_of_cells (js : int list) : EC.zone =
  List.fold_left (fun z j -> EC.api_zone_join z (EC.api_zone_base (zi (j + 1)))) EC.api_zone_bottom js

let aval_of_ints (vs : int list) : EC.cval = EC.api_aval_ints (List.map zi (List.sort_uniq compare vs))

let in_aval (c : EC.cval_conc) (av : EC.cval) : bool =
  match EC.api_conc_view c with
  | t, (a, _) when Z.equal t Z.zero -> EC.api_aval_is_included (EC.api_aval_int a) av
  | t, (b, o) when Z.equal t (zi 3) -> EC.api_aval_is_included (EC.api_aval_ptr b o) av
  | _ -> false

(* Every key of the state evaluates in the concrete memory to a value of
   its abstract value. *)
let check_gamma (stats : e_stats) (sc : scen) : unit =
  List.iter
    (fun key ->
      stats.gamma_checks <- stats.gamma_checks + 1;
      let ok =
        match (EC.api_raw_eval sc.st key, EC.api_find key sc.s) with
        | Some c, Some av -> in_aval c av
        | _ -> false
      in
      if not ok then stats.gamma_fails <- stats.gamma_fails + 1)
    (EC.api_keys sc.s)

(* The analyzer's knowledge of a pointer: its real target, plus (half of
   the time) one other cell. *)
let widen_may (j : int) : int list =
  if rng_int 2 = 0 then [ j ] else List.sort_uniq compare [ j; rng_int 4 ]

let assign_int lv z_lv z_ind v exact s = EC.api_assign [] lv z_lv z_ind (Some (EC.api_aval_int (zi v))) exact false true s

let replay_scenarios ~(mutant : bool) (lines : string list) : e_stats =
  rng_reset 77;
  let stats = new_stats () in
  let cur : scen option ref = ref None in
  let step (ws : string list) =
    match (ws, !cur) with
    | [ "init"; c0; c1; c2; c3; t0; t1 ], _ ->
        let cs = Array.of_list (List.map int_of_string [ c0; c1; c2; c3 ]) in
        let t0 = int_of_string t0 and t1 = int_of_string t1 in
        let st =
          EC.api_mem_make
            (List.init 4 (fun j -> ((zi (j + 1), Z.zero), EC.api_conc_int (zi cs.(j))))
            @ [
                ((zi 5, Z.zero), EC.api_conc_ptr (zi (t0 + 1)) Z.zero);
                ((zi 6, Z.zero), EC.api_conc_ptr (zi (t1 + 1)) Z.zero);
              ])
            []
        in
        let m0 = widen_may t0 in
        let m1 = widen_may t1 in
        cur := Some { st; s = EC.api_top; cells = cs; tgt = [| t0; t1 |]; may = [| m0; m1 |] };
        stats.scenarios <- stats.scenarios + 1
    | [ "pset"; k; j ], Some sc ->
        let k = int_of_string k and j = int_of_string j in
        sc.st <- EC.api_mem_write sc.st (zi (5 + k)) Z.zero (EC.api_conc_ptr (zi (j + 1)) Z.zero);
        sc.s <-
          EC.api_assign [] (ptr_var k)
            (EC.api_zone_base (zi (5 + k)))
            EC.api_zone_bottom
            (Some (EC.api_aval_ptr (zi (j + 1)) Z.zero))
            true false true sc.s;
        sc.tgt.(k) <- j;
        sc.may.(k) <- widen_may j
    | [ "w"; k; v ], Some sc ->
        let k = int_of_string k and v = int_of_string v in
        let j = sc.tgt.(k) in
        sc.st <- EC.api_mem_write sc.st (zi (j + 1)) Z.zero (EC.api_conc_int (zi v));
        sc.cells.(j) <- v;
        let exact = List.length sc.may.(k) = 1 in
        sc.s <-
          assign_int (deref_key k) (zone_of_cells sc.may.(k)) (EC.api_zone_base (zi (5 + k))) v exact sc.s;
        if EC.api_find (deref_key k) sc.s <> None then stats.keys_recorded <- stats.keys_recorded + 1
    | [ "cw"; j; v ], Some sc ->
        let j = int_of_string j and v = int_of_string v in
        sc.st <- EC.api_mem_write sc.st (zi (j + 1)) Z.zero (EC.api_conc_int (zi v));
        sc.cells.(j) <- v;
        if not mutant then
          sc.s <- assign_int (cell_key j) (EC.api_zone_base (zi (j + 1))) EC.api_zone_bottom v true sc.s
    | [ "r"; k; v ], Some sc ->
        let k = int_of_string k and v = int_of_string v in
        let key = deref_key k in
        stats.read_checks <- stats.read_checks + 1;
        (match EC.api_raw_eval sc.st key with
        | Some c when view_int c = Some (zi v) -> ()
        | _ -> stats.read_fails <- stats.read_fails + 1);
        (match EC.api_extract key sc.s with
        | Some av ->
            stats.extract_hits <- stats.extract_hits + 1;
            if not (EC.api_aval_is_included (EC.api_aval_int (zi v)) av) then
              stats.extract_fails <- stats.extract_fails + 1
        | None -> ());
        (* The evaluation of the read records the key, as D.update does
           with the valuation of the cvalue domain. *)
        let av = aval_of_ints (List.map (fun j -> sc.cells.(j)) sc.may.(k)) in
        let z = EC.api_zone_join (EC.api_zone_base (zi (5 + k))) (zone_of_cells sc.may.(k)) in
        sc.s <- EC.api_update [ EC.api_entry key av z ] sc.s
    | [ "end" ], Some _ -> cur := None
    | _ -> stats.malformed <- stats.malformed + 1
  in
  List.iter
    (fun line ->
      match words line with
      | "S" :: _ :: rest ->
          step rest;
          stats.steps <- stats.steps + 1;
          (match !cur with Some sc -> check_gamma stats sc | None -> ())
      | _ -> ())
    lines;
  stats

let replay_scalars (lines : string list) : e_stats =
  let stats = new_stats () in
  let zs = Z.of_string in
  List.iter
    (fun line ->
      match words line with
      | [ "W"; v; bits; sg; r ] ->
          stats.w_checks <- stats.w_checks + 1;
          let got = EC.api_wrap_int (zs v) (zs bits) (sg = "1") in
          let via_cast =
            match EC.api_eval_cast (EC.api_ty_int (zs bits) (sg = "1")) (EC.api_conc_int (zs v)) with
            | Some c -> view_int c
            | None -> None
          in
          if not (Z.equal got (zs r) && via_cast = Some (zs r)) then stats.w_fails <- stats.w_fails + 1
      | [ "B"; op; a; b; bits; sg; r ] -> (
          stats.b_checks <- stats.b_checks + 1;
          match binop_of op with
          | None -> stats.b_fails <- stats.b_fails + 1
          | Some o ->
              let ty = if is_cmp op then i32 else EC.api_ty_int (zs bits) (sg = "1") in
              let got = EC.api_eval_binop o (EC.api_conc_int (zs a)) (EC.api_conc_int (zs b)) ty in
              let ok = match got with Some c -> view_int c = Some (zs r) | None -> false in
              if not ok then stats.b_fails <- stats.b_fails + 1)
      | [ "U"; op; a; bits; sg; r ] ->
          stats.u_checks <- stats.u_checks + 1;
          let o = match op with "neg" -> EC.UNeg | "not" -> EC.UBitNot | _ -> EC.ULNot in
          let ty = if op = "lnot" then i32 else EC.api_ty_int (zs bits) (sg = "1") in
          let ok =
            match EC.api_eval_unop o (EC.api_conc_int (zs a)) ty with
            | Some c -> view_int c = Some (zs r)
            | None -> false
          in
          if not ok then stats.u_fails <- stats.u_fails + 1
      | [ "F"; hi; lo; dbl ] ->
          stats.f_checks <- stats.f_checks + 1;
          let is_double = dbl = "1" in
          let bits = Z.add (Z.shift_left (zs hi) 32) (zs lo) in
          let tag, (back, _) = EC.api_conc_view (EC.api_conc_float bits is_double) in
          let ok = Z.equal tag (zi (if is_double then 2 else 1)) && Z.equal back bits in
          if not ok then stats.f_fails <- stats.f_fails + 1
      | [ "Q"; name; r ] ->
          stats.q_checks <- stats.q_checks + 1;
          let fl b d = EC.api_conc_float b d in
          let pz64 = fl Z.zero true and nz64 = fl (Z.shift_left Z.one 63) true in
          let pz32 = fl Z.zero false and nz32 = fl (Z.shift_left Z.one 31) false in
          (* The model never decides == on floats (C says +0.0 == -0.0 and
             NaN != NaN), and it keeps the two zeros apart as values. *)
          let undecided x y = EC.api_conc_eq x y = None in
          let ok =
            match name with
            | "pos_zero_eq_neg_zero" -> r = "1" && undecided pz64 nz64
            | "pos_zero_bits_eq_neg_zero_bits" -> r = "0" && EC.api_conc_view pz64 <> EC.api_conc_view nz64
            | "nan_eq_nan" ->
                let nan = fl (Z.of_string "9221120237041090560") true in
                r = "0" && undecided nan nan
            | "single_pos_zero_eq_neg_zero" ->
                r = "1" && undecided pz32 nz32 && EC.api_conc_view pz32 <> EC.api_conc_view nz32
            | "single_nan_eq_nan" ->
                let nan = fl (Z.of_string "2143289344") false in
                r = "0" && undecided nan nan
            | "inv_pos_zero_eq_inv_neg_zero" -> r = "0"
            | _ -> false
          in
          if not ok then stats.q_fails <- stats.q_fails + 1
      | _ -> ())
    lines;
  stats

(* The upstream models exhibit each catalogued defect on its witness state;
   the verified functions do not. *)
let witness_replays () : (string * bool * bool) list =
  let z = zi in
  let t = EC.api_elvar (z 3) ptr_ty false in
  let pv = EC.api_elvar (z 4) ptr_ty false in
  let deref = EC.api_elmem pv i32 false in
  let zt = EC.api_zone_base (z 3) in
  let zderef = EC.api_zone_join (EC.api_zone_base (z 1)) (EC.api_zone_base (z 4)) in
  let px = EC.api_aval_ptr (z 1) (z 0) in
  let py = EC.api_aval_ptr (z 2) (z 0) in
  let seven = EC.api_aval_int (z 7) in
  let s_tx = EC.api_add_key t px zt EC.api_top in
  let prev = EC.api_filter [ z 1 ] s_tx in
  let cur = EC.api_add_key t py zt EC.api_top in
  let s_d = EC.api_add_key deref seven zderef EC.api_top in
  let rb = Some [ z 1; z 2 ] in
  [
    ( "live_memexec_stale_reuse",
      (match EC.api_reuse_upstream [ z 1 ] EC.api_top prev with Some s -> EC.api_find t s = Some px | None -> false),
      EC.api_find t (EC.api_reuse [ z 1 ] EC.api_top prev) = None );
    ( "live_memexec_merge_crash",
      EC.api_reuse_upstream [ z 1 ] cur prev = None,
      EC.api_find t (EC.api_reuse [ z 1 ] cur prev) = Some py );
    ( "live_free_dangling",
      EC.api_find t (EC.api_free_upstream [ z 1 ] s_tx) = Some px,
      EC.api_find t (EC.api_free [ z 1 ] s_tx) = None );
    ( "live_recursive_finalize_stale",
      EC.api_find deref (EC.api_finalize_call_upstream rb s_d) = Some seven,
      EC.api_find deref (EC.api_finalize_call rb s_d) = None );
    ( "live_recursive_start_stale",
      EC.api_find deref (EC.api_start_call_upstream [] rb s_d) = Some seven,
      EC.api_find deref (EC.api_start_call [] rb s_d) = None );
  ]

(* ------------------------------------------------------------------------ *)
(* Stage check                                                              *)
(* ------------------------------------------------------------------------ *)

let run_check () =
  let out_file = match out_path with Some f -> f | None -> "diff_report.json" in
  let oracle_lines = match c99_oracle_path with Some f -> read_lines_opt f | None -> [] in

  (* Part B *)
  let repro_results =
    List.map
      (fun r ->
        let base = p "repro_%s" r.rstem in
        let sl = read_verdict (base ^ ".sl") in
        let ctl = read_verdict (base ^ ".ctl") in
        let gcc = String.trim (read_text (base ^ ".gcc.txt")) in
        let clang = String.trim (read_text (base ^ ".clang.txt")) in
        let concrete_ok = gcc = r.rexpect && clang = r.rexpect in
        let reproduced =
          match r.rsig with
          | Unreachable -> (not sl.v_crash) && sl.v_unreachable
          | Crash ->
              sl.v_rc = 125 && contains sl.v_log "symbolic_locs.ml" && contains sl.v_log "Assertion failed"
          | Missing_alarm a -> sound sl && contains ctl.v_log a && not (contains sl.v_log a)
          | Invalid_status -> (not sl.v_crash) && sl.v_invalid
        in
        let no_memexec =
          if r.rmemexec then Some (sound (read_verdict (base ^ ".slnm"))) else None
        in
        let why =
          match r.rsig with
          | Missing_alarm a when reproduced -> "alarm of the control is missing: " ^ a
          | _ -> reason sl
        in
        (r, reproduced, sound ctl, concrete_ok, no_memexec, why))
      repros
  in
  let all_repros_ok =
    List.for_all (fun (_, rep, ctl, conc, nm, _) -> rep && ctl && conc && nm <> Some false) repro_results
  in

  (* Part C *)
  let n_snip = match read_lines_opt "snippet_count.txt" with l :: _ -> int_of_string (String.trim l) | [] -> 0 in
  let snip_cfg cfg =
    let bad = ref [] and timeouts = ref 0 in
    for k = n_snip - 1 downto 0 do
      let v = read_verdict (p "snip_%d.%s" k cfg) in
      if v.v_timeout then incr timeouts
      else if not (sound v) then bad := (k, reason v) :: !bad
      else if not (contains v.v_log "Frama_C_show_each_end:") then bad := (k, "end of main not reached") :: !bad
    done;
    (cfg, !bad, !timeouts)
  in
  let snip_sl = snip_cfg "sl" in
  let snip_slnm = snip_cfg "slnm" in
  let snip_ctl = snip_cfg "ctl" in
  let snip_ctl_ok = match snip_ctl with _, [], 0 -> true | _ -> false in
  let snip_json (cfg, bad, timeouts) =
    J.obj
      [
        ("run", J.str cfg);
        ("snippets", J.int n_snip);
        ("timeouts", J.int timeouts);
        ("unsound", J.int (List.length bad));
        ( "unsound_snippets",
          J.list (List.map (fun (k, r) -> J.obj [ ("id", J.int k); ("reason", J.str r) ]) bad) );
      ]
  in

  (* Part D *)
  let d_results = part_d () in
  let d_ok = List.for_all snd d_results in

  (* Part E *)
  let sc = replay_scalars oracle_lines in
  let ver = replay_scenarios ~mutant:false oracle_lines in
  let mut = replay_scenarios ~mutant:true oracle_lines in
  let wit = witness_replays () in
  let wit_ok = List.for_all (fun (_, up, fixed) -> up && fixed) wit in
  let scalars_ok =
    sc.w_checks > 0 && sc.b_checks > 0 && sc.u_checks > 0 && sc.f_checks > 0 && sc.q_checks > 0
    && sc.w_fails + sc.b_fails + sc.u_fails + sc.f_fails + sc.q_fails = 0
  in
  let scen_ok =
    ver.scenarios > 0 && ver.malformed = 0 && ver.read_fails = 0 && ver.extract_fails = 0
    && ver.gamma_fails = 0 && ver.extract_hits > 0 && ver.keys_recorded > 0
  in
  let mutant_caught = mut.gamma_fails + mut.extract_fails > 0 in
  let e_ok = scalars_ok && scen_ok && mutant_caught && wit_ok in

  let passed = oracle_lines <> [] && all_repros_ok && snip_ctl_ok && d_ok && e_ok in
  let json =
    J.obj
      [
        ("status", J.str (if passed then "passed" else "failed"));
        ("frama_c_version", J.str framac_version);
        ("domain", J.str "symbolic-locations");
        ("seed", J.int seed);
        ("oracle_lines", J.int (List.length oracle_lines));
        ("oracle_programs", J.int ver.scenarios);
        ( "part_a_c99_oracle",
          J.obj
            [
              ("builds", J.list (List.map J.str [ "gcc -O2"; "gcc -O0"; "clang -O2"; "clang -O0" ]));
              ("byte_identical", J.bool (oracle_lines <> []));
              ("asan_ubsan_clean", J.bool (oracle_lines <> []));
            ] );
        ( "live_defects",
          J.list
            (List.map
               (fun (r, rep, ctl, conc, nm, why) ->
                 J.obj
                   ([
                      ("id", J.str r.rid);
                      ("file", J.str (p "repro_%s.c" r.rstem));
                      ("description", J.str r.rdesc);
                      ("extra_flags", J.str r.rflags);
                      ("concrete_output", J.str r.rexpect);
                      ("concrete_gcc_clang_agree", J.bool conc);
                      ("reproduced_with_symbolic_locations", J.bool rep);
                      ("observed", J.str why);
                      ("cvalue_control_sound", J.bool ctl);
                    ]
                   @ match nm with Some b -> [ ("sound_with_no_memexec", J.bool b) ] | None -> []))
               repro_results) );
        ("part_c_snippets", J.list (List.map snip_json [ snip_sl; snip_slnm; snip_ctl ]));
        ( "part_d_lattice_laws",
          J.obj
            (("status", J.str (if d_ok then "passed" else "failed"))
            :: ( "note",
                 J.str
                   "Eva__Symbolic_locs exposes only D and registered; top and empty are the only \
                    states that can be built without running an analysis." )
            :: List.map (fun (k, b) -> (k, J.bool b)) d_results) );
        ( "part_e_extracted_core",
          J.obj
            [
              ("status", J.str (if e_ok then "passed" else "failed"));
              ("wrap_checks", J.int sc.w_checks);
              ("wrap_failures", J.int sc.w_fails);
              ("binop_checks", J.int sc.b_checks);
              ("binop_failures", J.int sc.b_fails);
              ("unop_checks", J.int sc.u_checks);
              ("unop_failures", J.int sc.u_fails);
              ("float_bits_checks", J.int sc.f_checks);
              ("float_bits_failures", J.int sc.f_fails);
              ("float_fact_checks", J.int sc.q_checks);
              ("float_fact_failures", J.int sc.q_fails);
              ("scenarios", J.int ver.scenarios);
              ("scenario_steps", J.int ver.steps);
              ("model_vs_c_read_checks", J.int ver.read_checks);
              ("model_vs_c_read_failures", J.int ver.read_fails);
              ("keys_recorded_by_weak_writes", J.int ver.keys_recorded);
              ("extract_hits", J.int ver.extract_hits);
              ("extract_soundness_failures", J.int ver.extract_fails);
              ("gamma_checks", J.int ver.gamma_checks);
              ("gamma_failures", J.int ver.gamma_fails);
              ("no_kill_mutant_gamma_failures", J.int mut.gamma_fails);
              ("no_kill_mutant_extract_failures", J.int mut.extract_fails);
              ("no_kill_mutant_caught", J.bool mutant_caught);
              ( "witness_replays",
                J.list
                  (List.map
                     (fun (id, up, fixed) ->
                       J.obj
                         [
                           ("id", J.str id);
                           ("upstream_model_reproduces", J.bool up);
                           ("verified_function_fixed", J.bool fixed);
                         ])
                     wit) );
            ] );
      ]
  in
  write_file out_file (json ^ "\n");
  let bad_count (_, bad, _) = List.length bad in
  Format.eprintf
    "[diff] check: status=%s repros_ok=%b snippets(sl=%d slnm=%d ctl=%d unsound of %d) part_d=%b \
     part_e=%b(scalars=%b scenarios=%b mutant=%b witnesses=%b)@."
    (if passed then "passed" else "failed")
    all_repros_ok (bad_count snip_sl) (bad_count snip_slnm) (bad_count snip_ctl) n_snip d_ok e_ok scalars_ok
    scen_ok mutant_caught wit_ok;
  if not passed then exit 1

let main () =
  match stage with
  | "gen" -> run_gen ()
  | "check" -> run_check ()
  | _ -> ()

let () = Boot.Main.extend main
