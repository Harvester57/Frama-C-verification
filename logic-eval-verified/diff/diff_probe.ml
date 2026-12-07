(* Differential probe for the ACSL logic evaluation of Frama-C 34.0~beta Eva
   (legacy/eval_terms.ml, legacy/eval_annots.ml, legacy/logic_inout.ml,
   engine/transfer_logic.ml, engine/transfer_specification.ml).

   Ground truth is always a real C execution:
     A. the C99 oracle built four ways (gcc/clang, -O2/-O0) by run_diff.sh,
        byte-identical outputs required, plus an ASan/UBSan build;
     B. live `frama-c -eva` on one reproducer per catalogued defect; each
        reproducer is also compiled and run (gcc, clang, ASan/UBSan) and
        prints the concrete facts its annotations talk about;
     C. seeded generated C99 snippets whose annotations compare ACSL terms
        and memory predicates with the values printed by the compiled
        program (four compilers + ASan/UBSan per snippet);
     D. direct OCaml calls to the installed Ival lattice that Eva's logic
        evaluator is built on (laws, the two root mechanisms of catalogued
        defects, agreement with the extracted interval operations);
     E. replay of every oracle line against the extracted
        Logic_eval_core_rocq: concrete semantics equal to C, abstract
        results contain the concrete ones, reduction keeps the concrete
        state, the upstream `~` transcription and a wrong-polarity
        reduction are caught, and every negative witness is replayed.

   Two stages selected by DIFF_STAGE:
     gen    writes repro_*.c, snip_*.c, repro_files.txt, snippet_count.txt
            and runs.txt;
     check  reads concrete outputs and Frama-C logs, runs Parts D and E,
            and writes the JSON report to DIFF_OUT.

   Exit code:
     0  report status is "passed";
     1  report status is "failed" (a catalogued live defect did not
        reproduce, a snippet was analyzed unsoundly, or a Part D/E check
        failed). *)

open Frama_c_kernel
module EC = Logic_eval_core_rocq

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON, text helpers                                  *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> ( try int_of_string (String.trim s) with _ -> default)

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
          if String.length l > 0 && l.[String.length l - 1] = '\r' then String.sub l 0 (String.length l - 1)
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

(* Runs of blanks become one space. *)
let squash (s : string) : string =
  let buf = Buffer.create (String.length s) in
  let blank = ref false in
  String.iter
    (fun c ->
      if c = ' ' || c = '\t' then blank := true
      else (
        if !blank then Buffer.add_char buf ' ';
        blank := false;
        Buffer.add_char buf c))
    s;
  Buffer.contents buf
let words s = List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim s))

(* ------------------------------------------------------------------------ *)
(* Part B: reproducers of the catalogued live defects                       *)
(* ------------------------------------------------------------------------ *)

type repro = {
  rstem : string;
  rissue : int; (* issue of Harvester57/Frama-C-verification *)
  rdesc : string;
  rcrash : bool; (* the analyzer stops on an internal error *)
  rmust : string list; (* every string occurs in the Frama-C log, spaces squashed *)
  robserved : string;
  rexpect : string; (* concrete output *)
  rsrc : string;
}

let repros =
  [
    {
      rstem = "bnot_unsigned_etype";
      rissue = 82;
      rdesc =
        "`~` on an unsigned C operand hidden behind a logic coercion is evaluated with the 32-bit unsigned \
         complement while ACSL defines it on mathematical integers; a true assertion gets status invalid and \
         the rest of the function is lost.";
      rcrash = false;
      rmust = [ "assertion 'neg' got status invalid"; "NON TERMINATING FUNCTION" ];
      robserved = "true assertion got status invalid, reachable program point lost";
      rexpect = "neg=1 reached=1";
      rsrc =
        {|#include <stdio.h>
volatile unsigned nd;
int reached;
int main(void) {
  unsigned u = nd;
  long long m = -(long long)u - 1;
  /*@ check ctl: -(u + 0) - 1 < 0; */
  /*@ assert neg: ~(u + 0) < 0; */
  reached = 1;
  printf("neg=%d reached=%d\n", m < 0, reached);
  return 0;
}
|};
    };
    {
      rstem = "nexists_positive_reduce";
      rissue = 83;
      rdesc =
        "Reduction by a negated existential assumes the body true instead of false; the state that satisfies \
         the assertion is dropped.";
      rcrash = false;
      rmust = [ "check 'c' got status invalid" ];
      robserved = "true check got status invalid after the reduction";
      rexpect = "x=0";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
int main(void) {
  int x = nondet ? 1 : 0;
  /*@ assert a: !(\exists integer i; x == 1); */
  /*@ check c: x == 0; */
  printf("x=%d\n", x);
  return 0;
}
|};
    };
    {
      rstem = "not_aligned_reduce";
      rissue = 84;
      rdesc = "Reduction by `!\\aligned(p, n)` ignores the polarity and keeps the aligned addresses only.";
      rcrash = false;
      rmust = [ "check 'c' got status invalid" ];
      robserved = "true check got status invalid after the reduction";
      rexpect = "off=1";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
int t[2];
int main(void) {
  char *p = nondet ? (char *)t : (char *)t + 1;
  /*@ assert a: !\aligned(p, 4); */
  /*@ check c: p == (char *)t + 1; */
  printf("off=%d\n", (int)(p - (char *)t));
  return 0;
}
|};
    };
    {
      rstem = "subset_maybe_empty";
      rissue = 85;
      rdesc =
        "`\\subset` concludes from the over-approximation of a set that may be empty, on either side; a true \
         inclusion gets status invalid.";
      rcrash = false;
      rmust = [ "check 'c1' got status invalid"; "check 'c2' got status invalid" ];
      robserved = "two true checks got status invalid";
      rexpect = "n=5 m=-1 x=0";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
int main(void) {
  int n = nondet ? -1 : 5;
  int m = nondet ? 5 : -1;
  int x = 0;
  /*@ check c1: \subset(x, (0 .. n)); */
  /*@ check c2: \subset((0 .. m), (10 .. 20)); */
  printf("n=%d m=%d x=%d\n", n, m, x);
  return 0;
}
|};
    };
    {
      rstem = "not_initialized_aggregate";
      rissue = 86;
      rdesc =
        "Reduction by `!\\initialized(&s)` on an aggregate requires every member to be uninitialized; the \
         state where one member is initialized is dropped.";
      rcrash = false;
      rmust = [ "NON TERMINATING FUNCTION" ];
      robserved = "reachable program point lost";
      rexpect = "reached=1 a=1";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
struct S {
  int a;
  int b;
};
int main(void) {
  struct S s;
  int reached = 0;
  s.a = 1;
  if (nondet) s.b = 2;
  /*@ assert a: !\initialized(&s); */
  reached = 1;
  printf("reached=%d a=%d\n", reached, s.a);
  return 0;
}
|};
    };
    {
      rstem = "bool_cast_noop";
      rissue = 87;
      rdesc =
        "A logic cast to `_Bool` from an unsigned type of at most 8 bits is treated as a no-op; `(_Bool)2 == \
         1` gets status invalid.";
      rcrash = false;
      rmust = [ "check 'c1' got status invalid" ];
      robserved = "true check got status invalid";
      rexpect = "b=1";
      rsrc =
        {|#include <stdio.h>
int main(void) {
  unsigned char c = 2;
  /*@ check c1: (_Bool)c == 1; */
  printf("b=%d\n", (int)(_Bool)c);
  return 0;
}
|};
    };
    {
      rstem = "block_length_etype_crash";
      rissue = 88;
      rdesc =
        "`\\block_length` is evaluated with a pointer type; an integer-only operator applied to it aborts \
         the analyzer.";
      rcrash = true;
      rmust = [ "eval_terms.ml" ];
      robserved = "internal error in eval_terms.ml";
      rexpect = "rem=0";
      rsrc =
        {|#include <stdio.h>
int a[4];
int main(void) {
  int *p = a;
  /*@ check c: \block_length(p) % sizeof(int) == 0; */
  printf("rem=%d\n", (int)(sizeof a % sizeof(int)));
  return *p;
}
|};
    };
    {
      rstem = "float_to_int_cast_range";
      rissue = 89;
      rdesc =
        "A logic cast of a floating-point value to an integer type keeps the part of the range that fits and \
         reports nothing for the rest; a property that fails on the truncated value gets status valid.";
      rcrash = false;
      rmust = [ "d IN [0. .. 3000000000.]"; "Assertions 1 valid 0 unknown 0 invalid 1 total"; "0 alarms generated" ];
      robserved = "check got status valid, with no alarm, although 3e9 does not fit in int";
      rexpect = "trunc=3000000000 wrapped=-1294967296";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
int main(void) {
  double d = nondet ? 0.0 : 3e9;
  long long t = (long long)d;
  int w = (int)(t - 4294967296LL);
  /*@ check c: (int)d >= 0; */
  printf("trunc=%lld wrapped=%d\n", t, w);
  return 0;
}
|};
    };
    {
      rstem = "integer_var_real_narrow_crash";
      rissue = 90;
      rdesc =
        "Reduction of an `integer` logic variable by an equality with a real constant stores a floating-point \
         value in it; the next integer operation aborts the analyzer.";
      rcrash = true;
      rmust = [ "ival.ml" ];
      robserved = "internal error in ival.ml";
      rexpect = "ok";
      rsrc =
        {|#include <stdio.h>
int main(void) {
  /*@ check c: \forall integer i; i == 0.5 ==> i + 1 > 0; */
  printf("ok\n");
  return 0;
}
|};
    };
    {
      rstem = "valid_const_empty";
      rissue = 91;
      rdesc =
        "`\\valid` on a pointer to a const-qualified type answers false before looking at the range; the \
         empty range `p + (1 .. 0)` gets status invalid.";
      rcrash = false;
      rmust = [ "check 'c1' got status invalid" ];
      robserved = "true check got status invalid";
      rexpect = "x=0";
      rsrc =
        {|#include <stdio.h>
int main(void) {
  int x = 0;
  const int *p = &x;
  /*@ check c1: \valid(p + (1 .. 0)); */
  printf("x=%d\n", *p);
  return 0;
}
|};
    };
    {
      rstem = "valid_label_ignored";
      rissue = 92;
      rdesc =
        "`\\valid{L}` is evaluated in the current state; a variable that is not yet in scope at L is reported \
         valid there.";
      rcrash = false;
      rmust = [ "Assertions 1 valid 0 unknown 0 invalid 1 total" ];
      robserved = "check got status valid although the variable does not exist at the label";
      rexpect = "r=2";
      rsrc =
        {|#include <stdio.h>
int main(void) {
  int r = 0;
  int n = 0;
L:
  r = 1;
  if (n++ < 0) goto L;
  {
    int y = 2;
    /*@ check c: \valid{L}(&y); */
    r = y;
  }
  printf("r=%d\n", r);
  return 0;
}
|};
    };
    {
      rstem = "inactive_behavior_invalid";
      rissue = 93;
      rdesc =
        "The postcondition of a behavior whose assumes clause is unknown, and false on every real \
         execution, is recorded as invalid.";
      rcrash = false;
      rmust = [ "postcondition got status invalid"; "Behavior may be inactive" ];
      robserved = "postcondition of an inactive behavior got status invalid";
      rexpect = "r=0";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
/*@ assigns \result \from a, b;
    behavior never:
      assumes a != b;
      ensures \result == 1; */
int f(int a, int b) {
  (void)a;
  (void)b;
  return 0;
}
int main(void) {
  int a = nondet;
  int b = a;
  int r = f(a, b);
  printf("r=%d\n", r);
  return 0;
}
|};
    };
    {
      rstem = "comprehension_under_separated";
      rissue = 94;
      rdesc =
        "A set comprehension keeps the under-approximation of its body although its condition may be false; \
         `\\separated` of the empty set gets status invalid.";
      rcrash = false;
      rmust = [ "check 'c' got status invalid" ];
      robserved = "true check got status invalid";
      rexpect = "c=0";
      rsrc =
        {|#include <stdio.h>
volatile int nondet;
int x;
int main(void) {
  int c = nondet;
  /*@ check c: \separated({ &x | integer i; c != 0 }, &x); */
  printf("c=%d\n", c);
  return 0;
}
|};
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Part C: generated snippets                                               *)
(* ------------------------------------------------------------------------ *)

(* An integer expression: its C text (computed in long long) and its ACSL
   text (mathematical integers).  Both denote the same value: leaves and
   products stay far below 2^62, and every conversion to a signed type is
   the wrap-around that gcc and clang implement. *)
type gexpr = { c : string; a : string }

let leaf () : gexpr =
  match rng_int 4 with
  | 0 -> { c = "(long long)a"; a = "a" }
  | 1 -> { c = "(long long)b"; a = "b" }
  | _ ->
      let k = rng_range (-300) 300 in
      { c = p "%dLL" k; a = p "%d" k }

let cast_types = [| "signed char"; "unsigned char"; "short"; "unsigned short"; "int"; "unsigned" |]

let rec gen_expr (depth : int) : gexpr =
  if depth <= 0 then leaf ()
  else
    match rng_int 9 with
    | 0 ->
        let x = leaf () and y = leaf () in
        { c = p "(%s * %s)" x.c y.c; a = p "(%s * %s)" x.a y.a }
    | 1 | 2 ->
        let x = gen_expr (depth - 1) and y = gen_expr (depth - 1) in
        { c = p "(%s + %s)" x.c y.c; a = p "(%s + %s)" x.a y.a }
    | 3 ->
        let x = gen_expr (depth - 1) and y = gen_expr (depth - 1) in
        { c = p "(%s - %s)" x.c y.c; a = p "(%s - %s)" x.a y.a }
    | 4 ->
        let x = gen_expr (depth - 1) in
        let k = (if rng_int 2 = 0 then 1 else -1) * rng_range 1 9 in
        if rng_int 2 = 0 then { c = p "(%s / %dLL)" x.c k; a = p "(%s / %d)" x.a k }
        else { c = p "(%s %% %dLL)" x.c k; a = p "(%s %% %d)" x.a k }
    | 5 | 6 ->
        let x = gen_expr (depth - 1) in
        let ty = cast_types.(rng_int (Array.length cast_types)) in
        { c = p "(long long)(%s)(%s)" ty x.c; a = p "(%s)(%s)" ty x.a }
    | 7 ->
        let x = gen_expr (depth - 1) in
        { c = p "(long long)(~(int)(%s))" x.c; a = p "(~(int)(%s))" x.a }
    | _ ->
        let x = gen_expr (depth - 1) in
        { c = p "(-(%s))" x.c; a = p "(-(%s))" x.a }

let rel_ops = [| "<"; "<="; ">"; ">="; "=="; "!=" |]
let n_obs = 4

let gen_snippet (k : int) : string =
  rng_reset (1000 + k);
  let ka = rng_range (-30000) 30000 and ka2 = rng_range (-30000) 30000 in
  let kb = rng_range (-30000) 30000 and kb2 = rng_range (-30000) 30000 in
  let ki = rng_range (-2) 9 and ki2 = rng_range (-2) 9 in
  let kj = rng_range (-2) 9 and kj2 = rng_range (-2) 9 in
  let rk = rng_range 0 7 in
  let rl = rng_range (rk - 1) 7 in
  let t0 = gen_expr 3 in
  let t1 = gen_expr 2 and t2 = gen_expr 2 in
  let op = rel_ops.(rng_int (Array.length rel_ops)) in
  let buf = Buffer.create 2048 in
  let add = Buffer.add_string buf in
  add (p "/* Generated snippet %d (seed %d). */\n" k seed);
  add "#ifdef __FRAMAC__\n";
  add (p "#include \"snip_%d_exp.h\"\n" k);
  add "void Frama_C_show_each_end(int);\n";
  add "#else\n#include <stdio.h>\n#endif\n";
  add "volatile int nd;\nint arr[8];\n";
  add "int main(void) {\n";
  add (p "  int a = nd ? %d : %d;\n" ka2 ka);
  add (p "  int b = nd ? %d : %d;\n" kb2 kb);
  add (p "  int i = nd ? %d : %d;\n" ki2 ki);
  add (p "  int j = nd ? %d : %d;\n" kj2 kj);
  add (p "  long long lhs = %s;\n" t1.c);
  add (p "  long long rhs = %s;\n" t2.c);
  add "  long long obs[4];\n";
  add (p "  obs[0] = %s;\n" t0.c);
  add (p "  obs[1] = (lhs %s rhs);\n" op);
  add "  obs[2] = (j < i) || (i >= 0 && j < 8);\n";
  add (p "  obs[3] = (j < i) || (%d < %d) || (j < %d) || (%d < i);\n" rl rk rk rl);
  add "  arr[0] = a + b;\n";
  add "#ifdef __FRAMAC__\n";
  add (p "  /*@ check o0: a == %d && b == %d ==> %s == E0; */\n" ka kb t0.a);
  add (p "  /*@ check o1: a == %d && b == %d ==> ((%s %s %s) <==> E1 != 0); */\n" ka kb t1.a op t2.a);
  add (p "  /*@ check o2: i == %d && j == %d ==> (\\valid(arr + (i .. j)) <==> E2 != 0); */\n" ki kj);
  add
    (p
       "  /*@ check o3: i == %d && j == %d ==> (\\separated(arr + (i .. j), arr + (%d .. %d)) <==> E3 != 0); */\n"
       ki kj rk rl);
  add "  Frama_C_show_each_end(a);\n";
  add "#else\n";
  add "  printf(\"%lld %lld %lld %lld\\n\", obs[0], obs[1], obs[2], obs[3]);\n";
  add "#endif\n";
  add "  return 0;\n}\n";
  ignore n_obs;
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Stage gen                                                                *)
(* ------------------------------------------------------------------------ *)

let fc_common = "frama-c -no-unicode -eva"

let run_gen () =
  let runs = Buffer.create 4096 in
  let add_run base cmd = Buffer.add_string runs (p "%s %d %s\n" base single_timeout cmd) in
  List.iter
    (fun r ->
      let file = p "repro_%s.c" r.rstem in
      write_file file r.rsrc;
      add_run (p "repro_%s.fc" r.rstem) (p "%s %s" fc_common file))
    repros;
  write_file "repro_files.txt" (String.concat "" (List.map (fun r -> p "repro_%s\n" r.rstem) repros));
  for k = 0 to random_cases - 1 do
    let file = p "snip_%d.c" k in
    write_file file (gen_snippet k);
    add_run (p "snip_%d.def" k) (p "%s %s" fc_common file);
    add_run (p "snip_%d.prec" k) (p "%s -eva-precision 5 %s" fc_common file)
  done;
  write_file "snippet_count.txt" (p "%d\n" random_cases);
  write_file "runs.txt" (Buffer.contents runs);
  Format.eprintf "[diff] gen: %d reproducers, %d snippets@." (List.length repros) random_cases

(* ------------------------------------------------------------------------ *)
(* Log classification                                                       *)
(* ------------------------------------------------------------------------ *)

type verdict = { v_rc : int; v_log : string; v_timeout : bool; v_crash : bool; v_unreachable : bool; v_invalid : bool }

let read_verdict (base : string) : verdict =
  let log = squash (read_text (base ^ ".log")) in
  let rc =
    match read_lines_opt (base ^ ".rc") with l :: _ -> ( try int_of_string (String.trim l) with _ -> -1) | [] -> -1
  in
  {
    v_rc = rc;
    v_log = log;
    v_timeout = rc = 124;
    v_crash = rc <> 0 && rc <> 124;
    v_unreachable = contains log "No logical properties have been reached" || contains log "NON TERMINATING FUNCTION";
    v_invalid = contains log "got status invalid";
  }

(* A sound run of a program whose annotations hold concretely. *)
let sound (v : verdict) : bool = (not v.v_crash) && (not v.v_timeout) && (not v.v_unreachable) && not v.v_invalid

let reason (v : verdict) : string =
  if v.v_timeout then "timeout"
  else if v.v_crash then p "exit code %d" v.v_rc
  else if v.v_invalid then "true annotation got status invalid"
  else if v.v_unreachable then "reachable program point lost"
  else "sound"

(* ------------------------------------------------------------------------ *)
(* Shared helpers on the extracted core                                     *)
(* ------------------------------------------------------------------------ *)

let zi = Z.of_int
let single = EC.api_itv_single
let rangez lo hi = EC.api_itv_range (Some lo) (Some hi)
let range lo hi = rangez (zi lo) (zi hi)
let mem = EC.api_itv_mem
let env_bytes (n : Z.t) : EC.model_env = fun _ -> EC.api_base_valid n false
let env_dead : EC.model_env = fun _ -> EC.api_base_invalid
let cell (i : EC.itv) : EC.acell = EC.api_cell_val (EC.api_aval_int i)

(* An abstract state and a concrete memory over the cells (1, 0), (2, 0), ... *)
let astate_of (cells : EC.itv list) : EC.astate =
  let rec go k = function [] -> EC.api_state_empty | i :: r -> EC.api_state_set (zi k) Z.zero (cell i) (go (k + 1) r) in
  go 1 cells

let cmem_of (vals : Z.t list) : EC.cmem =
 fun b o ->
  if not (Z.equal o Z.zero) then None
  else match List.nth_opt vals (Z.to_int b - 1) with Some v when Z.sign b > 0 -> Some (EC.VInt v) | _ -> None

let aenv_of (cells : EC.itv list) : EC.aenv =
  let s = astate_of cells in
  EC.api_env_make (env_bytes (zi 4)) s s []

let cenv_of (vals : Z.t list) : EC.cenv =
  let m = cmem_of vals in
  EC.api_cenv_make (env_bytes (zi 4)) m m []

let load k = EC.TLoad (EC.int_ty, EC.TAddr (zi k, Z.zero))
let cell_itv (a : EC.aenv) (k : int) : EC.itv option =
  match EC.api_state_find (zi k) Z.zero (EC.api_env_here a) with Some (EC.ACVal (EC.AInt i)) -> Some i | _ -> None

(* ------------------------------------------------------------------------ *)
(* Part D: installed Ival lattice                                           *)
(* ------------------------------------------------------------------------ *)

let part_d () : (string * bool) list * int * int =
  let r lo hi = Ival.inject_range (Some (zi lo)) (Some (zi hi)) in
  let guard f = try f () with _ -> false in
  let a = r 0 9 and b = r 5 20 in
  let half = Ival.inject_float_interval 0.5 0.5 in
  let all_int = Ival.inject_range None None in
  let uint_max = Z.pred (Z.shift_left Z.one 32) in
  let laws =
    [
      ("join_commutes", guard (fun () -> Ival.equal (Ival.join a b) (Ival.join b a)));
      ("join_upper_bound", guard (fun () -> Ival.is_included a (Ival.join a b) && Ival.is_included b (Ival.join a b)));
      ("narrow_lower_bound", guard (fun () -> Ival.is_included (Ival.narrow a b) a && Ival.is_included (Ival.narrow a b) b));
      ("narrow_disjoint_is_bottom", guard (fun () -> Ival.is_bottom (Ival.narrow (r 0 5) (r 10 20))));
      ("included_reflexive", guard (fun () -> Ival.is_included a a));
      ( "unsigned_not_stays_unsigned",
        guard (fun () ->
            Ival.min_and_max (Ival.bitwise_unsigned_not ~size:32 (Ival.inject_range (Some Z.zero) (Some uint_max)))
            = (Some Z.zero, Some uint_max)) );
      ( "signed_not_is_negative_on_naturals",
        guard (fun () ->
            match Ival.min_and_max (Ival.bitwise_signed_not (Ival.inject_range (Some Z.zero) (Some uint_max))) with
            | _, Some m -> Z.equal m Z.minus_one
            | _ -> false) );
      ("narrow_top_integer_with_float_is_float", guard (fun () -> Ival.is_float (Ival.narrow all_int half)));
      ( "add_int_on_that_float_asserts",
        try
          ignore (Ival.add_int (Ival.narrow all_int half) Ival.one);
          false
        with
        | Assert_failure _ -> true
        | _ -> false );
      ( "cast_int_to_int_wraps",
        guard (fun () ->
            Ival.equal
              (Ival.cast_int_to_int ~size:(zi 8) ~signed:false (Ival.inject_singleton (zi 258)))
              (Ival.inject_singleton (zi 2))) );
    ]
  in
  (* Agreement of the extracted interval operations with the installed ones,
     on the bounds of plain ranges. *)
  rng_reset 7;
  let checks = ref 0 and fails = ref 0 in
  let cmp name (iv : Ival.t) (ev : EC.itv) =
    incr checks;
    let ok = try Ival.min_and_max iv = EC.api_itv_bounds ev with _ -> false in
    if not ok then (
      incr fails;
      if !fails <= 5 then Format.eprintf "[diff] part D mismatch on %s@." name)
  in
  for _ = 1 to 400 do
    let l1 = rng_range (-100000) 100000 in
    let h1 = l1 + rng_range 0 5000 in
    let l2 = rng_range (-100000) 100000 in
    let h2 = l2 + rng_range 0 5000 in
    let i1 = r l1 h1 and i2 = r l2 h2 in
    let e1 = range l1 h1 and e2 = range l2 h2 in
    cmp "add" (Ival.add_int i1 i2) (EC.add e1 e2);
    cmp "mul" (Ival.mul i1 i2) (EC.mul e1 e2);
    cmp "join" (Ival.join i1 i2) (EC.join e1 e2);
    cmp "signed_not" (Ival.bitwise_signed_not i1) (EC.bitwise_signed_not e1);
    let bits = [| 8; 16; 32 |].(rng_int 3) and sg = rng_int 2 = 0 in
    cmp "cast" (Ival.cast_int_to_int ~size:(zi bits) ~signed:sg i1) (EC.cast (zi bits) sg e1);
    incr checks;
    let narrow_ok =
      match EC.narrow e1 e2 with
      | EC.Bottom -> Ival.is_bottom (Ival.narrow i1 i2)
      | EC.Value t -> ( try Ival.min_and_max (Ival.narrow i1 i2) = EC.api_itv_bounds t with _ -> false)
    in
    if not narrow_ok then incr fails
  done;
  (laws, !checks, !fails)

(* ------------------------------------------------------------------------ *)
(* Part E: extracted Logic_eval_core_rocq against the C99 oracle            *)
(* ------------------------------------------------------------------------ *)

type e_stats = {
  mutable lines : int;
  mutable malformed : int;
  mutable conc_checks : int;
  mutable conc_fails : int;
  mutable abs_checks : int;
  mutable abs_answers : int;
  mutable abs_fails : int;
  mutable status_checks : int;
  mutable status_decided : int;
  mutable status_fails : int;
  mutable reduce_checks : int;
  mutable reduce_fails : int;
  mutable wrong_polarity_caught : int;
  mutable ubnot_checks : int;
  mutable ubnot_upstream_caught : int;
  mutable valid_checks : int;
  mutable sep_checks : int;
}

let new_stats () =
  {
    lines = 0;
    malformed = 0;
    conc_checks = 0;
    conc_fails = 0;
    abs_checks = 0;
    abs_answers = 0;
    abs_fails = 0;
    status_checks = 0;
    status_decided = 0;
    status_fails = 0;
    reduce_checks = 0;
    reduce_fails = 0;
    wrong_polarity_caught = 0;
    ubnot_checks = 0;
    ubnot_upstream_caught = 0;
    valid_checks = 0;
    sep_checks = 0;
  }

let binop_of = function
  | "add" -> Some EC.BAdd
  | "sub" -> Some EC.BSub
  | "mul" -> Some EC.BMul
  | "div" -> Some EC.BDiv
  | "mod" -> Some EC.BMod
  | _ -> None

let unop_of = function "neg" -> Some EC.UNeg | "bnot" -> Some EC.UBNot | "lnot" -> Some EC.ULNot | _ -> None

let rel_of = function
  | "lt" -> Some EC.RLt
  | "le" -> Some EC.RLe
  | "gt" -> Some EC.RGt
  | "ge" -> Some EC.RGe
  | "eq" -> Some EC.REq
  | "ne" -> Some EC.RNe
  | _ -> None

(* An interval around v; one time in four the singleton. *)
let around (v : Z.t) : EC.itv =
  if rng_int 4 = 0 then single v else rangez (Z.sub v (zi (rng_int 50))) (Z.add v (zi (rng_int 50)))

let status_sound (s : EC.status) (b : bool) : bool =
  match s with EC.STrue -> b | EC.SFalse -> not b | EC.SUnknown -> true

let replay (lines : string list) : e_stats =
  let st = new_stats () in
  rng_reset 99;
  let conc ok =
    st.conc_checks <- st.conc_checks + 1;
    if not ok then st.conc_fails <- st.conc_fails + 1
  in
  (* The concrete evaluation of [t] on the cells [vals] is [r]; its abstract
     evaluation on intervals around the cells contains [r]. *)
  let term_check (t : EC.term) (vals : Z.t list) (r : Z.t) =
    conc (match EC.api_concrete_term (cenv_of vals) t with Some (EC.VInt x) -> Z.equal x r | _ -> false);
    st.abs_checks <- st.abs_checks + 1;
    match EC.api_eval_term (aenv_of (List.map around vals)) t with
    | Some (EC.AInt i) ->
        st.abs_answers <- st.abs_answers + 1;
        if not (mem r i) then st.abs_fails <- st.abs_fails + 1
    | Some (EC.APtr _) -> st.abs_fails <- st.abs_fails + 1
    | None -> ()
  in
  let status_check (s : EC.status) (b : bool) =
    st.status_checks <- st.status_checks + 1;
    if s <> EC.SUnknown then st.status_decided <- st.status_decided + 1;
    if not (status_sound s b) then st.status_fails <- st.status_fails + 1
  in
  let z = Z.of_string in
  List.iter
    (fun line ->
      st.lines <- st.lines + 1;
      try
        match words line with
        | [ "cast"; bits; sg; v; r ] ->
            term_check (EC.TCast (z bits, sg = "1", load 1)) [ z v ] (z r)
        | [ "bin"; op; a; b; r ] -> (
            match binop_of op with
            | Some o -> term_check (EC.TBinop (o, load 1, load 2)) [ z a; z b ] (z r)
            | None -> st.malformed <- st.malformed + 1)
        | [ "un"; op; a; r ] -> (
            match unop_of op with
            | Some o -> term_check (EC.TUnop (o, load 1)) [ z a ] (z r)
            | None -> st.malformed <- st.malformed + 1)
        | [ "ubnot"; a; r ] ->
            (* u is a 32-bit unsigned cell; ~(u + 0) is -u - 1 in ACSL, and
               its conversion to unsigned is the C result. *)
            let a = z a and r = z r in
            let u = EC.TLoad (EC.LInt (zi 32, false), EC.TAddr (Z.one, Z.zero)) in
            let t = EC.TUnop (EC.UBNot, EC.TBinop (EC.BAdd, u, EC.TConst Z.zero)) in
            let math = Z.pred (Z.neg a) in
            conc (match EC.api_concrete_term (cenv_of [ a ]) t with Some (EC.VInt x) -> Z.equal x math | _ -> false);
            conc
              (match EC.api_concrete_term (cenv_of [ a ]) (EC.TCast (zi 32, false, t)) with
              | Some (EC.VInt x) -> Z.equal x r
              | _ -> false);
            let uint = rangez Z.zero (Z.pred (Z.shift_left Z.one 32)) in
            let env = aenv_of [ uint ] in
            st.ubnot_checks <- st.ubnot_checks + 1;
            st.abs_checks <- st.abs_checks + 1;
            (match EC.api_eval_term env t with
            | Some (EC.AInt i) ->
                st.abs_answers <- st.abs_answers + 1;
                if not (mem math i) then st.abs_fails <- st.abs_fails + 1
            | _ -> st.abs_fails <- st.abs_fails + 1);
            (match EC.api_eval_term_upstream env t with
            | Some (EC.AInt i) when not (mem math i) -> st.ubnot_upstream_caught <- st.ubnot_upstream_caught + 1
            | _ -> ())
        | [ "rel"; op; a; b; r ] -> (
            match rel_of op with
            | Some o ->
                let a = z a and b = z b and r = r = "1" in
                let pr = EC.PRel (o, load 1, load 2) in
                let ce = cenv_of [ a; b ] in
                conc (EC.api_concrete_pred ce pr = Some r);
                let env = aenv_of [ around a; around b ] in
                status_check (EC.api_eval_pred env pr) r;
                status_check (EC.api_eval_pred env (EC.PNot pr)) (not r);
                let keeps env' =
                  match (cell_itv env' 1, cell_itv env' 2) with Some i, Some j -> mem a i && mem b j | _ -> false
                in
                st.reduce_checks <- st.reduce_checks + 1;
                (match EC.api_reduce env r pr with
                | Some env' when keeps env' -> ()
                | _ -> st.reduce_fails <- st.reduce_fails + 1);
                (match EC.api_reduce env (not r) pr with
                | Some env' when keeps env' -> ()
                | _ -> st.wrong_polarity_caught <- st.wrong_polarity_caught + 1)
            | None -> st.malformed <- st.malformed + 1)
        | [ "valid"; n; off; es; lo; hi; r ] ->
            let n = z n and off = z off and es = z es and lo = z lo and hi = z hi and r = r = "1" in
            let env = env_bytes n in
            st.valid_checks <- st.valid_checks + 1;
            conc (EC.api_concrete_valid env true es Z.one off lo hi = r);
            conc (EC.api_concrete_valid env false es Z.one off lo hi = r);
            status_check (EC.api_valid env true es [ (Z.one, single off) ] (single lo) (single hi)) r;
            (* A wider abstract argument is sound for every concretization;
               the oracle gives one of them. *)
            status_check (EC.api_valid env true es [ (Z.one, around off) ] (around lo) (around hi)) r;
            status_check (EC.api_valid env_dead true es [ (Z.one, single off) ] (single lo) (single hi)) (Z.lt hi lo)
        | [ "sep"; es1; o1; l1; h1; es2; o2; l2; h2; r ] ->
            let es1 = z es1 and o1 = z o1 and l1 = z l1 and h1 = z h1 in
            let es2 = z es2 and o2 = z o2 and l2 = z l2 and h2 = z h2 and r = r = "1" in
            st.sep_checks <- st.sep_checks + 1;
            conc (EC.api_concrete_separated es1 Z.one o1 l1 h1 es2 Z.one o2 l2 h2 = r);
            conc (EC.api_concrete_separated es1 Z.one o1 l1 h1 es2 (zi 2) o2 l2 h2);
            status_check
              (EC.api_separated es1 [ (Z.one, single o1) ] (single l1) (single h1) es2 [ (Z.one, single o2) ] (single l2)
                 (single h2))
              r;
            status_check
              (EC.api_separated es1 [ (Z.one, around o1) ] (single l1) (single h1) es2 [ (Z.one, around o2) ] (single l2)
                 (single h2))
              r
        | [] -> ()
        | _ -> st.malformed <- st.malformed + 1
      with _ -> st.malformed <- st.malformed + 1)
    lines;
  st

(* The upstream models exhibit each catalogued defect on its witness state;
   the verified functions do not. *)
let witness_replays () : (string * bool * bool) list =
  let z = zi in
  let env4 = env_bytes (z 4) in
  let uint = rangez Z.zero (Z.pred (Z.shift_left Z.one 32)) in
  let u = EC.TLoad (EC.LInt (z 32, false), EC.TAddr (Z.one, Z.zero)) in
  let bnot_neg = EC.PRel (EC.RLt, EC.TUnop (EC.UBNot, EC.TBinop (EC.BAdd, u, EC.TConst Z.zero)), EC.TConst Z.zero) in
  let x_eq_1 = EC.PRel (EC.REq, load 1, EC.TConst Z.one) in
  let a01 = aenv_of [ range 0 1 ] in
  let cell_has env' v = match cell_itv env' 1 with Some i -> mem (z v) i | None -> false in
  let sing v = EC.api_set_make (Some (single (z v))) (Some (single (z v))) false in
  let s_0_n = EC.api_set_make (Some (range 0 5)) None true in
  let s_10_20 = EC.api_set_make (Some (range 10 20)) (Some (range 10 20)) false in
  let big = range 0 3000000000 in
  let p0 = [ (Z.one, single Z.zero) ] in
  [
    ( "live_bnot_unsigned_etype",
      EC.api_eval_pred_upstream (aenv_of [ uint ]) bnot_neg = EC.SFalse,
      EC.api_eval_pred (aenv_of [ uint ]) bnot_neg = EC.STrue );
    ( "live_nexists_positive_reduce",
      (match EC.api_reduce_nexists_upstream a01 Z.zero Z.zero x_eq_1 with
      | Some e -> not (cell_has e 0)
      | None -> false),
      match EC.api_reduce_nexists a01 Z.zero Z.zero x_eq_1 with Some e -> cell_has e 0 | None -> false );
    ( "live_not_aligned_reduce",
      (match EC.api_reduce_aligned_upstream false (range 0 1) (z 4) with Some t -> not (mem Z.one t) | None -> false),
      match EC.api_reduce_aligned false (range 0 1) (z 4) with Some t -> mem Z.one t | None -> false );
    ( "live_subset_maybe_empty",
      EC.api_subset_upstream s_0_n s_10_20 = EC.SFalse,
      EC.api_subset s_0_n s_10_20 = EC.SUnknown && EC.api_subset (sing 0) s_0_n = EC.SUnknown );
    ( "live_not_initialized_aggregate",
      EC.api_reduce_not_initialized_upstream [ EC.FInit; EC.FMaybe ] = None,
      EC.api_reduce_not_initialized [ EC.FInit; EC.FMaybe ] = Some [ EC.FInit; EC.FMaybe ] );
    ( "live_bool_cast_noop",
      (let r = EC.api_cast_bool_upstream (z 8) false (single (z 2)) in
       mem (z 2) r && not (mem Z.one r)),
      mem Z.one (EC.api_cast_bool (z 8) false (single (z 2))) );
    ( "live_block_length_etype_crash",
      EC.api_int_only_res_type EC.api_block_length_etype_upstream = None,
      EC.api_int_only_res_type EC.api_block_length_etype <> None );
    ( "live_float_to_int_cast_range",
      (match EC.api_cast_f2i_upstream (z 32) big with Some t -> not (mem (Z.of_string "3000000000") t) | None -> false),
      EC.api_cast_f2i (z 32) big = None );
    ( "live_integer_var_real_narrow_crash",
      EC.api_num_add_int (EC.api_narrow_by_real_upstream (EC.NInt (range 0 1))) Z.one = None,
      EC.api_num_add_int (EC.api_narrow_by_real (EC.NInt (range 0 1))) Z.one <> None );
    ( "live_valid_const_empty",
      EC.api_valid_const_upstream true env4 true (z 4) p0 (single Z.one) (single Z.zero) = EC.SFalse,
      EC.api_valid_const true env4 true (z 4) p0 (single Z.one) (single Z.zero) = EC.STrue );
    ( "live_valid_label_ignored",
      EC.api_valid_at_upstream env4 env_dead true (z 4) p0 (single Z.zero) (single Z.zero) = EC.STrue,
      EC.api_valid_at env4 env_dead true (z 4) p0 (single Z.zero) (single Z.zero) = EC.SFalse );
    ( "live_inactive_behavior_invalid",
      EC.api_behavior_clause_upstream EC.SUnknown EC.SFalse = EC.SFalse,
      EC.api_behavior_clause EC.SUnknown EC.SFalse = EC.SUnknown );
    ( "live_comprehension_under_separated",
      EC.api_set_separated (EC.api_comprehension_upstream (sing 0)) (sing 0) = EC.SFalse,
      EC.api_set_separated (EC.api_comprehension (sing 0)) (sing 0) = EC.SUnknown );
  ]

(* Annotation and contract transfer on the extracted core. *)
let transfer_checks () : (string * bool) list =
  let z = zi in
  let env = aenv_of [ range 0 9; range 0 9 ] in
  let env3 = aenv_of [ single (z 3); range 0 9 ] in
  let ce = cenv_of [ z 3; z 3 ] in
  let x_le_5 = EC.PRel (EC.RLe, load 1, EC.TConst (z 5)) in
  let x_gt_20 = EC.PRel (EC.RGt, load 1, EC.TConst (z 20)) in
  let keeps e = match cell_itv e 1 with Some i -> mem (z 3) i | None -> false in
  let narrowed e = match cell_itv e 1 with Some i -> not (mem (z 9) i) | None -> false in
  let bh_lo = { EC.bh_assumes = x_le_5; bh_ensures = EC.PTrue } in
  let bh_hi = { EC.bh_assumes = EC.PNot x_le_5; bh_ensures = EC.PTrue } in
  let contract =
    { EC.ct_requires = x_le_5; ct_assigns = [ EC.TAddr (z 2, Z.zero) ]; ct_behaviors = [ bh_lo; bh_hi ] }
  in
  [
    ( "assert_reduces_and_keeps_the_concrete_state",
      match EC.api_annot EC.KAssert env x_le_5 with EC.SUnknown, Some e -> keeps e && narrowed e | _ -> false );
    ( "check_does_not_reduce",
      match EC.api_annot EC.KCheck env x_le_5 with EC.SUnknown, Some e -> keeps e && not (narrowed e) | _ -> false );
    ( "admit_reduces",
      match EC.api_annot EC.KAdmit env x_le_5 with _, Some e -> keeps e && narrowed e | _ -> false );
    ("false_assert_is_bottom", match EC.api_annot EC.KAssert env x_gt_20 with EC.SFalse, None -> true | _ -> false);
    ("false_check_keeps_the_state", match EC.api_annot EC.KCheck env x_gt_20 with EC.SFalse, Some _ -> true | _ -> false);
    ("concrete_assert_holds", EC.api_concrete_pred ce x_le_5 = Some true);
    ( "assigns_zone_contains_the_assigned_cell",
      match EC.api_locs_zone env contract.EC.ct_assigns with
      | Some zone -> EC.api_in_zone zone (z 2) Z.zero && not (EC.api_in_zone zone Z.one Z.zero)
      | None -> false );
    ( "call_keeps_the_unassigned_cell_and_forgets_the_assigned_one",
      match EC.api_call env contract with
      | Some e -> ( keeps e && match cell_itv e 2 with Some i -> mem (z 3) i && mem (z 1000) i | None -> true)
      | None -> false );
    ("complete_behaviors", EC.api_complete env3 [ bh_lo; bh_hi ] = EC.STrue);
    ("disjoint_behaviors", EC.api_disjoint env3 [ bh_lo; bh_hi ] = EC.STrue);
    ("overlapping_behaviors_not_disjoint", EC.api_disjoint env3 [ bh_lo; bh_lo ] = EC.SFalse);
    ("incomplete_behaviors_not_complete", EC.api_complete env3 [ bh_hi ] = EC.SFalse);
    ("imprecise_state_gives_unknown", EC.api_complete env [ bh_lo; bh_hi ] = EC.SUnknown);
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
        let v = read_verdict (base ^ ".fc") in
        let gcc = String.trim (read_text (base ^ ".gcc.txt")) in
        let clang = String.trim (read_text (base ^ ".clang.txt")) in
        let concrete_ok = gcc = r.rexpect && clang = r.rexpect in
        let reproduced =
          (not v.v_timeout)
          && (if r.rcrash then v.v_crash else v.v_rc = 0)
          && List.for_all (contains v.v_log) r.rmust
        in
        (r, reproduced, concrete_ok, v))
      repros
  in
  let all_repros_ok = List.for_all (fun (_, rep, conc, _) -> rep && conc) repro_results in

  (* Part C *)
  let n_snip = match read_lines_opt "snippet_count.txt" with l :: _ -> int_of_string (String.trim l) | [] -> 0 in
  let snip_cfg cfg =
    let bad = ref [] and timeouts = ref 0 and valid = ref 0 in
    for k = n_snip - 1 downto 0 do
      let v = read_verdict (p "snip_%d.%s" k cfg) in
      if v.v_timeout then incr timeouts
      else if not (sound v) then bad := (k, reason v) :: !bad
      else if not (contains v.v_log "Frama_C_show_each_end:") then bad := (k, "end of main not reached") :: !bad
      else
        List.iter
          (fun l ->
            match words l with
            | "Assertions" :: n :: "valid" :: _ -> ( try valid := !valid + int_of_string n with _ -> ())
            | _ -> ())
          (String.split_on_char '\n' v.v_log)
    done;
    (cfg, !bad, !timeouts, !valid)
  in
  let snip_def = snip_cfg "def" in
  let snip_prec = snip_cfg "prec" in
  let snip_ok = List.for_all (fun (_, bad, tmo, _) -> bad = [] && tmo = 0) [ snip_def; snip_prec ] && n_snip > 0 in
  let snip_json (cfg, bad, timeouts, valid) =
    J.obj
      [
        ("run", J.str cfg);
        ("snippets", J.int n_snip);
        ("checks", J.int (4 * n_snip));
        ("checks_proved_valid", J.int valid);
        ("timeouts", J.int timeouts);
        ("unsound", J.int (List.length bad));
        ("unsound_snippets", J.list (List.map (fun (k, r) -> J.obj [ ("id", J.int k); ("reason", J.str r) ]) bad));
      ]
  in

  (* Part D *)
  let d_laws, d_checks, d_fails = part_d () in
  let d_ok = List.for_all snd d_laws && d_checks > 0 && d_fails = 0 in

  (* Part E *)
  let st = replay oracle_lines in
  let wit = witness_replays () in
  let wit_ok = List.for_all (fun (_, up, fixed) -> up && fixed) wit in
  let tr = transfer_checks () in
  let tr_ok = List.for_all snd tr in
  let replay_ok =
    st.lines > 0 && st.malformed = 0 && st.conc_checks > 0 && st.conc_fails = 0 && st.abs_answers > 0
    && st.abs_fails = 0 && st.status_decided > 0 && st.status_fails = 0 && st.reduce_checks > 0
    && st.reduce_fails = 0 && st.valid_checks > 0 && st.sep_checks > 0
  in
  let mutants_caught = st.ubnot_upstream_caught > 0 && st.wrong_polarity_caught > 0 in
  let e_ok = replay_ok && mutants_caught && wit_ok && tr_ok in

  let passed = oracle_lines <> [] && all_repros_ok && snip_ok && d_ok && e_ok in
  let json =
    J.obj
      [
        ("status", J.str (if passed then "passed" else "failed"));
        ("frama_c_version", J.str framac_version);
        ("subsystem", J.str "eva-logic-evaluation");
        ("seed", J.int seed);
        ("oracle_lines", J.int (List.length oracle_lines));
        ("oracle_programs", J.int 1);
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
               (fun (r, rep, conc, v) ->
                 J.obj
                   [
                     ("id", J.str ("live_" ^ r.rstem));
                     ("issue", J.int r.rissue);
                     ("file", J.str (p "repro_%s.c" r.rstem));
                     ("description", J.str r.rdesc);
                     ("failure_class", J.str (if r.rcrash then "crash" else "soundness"));
                     ("concrete_output", J.str r.rexpect);
                     ("concrete_gcc_clang_agree", J.bool conc);
                     ("log_evidence", J.list (List.map J.str r.rmust));
                     ("frama_c_exit_code", J.int v.v_rc);
                     ("reproduced_on_live_frama_c", J.bool rep);
                     ("observed", J.str (if rep then r.robserved else "not reproduced: " ^ reason v));
                   ])
               repro_results) );
        ("part_c_snippets", J.list (List.map snip_json [ snip_def; snip_prec ]));
        ( "part_d_installed_ival",
          J.obj
            (("status", J.str (if d_ok then "passed" else "failed"))
            :: ("extracted_against_installed_checks", J.int d_checks)
            :: ("extracted_against_installed_failures", J.int d_fails)
            :: List.map (fun (k, b) -> (k, J.bool b)) d_laws) );
        ( "part_e_extracted_core",
          J.obj
            [
              ("status", J.str (if e_ok then "passed" else "failed"));
              ("oracle_lines_replayed", J.int st.lines);
              ("malformed_lines", J.int st.malformed);
              ("concrete_checks", J.int st.conc_checks);
              ("concrete_failures", J.int st.conc_fails);
              ("abstract_term_checks", J.int st.abs_checks);
              ("abstract_term_answers", J.int st.abs_answers);
              ("abstract_term_failures", J.int st.abs_fails);
              ("status_checks", J.int st.status_checks);
              ("status_decided", J.int st.status_decided);
              ("status_failures", J.int st.status_fails);
              ("reduction_checks", J.int st.reduce_checks);
              ("reduction_failures", J.int st.reduce_fails);
              ("wrong_polarity_reductions_caught", J.int st.wrong_polarity_caught);
              ("unsigned_bnot_checks", J.int st.ubnot_checks);
              ("unsigned_bnot_upstream_caught", J.int st.ubnot_upstream_caught);
              ("valid_lines", J.int st.valid_checks);
              ("separated_lines", J.int st.sep_checks);
              ("mutants_caught", J.bool mutants_caught);
              ("transfer_checks", J.obj (List.map (fun (k, b) -> (k, J.bool b)) tr));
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
  let bad_count (_, bad, _, _) = List.length bad in
  Format.eprintf
    "[diff] check: status=%s repros_ok=%b snippets(def=%d prec=%d unsound of %d) part_d=%b part_e=%b(replay=%b \
     mutants=%b witnesses=%b transfer=%b)@."
    (if passed then "passed" else "failed")
    all_repros_ok (bad_count snip_def) (bad_count snip_prec) n_snip d_ok e_ok replay_ok mutants_caught wit_ok tr_ok;
  List.iter
    (fun (r, rep, conc, v) ->
      if not (rep && conc) then
        Format.eprintf "[diff] reproducer %s: reproduced=%b concrete=%b (%s)@." r.rstem rep conc (reason v))
    repro_results;
  List.iter (fun (k, b) -> if not b then Format.eprintf "[diff] part D law failed: %s@." k) d_laws;
  List.iter (fun (k, b) -> if not b then Format.eprintf "[diff] transfer check failed: %s@." k) tr;
  List.iter
    (fun (id, up, fixed) -> if not (up && fixed) then Format.eprintf "[diff] witness %s: upstream=%b fixed=%b@." id up fixed)
    wit;
  if not passed then exit 1

let main () =
  match stage with
  | "gen" -> run_gen ()
  | "check" -> run_check ()
  | _ -> ()

let () = Boot.Main.extend main
