(* Differential probe for the equality domain of Frama-C 34.0~beta
   (plugins/eva/src/domains/equality/{hcexprs,equality,equality_domain}.ml).

   Ground truth is always a real C execution:
     A. the C99 equality oracle built four ways (gcc/clang, -O2/-O0) by
        run_diff.sh, byte-identical outputs required;
     B. live `frama-c -eva -eva-domains equality` on the 84 oracle programs
        under `-eva-equality-through-calls` {formals, all, none}, paired with
        a cvalue-only control;
     C. seeded generated C99 equality snippets (four compilers + ASan/UBSan
        per snippet), analyzed under {formals, all, none} + cvalue control;
     D. direct OCaml calls to the installed Eva__Equality.Set and
        Eva__Equality.Equality (algebraic laws + choose/cache probes).
   (Part E for extracted Equality_core_rocq hooks in at Phase 3; it links
   rocq/extracted/equality_diff_rocq.ml, extracted by rocq/ExtractDiff.v.)

   Two stages selected by DIFF_STAGE:
     gen    writes oracle_harness.c, snippets.c, repro_*.c, runs.txt,
            snippet_count.txt, repro_files.txt;
     check  reads concrete outputs and Frama-C logs, runs Part D, and writes
            the JSON report to DIFF_OUT.

   Exit code:
     0  report status is "passed" (4-way oracle agreed, all catalogued live
        defects reproduced, cvalue control sound, Part D checks completed);
     1  report status is "failed" (a catalogued live defect failed to
        reproduce, or cvalue control showed a soundness failure). *)

open Frama_c_kernel
open Eva__Hcexprs
module Eva_ast = Eva__Eva_ast
module Eq = Eva__Equality.Equality
module EqSet = Eva__Equality.Set
module EC = Equality_diff_rocq

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON, text helpers                                  *)
(* ------------------------------------------------------------------------ *)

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

(* ------------------------------------------------------------------------ *)
(* Value sets printed by Frama-C                                            *)
(* ------------------------------------------------------------------------ *)

type aset =
  | Top
  | Bot
  | Fin of Z.t list
  | Itv of Z.t option * Z.t option * Z.t * Z.t
  | Ptr of string * aset

let unparsed_values = ref 0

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
      && Z.equal (Z.erem v m) (Z.erem r m)
  | Ptr (_, off) -> aset_mem v off

(* ------------------------------------------------------------------------ *)
(* Parsing c99_equality_oracle.c                                            *)
(* ------------------------------------------------------------------------ *)

type param_spec = {
  pname : string;
  plo : string;
  phi : string;
  is_unsigned : bool;
}

type obs_spec = {
  oname : string;
  okind : string;
}

type prog_spec = {
  pid : int;
  pname : string;
  params : param_spec list;
  obs : obs_spec list;
  header : string;
  body_lines : string list;
}

let parse_oracle_c path =
  let lines = read_lines path in
  let helpers = Buffer.create 1024 in
  let in_helpers = ref false in
  let progs = ref [] in
  let cur = ref None in
  let finish_prog () =
    match !cur with
    | None -> ()
    | Some (id, name, ins, obs, hdr, body, _in_body, _seen_epi) ->
        let param_types =
          match String.index_opt hdr '(' with
          | None -> []
          | Some lp ->
              let rp = match String.rindex_opt hdr ')' with Some r -> r | None -> String.length hdr in
              let inside = String.sub hdr (lp + 1) (rp - lp - 1) in
              List.map String.trim (String.split_on_char ',' inside)
        in
        let params =
          List.mapi
            (fun idx (pn, lo, hi) ->
              let ty = match List.nth_opt param_types idx with Some t -> t | None -> "" in
              let is_u = contains ty "uint" || contains ty "unsigned" in
              { pname = pn; plo = lo; phi = hi; is_unsigned = is_u })
            (List.rev ins)
        in
        progs :=
          {
            pid = id;
            pname = name;
            params;
            obs = List.rev obs;
            header = hdr;
            body_lines = List.rev body;
          }
          :: !progs;
        cur := None
  in
  List.iter
    (fun line ->
      let t = String.trim line in
      if t = "/* HELPERS-BEGIN */" then in_helpers := true
      else if t = "/* HELPERS-END */" then in_helpers := false
      else if !in_helpers then begin
        Buffer.add_string helpers line;
        Buffer.add_char helpers '\n'
      end
      else if starts_with "/* PROG-BEGIN " t then begin
        let ws = words t in
        let id = ref 0 and name = ref "" in
        List.iter
          (fun w ->
            if starts_with "id=" w then id := int_of_string (String.sub w 3 (String.length w - 3))
            else if starts_with "name=" w then name := String.sub w 5 (String.length w - 5))
          ws;
        cur := Some (!id, !name, [], [], "", [], false, false)
      end
      else if starts_with "/* PROG-END " t then finish_prog ()
      else
        match !cur with
        | None -> ()
        | Some (id, name, ins, obs, hdr, body, in_body, seen_epi) ->
            if starts_with "/* IN " t then begin
              let ws = words t in
              match ws with
              | _ :: "IN" :: pn :: lo :: hi :: _ ->
                  cur := Some (id, name, (pn, lo, hi) :: ins, obs, hdr, body, in_body, seen_epi)
              | _ -> ()
            end
            else if starts_with "/* OBS " t then begin
              let ws = words t in
              match ws with
              | _ :: "OBS" :: on :: ok :: _ ->
                  cur := Some (id, name, ins, { oname = on; okind = ok } :: obs, hdr, body, in_body, seen_epi)
              | _ -> ()
            end
            else if (not in_body) && starts_with "static void prog_" t then
              cur := Some (id, name, ins, obs, line, body, false, seen_epi)
            else if (not in_body) && t = "{" then
              cur := Some (id, name, ins, obs, hdr, body, true, seen_epi)
            else if in_body && t = "/* EPILOGUE */" then
              cur := Some (id, name, ins, obs, hdr, body, true, true)
            else if in_body && not seen_epi then
              cur := Some (id, name, ins, obs, hdr, line :: body, true, seen_epi))
    lines;
  (Buffer.contents helpers, List.rev !progs)

(* Rewrite SNAP(pt, name); -> Frama_C_show_each_S_<id>_<pt>(name); *)
let rewrite_snap pid line =
  let t = String.trim line in
  if starts_with "SNAP(" t && contains t ");" then begin
    let lp = String.index t '(' in
    let rp = String.index t ')' in
    let inside = String.sub t (lp + 1) (rp - lp - 1) in
    match String.split_on_char ',' inside with
    | [ pt; nm ] -> p "    Frama_C_show_each_S_%d_%s(%s);" pid (String.trim pt) (String.trim nm)
    | _ -> line
  end
  else line

let gen_oracle_harness helpers progs =
  let buf = Buffer.create 65536 in
  Buffer.add_string buf "#include <stdint.h>\n#include <__fc_builtin.h>\n\n";
  Buffer.add_string buf helpers;
  Buffer.add_char buf '\n';
  List.iter
    (fun pr ->
      Buffer.add_string buf pr.header;
      Buffer.add_string buf "\n{\n";
      List.iter
        (fun l ->
          Buffer.add_string buf (rewrite_snap pr.pid l);
          Buffer.add_char buf '\n')
        pr.body_lines;
      let obs_args = String.concat ", " (List.map (fun o -> o.oname) pr.obs) in
      Buffer.add_string buf (p "    Frama_C_show_each_R_%d(%s);\n" pr.pid obs_args);
      Buffer.add_string buf "}\n\n")
    progs;
  Buffer.add_string buf "int main(void)\n{\n";
  Buffer.add_string buf (p "    int sel = Frama_C_interval(1, %d);\n" (List.length progs));
  Buffer.add_string buf "    switch (sel) {\n";
  List.iter
    (fun pr ->
      Buffer.add_string buf (p "    case %d: {\n" pr.pid);
      let call_args =
        List.mapi
          (fun idx pa ->
            let v = p "a_%d" idx in
            if pa.is_unsigned then
              Buffer.add_string buf (p "        uint32_t %s = Frama_C_unsigned_int_interval(%sU, %sU);\n" v pa.plo pa.phi)
            else
              Buffer.add_string buf (p "        int32_t %s = Frama_C_interval(%s, %s);\n" v pa.plo pa.phi);
            v)
          pr.params
      in
      Buffer.add_string buf (p "        prog_%d(%s);\n" pr.pid (String.concat ", " call_args));
      Buffer.add_string buf "        break;\n    }\n")
    progs;
  Buffer.add_string buf "    default: break;\n    }\n    return 0;\n}\n";
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Part C: Seeded random C99 equality snippets                              *)
(* ------------------------------------------------------------------------ *)

let gen_snippets n =
  rng_reset 101;
  let buf = Buffer.create 65536 in
  Buffer.add_string buf "#include <stdint.h>\n";
  Buffer.add_string buf "#ifdef FRAMA_C_HARNESS\n#include <__fc_builtin.h>\n#else\n#include <stdio.h>\n#include <stdlib.h>\n#endif\n\n";
  Buffer.add_string buf "static int32_t snip_helper(int32_t *p, int32_t d) { *p = *p + d; return *p; }\n\n";
  for k = 0 to n - 1 do
    let pattern = k mod 6 in
    let c1 = rng_range 1 7 in
    let c2 = rng_range (-5) 5 in
    Buffer.add_string buf (p "static void snip_%d(int32_t x, int32_t y, int32_t c)\n{\n" k);
    begin
      match pattern with
      | 0 ->
          (* Transitive scalar chain + branch equality + kill *)
          Buffer.add_string buf "    int32_t a = x;\n    int32_t b = a;\n";
          Buffer.add_string buf (p "    int32_t r0 = a + %d;\n    int32_t r1 = b + %d;\n" c1 c1);
          Buffer.add_string buf (p "    if (c != 0) { a = y + %d; }\n" c2);
          Buffer.add_string buf "    int32_t r2 = r0 - r1 + a;\n"
      | 1 ->
          (* Pointer aliasing + dereference *)
          Buffer.add_string buf "    int32_t a = x;\n    int32_t b = y;\n    int32_t t = a;\n";
          Buffer.add_string buf "    int32_t *p = (c != 0) ? &a : &b;\n";
          Buffer.add_string buf (p "    *p = *p + %d;\n" c1);
          Buffer.add_string buf "    int32_t r0 = a;\n    int32_t r1 = b;\n    int32_t r2 = t;\n"
      | 2 ->
          (* Array element aliasing + assume equality *)
          Buffer.add_string buf "    int32_t arr[4] = {x, y, x + 1, y + 1};\n";
          Buffer.add_string buf "    int32_t i = (c & 1);\n    int32_t j = ((c >> 1) & 1);\n";
          Buffer.add_string buf "    int32_t r0 = arr[i];\n";
          Buffer.add_string buf (p "    arr[j] = arr[j] + %d;\n" c1);
          Buffer.add_string buf "    int32_t r1 = arr[i];\n    int32_t r2 = (r0 == r1) ? 1 : 0;\n"
      | 3 ->
          (* Loop with invariant and broken equality *)
          Buffer.add_string buf "    int32_t a = x;\n    int32_t b = a;\n    int32_t acc = 0;\n";
          Buffer.add_string buf (p "    int32_t lim = (c & 3) + 1;\n    int32_t i = 0;\n    while (i < lim) {\n        acc = acc + (a - b) + %d;\n        a = a + 1;\n        i = i + 1;\n    }\n" c1);
          Buffer.add_string buf "    int32_t r0 = a;\n    int32_t r1 = b;\n    int32_t r2 = acc;\n"
      | 4 ->
          (* Signed/unsigned casts + assume *)
          Buffer.add_string buf "    uint32_t ux = (uint32_t)x;\n    uint32_t uy = (uint32_t)y;\n";
          Buffer.add_string buf "    int8_t s8 = (int8_t)(x + c);\n";
          Buffer.add_string buf "    int32_t r0 = (int32_t)s8;\n";
          Buffer.add_string buf "    int32_t r1 = (ux == uy) ? (x - y) : (x + y);\n";
          Buffer.add_string buf (p "    int32_t r2 = (int32_t)((uint8_t)(ux + %dU));\n" (abs c1))
      | _ ->
          (* Helper function call via pointer *)
          Buffer.add_string buf "    int32_t a = x;\n    int32_t b = a;\n";
          Buffer.add_string buf (p "    int32_t h = snip_helper(&a, %d);\n" c1);
          Buffer.add_string buf "    int32_t r0 = a;\n    int32_t r1 = b;\n    int32_t r2 = h - b;\n"
    end;
    Buffer.add_string buf "#ifdef FRAMA_C_HARNESS\n";
    Buffer.add_string buf (p "    Frama_C_show_each_SNIP_%d(r0, r1, r2);\n" k);
    Buffer.add_string buf "#else\n";
    Buffer.add_string buf (p "    printf(\"SNIP %d %%d %%d %%d\\n\", r0, r1, r2);\n" k);
    Buffer.add_string buf "#endif\n}\n\n"
  done;
  Buffer.add_string buf "#ifdef FRAMA_C_HARNESS\nint main(void)\n{\n";
  Buffer.add_string buf (p "    int k = Frama_C_interval(0, %d);\n" (n - 1));
  Buffer.add_string buf "    int32_t x = Frama_C_interval(-10, 10);\n";
  Buffer.add_string buf "    int32_t y = Frama_C_interval(-10, 10);\n";
  Buffer.add_string buf "    int32_t c = Frama_C_interval(0, 3);\n";
  Buffer.add_string buf "    switch (k) {\n";
  for k = 0 to n - 1 do
    Buffer.add_string buf (p "    case %d: snip_%d(x, y, c); break;\n" k k)
  done;
  Buffer.add_string buf "    default: break;\n    }\n    return 0;\n}\n";
  Buffer.add_string buf "#else\nstatic void run_one(int k)\n{\n";
  Buffer.add_string buf "    int32_t xs[5] = {-10, -1, 0, 3, 10};\n";
  Buffer.add_string buf "    int32_t ys[5] = {-10, -2, 0, 4, 10};\n";
  Buffer.add_string buf "    for (int ix = 0; ix < 5; ix++)\n      for (int iy = 0; iy < 5; iy++)\n        for (int c = 0; c < 4; c++)\n          switch (k) {\n";
  for k = 0 to n - 1 do
    Buffer.add_string buf (p "          case %d: snip_%d(xs[ix], ys[iy], c); break;\n" k k)
  done;
  Buffer.add_string buf "          default: break;\n          }\n}\n";
  Buffer.add_string buf "int main(int argc, char **argv)\n{\n";
  Buffer.add_string buf "    if (argc > 1) { run_one(atoi(argv[1])); return 0; }\n";
  Buffer.add_string buf (p "    for (int k = 0; k < %d; k++) run_one(k);\n    return 0;\n}\n#endif\n" n);
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Catalogued live Frama-C 34.0~beta defect reproducers                     *)
(* ------------------------------------------------------------------------ *)

type repro_def = {
  rid : string;
  rfile : string;
  rextra_flags : string;
  rsrc : string;
  rdesc : string;
}

let reproducers =
  [
    {
      rid = "live_addr_index_stale";
      rfile = "repro_1_addr_index.c";
      rextra_flags = "";
      rdesc = "&a[i] stale address-of equality after i = i + 1 (equality.ml:248-252, hcexprs.ml:136-137)";
      rsrc =
        "#include <stdio.h>\n\
         volatile int v;\n\
         int main(void) {\n\
           int a[4] = {10, 20, 30, 40};\n\
           int i = v ? 0 : 1;\n\
           int *p = &a[i];\n\
           i = i + 1;\n\
           int *q = &a[i];\n\
           int eq = (p == q);\n\
           /*@ assert eq == 0; */\n\
           printf(\"eq=%d\\n\", eq);\n\
           return eq;\n\
         }\n";
    };
    {
      rid = "live_addr_field_stale";
      rfile = "repro_2_addr_field.c";
      rextra_flags = "";
      rdesc = "&ptr->y stale address-of equality after ptr = &s3 (equality.ml:248-252, hcexprs.ml:136-137)";
      rsrc =
        "#include <stdio.h>\n\
         struct S { int x; int y; };\n\
         volatile int v;\n\
         int main(void) {\n\
           struct S s1 = {1, 2}, s2 = {3, 4}, s3 = {5, 6};\n\
           struct S *ptr = v ? &s1 : &s2;\n\
           int *p = &ptr->y;\n\
           ptr = &s3;\n\
           int *q = &ptr->y;\n\
           int eq = (p == q);\n\
           /*@ assert eq == 0; */\n\
           printf(\"eq=%d\\n\", eq);\n\
           return eq;\n\
         }\n";
    };
    {
      rid = "live_startof_stale";
      rfile = "repro_3_startof.c";
      rextra_flags = "";
      rdesc = "StartOf m[i] stale address-of equality after i = i + 1 (equality.ml:248-252, hcexprs.ml:136-137)";
      rsrc =
        "#include <stdio.h>\n\
         volatile int v;\n\
         int main(void) {\n\
           int m[3][2] = {{1, 2}, {3, 4}, {5, 6}};\n\
           int i = v ? 0 : 1;\n\
           int *p = m[i];\n\
           i = i + 1;\n\
           int *q = m[i];\n\
           int eq = (p == q);\n\
           /*@ assert eq == 0; */\n\
           printf(\"eq=%d\\n\", eq);\n\
           return eq;\n\
         }\n";
    };
    {
      rid = "live_rec_unscope_modified_zone";
      rfile = "repro_4_rec_unscope.c";
      rextra_flags = "-eva-unroll-recursive-calls 2";
      rdesc =
        "Recursive call mutating caller local via pointer under default -eva-equality-through-calls formals (and none) drops modified_zone on unscope (equality_domain.ml:261-265,501-515)";
      rsrc =
        "#include <stdio.h>\n\
         volatile int v;\n\
         int out_diff;\n\
         void f(int n, int *p) {\n\
           int x = v ? 1 : 2;\n\
           int y = x;\n\
           if (n > 0) {\n\
             f(n - 1, &x);\n\
             out_diff = x - y;\n\
             /*@ assert out_diff != 0; */\n\
             printf(\"out_diff=%d\\n\", out_diff);\n\
           } else {\n\
             *p = 99;\n\
           }\n\
         }\n\
         int main(void) {\n\
           int dummy = 0;\n\
           f(1, &dummy);\n\
           return 0;\n\
         }\n";
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Stage: gen                                                               *)
(* ------------------------------------------------------------------------ *)

let run_gen () =
  let oc_path = match oracle_c_path with Some s -> s | None -> failwith "DIFF_ORACLE_C not set" in
  let helpers, progs = parse_oracle_c oc_path in
  write_file "oracle_harness.c" (gen_oracle_harness helpers progs);
  write_file "snippets.c" (gen_snippets random_cases);
  write_file "snippet_count.txt" (p "%d\n" random_cases);
  List.iter (fun r -> write_file r.rfile r.rsrc) reproducers;
  write_file "repro_files.txt" (String.concat "\n" (List.map (fun r -> r.rfile) reproducers) ^ "\n");
  let runs = Buffer.create 4096 in
  let add_run name tmo cmd = Buffer.add_string runs (p "%s %d %s\n" name tmo cmd) in
  let fc_base = "frama-c -no-unicode -eva -warn-special-float none -eva-unroll-recursive-calls 2" in
  (* Part B: Oracle runs *)
  add_run "oracle_cvalue" batch_timeout (p "%s oracle_harness.c" fc_base);
  add_run "oracle_eq_formals" batch_timeout (p "%s -eva-domains equality -eva-equality-through-calls formals oracle_harness.c" fc_base);
  add_run "oracle_eq_all" batch_timeout (p "%s -eva-domains equality -eva-equality-through-calls all oracle_harness.c" fc_base);
  add_run "oracle_eq_none" batch_timeout (p "%s -eva-domains equality -eva-equality-through-calls none oracle_harness.c" fc_base);
  (* Part C: Snippets runs *)
  let fc_snip = "frama-c -no-unicode -cpp-extra-args=-DFRAMA_C_HARNESS -eva" in
  add_run "snip_cvalue" batch_timeout (p "%s snippets.c" fc_snip);
  add_run "snip_eq_formals" batch_timeout (p "%s -eva-domains equality -eva-equality-through-calls formals snippets.c" fc_snip);
  add_run "snip_eq_all" batch_timeout (p "%s -eva-domains equality -eva-equality-through-calls all snippets.c" fc_snip);
  add_run "snip_eq_none" batch_timeout (p "%s -eva-domains equality -eva-equality-through-calls none snippets.c" fc_snip);
  (* Reproducers *)
  List.iter
    (fun r ->
      add_run (r.rid ^ "_eq") single_timeout
        (p "frama-c -no-unicode -eva -eva-domains equality %s %s" r.rextra_flags r.rfile);
      add_run (r.rid ^ "_ctrl") single_timeout
        (p "frama-c -no-unicode -eva %s %s" r.rextra_flags r.rfile))
    reproducers;
  write_file "runs.txt" (Buffer.contents runs);
  Format.eprintf "[diff] gen: %d oracle programs, %d snippets, %d reproducers.@."
    (List.length progs) random_cases (List.length reproducers)

(* ------------------------------------------------------------------------ *)
(* Parsing Frama_C_show_each_* logs                                         *)
(* ------------------------------------------------------------------------ *)

let parse_show_each_log path =
  let lines = read_lines_opt path in
  let tbl : (string, aset list list) Hashtbl.t = Hashtbl.create 256 in
  let add_entry key vals =
    let prev = match Hashtbl.find_opt tbl key with Some l -> l | None -> [] in
    Hashtbl.replace tbl key (vals :: prev)
  in
  let rec loop = function
    | [] -> ()
    | l :: rest ->
        let idx = find_sub l "Frama_C_show_each_" 0 in
        if idx >= 0 then begin
          let after = String.sub l idx (String.length l - idx) in
          match String.index_opt after ':' with
          | None -> loop rest
          | Some col ->
              let key = String.sub after 0 col in
              let rhs = String.trim (String.sub after (col + 1) (String.length after - col - 1)) in
              let rec collect acc = function
                | [] -> (acc, [])
                | nl :: nr ->
                    if starts_with "[" nl || starts_with "  " nl = false then (acc, nl :: nr)
                    else
                      let nt = String.trim nl in
                      if nt = "" then (acc, nr)
                      else collect (acc ^ " " ^ nt) nr
              in
              let full_rhs, next_rest = if rhs = "" then collect "" rest else (rhs, rest) in
              let parts =
                (* split on ',' outside braces/brackets *)
                let out = ref [] and cur = Buffer.create 32 and d = ref 0 in
                String.iter
                  (fun c ->
                    if c = '{' || c = '[' then incr d;
                    if c = '}' || c = ']' then decr d;
                    if c = ',' && !d = 0 then begin
                      out := String.trim (Buffer.contents cur) :: !out;
                      Buffer.clear cur
                    end
                    else Buffer.add_char cur c)
                  full_rhs;
                let last = String.trim (Buffer.contents cur) in
                if last <> "" then out := last :: !out;
                List.rev !out
              in
              add_entry key (List.map parse_aset parts);
              loop next_rest
        end
        else loop rest
  in
  loop lines;
  tbl

let decode_hex kind hex =
  let u = Z.of_string ("0x" ^ hex) in
  match kind with
  | "int" | "long" ->
      let sign_bit = Z.shift_left Z.one 63 in
      if Z.geq u sign_bit then Z.sub u (Z.shift_left Z.one 64) else u
  | _ -> u

let check_oracle_log progs oracle_lines log_path =
  let tbl = parse_show_each_log log_path in
  let prog_arr = Array.of_list progs in
  let total_checks = ref 0 in
  let missing_pts = Hashtbl.create 32 in
  let value_misses = Hashtbl.create 32 in
  let check_val pid tag slot_idx v =
    incr total_checks;
    match Hashtbl.find_opt tbl tag with
    | None -> Hashtbl.replace missing_pts (pid, tag) ()
    | Some tuples ->
        let ok =
          List.exists
            (fun tup ->
              match List.nth_opt tup slot_idx with
              | Some a -> aset_mem v a
              | None -> false)
            tuples
        in
        if not ok then Hashtbl.replace value_misses (pid, tag) (Z.to_string v)
  in
  List.iter
    (fun line ->
      if starts_with "R " line then begin
        match String.split_on_char '|' line with
        | [ lhs; rhs ] -> (
            match words lhs with
            | "R" :: id_s :: _ ->
                let pid = int_of_string id_s in
                let pr = prog_arr.(pid - 1) in
                let kvs = words rhs in
                List.iteri
                  (fun idx kv ->
                    match String.split_on_char '=' kv with
                    | [ _nm; hex ] ->
                        let kind = (List.nth pr.obs idx).okind in
                        check_val pid (p "Frama_C_show_each_R_%d" pid) idx (decode_hex kind hex)
                    | _ -> ())
                  kvs
            | _ -> ())
        | _ -> ()
      end
      else if starts_with "S " line then begin
        match String.split_on_char '|' line with
        | [ lhs; rhs ] -> (
            match words lhs with
            | "S" :: id_s :: pt_s :: _ ->
                let pid = int_of_string id_s in
                let pr = prog_arr.(pid - 1) in
                let kvs = words rhs in
                List.iter
                  (fun kv ->
                    match String.split_on_char '=' kv with
                    | [ nm; hex ] ->
                        let kind =
                          match List.find_opt (fun o -> o.oname = nm) pr.obs with
                          | Some o -> o.okind
                          | None -> "int"
                        in
                        check_val pid (p "Frama_C_show_each_S_%d_%s" pid pt_s) 0 (decode_hex kind hex)
                    | _ -> ())
                  kvs
            | _ -> ())
        | _ -> ()
      end)
    oracle_lines;
  let miss_progs =
    let s = Hashtbl.create 16 in
    Hashtbl.iter (fun (pid, _) () -> Hashtbl.replace s pid "unreachable") missing_pts;
    Hashtbl.iter (fun (pid, _) _ -> Hashtbl.replace s pid "value_miss") value_misses;
    Hashtbl.fold (fun pid reason acc -> (pid, reason) :: acc) s []
    |> List.sort (fun (a, _) (b, _) -> compare a b)
  in
  (!total_checks, Hashtbl.length missing_pts, Hashtbl.length value_misses, miss_progs)

let check_snippet_log ub_set truth_lines log_path =
  let tbl = parse_show_each_log log_path in
  let total = ref 0 in
  let misses = Hashtbl.create 16 in
  List.iter
    (fun line ->
      match words line with
      | [ "SNIP"; ks; v0s; v1s; v2s ] ->
          let k = int_of_string ks in
          if not (Hashtbl.mem ub_set k) then begin
            incr total;
            let key = p "Frama_C_show_each_SNIP_%d" k in
            let vals = [ Z.of_string v0s; Z.of_string v1s; Z.of_string v2s ] in
            match Hashtbl.find_opt tbl key with
            | None -> Hashtbl.replace misses k "unreachable"
            | Some tuples ->
                let ok =
                  List.exists
                    (fun tup ->
                      List.length tup = 3 && List.for_all2 aset_mem vals tup)
                    tuples
                in
                if not ok then Hashtbl.replace misses k "value_miss"
          end
      | _ -> ())
    truth_lines;
  (!total, Hashtbl.length misses, Hashtbl.fold (fun k r acc -> (k, r) :: acc) misses [])

(* ------------------------------------------------------------------------ *)
(* Part D: Direct OCaml calls to Eva__Equality.Set                          *)
(* ------------------------------------------------------------------------ *)

let run_part_d () =
  let loc = Current_loc.get () in
  let vars =
    Array.init 6 (fun i ->
        let vi = Cil.makeGlobalVar (p "eq_d_v%d" i) Cil_const.intType in
        let lv = Eva_ast.Build.var vi in
        (HCE.of_lval lv, lv, vi))
  in
  let empty_lvs = Eva__Hcexprs.empty_lvalues in
  let mk_expr i j =
    let _, _, vi = vars.(i) in
    let _, _, vj = vars.(j) in
    let cil_e =
      Cil.new_exp ~loc (Cil_types.BinOp (Cil_types.PlusA, Cil.evar ~loc vi, Cil.evar ~loc vj, Cil_const.intType))
    in
    let e = Eva_ast.translate_exp cil_e in
    (HCE.of_exp e, Eva__Hcexprs.syntactic_lvalues e)
  in
  let atoms =
    Array.init 10 (fun k ->
        if k < 6 then
          let h, _, _ = vars.(k) in
          (h, empty_lvs)
        else mk_expr (k - 6) ((k - 5) mod 6))
  in
  rng_reset 777;
  let rand_set () =
    let s = ref EqSet.empty in
    let steps = rng_range 0 6 in
    for _ = 1 to steps do
      let a = atoms.(rng_int (Array.length atoms)) in
      let b = atoms.(rng_int (Array.length atoms)) in
      s := EqSet.unite a b !s
    done;
    !s
  in
  let law_checks = ref 0 and law_fails = ref 0 in
  let union_bug_hits = ref 0 in
  let chk cond =
    incr law_checks;
    if not cond then incr law_fails
  in
  for _ = 1 to 200 do
    let a = rand_set () and b = rand_set () and c = rand_set () in
    chk (EqSet.subset a a);
    chk (EqSet.equal a a);
    chk ((EqSet.subset a b && EqSet.subset b a) = EqSet.equal a b);
    chk (EqSet.equal a b = EqSet.equal b a);
    let ab_i = EqSet.inter a b and ba_i = EqSet.inter b a in
    chk (EqSet.equal ab_i ba_i);
    chk (EqSet.equal (EqSet.inter a a) a);
    chk (EqSet.subset ab_i a);
    chk (EqSet.subset ab_i b);
    let ab_u = EqSet.union a b and ba_u = EqSet.union b a in
    chk (EqSet.equal ab_u ba_u);
    chk (EqSet.equal (EqSet.union a a) a);
    (* Live bug in Equality.Set.union (equality.ml:320-330): transitive_closure
       can leave stale classes, breaking subset/associativity/partition invariant. *)
    if not (EqSet.subset a ab_u && EqSet.subset b ab_u
            && EqSet.equal (EqSet.union ab_u c) (EqSet.union a (EqSet.union b c))) then
      incr union_bug_hits;
    let h, lv, _ = vars.(rng_int 6) in
    let r = EqSet.remove Eva__Hcexprs.Modified lv a in
    chk (EqSet.find_option h r = None)
  done;
  (* Deterministic minimal reproducer for Equality.Set.union partition corruption *)
  let a0 = atoms.(0) and a2 = atoms.(2) and a3 = atoms.(3) and a4 = atoms.(4)
  and e01 = atoms.(6) and e23 = atoms.(8) and e34 = atoms.(9) in
  let ua = EqSet.empty |> EqSet.unite a0 a4 |> EqSet.unite a0 e23 |> EqSet.unite a0 e34 |> EqSet.unite a2 a3 in
  let ub = EqSet.empty |> EqSet.unite a3 a4 |> EqSet.unite e01 e23 in
  let uab = EqSet.union ua ub in
  let union_partition_bug =
    (not (EqSet.subset ub uab))
    &&
    match (EqSet.find_option (fst e01) uab, EqSet.find_option (fst e23) uab) with
    | Some eq1, Some eq2 ->
        HCESet.mem (fst e23) (Eq.to_set eq1) && not (HCESet.mem (fst e01) (Eq.to_set eq2))
    | _ -> false
  in
  (* Live API bug check: choose returns Equality.empty and mem (choose s) s raises Not_found *)
  let _, _, v0 = vars.(0) in
  let h1, _, _ = vars.(1) in
  let e_v0_plus_1 =
    let cil_e = Cil.new_exp ~loc (Cil_types.BinOp (Cil_types.PlusA, Cil.evar ~loc v0, Cil.one ~loc, Cil_const.intType)) in
    let e = Eva_ast.translate_exp cil_e in
    (HCE.of_exp e, Eva__Hcexprs.syntactic_lvalues e)
  in
  let s_dep = EqSet.unite (h1, empty_lvs) e_v0_plus_1 EqSet.empty in
  let chosen = EqSet.choose s_dep in
  let choose_empty = HCESet.is_empty (Eq.to_set chosen) in
  let choose_mem_not_found =
    try
      ignore (EqSet.mem chosen s_dep);
      false
    with Not_found -> true
  in
  (* Cache-name collision check: subset vs equal *)
  let h0, _, _ = vars.(0) and h2, _, _ = vars.(2) and h3, _, _ = vars.(3) in
  let cs1 = EqSet.unite (h0, empty_lvs) (h1, empty_lvs) EqSet.empty in
  let cs2 = EqSet.unite (h2, empty_lvs) (h3, empty_lvs) cs1 in
  let sub12 = EqSet.subset cs1 cs2 in
  let eq12_after = EqSet.equal cs1 cs2 in
  let cache_poisoned = not (sub12 && not eq12_after) in
  (!law_checks, !law_fails, !union_bug_hits, union_partition_bug, choose_empty && choose_mem_not_found, cache_poisoned)

(* ------------------------------------------------------------------------ *)
(* Part E: Extracted verified Equality_diff_rocq vs upstream bug models     *)
(* ------------------------------------------------------------------------ *)

let run_part_e () =
  let ty_i32 = EC.api_ty_int (Z.of_int 32) true in
  let ty_f64 = EC.api_ty_float true in
  let ty_ptr = EC.api_ty_ptr in
  let mk_zone base_id =
    EC.ZMap [ (Z.of_int base_id, EC.IItvList [ (Z.zero, Z.of_int 31) ]) ]
  in
  let mk_var id = EC.api_elvar (Z.of_int id) ty_i32 false in
  let mk_ptr id = EC.api_elvar (Z.of_int id) ty_ptr false in
  let mk_vol id = EC.api_elvar (Z.of_int id) ty_i32 true in

  (* E.1: All 4 confirmed live Frama-C 34.0~beta bugs: verified fix vs upstream *)
  (* Bug 1: stale EAddrOf (&a[i]) on KModified *)
  let bug1_verified_ok, bug1_upstream_repro =
    let a = mk_ptr 10 and i = mk_var 11 and p = mk_ptr 12 in
    let idx_ptr = EC.api_ebinop EC.BAdd a i ty_ptr in
    let elem = EC.api_elmem idx_ptr ty_i32 false in
    let addr_ai = EC.api_eaddrof elem in
    let deps =
      EC.api_dep_add p (mk_zone 12)
        (EC.api_dep_add a (mk_zone 10)
           (EC.api_dep_add i (mk_zone 11) EC.api_dep_empty))
    in
    let st0 = EC.api_state_make (EC.api_eqs_unite p addr_ai EC.api_eqs_empty) deps EC.z_bottom in
    let st_ver = EC.api_eqd_kill_zone EC.KModified (mk_zone 11) st0 in
    let st_up = EC.api_eqd_kill_zone_upstream EC.KModified (mk_zone 11) st0 in
    let ver_ok =
      not (EC.api_eqs_contains addr_ai (EC.api_state_eqs st_ver))
      && EC.api_eqd_find_equivalents p st_ver = []
    in
    let up_repro = EC.api_eqs_contains addr_ai (EC.api_state_eqs st_up) in
    (ver_ok, up_repro)
  in

  (* Bug 2: recursive leave_scope z_diff losing write in finalize_call CallISFormals *)
  let bug2_verified_ok, bug2_upstream_repro =
    let x = mk_var 20 and y = mk_var 21 in
    let zx = mk_zone 20 and zy = mk_zone 21 in
    let deps = EC.api_dep_add x zx (EC.api_dep_add y zy EC.api_dep_empty) in
    let pre = EC.api_state_make (EC.api_eqs_unite x y EC.api_eqs_empty) deps EC.z_bottom in
    let post_mid = EC.api_eqd_kill_zone EC.KModified zx EC.api_eqd_empty in
    let post_ver = EC.api_eqd_leave_scope zx post_mid in
    let fin_ver = EC.api_eqd_finalize_call EC.CallISFormals pre post_ver in
    let post_up = EC.api_eqd_leave_scope_upstream zx post_mid in
    let fin_up = EC.api_eqd_finalize_call_upstream EC.CallISFormals pre post_up in
    let ver_ok = EC.api_eqd_find_equivalents x fin_ver = [] in
    let up_repro = EC.api_eqd_find_equivalents x fin_up <> [] in
    (ver_ok, up_repro)
  in

  (* Bug 3: eqs_union partition invariant (pairwise disjointness + subset) *)
  let bug3_verified_ok, bug3_upstream_repro =
    let rec has_overlap = function
      | [] -> false
      | c :: rest ->
          List.exists (fun c' -> EC.api_eq_intersects c c') rest || has_overlap rest
    in
    let v0 = mk_var 30 and v1 = mk_var 31 and v2 = mk_var 32 and v3 = mk_var 33 and v4 = mk_var 34 in
    let e01 = EC.api_ebinop EC.BAdd v0 v1 ty_i32 in
    let e23 = EC.api_ebinop EC.BAdd v2 v3 ty_i32 in
    let e34 = EC.api_ebinop EC.BAdd v3 v4 ty_i32 in
    let ua =
      EC.api_eqs_empty
      |> EC.api_eqs_unite v0 v4
      |> EC.api_eqs_unite v0 e23
      |> EC.api_eqs_unite v0 e34
      |> EC.api_eqs_unite v2 v3
    in
    let ub = EC.api_eqs_empty |> EC.api_eqs_unite v3 v4 |> EC.api_eqs_unite e01 e23 in
    let u_ver = EC.api_eqs_union ua ub in
    let u_up = EC.api_eqs_union_upstream ua ub in
    let ver_ok =
      (not (has_overlap (EC.api_eqs_classes u_ver)))
      && EC.api_eqs_subset ua u_ver
      && EC.api_eqs_subset ub u_ver
      &&
      match (EC.api_eqs_find e01 u_ver, EC.api_eqs_find e23 u_ver) with
      | Some c1, Some c2 -> EC.api_eq_equal c1 c2
      | _ -> false
    in
    let up_repro = has_overlap (EC.api_eqs_classes u_up) in
    (ver_ok, up_repro)
  in

  (* Bug 4: eqs_choose on dependency-only state *)
  let bug4_verified_ok, bug4_upstream_repro =
    let a = mk_var 40 in
    let st = EC.api_state_make EC.api_eqs_empty (EC.api_dep_add a (mk_zone 40) EC.api_dep_empty) EC.z_bottom in
    let ver_ok = EC.api_eqs_choose st = None in
    let up_repro = EC.api_eqs_choose_upstream st = Some [] in
    (ver_ok, up_repro)
  in

  (* Precondition guards: IEEE-754 signed zero and volatile *)
  let precond_guards_ok =
    let fa = EC.api_elvar (Z.of_int 50) ty_f64 false in
    let fb = EC.api_elvar (Z.of_int 51) ty_f64 false in
    let st_f_blocked = EC.api_eqd_assume_eq fa fb false EC.api_eqd_empty in
    let st_f_allowed = EC.api_eqd_assume_eq fa fb true EC.api_eqd_empty in
    let va = mk_vol 52 and xb = mk_var 53 in
    let st_v_blocked = EC.api_eqd_assign xb va (mk_zone 53) EC.api_eqd_empty in
    EC.api_eqd_find_equivalents fa st_f_blocked = []
    && EC.api_eqd_find_equivalents fa st_f_allowed = [ fb ]
    && EC.api_eqd_find_equivalents xb st_v_blocked = []
  in

  (* E.2: Randomized algebraic laws on extracted EC.api_eqs_* (300 trials) *)
  rng_reset 9001;
  let evars = Array.init 6 (fun i -> mk_var (100 + i)) in
  let eatoms =
    Array.init 10 (fun k ->
        if k < 6 then evars.(k)
        else EC.api_ebinop EC.BAdd evars.(k - 6) evars.((k - 5) mod 6) ty_i32)
  in
  let rand_eqs () =
    let s = ref EC.api_eqs_empty in
    for _ = 1 to rng_range 0 6 do
      s := EC.api_eqs_unite eatoms.(rng_int 10) eatoms.(rng_int 10) !s
    done;
    !s
  in
  let part_checks = ref 0 and part_fails = ref 0 in
  let pchk c =
    incr part_checks;
    if not c then incr part_fails
  in
  for _ = 1 to 300 do
    let a = rand_eqs () and b = rand_eqs () and c = rand_eqs () in
    pchk (EC.api_eqs_subset a a);
    pchk (EC.api_eqs_equal a a);
    pchk ((EC.api_eqs_subset a b && EC.api_eqs_subset b a) = EC.api_eqs_equal a b);
    pchk (EC.api_eqs_equal a b = EC.api_eqs_equal b a);
    let abi = EC.api_eqs_inter a b and bai = EC.api_eqs_inter b a in
    pchk (EC.api_eqs_equal abi bai);
    pchk (EC.api_eqs_equal (EC.api_eqs_inter a a) a);
    pchk (EC.api_eqs_subset abi a);
    pchk (EC.api_eqs_subset abi b);
    let abu = EC.api_eqs_union a b and bau = EC.api_eqs_union b a in
    pchk (EC.api_eqs_equal abu bau);
    pchk (EC.api_eqs_equal (EC.api_eqs_union a a) a);
    pchk (EC.api_eqs_subset a abu);
    pchk (EC.api_eqs_subset b abu);
    pchk (EC.api_eqs_equal (EC.api_eqs_union abu c) (EC.api_eqs_union a (EC.api_eqs_union b c)));
    let target = evars.(rng_int 6) in
    let rem = EC.api_eqs_remove_expr target a in
    pchk (not (EC.api_eqs_contains target rem))
  done;

  (* E.3: Concrete C99 state soundness fuzzing of extracted EC.api_eqd_* (500 trials x 12 steps) *)
  rng_reset 9002;
  let rec eval_conc env = function
    | EC.EConstInt (v, _, _) -> Z.to_int v
    | EC.ELVar (id, _, _) -> env.(Z.to_int id - 200)
    | EC.EBinOp (EC.BAdd, e1, e2, _) -> eval_conc env e1 + eval_conc env e2
    | EC.EBinOp (EC.BSub, e1, e2, _) -> eval_conc env e1 - eval_conc env e2
    | _ -> 0
  in
  let check_sound env st =
    let eqs = EC.api_eqs_classes (EC.api_state_eqs st) in
    List.for_all
      (fun cls ->
        match cls with
        | [] -> false
        | hd :: tl ->
            let v0 = eval_conc env hd in
            List.for_all (fun e -> eval_conc env e = v0) tl)
      eqs
  in
  let base_deps =
    let d = ref EC.api_dep_empty in
    for i = 0 to 5 do
      d := EC.api_dep_add (mk_var (200 + i)) (mk_zone (200 + i)) !d
    done;
    !d
  in
  let c_vars = Array.init 6 (fun i -> mk_var (200 + i)) in
  let c_zones = Array.init 6 (fun i -> mk_zone (200 + i)) in
  let rand_rhs () =
    match rng_int 4 with
    | 0 -> c_vars.(rng_int 6)
    | 1 -> EC.api_econst_int (Z.of_int (rng_range (-20) 20)) (Z.of_int 32) true
    | 2 -> EC.api_ebinop EC.BAdd c_vars.(rng_int 6) c_vars.(rng_int 6) ty_i32
    | _ -> EC.api_ebinop EC.BSub c_vars.(rng_int 6) c_vars.(rng_int 6) ty_i32
  in
  let sound_checks = ref 0 and sound_fails = ref 0 in
  let schk env st =
    incr sound_checks;
    if not (check_sound env st) then incr sound_fails
  in
  for _ = 1 to 500 do
    let env = Array.init 6 (fun _ -> rng_range (-15) 15) in
    let st = ref (EC.api_state_make EC.api_eqs_empty base_deps EC.z_bottom) in
    for _ = 1 to 12 do
      let op = rng_int 6 in
      begin
        match op with
        | 0 | 1 ->
            (* Assignment v_i = rhs *)
            let dst = rng_int 6 in
            let rhs = rand_rhs () in
            let v = eval_conc env rhs in
            env.(dst) <- v;
            st := EC.api_eqd_assign c_vars.(dst) rhs c_zones.(dst) !st
        | 2 ->
            (* Assume equality when concrete values match *)
            let e1 = rand_rhs () and e2 = rand_rhs () in
            if eval_conc env e1 = eval_conc env e2 then
              st := EC.api_eqd_assume_eq e1 e2 true !st
        | 3 ->
            (* Join of current state with an alternative branch state *)
            let alt_env = Array.copy env in
            let dst = rng_int 6 in
            let rhs = rand_rhs () in
            alt_env.(dst) <- eval_conc alt_env rhs;
            let alt_st = EC.api_eqd_assign c_vars.(dst) rhs c_zones.(dst) !st in
            st := EC.api_eqd_join !st alt_st
        | 4 ->
            (* Narrow with a second sound state on the same concrete env *)
            let i = rng_int 6 and j = rng_int 6 in
            let st2 =
              if env.(i) = env.(j) then EC.api_eqd_assume_eq c_vars.(i) c_vars.(j) true !st
              else !st
            in
            st := EC.api_eqd_narrow !st st2
        | _ ->
            (* Simulated call + leave_scope + finalize_call *)
            let dst = rng_int 6 in
            let pre = !st in
            let post0 = EC.api_eqd_start_call EC.CallISFormals [] pre in
            env.(dst) <- rng_range (-15) 15;
            let post1 = EC.api_eqd_kill_zone EC.KModified c_zones.(dst) post0 in
            let post2 = EC.api_eqd_leave_scope c_zones.(dst) post1 in
            st := EC.api_eqd_finalize_call EC.CallISFormals pre post2
      end;
      schk env !st
    done
  done;
  ( bug1_verified_ok,
    bug1_upstream_repro,
    bug2_verified_ok,
    bug2_upstream_repro,
    bug3_verified_ok,
    bug3_upstream_repro,
    bug4_verified_ok,
    bug4_upstream_repro,
    precond_guards_ok,
    !part_checks,
    !part_fails,
    !sound_checks,
    !sound_fails )

(* ------------------------------------------------------------------------ *)
(* Stage: check                                                             *)
(* ------------------------------------------------------------------------ *)

let log_has_defect path =
  let lines = read_lines_opt path in
  List.exists
    (fun l ->
      contains l "NON TERMINATING FUNCTION"
      || contains l "led to bottom without alarms"
      || contains l "assertion got status invalid")
    lines

let run_check () =
  let oc_path = match oracle_c_path with Some s -> s | None -> failwith "DIFF_ORACLE_C not set" in
  let ora_txt = match c99_oracle_path with Some s -> s | None -> failwith "C99_ORACLE_FILE not set" in
  let out_file = match out_path with Some s -> s | None -> failwith "DIFF_OUT not set" in
  let _helpers, progs = parse_oracle_c oc_path in
  let oracle_lines = read_lines ora_txt in

  let oracle_runs = [ "oracle_cvalue"; "oracle_eq_formals"; "oracle_eq_all"; "oracle_eq_none" ] in
  let oracle_results =
    List.map
      (fun name ->
        let checks, miss_pts, val_misses, progs_hit = check_oracle_log progs oracle_lines (name ^ ".log") in
        (name, checks, miss_pts, val_misses, progs_hit))
      oracle_runs
  in
  let ctrl_ok =
    match List.find_opt (fun (n, _, _, _, _) -> n = "oracle_cvalue") oracle_results with
    | Some (_, _, 0, 0, []) -> true
    | _ -> false
  in

  let ub_set = Hashtbl.create 16 in
  List.iter
    (fun l ->
      match words l with
      | ks :: _ -> (try Hashtbl.replace ub_set (int_of_string ks) () with _ -> ())
      | _ -> ())
    (read_lines_opt "snip_ub.txt");
  let truth_lines = read_lines_opt "snip_truth.txt" in
  let snip_runs = [ "snip_cvalue"; "snip_eq_formals"; "snip_eq_all"; "snip_eq_none" ] in
  let snip_results =
    List.map
      (fun name ->
        let tot, nm, details = check_snippet_log ub_set truth_lines (name ^ ".log") in
        (name, tot, nm, details))
      snip_runs
  in
  let snip_ctrl_ok =
    match List.find_opt (fun (n, _, _, _) -> n = "snip_cvalue") snip_results with
    | Some (_, _, 0, _) -> true
    | _ -> false
  in

  let repro_results =
    List.map
      (fun r ->
        let eq_bug = log_has_defect (r.rid ^ "_eq.log") in
        let ctrl_clean = not (log_has_defect (r.rid ^ "_ctrl.log")) in
        (r, eq_bug, ctrl_clean))
      reproducers
  in
  let all_repros_ok = List.for_all (fun (_, eq_bug, ctrl_clean) -> eq_bug && ctrl_clean) repro_results in

  let law_checks, law_fails, union_bug_hits, union_partition_bug, choose_bug, cache_poisoned = run_part_d () in
  let ( e_b1_ver,
        e_b1_up,
        e_b2_ver,
        e_b2_up,
        e_b3_ver,
        e_b3_up,
        e_b4_ver,
        e_b4_up,
        e_precond,
        e_part_checks,
        e_part_fails,
        e_sound_checks,
        e_sound_fails ) =
    run_part_e ()
  in
  let part_e_ok =
    e_b1_ver && e_b1_up && e_b2_ver && e_b2_up && e_b3_ver && e_b3_up
    && e_b4_ver && e_b4_up && e_precond && e_part_fails = 0 && e_sound_fails = 0
  in
  let passed =
    ctrl_ok && snip_ctrl_ok && all_repros_ok && law_fails = 0
    && union_partition_bug && choose_bug && part_e_ok
  in

  let json =
    J.obj
      [
        ("status", J.str (if passed then "passed" else "failed"));
        ("oracle_programs", J.int (List.length progs));
        ("unparsed_values", J.int !unparsed_values);
        ( "part_b_oracle",
          J.list
            (List.map
               (fun (name, checks, mpts, vmiss, phit) ->
                 J.obj
                   [
                     ("run", J.str name);
                     ("checks", J.int checks);
                     ("missing_points", J.int mpts);
                     ("value_misses", J.int vmiss);
                     ( "affected_programs",
                       J.list
                         (List.map
                            (fun (pid, reason) -> J.obj [ ("id", J.int pid); ("reason", J.str reason) ])
                            phit) );
                   ])
               oracle_results) );
        ( "part_c_snippets",
          J.list
            (List.map
               (fun (name, tot, nm, details) ->
                 J.obj
                   [
                     ("run", J.str name);
                     ("checks", J.int tot);
                     ("misses", J.int nm);
                     ("ub_dropped", J.int (Hashtbl.length ub_set));
                     ( "missed_snippets",
                       J.list (List.map (fun (k, r) -> J.obj [ ("id", J.int k); ("reason", J.str r) ]) details) );
                   ])
               snip_results) );
        ( "live_defects",
          J.list
            (List.map
               (fun (r, eq_bug, ctrl_clean) ->
                 J.obj
                   [
                     ("id", J.str r.rid);
                     ("file", J.str r.rfile);
                     ("description", J.str r.rdesc);
                     ("reproduced_with_equality", J.bool eq_bug);
                     ("cvalue_control_sound", J.bool ctrl_clean);
                   ])
               repro_results) );
        ( "part_d_direct_ocaml",
          J.obj
            [
              ("algebraic_law_checks", J.int law_checks);
              ("algebraic_law_failures", J.int law_fails);
              ("union_randomized_bug_hits", J.int union_bug_hits);
              ("union_breaks_partition_invariant", J.bool union_partition_bug);
              ("choose_returns_empty_and_crashes_mem", J.bool choose_bug);
              ("subset_equal_cache_poisoned", J.bool cache_poisoned);
            ] );
        ( "part_e_extracted_core",
          J.obj
            [
              ("status", J.str (if part_e_ok then "passed" else "failed"));
              ("bug1_addrof_verified_fixed", J.bool e_b1_ver);
              ("bug1_addrof_upstream_reproduced", J.bool e_b1_up);
              ("bug2_rec_unscope_verified_fixed", J.bool e_b2_ver);
              ("bug2_rec_unscope_upstream_reproduced", J.bool e_b2_up);
              ("bug3_union_partition_verified_fixed", J.bool e_b3_ver);
              ("bug3_union_partition_upstream_reproduced", J.bool e_b3_up);
              ("bug4_choose_empty_verified_fixed", J.bool e_b4_ver);
              ("bug4_choose_empty_upstream_reproduced", J.bool e_b4_up);
              ("precondition_guards_ok", J.bool e_precond);
              ("partition_law_checks", J.int e_part_checks);
              ("partition_law_failures", J.int e_part_fails);
              ("concrete_soundness_checks", J.int e_sound_checks);
              ("concrete_soundness_failures", J.int e_sound_fails);
            ] );
      ]
  in
  write_file out_file (json ^ "\n");
  Format.eprintf
    "[diff] check: status=%s ctrl_ok=%b snip_ctrl_ok=%b repros_ok=%b laws=%d/%d union_bug=%b(%d) choose_bug=%b part_e_ok=%b(laws=%d/%d,sound=%d/%d)@."
    (if passed then "passed" else "failed")
    ctrl_ok snip_ctrl_ok all_repros_ok (law_checks - law_fails) law_checks union_partition_bug union_bug_hits choose_bug
    part_e_ok (e_part_checks - e_part_fails) e_part_checks (e_sound_checks - e_sound_fails) e_sound_checks;
  if not passed then exit 1

let main () =
  match stage with
  | "gen" -> run_gen ()
  | "check" -> run_check ()
  | _ -> ()

let () = Boot.Main.extend main
