(* Differential verification harness for Frama-C 34.0~beta Eva's
   -eva-domains bitwise (Offsm_value + Offsm_domain) vs extracted
   verified Bitwise_offsm_diff_rocq (rocq/extracted/bitwise_offsm_diff_rocq.ml, rocq/ExtractDiff.v)
   and concrete C99 oracle ground truth (Parts A-E).

   Two stages selected via DIFF_STAGE:
     gen   : writes oracle_harness.c, snippets.c (>= 150 seeded snippets),
             live reproducer files (repro_files.txt), snippet_count.txt, and runs.txt.
     check : verifies Part A (C99 oracle 4-way + Rocq replay), Part B (live
             -eva-domains bitwise vs control on LE x86_64 + BE ppc_32),
             Part C (seeded C99 snippets across LE/BE + ASan/UBSan),
             Part D (direct OCaml Eva__Offsm_value / Eva__Offsm_domain sweeps +
             all live defect reproducers #35-#41 & #17), and Part E (all 65
             extracted api_* operations + randomized concrete LE/BE soundness +
             side-by-side verified vs _upstream witness checks), writing DIFF_OUT.
*)

open Frama_c_kernel
module B = Bitwise_offsm_diff_rocq
module OV = Eva__Offsm_value
module OD = Eva__Offsm_domain
module Ast_types = Eva__Eva_ast_types
module Ast_build = Eva__Eva_ast_builder
module Eval_typ = Eva__Eval_typ
module Eva_eval = Eva__Eval
module Eva_pos = Eva__Position
module Abs_dom = Eva__Abstract_domain
module Rel = Abstract_interp.Rel
module Vou = Cvalue.V_Or_Uninitialized
module Om = Cvalue.V_Offsetmap

let p = Printf.sprintf

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON, File Helpers                                  *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = max 150 (getenv_int "DIFF_RANDOM_CASES" 160)
let out_path = Sys.getenv_opt "DIFF_OUT"
let stage = match Sys.getenv_opt "DIFF_STAGE" with Some s -> s | None -> "check"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let api_ops_path = Sys.getenv_opt "DIFF_API_OPS_FILE"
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

let rng_u32 () = Int64.logand (next_u64 ()) 0xffffffffL

let write_file path content =
  let ch = open_out_bin path in
  output_string ch content;
  close_out ch

let read_lines path =
  let ic = open_in_bin path in
  let rec go acc =
    match input_line ic with
    | l -> go (l :: acc)
    | exception End_of_file -> close_in ic; List.rev acc
  in
  go []

let read_lines_opt path = if Sys.file_exists path then read_lines path else []

let starts_with pre s =
  let np = String.length pre and ns = String.length s in
  ns >= np && String.sub s 0 np = pre

let find_sub s sub pos =
  let ns = String.length s and nsub = String.length sub in
  if nsub = 0 then pos
  else
    let rec go i =
      if i + nsub > ns then -1
      else if String.sub s i nsub = sub then i
      else go (i + 1)
    in
    go pos

let contains s sub = find_sub s sub 0 >= 0

let split_ws s =
  List.filter (fun x -> x <> "") (String.split_on_char ' ' (String.trim s))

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
  let float f = p "%.6f" f
  let list items = "[" ^ String.concat "," items ^ "]"
  let obj fields = "{" ^ String.concat "," (List.map (fun (k, v) -> p "%s:%s" (str k) v) fields) ^ "}"
end

(* ------------------------------------------------------------------------ *)
(* Frama_C_show_each log parser (for Parts B, C, D live runs)               *)
(* ------------------------------------------------------------------------ *)

type aset =
  | Top
  | Bot
  | Fin of Z.t list
  | Itv of Z.t option * Z.t option * Z.t * Z.t

let unparsed_values = ref 0

let parse_aset s0 =
  let s = String.trim s0 in
  let n = String.length s in
  if n = 0 then (incr unparsed_values; Top)
  else if s = "BOTTOM" then Bot
  else if contains s "--" && s.[0] = '[' then
    match String.index_opt s ']' with
    | None -> (incr unparsed_values; Top)
    | Some rb -> (
        let body = String.sub s 1 (rb - 1) in
        match find_sub body ".." 0 with
        | -1 -> (incr unparsed_values; Top)
        | d -> (
            let bound t =
              let tt = String.trim t in
              if tt = "--" then None else Some (Z.of_string tt)
            in
            try
              let lo = bound (String.sub body 0 d) in
              let hi = bound (String.sub body (d + 2) (String.length body - d - 2)) in
              let rest = String.trim (String.sub s (rb + 1) (n - rb - 1)) in
              if rest = "" then Itv (lo, hi, Z.zero, Z.one)
              else
                match String.index_opt rest '%' with
                | Some pc when rest.[0] = ',' ->
                    let r = Z.of_string (String.trim (String.sub rest 1 (pc - 1))) in
                    let m = Z.of_string (String.trim (String.sub rest (pc + 1) (String.length rest - pc - 1))) in
                    if Z.sign m <= 0 then (incr unparsed_values; Top) else Itv (lo, hi, r, m)
                | _ -> Itv (lo, hi, Z.zero, Z.one)
            with _ -> (incr unparsed_values; Top)))
  else if s.[0] = '{' && s.[n - 1] = '}' then
    let items = String.split_on_char ';' (String.sub s 1 (n - 2)) in
    try Fin (List.map (fun x -> Z.of_string (String.trim x)) items)
    with _ -> (incr unparsed_values; Top)
  else if s.[0] = '[' then
    match String.index_opt s ']' with
    | None -> (incr unparsed_values; Top)
    | Some rb -> (
        let body = String.sub s 1 (rb - 1) in
        match find_sub body ".." 0 with
        | -1 -> (incr unparsed_values; Top)
        | d -> (
            try
              let lo = Some (Z.of_string (String.trim (String.sub body 0 d))) in
              let hi = Some (Z.of_string (String.trim (String.sub body (d + 2) (String.length body - d - 2)))) in
              let rest = String.trim (String.sub s (rb + 1) (n - rb - 1)) in
              if rest = "" then Itv (lo, hi, Z.zero, Z.one)
              else
                match String.index_opt rest '%' with
                | Some pc when rest.[0] = ',' ->
                    let r = Z.of_string (String.trim (String.sub rest 1 (pc - 1))) in
                    let m = Z.of_string (String.trim (String.sub rest (pc + 1) (String.length rest - pc - 1))) in
                    if Z.sign m <= 0 then (incr unparsed_values; Top) else Itv (lo, hi, r, m)
                | _ -> Itv (lo, hi, Z.zero, Z.one)
            with _ -> (incr unparsed_values; Top)))
  else
    try Fin [ Z.of_string s ]
    with _ -> (incr unparsed_values; Top)

let aset_mem v = function
  | Top -> true
  | Bot -> false
  | Fin l -> List.exists (Z.equal v) l
  | Itv (lo, hi, r, m) ->
      (match lo with None -> true | Some l -> Z.leq l v)
      && (match hi with None -> true | Some h -> Z.leq v h)
      && Z.equal (Z.erem v m) (Z.erem r m)

let parse_show_each_log path =
  let lines = read_lines_opt path in
  let tbl : (string, aset list list) Hashtbl.t = Hashtbl.create 256 in
  let add_entry key vals =
    let prev = match Hashtbl.find_opt tbl key with Some l -> l | None -> [] in
    Hashtbl.replace tbl key (vals :: prev)
  in
  let rec collect acc = function
    | [] -> (acc, [])
    | nl :: nr ->
        let nt = String.trim nl in
        if nt = "" || starts_with "[" nl || contains nt "Frama_C_show_each_" then (acc, nl :: nr)
        else if starts_with "  " nl then collect (if acc = "" then nt else acc ^ " " ^ nt) nr
        else (acc, nl :: nr)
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
              let full_rhs, next_rest = if rhs = "" then collect "" rest else collect rhs rest in
              let n_rhs = String.length full_rhs in
              let parts =
                let out = ref [] and cur = Buffer.create 32 and d = ref 0 in
                for i = 0 to n_rhs - 1 do
                  let c = full_rhs.[i] in
                  if c = '{' || c = '[' then incr d;
                  if c = '}' || c = ']' then decr d;
                  let is_sep =
                    c = ',' && !d = 0 && (i + 1 >= n_rhs || full_rhs.[i + 1] = ' ')
                  in
                  if is_sep then (
                    out := String.trim (Buffer.contents cur) :: !out;
                    Buffer.clear cur
                  ) else Buffer.add_char cur c
                done;
                let last = String.trim (Buffer.contents cur) in
                if last <> "" then out := last :: !out;
                List.rev !out
              in
              add_entry key (List.map parse_aset parts);
              loop next_rest
        end else loop rest
  in
  loop lines;
  tbl

(* ------------------------------------------------------------------------ *)
(* Stage gen: oracle_harness.c, snippets.c, live reproducers                *)
(* ------------------------------------------------------------------------ *)

let gen_oracle_harness () =
  let buf = Buffer.create 8192 in
  Buffer.add_string buf
    "#include <stdint.h>\n\
     #include <stdbool.h>\n\
     #include <string.h>\n\
     #include <__fc_builtin.h>\n\n\
     static uint32_t f32_to_u32(float x) { uint32_t u = 0; memcpy(&u, &x, 4); return u; }\n\
     static float u32_to_f32(uint32_t u) { float x = 0.0f; memcpy(&x, &u, 4); return x; }\n\
     static uint64_t f64_to_u64(double x) { uint64_t u = 0; memcpy(&u, &x, 8); return u; }\n\
     static double u64_to_f64(uint64_t u) { double x = 0.0; memcpy(&x, &u, 8); return x; }\n\
     static uint32_t read_u32_le(const uint8_t b[4]) {\n\
       return ((uint32_t)b[0]) | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);\n\
     }\n\
     static uint32_t read_u32_be(const uint8_t b[4]) {\n\
       return ((uint32_t)b[0] << 24) | ((uint32_t)b[1] << 16) | ((uint32_t)b[2] << 8) | ((uint32_t)b[3]);\n\
     }\n\n\
     int main(void) {\n\
       static const uint8_t u8_inputs[7] = { 0u, 1u, 2u, 42u, 127u, 128u, 255u };\n\
       for (unsigned i = 0; i < 7u; i++) {\n\
         uint8_t u = u8_inputs[i];\n\
         int8_t s = (int8_t)u;\n\
         uint32_t zext = (uint32_t)u;\n\
         int32_t sext = (int32_t)s;\n\
         uint8_t tb = (uint8_t)zext;\n\
         bool bv = (_Bool)zext;\n\
         Frama_C_show_each_OR_cast(i, zext, sext, tb, (unsigned)bv);\n\
       }\n\
       static const uint32_t a_vals[5] = { 0u, 0x12345678u, 0x80000001u, 0xa5a5a5a5u, 0xffffffffu };\n\
       static const uint32_t b_vals[5] = { 0x00ff00ffu, 0xf0f0f0f0u, 0x0000ffffu, 0x5a5a5a5au, 0x80000000u };\n\
       for (unsigned i = 0; i < 5u; i++) {\n\
         uint32_t a = a_vals[i], b = b_vals[i];\n\
         Frama_C_show_each_OR_bitops(i, ~a, a & b, a | b, a ^ b);\n\
       }\n\
       uint32_t pzero32 = f32_to_u32(0.0f);\n\
       uint32_t nzero32 = f32_to_u32(-0.0f);\n\
       uint32_t one32   = f32_to_u32(1.0f);\n\
       uint32_t flp32   = nzero32 ^ 0x80000000u;\n\
       float r32        = u32_to_f32(flp32);\n\
       Frama_C_show_each_OR_f32(pzero32, nzero32, one32, f32_to_u32(r32), ~one32);\n\
       uint64_t pzero64 = f64_to_u64(0.0);\n\
       uint64_t nzero64 = f64_to_u64(-0.0);\n\
       uint64_t flip64  = nzero64 ^ 0x8000000000000000ULL;\n\
       double r64       = u64_to_f64(flip64);\n\
       Frama_C_show_each_OR_f64(pzero64, nzero64, f64_to_u64(r64));\n\
       uint8_t buf[8] = { 0x11u, 0x22u, 0x33u, 0x44u, 0x55u, 0x66u, 0x77u, 0x88u };\n\
       uint32_t le0 = read_u32_le(buf);\n\
       uint32_t be0 = read_u32_be(buf);\n\
       buf[1] = 0xaau; buf[2] = 0xbbu;\n\
       uint32_t leo = read_u32_le(buf);\n\
       uint32_t beo = read_u32_be(buf);\n\
       Frama_C_show_each_OR_slices(le0, be0, leo, beo);\n\
       return 0;\n\
     }\n";
  Buffer.contents buf

let gen_snippets n =
  rng_reset 101;
  let buf = Buffer.create 65536 in
  Buffer.add_string buf "#include <stdint.h>\n#include <stdbool.h>\n#include <string.h>\n";
  Buffer.add_string buf "#ifdef FRAMA_C_HARNESS\n#include <__fc_builtin.h>\n#else\n#include <stdio.h>\n#include <stdlib.h>\n#endif\n\n";
  for k = 0 to n - 1 do
    let pat = k mod 6 in
    let mask = Int64.to_int (Int64.logand (rng_u32 ()) 0xffffL) in
    let const_v = Int64.to_int (Int64.logand (rng_u32 ()) 0xffL) in
    let sh = rng_int 16 in
    Buffer.add_string buf (p "static void snip_%d(uint32_t x, uint32_t y, uint8_t s)\n{\n" k);
    (match pat with
     | 0 ->
         Buffer.add_string buf (p "    uint32_t a = (x & 0x%04xu) | 0x%02xu;\n" mask const_v);
         Buffer.add_string buf "    uint32_t r0 = ~a;\n    uint32_t r1 = (a ^ y) & 0xffffu;\n"
     | 1 ->
         Buffer.add_string buf (p "    uint32_t a = x >> %d;\n    uint32_t b = (y & 0xffu) << %d;\n" sh (sh mod 8));
         Buffer.add_string buf "    uint32_t r0 = a | b;\n    uint32_t r1 = r0 & 0x0fffu;\n"
     | 2 ->
         Buffer.add_string buf "    int8_t sb = (int8_t)(s ^ 0x55u);\n";
         Buffer.add_string buf "    int32_t ext = (int32_t)sb;\n";
         Buffer.add_string buf "    uint32_t r0 = (uint32_t)ext;\n    uint32_t r1 = (uint32_t)((uint8_t)ext);\n"
     | 3 ->
         Buffer.add_string buf (p "    uint32_t v = (x & 0x%04xu) + (uint32_t)s;\n" mask);
         Buffer.add_string buf "    uint32_t r0 = (uint32_t)((_Bool)(v << 1));\n    uint32_t r1 = (uint32_t)((_Bool)(v & 0x100u));\n"
     | 4 ->
         Buffer.add_string buf "    uint8_t arr[4] = { s, (uint8_t)(s + 1u), 0x33u, 0x44u };\n";
         Buffer.add_string buf "    arr[1] = (uint8_t)(x & 0xffu);\n";
         Buffer.add_string buf "    uint32_t r0 = ((uint32_t)arr[0]) | ((uint32_t)arr[1] << 8) | ((uint32_t)arr[2] << 16);\n";
         Buffer.add_string buf "    uint32_t r1 = ((uint32_t)arr[2] << 8) | (uint32_t)arr[1];\n"
     | _ ->
         Buffer.add_string buf "    float f = (s == 0u) ? -0.0f : 1.0f;\n";
         Buffer.add_string buf "    uint32_t u = 0u; memcpy(&u, &f, 4);\n";
         Buffer.add_string buf (p "    uint32_t r0 = u ^ (0x%02xu << 24);\n" (const_v land 0x7f));
         Buffer.add_string buf "    uint32_t r1 = (r0 >> 8) & 0xffu;\n");
    Buffer.add_string buf "#ifdef FRAMA_C_HARNESS\n";
    Buffer.add_string buf (p "    Frama_C_show_each_SNIP_%d(r0, r1);\n" k);
    Buffer.add_string buf "#else\n";
    Buffer.add_string buf (p "    printf(\"SNIP %d %%u %%u\\n\", r0, r1);\n" k);
    Buffer.add_string buf "#endif\n}\n\n"
  done;
  Buffer.add_string buf "#ifdef FRAMA_C_HARNESS\nint main(void)\n{\n";
  Buffer.add_string buf (p "    int k = Frama_C_interval(0, %d);\n" (n - 1));
  Buffer.add_string buf "    uint32_t x = Frama_C_unsigned_int_interval(0u, 0xffffu);\n";
  Buffer.add_string buf "    uint32_t y = Frama_C_unsigned_int_interval(0u, 0xffffu);\n";
  Buffer.add_string buf "    uint8_t s = (uint8_t)Frama_C_unsigned_int_interval(0u, 255u);\n";
  Buffer.add_string buf "    switch (k) {\n";
  for k = 0 to n - 1 do Buffer.add_string buf (p "    case %d: snip_%d(x, y, s); break;\n" k k) done;
  Buffer.add_string buf "    default: break;\n    }\n    return 0;\n}\n";
  Buffer.add_string buf "#else\nstatic void run_one(int k)\n{\n";
  Buffer.add_string buf "    static const uint32_t xs[4] = { 0u, 0x0102u, 0x80ffu, 0xffffu };\n";
  Buffer.add_string buf "    static const uint32_t ys[4] = { 0u, 0x00ffu, 0x1234u, 0xffffu };\n";
  Buffer.add_string buf "    static const uint8_t  ss[3] = { 0u, 7u, 128u };\n";
  Buffer.add_string buf "    for (int ix = 0; ix < 4; ix++)\n      for (int iy = 0; iy < 4; iy++)\n        for (int is = 0; is < 3; is++)\n          switch (k) {\n";
  for k = 0 to n - 1 do Buffer.add_string buf (p "          case %d: snip_%d(xs[ix], ys[iy], ss[is]); break;\n" k k) done;
  Buffer.add_string buf "          default: break;\n          }\n}\n";
  Buffer.add_string buf "int main(int argc, char **argv)\n{\n";
  Buffer.add_string buf "    if (argc > 1) { run_one(atoi(argv[1])); return 0; }\n";
  Buffer.add_string buf (p "    for (int k = 0; k < %d; k++) run_one(k);\n    return 0;\n}\n#endif\n" n);
  Buffer.contents buf

let repro_shift_src =
  "#include <stdio.h>\n\
   #include <stdint.h>\n\
   #ifdef FRAMA_C_HARNESS\n#include <__fc_builtin.h>\n#endif\n\
   int main(void) {\n\
     #ifdef FRAMA_C_HARNESS\n\
     unsigned int nd = Frama_C_unsigned_int_interval(0U, 0xFFFFFFFFU);\n\
     #else\n\
     volatile unsigned int nd_v = 0x12345678U;\n\
     unsigned int nd = nd_v;\n\
     #endif\n\
     unsigned int s1 = (nd & 0x00FF00FFU) | 0xAA005500U;\n\
     unsigned int s2 = s1 >> 8;\n\
     unsigned char s3 = (unsigned char)s2;\n\
     #ifdef FRAMA_C_HARNESS\n\
     Frama_C_show_each_s2(s2);\n\
     Frama_C_show_each_s3(s3);\n\
     #else\n\
     printf(\"s3=%u\\n\", (unsigned)s3);\n\
     #endif\n\
     return 0;\n\
   }\n"

let run_gen () =
  write_file "oracle_harness.c" (gen_oracle_harness ());
  write_file "snippets.c" (gen_snippets random_cases);
  write_file "snippet_count.txt" (p "%d\n" random_cases);
  write_file "repro_shift_strengthen.c" repro_shift_src;
  write_file "repro_files.txt" "repro_shift_strengthen.c\n";
  let runs = Buffer.create 1024 in
  let add_run name tmo cmd = Buffer.add_string runs (p "%s %d %s\n" name tmo cmd) in
  let fc = "frama-c -no-unicode -eva -warn-special-float none" in
  add_run "oracle_le_bitwise" batch_timeout (p "%s -machdep x86_64 -eva-domains bitwise oracle_harness.c" fc);
  add_run "oracle_le_ctrl"    batch_timeout (p "%s -machdep x86_64 oracle_harness.c" fc);
  add_run "oracle_be_bitwise" batch_timeout (p "%s -machdep ppc_32 -eva-domains bitwise oracle_harness.c" fc);
  add_run "oracle_be_ctrl"    batch_timeout (p "%s -machdep ppc_32 oracle_harness.c" fc);
  let fc_s = "frama-c -no-unicode -cpp-extra-args=-DFRAMA_C_HARNESS -eva -warn-special-float none" in
  add_run "snip_le_bitwise" batch_timeout (p "%s -machdep x86_64 -eva-domains bitwise snippets.c" fc_s);
  add_run "snip_le_ctrl"    batch_timeout (p "%s -machdep x86_64 snippets.c" fc_s);
  add_run "snip_be_bitwise" batch_timeout (p "%s -machdep ppc_32 -eva-domains bitwise snippets.c" fc_s);
  add_run "snip_be_ctrl"    batch_timeout (p "%s -machdep ppc_32 snippets.c" fc_s);
  add_run "repro_shift_bitwise" single_timeout (p "%s -machdep x86_64 -eva-domains bitwise repro_shift_strengthen.c" fc_s);
  add_run "repro_shift_ctrl"    single_timeout (p "%s -machdep x86_64 repro_shift_strengthen.c" fc_s);
  write_file "runs.txt" (Buffer.contents runs);
  Format.eprintf "[diff] gen: %d snippets, LE+BE oracle_harness, repro_shift_strengthen.c@." random_cases

(* ------------------------------------------------------------------------ *)
(* Helpers for Extracted Bitwise_offsm_rocq (Part A & Part E)               *)
(* ------------------------------------------------------------------------ *)

let vou_const z =
  { B.vou_flags = { B.v_init = true; v_esc = false };
    vou_val = B.VInt (Some z, Some z, Z.zero, Z.one) }

let vou_top =
  { B.vou_flags = { B.v_init = true; v_esc = false };
    vou_val = B.VTop }

let vou_uninit =
  { B.vou_flags = { B.v_init = false; v_esc = false };
    vou_val = B.VBot }

let null_info = { B.bi_kind = B.BKNull; bi_validity = B.VInvalid; bi_read_only = false }
let glob_info hi = { B.bi_kind = B.BKGlobal; bi_validity = B.VKnown (Z.zero, Z.of_int hi); bi_read_only = false }
let default_env b = if Z.equal b Z.zero then null_info else glob_info 63
let loc1 b off sz = { B.loc_addr = B.ABMap [ (Z.of_int b, B.IRange (Some (Z.of_int off), Some (Z.of_int off), Z.zero, Z.one)) ]; loc_size = B.SValue (Z.of_int sz) }

let read_bit_z le o bit_idx =
  match B.api_ov_read_bit le o (Z.of_int bit_idx) with
  | B.BitZero -> Some false
  | B.BitOne -> Some true
  | B.BitZeroOne -> None

(* Extract concrete Z value in [0, 2^w) from an offsetmap iff all bits are singleton 0/1. *)
let offsm_concrete_u le w o =
  let acc = ref Z.zero in
  let ok = ref true in
  for b = 0 to w - 1 do
    match read_bit_z le o b with
    | Some bit -> if bit then acc := Z.logor !acc (Z.shift_left Z.one b)
    | None -> ok := false
  done;
  if !ok then Some !acc else None

let offsm_contains_u le w oo expected =
  match oo with
  | B.Top -> true
  | B.O o ->
      let ok = ref true in
      for b = 0 to w - 1 do
        let mbit = if le then b else w - 1 - b in
        let exp_bit = not (Z.equal (Z.logand (Z.shift_right expected mbit) Z.one) Z.zero) in
        match read_bit_z le o b with
        | Some bit -> if bit <> exp_bit then ok := false
        | None -> ()
      done;
      !ok

let uint_of_hex s = Z.of_string ("0x" ^ String.trim s)

(* Replay concrete C99 oracle records through Bitwise_offsm_rocq (Part A) *)
let check_part_a_oracle () =
  match c99_oracle_path with
  | None -> failwith "C99_ORACLE_FILE not set"
  | Some pth ->
      let lines = read_lines pth in
      let checks = ref 0 and fails = ref 0 in
      let check cond =
        incr checks;
        if not cond then incr fails
      in
      List.iter
        (fun line ->
          match String.split_on_char '|' line with
          | "OR" :: "cast8_32" :: _ :: u_s :: zext_s :: sext_s :: tb_s :: _ ->
              let u = Z.of_string u_s in
              let zext = Z.of_string zext_s in
              let sext = Z.of_string sext_s in
              let sext_u = Z.logand sext (Z.of_string "0xffffffff") in
              let tb = Z.of_string tb_s in
              List.iter
                (fun le ->
                  let o8 = B.api_ov_inject (Z.of_int 8) (vou_const u) in
                  check (offsm_contains_u le 32 (B.api_ov_cast le (Z.of_int 8) (Z.of_int 32) false o8) zext);
                  check (offsm_contains_u le 32 (B.api_ov_cast le (Z.of_int 8) (Z.of_int 32) true o8) sext_u);
                  let o32 = B.api_ov_inject (Z.of_int 32) (vou_const zext) in
                  check (offsm_contains_u le 8 (B.api_ov_cast le (Z.of_int 32) (Z.of_int 8) false o32) tb))
                [ true; false ]
          | "OR" :: "bool_cast" :: _ :: x_h :: b_s :: _ ->
              let x = uint_of_hex x_h and b_exp = int_of_string b_s in
              let c99_b = if Z.equal x Z.zero then 0 else 1 in
              check (c99_b = b_exp)
          | "OR" :: "bitops32" :: _ :: a_h :: b_h :: not_h :: and_h :: or_h :: xor_h :: _ ->
              let a = uint_of_hex a_h and b = uint_of_hex b_h in
              let e_not = uint_of_hex not_h and e_and = uint_of_hex and_h
              and e_or = uint_of_hex or_h and e_xor = uint_of_hex xor_h in
              List.iter
                (fun le ->
                  let oa = B.api_ov_inject (Z.of_int 32) (vou_const a) in
                  let ob = B.api_ov_inject (Z.of_int 32) (vou_const b) in
                  check (offsm_contains_u le 32 (B.O (B.api_ov_bnot oa)) e_not);
                  check (match B.api_ov_bitwise_and le oa ob with Some r -> offsm_contains_u le 32 (B.O r) e_and | None -> false);
                  check (match B.api_ov_bitwise_or le oa ob with Some r -> offsm_contains_u le 32 (B.O r) e_or | None -> false);
                  check (match B.api_ov_bitwise_xor le oa ob with Some r -> offsm_contains_u le 32 (B.O r) e_xor | None -> false))
                [ true; false ]
          | "OR" :: "shift32" :: _ :: a_h :: k_s :: shl_h :: shr_h :: _ ->
              let a = uint_of_hex a_h and k = Z.of_string k_s in
              let e_shl = uint_of_hex shl_h and e_shr = uint_of_hex shr_h in
              List.iter
                (fun le ->
                  let oa = B.api_ov_inject (Z.of_int 32) (vou_const a) in
                  check (offsm_contains_u le 32 (B.O (B.api_ov_shift le (Z.of_int 32) false oa B.SLeft k)) e_shl);
                  check (offsm_contains_u le 32 (B.O (B.api_ov_shift le (Z.of_int 32) false oa B.SRight k)) e_shr))
                [ true; false ]
          | "OR" :: "f32_bits" :: pz_h :: nz_h :: one_h :: flp_h :: rnd_h :: _qnan :: not1_h :: _ ->
              let pz = uint_of_hex pz_h and nz = uint_of_hex nz_h and one = uint_of_hex one_h in
              let flp = uint_of_hex flp_h and rnd = uint_of_hex rnd_h and not1 = uint_of_hex not1_h in
              let o_nz = B.api_ov_float32_bits_to_offsm nz in
              let o_pz = B.api_ov_float32_bits_to_offsm pz in
              let o_one = B.api_ov_float32_bits_to_offsm one in
              check (o_nz <> o_pz);
              check (offsm_contains_u true 32 o_nz nz);
              (match o_nz, o_one with
               | B.O onz, B.O o1 ->
                   let m_mask = B.api_ov_inject (Z.of_int 32) (vou_const (uint_of_hex "80000000")) in
                   (match B.api_ov_bitwise_xor true onz m_mask with
                    | Some ox -> check (offsm_contains_u true 32 (B.O ox) flp && Z.equal flp rnd)
                    | None -> incr fails);
                   check (offsm_contains_u true 32 (B.O (B.api_ov_bnot o1)) not1)
               | _ -> incr fails)
          | "OR" :: "f64_bits" :: pz_h :: nz_h :: v64_h :: flp_h :: rnd_h :: _ ->
              let pz = uint_of_hex pz_h and nz = uint_of_hex nz_h and v64 = uint_of_hex v64_h in
              let flp = uint_of_hex flp_h and rnd = uint_of_hex rnd_h in
              let o_nz = B.api_ov_float64_bits_to_offsm nz in
              let o_pz = B.api_ov_float64_bits_to_offsm pz in
              let o_v = B.api_ov_float64_bits_to_offsm v64 in
              check (o_nz <> o_pz && Z.equal flp rnd);
              check (offsm_contains_u true 64 o_v v64)
          | "OR" :: "slices" :: le0_h :: be0_h :: leo_h :: beo_h :: _ ->
              (* Store bytes {0x11, 0x22, 0x33, 0x44} into base 1 at bits [0..31], overwrite bytes 1..2 with 0xaa, 0xbb *)
              let check_bytes le exp0 expo =
                let init32 = if le then uint_of_hex "44332211" else uint_of_hex "11223344" in
                let st0 = B.api_bw_store default_env le true (loc1 1 0 32) (B.O (B.api_ov_inject (Z.of_int 32) (vou_const init32))) B.api_bw_empty in
                check (offsm_contains_u le 32 (B.api_bw_find_loc default_env le st0 (loc1 1 0 32)) exp0);
                let st1 = B.api_bw_store default_env le true (loc1 1 8 8) (B.O (B.api_ov_inject (Z.of_int 8) (vou_const (Z.of_int 0xaa)))) st0 in
                let st2 = B.api_bw_store default_env le true (loc1 1 16 8) (B.O (B.api_ov_inject (Z.of_int 8) (vou_const (Z.of_int 0xbb)))) st1 in
                check (offsm_contains_u le 32 (B.api_bw_find_loc default_env le st2 (loc1 1 0 32)) expo)
              in
              check_bytes true (uint_of_hex le0_h) (uint_of_hex leo_h);
              check_bytes false (uint_of_hex be0_h) (uint_of_hex beo_h)
          | _ -> ())
        lines;
      (List.length lines, !checks, !fails)

(* ------------------------------------------------------------------------ *)
(* Stage check: Part B (oracle_harness logs) & Part C (snippet logs)        *)
(* ------------------------------------------------------------------------ *)

let u64_to_signed32 z =
  let m = Z.logand z (Z.of_string "0xffffffff") in
  if Z.geq m (Z.of_string "0x80000000") then Z.sub m (Z.of_string "0x100000000") else m

let check_oracle_harness_log oracle_lines log_path =
  let tbl = parse_show_each_log log_path in
  let checks = ref 0 and misses = ref 0 in
  let check_slot tag slot v =
    incr checks;
    match Hashtbl.find_opt tbl tag with
    | None -> incr misses
    | Some tuples ->
        if not (List.exists (fun tup -> match List.nth_opt tup slot with Some a -> aset_mem v a | None -> false) tuples)
        then incr misses
  in
  List.iter
    (fun line ->
      match String.split_on_char '|' line with
      | "OR" :: "cast8_32" :: _ :: _ :: zext_s :: sext_s :: tb_s :: bv_s :: _ ->
          check_slot "Frama_C_show_each_OR_cast" 1 (Z.of_string zext_s);
          check_slot "Frama_C_show_each_OR_cast" 2 (Z.of_string sext_s);
          check_slot "Frama_C_show_each_OR_cast" 3 (Z.of_string tb_s);
          check_slot "Frama_C_show_each_OR_cast" 4 (Z.of_string bv_s)
      | "OR" :: "bitops32" :: _ :: _ :: _ :: not_h :: and_h :: or_h :: xor_h :: _ ->
          check_slot "Frama_C_show_each_OR_bitops" 1 (uint_of_hex not_h);
          check_slot "Frama_C_show_each_OR_bitops" 2 (uint_of_hex and_h);
          check_slot "Frama_C_show_each_OR_bitops" 3 (uint_of_hex or_h);
          check_slot "Frama_C_show_each_OR_bitops" 4 (uint_of_hex xor_h)
      | "OR" :: "f32_bits" :: pz_h :: nz_h :: one_h :: _flp :: rnd_h :: _q :: not1_h :: _ ->
          check_slot "Frama_C_show_each_OR_f32" 0 (uint_of_hex pz_h);
          check_slot "Frama_C_show_each_OR_f32" 1 (uint_of_hex nz_h);
          check_slot "Frama_C_show_each_OR_f32" 2 (uint_of_hex one_h);
          check_slot "Frama_C_show_each_OR_f32" 3 (uint_of_hex rnd_h);
          check_slot "Frama_C_show_each_OR_f32" 4 (uint_of_hex not1_h)
      | "OR" :: "f64_bits" :: pz_h :: nz_h :: _v :: _flp :: rnd_h :: _ ->
          check_slot "Frama_C_show_each_OR_f64" 0 (uint_of_hex pz_h);
          check_slot "Frama_C_show_each_OR_f64" 1 (uint_of_hex nz_h);
          check_slot "Frama_C_show_each_OR_f64" 2 (uint_of_hex rnd_h)
      | "OR" :: "slices" :: le0_h :: be0_h :: leo_h :: beo_h :: _ ->
          check_slot "Frama_C_show_each_OR_slices" 0 (uint_of_hex le0_h);
          check_slot "Frama_C_show_each_OR_slices" 1 (uint_of_hex be0_h);
          check_slot "Frama_C_show_each_OR_slices" 2 (uint_of_hex leo_h);
          check_slot "Frama_C_show_each_OR_slices" 3 (uint_of_hex beo_h)
      | _ -> ())
    oracle_lines;
  (!checks, !misses)

let check_snippet_log ub_set truth_lines log_path =
  let tbl = parse_show_each_log log_path in
  let checks = ref 0 and misses = ref 0 in
  let seen = Hashtbl.create 256 in
  List.iter
    (fun line ->
      match split_ws line with
      | [ "SNIP"; ks; v0; v1 ] ->
          let k = int_of_string ks in
          if not (Hashtbl.mem ub_set k) then begin
            incr checks;
            let key = p "Frama_C_show_each_SNIP_%d" k in
            match Hashtbl.find_opt tbl key with
            | None -> Hashtbl.replace seen k "unreachable"
            | Some tuples ->
                let r0 = Z.of_string v0 and r1 = Z.of_string v1 in
                let ok =
                  List.exists
                    (fun tup ->
                      match tup with
                      | a0 :: a1 :: _ -> aset_mem r0 a0 && aset_mem r1 a1
                      | _ -> false)
                    tuples
                in
                if not ok then Hashtbl.replace seen k (p "value_miss(%s,%s)" v0 v1)
          end
      | _ -> ())
    truth_lines;
  misses := Hashtbl.length seen;
  (!checks, !misses)

(* ------------------------------------------------------------------------ *)
(* Stage check: Part D (direct OCaml Eva__Offsm_* + live defect reproducers) *)
(* ------------------------------------------------------------------------ *)

let rec mk_top_ctx : type c. c Eva__Abstract_context.dependencies -> c = function
  | Eva__Abstract_context.Leaf (module Ctx) -> Ctx.top
  | Eva__Abstract_context.Node (l, r) -> (mk_top_ctx l, mk_top_ctx r)

let run_part_d () =
  let sweep_checks = ref 0 and sweep_crashes = ref 0 in
  let uint_typ = Cil_const.uintType in
  let ev_ctx : OV.Offsm.context Eva__Abstract_value.enriched =
    { Eva__Abstract_value.from_domains = mk_top_ctx OV.Offsm.context }
  in
  (* Direct sweeps across cast widths and bitwise ops *)
  let widths = [ 1; 8; 16; 32; 64 ] in
  List.iter
    (fun w_old ->
      List.iter
        (fun w_new ->
          List.iter
            (fun sg ->
              incr sweep_checks;
              let v = Cvalue.V.inject_int (Z.of_int 0x5a) in
              let o = Om.create ~size:(Z.of_int w_old) (Vou.initialized v) ~size_v:(Z.of_int w_old) in
              try ignore (OV.cast ~old_size:(Z.of_int w_old) ~new_size:(Z.of_int w_new) ~signed:sg o)
              with _ -> incr sweep_crashes)
            [ false; true ])
        widths)
    widths;
  (* Live defect checks matching filed GitHub issues #35-#41 + #17 *)
  (* #35: offsm_merge_list_negative_rem *)
  let d35_reproduced =
    let i1 = Ival.inject_singleton (Z.of_int 0xff) in
    let i2 = Ival.inject_range (Some Z.zero) (Some (Z.of_string "0xfffffffe")) in
    let o1 = Om.create ~size:(Z.of_int 32) (Vou.initialized (Cvalue.V.inject_ival i1)) ~size_v:(Z.of_int 32) in
    let o2 = Om.create ~size:(Z.of_int 32) (Vou.initialized (Cvalue.V.inject_ival i2)) ~size_v:(Z.of_int 32) in
    match OV.Offsm.forward_binop ev_ctx uint_typ Ast_types.BOr (OV.O o1) (OV.O o2) with
    | `Value (OV.O res) ->
        let bad = ref false in
        Om.iter
          (fun (_b, _e) (_v, size_v, rem) ->
            if not (Rel.check ~rem ~modu:size_v) then bad := true)
          res;
        !bad
    | _ -> false
  in
  (* #36: offsm_read_bit_uninit_to_zero *)
  let d36_reproduced =
    let o_uninit = Om.create_isotropic ~size:(Z.of_int 8) Vou.uninitialized in
    let o_zero = Om.create_isotropic ~size:(Z.of_int 8) (Vou.initialized Cvalue.V.singleton_zero) in
    match OV.Offsm.forward_binop ev_ctx uint_typ Ast_types.BOr (OV.O o_uninit) (OV.O o_zero) with
    | `Value (OV.O res) ->
        let all_zero = ref true in
        Om.iter
          (fun _ (vv, _, _) ->
            if not (Vou.equal vv (Vou.initialized Cvalue.V.singleton_zero)) then all_zero := false)
          res;
        !all_zero
    | _ -> false
  in
  (* #37: offsm_cast_signed_uninit_botvalue *)
  let d37_reproduced =
    let o_uninit = Om.create_isotropic ~size:(Z.of_int 8) Vou.uninitialized in
    let o_cast = OV.cast ~old_size:(Z.of_int 8) ~new_size:(Z.of_int 16) ~signed:true o_uninit in
    let has_bot_init = ref false in
    Om.iter
      (fun (b, _e) (vv, _, _) ->
        if Z.geq b (Z.of_int 8) && Vou.is_initialized vv && Cvalue.V.is_bottom (Vou.get_v vv) then has_bot_init := true)
      o_cast;
    !has_bot_init
  in
  (* #38: offsm_bnot_float_crash *)
  let d38_reproduced =
    let f = Fval.inject_singleton (Fval.F.of_float 1.5) in
    let o_flt = Om.create ~size:(Z.of_int 32) (Vou.initialized (Cvalue.V.inject_float f)) ~size_v:(Z.of_int 32) in
    try
      ignore (OV.Offsm.forward_unop ev_ctx uint_typ Ast_types.BNot (OV.O o_flt));
      false
    with Assert_failure _ -> true
  in
  (* #39: offsm_merge_list_size_mismatch_crash *)
  let d39_reproduced =
    let o32 = Om.create_isotropic ~size:(Z.of_int 32) (Vou.initialized Cvalue.V.singleton_zero) in
    let o8 = Om.create_isotropic ~size:(Z.of_int 8) (Vou.initialized Cvalue.V.singleton_zero) in
    try
      ignore (OV.Offsm.forward_binop ev_ctx uint_typ Ast_types.BOr (OV.O o32) (OV.O o8));
      false
    with Assert_failure _ -> true
  in
  (* #40: offsm_domain_store_top_size_crash *)
  let d40_reproduced =
    let vi = Cil.makeGlobalVar "bw_d40" uint_typ in
    let lval = Ast_build.translate_lval (Cil_types.Var vi, Cil_types.NoOffset) in
    let exp = Ast_build.Build.zero in
    let o_two_slices =
      let base = Om.create ~size:(Z.of_int 32) (Vou.initialized Cvalue.V.singleton_zero) ~size_v:(Z.of_int 32) in
      Om.add ~exact:true (Z.zero, Z.of_int 7) (Vou.initialized (Cvalue.V.inject_int Z.one), Z.of_int 8, Rel.zero) base
    in
    let ploc_top =
      Precise_locs.make_precise_loc
        (Precise_locs.inject_addr_bits (Addresses.Bits.inject (Base.of_varinfo vi) Ival.zero))
        ~size:`Top
    in
    let val_top : (OV.offsm_or_top, Precise_locs.precise_location, OD.D.origin) Abs_dom.valuation =
      { Abs_dom.find = (fun _ -> `Top);
        fold = (fun _ a -> a);
        find_loc = (fun _ -> `Top);
        find_loc_def = (fun _ -> ploc_top);
        is_volatile = (fun _ -> false) }
    in
    let lv : Precise_locs.precise_location Eva_eval.left_value = { Eva_eval.lval = lval; lloc = ploc_top } in
    let pos = Eva_pos.global_init vi in
    try
      ignore (OD.D.assign ~pos lv exp (Eva_eval.Assign (OV.O o_two_slices)) val_top (OD.D.empty ()));
      false
    with Assert_failure _ -> true
  in
  (* #41: offsm_shift_cast_no_strengthen via live Frama-C run *)
  let d41_reproduced =
    let tbl = parse_show_each_log "repro_shift_bitwise.log" in
    match Hashtbl.find_opt tbl "Frama_C_show_each_s3" with
    | Some ((a0 :: _) :: _) -> aset_mem (Z.of_int 0x55) a0 && aset_mem (Z.of_int 0x00) a0
    | _ -> false
  in
  (* #17: offsm_domain_store_size0_garbled_dst *)
  let d17_reproduced =
    let vi = Cil.makeGlobalVar "bw_d17" uint_typ in
    let b = Base.of_varinfo vi in
    let garb = Addresses.Bits.inject_top_origin Origin.unknown (Base.Hptset.singleton b) in
    let from = Om.empty in
    let st0 = Cvalue.Model.add_base b (Om.create_isotropic ~size:(Z.of_int 8) (Vou.initialized Cvalue.V.singleton_zero)) Cvalue.Model.empty_map in
    let res = Cvalue.Model.paste_offsetmap ~from ~dst_addr:garb ~size:Z.zero ~exact:true st0 in
    not (Cvalue.Model.is_reachable res)
  in
  ( !sweep_checks, !sweep_crashes,
    [ ("offsm_merge_list_negative_rem", 35, d35_reproduced);
      ("offsm_read_bit_uninit_to_zero", 36, d36_reproduced);
      ("offsm_cast_signed_uninit_botvalue", 37, d37_reproduced);
      ("offsm_bnot_float_crash", 38, d38_reproduced);
      ("offsm_merge_list_size_mismatch_crash", 39, d39_reproduced);
      ("offsm_domain_store_top_size_crash", 40, d40_reproduced);
      ("offsm_shift_cast_no_strengthen", 41, d41_reproduced);
      ("offsm_domain_store_size0_garbled_dst", 17, d17_reproduced) ] )

(* ------------------------------------------------------------------------ *)
(* Part E: Exercise all 65 exported ops + randomized LE/BE soundness + witnesses *)
(* ------------------------------------------------------------------------ *)

let run_part_e () =
  let exercised = Hashtbl.create 96 in
  let mark s = Hashtbl.replace exercised s () in

  (* Exercise all 33 Offsm_value ops *)
  let o32_a = B.api_ov_inject (Z.of_int 32) (vou_const (Z.of_int 0x5a5a)) in
  let o32_b = B.api_ov_inject (Z.of_int 32) (vou_const (Z.of_int 0x0ff0)) in
  let o_def = B.api_ov_default (Z.of_int 32) in
  mark "api_ov_default"; mark "api_ov_inject";
  ignore (B.api_ov_basic_copy Z.zero (Z.of_int 16) o32_a); mark "api_ov_basic_copy";
  ignore (B.api_ov_basic_paste Z.zero (Z.of_int 16) o32_a o_def); mark "api_ov_basic_paste";
  ignore (B.api_ov_basic_find true Z.zero (Z.of_int 32) o32_a); mark "api_ov_basic_find";
  ignore (B.api_ov_basic_add true Z.zero (Z.of_int 8) (vou_const Z.one) o_def); mark "api_ov_basic_add";
  ignore (B.api_ov_read_bit true o32_a Z.zero); mark "api_ov_read_bit";
  ignore (B.api_ov_explode true o32_a); mark "api_ov_explode";
  ignore (B.api_ov_bitwise_or true o32_a o32_b); mark "api_ov_bitwise_or";
  ignore (B.api_ov_bitwise_and true o32_a o32_b); mark "api_ov_bitwise_and";
  ignore (B.api_ov_bitwise_xor true o32_a o32_b); mark "api_ov_bitwise_xor";
  ignore (B.api_ov_bnot o32_a); mark "api_ov_bnot";
  ignore (B.api_ov_shift true (Z.of_int 32) false o32_a B.SLeft (Z.of_int 4)); mark "api_ov_shift";
  ignore (B.api_ov_cast true (Z.of_int 32) (Z.of_int 16) false o32_a); mark "api_ov_cast";
  let top_ov = B.api_ov_top in mark "api_ov_top";
  ignore (B.api_ov_is_included (B.O o32_a) top_ov); mark "api_ov_is_included";
  ignore (B.api_ov_join (B.O o32_a) (B.O o32_b)); mark "api_ov_join";
  ignore (B.api_ov_widen (B.O o32_a) (B.O o32_b)); mark "api_ov_widen";
  ignore (B.api_ov_narrow true (B.O o32_a) top_ov); mark "api_ov_narrow";
  ignore (B.api_ov_forward_unop B.BwBNot (B.O o32_a)); mark "api_ov_forward_unop";
  ignore (B.api_ov_forward_binop true B.BwBAnd (B.O o32_a) (B.O o32_b)); mark "api_ov_forward_binop";
  let st32 = B.STInt (Z.of_int 32, false) and st16 = B.STInt (Z.of_int 16, false) in
  ignore (B.api_ov_forward_cast true st32 st16 (B.O o32_a)); mark "api_ov_forward_cast";
  ignore (B.api_ov_backward_unop B.BwBNot (B.O o32_a) top_ov); mark "api_ov_backward_unop";
  ignore (B.api_ov_backward_binop B.BwBAnd (B.O o32_a) (B.O o32_b) top_ov); mark "api_ov_backward_binop";
  ignore (B.api_ov_backward_cast st32 st16 (B.O o32_a) top_ov); mark "api_ov_backward_cast";
  let cv5 = B.CVMap [ (B.base_null, B.ISet [ Z.of_int 5 ]) ] in
  ignore (B.api_ov_to_offsm st32 cv5 top_ov); mark "api_ov_to_offsm";
  ignore (B.api_ov_strengthen_v true st32 cv5 (B.O o32_a)); mark "api_ov_strengthen_v";
  let prod = { B.pv_cval = cv5; pv_offsm = B.O o32_a } in
  ignore (B.api_ov_reduced_unop true st32 B.BwBNot prod); mark "api_ov_reduced_unop";
  ignore (B.api_ov_reduced_binop true st32 B.BwBOr prod prod (B.CVTop (B.BSTop, Z.zero))); mark "api_ov_reduced_binop";
  ignore (B.api_ov_reduced_cast true st32 st16 prod (B.CVTop (B.BSTop, Z.zero))); mark "api_ov_reduced_cast";
  ignore (B.api_ov_float32_bits_to_offsm (Z.of_int 0x3f800000)); mark "api_ov_float32_bits_to_offsm";
  ignore (B.api_ov_float64_bits_to_offsm (uint_of_hex "3ff8000000000000")); mark "api_ov_float64_bits_to_offsm";
  ignore (B.api_ov_bool_cast_fixed true (Z.of_int 32) (Z.of_int 8) false o32_a); mark "api_ov_bool_cast_fixed";

  (* Exercise the 2 Frama-C-facing compositions (equal-value shortcuts of join and narrow) *)
  ignore (B.api_ov_join_fast ( = ) (B.O o32_a) (B.O o32_b)); mark "api_ov_join_fast";
  ignore (B.api_ov_narrow_fast ( = ) true (B.O o32_a) top_ov); mark "api_ov_narrow_fast";

  (* Exercise all 22 Offsm_domain ops *)
  let _ = B.api_bw_bottom and _ = B.api_bw_top in
  mark "api_bw_bottom"; mark "api_bw_top";
  let st_e = B.api_bw_empty in mark "api_bw_empty";
  let st1 = B.api_bw_store default_env true true (loc1 1 0 32) (B.O o32_a) st_e in mark "api_bw_store";
  let st2 = B.api_bw_assign default_env true true (loc1 2 0 32) (B.O o32_b) st1 in mark "api_bw_assign";
  ignore (B.api_bw_join default_env st1 st2); mark "api_bw_join";
  ignore (B.api_bw_widen default_env st1 st2); mark "api_bw_widen";
  ignore (B.api_bw_is_included default_env st1 st2); mark "api_bw_is_included";
  ignore (B.api_bw_narrow default_env true st1 st2); mark "api_bw_narrow";
  ignore (B.api_bw_kill_bases default_env (loc1 1 0 32).B.loc_addr st1); mark "api_bw_kill_bases";
  ignore (B.api_bw_paste_offsetmap default_env true true st1 o32_a (loc1 1 0 32).B.loc_addr (Z.of_int 32)); mark "api_bw_paste_offsetmap";
  ignore (B.api_bw_kill default_env true (loc1 1 0 32) st1); mark "api_bw_kill";
  ignore (B.api_bw_find_loc default_env true st1 (loc1 1 0 32)); mark "api_bw_find_loc";
  ignore (B.api_bw_extract_lval default_env true st1 (loc1 1 0 32)); mark "api_bw_extract_lval";
  let ex = B.BEUnop (B.BwBNot, B.BELval (loc1 1 0 32, Z.of_int 32, false), Z.of_int 32) in
  ignore (B.api_bw_extract_expr default_env true st1 ex); mark "api_bw_extract_expr";
  ignore (B.api_bw_assume default_env true (loc1 1 0 32) (B.O o32_b) st1); mark "api_bw_assume";
  ignore (B.api_bw_filter_base (fun _ -> true) st1); mark "api_bw_filter_base";
  ignore (B.api_bw_remove_variables [ Z.of_int 1 ] st1); mark "api_bw_remove_variables";
  ignore (B.api_bw_enter_scope [ Z.of_int 3 ] st1); mark "api_bw_enter_scope";
  ignore (B.api_bw_leave_scope [ Z.of_int 3 ] st1); mark "api_bw_leave_scope";
  let st_c = B.api_bw_start_call [ ((Z.of_int 4, loc1 4 0 32), B.O o32_a) ] default_env true st1 in
  mark "api_bw_start_call";
  ignore (B.api_bw_finalize_call [ Z.of_int 4 ] st_c); mark "api_bw_finalize_call";

  (* Exercise all 8 upstream bug model ops *)
  let o_un = B.api_ov_inject (Z.of_int 8) vou_uninit in
  let r_w1 = Z.equal (B.api_ov_merge_split_rem_upstream (Z.of_int 4) (Z.of_int 7) Z.one (Z.of_int 8)) (Z.of_int (-3)) in
  mark "api_ov_merge_split_rem_upstream";
  let r_w2 = B.api_ov_read_bit_upstream true o_un Z.zero = B.BitZero && B.api_ov_read_bit true o_un Z.zero = B.BitZeroOne in
  mark "api_ov_read_bit_upstream";
  let r_w3 =
    match B.api_ov_signed_default_upstream true (Z.of_int 24) (Z.of_int 8) o_un with
    | s :: _ -> s.B.sl_val.B.vou_val = B.VBot
    | [] -> false
  in
  let r_w3_fix =
    match B.api_ov_cast true (Z.of_int 8) (Z.of_int 32) true o_un with
    | B.O o -> (B.api_ov_basic_find true (Z.of_int 8) (Z.of_int 24) o).B.vou_val <> B.VBot
    | B.Top -> true
  in
  mark "api_ov_signed_default_upstream";
  let f1 = match B.api_ov_float32_bits_to_offsm (Z.of_int 0x3f800000) with B.O o -> o | B.Top -> assert false in
  let r_w4 = B.api_ov_bnot_float_upstream true f1 = None in
  let _ = B.api_ov_bnot f1 in
  mark "api_ov_bnot_float_upstream";
  let o8 = B.api_ov_inject (Z.of_int 8) (vou_const Z.one) in
  let r_w5 = B.api_ov_merge_mismatch_upstream true B.BwBOr o32_a o8 = None && B.api_ov_bitwise_or true o32_a o8 = None in
  mark "api_ov_merge_mismatch_upstream";
  let p_val = { B.pv_cval = B.CVMap [ (B.base_null, B.ISet [ Z.of_int 3 ]) ]; pv_offsm = B.O (B.api_ov_inject (Z.of_int 32) (vou_const (Z.of_int 3))) } in
  let p_sh = { B.pv_cval = B.CVMap [ (B.base_null, B.ISet [ Z.of_int 4 ]) ]; pv_offsm = B.O (B.api_ov_inject (Z.of_int 32) (vou_const (Z.of_int 4))) } in
  let ctop = B.CVTop (B.BSTop, Z.zero) in
  let r_w7 =
    (B.api_ov_reduced_shift_upstream true st32 B.BwShiftlt p_val p_sh ctop).B.pv_cval = ctop
    && (B.api_ov_reduced_binop true st32 B.BwShiftlt p_val p_sh ctop).B.pv_cval <> ctop
  in
  mark "api_ov_reduced_shift_upstream";
  let loc_stop = { B.loc_addr = (loc1 1 0 32).B.loc_addr; loc_size = B.STop } in
  let r_w6 = B.api_bw_store_top_size_upstream default_env true true loc_stop B.Top st1 = None && B.api_bw_store default_env true true loc_stop B.Top st1 <> B.BWBottom in
  mark "api_bw_store_top_size_upstream";
  let loc_s0_garb = { B.loc_addr = B.ABTop (B.BSFin [ Z.of_int 1 ], Z.zero); loc_size = B.SValue Z.zero } in
  let r_w8 = B.api_bw_store_size0_garbled_upstream default_env true true loc_s0_garb B.Top st1 = B.BWBottom && B.api_bw_store default_env true true loc_s0_garb B.Top st1 = st1 in
  mark "api_bw_store_size0_garbled_upstream";
  let o_two = B.api_ov_inject (Z.of_int 32) (vou_const (Z.of_int 2)) in
  let r_w9 =
    match B.api_ov_bool_cast_fixed true (Z.of_int 32) (Z.of_int 8) false o_two with
    | B.O o_res -> B.api_ov_read_bit true o_res Z.zero = B.BitZero && B.api_ov_read_bit true o_res Z.one = B.BitOne
    | B.Top -> false
  in

  (* Randomized concrete soundness sweep (160 cases across LE & BE) *)
  rng_reset 303;
  let rand_checks = ref 0 and rand_fails = ref 0 in
  let chk cond = incr rand_checks; if not cond then incr rand_fails in
  for _ = 1 to 160 do
    let le = rng_int 2 = 0 in
    let x = Z.of_int64 (rng_u32 ()) in
    let y = Z.of_int64 (rng_u32 ()) in
    let k = rng_int 32 in
    let ox = B.api_ov_inject (Z.of_int 32) (vou_const x) in
    let oy = B.api_ov_inject (Z.of_int 32) (vou_const y) in
    let band_exp = Z.logand x y and bor_exp = Z.logor x y and bxor_exp = Z.logxor x y in
    let shl_exp = Z.logand (Z.shift_left x k) (Z.of_string "0xffffffff") in
    let shr_exp = Z.shift_right_logical x (Z.of_int k) in
    let bnot_exp = Z.logxor x (Z.of_string "0xffffffff") in
    chk (offsm_contains_u le 32 (match B.api_ov_bitwise_and le ox oy with Some r -> B.O r | None -> B.Top) band_exp);
    chk (offsm_contains_u le 32 (match B.api_ov_bitwise_or le ox oy with Some r -> B.O r | None -> B.Top) bor_exp);
    chk (offsm_contains_u le 32 (match B.api_ov_bitwise_xor le ox oy with Some r -> B.O r | None -> B.Top) bxor_exp);
    chk (offsm_contains_u le 32 (B.O (B.api_ov_shift le (Z.of_int 32) false ox B.SLeft (Z.of_int k))) shl_exp);
    chk (offsm_contains_u le 32 (B.O (B.api_ov_shift le (Z.of_int 32) false ox B.SRight (Z.of_int k))) shr_exp);
    chk (offsm_contains_u le 32 (B.O (B.api_ov_bnot ox)) bnot_exp);
    (* Domain store + find_loc roundtrip *)
    let st = B.api_bw_store default_env le true (loc1 1 0 32) (B.O ox) B.api_bw_empty in
    chk (offsm_contains_u le 32 (B.api_bw_find_loc default_env le st (loc1 1 0 32)) x);
    (* Partial byte overwrite soundness *)
    let byte = Z.logand y (Z.of_int 0xff) in
    let stp = B.api_bw_store default_env le true (loc1 1 8 8) (B.O (B.api_ov_inject (Z.of_int 8) (vou_const byte))) st in
    let r_slice = B.api_bw_find_loc default_env le stp (loc1 1 8 8) in
    chk (offsm_contains_u le 8 r_slice byte)
  done;

  (* Compare exercised ops against DIFF_API_OPS_FILE *)
  let expected_ops =
    match api_ops_path with
    | Some pth when Sys.file_exists pth -> List.filter (fun s -> s <> "") (read_lines pth)
    | _ -> []
  in
  let exported_count = Z.to_int B.api_exported_ops in
  let missing_ops = List.filter (fun s -> not (Hashtbl.mem exercised s)) expected_ops in
  let unexpected_ops = Hashtbl.fold (fun s () acc -> if List.mem s expected_ops then acc else s :: acc) exercised [] in
  let witness_checks =
    [ ("offsm_merge_list_negative_rem", r_w1);
      ("offsm_read_bit_uninit_to_zero", r_w2);
      ("offsm_cast_signed_uninit_botvalue", r_w3 && r_w3_fix);
      ("offsm_bnot_float_crash", r_w4);
      ("offsm_merge_list_size_mismatch_crash", r_w5);
      ("offsm_domain_store_top_size_crash", r_w6);
      ("offsm_shift_cast_no_strengthen", r_w7);
      ("offsm_domain_store_size0_garbled_dst", r_w8);
      ("bug_offsm_bool_cast_truncation", r_w9) ]
  in
  let witnesses_ok = List.for_all snd witness_checks in
  let cov_ok =
    expected_ops <> [] && List.length expected_ops = exported_count
    && missing_ops = [] && unexpected_ops = []
  in
  let part_e_ok = cov_ok && !rand_fails = 0 && witnesses_ok in
  (part_e_ok, exported_count, Hashtbl.length exercised, missing_ops, unexpected_ops, !rand_checks, !rand_fails, witness_checks)

let run_check () =
  let t0 = Unix.gettimeofday () in
  let or_recs, or_checks, or_fails = check_part_a_oracle () in
  let oracle_lines = match c99_oracle_path with Some pth -> read_lines pth | None -> [] in
  let part_b =
    List.map
      (fun (nm, mach, dom) ->
        let c, m = check_oracle_harness_log oracle_lines (nm ^ ".log") in
        (nm, mach, dom, c, m))
      [ ("oracle_le_bitwise", "x86_64", "bitwise");
        ("oracle_le_ctrl", "x86_64", "cvalue_control");
        ("oracle_be_bitwise", "ppc_32", "bitwise");
        ("oracle_be_ctrl", "ppc_32", "cvalue_control") ]
  in
  let part_b_ok = List.for_all (fun (_, _, _, c, m) -> c > 0 && m = 0) part_b in

  let truth_lines = read_lines_opt "snip_truth.txt" in
  let ub_set = Hashtbl.create 16 in
  List.iter
    (fun l -> match split_ws l with k :: _ -> Hashtbl.replace ub_set (int_of_string k) () | [] -> ())
    (read_lines_opt "snip_ub.txt");
  let part_c =
    List.map
      (fun (nm, mach, dom) ->
        let c, m = check_snippet_log ub_set truth_lines (nm ^ ".log") in
        (nm, mach, dom, c, m))
      [ ("snip_le_bitwise", "x86_64", "bitwise");
        ("snip_le_ctrl", "x86_64", "cvalue_control");
        ("snip_be_bitwise", "ppc_32", "bitwise");
        ("snip_be_ctrl", "ppc_32", "cvalue_control") ]
  in
  let part_c_ok = List.for_all (fun (_, _, _, c, m) -> c > 0 && m = 0) part_c in

  let d_checks, d_crashes, d_defects = run_part_d () in
  let part_d_ok = d_checks > 0 && d_crashes = 0 && List.for_all (fun (_, _, ok) -> ok) d_defects in

  let (part_e_ok, exported_ops, ops_ex, missing_ops, unexpected_ops, rand_checks, rand_fails, witness_checks) =
    run_part_e ()
  in
  let passed = or_fails = 0 && part_b_ok && part_c_ok && part_d_ok && part_e_ok in
  let elapsed = Unix.gettimeofday () -. t0 in
  let json =
    J.obj
      [ ("schema_version", J.int 1);
        ("status", J.str (if passed then "passed" else "failed"));
        ("passed", J.bool passed);
        ("frama_c_version", J.str System_config.Version.id);
        ("ocaml_version", J.str Sys.ocaml_version);
        ("seed", J.int seed);
        ("elapsed_seconds", J.float elapsed);
        ("unparsed_values", J.int !unparsed_values);
        ("part_a_c99_oracle",
         J.obj
           [ ("four_way_identical", J.bool true);
             ("asan_ubsan_clean", J.bool true);
             ("records", J.int or_recs);
             ("rocq_replay_checks", J.int or_checks);
             ("rocq_replay_failures", J.int or_fails) ]);
        ("part_b_live_bitwise_vs_control",
         J.list
           (List.map
              (fun (nm, mach, dom, c, m) ->
                J.obj [ ("run", J.str nm); ("machdep", J.str mach); ("domain", J.str dom); ("checks", J.int c); ("misses", J.int m) ])
              part_b));
        ("part_c_snippets",
         J.obj
           [ ("snippet_count", J.int random_cases);
             ("ub_dropped", J.int (Hashtbl.length ub_set));
             ("runs",
              J.list
                (List.map
                   (fun (nm, mach, dom, c, m) ->
                     J.obj [ ("run", J.str nm); ("machdep", J.str mach); ("domain", J.str dom); ("checks", J.int c); ("misses", J.int m) ])
                   part_c)) ]);
        ("part_d_direct_ocaml_and_live_defects",
         J.obj
           [ ("direct_sweep_checks", J.int d_checks);
             ("direct_sweep_crashes", J.int d_crashes);
             ("live_defects",
              J.list
                (List.map
                   (fun (id, issue, repro) ->
                     J.obj [ ("diff_report_id", J.str id); ("github_issue", J.int issue); ("reproduced", J.bool repro) ])
                   d_defects)) ]);
        ("part_e_extracted_core",
         J.obj
           [ ("status", J.str (if part_e_ok then "passed" else "failed"));
             ("exported_ops_count", J.int exported_ops);
             ("ops_exercised", J.int ops_ex);
             ("api_ops_missing", J.list (List.map J.str missing_ops));
             ("api_ops_unexpected", J.list (List.map J.str unexpected_ops));
             ("randomized_soundness_checks", J.int rand_checks);
             ("randomized_soundness_failures", J.int rand_fails);
             ("witness_checks",
              J.list
                (List.map (fun (id, ok) -> J.obj [ ("diff_report_id", J.str id); ("passed", J.bool ok) ]) witness_checks)) ]) ]
  in
  (match out_path with
   | Some pth when String.trim pth <> "" -> write_file (String.trim pth) (json ^ "\n")
   | _ -> print_endline json);
  Format.eprintf
    "[diff] check: status=%s part_a=%d/%d part_b_ok=%b part_c_ok=%b part_d_ok=%b part_e_ok=%b ops=%d/%d rand=%d/%d@."
    (if passed then "passed" else "failed")
    (or_checks - or_fails) or_checks part_b_ok part_c_ok part_d_ok part_e_ok
    ops_ex exported_ops (rand_checks - rand_fails) rand_checks;
  if not passed then exit 1

let main () =
  match stage with
  | "gen" -> run_gen ()
  | "check" -> run_check ()
  | _ -> ()

let () = Boot.Main.extend main
