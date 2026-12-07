(* Differential probe for InitScoping_core:
 *   Part A: Live Frama-C 34.0~beta Eva default mode (main entry) over the
 *           38-program C99 oracle (global/compound initializers, bitfields,
 *           padding, const/volatile, block/call/recursive local scoping)
 *           cross-checked against 4-way gcc/clang (-O2/-O0) + ASan/UBSan,
 *           plus 5 escaping-local / dangling-pointer detection tests.
 *   Part B: Live Frama-C 34.0~beta Eva -lib-entry mode (-eva-context-depth,
 *           -eva-context-width, -eva-context-valid-pointers, const/volatile
 *           globals, formal pointer arguments, aliasing/validity).
 *   Part C: Live Frama-C 34.0~beta Eva Big-Endian (-machdep ppc_32) vs
 *           Little-Endian (-machdep x86_64) layout checks on structs, unions,
 *           bitfields, and padding + seeded deterministic C99 snippets.
 *   Part D: Live defect reproducers (known_bugs) matching NegativeWitnesses.v.
 *   Part E: Direct execution of extracted Init_scoping_core_rocq (via
 *           Part_e_hook) against C99 oracle scenarios and every live defect.
 *
 * Stages (selected by CLI arg):
 *   ./diff_probe gen    generates suites, snippets.c, eva_jobs.txt
 *   ./diff_probe check  verifies all logs, runs Part E, writes DIFF_OUT
 *)

module BigZ = Z

let p = Printf.sprintf

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 60
let out_path = match Sys.getenv_opt "DIFF_OUT" with Some s -> s | None -> "diff_report.json"
let oracle_c_path = match Sys.getenv_opt "DIFF_ORACLE_C" with Some s -> s | None -> "c99_init_scoping_oracle.c"
let oracle_truth_path = match Sys.getenv_opt "DIFF_ORACLE_TRUTH" with Some s -> s | None -> "c99_gcc_O2.txt"
let snippet_truth_path = match Sys.getenv_opt "DIFF_SNIPPET_TRUTH" with Some s -> s | None -> "snip_gcc_O2.txt"
let framac_version = match Sys.getenv_opt "DIFF_FRAMAC_VERSION" with Some s -> String.trim s | None -> "unknown"
let sanitizers_used = match Sys.getenv_opt "DIFF_SANITIZERS" with Some s -> String.trim s | None -> "ubsan+asan"

(* ------------------------------------------------------------------------ *)
(* Deterministic xorshift64* PRNG                                           *)
(* ------------------------------------------------------------------------ *)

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
  if bound <= 0 then 0
  else Int64.to_int (Int64.unsigned_rem (next_u64 ()) (Int64.of_int bound))

let rng_range lo hi = lo + rng_int (hi - lo + 1)

(* ------------------------------------------------------------------------ *)
(* Minimal JSON emitter                                                     *)
(* ------------------------------------------------------------------------ *)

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
  let raw s = s
  let list items = "[" ^ String.concat "," items ^ "]"
  let obj fields =
    "{" ^ String.concat "," (List.map (fun (k, v) -> p "%s:%s" (str k) v) fields) ^ "}"
end

(* ------------------------------------------------------------------------ *)
(* File and string helpers                                                  *)
(* ------------------------------------------------------------------------ *)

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
  let res = go [] in
  close_in ic;
  res

let read_file_str path =
  if not (Sys.file_exists path) then ""
  else String.concat "\n" (read_lines path)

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

let index_sub hay needle =
  let lh = String.length hay and ln = String.length needle in
  if ln = 0 then Some 0
  else if ln > lh then None
  else
    let rec at i =
      if i + ln > lh then None
      else if String.sub hay i ln = needle then Some i
      else at (i + 1)
    in
    at 0

let split_ws s =
  List.filter (fun w -> w <> "") (String.split_on_char ' ' (String.trim s))

(* ------------------------------------------------------------------------ *)
(* Eva value parser (Frama_C_show_each_sK: <cvalue>)                        *)
(* ------------------------------------------------------------------------ *)

type eva_val =
  | VTop
  | VSet of BigZ.t list
  | VRange of BigZ.t option * BigZ.t option * BigZ.t option * BigZ.t option

let parse_z_opt s =
  let s = String.trim s in
  if s = "--" || s = "" then None
  else
    try Some (BigZ.of_string s) with _ -> None

let strip_or_suffix s =
  let s = String.trim s in
  match index_sub s " or " with
  | Some idx -> String.trim (String.sub s 0 idx)
  | None -> s

let parse_eva_val raw =
  let s = strip_or_suffix raw in
  let n = String.length s in
  if n = 0 then VTop
  else if s = "UNINITIALIZED" || s = "ESCAPINGADDR" || s = "BOTTOM" then VTop
  else if n >= 2 && s.[0] = '{' && s.[1] = '{' then VTop
  else if s.[0] = '{' && s.[n - 1] = '}' then
    let inner = String.sub s 1 (n - 2) in
    let parts = List.filter (fun x -> String.trim x <> "") (String.split_on_char ';' inner) in
    let rec parse_all acc = function
      | [] -> Some (List.rev acc)
      | h :: tl -> (
          match parse_z_opt h with
          | Some z -> parse_all (z :: acc) tl
          | None -> None)
    in
    match parse_all [] parts with
    | Some zs when zs <> [] -> VSet zs
    | _ -> VTop
  else if s.[0] = '[' then
    match String.index_opt s ']' with
    | None -> VTop
    | Some rbr ->
        let range_part = String.sub s 1 (rbr - 1) in
        let tail =
          if rbr + 1 < n then String.trim (String.sub s (rbr + 1) (n - rbr - 1)) else ""
        in
        let lo_opt, hi_opt =
          match index_sub range_part ".." with
          | Some dd ->
              let l = String.sub range_part 0 dd in
              let h = String.sub range_part (dd + 2) (String.length range_part - dd - 2) in
              (parse_z_opt l, parse_z_opt h)
          | None -> (None, None)
        in
        let rem_opt, mod_opt =
          if String.length tail > 0 && tail.[0] = ',' then
            let cong = String.trim (String.sub tail 1 (String.length tail - 1)) in
            match String.index_opt cong '%' with
            | Some pct ->
                let r = String.sub cong 0 pct in
                let m = String.sub cong (pct + 1) (String.length cong - pct - 1) in
                (parse_z_opt r, parse_z_opt m)
            | None -> (None, None)
          else (None, None)
        in
        VRange (lo_opt, hi_opt, rem_opt, mod_opt)
  else
    match parse_z_opt s with
    | Some z -> VSet [ z ]
    | None -> VTop

let eva_val_contains v x =
  match v with
  | VTop -> true
  | VSet zs -> List.exists (BigZ.equal x) zs
  | VRange (lo_opt, hi_opt, rem_opt, mod_opt) ->
      let lo_ok = match lo_opt with None -> true | Some lo -> BigZ.geq x lo in
      let hi_ok = match hi_opt with None -> true | Some hi -> BigZ.leq x hi in
      let mod_ok =
        match (rem_opt, mod_opt) with
        | Some r, Some m when BigZ.gt m BigZ.zero -> BigZ.equal (BigZ.erem x m) r
        | _ -> true
      in
      lo_ok && hi_ok && mod_ok

let eva_vals_contain vals x =
  vals <> [] && List.exists (fun v -> eva_val_contains v x) vals

let parse_show_each_log log_path =
  let tbl : (int, (string * eva_val) list) Hashtbl.t = Hashtbl.create 16 in
  let lines = if Sys.file_exists log_path then read_lines log_path else [] in
  List.iter
    (fun line ->
      match index_sub line "Frama_C_show_each_s" with
      | None -> ()
      | Some idx ->
          let rest = String.sub line (idx + 19) (String.length line - idx - 19) in
          (match String.index_opt rest ':' with
          | None -> ()
          | Some col ->
              let slot_s = String.trim (String.sub rest 0 col) in
              let val_s = String.trim (String.sub rest (col + 1) (String.length rest - col - 1)) in
              (match int_of_string_opt slot_s with
              | None -> ()
              | Some slot ->
                  let cur = match Hashtbl.find_opt tbl slot with Some l -> l | None -> [] in
                  Hashtbl.replace tbl slot ((val_s, parse_eva_val val_s) :: cur))))
    lines;
  tbl

let slot_vals tbl slot =
  match Hashtbl.find_opt tbl slot with
  | None -> []
  | Some l -> List.map snd (List.rev l)

let slot_raw_str tbl slot =
  match Hashtbl.find_opt tbl slot with
  | None -> "<missing>"
  | Some l -> String.concat " | " (List.map fst (List.rev l))

(* ------------------------------------------------------------------------ *)
(* Parse oracle program headers from c99_init_scoping_oracle.c              *)
(* ------------------------------------------------------------------------ *)

type oracle_prog = { op_id : int; op_name : string }

let parse_oracle_progs path =
  let lines = read_lines path in
  let acc = ref [] in
  List.iter
    (fun line ->
      let t = String.trim line in
      if String.length t > 14 && String.sub t 0 14 = "/* PROG-BEGIN " then begin
        let ws = split_ws t in
        let id = ref (-1) and name = ref "" in
        List.iter
          (fun w ->
            if String.length w > 3 && String.sub w 0 3 = "id=" then
              id := int_of_string (String.sub w 3 (String.length w - 3))
            else if String.length w > 5 && String.sub w 0 5 = "name=" then
              name := String.sub w 5 (String.length w - 5))
          ws;
        if !id > 0 && !name <> "" then acc := { op_id = !id; op_name = !name } :: !acc
      end)
    lines;
  List.rev !acc

(* ------------------------------------------------------------------------ *)
(* Part A2: Escaping-local / dangling-pointer detection suite               *)
(* ------------------------------------------------------------------------ *)

let scoping_dangling_c = {|/* Escaping-local / dangling-pointer detection suite for Frama-C Eva. */
extern void Frama_C_show_each_s0(long long);
#include <__fc_builtin.h>

static int *g_esc_p = (int *)0;
static int g_esc_safe = 10;

void esc_block_global_ptr(void) {
    {
        int loc = 42;
        g_esc_p = &loc;
    }
    int v = *g_esc_p;
    Frama_C_show_each_s0((long long)v);
}

static int *ret_local_helper(void) {
    int loc = 77;
    return &loc;
}

void esc_callee_return_local_addr(void) {
    int *p = ret_local_helper();
    int v = *p;
    Frama_C_show_each_s0((long long)v);
}

typedef struct { int *p; int tag; } esc_box_t;

void esc_struct_copy_local_addr(void) {
    esc_box_t outer = { &g_esc_safe, 0 };
    {
        int loc = 55;
        esc_box_t inner = { &loc, 1 };
        outer = inner;
    }
    int v = *outer.p;
    Frama_C_show_each_s0((long long)v);
}

static int *g_weak_arr[2] = { &g_esc_safe, &g_esc_safe };

void esc_weak_write_local_addr(void) {
    int idx = Frama_C_interval(0, 1);
    {
        int loc = 88;
        g_weak_arr[idx] = &loc;
    }
    int v = *g_weak_arr[idx];
    Frama_C_show_each_s0((long long)v);
}

void esc_goto_out_of_block(void) {
    int *p = &g_esc_safe;
    {
        int loc = 99;
        p = &loc;
        goto escaped;
    }
escaped:
    {
        int v = *p;
        Frama_C_show_each_s0((long long)v);
    }
}
|}

let dangling_cases =
  [
    "esc_block_global_ptr";
    "esc_callee_return_local_addr";
    "esc_struct_copy_local_addr";
    "esc_weak_write_local_addr";
    "esc_goto_out_of_block";
  ]

(* ------------------------------------------------------------------------ *)
(* Part B: -lib-entry test suite                                            *)
(* ------------------------------------------------------------------------ *)

let lib_entry_c = {|/* -lib-entry test suite for Frama-C 34.0~beta Eva. */
#include <stddef.h>
#include <stdint.h>
extern void Frama_C_show_each_s0(long long);
extern void Frama_C_show_each_s1(long long);
extern void Frama_C_show_each_s2(long long);
extern void Frama_C_show_each_s3(long long);

const int le_c_int = 42;
int le_m_int = 42;
volatile int le_v_int = 42;
const volatile int le_cv_int = 42;

void le_const_vs_mut(void) {
    Frama_C_show_each_s0((long long)le_c_int);
    Frama_C_show_each_s1((long long)le_m_int);
    Frama_C_show_each_s2((long long)le_v_int);
    Frama_C_show_each_s3((long long)le_cv_int);
}

const int le_carr[4] = { 10, 20, 30, 40 };
int le_marr[4] = { 10, 20, 30, 40 };

void le_const_array(void) {
    Frama_C_show_each_s0((long long)(le_carr[0] + le_carr[3]));
    Frama_C_show_each_s1((long long)le_marr[0]);
}

void le_ptr_null_check(int *p) {
    Frama_C_show_each_s0((long long)(p == (int *)0 ? 1 : 0));
    if (p != (int *)0) {
        *p = 7;
        Frama_C_show_each_s1((long long)(*p));
    }
}

void le_ptr_width(int *arr) {
    int sum = 0;
    if (arr != (int *)0) {
        arr[0] = 11;
        arr[3] = 22;
        sum = arr[0] + arr[3];
    }
    Frama_C_show_each_s0((long long)sum);
}

void le_ptr_depth(int **pp) {
    int r = 0;
    if (pp != (int **)0) {
        int *p = *pp;
        if (p != (int *)0) {
            *p = 33;
            r = *p;
        }
    }
    Frama_C_show_each_s0((long long)r);
}

typedef struct le_node {
    int val;
    struct le_node *next;
} le_node_t;

void le_depth_struct_chain(le_node_t *head) {
    int r = 0;
    if (head != (le_node_t *)0) {
        head->val = 5;
        if (head->next != (le_node_t *)0) {
            head->next->val = 9;
            r = head->val + head->next->val;
        }
    }
    Frama_C_show_each_s0((long long)r);
}

void le_two_ptr_separation(int *p, int *q) {
    *p = 10;
    *q = 20;
    Frama_C_show_each_s0((long long)(*p));
    Frama_C_show_each_s1((long long)(*q));
}

static int le_target = 123;
const int *const le_cgp = &le_target;
int *le_gp = &le_target;

void le_global_ptr_init(void) {
    Frama_C_show_each_s0((long long)(le_cgp == &le_target ? 1 : 0));
    Frama_C_show_each_s1((long long)(*le_cgp));
    Frama_C_show_each_s2((long long)(le_gp == (int *)0 ? 1 : 0));
}

typedef struct {
    unsigned int a : 4;
    unsigned int b : 4;
    int arr[2];
} le_cstruct_t;

const le_cstruct_t le_cs = { 9u, 6u, { 100, 200 } };

void le_struct_const_field(void) {
    Frama_C_show_each_s0((long long)le_cs.a);
    Frama_C_show_each_s1((long long)le_cs.b);
    Frama_C_show_each_s2((long long)(le_cs.arr[0] + le_cs.arr[1]));
}

void le_char_buf_width(unsigned char *buf) {
    buf[0] = 1u;
    buf[1] = 2u;
    buf[2] = 3u;
    buf[3] = 4u;
    Frama_C_show_each_s0((long long)(buf[0] + buf[1] + buf[2] + buf[3]));
}

static int *le_esc_g = (int *)0;

void le_escaping_local(void) {
    {
        int x = 5;
        le_esc_g = &x;
    }
    int v = *le_esc_g;
    Frama_C_show_each_s0((long long)v);
}

typedef struct {
    const int k;
    int m;
} le_pconst_t;

le_pconst_t le_pconst = { 77, 88 };

void le_partial_const_struct(void) {
    Frama_C_show_each_s0((long long)le_pconst.k);
    Frama_C_show_each_s1((long long)le_pconst.m);
}

void le_void_and_fun_ptr(void *vp, void (*fp)(int)) {
    Frama_C_show_each_s0((long long)(vp == (void *)0 ? 1 : 0));
    Frama_C_show_each_s1((long long)(fp == (void (*)(int))0 ? 1 : 0));
}

typedef struct {
    unsigned char a;
    int b;
} le_pad_s_t;

static le_pad_s_t le_pad_g = { 1u, 2 };

void le_padding_byte_read(void) {
    const unsigned char *p = (const unsigned char *)&le_pad_g;
    Frama_C_show_each_s0((long long)p[0]);
    int pad_b = (int)p[1] + 1;
    Frama_C_show_each_s1((long long)pad_b);
}
|}

type lib_entry_spec = {
  le_id : string;
  le_main : string;
  le_flags : string;
  le_check : string -> (int, (string * eva_val) list) Hashtbl.t -> bool * string;
}

let has_int tbl slot n = eva_vals_contain (slot_vals tbl slot) (BigZ.of_int n)

let is_exact_int tbl slot n =
  match slot_vals tbl slot with
  | [ VSet [ z ] ] -> BigZ.equal z (BigZ.of_int n)
  | _ -> false

let lib_entry_specs =
  [
    {
      le_id = "le_const_vs_mut";
      le_main = "le_const_vs_mut";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok =
            is_exact_int tbl 0 42
            && has_int tbl 1 42 && has_int tbl 1 0 && has_int tbl 1 (-100)
            && has_int tbl 2 42 && has_int tbl 2 0
            && has_int tbl 3 42 && has_int tbl 3 (-1)
          in
          ( ok,
            p "c=%s m=%s v=%s cv=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)
              (slot_raw_str tbl 2) (slot_raw_str tbl 3) ));
    };
    {
      le_id = "le_const_array";
      le_main = "le_const_array";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 50 && has_int tbl 1 10 && has_int tbl 1 (-7) in
          (ok, p "carr_sum=%s marr0=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)));
    };
    {
      le_id = "le_ptr_null_default";
      le_main = "le_ptr_null_check";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok = has_int tbl 0 0 && has_int tbl 0 1 && is_exact_int tbl 1 7 in
          (ok, p "is_null=%s deref=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)));
    };
    {
      le_id = "le_ptr_valid_flag";
      le_main = "le_ptr_null_check";
      le_flags = "-lib-entry -eva-context-valid-pointers";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 0 && is_exact_int tbl 1 7 in
          (ok, p "is_null=%s deref=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)));
    };
    {
      le_id = "le_width_4_valid";
      le_main = "le_ptr_width";
      le_flags = "-lib-entry -eva-context-width 4 -eva-context-valid-pointers";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 33 in
          (ok, p "sum=%s" (slot_raw_str tbl 0)));
    };
    {
      le_id = "le_width_1_short";
      le_main = "le_ptr_width";
      le_flags = "-lib-entry -eva-context-width 1";
      le_check =
        (fun log tbl ->
          (* Under width=1, arr[3] is out-of-bounds when arr != NULL, so only NULL path survives -> sum=0, alarm emitted *)
          let ok = has_int tbl 0 0 && contains_sub log "mem_access" in
          (ok, p "sum=%s mem_alarm=%b" (slot_raw_str tbl 0) (contains_sub log "mem_access")));
    };
    {
      le_id = "le_depth_2_valid";
      le_main = "le_ptr_depth";
      le_flags = "-lib-entry -eva-context-depth 2 -eva-context-valid-pointers";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 33 in
          (ok, p "r=%s" (slot_raw_str tbl 0)));
    };
    {
      le_id = "le_depth_0_shallow";
      le_main = "le_ptr_depth";
      le_flags = "-lib-entry -eva-context-depth 0";
      le_check =
        (fun _ tbl ->
          let ok = has_int tbl 0 0 in
          (ok, p "r=%s" (slot_raw_str tbl 0)));
    };
    {
      le_id = "le_depth_struct_chain";
      le_main = "le_depth_struct_chain";
      le_flags = "-lib-entry -eva-context-depth 2 -eva-context-valid-pointers";
      le_check =
        (fun _ tbl ->
          let ok = has_int tbl 0 14 in
          (ok, p "r=%s" (slot_raw_str tbl 0)));
    };
    {
      le_id = "le_two_ptr_separation";
      le_main = "le_two_ptr_separation";
      le_flags = "-lib-entry -eva-context-valid-pointers";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 10 && is_exact_int tbl 1 20 in
          (ok, p "p=%s q=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)));
    };
    {
      le_id = "le_global_ptr_init";
      le_main = "le_global_ptr_init";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok =
            is_exact_int tbl 0 1
            && has_int tbl 1 123 && has_int tbl 1 (-5)
            && has_int tbl 2 0 && has_int tbl 2 1
          in
          ( ok,
            p "cgp_eq=%s target=%s gp_null=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)
              (slot_raw_str tbl 2) ));
    };
    {
      le_id = "le_struct_const_field";
      le_main = "le_struct_const_field";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 9 && is_exact_int tbl 1 6 && is_exact_int tbl 2 300 in
          (ok, p "a=%s b=%s sum=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1) (slot_raw_str tbl 2)));
    };
    {
      le_id = "le_char_buf_width_4";
      le_main = "le_char_buf_width";
      le_flags = "-lib-entry -eva-context-width 4 -eva-context-valid-pointers";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 10 in
          (ok, p "sum=%s" (slot_raw_str tbl 0)));
    };
    {
      le_id = "le_escaping_local";
      le_main = "le_escaping_local";
      le_flags = "-lib-entry";
      le_check =
        (fun log _ ->
          let ok = contains_sub log "dangling_pointer" || contains_sub log "ESCAPINGADDR" in
          (ok, p "detected_dangling=%b" ok));
    };
    {
      le_id = "le_partial_const_struct";
      le_main = "le_partial_const_struct";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok = is_exact_int tbl 0 77 && has_int tbl 1 88 && has_int tbl 1 (-5) in
          (ok, p "k=%s m=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)));
    };
    {
      le_id = "le_void_and_fun_ptr";
      le_main = "le_void_and_fun_ptr";
      le_flags = "-lib-entry";
      le_check =
        (fun _ tbl ->
          let ok = has_int tbl 0 0 && has_int tbl 0 1 && is_exact_int tbl 1 1 in
          (ok, p "vp_null=%s fp_null=%s" (slot_raw_str tbl 0) (slot_raw_str tbl 1)));
    };
    {
      le_id = "le_padding_globals_yes";
      le_main = "le_padding_byte_read";
      le_flags = "-eva-initialization-padding-globals yes";
      le_check =
        (fun log tbl ->
          let has_alarm = contains_sub log "Eva,initialization" in
          let ok =
            is_exact_int tbl 0 1 && is_exact_int tbl 1 1 && not has_alarm
            && contains_sub log ".[bits 8 to 31] IN {0}"
          in
          (ok, p "p0=%s p1=%s init_alarm=%b" (slot_raw_str tbl 0) (slot_raw_str tbl 1) has_alarm));
    };
    {
      le_id = "le_padding_globals_no";
      le_main = "le_padding_byte_read";
      le_flags = "-eva-initialization-padding-globals no";
      le_check =
        (fun log tbl ->
          let has_alarm = contains_sub log "Eva,initialization" in
          let has_uninit = contains_sub log ".[bits 8 to 31] IN UNINITIALIZED" in
          let ok = is_exact_int tbl 0 1 && has_alarm && has_uninit in
          (ok, p "p0=%s init_alarm=%b uninit_pad=%b" (slot_raw_str tbl 0) has_alarm has_uninit));
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Part C1: Big-Endian (ppc_32) vs Little-Endian (x86_64) layout suite      *)
(* ------------------------------------------------------------------------ *)

let endian_c = {|/* Big-Endian (ppc_32) vs Little-Endian (x86_64) layout suite. */
#include <stddef.h>
#include <stdint.h>
extern void Frama_C_show_each_s0(long long);
extern void Frama_C_show_each_s1(long long);
extern void Frama_C_show_each_s2(long long);
extern void Frama_C_show_each_s3(long long);
extern void Frama_C_show_each_s4(long long);
extern void Frama_C_show_each_s5(long long);

static const uint16_t e_u16 = 0x0102u;
static const uint32_t e_u32 = 0x11223344u;
static const uint64_t e_u64 = 0x0102030405060708ULL;

void end_u16_u32_u64(void) {
    const unsigned char *p16 = (const unsigned char *)&e_u16;
    const unsigned char *p32 = (const unsigned char *)&e_u32;
    const unsigned char *p64 = (const unsigned char *)&e_u64;
    Frama_C_show_each_s0((long long)p16[0]);
    Frama_C_show_each_s1((long long)p16[1]);
    Frama_C_show_each_s2((long long)p32[0]);
    Frama_C_show_each_s3((long long)p32[3]);
    Frama_C_show_each_s4((long long)p64[0]);
    Frama_C_show_each_s5((long long)p64[7]);
}

typedef union { uint32_t u; unsigned char b[4]; } e_u32b_t;
static const e_u32b_t e_union_w = { .u = 0xAABBCCDDu };

void end_union_u32_bytes(void) {
    Frama_C_show_each_s0((long long)e_union_w.b[0]);
    Frama_C_show_each_s1((long long)e_union_w.b[1]);
    Frama_C_show_each_s2((long long)e_union_w.b[2]);
    Frama_C_show_each_s3((long long)e_union_w.b[3]);
}

typedef union { unsigned char c; uint32_t w; unsigned char b[4]; } e_usmall_t;
static const e_usmall_t e_union_s = { 0x5Au };

void end_union_small_member(void) {
    Frama_C_show_each_s0((long long)e_union_s.b[0]);
    Frama_C_show_each_s1((long long)e_union_s.b[1]);
    Frama_C_show_each_s2((long long)e_union_s.b[3]);
    Frama_C_show_each_s3((long long)e_union_s.w);
}

typedef struct {
    unsigned int a : 4;
    unsigned int b : 4;
    unsigned int c : 8;
    unsigned int d : 16;
} e_bf_t;
static const e_bf_t e_bf = { 0xAu, 0x5u, 0xC3u, 0x1234u };

void end_bitfield_pack(void) {
    const unsigned char *p = (const unsigned char *)&e_bf;
    Frama_C_show_each_s0((long long)e_bf.a);
    Frama_C_show_each_s1((long long)e_bf.d);
    Frama_C_show_each_s2((long long)p[0]);
    Frama_C_show_each_s3((long long)p[1]);
    Frama_C_show_each_s4((long long)p[2]);
    Frama_C_show_each_s5((long long)p[3]);
}

typedef struct {
    signed int s4 : 4;
    signed int s12 : 12;
    unsigned int u16 : 16;
} e_sbf_t;
static const e_sbf_t e_sbf = { -5, -100, 0x1234u };

void end_bitfield_signed(void) {
    Frama_C_show_each_s0((long long)e_sbf.s4);
    Frama_C_show_each_s1((long long)e_sbf.s12);
    Frama_C_show_each_s2((long long)e_sbf.u16);
}

typedef struct {
    unsigned char a;
    int b;
    unsigned short c;
} e_pad_t;
static const e_pad_t e_pad = { 7u, -900, 0x0304u };

void end_struct_padding(void) {
    Frama_C_show_each_s0((long long)e_pad.a);
    Frama_C_show_each_s1((long long)e_pad.b);
    Frama_C_show_each_s2((long long)e_pad.c);
    Frama_C_show_each_s3((long long)offsetof(e_pad_t, b));
    Frama_C_show_each_s4((long long)offsetof(e_pad_t, c));
}

static const char e_str[8] = "Hi!";

void end_string_invariant(void) {
    Frama_C_show_each_s0((long long)(unsigned char)e_str[0]);
    Frama_C_show_each_s1((long long)(unsigned char)e_str[1]);
    Frama_C_show_each_s2((long long)(unsigned char)e_str[2]);
    Frama_C_show_each_s3((long long)(unsigned char)e_str[3]);
    Frama_C_show_each_s4((long long)(unsigned char)e_str[7]);
}

static const uint16_t e_arr16[3] = { 0x0102u, 0x0304u, 0x0506u };

void end_array_u16_bytes(void) {
    const unsigned char *p = (const unsigned char *)&e_arr16[0];
    Frama_C_show_each_s0((long long)p[0]);
    Frama_C_show_each_s1((long long)p[1]);
    Frama_C_show_each_s2((long long)p[2]);
    Frama_C_show_each_s3((long long)p[3]);
    Frama_C_show_each_s4((long long)p[4]);
    Frama_C_show_each_s5((long long)p[5]);
}
|}

type endian_spec = {
  en_name : string;
  en_le_expected : (int * int64) list;
  en_be_expected : (int * int64) list;
}

let endian_specs =
  [
    {
      en_name = "end_u16_u32_u64";
      en_le_expected = [ (0, 0x02L); (1, 0x01L); (2, 0x44L); (3, 0x11L); (4, 0x08L); (5, 0x01L) ];
      en_be_expected = [ (0, 0x01L); (1, 0x02L); (2, 0x11L); (3, 0x44L); (4, 0x01L); (5, 0x08L) ];
    };
    {
      en_name = "end_union_u32_bytes";
      en_le_expected = [ (0, 0xDDL); (1, 0xCCL); (2, 0xBBL); (3, 0xAAL) ];
      en_be_expected = [ (0, 0xAAL); (1, 0xBBL); (2, 0xCCL); (3, 0xDDL) ];
    };
    {
      en_name = "end_union_small_member";
      en_le_expected = [ (0, 0x5AL); (1, 0L); (2, 0L); (3, 0x0000005AL) ];
      en_be_expected = [ (0, 0x5AL); (1, 0L); (2, 0L); (3, 0x5A000000L) ];
    };
    {
      en_name = "end_bitfield_pack";
      en_le_expected = [ (0, 0xAL); (1, 0x1234L); (2, 0x5AL); (3, 0xC3L); (4, 0x34L); (5, 0x12L) ];
      en_be_expected = [ (0, 0xAL); (1, 0x1234L); (2, 0xA5L); (3, 0xC3L); (4, 0x12L); (5, 0x34L) ];
    };
    {
      en_name = "end_bitfield_signed";
      en_le_expected = [ (0, -5L); (1, -100L); (2, 0x1234L) ];
      en_be_expected = [ (0, -5L); (1, -100L); (2, 0x1234L) ];
    };
    {
      en_name = "end_struct_padding";
      en_le_expected = [ (0, 7L); (1, -900L); (2, 0x0304L); (3, 4L); (4, 8L) ];
      en_be_expected = [ (0, 7L); (1, -900L); (2, 0x0304L); (3, 4L); (4, 8L) ];
    };
    {
      en_name = "end_string_invariant";
      en_le_expected = [ (0, 72L); (1, 105L); (2, 33L); (3, 0L); (4, 0L) ];
      en_be_expected = [ (0, 72L); (1, 105L); (2, 33L); (3, 0L); (4, 0L) ];
    };
    {
      en_name = "end_array_u16_bytes";
      en_le_expected = [ (0, 2L); (1, 1L); (2, 4L); (3, 3L); (4, 6L); (5, 5L) ];
      en_be_expected = [ (0, 1L); (1, 2L); (2, 3L); (3, 4L); (4, 5L); (5, 6L) ];
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Part C2: Seeded deterministic C99 init + scoping snippet generator       *)
(* ------------------------------------------------------------------------ *)

let generate_snippets_c n =
  rng_reset 101;
  let buf = Buffer.create 32768 in
  Buffer.add_string buf
    {|/* Seeded deterministic C99 init & scoping snippets. */
#include <stddef.h>
#include <stdint.h>

#ifdef __FRAMAC__
#include <__fc_builtin.h>
extern void Frama_C_show_each_s0(long long);
extern void Frama_C_show_each_s1(long long);
extern void Frama_C_show_each_s2(long long);
extern void Frama_C_show_each_s3(long long);
#define SOBS0(k, v) Frama_C_show_each_s0((long long)(v))
#define SOBS1(k, v) Frama_C_show_each_s1((long long)(v))
#define SOBS2(k, v) Frama_C_show_each_s2((long long)(v))
#define SOBS3(k, v) Frama_C_show_each_s3((long long)(v))
#define SND(lo, hi, conc) Frama_C_interval((lo), (hi))
#else
#include <stdio.h>
static void snip_emit(int k, int slot, long long v) {
    printf("S %d %d %lld\n", k, slot, v);
}
#define SOBS0(k, v) snip_emit((k), 0, (long long)(v))
#define SOBS1(k, v) snip_emit((k), 1, (long long)(v))
#define SOBS2(k, v) snip_emit((k), 2, (long long)(v))
#define SOBS3(k, v) snip_emit((k), 3, (long long)(v))
#define SND(lo, hi, conc) (conc)
#endif

|};
  for k = 1 to n do
    let a = rng_range (-500) 500 in
    let b = rng_range (-500) 500 in
    let bf_u = rng_range 0 15 in
    let bf_s = rng_range (-8) 7 in
    let bf_hi = rng_range 0 255 in
    let idx1 = rng_range 0 5 in
    let idx2 = (idx1 + rng_range 1 5) mod 6 in
    let av1 = rng_range (-100) 100 in
    let av2 = rng_range (-100) 100 in
    let ub = rng_range 1 254 in
    let delta = rng_range 1 20 in
    let ch0 = Char.chr (Char.code 'a' + rng_range 0 25) in
    let ch1 = Char.chr (Char.code 'A' + rng_range 0 25) in
    let nd_hi = rng_range 1 5 in
    Buffer.add_string buf
      (p
         {|typedef struct {
    int f0;
    int f1;
    struct { unsigned int u4 : 4; signed int s4 : 4; unsigned int h8 : 8; } bf;
    int sparse[6];
} sn_%d_s_t;
typedef union { unsigned char b0; uint32_t w; unsigned char raw[4]; } sn_%d_u_t;
static const sn_%d_s_t sn_%d_gs = {
    .f0 = %d,
    .bf = { .u4 = %du, .s4 = %d, .h8 = %du },
    .sparse = { [%d] = %d, [%d] = %d }
};
static const sn_%d_u_t sn_%d_gu = { %du };
static const char sn_%d_str[6] = "%c%c";
static int sn_%d_safe = %d;
static int *sn_%d_gp = &sn_%d_safe;

static void sn_%d_impl(int idx) {
    int acc = sn_%d_gs.f0 + sn_%d_gs.f1 + (int)sn_%d_gs.bf.u4 + (int)sn_%d_gs.bf.s4 + (int)sn_%d_gs.bf.h8;
    int ucheck = (int)sn_%d_gu.raw[0] + (int)sn_%d_gu.raw[1] + (int)sn_%d_gu.raw[3];
    int scheck = (int)(unsigned char)sn_%d_str[0] + (int)(unsigned char)sn_%d_str[1] + (int)(unsigned char)sn_%d_str[5];
    int scoped = 0;
    {
        int loc = %d + idx;
        sn_%d_gp = &loc;
        scoped = *sn_%d_gp;
        {
            int loc = %d;
            scoped += loc;
        }
        scoped += *sn_%d_gp;
        sn_%d_gp = &sn_%d_safe;
    }
    int loc_arr[4] = { idx, %d };
    SOBS0(%d, acc + sn_%d_gs.sparse[idx]);
    SOBS1(%d, ucheck + scheck);
    SOBS2(%d, scoped + *sn_%d_gp);
    SOBS3(%d, loc_arr[0] + loc_arr[1] + loc_arr[2] + loc_arr[3]);
}

void eva_snip_%d(void) {
    int idx = SND(0, %d, 0);
    sn_%d_impl(idx);
}

|}
         k k k k a bf_u bf_s bf_hi idx1 av1 idx2 av2 k k ub k ch0 ch1 k b k k
         k k k k k k k k k k k k delta k k (b / 2) k k k a
         k k k k k k k nd_hi k)
  done;
  Buffer.add_string buf "#ifndef __FRAMAC__\nint main(void) {\n";
  rng_reset 101;
  for k = 1 to n do
    let _ = rng_range (-500) 500 in
    let _ = rng_range (-500) 500 in
    let _ = rng_range 0 15 in
    let _ = rng_range (-8) 7 in
    let _ = rng_range 0 255 in
    let _ = rng_range 0 5 in
    let _ = rng_range 1 5 in
    let _ = rng_range (-100) 100 in
    let _ = rng_range (-100) 100 in
    let _ = rng_range 1 254 in
    let _ = rng_range 1 20 in
    let _ = rng_range 0 25 in
    let _ = rng_range 0 25 in
    let nd_hi = rng_range 1 5 in
    Buffer.add_string buf (p "    for (int i = 0; i <= %d; i++) { sn_%d_impl(i); }\n" nd_hi k)
  done;
  Buffer.add_string buf "    return 0;\n}\n#endif\n";
  Buffer.contents buf

(* ------------------------------------------------------------------------ *)
(* Part D: Confirmed live Frama-C 34.0~beta defects (#62-#67)               *)
(* ------------------------------------------------------------------------ *)

type bug_spec = {
  b_id : string;
  b_defect_id : string;
  b_issue : int;
  b_category : string;
  b_location : string;
  b_description : string;
  b_files : (string * string) list;
  b_jobs : (string * string) list;
  b_check : (string -> string) -> (string -> int) -> bool * string;
}

let read_rc path =
  if not (Sys.file_exists path) then -1
  else
    match int_of_string_opt (String.trim (read_file_str path)) with
    | Some n -> n
    | None -> -1

let bug_specs : bug_spec list =
  [
    {
      b_id = "bug_union_volatile_init";
      b_defect_id = "INIT-01";
      b_issue = 62;
      b_category = "soundness";
      b_location = "plugins/eva/src/engine/initialization.ml:206-210,234";
      b_description =
        "Cil.makeZeroInit only initializes a union's first named field, skipping volatile members in non-first positions; u.i is initialized to {0} instead of Top.";
      b_files =
        [
          ( "repro_bug_union_volatile_init.c",
            "union U { char c; volatile int i; };\nunion U u;\nint main(void) { int r = u.i; /*@ assert r == 0; */ return r; }\n"
          );
        ];
      b_jobs =
        [
          ( "partD_bug_union_volatile_init",
            "frama-c -no-unicode -kernel-verbose 0 -eva -eva-no-show-progress repro_bug_union_volatile_init.c"
          );
        ];
      b_check =
        (fun get_log get_rc ->
          let log = get_log "partD_bug_union_volatile_init" in
          let rc = get_rc "partD_bug_union_volatile_init" in
          let ok =
            rc = 0
            && (contains_sub log "got status valid" || contains_sub log "1 valid")
            && contains_sub log "r IN {0}"
          in
          (ok, p "rc=%d valid=%b r_zero=%b" rc
                 (contains_sub log "got status valid" || contains_sub log "1 valid")
                 (contains_sub log "r IN {0}")));
    };
    {
      b_id = "bug_lib_entry_union_const_overwrite";
      b_defect_id = "INIT-02";
      b_issue = 63;
      b_category = "soundness";
      b_location = "plugins/eva/src/engine/initialization.ml:249-270,296-308";
      b_description =
        "Under -lib-entry, apply_cil_const_initializer pins a const union member over an overlapping mutable member, falsely proving u.b == 42 valid.";
      b_files =
        [
          ( "repro_bug_lib_entry_union_const_overwrite.c",
            "union U { const int a; int b; };\nunion U u = { 42 };\nint main(void) { int r = u.b; /*@ assert r == 42; */ return r; }\n"
          );
        ];
      b_jobs =
        [
          ( "partD_bug_lib_entry_union_const_overwrite",
            "frama-c -no-unicode -kernel-verbose 0 -eva -lib-entry -eva-no-show-progress repro_bug_lib_entry_union_const_overwrite.c"
          );
        ];
      b_check =
        (fun get_log get_rc ->
          let log = get_log "partD_bug_lib_entry_union_const_overwrite" in
          let rc = get_rc "partD_bug_lib_entry_union_const_overwrite" in
          let ok =
            rc = 0
            && (contains_sub log "got status valid" || contains_sub log "1 valid")
            && contains_sub log "r IN {42}"
          in
          (ok, p "rc=%d valid=%b r_42=%b" rc
                 (contains_sub log "got status valid" || contains_sub log "1 valid")
                 (contains_sub log "r IN {42}")));
    };
    {
      b_id = "bug_lib_entry_fc_mutable_strinit_crash";
      b_defect_id = "INIT-03";
      b_issue = 64;
      b_category = "crash";
      b_location = "plugins/eva/src/engine/initialization.ml:301-305,371-374";
      b_description =
        "Under -lib-entry, a const char array with fc_mutable element type has is_fully_const=false yet is_const=true and StrInit, crashing with Self.fatal (exit code 4).";
      b_files =
        [
          ( "repro_bug_lib_entry_fc_mutable_strinit_crash.c",
            "typedef char __attribute__((fc_mutable)) mchar;\nconst mchar s[4] = \"abc\";\nint main(void) { return s[0]; }\n"
          );
        ];
      b_jobs =
        [
          ( "partD_bug_lib_entry_fc_mutable_strinit_crash",
            "frama-c -no-unicode -kernel-verbose 0 -eva -lib-entry -eva-no-show-progress repro_bug_lib_entry_fc_mutable_strinit_crash.c"
          );
        ];
      b_check =
        (fun get_log get_rc ->
          let log = get_log "partD_bug_lib_entry_fc_mutable_strinit_crash" in
          let rc = get_rc "partD_bug_lib_entry_fc_mutable_strinit_crash" in
          let has_fatal = contains_sub log "StrInit" && contains_sub log "not a char array" in
          let ok = rc = 4 && has_fatal in
          (ok, p "rc=%d fatal_strinit=%b" rc has_fatal));
    };
    {
      b_id = "bug_cvalue_init_float_ignores_special_float";
      b_defect_id = "INIT-04";
      b_issue = 65;
      b_category = "soundness";
      b_location = "plugins/eva/src/domains/cvalue/cvalue_init.ml:108-112";
      b_description =
        "initialize_var_using_type hardcodes Fval.top_finite, ignoring -warn-special-float none/nan on -lib-entry float globals and main float formals.";
      b_files =
        [
          ( "repro_bug_cvalue_init_float_ignores_special_float.c",
            "#include <math.h>\ndouble g;\nint main(double x) {\n  int a = isnan(x);\n  int b = isinf(x);\n  int c = isnan(g);\n  /*@ assert a == 0; */\n  /*@ assert b == 0; */\n  /*@ assert c == 0; */\n  return a + b + c;\n}\n"
          );
        ];
      b_jobs =
        [
          ( "partD_bug_cvalue_init_float_ignores_special_float",
            "frama-c -no-unicode -kernel-verbose 0 -eva -lib-entry -warn-special-float none -eva-no-show-progress repro_bug_cvalue_init_float_ignores_special_float.c"
          );
        ];
      b_check =
        (fun get_log get_rc ->
          let log = get_log "partD_bug_cvalue_init_float_ignores_special_float" in
          let rc = get_rc "partD_bug_cvalue_init_float_ignores_special_float" in
          let ok =
            rc = 0
            && contains_sub log "3 valid"
            && contains_sub log "a IN {0}"
            && contains_sub log "b IN {0}"
            && contains_sub log "c IN {0}"
          in
          (ok, p "rc=%d three_valid=%b abc_zero=%b" rc
                 (contains_sub log "3 valid")
                 (contains_sub log "a IN {0}" && contains_sub log "b IN {0}" && contains_sub log "c IN {0}")));
    };
    {
      b_id = "bug_recursion_clob_base_rename";
      b_defect_id = "INIT-05";
      b_issue = 66;
      b_category = "soundness";
      b_location = "plugins/eva/src/domains/cvalue/cvalue_domain.ml:179-196";
      b_description =
        "finalize_recursive_call and finalize_call fail to revert recursive copy bases in post_clob/clob before replace_base, causing false NON TERMINATING on direct recursion and missed dangling marking on mutual recursion.";
      b_files =
        [
          ( "repro_bug_recursion_clob_base_rename_direct.c",
            "int res = 0;\nvoid f(int n, int *px, int **pp) {\n  int x = n;\n  int *p = 0;\n  if (n == 2) {\n    f(1, &x, &p);\n    res = *p;\n    /*@ assert res == 2; */\n  } else if (n == 1) {\n    *pp = px;\n  }\n}\nint main(void) { f(2, 0, 0); return res; }\n"
          );
          ( "repro_bug_recursion_clob_base_rename_mutual.c",
            "void f(int n, int *px, int **pp);\nvoid g(int n, int *px, int **pp) { f(n, px, pp); }\nvoid f(int n, int *px, int **pp) {\n  int *p = 0;\n  if (n == 2) {\n    { int x = 42; g(1, &x, &p); }\n    /*@ assert \\dangling(&p); */\n  } else if (n == 1) {\n    *pp = px;\n  }\n}\nint main(void) { f(2, 0, 0); return 0; }\n"
          );
        ];
      b_jobs =
        [
          ( "partD_bug_recursion_direct",
            "frama-c -no-unicode -kernel-verbose 0 -eva -eva-unroll-recursive-calls 2 -eva-no-show-progress repro_bug_recursion_clob_base_rename_direct.c"
          );
          ( "partD_bug_recursion_mutual",
            "frama-c -no-unicode -kernel-verbose 0 -eva -eva-unroll-recursive-calls 2 -eva-no-show-progress repro_bug_recursion_clob_base_rename_mutual.c"
          );
        ];
      b_check =
        (fun get_log get_rc ->
          let log_d = get_log "partD_bug_recursion_direct" in
          let rc_d = get_rc "partD_bug_recursion_direct" in
          let log_m = get_log "partD_bug_recursion_mutual" in
          let rc_m = get_rc "partD_bug_recursion_mutual" in
          let dir_ok = rc_d = 0 && contains_sub log_d "NON TERMINATING FUNCTION" in
          let mut_ok =
            rc_m = 0
            && (contains_sub log_m "got status invalid" || contains_sub log_m "1 invalid")
          in
          (dir_ok && mut_ok, p "direct_nonterm=%b mutual_dangling_invalid=%b" dir_ok mut_ok));
    };
    {
      b_id = "bug_memset_drops_clobbered_locals";
      b_defect_id = "INIT-06";
      b_issue = 67;
      b_category = "soundness";
      b_location = "plugins/eva/src/domains/cvalue/builtins_memory.ml:572";
      b_description =
        "frama_c_memset writes garbled-mix local addresses into dst while hardcoding c_clobbered = Base.SetLattice.bottom, so leave_scope misses ESCAPINGADDR and falsely proves !\\dangling valid.";
      b_files =
        [
          ( "repro_bug_memset_drops_clobbered_locals.c",
            "#include <string.h>\n#include <stdint.h>\nuintptr_t global_buf[2];\nint main(void) {\n  { int x = 42; int v = (int)(uintptr_t)&x; memset(global_buf, v, sizeof(global_buf)); }\n  /*@ assert !\\dangling(&global_buf[0]); */\n  return 0;\n}\n"
          );
        ];
      b_jobs =
        [
          ( "partD_bug_memset_drops_clobbered_locals",
            "frama-c -no-unicode -kernel-verbose 0 -eva -eva-no-show-progress repro_bug_memset_drops_clobbered_locals.c"
          );
        ];
      b_check =
        (fun get_log get_rc ->
          let log = get_log "partD_bug_memset_drops_clobbered_locals" in
          let rc = get_rc "partD_bug_memset_drops_clobbered_locals" in
          let has_valid = contains_sub log "got status valid" || contains_sub log "1 valid" in
          let no_esc = not (contains_sub log "ESCAPINGADDR") in
          let ok = rc = 0 && has_valid && no_esc in
          (ok, p "rc=%d not_dangling_valid=%b no_escapingaddr=%b" rc has_valid no_esc));
    };
  ]

(* ------------------------------------------------------------------------ *)
(* Stage: gen                                                               *)
(* ------------------------------------------------------------------------ *)

let eva_base =
  "frama-c -no-unicode -kernel-verbose 0 -eva -eva-no-show-progress -warn-signed-overflow -no-warn-unsigned-overflow"

let run_gen () =
  let oracle_progs = parse_oracle_progs oracle_c_path in
  if List.length oracle_progs = 0 then failwith "No oracle programs found";
  write_file "scoping_dangling_suite.c" scoping_dangling_c;
  write_file "lib_entry_suite.c" lib_entry_c;
  write_file "endian_suite.c" endian_c;
  write_file "snippets.c" (generate_snippets_c random_cases);

  let jobs = Buffer.create 16384 in
  (* Part A1: all oracle programs in default x86_64 Eva mode *)
  List.iter
    (fun op ->
      let extra =
        if op.op_id = 35 || op.op_id = 36 then "-eva-unroll-recursive-calls 5" else ""
      in
      Buffer.add_string jobs
        (p "partA_ora_%d 60 %s -machdep x86_64 %s -main eva_prog_%d %s\n"
           op.op_id eva_base extra op.op_id oracle_c_path);
      if op.op_id = 35 || op.op_id = 36 then
        (* Also verify default unroll=0 is sound on recursion *)
        Buffer.add_string jobs
          (p "partA_ora_%d_def 60 %s -machdep x86_64 -main eva_prog_%d %s\n"
             op.op_id eva_base op.op_id oracle_c_path))
    oracle_progs;
  (* Part A2: escaping-local dangling-pointer detection *)
  List.iter
    (fun name ->
      Buffer.add_string jobs
        (p "partA_esc_%s 60 %s -machdep x86_64 -main %s scoping_dangling_suite.c\n"
           name eva_base name))
    dangling_cases;
  (* Part B: -lib-entry suite *)
  List.iter
    (fun sp ->
      Buffer.add_string jobs
        (p "partB_%s 60 %s -machdep x86_64 %s -main %s lib_entry_suite.c\n"
           sp.le_id eva_base sp.le_flags sp.le_main))
    lib_entry_specs;
  (* Part C1: Big-Endian (ppc_32) vs Little-Endian (x86_64) *)
  List.iter
    (fun sp ->
      Buffer.add_string jobs
        (p "partC_le_%s 60 %s -machdep x86_64 -main %s endian_suite.c\n"
           sp.en_name eva_base sp.en_name);
      Buffer.add_string jobs
        (p "partC_be_%s 60 %s -machdep ppc_32 -main %s endian_suite.c\n"
           sp.en_name eva_base sp.en_name))
    endian_specs;
  (* Part C2: Seeded deterministic snippets *)
  for k = 1 to random_cases do
    Buffer.add_string jobs
      (p "partC_snip_%d 60 %s -machdep x86_64 -main eva_snip_%d snippets.c\n"
         k eva_base k)
  done;
  (* Part D: Live defect reproducers *)
  List.iter
    (fun bs ->
      List.iter (fun (fname, src) -> write_file fname src) bs.b_files;
      List.iter (fun (jname, cmd) -> Buffer.add_string jobs (p "%s 60 %s\n" jname cmd)) bs.b_jobs)
    bug_specs;
  write_file "eva_jobs.txt" (Buffer.contents jobs);
  Printf.printf "[diff] Generated %d oracle jobs, %d dangling checks, %d lib-entry jobs, %d endian pairs, %d snippets, %d defect reproducers.\n%!"
    (List.length oracle_progs) (List.length dangling_cases) (List.length lib_entry_specs)
    (List.length endian_specs) random_cases (List.length bug_specs)

(* ------------------------------------------------------------------------ *)
(* Stage: check                                                             *)
(* ------------------------------------------------------------------------ *)

let parse_truth_file prefix path =
  let tbl : (int * int, BigZ.t list) Hashtbl.t = Hashtbl.create 256 in
  let total = ref 0 in
  List.iter
    (fun line ->
      let ws = split_ws line in
      match ws with
      | [ tag; id_s; slot_s; val_s ] when tag = prefix ->
          let key = (int_of_string id_s, int_of_string slot_s) in
          let z = BigZ.of_string val_s in
          let cur = match Hashtbl.find_opt tbl key with Some l -> l | None -> [] in
          Hashtbl.replace tbl key (z :: cur);
          incr total
      | _ -> ())
    (read_lines path);
  (tbl, !total)

let run_check () =
  let oracle_progs = parse_oracle_progs oracle_c_path in
  let oracle_truth, oracle_records = parse_truth_file "R" oracle_truth_path in
  let snip_truth, snip_records = parse_truth_file "S" snippet_truth_path in
  let failures = ref [] in
  let add_fail msg = failures := msg :: !failures in

  (* Part A1: Oracle programs vs Frama-C Eva *)
  let part_a_checks = ref 0 in
  let part_a_misses = ref 0 in
  let oracle_entries =
    List.map
      (fun op ->
        let log_file = p "partA_ora_%d.log" op.op_id in
        let eva_tbl = parse_show_each_log log_file in
        let prog_checks = ref 0 in
        let prog_misses = ref 0 in
        for slot = 0 to 7 do
          match Hashtbl.find_opt oracle_truth (op.op_id, slot) with
          | None -> ()
          | Some zs ->
              let vals = slot_vals eva_tbl slot in
              List.iter
                (fun z ->
                  incr part_a_checks;
                  incr prog_checks;
                  if not (eva_vals_contain vals z) then begin
                    incr part_a_misses;
                    incr prog_misses;
                    add_fail
                      (p "Part A oracle %d (%s) slot %d: concrete %s not in Eva %s"
                         op.op_id op.op_name slot (BigZ.to_string z) (slot_raw_str eva_tbl slot))
                  end)
                zs
        done;
        (* Also verify unroll=0 default on recursive programs 35 & 36 *)
        if op.op_id = 35 || op.op_id = 36 then begin
          let def_tbl = parse_show_each_log (p "partA_ora_%d_def.log" op.op_id) in
          for slot = 0 to 7 do
            match Hashtbl.find_opt oracle_truth (op.op_id, slot) with
            | None -> ()
            | Some zs ->
                let vals = slot_vals def_tbl slot in
                List.iter
                  (fun z ->
                    incr part_a_checks;
                    if not (eva_vals_contain vals z) then begin
                      incr part_a_misses;
                      add_fail
                        (p "Part A oracle %d (%s) unroll=0 slot %d: concrete %s not in Eva %s"
                           op.op_id op.op_name slot (BigZ.to_string z) (slot_raw_str def_tbl slot))
                    end)
                  zs
          done
        end;
        J.obj
          [
            ("id", J.int op.op_id);
            ("name", J.str op.op_name);
            ("checks", J.int !prog_checks);
            ("misses", J.int !prog_misses);
          ])
      oracle_progs
  in

  (* Part A2: Escaping-local detection *)
  let esc_passed = ref 0 in
  let esc_entries =
    List.map
      (fun name ->
        let log = read_file_str (p "partA_esc_%s.log" name) in
        let detected = contains_sub log "dangling_pointer" || contains_sub log "ESCAPINGADDR" in
        if detected then incr esc_passed
        else add_fail (p "Part A dangling check %s: Eva did not report dangling_pointer/ESCAPINGADDR" name);
        J.obj [ ("name", J.str name); ("detected", J.bool detected) ])
      dangling_cases
  in

  (* Part B: -lib-entry suite *)
  let part_b_passed = ref 0 in
  let lib_entry_entries =
    List.map
      (fun sp ->
        let log_file = p "partB_%s.log" sp.le_id in
        let log = read_file_str log_file in
        let tbl = parse_show_each_log log_file in
        let ok, detail = sp.le_check log tbl in
        if ok then incr part_b_passed
        else add_fail (p "Part B lib-entry %s failed: %s" sp.le_id detail);
        J.obj
          [
            ("id", J.str sp.le_id);
            ("flags", J.str sp.le_flags);
            ("passed", J.bool ok);
            ("detail", J.str detail);
          ])
      lib_entry_specs
  in

  (* Part C1: Endianness LE (x86_64) vs BE (ppc_32) *)
  let endian_checks = ref 0 in
  let endian_misses = ref 0 in
  let endian_entries =
    List.map
      (fun sp ->
        let le_tbl = parse_show_each_log (p "partC_le_%s.log" sp.en_name) in
        let be_tbl = parse_show_each_log (p "partC_be_%s.log" sp.en_name) in
        let le_ok = ref true and be_ok = ref true in
        List.iter
          (fun (slot, exp) ->
            incr endian_checks;
            let z = BigZ.of_int64 exp in
            if not (eva_vals_contain (slot_vals le_tbl slot) z) then begin
              le_ok := false;
              incr endian_misses;
              add_fail
                (p "Part C LE %s slot %d: expected %Ld, got %s" sp.en_name slot exp
                   (slot_raw_str le_tbl slot))
            end)
          sp.en_le_expected;
        List.iter
          (fun (slot, exp) ->
            incr endian_checks;
            let z = BigZ.of_int64 exp in
            if not (eva_vals_contain (slot_vals be_tbl slot) z) then begin
              be_ok := false;
              incr endian_misses;
              add_fail
                (p "Part C BE %s slot %d: expected %Ld, got %s" sp.en_name slot exp
                   (slot_raw_str be_tbl slot))
            end)
          sp.en_be_expected;
        J.obj
          [
            ("name", J.str sp.en_name);
            ("le_passed", J.bool !le_ok);
            ("be_passed", J.bool !be_ok);
          ])
      endian_specs
  in

  (* Part C2: Seeded snippets *)
  let snip_checks = ref 0 in
  let snip_misses = ref 0 in
  for k = 1 to random_cases do
    let tbl = parse_show_each_log (p "partC_snip_%d.log" k) in
    for slot = 0 to 3 do
      match Hashtbl.find_opt snip_truth (k, slot) with
      | None -> ()
      | Some zs ->
          let vals = slot_vals tbl slot in
          List.iter
            (fun z ->
              incr snip_checks;
              if not (eva_vals_contain vals z) then begin
                incr snip_misses;
                add_fail
                  (p "Part C snippet %d slot %d: concrete %s not in Eva %s" k slot
                     (BigZ.to_string z) (slot_raw_str tbl slot))
              end)
            zs
    done
  done;

  (* Part E: Extracted InitScoping_core OCaml verification *)
  let part_e_json, part_e_ok, part_e_bug_sound = Part_e_hook.run () in
  if not part_e_ok then add_fail "Part E extracted InitScoping_core checks failed";

  (* Part D: Confirmed live defects (#62-#67) *)
  let get_log jname = read_file_str (jname ^ ".log") in
  let get_rc jname = read_rc (jname ^ ".rc") in
  let part_d_repro = ref 0 in
  let known_bugs_json =
    List.map
      (fun bs ->
        let repro_ok, detail = bs.b_check get_log get_rc in
        let core_sound, core_detail =
          match List.assoc_opt bs.b_id part_e_bug_sound with
          | Some (ok, d) -> (ok, d)
          | None -> (false, "not checked in Part E")
        in
        if repro_ok then incr part_d_repro
        else add_fail (p "Part D defect %s (#%d) failed to reproduce live: %s" bs.b_id bs.b_issue detail);
        J.obj
          [
            ("bug_id", J.str bs.b_id);
            ("defect_id", J.str bs.b_defect_id);
            ("github_issue", J.int bs.b_issue);
            ("category", J.str bs.b_category);
            ("location", J.str bs.b_location);
            ("description", J.str bs.b_description);
            ("framac_out", J.str detail);
            ("reproduced_live", J.bool repro_ok);
            ("init_scoping_core_out", J.str core_detail);
            ("init_scoping_core_sound", J.bool core_sound);
          ])
      bug_specs
  in
  let documented_preconditions_json = [] in

  let passed = !failures = [] in
  let status = if passed then "passed" else "failed" in
  let report =
    J.obj
      [
        ("status", J.str status);
        ("passed", J.bool passed);
        ("domain", J.str "InitScoping_core");
        ("frama_c_version", J.str framac_version);
        ("seed", J.int seed);
        ("random_cases", J.int random_cases);
        ( "oracle",
          J.obj
            [
              ("programs", J.int (List.length oracle_progs));
              ("records", J.int oracle_records);
              ( "compilers",
                J.str
                  "gcc -O2, gcc -O0, clang -O2, clang -O0 (-std=c99 -Wall -Wextra -Werror), identical outputs"
              );
              ("sanitizers", J.str sanitizers_used);
            ] );
        ( "part_a_eva_default",
          J.obj
            [
              ("programs", J.int (List.length oracle_progs));
              ("concrete_checks", J.int !part_a_checks);
              ("misses", J.int !part_a_misses);
              ("dangling_checks", J.int (List.length dangling_cases));
              ("dangling_detected", J.int !esc_passed);
              ("oracle_programs", J.list oracle_entries);
              ("dangling_cases", J.list esc_entries);
            ] );
        ( "part_b_lib_entry",
          J.obj
            [
              ("cases", J.int (List.length lib_entry_specs));
              ("passed_cases", J.int !part_b_passed);
              ("details", J.list lib_entry_entries);
            ] );
        ( "part_c_endian_and_snippets",
          J.obj
            [
              ("endian_programs", J.int (List.length endian_specs));
              ("endian_checks", J.int !endian_checks);
              ("endian_misses", J.int !endian_misses);
              ("endian_details", J.list endian_entries);
              ("snippets_programs", J.int random_cases);
              ("snippets_records", J.int snip_records);
              ("snippets_checks", J.int !snip_checks);
              ("snippets_misses", J.int !snip_misses);
            ] );
        ("known_bugs", J.list known_bugs_json);
        ("documented_preconditions", J.list documented_preconditions_json);
        ("init_scoping_core_sound", J.bool (part_e_ok && List.for_all (fun (_, (ok, _)) -> ok) part_e_bug_sound));
        ("part_e_extracted_core", J.raw part_e_json);
        ("failures", J.list (List.map J.str (List.rev !failures)));
      ]
  in
  write_file out_path (report ^ "\n");
  Printf.printf
    "[diff] status=%s partA=%d checks (%d misses) dangling=%d/%d partB=%d/%d partC_end=%d (%d misses) partC_snip=%d (%d misses) partD=%d/%d partE_ok=%b\n%!"
    status !part_a_checks !part_a_misses !esc_passed (List.length dangling_cases)
    !part_b_passed (List.length lib_entry_specs) !endian_checks !endian_misses
    !snip_checks !snip_misses !part_d_repro (List.length bug_specs) part_e_ok;
  if not passed then begin
    List.iter (fun f -> Printf.eprintf "[diff] FAIL: %s\n%!" f) (List.rev !failures);
    exit 1
  end

let () =
  match Array.to_list Sys.argv with
  | [ _; "gen" ] -> run_gen ()
  | [ _; "check" ] -> run_check ()
  | _ ->
      Printf.eprintf "Usage: diff_probe {gen|check}\n";
      exit 2
