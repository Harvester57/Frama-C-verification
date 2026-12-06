(* Part E differential suite for BuiltinsMem_core (Phase 3):
   Exercises the Rocq-extracted verified OCaml module `Builtins_mem_core_rocq`:
     1. 100% API coverage of all 48 exported `api_*` operations (checked
        against `Builtins_mem_core_rocq.api_exported_ops`).
     2. All 8 regression witnesses (BMEM-01..BMEM-08, GitHub issues #49..#56),
        verifying that `Builtins_mem_core_rocq` is sound and crash-free where
        Frama-C 34.0~beta fails, plus big-endian memset soundness.
     3. Full C99 oracle trace replay (`C99_ORACLE_FILE` from
        `c99_builtins_mem_oracle.c`, 13,968 lines) directly through
        `api_builtin_{memset,memcpy,memmove,strlen,strnlen,strchr,memchr,
        memchr_off,wcslen,wcschr,wmemchr,wmemchr_off,malloc,calloc,realloc,
        free}` checking concrete containment of every single byte, length,
        pointer, and heap lifecycle step.
     4. Randomized differential cross-checks across memory, string, wide-char,
        and dynamic allocation operations (exact & imprecise, LE & BE, all 4
        allocation modes) against independent concrete semantics.

   Contract required by diff_probe.ml / run_diff.sh:
     val run : unit -> string * bool   (* JSON object string, passed *)
*)

module R = Builtins_mem_core_rocq
module K = Frama_c_kernel

let z = Z.of_int
let zi = Z.to_int

(* ------------------------------------------------------------------------ *)
(* Minimal JSON builder                                                     *)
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

  let str s = Printf.sprintf "\"%s\"" (escape s)
  let bool b = if b then "true" else "false"
  let int i = string_of_int i
  let float f = Printf.sprintf "%.3f" f
  let list items = "[" ^ String.concat "," items ^ "]"

  let obj fields =
    "{" ^ String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%s:%s" (str k) v) fields) ^ "}"
end

(* ------------------------------------------------------------------------ *)
(* PRNG                                                                     *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 400

let rng_state = ref (Int64.logxor (Int64.of_int (seed + 1337)) 0x9e3779b97f4a7c15L)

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

let rng_bool () = rng_int 2 = 0

(* ------------------------------------------------------------------------ *)
(* API coverage tracking & failure recording                                *)
(* ------------------------------------------------------------------------ *)

let expected_api_ops =
  [ "api_reduce_to_valid_loc"; "api_char_location"; "api_compute_memcpy";
    "api_builtin_memcpy"; "api_builtin_memmove"; "api_memset_byte_val";
    "api_compute_memset"; "api_builtin_memset"; "api_builtin_is_base_aligned";
    "api_builtin_offset"; "api_builtin_interval_split"; "api_builtin_ungarble";
    "api_read_exact_char"; "api_check_limit"; "api_return_length";
    "api_return_pointer"; "api_return_top"; "api_reduce_by_validity";
    "api_do_search"; "api_builtin_strlen"; "api_builtin_strnlen";
    "api_builtin_memchr"; "api_builtin_memchr_off"; "api_builtin_rawmemchr";
    "api_builtin_strchr"; "api_builtin_wcslen"; "api_builtin_wcschr";
    "api_builtin_wmemchr"; "api_builtin_wmemchr_off"; "api_heap_model_env";
    "api_extract_size"; "api_zero_to_max_bytes"; "api_alloc_size_ok";
    "api_make_escaping_model"; "api_freeable"; "api_resolve_bases_to_free";
    "api_free_bases"; "api_builtin_malloc"; "api_builtin_vla_alloc";
    "api_builtin_alloca"; "api_builtin_calloc"; "api_builtin_free";
    "api_builtin_vla_free"; "api_builtin_free_automatic_bases";
    "api_builtin_realloc"; "api_builtin_reallocarray";
    "api_check_if_base_is_leaked"; "api_builtin_check_leak" ]

let ops_seen : (string, int) Hashtbl.t = Hashtbl.create 64
let mark_op name =
  Hashtbl.replace ops_seen name (1 + Option.value ~default:0 (Hashtbl.find_opt ops_seen name))

let total_checks = ref 0
let total_failures = ref 0
let total_crashes = ref 0
let failure_samples = ref []

let record_check ok tag detail =
  incr total_checks;
  if not ok then begin
    incr total_failures;
    if List.length !failure_samples < 30 then
      failure_samples := J.obj [ ("tag", J.str tag); ("detail", J.str detail) ] :: !failure_samples
  end

let record_crash tag exn =
  incr total_checks;
  incr total_crashes;
  incr total_failures;
  if List.length !failure_samples < 30 then
    failure_samples :=
      J.obj [ ("tag", J.str tag); ("detail", J.str ("CRASH: " ^ Printexc.to_string exn)) ]
      :: !failure_samples

(* ------------------------------------------------------------------------ *)
(* Value / interval / model containment helpers                             *)
(* ------------------------------------------------------------------------ *)

let max_bit_64 = Z.shift_left Z.one 64
let size_max_64 = Z.pred (Z.shift_left Z.one 64)

let iv_sing n = R.ival_in_singleton n
let iv_range lo hi = R.ii_mk_range (Some lo) (Some hi) Z.zero Z.one
let iv_range_mod lo hi rem modu = R.ii_mk_range (Some lo) (Some hi) rem modu

let ab_int n = R.ab_inject_ival (iv_sing n)
let ab_range lo hi = R.ab_inject_ival (iv_range lo hi)
let ab_ptr b off = R.ABMap [ (b, iv_sing off) ]
let ab_ptr_iv b iv = R.ABMap [ (b, iv) ]

let vou_byte n =
  let b = Z.erem n (z 256) in
  let b = if Z.lt b Z.zero then Z.add b (z 256) else b in
  if Z.equal b Z.zero then R.vou_zero
  else { R.vou_flags = { R.v_init = true; R.v_esc = false };
         R.vou_val = R.VInt (Some b, Some b, Z.zero, Z.one) }

let vou_int_z n =
  if Z.equal n Z.zero then R.vou_zero
  else { R.vou_flags = { R.v_init = true; R.v_esc = false };
         R.vou_val = R.VInt (Some n, Some n, Z.zero, Z.one) }

let ival_contains (iv : R.ival_in) (x : Z.t) : bool =
  match iv with
  | R.IBot -> false
  | R.IRange (lo, hi, rem, modu) ->
    let lo_ok = match lo with None -> true | Some l -> Z.leq l x in
    let hi_ok = match hi with None -> true | Some h -> Z.leq x h in
    let mod_ok =
      if Z.leq modu Z.one then true
      else Z.equal (Z.erem x modu) (Z.erem rem modu)
    in
    lo_ok && hi_ok && mod_ok

let ab_contains_ptr (ab : R.addr_bytes) (b : Z.t) (off : Z.t) : bool =
  match ab with
  | R.ABTop (R.BSTop, _) -> true
  | R.ABTop (R.BSFin bs, _) -> List.exists (Z.equal b) bs
  | R.ABMap l ->
    (match R.am_find b l with
     | None -> false
     | Some iv -> ival_contains iv off)

let ab_contains_int (ab : R.addr_bytes) (x : Z.t) : bool =
  ab_contains_ptr ab R.base_null x

let ab_contains_null (ab : R.addr_bytes) : bool =
  ab_contains_ptr ab R.base_null Z.zero

let scalar_contains_z (vs : R.v_scalar) (x : Z.t) : bool =
  match vs with
  | R.VBot -> false
  | R.VZero -> Z.equal x Z.zero
  | R.VTop -> true
  | R.VInt (lo, hi, rem, modu) ->
    ival_contains (R.IRange (lo, hi, rem, modu)) x

let vou_contains_byte (v : R.v_or_uninit) (expected : int option) : bool =
  match expected with
  | None -> not v.R.vou_flags.R.v_init
  | Some b ->
    let bu = z (b land 255) in
    let bs = if b >= 128 then z (b - 256) else bu in
    scalar_contains_z v.R.vou_val bu || scalar_contains_z v.R.vou_val bs

let loc_byte b byte_off =
  { R.loc_addr = R.ABMap [ (b, iv_sing (Z.mul (z 8) byte_off)) ];
    R.loc_size = R.SValue (z 8) }

let loc_bits b bit_off nbits =
  { R.loc_addr = R.ABMap [ (b, iv_sing bit_off) ];
    R.loc_size = R.SValue nbits }

let default_bi : R.base_info =
  { R.bi_kind = R.BKNull; R.bi_validity = R.VInvalid; R.bi_read_only = false }

let mk_static_bi kind nbytes =
  let valid =
    if nbytes <= 0 then R.VEmpty
    else R.VKnown (Z.zero, z (8 * nbytes - 1))
  in
  { R.bi_kind = kind; R.bi_validity = valid; R.bi_read_only = false }

let mk_empty_heap_env ?(max_byte_size = size_max_64) ?(alloc_returns_null = false)
    ?(base_env = fun _ -> default_bi) ?(alignof = fun _ -> z 8) () : R.heap_env =
  { R.he_base = base_env;
    R.he_dyn = [];
    R.he_next_base = z 100;
    R.he_weakest_malloc = None;
    R.he_weakest_vla = None;
    R.he_weakest_alloca = None;
    R.he_max_byte_size = max_byte_size;
    R.he_mlevel = z 1;
    R.he_alloc_returns_null = alloc_returns_null;
    R.he_alignof = alignof }

let read_byte_in_model env le st b byte_off =
  R.m_find_indeterminate env le false st (loc_byte b byte_off)

let write_byte_in_model env le st b byte_off byte_val =
  R.m_add_binding env le true st (loc_byte b byte_off) (vou_byte (z byte_val))

let write_u32_in_model env le st b byte_off v =
  R.m_add_binding env le true st (loc_bits b (Z.mul (z 8) byte_off) (z 32)) (vou_int_z v)

(* ------------------------------------------------------------------------ *)
(* Section 1: All 8 regression witnesses (BMEM-01..BMEM-08, #49..#56)       *)
(* ------------------------------------------------------------------------ *)

type reg_result = { id : string; issue : int; fixed : bool; detail : string }

let run_regression_witnesses () : reg_result list =
  let results = ref [] in
  let push id issue ok detail =
    record_check ok ("reg:" ^ id) detail;
    results := { id; issue; fixed = ok; detail } :: !results
  in

  (* BMEM-01 (#49): memset_imprecise extra OOB tail must NOT collapse state to MBottom *)
  (try
     let b = z 1 in
     let env id = if Z.equal id b then mk_static_bi R.BKLocal 2 else default_bi in
     let st0 = R.m_add_base b (R.om_create_isotropic (z 16) R.vou_uninitialized) (R.MMap []) in
     let st0 = write_byte_in_model env true st0 b Z.zero 1 in
     let st0 = write_byte_in_model env true st0 b Z.one 2 in
     mark_op "api_builtin_memset";
     let r1 = R.api_builtin_memset env true max_bit_64 st0 (ab_ptr b Z.zero) (ab_int Z.zero) (ab_range (z 2) (z 4)) in
     let ok1 =
       r1.R.mbr_state <> R.MBottom
       && vou_contains_byte (read_byte_in_model env true r1.R.mbr_state b Z.zero) (Some 0)
       && vou_contains_byte (read_byte_in_model env true r1.R.mbr_state b Z.one) (Some 0)
     in
     (* Also one-past-end b+2 with n in [0..4] *)
     let r2 = R.api_builtin_memset env true max_bit_64 st0 (ab_ptr b (z 2)) (ab_int Z.zero) (ab_range Z.zero (z 4)) in
     let ok2 =
       r2.R.mbr_state <> R.MBottom
       && vou_contains_byte (read_byte_in_model env true r2.R.mbr_state b Z.zero) (Some 1)
     in
     (* Also big-endian & little-endian byte truncation check *)
     let b4 = z 2 in
     let env4 id = if Z.equal id b4 then mk_static_bi R.BKLocal 4 else default_bi in
     let st4 = R.m_add_base b4 (R.om_create_isotropic (z 32) R.vou_zero) (R.MMap []) in
     let rbe = R.api_builtin_memset env4 false max_bit_64 st4 (ab_ptr b4 Z.zero) (ab_int (z 0x12345642)) (ab_int (z 4)) in
     let rle = R.api_builtin_memset env4 true max_bit_64 st4 (ab_ptr b4 Z.zero) (ab_int (z 0x12345642)) (ab_int (z 4)) in
     let ok_be =
       rbe.R.mbr_state <> R.MBottom
       && vou_contains_byte (read_byte_in_model env4 false rbe.R.mbr_state b4 Z.zero) (Some 0x42)
       && vou_contains_byte (read_byte_in_model env4 true rle.R.mbr_state b4 Z.zero) (Some 0x42)
     in
     push "BMEM-01" 49 (ok1 && ok2 && ok_be)
       (Printf.sprintf "b[2] n=[2..4] reachable=%b; b+2 n=[0..4] reachable=%b; BE/LE 0x42=%b" ok1 ok2 ok_be)
   with e -> record_crash "reg:BMEM-01" e; push "BMEM-01" 49 false (Printexc.to_string e));

  (* BMEM-02 (#50): is_base_aligned with alignment=0 and interval [0..4] must NOT crash *)
  (try
     let b = z 1 in
     let alignof id = if Z.equal id b then z 4 else z 1 in
     mark_op "api_builtin_is_base_aligned";
     let r0 = R.api_builtin_is_base_aligned alignof (ab_ptr b Z.zero) (ab_int Z.zero) in
     let ritv = R.api_builtin_is_base_aligned alignof (ab_ptr b Z.zero) (ab_range Z.zero (z 4)) in
     let r4 = R.api_builtin_is_base_aligned alignof (ab_ptr b Z.zero) (ab_int (z 4)) in
     let rneg = R.api_builtin_is_base_aligned alignof (ab_ptr b Z.zero) (ab_int (z (-4))) in
     let ok =
       ab_contains_int r0 Z.zero
       && ab_contains_int ritv Z.zero
       && ab_contains_int r4 Z.one
       && ab_contains_int rneg Z.zero
     in
     push "BMEM-02" 50 ok
       (Printf.sprintf "align=0 no-crash ok; align=[0..4],4,-4 ok=%b" ok)
   with e -> record_crash "reg:BMEM-02" e; push "BMEM-02" 50 false (Printexc.to_string e));

  (* BMEM-03 (#51): read_exact_char / strlen / strnlen / strchr / memchr on periodic 0x01020300 *)
  (try
     let b = z 1 in
     let env id = if Z.equal id b then mk_static_bi R.BKLocal 20 else default_bi in
     let pat_vou = vou_int_z (z 0x01020300) in
     let om = R.om_create (z 160) pat_vou (z 32) in
     let st = R.m_add_base b om (R.MMap []) in
     mark_op "api_read_exact_char";
     let off_iv, len_iv =
       R.api_read_exact_char (iv_range_mod (z 64) (z 128) Z.zero (z 32)) (iv_range (z 64) (z 88))
     in
     let ok_rec = ival_contains off_iv (z 96) && ival_contains len_iv (z 24) in
     mark_op "api_builtin_strlen";
     let sl = R.api_builtin_strlen env true true st (ab_ptr_iv b (iv_range (z 8) (z 11))) in
     mark_op "api_builtin_strnlen";
     let snl = R.api_builtin_strnlen env true true st (ab_ptr_iv b (iv_range (z 8) (z 11))) (ab_int (z 10)) in
     mark_op "api_builtin_strchr";
     let sc = R.api_builtin_strchr env true true st (ab_ptr_iv b (iv_range Z.zero (z 10))) (ab_int Z.zero) in
     mark_op "api_builtin_memchr";
     let mc = R.api_builtin_memchr env true true st (ab_ptr_iv b (iv_range (z 8) (z 11))) (ab_int Z.zero) (ab_int (z 10)) in
     let ok =
       ok_rec
       && ab_contains_int sl.R.sbr_val (z 3) && ab_contains_int sl.R.sbr_val Z.zero
       && ab_contains_int snl.R.sbr_val (z 3)
       && ab_contains_ptr sc.R.sbr_val b (z 12)
       && ab_contains_ptr mc.R.sbr_val b (z 12)
     in
     push "BMEM-03" 51 ok
       (Printf.sprintf "read_exact_char(96,24)=%b strlen(3)=%b strnlen(3)=%b strchr(a+12)=%b memchr(a+12)=%b"
          ok_rec (ab_contains_int sl.R.sbr_val (z 3)) (ab_contains_int snl.R.sbr_val (z 3))
          (ab_contains_ptr sc.R.sbr_val b (z 12)) (ab_contains_ptr mc.R.sbr_val b (z 12)))
   with e -> record_crash "reg:BMEM-03" e; push "BMEM-03" 51 false (Printexc.to_string e));

  (* BMEM-04 (#52): return_pointer must preserve non-zero Base.null absolute addresses when joining NULL *)
  (try
     let abs_env id =
       if Z.equal id R.base_null then
         { R.bi_kind = R.BKNull; R.bi_validity = R.VKnown (z 2048, z 6143); R.bi_read_only = false }
       else default_bi
     in
     let st = R.m_add_base R.base_null (R.om_create_isotropic (z 6144) R.vou_zero) (R.MMap []) in
     let vou_ab = { R.vou_flags = { R.v_init = true; R.v_esc = false };
                    R.vou_val = R.VInt (Some (z 97), Some (z 98), Z.zero, Z.one) } in
     let st = R.m_add_binding abs_env true true st (loc_byte R.base_null (z 256)) vou_ab in
     let st = R.m_add_binding abs_env true true st (loc_byte R.base_null (z 257)) R.vou_zero in
     mark_op "api_return_pointer";
     let sr = { R.sr_null = true; R.sr_offset = iv_sing (z 2048); R.sr_length = iv_sing Z.zero; R.sr_alarm = false } in
     let rp = R.api_return_pointer false [ (R.base_null, sr) ] in
     let sc = R.api_builtin_strchr abs_env true true st (ab_ptr R.base_null (z 256)) (ab_int (z 97)) in
     let mc = R.api_builtin_memchr abs_env true true st (ab_ptr R.base_null (z 256)) (ab_int (z 97)) (ab_int (z 2)) in
     (* Also wcschr / wmemchr on absolute valid range *)
     let stw = R.m_add_base R.base_null (R.om_create_isotropic (z 6144) R.vou_zero) (R.MMap []) in
     let stw = R.m_add_binding abs_env true true stw (loc_bits R.base_null (z 2048) (z 32)) vou_ab in
     let stw = R.m_add_binding abs_env true true stw (loc_bits R.base_null (z 2080) (z 32)) R.vou_zero in
     mark_op "api_builtin_wcschr";
     let wc = R.api_builtin_wcschr abs_env true (z 32) true stw (ab_ptr R.base_null (z 256)) (ab_int (z 97)) in
     mark_op "api_builtin_wmemchr";
     let wm = R.api_builtin_wmemchr abs_env true (z 32) true stw (ab_ptr R.base_null (z 256)) (ab_int (z 97)) (ab_int (z 2)) in
     let ok =
       ab_contains_null rp && ab_contains_ptr rp R.base_null (z 256)
       && ab_contains_null sc.R.sbr_val && ab_contains_ptr sc.R.sbr_val R.base_null (z 256)
       && ab_contains_null mc.R.sbr_val && ab_contains_ptr mc.R.sbr_val R.base_null (z 256)
       && ab_contains_null wc.R.sbr_val && ab_contains_ptr wc.R.sbr_val R.base_null (z 256)
       && ab_contains_null wm.R.sbr_val && ab_contains_ptr wm.R.sbr_val R.base_null (z 256)
     in
     push "BMEM-04" 52 ok
       (Printf.sprintf "rp/strchr/memchr/wcschr/wmemchr all preserve 0x100 alongside NULL: %b" ok)
   with e -> record_crash "reg:BMEM-04" e; push "BMEM-04" 52 false (Printexc.to_string e));

  (* BMEM-05 (#53): return_top / strchr / wcschr on ABTop(BSTop, 0) must NOT crash *)
  (try
     let top_ptr = R.ABTop (R.BSTop, Z.zero) in
     let env _ = default_bi in
     mark_op "api_return_top";
     let rt_ptr = R.api_return_top false top_ptr in
     let rt_len = R.api_return_top true top_ptr in
     let sc = R.api_builtin_strchr env true true (R.MMap []) top_ptr (ab_int (z 97)) in
     let wc = R.api_builtin_wcschr env true (z 32) true (R.MMap []) top_ptr (ab_int (z 97)) in
     let ok =
       ab_contains_null rt_ptr && ab_contains_ptr rt_ptr (z 42) (z 7)
       && ab_contains_int rt_len (z 123)
       && sc.R.sbr_alarm && ab_contains_null sc.R.sbr_val
       && wc.R.sbr_alarm && ab_contains_null wc.R.sbr_val
     in
     push "BMEM-05" 53 ok "return_top/strchr/wcschr total on ABTop(BSTop,0), zero crash"
   with e -> record_crash "reg:BMEM-05" e; push "BMEM-05" 53 false (Printexc.to_string e));

  (* BMEM-06 (#54): vla_free on weak VLA base must NOT strongly remove live outer VLA *)
  (try
     let st0 = { R.as_heap = mk_empty_heap_env (); R.as_model = R.MMap [] } in
     mark_op "api_builtin_vla_alloc";
     let r1 = R.api_builtin_vla_alloc R.AM_Imprecise (z 1) (ab_range (z 8) (z 16)) st0 in
     let o1 = List.hd r1.R.abr_outcomes in
     let p_vla = Option.get o1.R.ao_ret in
     let b_w = match p_vla with R.ABMap ((b, _) :: _) -> b | _ -> failwith "expected weak VLA base" in
     let env1 = R.api_heap_model_env o1.R.ao_state.R.as_heap in
     let m1 = write_byte_in_model env1 true o1.R.ao_state.R.as_model b_w Z.zero 42 in
     let st1 = { o1.R.ao_state with R.as_model = m1 } in
     (* Inner helper allocates second VLA sharing weak base, writes 99, then frees its VLA *)
     let r2 = R.api_builtin_vla_alloc R.AM_Imprecise (z 2) (ab_range (z 8) (z 16)) st1 in
     let o2 = List.hd r2.R.abr_outcomes in
     let env2 = R.api_heap_model_env o2.R.ao_state.R.as_heap in
     let m2 = write_byte_in_model env2 true o2.R.ao_state.R.as_model b_w Z.zero 99 in
     let st2 = { o2.R.ao_state with R.as_model = m2 } in
     mark_op "api_builtin_vla_free";
     let rf = R.api_builtin_vla_free p_vla st2 in
     let ofr = List.hd rf.R.abr_outcomes in
     let envf = R.api_heap_model_env ofr.R.ao_state.R.as_heap in
     let v_after = read_byte_in_model envf true ofr.R.ao_state.R.as_model b_w Z.zero in
     let still_present = match R.m_find_base b_w ofr.R.ao_state.R.as_model with R.BLValue _ -> true | _ -> false in
     let ok = still_present && vou_contains_byte v_after (Some 42) in
     push "BMEM-06" 54 ok
       (Printf.sprintf "weak VLA base still_present=%b outer byte 42 preserved=%b"
          still_present (vou_contains_byte v_after (Some 42)))
   with e -> record_crash "reg:BMEM-06" e; push "BMEM-06" 54 false (Printexc.to_string e));

  (* BMEM-07 (#55): realloc in AM_Imprecise mode must copy data from fresh/by_stack old base *)
  (try
     let st0 = { R.as_heap = mk_empty_heap_env (); R.as_model = R.MMap [] } in
     mark_op "api_builtin_malloc";
     let rm = R.api_builtin_malloc R.AM_Fresh (z 1) (ab_int (z 4)) st0 in
     let om = List.hd rm.R.abr_outcomes in
     let p = Option.get om.R.ao_ret in
     let bp = match p with R.ABMap ((b, _) :: _) -> b | _ -> failwith "expected fresh base" in
     let envm = R.api_heap_model_env om.R.ao_state.R.as_heap in
     let mm = write_byte_in_model envm true om.R.ao_state.R.as_model bp Z.zero 42 in
     let stm = { om.R.ao_state with R.as_model = mm } in
     mark_op "api_builtin_realloc";
     let rr = R.api_builtin_realloc true R.AM_Imprecise (z 2) p (ab_int (z 8)) stm in
     let orr = List.hd rr.R.abr_outcomes in
     let q = Option.get orr.R.ao_ret in
     let bq = match q with R.ABMap ((b, _) :: _) -> b | _ -> failwith "expected realloc weak base" in
     let envr = R.api_heap_model_env orr.R.ao_state.R.as_heap in
     let vq = read_byte_in_model envr true orr.R.ao_state.R.as_model bq Z.zero in
     let ok = orr.R.ao_state.R.as_model <> R.MBottom && vou_contains_byte vq (Some 42) in
     push "BMEM-07" 55 ok
       (Printf.sprintf "imprecise realloc reachable=%b byte 42 preserved=%b"
          (orr.R.ao_state.R.as_model <> R.MBottom) (vou_contains_byte vq (Some 42)))
   with e -> record_crash "reg:BMEM-07" e; push "BMEM-07" 55 false (Printexc.to_string e));

  (* BMEM-08 (#56): alloc_size_ok / calloc / reallocarray reject SIZE_MAX + 1 *)
  (try
     let half_plus_one = Z.shift_left Z.one 63 in
     let smax_plus_one = Z.succ size_max_64 in
     mark_op "api_alloc_size_ok";
     let ok_max = R.api_alloc_size_ok size_max_64 (ab_int size_max_64) = R.FT_True in
     let ok_ovf = R.api_alloc_size_ok size_max_64 (ab_int smax_plus_one) = R.FT_False in
     let st0 = { R.as_heap = mk_empty_heap_env ~alloc_returns_null:false (); R.as_model = R.MMap [] } in
     mark_op "api_builtin_calloc";
     let rc = R.api_builtin_calloc R.AM_Fresh (z 1) (ab_int half_plus_one) (ab_int (z 2)) st0 in
     let ok_calloc =
       rc.R.abr_alarm
       && rc.R.abr_outcomes <> []
       && List.for_all (fun o -> match o.R.ao_ret with Some r -> ab_contains_null r && not (ab_contains_ptr r (z 100) Z.zero) | None -> false)
            rc.R.abr_outcomes
     in
     (* reallocarray overflow must return NULL and keep old block alive! *)
     let rm = R.api_builtin_malloc R.AM_Fresh (z 2) (ab_int (z 8)) st0 in
     let om = List.hd rm.R.abr_outcomes in
     let p = Option.get om.R.ao_ret in
     let bp = match p with R.ABMap ((b, _) :: _) -> b | _ -> failwith "expected base" in
     mark_op "api_builtin_reallocarray";
     let rra = R.api_builtin_reallocarray true R.AM_Fresh (z 3) p (ab_int half_plus_one) (ab_int (z 2)) om.R.ao_state in
     let ok_ra =
       rra.R.abr_alarm
       && rra.R.abr_outcomes <> []
       && List.for_all (fun o ->
            (match o.R.ao_ret with Some r -> ab_contains_null r | None -> false)
            && (match R.m_find_base bp o.R.ao_state.R.as_model with R.BLValue _ -> true | _ -> false))
            rra.R.abr_outcomes
     in
     let ok = ok_max && ok_ovf && ok_calloc && ok_ra in
     push "BMEM-08" 56 ok
       (Printf.sprintf "alloc_size_ok(SIZE_MAX)=True:%b (SIZE_MAX+1)=False:%b calloc_ovf=%b reallocarray_ovf=%b"
          ok_max ok_ovf ok_calloc ok_ra)
   with e -> record_crash "reg:BMEM-08" e; push "BMEM-08" 56 false (Printexc.to_string e));

  List.rev !results

(* ------------------------------------------------------------------------ *)
(* Section 2: Exercise all remaining api_* operations for 48/48 coverage    *)
(* ------------------------------------------------------------------------ *)

let run_api_coverage_suite () =
  let b1 = z 1 and b2 = z 2 in
  let env id =
    if Z.equal id b1 then mk_static_bi R.BKLocal 16
    else if Z.equal id b2 then mk_static_bi R.BKGlobal 16
    else default_bi
  in
  let st = R.MMap [] in
  let st = R.m_add_base b1 (R.om_create_isotropic (z 128) R.vou_zero) st in
  let st = R.m_add_base b2 (R.om_create_isotropic (z 128) R.vou_zero) st in
  let st = write_byte_in_model env true st b1 Z.zero 0x41 in
  let st = write_byte_in_model env true st b1 Z.one 0x42 in
  let st = write_byte_in_model env true st b1 (z 2) 0x00 in

  (* Memory ops *)
  mark_op "api_reduce_to_valid_loc";
  let rv = R.api_reduce_to_valid_loc env (R.ABMap [ (b1, iv_sing Z.zero); (R.base_null, iv_sing Z.zero) ]) (iv_sing (z 8)) R.AKRead in
  record_check (ab_contains_ptr rv b1 Z.zero && not (ab_contains_null rv)) "cov:reduce_to_valid_loc" "keeps valid b1, drops NULL";

  mark_op "api_char_location";
  let cl = R.api_char_location (R.ABMap [ (b1, iv_sing Z.zero) ]) (z 8) (z 24) in
  record_check (cl.R.loc_size = R.SValue (z 8)) "cov:char_location" "char size 8";

  mark_op "api_compute_memcpy";
  let ((st_cm, _sure), _over) =
    R.api_compute_memcpy env true max_bit_64 (R.ABMap [ (b1, iv_sing Z.zero) ]) (R.ABMap [ (b2, iv_sing Z.zero) ]) (iv_sing (z 24)) st
  in
  record_check (vou_contains_byte (read_byte_in_model env true st_cm b2 Z.zero) (Some 0x41)) "cov:compute_memcpy" "b2[0]=0x41";

  mark_op "api_builtin_memcpy";
  let r_mc = R.api_builtin_memcpy env true max_bit_64 st (ab_ptr b2 Z.zero) (ab_ptr b1 Z.zero) (ab_int (z 3)) in
  record_check (vou_contains_byte (read_byte_in_model env true r_mc.R.mbr_state b2 Z.one) (Some 0x42)) "cov:builtin_memcpy" "b2[1]=0x42";

  mark_op "api_builtin_memmove";
  let r_mm = R.api_builtin_memmove env true max_bit_64 st (ab_ptr b1 Z.one) (ab_ptr b1 Z.zero) (ab_int (z 2)) in
  record_check
    (vou_contains_byte (read_byte_in_model env true r_mm.R.mbr_state b1 Z.one) (Some 0x41)
     && vou_contains_byte (read_byte_in_model env true r_mm.R.mbr_state b1 (z 2)) (Some 0x42))
    "cov:builtin_memmove" "overlap shift";

  mark_op "api_memset_byte_val";
  let mv = R.api_memset_byte_val (ab_int (z (-1))) in
  record_check (vou_contains_byte mv (Some 0xff)) "cov:memset_byte_val" "-1 -> 0xff";

  mark_op "api_compute_memset";
  let ((st_ms, _s2), _o2) =
    R.api_compute_memset env true max_bit_64 (R.ABMap [ (b2, iv_sing Z.zero) ]) (vou_byte (z 0x55)) (iv_sing (z 32)) st
  in
  record_check (vou_contains_byte (read_byte_in_model env true st_ms b2 (z 3)) (Some 0x55)) "cov:compute_memset" "b2[3]=0x55";

  mark_op "api_builtin_offset";
  let off_res = R.api_builtin_offset (ab_ptr b1 (z 7)) in
  record_check (ab_contains_int off_res (z 7)) "cov:builtin_offset" "offset=7";

  mark_op "api_builtin_interval_split";
  let sp = R.api_builtin_interval_split (ab_int (z 2)) (ab_int (z 5)) (z 10) in
  record_check (match sp with Some l -> List.length l = 4 | None -> false) "cov:interval_split" "split [2..5] -> 4";

  mark_op "api_builtin_ungarble";
  let ug1 = R.api_builtin_ungarble (R.ABTop (R.BSFin [ b1 ], Z.zero)) in
  let ug2 = R.api_builtin_ungarble (ab_int (z 9)) in
  record_check (ab_contains_int ug1 (z 42) && ab_contains_int ug2 (z 9)) "cov:ungarble" "ungarble top and precise";

  (* String ops *)
  let sk = { R.sk_search = iv_sing (z 0x42); R.sk_stop_at_0 = false; R.sk_char_bits = z 8; R.sk_signed = true;
             R.sk_limit = Some (iv_sing (z 16)) } in
  let empty_sr = { R.sr_null = false; R.sr_offset = R.IBot; R.sr_length = R.IBot; R.sr_alarm = false } in
  mark_op "api_check_limit";
  let sr_lim = R.api_check_limit sk (iv_sing (z 8)) (iv_sing Z.zero) empty_sr in
  record_check (sr_lim.R.sr_null && ival_contains sr_lim.R.sr_length (z 16)) "cov:check_limit" "limit 16 reached";

  mark_op "api_return_length";
  let rl = R.api_return_length sk false [ (b1, sr_lim) ] in
  record_check (ab_contains_int rl (z 2)) "cov:return_length" "16 bits -> 2 chars";

  mark_op "api_reduce_by_validity";
  let rbv_addr, rbv_ok = R.api_reduce_by_validity env (z 8) (ab_ptr b1 Z.zero) in
  record_check (rbv_ok && ab_contains_ptr rbv_addr b1 Z.zero) "cov:reduce_by_validity" "valid b1+0";

  mark_op "api_do_search";
  let ds = R.api_do_search env true (iv_sing Z.zero) false (z 8) true true st (ab_ptr b1 Z.zero) None None in
  record_check (ab_contains_int ds.R.sbr_val (z 2)) "cov:do_search" "strlen=2";

  mark_op "api_builtin_memchr_off";
  let mco = R.api_builtin_memchr_off env true true st (ab_ptr b1 Z.zero) (ab_int (z 0x42)) (ab_int (z 4)) in
  record_check (ab_contains_int mco.R.sbr_val Z.one) "cov:memchr_off" "found at off 1";

  mark_op "api_builtin_rawmemchr";
  let rmc = R.api_builtin_rawmemchr env true true st (ab_ptr b1 Z.zero) (ab_int (z 0x42)) in
  record_check (ab_contains_ptr rmc.R.sbr_val b1 Z.one) "cov:rawmemchr" "found at b1+1";

  (* Wide string ops *)
  let stw = R.m_add_base b1 (R.om_create_isotropic (z 128) R.vou_zero) (R.MMap []) in
  let stw = write_u32_in_model env true stw b1 Z.zero (z 65) in
  let stw = write_u32_in_model env true stw b1 (z 4) (z 66) in
  let stw = write_u32_in_model env true stw b1 (z 8) Z.zero in
  mark_op "api_builtin_wcslen";
  let wl = R.api_builtin_wcslen env true (z 32) true stw (ab_ptr b1 Z.zero) in
  record_check (ab_contains_int wl.R.sbr_val (z 2)) "cov:wcslen" "wcslen=2";

  mark_op "api_builtin_wmemchr_off";
  let wmo = R.api_builtin_wmemchr_off env true (z 32) true stw (ab_ptr b1 Z.zero) (ab_int (z 66)) (ab_int (z 3)) in
  record_check (ab_contains_int wmo.R.sbr_val Z.one) "cov:wmemchr_off" "found at wchar 1";

  (* Heap / Malloc ops *)
  let he = mk_empty_heap_env () in
  mark_op "api_heap_model_env";
  let he_env = R.api_heap_model_env he in
  record_check ((he_env R.base_null).R.bi_kind = R.BKNull) "cov:heap_model_env" "null kind";
  mark_op "api_extract_size";
  let smin, smax = R.api_extract_size size_max_64 (ab_range (z 4) (z 16)) in
  record_check (Z.equal smin (z 4) && Z.equal smax (z 16)) "cov:extract_size" "[4..16]";

  mark_op "api_zero_to_max_bytes";
  let zmb = R.api_zero_to_max_bytes size_max_64 in
  record_check (ival_contains zmb size_max_64 && not (ival_contains zmb (Z.succ size_max_64))) "cov:zero_to_max_bytes" "inclusive SIZE_MAX";

  mark_op "api_make_escaping_model";
  let me = R.api_make_escaping_model st in
  record_check (me <> R.MBottom) "cov:make_escaping_model" "non-bottom";

  let ast0 = { R.as_heap = he; R.as_model = R.MMap [] } in
  let r_mal = R.api_builtin_malloc R.AM_Fresh (z 1) (ab_int (z 8)) ast0 in
  let o_mal = List.hd r_mal.R.abr_outcomes in
  let p_mal = Option.get o_mal.R.ao_ret in
  let b_mal = match p_mal with R.ABMap ((b, _) :: _) -> b | _ -> failwith "base" in

  mark_op "api_freeable";
  record_check
    (R.api_freeable o_mal.R.ao_state.R.as_heap p_mal = R.FT_True
     && R.api_freeable o_mal.R.ao_state.R.as_heap R.ab_singleton_zero = R.FT_False)
    "cov:freeable" "malloc=True NULL=False";

  mark_op "api_resolve_bases_to_free";
  let rf = R.api_resolve_bases_to_free o_mal.R.ao_state.R.as_heap p_mal in
  record_check (List.exists (Z.equal b_mal) rf.R.rf_bases && Z.equal rf.R.rf_card Z.one) "cov:resolve_bases_to_free" "card=1";

  mark_op "api_check_if_base_is_leaked";
  let leaked = R.api_check_if_base_is_leaked b_mal o_mal.R.ao_state.R.as_model in
  record_check leaked "cov:check_if_base_is_leaked" "unreferenced base leaked";

  mark_op "api_builtin_check_leak";
  let leaks, _ = R.api_builtin_check_leak o_mal.R.ao_state in
  record_check (List.exists (Z.equal b_mal) leaks) "cov:builtin_check_leak" "reports b_mal";

  mark_op "api_free_bases";
  let ast_fb = R.api_free_bases true [ b_mal ] o_mal.R.ao_state in
  record_check (R.m_find_base b_mal ast_fb.R.as_model = R.BLUnbound) "cov:free_bases" "strong free removes base";

  mark_op "api_builtin_free";
  let r_fr = R.api_builtin_free p_mal o_mal.R.ao_state in
  record_check (List.length r_fr.R.abr_outcomes = 1) "cov:builtin_free" "frees p_mal";

  mark_op "api_builtin_alloca";
  let r_al = R.api_builtin_alloca R.AM_ByStack (z 7) (ab_int (z 16)) ast0 in
  let o_al = List.hd r_al.R.abr_outcomes in
  let b_al = match Option.get o_al.R.ao_ret with R.ABMap ((b, _) :: _) -> b | _ -> failwith "base" in

  mark_op "api_builtin_free_automatic_bases";
  let ast_fa = R.api_builtin_free_automatic_bases (z 7) o_al.R.ao_state in
  record_check (R.m_find_base b_al ast_fa.R.as_model = R.BLUnbound) "cov:free_automatic_bases" "frees stack 7 alloca"

(* ------------------------------------------------------------------------ *)
(* Section 3: Full C99 oracle replay on Builtins_mem_core_rocq              *)
(* ------------------------------------------------------------------------ *)

let read_lines path =
  let ic = open_in path in
  let rec loop acc =
    match input_line ic with
    | l -> loop (l :: acc)
    | exception End_of_file -> close_in ic; List.rev acc
  in
  loop []

let run_c99_oracle_on_rocq () =
  match Sys.getenv_opt "C99_ORACLE_FILE" with
  | None -> (false, 0, 0, 0, 0.)
  | Some path when not (Sys.file_exists path) ->
    record_check false "c99_rocq" ("C99 oracle file missing: " ^ path);
    (false, 0, 0, 1, 0.)
  | Some path ->
    let t0 = Unix.gettimeofday () in
    let records = ref 0 in
    let checks = ref 0 in
    let fails = ref 0 in
    let wchar_bytes = ref 4 in
    let wchar_signed = ref true in
    let char_signed = not (K.Machine.char_is_unsigned ()) in

    (* Scenario state: map C oracle base_id -> Rocq base_id, plus static base_info table *)
    let static_bis : (Z.t, R.base_info) Hashtbl.t = Hashtbl.create 32 in
    let c_to_r : (int, Z.t) Hashtbl.t = Hashtbl.create 32 in
    let ast = ref { R.as_heap = mk_empty_heap_env (); R.as_model = R.MMap [] } in

    let reset_scen () =
      Hashtbl.reset static_bis;
      Hashtbl.reset c_to_r;
      let base_env id = Option.value ~default:default_bi (Hashtbl.find_opt static_bis id) in
      ast := { R.as_heap = mk_empty_heap_env ~base_env (); R.as_model = R.MMap [] }
    in
    let cur_env () = R.api_heap_model_env !ast.R.as_heap in
    let rbase cid = Hashtbl.find c_to_r cid in

    let chk ok tag detail =
      incr checks;
      if not ok then begin
        incr fails;
        record_check false ("c99_rocq:" ^ tag) detail
      end else
        incr total_checks
    in

    let lines = read_lines path in
    List.iter (fun line ->
        let f = Array.of_list (String.split_on_char ' ' (String.trim line)) in
        let ai i = int_of_string f.(i) in
        if Array.length f > 0 then begin
          try
            match f.(0) with
            | "H_WCHAR" ->
              wchar_bytes := ai 1;
              wchar_signed := (ai 2 = 1)
            | "S" -> reset_scen ()
            | "B" ->
              let cid = ai 1 and n = ai 2 in
              (match f.(3) with
               | "G" | "L" ->
                 let rb = z cid in
                 let kind = if f.(3) = "G" then R.BKGlobal else R.BKLocal in
                 Hashtbl.replace static_bis rb (mk_static_bi kind n);
                 Hashtbl.replace c_to_r cid rb;
                 let init_v = if f.(3) = "G" then R.vou_zero else R.vou_uninitialized in
                 let om = R.om_create_isotropic (z (8 * n)) init_v in
                 ast := { !ast with R.as_model = R.m_add_base rb om !ast.R.as_model }
               | "H" ->
                 let res = R.api_builtin_malloc R.AM_Fresh (z cid) (ab_int (z n)) !ast in
                 let o = List.hd res.R.abr_outcomes in
                 let rb = match Option.get o.R.ao_ret with R.ABMap ((b, _) :: _) -> b | _ -> failwith "malloc base" in
                 Hashtbl.replace c_to_r cid rb;
                 ast := o.R.ao_state
               | "C" ->
                 let res = R.api_builtin_calloc R.AM_Fresh (z cid) (ab_int Z.one) (ab_int (z n)) !ast in
                 let o = List.hd res.R.abr_outcomes in
                 let rb = match Option.get o.R.ao_ret with R.ABMap ((b, _) :: _) -> b | _ -> failwith "calloc base" in
                 Hashtbl.replace c_to_r cid rb;
                 ast := o.R.ao_state
               | _ -> ())
            | "WB" ->
              let rb = rbase (ai 1) in
              let m' = write_byte_in_model (cur_env ()) true !ast.R.as_model rb (z (ai 2)) (ai 3) in
              ast := { !ast with R.as_model = m' }
            | "WW" ->
              let rb = rbase (ai 1) and off = z (ai 2) and w = !wchar_bytes in
              let v = Z.of_string f.(3) in
              let m' = R.m_add_binding (cur_env ()) true true !ast.R.as_model
                  (loc_bits rb (Z.mul (z 8) off) (z (8 * w))) (vou_int_z v) in
              ast := { !ast with R.as_model = m' }
            | "MS" ->
              let rb = rbase (ai 1) in
              let res = R.api_builtin_memset (cur_env ()) true max_bit_64 !ast.R.as_model
                  (ab_ptr rb (z (ai 2))) (ab_int (z (ai 3))) (ab_int (z (ai 4))) in
              ast := { !ast with R.as_model = res.R.mbr_state }
            | "MC" ->
              let db = rbase (ai 1) and sb = rbase (ai 3) in
              let res = R.api_builtin_memcpy (cur_env ()) true max_bit_64 !ast.R.as_model
                  (ab_ptr db (z (ai 2))) (ab_ptr sb (z (ai 4))) (ab_int (z (ai 5))) in
              ast := { !ast with R.as_model = res.R.mbr_state }
            | "MM" ->
              let db = rbase (ai 1) and sb = rbase (ai 3) in
              let res = R.api_builtin_memmove (cur_env ()) true max_bit_64 !ast.R.as_model
                  (ab_ptr db (z (ai 2))) (ab_ptr sb (z (ai 4))) (ab_int (z (ai 5))) in
              ast := { !ast with R.as_model = res.R.mbr_state }
            | "RL" ->
              let nid = ai 1 and old_cid = ai 2 and nsz = ai 3 in
              let old_ptr = if old_cid = 0 then R.ab_singleton_zero else ab_ptr (rbase old_cid) Z.zero in
              let res = R.api_builtin_realloc true R.AM_Fresh (z nid) old_ptr (ab_int (z nsz)) !ast in
              let o = List.hd res.R.abr_outcomes in
              let rb = match Option.get o.R.ao_ret with R.ABMap ((b, _) :: _) -> b | _ -> failwith "realloc base" in
              Hashtbl.replace c_to_r nid rb;
              ast := o.R.ao_state
            | "F" ->
              let cid = ai 1 in
              let ptr = if cid = 0 then R.ab_singleton_zero else ab_ptr (rbase cid) Z.zero in
              let res = R.api_builtin_free ptr !ast in
              let o = List.hd res.R.abr_outcomes in
              ast := o.R.ao_state
            | "R" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) in
              let want = if f.(3) = "U" then None else Some (ai 3) in
              let got = read_byte_in_model (cur_env ()) true !ast.R.as_model rb off in
              chk (vou_contains_byte got want) "R" line
            | "SL" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and exp = z (ai 3) in
              let res = R.api_builtin_strlen (cur_env ()) true char_signed !ast.R.as_model (ab_ptr rb off) in
              chk (ab_contains_int res.R.sbr_val exp) "SL" line
            | "SNL" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and lim = z (ai 3) and exp = z (ai 4) in
              let res = R.api_builtin_strnlen (cur_env ()) true char_signed !ast.R.as_model (ab_ptr rb off) (ab_int lim) in
              chk (ab_contains_int res.R.sbr_val exp) "SNL" line
            | "SC" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and c = z (ai 3) and found = ai 4 in
              let res = R.api_builtin_strchr (cur_env ()) true char_signed !ast.R.as_model (ab_ptr rb off) (ab_int c) in
              let ok = if found < 0 then ab_contains_null res.R.sbr_val else ab_contains_ptr res.R.sbr_val rb (z found) in
              chk ok "SC" line
            | "MCH" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and c = z (ai 3) and n = z (ai 4) and found = ai 5 in
              let r_ptr = R.api_builtin_memchr (cur_env ()) true char_signed !ast.R.as_model (ab_ptr rb off) (ab_int c) (ab_int n) in
              let ok_ptr = if found < 0 then ab_contains_null r_ptr.R.sbr_val else ab_contains_ptr r_ptr.R.sbr_val rb (z found) in
              chk ok_ptr "MCH" line;
              let r_off = R.api_builtin_memchr_off (cur_env ()) true char_signed !ast.R.as_model (ab_ptr rb off) (ab_int c) (ab_int n) in
              let exp_off = if found < 0 then n else z (found - ai 2) in
              chk (ab_contains_int r_off.R.sbr_val exp_off) "MCH_off" line
            | "WL" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and exp = z (ai 3) in
              let res = R.api_builtin_wcslen (cur_env ()) true (z (8 * !wchar_bytes)) !wchar_signed !ast.R.as_model (ab_ptr rb off) in
              chk (ab_contains_int res.R.sbr_val exp) "WL" line
            | "WC" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and wc = Z.of_string f.(3) and found = ai 4 in
              let res = R.api_builtin_wcschr (cur_env ()) true (z (8 * !wchar_bytes)) !wchar_signed !ast.R.as_model (ab_ptr rb off) (ab_int wc) in
              let ok = if found < 0 then ab_contains_null res.R.sbr_val else ab_contains_ptr res.R.sbr_val rb (z found) in
              chk ok "WC" line
            | "WM" ->
              incr records;
              let rb = rbase (ai 1) and off = z (ai 2) and wc = Z.of_string f.(3) and nw = z (ai 4) and found = ai 5 in
              let r_ptr = R.api_builtin_wmemchr (cur_env ()) true (z (8 * !wchar_bytes)) !wchar_signed !ast.R.as_model
                  (ab_ptr rb off) (ab_int wc) (ab_int nw) in
              let ok_ptr = if found < 0 then ab_contains_null r_ptr.R.sbr_val else ab_contains_ptr r_ptr.R.sbr_val rb (z found) in
              chk ok_ptr "WM" line;
              let r_off = R.api_builtin_wmemchr_off (cur_env ()) true (z (8 * !wchar_bytes)) !wchar_signed !ast.R.as_model
                  (ab_ptr rb off) (ab_int wc) (ab_int nw) in
              let exp_off = if found < 0 then nw else z ((found - ai 2) / !wchar_bytes) in
              chk (ab_contains_int r_off.R.sbr_val exp_off) "WM_off" line
            | _ -> ()
          with e ->
            incr fails;
            record_crash "c99_rocq" e
        end)
      lines;
    (true, !records, !checks, !fails, Unix.gettimeofday () -. t0)

(* ------------------------------------------------------------------------ *)
(* Section 4: Randomized abstract soundness suite on Builtins_mem_core_rocq *)
(* ------------------------------------------------------------------------ *)

let run_random_rocq_suite () =
  let b1 = z 1 and b2 = z 2 in
  (* 4a. Random imprecise memset/memcpy/memmove on LE & BE *)
  for _ = 1 to random_cases / 2 do
    let le = rng_bool () in
    let n = 4 + rng_int 13 in
    let env id = if Z.equal id b1 || Z.equal id b2 then mk_static_bi R.BKLocal n else default_bi in
    let c1 = Array.init n (fun _ -> rng_int 256) in
    let c2 = Array.init n (fun _ -> rng_int 256) in
    let mk_st () =
      let st = R.MMap [] in
      let st = R.m_add_base b1 (R.om_create_isotropic (z (8 * n)) R.vou_zero) st in
      let st = R.m_add_base b2 (R.om_create_isotropic (z (8 * n)) R.vou_zero) st in
      let st = ref st in
      for i = 0 to n - 1 do
        st := write_byte_in_model env le !st b1 (z i) c1.(i);
        st := write_byte_in_model env le !st b2 (z i) c2.(i)
      done;
      !st
    in
    let st = mk_st () in
    let kind = rng_int 3 in
    if kind = 0 then begin
      (* Imprecise memset, possibly with OOB upper size (BMEM-01 stress test!) *)
      let off = rng_int (n + 1) in
      let conc = rng_int (n - off + 1) in
      let lo = rng_int (conc + 1) in
      let hi = conc + rng_int 6 in
      let cv = rng_int 1024 - 512 in
      let r = R.api_builtin_memset env le max_bit_64 st (ab_ptr b1 (z off)) (ab_int (z cv)) (ab_range (z lo) (z hi)) in
      for k = 0 to conc - 1 do c1.(off + k) <- cv land 255 done;
      let ok = ref (r.R.mbr_state <> R.MBottom) in
      if !ok then
        for i = 0 to n - 1 do
          if not (vou_contains_byte (read_byte_in_model env le r.R.mbr_state b1 (z i)) (Some c1.(i))) then ok := false
        done;
      record_check !ok "rand:memset" (Printf.sprintf "le=%b n=%d off=%d conc=%d lo=%d hi=%d cv=%d" le n off conc lo hi cv)
    end else if kind = 1 then begin
      (* Imprecise cross-object memcpy *)
      let doff = rng_int (n + 1) and soff = rng_int (n + 1) in
      let conc = rng_int (min (n - doff) (n - soff) + 1) in
      let lo = rng_int (conc + 1) and hi = conc + rng_int 5 in
      let r = R.api_builtin_memcpy env le max_bit_64 st (ab_ptr b1 (z doff)) (ab_ptr b2 (z soff)) (ab_range (z lo) (z hi)) in
      for k = 0 to conc - 1 do c1.(doff + k) <- c2.(soff + k) done;
      let ok = ref (r.R.mbr_state <> R.MBottom) in
      if !ok then
        for i = 0 to n - 1 do
          if not (vou_contains_byte (read_byte_in_model env le r.R.mbr_state b1 (z i)) (Some c1.(i))) then ok := false
        done;
      record_check !ok "rand:memcpy" (Printf.sprintf "le=%b n=%d doff=%d soff=%d conc=%d" le n doff soff conc)
    end else begin
      (* Imprecise overlapping memmove *)
      let doff = rng_int (n + 1) and soff = rng_int (n + 1) in
      let conc = rng_int (min (n - doff) (n - soff) + 1) in
      let lo = rng_int (conc + 1) and hi = conc + rng_int 5 in
      let r = R.api_builtin_memmove env le max_bit_64 st (ab_ptr b1 (z doff)) (ab_ptr b1 (z soff)) (ab_range (z lo) (z hi)) in
      let tmp = Array.sub c1 soff conc in
      Array.blit tmp 0 c1 doff conc;
      let ok = ref (r.R.mbr_state <> R.MBottom) in
      if !ok then
        for i = 0 to n - 1 do
          if not (vou_contains_byte (read_byte_in_model env le r.R.mbr_state b1 (z i)) (Some c1.(i))) then ok := false
        done;
      record_check !ok "rand:memmove" (Printf.sprintf "le=%b n=%d doff=%d soff=%d conc=%d" le n doff soff conc)
    end
  done;

  (* 4b. Random periodic & byte-wise string searches on imprecise offset intervals *)
  for _ = 1 to random_cases / 2 do
    let k = [| 2; 4; 8 |].(rng_int 3) in
    let reps = 2 + rng_int 4 in
    let n = k * reps in
    let pat = Array.init k (fun i -> if i = 0 || rng_int 4 = 0 then 0 else 1 + rng_int 255) in
    let bytes = Array.init n (fun i -> pat.(i mod k)) in
    let pz = ref Z.zero in
    for i = k - 1 downto 0 do pz := Z.add (Z.shift_left !pz 8) (z pat.(i)) done;
    let env id = if Z.equal id b1 then mk_static_bi R.BKLocal n else default_bi in
    let st = R.m_add_base b1 (R.om_create (z (8 * n)) (vou_int_z !pz) (z (8 * k))) (R.MMap []) in
    let lo = rng_int (n - k) in
    let hi = lo + rng_int (n - k - lo + 1) in
    let ptr_v = ab_ptr_iv b1 (iv_range (z lo) (z hi)) in
    let r_sl = R.api_builtin_strlen env true true st ptr_v in
    let r_sc = R.api_builtin_strchr env true true st ptr_v (ab_int Z.zero) in
    let lim = 1 + rng_int (k + 2) in
    let r_snl = R.api_builtin_strnlen env true true st ptr_v (ab_int (z lim)) in
    let ok = ref true in
    for off = lo to hi do
      let idx = ref off in
      while !idx < n && bytes.(!idx) <> 0 do incr idx done;
      if !idx < n then begin
        let len = !idx - off in
        if not (ab_contains_int r_sl.R.sbr_val (z len)) then ok := false;
        if not (ab_contains_ptr r_sc.R.sbr_val b1 (z !idx)) then ok := false;
        let slen = min len lim in
        if not (ab_contains_int r_snl.R.sbr_val (z slen)) then ok := false
      end
    done;
    record_check !ok "rand:periodic_str" (Printf.sprintf "k=%d n=%d [%d..%d] lim=%d" k n lo hi lim)
  done;

  (* 4c. Random heap operations across all 4 alloc modes *)
  let modes = [| R.AM_Fresh; R.AM_FreshWeak; R.AM_ByStack; R.AM_Imprecise |] in
  for idx = 1 to 40 do
    let m1 = modes.(rng_int 4) and m2 = modes.(rng_int 4) in
    let ast0 = { R.as_heap = mk_empty_heap_env (); R.as_model = R.MMap [] } in
    let sz1 = 4 + rng_int 12 and sz2 = 4 + rng_int 16 in
    let r1 =
      if rng_bool () then R.api_builtin_malloc m1 (z (10 + idx)) (ab_int (z sz1)) ast0
      else R.api_builtin_calloc m1 (z (10 + idx)) (ab_int (z 2)) (ab_int (z (sz1 / 2))) ast0
    in
    let o1 = List.hd r1.R.abr_outcomes in
    let p1 = Option.get o1.R.ao_ret in
    let b1' = match p1 with R.ABMap ((b, _) :: _) -> b | _ -> failwith "alloc base" in
    let env1 = R.api_heap_model_env o1.R.ao_state.R.as_heap in
    let bv = 1 + rng_int 250 in
    let mm1 = write_byte_in_model env1 true o1.R.ao_state.R.as_model b1' Z.zero bv in
    let st1 = { o1.R.ao_state with R.as_model = mm1 } in
    let r2 = R.api_builtin_realloc true m2 (z (100 + idx)) p1 (ab_int (z sz2)) st1 in
    let o2 = List.hd r2.R.abr_outcomes in
    let p2 = Option.get o2.R.ao_ret in
    let b2' = match p2 with R.ABMap ((b, _) :: _) -> b | _ -> failwith "realloc base" in
    let env2 = R.api_heap_model_env o2.R.ao_state.R.as_heap in
    let got = read_byte_in_model env2 true o2.R.ao_state.R.as_model b2' Z.zero in
    record_check (vou_contains_byte got (Some bv)) "rand:heap_realloc"
      (Printf.sprintf "idx=%d sz1=%d sz2=%d bv=%d" idx sz1 sz2 bv)
  done

(* ------------------------------------------------------------------------ *)
(* Entry point                                                              *)
(* ------------------------------------------------------------------------ *)

let run () : string * bool =
  let t0 = Unix.gettimeofday () in
  let regs = run_regression_witnesses () in
  (try run_api_coverage_suite () with e -> record_crash "cov" e);
  let c99_en, c99_rec, c99_chk, c99_fail, c99_sec = run_c99_oracle_on_rocq () in
  (try run_random_rocq_suite () with e -> record_crash "rand" e);
  let elapsed = Unix.gettimeofday () -. t0 in

  let exported = zi R.api_exported_ops in
  let missing_ops = List.filter (fun op -> not (Hashtbl.mem ops_seen op)) expected_api_ops in
  let ops_tested = Hashtbl.length ops_seen in
  let coverage_ok = ops_tested = exported && missing_ops = [] && List.length expected_api_ops = exported in
  let regs_ok = List.for_all (fun r -> r.fixed) regs in
  let passed =
    coverage_ok && regs_ok && !total_failures = 0 && !total_crashes = 0
    && c99_en && c99_rec > 0 && c99_fail = 0
  in
  let json =
    J.obj
      [ ("enabled", J.bool true);
        ("passed", J.bool passed);
        ("elapsed_seconds", J.float elapsed);
        ("api_exported_ops", J.int exported);
        ("api_ops_tested", J.int ops_tested);
        ("api_ops_missing", J.list (List.map J.str missing_ops));
        ("total_checks", J.int !total_checks);
        ("soundness_failures", J.int !total_failures);
        ("crashes", J.int !total_crashes);
        ("regression_witnesses",
         J.list (List.map (fun r ->
             J.obj [ ("defect_id", J.str r.id); ("github_issue", J.int r.issue);
                     ("fixed", J.bool r.fixed); ("detail", J.str r.detail) ]) regs));
        ("c99_oracle_rocq",
         J.obj [ ("enabled", J.bool c99_en); ("records", J.int c99_rec);
                 ("checks", J.int c99_chk); ("failures", J.int c99_fail);
                 ("elapsed_seconds", J.float c99_sec) ]);
        ("failure_samples", J.list (List.rev !failure_samples)) ]
  in
  Printf.printf
    "[part_e] Rocq extraction: ops=%d/%d checks=%d failures=%d crashes=%d | reg_fixed=%d/%d | c99_rocq(records=%d,checks=%d,fail=%d) | elapsed=%.2fs | PASSED=%b\n%!"
    ops_tested exported !total_checks !total_failures !total_crashes
    (List.length (List.filter (fun r -> r.fixed) regs)) (List.length regs)
    c99_rec c99_chk c99_fail elapsed passed;
  (json, passed)
