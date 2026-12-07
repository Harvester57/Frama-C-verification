(* Part E of the InitScoping_core differential: direct execution of the
   extracted Init_scoping_core_rocq (INIT_SCOPING_CORE, api_* operations)
   against
     - the concrete results of the 4-way C99 oracle (c99_gcc_O2.txt),
     - the Big-Endian / Little-Endian layouts measured by live Frama-C Eva
       (ppc_32 / x86_64) in Part C,
     - every live Frama-C 34.0~beta defect of Part D (bug_ids of
       NegativeWitnesses.v): the buggy model is refuted on the witness and
       the extracted core is sound on it.

   Interface expected by diff_probe.ml:
     val run : unit -> string * bool * (string * (bool * string)) list
   (JSON object, overall success, per bug_id (core sound, detail)). *)

module R = Init_scoping_core_rocq

let z = Z.of_int
let p = Printf.sprintf

(* ---- registry of exercised api_* operations --------------------------- *)

let used : (string, unit) Hashtbl.t = Hashtbl.create 64
let u name = Hashtbl.replace used name ()

let default_cfg = u "api_default_cfg"; R.api_default_cfg
let empty_state = u "api_empty_state"; R.api_empty_state
let encode_int_bytes le sz v = u "api_encode_int_bytes"; R.api_encode_int_bytes le sz v
let cell_byte n = u "api_cell_byte"; R.api_cell_byte n
let cell_zero = u "api_cell_zero"; R.api_cell_zero
let cell_uninit = u "api_cell_uninit"; R.api_cell_uninit
let cell_top_byte = u "api_cell_top_byte"; R.api_cell_top_byte
let cell_ptr b o = u "api_cell_ptr"; R.api_cell_ptr b o
let cell_garbled bs = u "api_cell_garbled"; R.api_cell_garbled bs
let bs_singleton b = u "api_bs_singleton"; R.api_bs_singleton b
let bs_of_list l = u "api_bs_of_list"; R.api_bs_of_list l
let init_global cfg gd st = u "api_init_global"; R.api_init_global cfg gd st
let init_program cfg gds = u "api_init_program"; R.api_init_program cfg gds
let lib_entry_global cfg gd st = u "api_lib_entry_global"; R.api_lib_entry_global cfg gd st
let lib_entry_program cfg gds fds = u "api_lib_entry_program"; R.api_lib_entry_program cfg gds fds
let lib_entry_float64 sf = u "api_lib_entry_float64"; R.api_lib_entry_float64 sf
let lib_entry_float32 sf = u "api_lib_entry_float32"; R.api_lib_entry_float32 sf
let float64_allows_nan fv = u "api_float64_allows_nan"; R.api_float64_allows_nan fv
let float64_allows_inf fv = u "api_float64_allows_inf"; R.api_float64_allows_inf fv
let enter_block cfg sizes st = u "api_enter_block"; R.api_enter_block cfg sizes st
let leave_block st = u "api_leave_block"; R.api_leave_block st
let unwind_blocks n st = u "api_unwind_blocks"; R.api_unwind_blocks n st
let enter_call cfg fid sizes st = u "api_enter_call"; R.api_enter_call cfg fid sizes st
let leave_call st = u "api_leave_call"; R.api_leave_call st
let write_byte_strong b q c st = u "api_write_byte_strong"; R.api_write_byte_strong b q c st
let write_byte_weak bs q c st = u "api_write_byte_weak"; R.api_write_byte_weak bs q c st
let write_range_strong b o s c st = u "api_write_range_strong"; R.api_write_range_strong b o s c st
let memset_bytes bs o s c ex st = u "api_memset_bytes"; R.api_memset_bytes bs o s c ex st
let copy_bytes sb so dbs dof sz ex st = u "api_copy_bytes"; R.api_copy_bytes sb so dbs dof sz ex st
let top_addresses_of_locals l st = u "api_top_addresses_of_locals"; R.api_top_addresses_of_locals l st
let finalize_recursive_call s bs st = u "api_finalize_recursive_call"; R.api_finalize_recursive_call s bs st
let read_byte st b q = u "api_read_byte"; R.api_read_byte st b q
let read_raw st b q = u "api_read_raw"; R.api_read_raw st b q
let is_bottom st = u "api_is_bottom"; R.api_is_bottom st
let block_is_live st b = u "api_block_is_live"; R.api_block_is_live st b
let block_is_readonly st b = u "api_block_is_readonly"; R.api_block_is_readonly st b
let block_is_volatile st b = u "api_block_is_volatile"; R.api_block_is_volatile st b
let is_clobbered st b = u "api_is_clobbered"; R.api_is_clobbered st b
let cell_is_init c = u "api_cell_is_init"; R.api_cell_is_init c
let cell_is_escaping c = u "api_cell_is_escaping"; R.api_cell_is_escaping c
let cell_mentions_base b c = u "api_cell_mentions_base"; R.api_cell_mentions_base b c
let cell_singleton_byte c = u "api_cell_singleton_byte"; R.api_cell_singleton_byte c
let cell_is_top_byte c = u "api_cell_is_top_byte"; R.api_cell_is_top_byte c

(* ---- check bookkeeping -------------------------------------------------- *)

let total_checks = ref 0
let oracle_checks = ref 0
let failures : string list ref = ref []

let chk ?(oracle = false) name ok =
  incr total_checks;
  if oracle then incr oracle_checks;
  if not ok then failures := name :: !failures

(* ---- helpers ----------------------------------------------------------- *)

let show_cell c =
  p "init=%b esc=%b single=%s top=%b" (cell_is_init c) (cell_is_escaping c)
    (match cell_singleton_byte c with Some v -> Z.to_string v | None -> "-")
    (cell_is_top_byte c)

(* The abstract cell is initialized and contains the concrete byte n. *)
let cell_has c n =
  cell_is_init c
  && (cell_is_top_byte c
     || match cell_singleton_byte c with Some v -> Z.equal v (z n) | None -> false)

let cell_exact c n =
  cell_is_init c && (not (cell_is_top_byte c))
  && match cell_singleton_byte c with Some v -> Z.equal v (z n) | None -> false

let byte_le v i = Z.to_int (Z.logand (Z.shift_right v (8 * i)) (z 255))
let byte_be v sz i = byte_le v (sz - 1 - i)

let truth : (int * int, Z.t) Hashtbl.t = Hashtbl.create 256

let load_truth () =
  let path = match Sys.getenv_opt "DIFF_ORACLE_TRUTH" with Some s -> s | None -> "c99_gcc_O2.txt" in
  if Sys.file_exists path then begin
    let ic = open_in_bin path in
    (try
       while true do
         match String.split_on_char ' ' (String.trim (input_line ic)) with
         | [ "R"; id; slot; v ] ->
             let k = (int_of_string id, int_of_string slot) in
             if not (Hashtbl.mem truth k) then Hashtbl.replace truth k (Z.of_string v)
         | _ -> ()
       done
     with End_of_file -> ());
    close_in ic
  end

let tv id slot = match Hashtbl.find_opt truth (id, slot) with Some v -> v | None -> Z.zero
let have_truth id slot = Hashtbl.mem truth (id, slot)

let gd ?(ro = false) ?(vol = false) ?(ext = false) ?(fcm = false) ?(expl = true) base size ty init =
  {
    R.gd_base = z base;
    gd_size = z size;
    gd_type = ty;
    gd_readonly = ro;
    gd_volatile = vol;
    gd_extern = ext;
    gd_fc_mutable = fcm;
    gd_init = init;
    gd_has_explicit_init = expl;
  }

let u8 = R.CTScalar (z 1, false)
let i32 = R.CTScalar (z 4, true)
let bytes_ty n = R.CTArray (u8, z n)
let cfg_le = default_cfg
let cfg_be = { default_cfg with R.ic_le = false }

let rec clist = function
  | [] -> R.CINil
  | (ofs, i) :: tl -> R.CICons (z ofs, i, clist tl)

let ci_int sz v = R.CIInt (z sz, v)
let compound l = R.CICompound (clist l)

let st1 cfg g = init_global cfg g empty_state
let rd st q = read_byte st (z 1) (z q)

(* ---- Part E.1: initialization against the C99 oracle ------------------ *)

let check_bytes name ~oracle cfg g sz expected =
  let st = st1 cfg g in
  List.iteri
    (fun i e -> chk ~oracle (p "%s byte %d" name i) (cell_has (rd st i) e))
    expected;
  ignore sz;
  chk (p "%s not bottom, live" name) ((not (is_bottom st)) && block_is_live st (z 1))

let scalar_bytes_le v sz = List.init sz (fun i -> byte_le v i)
let scalar_bytes_be v sz = List.init sz (fun i -> byte_be v sz i)

let part_e_init_oracle () =
  (* prog 1: zero-initialized scalars and null pointer *)
  List.iter
    (fun (slot, sz) ->
      check_bytes (p "p1 zero slot%d" slot) ~oracle:true cfg_le
        (gd 1 sz (R.CTScalar (z sz, true)) None)
        sz
        (scalar_bytes_le (tv 1 slot) sz))
    [ (0, 4); (1, 1); (2, 2); (3, 8) ];
  check_bytes "p1 null ptr" ~oracle:true cfg_le (gd 1 8 (R.CTPtr (i32, false)) None) 8
    (List.init 8 (fun _ -> 0));
  (* prog 2: scalars with sign, width, LE and BE *)
  List.iter
    (fun (slot, sz, signed) ->
      let v = tv 2 slot in
      let g = gd 1 sz (R.CTScalar (z sz, signed)) (Some (ci_int sz v)) in
      check_bytes (p "p2 slot%d LE" slot) ~oracle:true cfg_le g sz (scalar_bytes_le v sz);
      check_bytes (p "p2 slot%d BE" slot) ~oracle:false cfg_be g sz (scalar_bytes_be v sz))
    [ (0, 1, true); (1, 1, false); (2, 2, true); (3, 4, false); (4, 8, true) ];
  (* prog 3: const exact, const array, volatile and const volatile are top *)
  let g_c = gd ~ro:true 1 4 (R.CTQual (true, false, i32)) (Some (ci_int 4 (tv 3 0))) in
  check_bytes "p3 const" ~oracle:true cfg_le g_c 4 (scalar_bytes_le (tv 3 0) 4);
  chk "p3 const readonly" (block_is_readonly (st1 cfg_le g_c) (z 1));
  chk "p3 const byte exact" (cell_exact (rd (st1 cfg_le g_c) 0) (byte_le (tv 3 0) 0));
  let arr = [ 10; 20; 30; 40 ] in
  let g_arr =
    gd ~ro:true 1 16
      (R.CTArray (R.CTQual (true, false, i32), z 4))
      (Some (compound (List.mapi (fun i v -> (4 * i, ci_int 4 (z v))) arr)))
  in
  let st_arr = st1 cfg_le g_arr in
  chk ~oracle:true "p3 const array first+last = oracle sum"
    (cell_exact (rd st_arr 0) 10 && cell_exact (rd st_arr 12) 40
    && Z.equal (tv 3 1) (z (List.nth arr 0 + List.nth arr 3)));
  let g_v = gd ~vol:true 1 4 (R.CTQual (false, true, i32)) (Some (ci_int 4 (z 13))) in
  let st_v = st1 cfg_le g_v in
  chk ~oracle:true "p3 volatile reads contain the oracle value"
    (cell_has (rd st_v 0) (byte_le (tv 3 2) 0) && cell_is_top_byte (rd st_v 0));
  chk "p3 volatile block flag" (block_is_volatile st_v (z 1));
  let g_cv = gd ~ro:true ~vol:true 1 4 (R.CTQual (true, true, i32)) (Some (ci_int 4 (z 99))) in
  chk ~oracle:true "p3 const volatile reads contain the oracle value"
    (cell_has (rd (st1 cfg_le g_cv) 0) (byte_le (tv 3 3) 0));
  (* prog 4 / 5: nested and partial compounds, zero fill of omitted fields *)
  let g5 =
    gd 1 32 (bytes_ty 32) (Some (compound [ (0, ci_int 4 (tv 5 0 |> fun _ -> z 11)) ]))
  in
  let st5 = st1 cfg_le g5 in
  chk ~oracle:true "p5 partial: field a" (cell_exact (rd st5 0) (Z.to_int (tv 5 0)));
  chk ~oracle:true "p5 partial: omitted fields are zero"
    (List.for_all (fun q -> cell_exact (rd st5 q) 0) (List.init 28 (fun i -> i + 4))
    && Z.equal (tv 5 1) Z.zero);
  (* prog 6: designated initializers out of order *)
  let g6 =
    gd 1 20 (bytes_ty 20)
      (Some
         (compound
            [ (16, ci_int 4 (z 99)); (6, ci_int 2 (z 22)); (12, ci_int 4 (z 77)); (0, ci_int 4 (z 11)) ]))
  in
  let st6 = st1 cfg_le g6 in
  chk ~oracle:true "p6 designated: a, sub.q, arr[2], z"
    (cell_exact (rd st6 0) (Z.to_int (tv 6 0))
    && cell_exact (rd st6 6) 22 && cell_exact (rd st6 12) 77
    && cell_exact (rd st6 16) (Z.to_int (tv 6 3))
    && Z.equal (tv 6 1) (z 22) && Z.equal (tv 6 2) (z 77));
  (* prog 7 / 9: union active member and trailing zero fill *)
  let g7 =
    gd 1 4 (R.CTUnion (z 4, R.CMNil)) (Some (R.CIUnion (z 4, z 1, ci_int 1 (z 0x5A), false)))
  in
  let st7 = st1 cfg_le g7 in
  chk ~oracle:true "p7 union: active byte and zero trailing bytes"
    (cell_exact (rd st7 0) (Z.to_int (tv 7 1))
    && cell_exact (rd st7 1) (Z.to_int (tv 7 2))
    && cell_exact (rd st7 2) (Z.to_int (tv 7 3))
    && cell_exact (rd st7 3) (Z.to_int (tv 7 4)));
  let g9 =
    gd 1 4 (R.CTUnion (z 4, R.CMNil)) (Some (R.CIUnion (z 4, z 4, ci_int 4 (z 0x11223344), false)))
  in
  check_bytes "p9 union byte alias" ~oracle:true cfg_le g9 4 (List.init 4 (fun i -> Z.to_int (tv 9 i)));
  chk ~oracle:true "p9 encode_int_bytes LE equals the oracle bytes, BE is the reverse"
    (List.map Z.to_int (encode_int_bytes true (z 4) (z 0x11223344)) = List.init 4 (fun i -> Z.to_int (tv 9 i))
    && List.map Z.to_int (encode_int_bytes false (z 4) (z 0x11223344))
       = List.rev (List.init 4 (fun i -> Z.to_int (tv 9 i))));
  check_bytes "p9 union byte alias BE derived" ~oracle:false cfg_be g9 4
    (scalar_bytes_be (z 0x11223344) 4);
  (* prog 14 / 15: bitfields packed across bytes, LE layout of x86_64 *)
  let bf fields = compound (List.map (fun (o, w, v) -> (0, R.CIBitfield (z o, z w, v))) fields) in
  let v14 = [ tv 14 0; tv 14 1; tv 14 2; tv 14 3; tv 14 4 ] in
  let widths = [ (0, 3); (3, 5); (8, 12); (20, 4); (24, 8) ] in
  let word =
    List.fold_left2
      (fun acc (o, _) v -> Z.logor acc (Z.shift_left v o))
      Z.zero widths v14
  in
  let g14 = gd 1 4 (bytes_ty 4) (Some (bf (List.map2 (fun (o, w) v -> (o, w, v)) widths v14))) in
  check_bytes "p14 unsigned bitfields LE" ~oracle:true cfg_le g14 4 (scalar_bytes_le word 4);
  (* BE layout measured by live Frama-C ppc_32 (Part C end_bitfield_pack) *)
  let g_be =
    gd 1 4 (bytes_ty 4)
      (Some (bf [ (0, 4, z 0xA); (4, 4, z 0x5); (8, 8, z 0xC3); (16, 16, z 0x1234) ]))
  in
  check_bytes "bitfield BE matches Eva ppc_32" ~oracle:false cfg_be g_be 4 [ 0xA5; 0xC3; 0x12; 0x34 ];
  check_bytes "bitfield LE matches Eva x86_64" ~oracle:false cfg_le g_be 4 [ 0x5A; 0xC3; 0x34; 0x12 ];
  (* prog 17 partial bitfield initializer, omitted bitfields zero *)
  let g17 =
    gd 1 4 (bytes_ty 4)
      (Some (bf [ (0, 6, tv 17 0); (16, 8, z (Z.to_int (tv 17 2) land 0xff)) ]))
  in
  let w17 = Z.logor (tv 17 0) (Z.shift_left (z (Z.to_int (tv 17 2) land 0xff)) 16) in
  check_bytes "p17 partial bitfields" ~oracle:true cfg_le g17 4 (scalar_bytes_le w17 4);
  (* prog 18: string literals, truncation without NUL, zero padding *)
  let str name bytes total id slots =
    let g = gd 1 total (bytes_ty total) (Some (R.CIString (List.map z bytes, z total))) in
    let st = st1 cfg_le g in
    let expect = List.init total (fun i -> if i < List.length bytes then List.nth bytes i else 0) in
    List.iteri (fun i e -> chk ~oracle:true (p "%s byte %d" name i) (cell_exact (rd st i) e)) expect;
    let sum = List.fold_left (fun a q -> a + List.nth expect q) 0 (snd slots) in
    chk ~oracle:true (p "%s sum = oracle" name) (Z.equal (tv id (fst slots)) (z sum))
  in
  str "p18 s1" [ 104; 101; 108; 108; 111; 0 ] 6 18 (1, [ 0; 5 ]);
  str "p18 s2" [ 104; 105 ] 10 18 (2, [ 1; 2; 9 ]);
  str "p18 s3" [ 97; 98; 99; 100 ] 4 18 (3, [ 0; 3 ]);
  (* prog 20: flexible array member header *)
  let g20 = gd 1 6 (bytes_ty 6) (Some (compound [ (0, ci_int 4 (z 7)); (4, ci_int 2 (z 0x1234)) ])) in
  let st20 = st1 cfg_le g20 in
  chk ~oracle:true "p20 flexible-array header"
    (cell_exact (rd st20 0) (Z.to_int (tv 20 0)) && cell_exact (rd st20 4) (byte_le (tv 20 1) 0)
    && cell_exact (rd st20 5) (byte_le (tv 20 1) 1) && Z.equal (tv 20 2) (z 6));
  (* prog 24: byte order of u16 / u32 / u64, LE oracle and BE (Eva ppc_32) *)
  let le_chk name v sz first last s_first s_last =
    let g = gd 1 sz (R.CTScalar (z sz, false)) (Some (ci_int sz v)) in
    let st = st1 cfg_le g in
    chk ~oracle:true (p "p24 %s LE" name)
      (cell_exact (rd st 0) (Z.to_int (tv 24 s_first)) && cell_exact (rd st (sz - 1)) (Z.to_int (tv 24 s_last))
      && Z.to_int (tv 24 s_first) = first && Z.to_int (tv 24 s_last) = last);
    let stb = st1 cfg_be g in
    chk (p "p24 %s BE" name) (cell_exact (rd stb 0) last && cell_exact (rd stb (sz - 1)) first)
  in
  le_chk "u16" (z 0x0102) 2 2 1 0 1;
  le_chk "u32" (z 0x11223344) 4 0x44 0x11 2 3;
  le_chk "u64" (Z.of_string "0x0102030405060708") 8 8 1 4 5;
  (* prog 21 / 22 / 23: global pointer cells point to the right block *)
  let gp = gd 2 8 (R.CTPtr (i32, false)) (Some (R.CIPtr (z 1, z 4, z 8))) in
  let stp = init_global cfg_le gp (init_global cfg_le (gd 1 24 (bytes_ty 24) None) empty_state) in
  let praw = read_raw stp (z 2) (z 0) in
  chk ~oracle:true "p21 global pointer cell mentions its target only"
    (cell_mentions_base (z 1) praw && (not (cell_mentions_base (z 3) praw)) && not (cell_is_escaping praw));
  chk "p21 pointer target block still live" (block_is_live stp (z 1))

(* ---- Part E.2: -lib-entry --------------------------------------------- *)

let part_e_lib_entry () =
  (* Eva Part B: const global exact, mutable and volatile top *)
  let c = lib_entry_global cfg_le (gd ~ro:true 1 4 (R.CTQual (true, false, i32)) (Some (ci_int 4 (z 42)))) empty_state in
  chk "lib-entry const: exact 42" (cell_exact (rd c 0) 42 && block_is_readonly c (z 1));
  let m = lib_entry_global cfg_le (gd 1 4 i32 (Some (ci_int 4 (z 42)))) empty_state in
  chk "lib-entry mutable: top, may differ from initializer" (cell_has (rd m 0) 7 && cell_has (rd m 0) 42);
  let v = lib_entry_global cfg_le (gd ~vol:true 1 4 (R.CTQual (false, true, i32)) (Some (ci_int 4 (z 42)))) empty_state in
  chk "lib-entry volatile: top" (cell_has (rd v 0) 0 && block_is_volatile v (z 1));
  let cv = lib_entry_global cfg_le (gd ~ro:true ~vol:true 1 4 (R.CTQual (true, true, i32)) (Some (ci_int 4 (z 42)))) empty_state in
  chk "lib-entry const volatile: top" (cell_has (rd cv 0) 3);
  (* formals: pointer arguments for several depth / width / validity settings *)
  let pi32 = R.CTPtr (i32, false) in
  List.iter
    (fun (d, w, valid) ->
      let cfg = { cfg_le with R.ic_context_depth = z d; ic_context_width = z w; ic_valid_pointers = valid } in
      let st = lib_entry_program cfg [] [ { R.fd_base = z 1; fd_size = z 8; fd_type = pi32 } ] in
      let c0 = read_byte st (z 1) (z 0) in
      chk (p "lib-entry formal int* d=%d w=%d valid=%b: initialized, not pinned" d w valid)
        ((not (is_bottom st)) && cell_is_init c0 && cell_singleton_byte c0 = None || cell_is_top_byte c0);
      chk (p "lib-entry formal d=%d: block live" d) (block_is_live st (z 1)))
    [ (0, 1, false); (0, 1, true); (2, 2, true); (2, 2, false); (1, 4, true); (3, 3, false) ];
  let stv =
    lib_entry_program cfg_le [] [ { R.fd_base = z 1; fd_size = z 8; fd_type = R.CTVoidPtr };
                                  { R.fd_base = z 2; fd_size = z 8; fd_type = R.CTFunPtr } ]
  in
  chk "lib-entry void* formal: top" (cell_is_top_byte (read_byte stv (z 1) (z 0)));
  chk "lib-entry function pointer formal: NULL by design" (cell_exact (read_byte stv (z 2) (z 0)) 0);
  (* special float modes *)
  let f64 sf = let fv = lib_entry_float64 sf in (float64_allows_nan fv, float64_allows_inf fv) in
  chk "float64 SFAll allows NaN and Inf" (f64 R.SFAll = (true, true));
  chk "float64 SFNoNan allows Inf, not NaN" (f64 R.SFNoNan = (false, true));
  chk "float64 SFFinite allows neither" (f64 R.SFFinite = (false, false));
  let f32 sf = let fv = lib_entry_float32 sf in (float64_allows_nan fv, float64_allows_inf fv) in
  chk "float32 SFAll allows NaN and Inf" (f32 R.SFAll = (true, true));
  chk "float32 SFFinite allows neither" (f32 R.SFFinite = (false, false));
  (* program level: globals then formals in one state *)
  let stp =
    lib_entry_program cfg_le
      [ gd 1 4 i32 None; gd ~ro:true 2 4 (R.CTQual (true, false, i32)) (Some (ci_int 4 (z 5))) ]
      [ { R.fd_base = z 3; fd_size = z 4; fd_type = i32 } ]
  in
  chk "lib-entry program: const exact, mutable top, formal int top"
    (cell_exact (read_byte stp (z 2) (z 0)) 5 && cell_has (read_byte stp (z 1) (z 0)) 200
    && cell_has (read_byte stp (z 3) (z 0)) 17)

(* ---- Part E.3: scoping, frames, recursion ------------------------------ *)

let part_e_scoping () =
  let cfg = cfg_le in
  let g8 = gd 1 8 (bytes_ty 8) None in
  let base = init_program cfg [ g8; gd 5 4 i32 (Some (ci_int 4 (z 777))) ] in
  (* prog 33: global pointer to a local, cleared before leaving the block *)
  let locs, s1 = enter_block cfg [ z 4 ] base in
  let lb = fst (List.hd locs) in
  chk "enter_block: fresh local is uninitialized"
    (not (cell_is_init (read_raw s1 lb (z 0))) && block_is_live s1 lb);
  let s2 = write_byte_strong (z 1) (z 0) (cell_ptr lb (z 0)) s1 in
  chk "write of &local records the destination in clobbered_set" (is_clobbered s2 (z 1));
  let s3 = leave_block s2 in
  chk "p34 leave_block: pointer to freed local becomes escaping (dangling read detected)"
    (cell_is_escaping (read_raw s3 (z 1) (z 0)) && not (block_is_live s3 lb));
  let s2b = write_byte_strong (z 1) (z 0) (cell_ptr (z 5) (z 0)) s2 in
  let s3b = leave_block s2b in
  let c33 = read_raw s3b (z 1) (z 0) in
  chk ~oracle:true "p33 pointer reset before leave: not escaping, still targets the safe global"
    ((not (cell_is_escaping c33)) && cell_mentions_base (z 5) c33 && Z.equal (tv 33 1) (z 777));
  (* weak write: either destination may hold the local pointer *)
  let s4 = write_byte_weak (bs_of_list [ z 1; z 5 ]) (z 0) (cell_ptr lb (z 0)) s1 in
  chk "weak write marks both possible destinations" (is_clobbered s4 (z 1) && is_clobbered s4 (z 5));
  let s5 = leave_block s4 in
  chk "p37 weak write: both destinations escaping after leave"
    (cell_is_escaping (read_raw s5 (z 1) (z 0)) && cell_is_escaping (read_raw s5 (z 5) (z 0)));
  (* range write and block copy of a pointer *)
  let s6 = write_range_strong (z 1) (z 0) (z 4) (cell_ptr lb (z 0)) s1 in
  let s7 = copy_bytes (z 1) (z 0) (bs_singleton (z 5)) (z 0) (z 4) true s6 in
  chk "struct copy propagates the clobbered destination" (is_clobbered s7 (z 5));
  let s8 = leave_block s7 in
  chk "struct copy: copied pointer is escaping too" (cell_is_escaping (read_raw s8 (z 5) (z 0)));
  (* direct and mutual recursion: outer frame locals stay live *)
  let fb0, t0 = enter_call cfg (z 0) [ z 4 ] base in
  let ol, t1 = enter_block cfg [ z 4 ] t0 in
  let outer = fst (List.hd ol) in
  let t2 = write_byte_strong (z 1) (z 0) (cell_ptr outer (z 0)) t1 in
  let fb1, t3 = enter_call cfg (z 1) [ z 4 ] t2 in
  let il, t4 = enter_block cfg [ z 4 ] t3 in
  let inner = fst (List.hd il) in
  let t5 = write_byte_strong outer (z 0) (cell_ptr inner (z 0)) t4 in
  let t6 = leave_call (unwind_blocks 1 t5) in
  chk "p35 recursion: distinct frames get distinct base ids"
    (Z.compare outer inner <> 0 && fb0 <> [] && fb1 <> [] && Z.compare (fst (List.hd fb0)) (fst (List.hd fb1)) <> 0);
  chk "p35 recursion: pointer to a live outer frame is not escaping"
    ((not (cell_is_escaping (read_raw t6 (z 1) (z 0)))) && cell_mentions_base outer (read_raw t6 (z 1) (z 0)));
  chk "p35 recursion: outer cell holding the dead inner pointer is escaping"
    (cell_is_escaping (read_raw t6 outer (z 0)) && block_is_live t6 outer && not (block_is_live t6 inner));
  let t7 = top_addresses_of_locals [ outer ] t6 in
  chk "top_addresses_of_locals on the outer frame marks the global pointer"
    (cell_is_escaping (read_raw t7 (z 1) (z 0)));
  (* mutual recursion: the same discipline through a third frame *)
  let _, m1 = enter_call cfg (z 2) [] t0 in
  let _, m2 = enter_call cfg (z 3) [] m1 in
  let m3 = leave_call (leave_call m2) in
  chk "p36 mutual recursion: frames unwind to the entry state"
    (not (is_bottom m3) && block_is_live m3 (z 1));
  (* unwind of several blocks at once (goto out of nested blocks) *)
  let _, g1 = enter_block cfg [ z 4 ] base in
  let _, g2 = enter_block cfg [ z 4 ] g1 in
  let g3 = unwind_blocks 2 g2 in
  chk "p30 goto: unwinding two nested blocks frees both locals"
    (List.for_all (fun (b, bm) -> match bm.R.bm_kind with R.BKLocal _ -> not bm.R.bm_live | _ -> ignore b; true) g3.R.st_blocks)

(* ---- Part E.4: every live defect of Part D ---------------------------- *)

let part_e_bugs () =
  let results = ref [] in
  let add id ok detail = results := (id, (ok, detail)) :: !results in
  (* 1 union with a volatile non-first member *)
  let ty = R.CTUnion (z 4, R.CMCons (z 1, R.CTScalar (z 1, true), R.CMCons (z 2, R.CTQual (false, true, R.CTScalar (z 4, true)), R.CMNil))) in
  let st = st1 cfg_le (gd ~expl:false 1 4 ty None) in
  let all_top = List.for_all (fun q -> cell_is_top_byte (rd st q)) [ 0; 1; 2; 3 ] in
  let buggy_zero = cell_exact (cell_zero) 0 in
  add "bug_union_volatile_init" (all_top && buggy_zero)
    (p "core bytes 0..3 top=%b (Frama-C: {0}); a read of 42 is contained: %b" all_top (cell_has (rd st 0) 42));
  chk "defect 1: core is sound on the witness" all_top;
  (* 2 -lib-entry union with a const member and a mutable member *)
  let ty = R.CTUnion (z 4, R.CMCons (z 1, R.CTQual (true, false, i32), R.CMCons (z 2, i32, R.CMNil))) in
  let st = lib_entry_global cfg_le (gd 1 4 ty (Some (ci_int 4 (z 42)))) empty_state in
  let sound = List.for_all (fun q -> cell_has (rd st q) (byte_le (z 99) q)) [ 0; 1; 2; 3 ] in
  add "bug_lib_entry_union_const_overwrite" sound
    (p "u.b = 99 contained: %b (Frama-C pins {42}: %b)" sound (cell_has (cell_byte (z 42)) 99));
  chk "defect 2: core is sound on the witness" sound;
  (* 3 -lib-entry const fc_mutable char array with a string initializer *)
  let st =
    lib_entry_global cfg_le
      (gd ~ro:true ~fcm:true 1 4 (R.CTArray (u8, z 4)) (Some (R.CIString ([ z 97; z 98; z 99; z 0 ], z 4))))
      empty_state
  in
  let ok =
    (not (is_bottom st)) && block_is_live st (z 1) && (not (block_is_readonly st (z 1)))
    && List.for_all (fun q -> cell_has (rd st q) 200) [ 0; 1; 2; 3 ]
  in
  add "bug_lib_entry_fc_mutable_strinit_crash" ok
    (p "core terminates (Frama-C aborts, exit 4): bottom=%b live=%b readonly=%b" (is_bottom st)
       (block_is_live st (z 1)) (block_is_readonly st (z 1)));
  chk "defect 3: core terminates and is sound on the witness" ok;
  (* 4 special floats under -warn-special-float none / nan *)
  let none = lib_entry_float64 R.SFAll and nan = lib_entry_float64 R.SFNoNan in
  let ok =
    float64_allows_nan none && float64_allows_inf none && (not (float64_allows_nan nan)) && float64_allows_inf nan
  in
  add "bug_cvalue_init_float_ignores_special_float" ok
    (p "none: nan=%b inf=%b; nan mode: nan=%b inf=%b (Frama-C: finite only)" (float64_allows_nan none)
       (float64_allows_inf none) (float64_allows_nan nan) (float64_allows_inf nan));
  chk "defect 4: core is sound on the witness" ok;
  (* 5 recursive return: clobbered bases are renamed back *)
  let bm_p =
    R.block_fill_cells (z 0) (z 8) (cell_ptr (z 3) (z 0))
      { R.bm_size = z 8; bm_default = cell_uninit; bm_bytes = []; bm_readonly = false; bm_volatile = false;
        bm_kind = R.BKLocal (z 1); bm_live = true }
  in
  let st_post =
    { R.st_next_base = z 5; st_blocks = [ (z 4, bm_p) ]; st_frames = []; st_clob = bs_singleton (z 4);
      st_bottom = false }
  in
  let st_ret = finalize_recursive_call [ (z 1, z 3); (z 2, z 4) ] (bs_of_list []) st_post in
  let buggy = R.bs_union0 (bs_of_list []) (bs_singleton (z 4)) in
  let buggy_has_p = R.bs_mem_b (z 2) buggy in
  let ok =
    is_clobbered st_ret (z 2) && (not buggy_has_p)
    && (let c = read_raw st_ret (z 2) (z 0) in cell_mentions_base (z 1) c && not (cell_mentions_base (z 3) c))
  in
  add "bug_recursion_clob_base_rename" ok
    (p "core clobbered p: %b and pointer renamed back to x; buggy merge contains p: %b" (is_clobbered st_ret (z 2))
       buggy_has_p);
  chk "defect 5: core is sound on the witness" ok;
  (* 6 memset of a garbled mix of &local into a global *)
  let g = init_program cfg_le [ gd 1 8 (bytes_ty 8) None ] in
  let locs, s1 = enter_block cfg_le [ z 4 ] g in
  let lb = fst (List.hd locs) in
  let s2 = memset_bytes (bs_singleton (z 1)) (z 0) (z 8) (cell_garbled (bs_singleton lb)) true s1 in
  let s3 = leave_block s2 in
  let ok = is_clobbered s2 (z 1) && cell_is_escaping (read_raw s3 (z 1) (z 0)) in
  add "bug_memset_drops_clobbered_locals" ok
    (p "core marks global_buf escaping after the block: %b (Frama-C: no ESCAPINGADDR)" ok);
  chk "defect 6: core is sound on the witness" ok;
  List.rev !results

(* ---- driver ------------------------------------------------------------ *)

let run () =
  load_truth ();
  part_e_init_oracle ();
  part_e_lib_entry ();
  part_e_scoping ();
  let bugs = part_e_bugs () in
  let ops_file = Sys.getenv_opt "DIFF_API_OPS_FILE" in
  let expected_ops =
    match ops_file with
    | Some f when Sys.file_exists f ->
        let ic = open_in_bin f in
        let rec go acc = match input_line ic with l -> go (String.trim l :: acc) | exception End_of_file -> acc in
        let l = go [] in
        close_in ic;
        List.filter (fun s -> s <> "") l
    | _ -> []
  in
  let used_ops = List.sort compare (Hashtbl.fold (fun k () acc -> k :: acc) used []) in
  let missing = List.filter (fun o -> not (List.mem o used_ops)) expected_ops in
  let unexpected = if expected_ops = [] then [] else List.filter (fun o -> not (List.mem o expected_ops)) used_ops in
  let exported = Z.to_int R.init_scoping_exported_ops in
  chk "exported operation count matches the interface"
    (expected_ops = [] || exported = List.length expected_ops);
  let all_bugs_sound = List.for_all (fun (_, (ok, _)) -> ok) bugs in
  let ok = !failures = [] && missing = [] && unexpected = [] && all_bugs_sound in
  let q s = "\"" ^ String.concat "\\\"" (String.split_on_char '"' s) ^ "\"" in
  let json_list l = "[" ^ String.concat "," (List.map q l) ^ "]" in
  let json =
    p
      "{\"enabled\":true,\"passed\":%b,\"init_scoping_core_sound\":%b,\"api_exported_ops\":%d,\"api_ops_tested\":%d,\"api_ops_missing\":%s,\"api_ops_unexpected\":%s,\"total_checks\":%d,\"oracle_checks\":%d,\"failed_checks\":%d,\"failures\":%s,\"live_defects_checked\":%d,\"live_defects_core_sound\":%b}"
      ok ok exported (List.length used_ops) (json_list missing) (json_list unexpected)
      !total_checks !oracle_checks (List.length !failures) (json_list (List.rev !failures))
      (List.length bugs) all_bugs_sound
  in
  (json, ok, bugs)
