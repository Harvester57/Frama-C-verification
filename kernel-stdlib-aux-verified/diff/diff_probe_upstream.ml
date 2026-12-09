(* Part D: in-process probe of the live Frama-C kernel (frama-c.kernel),
   loaded with -load-module. Reads $DIFF_PARTD_IN and writes JSON to
   $DIFF_UPSTREAM_OUT.
   Directly probes Frama-C 35.0~~dev (Bromine) kernel modules across all 6
   Stage 47 pillars (18 families):
     - Pillar 1 (Variadic): Format_parser, Format_typer, Format_string,
       Variadic AST specialization via File.init_from_c_files + Ast.get
     - Pillar 2 (Analysis): Undefined_sequence, Bit_utils.find_offset,
       Exn_flow.remove_exn, Dominators, Filecheck, Logic_deps.from_pred
     - Pillar 3 (Printing): Printer.pp_file, Printer.pp_funspec,
       Printer.pp_block
     - Pillar 4 (Libc Core): parsed share/libc funspecs (memset, strtod,
       imaxdiv, perror) via Globals.Functions + Annotations.funspec
     - Pillar 5 (Libc Math): parsed share/libc funspecs (frexp, fmod, atan2)
     - Pillar 6 (Libc POSIX): parsed share/libc funspecs (strftime, dup,
       recv, msgrcv). *)

open Frama_c_kernel

let out_file = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json"
let in_file = try Sys.getenv "DIFF_PARTD_IN" with Not_found -> "partd_cases.txt"

let json_escape s =
  let buf = Buffer.create (String.length s + 8) in
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string buf "\\\""
      | '\\' -> Buffer.add_string buf "\\\\"
      | '\n' -> Buffer.add_string buf "\\n"
      | '\r' -> Buffer.add_string buf "\\r"
      | '\t' -> Buffer.add_string buf "\\t"
      | c when Char.code c < 0x20 || Char.code c >= 0x7f ->
          Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char buf c)
    s;
  Buffer.contents buf

let q s = "\"" ^ json_escape s ^ "\""

let contains_sub ~sub s =
  let ls = String.length s and ln = String.length sub in
  if ln = 0 then true
  else if ln > ls then false
  else
    let rec go i =
      if i + ln > ls then false
      else if String.sub s i ln = sub then true
      else go (i + 1)
    in
    go 0

let tmp_counter = ref 0

let write_tmp_c content =
  incr tmp_counter;
  let path =
    Filename.concat (Filename.get_temp_dir_name ())
      (Printf.sprintf "fc_ksa_partd_%d.c" !tmp_counter)
  in
  let oc = open_out_bin path in
  output_string oc content;
  close_out oc;
  path

let with_fresh_project ~name ~c_src f =
  let path = write_tmp_c c_src in
  let prj = Project.create name in
  let res =
    try
      let r =
        Project.on prj
          (fun () ->
            Kernel.Unicode.off ();
            File.init_from_c_files [ File.from_filename (Filepath.of_string path) ];
            f (Ast.get ()))
          ()
      in
      Ok r
    with exn -> Error exn
  in
  (try Project.remove ~project:prj () with _ -> ());
  (try Sys.remove path with _ -> ());
  match res with
  | Ok v -> v
  | Error exn -> "err:" ^ Printexc.to_string exn

let pp_to_string pp x =
  let buf = Buffer.create 256 in
  let fmt = Format.formatter_of_buffer buf in
  pp fmt x;
  Format.pp_print_flush fmt ();
  Buffer.contents buf

(* ------------------------------------------------------------------ *)
(* Pillar 1: Variadic (Format_parser, Format_typer, Variadic AST)      *)
(* ------------------------------------------------------------------ *)

let probe_var_scanf_dir sp =
  let fmt =
    match sp with
    | "d" -> "%d"
    | "c" -> "%c"
    | "s" -> "%s"
    | "4c" -> "%4c"
    | "brackets" -> "%[a-z]"
    | _ -> failwith ("probe_var_scanf_dir: " ^ sp)
  in
  try
    let parsed = Format_parser.parse_s_format (Format_string.String fmt) in
    let typed = Format_typer.type_s_format parsed in
    match typed with
    | [ (_, `ArgOut) ] -> "arg_out"
    | [ (_, `ArgOutArray) ] -> "arg_out_array"
    | _ -> "other"
  with _ -> "err"

let probe_var_lm_type ~find_typedef lm_s conv_s =
  let lm_txt = match lm_s with "none" -> "" | s -> s in
  let fmt = "%" ^ lm_txt ^ conv_s in
  try
    let parsed = Format_parser.parse_s_format (Format_string.String fmt) in
    let typed = Format_typer.type_s_format ~find_typedef parsed in
    match typed with
    | [ ({ Cil_types.tnode = Cil_types.TPtr pt; _ }, _) ] -> (
        let u = Ast_types.C.unroll pt in
        match u.Cil_types.tnode with
        | Cil_types.TInt ik -> if Cil.isSigned ik then "signed" else "unsigned"
        | _ -> "other_ty")
    | _ -> "other"
  with _ -> "err"

let probe_var_static_str is_const =
  let qual = if is_const = "1" then "const " else "" in
  let c_src =
    Printf.sprintf
      "#include <stdio.h>\nstatic %schar g_fmt[8] = \"abcd\";\nint f(void) {\n  int x = 1;\n  sscanf(\"42\", g_fmt, &x);\n  return x;\n}\n"
      qual
  in
  with_fresh_project ~name:("var_static_" ^ is_const) ~c_src (fun file ->
      let printed = pp_to_string Printer.pp_file file in
      if contains_sub ~sub:"sscanf_va_" printed then "specialized" else "dynamic")

(* ------------------------------------------------------------------ *)
(* Pillar 2: Shared Analyses (Undefined_sequence, Bit_utils, Exn_flow, *)
(*           Dominators, Filecheck, Logic_deps)                        *)
(* ------------------------------------------------------------------ *)

let undef_warn_seen = ref false

let () =
  Log.add_listener ~kind:[ Log.Warning ] (fun ev ->
      if contains_sub ~sub:"Unspecified sequence" (Rich_text.plain ev.Log.evt_message) then
        undef_warn_seen := true)

let probe_ana_undef_seq kind =
  let c_src =
    match kind with
    | "seq_ok" ->
        "struct S { int x; int y; };\nint f(void) { struct S s = {0, 0}; int *p = &s.x; int a = (s.x = 1); int b = (*p = 2); return a + b; }\n"
    | "direct_conflict" ->
        "int f(void) { int x = 0; return (x = 1) + (x = 2); }\n"
    | "field_addrof" ->
        "struct S { int x; int y; };\nint f(void) { struct S s = {0, 0}; int *p = &s.x; return (s.x = 1) + (*p = 2); }\n"
    | _ -> failwith kind
  in
  with_fresh_project ~name:("ana_undef_" ^ kind) ~c_src (fun file ->
      Filecheck.check_ast ("partd_undef_" ^ kind);
      let kf = Globals.Functions.find_by_name "f" in
      Dominators.compute_dominators kf;
      undef_warn_seen := false;
      Undefined_sequence.check_sequences file;
      if !undef_warn_seen then "conflict" else "no_conflict")

let probe_ana_bitutils kind =
  let c_src, sz_bits =
    match kind with
    | "plain_int" -> ("struct S { int a; };\nstruct S g;\nint main(void) { return 0; }\n", 32)
    | "vol_int" -> ("struct S { volatile int a; };\nstruct S g;\nint main(void) { return 0; }\n", 32)
    | "bitfield_vol" ->
        ("struct S { unsigned char a : 3; volatile unsigned char v : 5; int extra; };\nstruct S g;\nint main(void) { return 0; }\n", 8)
    | _ -> failwith kind
  in
  with_fresh_project ~name:("ana_bit_" ^ kind) ~c_src (fun file ->
      let rec find_g = function
        | [] -> None
        | Cil_types.GVar (vi, _, _) :: _ when vi.Cil_types.vname = "g" -> Some vi.Cil_types.vtype
        | _ :: tl -> find_g tl
      in
      match find_g file.Cil_types.globals with
      | None -> "not_found"
      | Some sty -> (
          try
            let _off, rty =
              Bit_utils.find_offset sty ~offset:Z.zero (Bit_utils.MatchSize (Z.of_int sz_bits))
            in
            if Ast_types.C.is_volatile rty then "volatile" else "non_volatile"
          with Bit_utils.NoMatchingOffset -> "none"))

let probe_ana_exn_disp kind =
  let c_src = "int f(void) { return 0; }\n" in
  with_fresh_project ~name:("ana_exn_" ^ kind) ~c_src (fun file ->
      let make_throw_int loc =
        Cil.mkStmt (Cil_types.Throw (Some (Cil.integer ~loc 1, Cil_const.intType), loc))
      in
      let make_rethrow loc = Cil.mkStmt (Cil_types.Throw (None, loc)) in
      let ret_zero loc = Cil.mkStmt (Cil_types.Return (Some (Cil.zero ~loc), loc)) in
      let body_str = ref "" in
      List.iter
        (function
          | Cil_types.GFun (fd, loc) when fd.Cil_types.svar.Cil_types.vname = "f" ->
              let e_vi = Cil.makeLocalVar fd "e" Cil_const.intType in
              let s =
                match kind with
                | "single_try" ->
                    Cil.mkStmt
                      (Cil_types.TryCatch
                         ( Cil.mkBlock [ make_throw_int loc ],
                           [ (Cil_types.Catch_exn (e_vi, []), Cil.mkBlock []) ],
                           loc ))
                | "nested_rethrow" ->
                    let inner =
                      Cil.mkStmt
                        (Cil_types.TryCatch
                           ( Cil.mkBlock [ make_throw_int loc ],
                             [ (Cil_types.Catch_all, Cil.mkBlock [ make_rethrow loc ]) ],
                             loc ))
                    in
                    Cil.mkStmt
                      (Cil_types.TryCatch
                         ( Cil.mkBlock [ inner ],
                           [ (Cil_types.Catch_exn (e_vi, []), Cil.mkBlock []) ],
                           loc ))
                | _ -> failwith kind
              in
              fd.Cil_types.sbody.Cil_types.bstmts <- [ s; ret_zero loc ];
              Oneret.oneret fd;
              Kernel.RemoveExn.on ();
              Exn_flow.remove_exn file;
              Cfg.clearFileCFG ~clear_id:false file;
              Cfg.computeFileCFG file;
              let kf = Globals.Functions.find_by_name "f" in
              Dominators.compute_dominators kf;
              body_str := pp_to_string Printer.pp_block fd.Cil_types.sbody
          | _ -> ())
        file.Cil_types.globals;
      if contains_sub ~sub:"goto __ret_label;" !body_str then "escaped_ret" else "caught_outer")

let probe_ana_logic_deps kind =
  let c_src =
    match kind with
    | "direct_var" ->
        "int g;\nint f(void) {\n  g = 42;\n  /*@ assert g == 42; */\n  return 0;\n}\n"
    | "tapp_global" ->
        "int g;\n/*@ logic integer rd{L}(integer x) = g + x; */\nint f(void) {\n  g = 42;\n  /*@ assert rd(0) == 42; */\n  return 0;\n}\n"
    | _ -> failwith kind
  in
  with_fresh_project ~name:("ana_ldeps_" ^ kind) ~c_src (fun file ->
      let kf = Globals.Functions.find_by_name "f" in
      let g_vi =
        let rec find = function
          | [] -> failwith "g not found"
          | Cil_types.GVar (vi, _, _) :: _ when vi.Cil_types.vname = "g" -> vi
          | _ :: tl -> find tl
        in
        find file.Cil_types.globals
      in
      let g_base = Base.of_varinfo g_vi in
      let fd = Kernel_function.get_definition kf in
      let found_g = ref false in
      List.iter
        (fun st ->
          let annots = Annotations.code_annot st in
          List.iter
            (fun ca ->
              match ca.Cil_types.annot_content with
              | Cil_types.AAssert (_, tp) -> (
                  let ctx = Logic_deps.mk_ctx_stmt_annot kf st in
                  let zinfo, _ = Logic_deps.from_pred tp.Cil_types.tp_statement ctx in
                  match zinfo with
                  | None -> found_g := true
                  | Some entries ->
                      List.iter
                        (fun e ->
                          if Memory_zone.mem_base g_base e.Logic_deps.zone then
                            found_g := true)
                        entries)
              | _ -> ())
            annots)
        fd.Cil_types.sallstmts;
      if !found_g then "reads_g" else "misses_g")

(* ------------------------------------------------------------------ *)
(* Pillar 3: Printing (Printer, Cil_printer)                           *)
(* ------------------------------------------------------------------ *)

let probe_print_dangling kind =
  let c_src =
    match kind with
    | "plain_if" ->
        "int f(int a) {\n  int x = 0;\n  if (a) { x = 1; } else { x = 2; }\n  return x;\n}\n"
    | "loop_if" ->
        "int f(int a, int n, int d) {\n  int x = 0;\n  if (a) {\n    while (n > 0)\n      if (d) break;\n  } else {\n    x = 2;\n  }\n  return x;\n}\n"
    | _ -> failwith kind
  in
  with_fresh_project ~name:("print_dang_" ^ kind) ~c_src (fun file ->
      let printed = pp_to_string Printer.pp_file file in
      if kind = "loop_if" then
        if (not (contains_sub ~sub:"if (a) {" printed)) && contains_sub ~sub:"while (n > 0)" printed
        then "misbound"
        else "preserved"
      else if contains_sub ~sub:"if (a)" printed && contains_sub ~sub:"else" printed
           && contains_sub ~sub:"x = 1;" printed && contains_sub ~sub:"x = 2;" printed
      then "preserved"
      else "corrupted")

let probe_print_tcast kind =
  let c_src =
    match kind with
    | "int_div" ->
        "/*@ requires b != 0;\n    ensures \\old(a) / \\old(b) == 1; */\nint f(int a, int b) { return a / b; }\n"
    | "real_div" ->
        "/*@ requires b != 0;\n    ensures ((real)\\old(a)) / ((real)\\old(b)) == 1.5; */\ndouble f(int a, int b) { return ((double)a) / b; }\n"
    | _ -> failwith kind
  in
  with_fresh_project ~name:("print_tcast_" ^ kind) ~c_src (fun _file ->
      let kf = Globals.Functions.find_by_name "f" in
      let spec = Annotations.funspec kf in
      let s = pp_to_string Printer.pp_funspec spec in
      if kind = "int_div" then
        if contains_sub ~sub:"/" s && not (contains_sub ~sub:"(real)" s) then "int_div"
        else "unexpected_cast"
      else if contains_sub ~sub:"(real)" s then "cast_kept"
      else "cast_dropped")

let probe_print_asm_esc kind =
  let c_src =
    match kind with
    | "ascii" -> "void f(void) { __asm__(\"nop\"); }\n"
    | "ctrl_bytes" -> "void f(void) { __asm__(\"\\x0b\\x1b\"); }\n"
    | _ -> failwith kind
  in
  with_fresh_project ~name:("print_asm_" ^ kind) ~c_src (fun file ->
      let s = pp_to_string Printer.pp_file file in
      if contains_sub ~sub:"\\011\\027" s then "decimal_corrupt" else "valid_c")

let probe_print_acsl_lbl lbl =
  let c_src =
    let q_lbl = if lbl = "123" then "\"123\"" else lbl in
    Printf.sprintf "void f(int x) {\n  /*@ assert %s: x == x; */\n  (void)x;\n}\n" q_lbl
  in
  with_fresh_project ~name:("print_lbl_" ^ lbl) ~c_src (fun file ->
      let s = pp_to_string Printer.pp_file file in
      if lbl = "123" then
        if contains_sub ~sub:"123: x == x" s && not (contains_sub ~sub:"\"123\":" s)
        then "unquoted_invalid"
        else if contains_sub ~sub:"\"123\":" s then "valid_label"
        else "missing_label"
      else if contains_sub ~sub:(lbl ^ ":") s then "valid_label"
      else "missing_label")

(* ------------------------------------------------------------------ *)
(* Pillars 4-6: Live share/libc funspec inspection via Ast +           *)
(*              Globals.Functions + Annotations.funspec                *)
(* ------------------------------------------------------------------ *)

type libc_specs = {
  sp_memset : string;
  sp_strtod : string;
  sp_imaxdiv : string;
  sp_perror : string;
  sp_frexp : string;
  sp_fmod_dom_assumes : string;
  sp_fmod_nan_assumes : string;
  sp_atan2 : string;
  sp_strftime : string;
  sp_dup : string;
  sp_recv : string;
  sp_msgrcv : string;
  lm_types : (string * string) list;
}

let load_libc_specs () =
  let c_src =
    "#define _POSIX_C_SOURCE 200809L\n"
    ^ "#include <inttypes.h>\n"
    ^ "#include <math.h>\n"
    ^ "#include <stddef.h>\n"
    ^ "#include <stdint.h>\n"
    ^ "#include <stdio.h>\n"
    ^ "#include <stdlib.h>\n"
    ^ "#include <string.h>\n"
    ^ "#include <sys/msg.h>\n"
    ^ "#include <sys/socket.h>\n"
    ^ "#include <time.h>\n"
    ^ "#include <unistd.h>\n"
    ^ "void ksa_libc_anchor(void *p, char *s, char **e, int *ip, struct tm *tm) {\n"
    ^ "  size_t sz = 0; ptrdiff_t pd = 0; intmax_t im = 0; (void)sz; (void)pd; (void)im;\n"
    ^ "  (void)memset(p, 0, 1);\n"
    ^ "  (void)strtod(s, e);\n"
    ^ "  (void)imaxdiv(7, 2);\n"
    ^ "  perror(s);\n"
    ^ "  (void)frexp(2.0, ip);\n"
    ^ "  (void)fmod(5.0, 2.0);\n"
    ^ "  (void)atan2(1.0, 2.0);\n"
    ^ "  (void)strftime(s, 16, \"%Y\", tm);\n"
    ^ "  (void)dup(0);\n"
    ^ "  (void)recv(0, p, 4, 0);\n"
    ^ "  (void)msgrcv(0, p, 4, 0, 0);\n"
    ^ "}\n"
  in
  let path = write_tmp_c c_src in
  let prj = Project.create "ksa_libc_specs" in
  let specs =
    Project.on prj
      (fun () ->
        Kernel.Unicode.off ();
        Kernel.SpecialFloat.set "none";
        File.init_from_c_files [ File.from_filename (Filepath.of_string path) ];
        ignore (Ast.get ());
        let get_spec name =
          let kf = Globals.Functions.find_by_name name in
          let sp = Annotations.funspec kf in
          pp_to_string Printer.pp_funspec sp
        in
        let fmod_spec = Annotations.funspec (Globals.Functions.find_by_name "fmod") in
        let find_bhv bname =
          match
            List.find_opt (fun b -> b.Cil_types.b_name = bname) fmod_spec.Cil_types.spec_behavior
          with
          | Some b ->
              String.concat " ; "
                (List.map (fun ip -> pp_to_string Printer.pp_identified_predicate ip) b.Cil_types.b_assumes)
          | None -> ""
        in
        let find_typedef = Globals.Types.find_type in
        let lm_pairs =
          [ ("none", "d"); ("none", "u"); ("z", "u"); ("t", "d"); ("j", "d");
            ("z", "d"); ("z", "i"); ("t", "u") ]
        in
        let lm_types =
          List.map
            (fun (lm, cv) -> (lm ^ ":" ^ cv, probe_var_lm_type ~find_typedef lm cv))
            lm_pairs
        in
        {
          sp_memset = get_spec "memset";
          sp_strtod = get_spec "strtod";
          sp_imaxdiv = get_spec "imaxdiv";
          sp_perror = get_spec "perror";
          sp_frexp = get_spec "frexp";
          sp_fmod_dom_assumes = find_bhv "domain_error";
          sp_fmod_nan_assumes = find_bhv "nan_argument";
          sp_atan2 = get_spec "atan2";
          sp_strftime = get_spec "strftime";
          sp_dup = get_spec "dup";
          sp_recv = get_spec "recv";
          sp_msgrcv = get_spec "msgrcv";
          lm_types;
        })
      ()
  in
  (try Project.remove ~project:prj () with _ -> ());
  (try Sys.remove path with _ -> ());
  specs

let probe_libc_memset specs byte_s =
  let bv = int_of_string byte_s in
  if bv >= 0 && bv <= 127 then
    if contains_sub ~sub:"memset(" specs.sp_memset || contains_sub ~sub:"ensures" specs.sp_memset
    then "sound"
    else "missing_spec"
  else if contains_sub ~sub:"(unsigned char)" specs.sp_memset then "sound"
  else "unsound"

let probe_libc_strtod specs target =
  match target with
  | "endptr" -> if contains_sub ~sub:"*endptr" specs.sp_strtod then "covered" else "omitted"
  | "errno" -> if contains_sub ~sub:"errno" specs.sp_strtod then "covered" else "omitted"
  | _ -> failwith target

let probe_libc_imaxdiv_perror specs kind =
  match kind with
  | "imax_pos" ->
      if contains_sub ~sub:"denom != 0" specs.sp_imaxdiv then "accepted" else "missing_spec"
  | "imax_zero_neg1" ->
      if contains_sub ~sub:"(-numer) != numer" specs.sp_imaxdiv
         || contains_sub ~sub:"-numer != numer" specs.sp_imaxdiv
      then "rejected"
      else "accepted"
  | "perror_str" ->
      if contains_sub ~sub:"valid_read_string(s)" specs.sp_perror then "accepted" else "missing_spec"
  | "perror_null" ->
      if contains_sub ~sub:"valid_read_string(s)" specs.sp_perror
         && not (contains_sub ~sub:"s == \\null" specs.sp_perror)
      then "rejected"
      else "accepted"
  | _ -> failwith kind

let probe_math_frexp specs sign =
  match sign with
  | "pos" ->
      if contains_sub ~sub:"0.5 <=" specs.sp_frexp && contains_sub ~sub:"< 1.0" specs.sp_frexp
      then "sound"
      else "missing_spec"
  | "neg" ->
      if contains_sub ~sub:"\\abs(\\result)" specs.sp_frexp then "sound" else "unsound"
  | _ -> failwith sign

let probe_math_fmod_atan2 specs kind =
  match kind with
  | "fmod_norm" ->
      let dom_has_zero = contains_sub ~sub:"y == 0" specs.sp_fmod_dom_assumes
                         || contains_sub ~sub:"\\is_infinite(x)" specs.sp_fmod_dom_assumes in
      let nan_has_nan = contains_sub ~sub:"\\is_NaN(x)" specs.sp_fmod_nan_assumes in
      if dom_has_zero && nan_has_nan then "disjoint_1" else "missing_spec"
  | "fmod_nan_zero" ->
      let dom_allows_nan = not (contains_sub ~sub:"!\\is_NaN(x)" specs.sp_fmod_dom_assumes) in
      let nan_matches_nan = contains_sub ~sub:"\\is_NaN(x)" specs.sp_fmod_nan_assumes in
      if dom_allows_nan && nan_matches_nan then "overlap_2" else "disjoint_1"
  | "atan2_errno" ->
      if contains_sub ~sub:"errno" specs.sp_atan2 then "covered" else "omitted"
  | _ -> failwith kind

let probe_posix_strftime_dup specs kind =
  match kind with
  | "strftime_pos" ->
      if contains_sub ~sub:"\\result < \\old(max)" specs.sp_strftime
         || contains_sub ~sub:"\\result < max" specs.sp_strftime
      then "sound"
      else "missing_spec"
  | "strftime_zero" ->
      if (contains_sub ~sub:"\\result < \\old(max)" specs.sp_strftime
          || contains_sub ~sub:"\\result < max" specs.sp_strftime)
         && not (contains_sub ~sub:"max == 0" specs.sp_strftime)
      then "unsound"
      else "sound"
  | "dup_higher" ->
      if contains_sub ~sub:"\\result" specs.sp_dup && contains_sub ~sub:"fildes" specs.sp_dup
      then "sound"
      else "missing_spec"
  | "dup_lower" ->
      if contains_sub ~sub:"\\old(fildes) <= \\result" specs.sp_dup
         || contains_sub ~sub:"\\result >= fildes" specs.sp_dup
         || contains_sub ~sub:"fildes <= \\result" specs.sp_dup
         || contains_sub ~sub:"\\result > fildes" specs.sp_dup
      then "unsound"
      else "sound"
  | _ -> failwith kind

let probe_posix_recv_msgrcv specs kind =
  match kind with
  | "recv_norm" ->
      if contains_sub ~sub:"<= \\old(len)" specs.sp_recv || contains_sub ~sub:"<= len" specs.sp_recv
      then "sound"
      else "missing_spec"
  | "recv_trunc" ->
      if (contains_sub ~sub:"<= \\old(len)" specs.sp_recv
          || contains_sub ~sub:"<= len" specs.sp_recv)
         && not (contains_sub ~sub:"MSG_TRUNC" specs.sp_recv)
      then "unsound"
      else "sound"
  | "msgrcv_mtype" ->
      if contains_sub ~sub:"msgp" specs.sp_msgrcv && contains_sub ~sub:"msgsz" specs.sp_msgrcv
      then "covered"
      else "missing_spec"
  | "msgrcv_mtext" ->
      if contains_sub ~sub:"sizeof(long)" specs.sp_msgrcv then "covered" else "omitted"
  | _ -> failwith kind

(* ------------------------------------------------------------------ *)
(* Main hook                                                           *)
(* ------------------------------------------------------------------ *)

let () =
  Boot.Main.extend (fun () ->
      ignore (Ast.get ());
      let specs = load_libc_specs () in
      let r_var_scanf_dir = ref []
      and r_var_lm_type = ref []
      and r_var_static_str = ref []
      and r_ana_undef_seq = ref []
      and r_ana_bitutils = ref []
      and r_ana_exn_disp = ref []
      and r_ana_logic_deps = ref []
      and r_print_dangling = ref []
      and r_print_tcast = ref []
      and r_print_asm_esc = ref []
      and r_print_acsl_lbl = ref []
      and r_libc_memset = ref []
      and r_libc_strtod = ref []
      and r_libc_imaxdiv_perror = ref []
      and r_math_frexp = ref []
      and r_math_fmod_atan2 = ref []
      and r_posix_strftime_dup = ref []
      and r_posix_recv_msgrcv = ref [] in
      let add r line v = r := Printf.sprintf "[%s,%s]" (q line) (q v) :: !r in
      let ic = open_in in_file in
      (try
         while true do
           let line = input_line ic in
           match String.split_on_char ' ' line with
           | [ "VAR_SCANF_DIR"; _tag; sp ] -> add r_var_scanf_dir line (probe_var_scanf_dir sp)
           | [ "VAR_LM_TYPE"; _tag; lm; cv ] ->
               let ans =
                 try List.assoc (lm ^ ":" ^ cv) specs.lm_types
                 with Not_found -> "err"
               in
               add r_var_lm_type line ans
           | [ "VAR_STATIC_STR"; _tag; ic ] -> add r_var_static_str line (probe_var_static_str ic)
           | [ "ANA_UNDEF_SEQ"; _tag; k ] -> add r_ana_undef_seq line (probe_ana_undef_seq k)
           | [ "ANA_BITUTILS"; _tag; k ] -> add r_ana_bitutils line (probe_ana_bitutils k)
           | [ "ANA_EXN_DISP"; _tag; k ] -> add r_ana_exn_disp line (probe_ana_exn_disp k)
           | [ "ANA_LOGIC_DEPS"; _tag; k ] -> add r_ana_logic_deps line (probe_ana_logic_deps k)
           | [ "PRINT_DANGLING"; _tag; k ] -> add r_print_dangling line (probe_print_dangling k)
           | [ "PRINT_TCAST"; _tag; k ] -> add r_print_tcast line (probe_print_tcast k)
           | [ "PRINT_ASM_ESC"; _tag; k ] -> add r_print_asm_esc line (probe_print_asm_esc k)
           | [ "PRINT_ACSL_LBL"; _tag; lbl ] -> add r_print_acsl_lbl line (probe_print_acsl_lbl lbl)
           | [ "LIBC_MEMSET"; _tag; bv ] -> add r_libc_memset line (probe_libc_memset specs bv)
           | [ "LIBC_STRTOD"; _tag; tgt ] -> add r_libc_strtod line (probe_libc_strtod specs tgt)
           | [ "LIBC_IMAXDIV_PERROR"; _tag; k ] -> add r_libc_imaxdiv_perror line (probe_libc_imaxdiv_perror specs k)
           | [ "MATH_FREXP"; _tag; s ] -> add r_math_frexp line (probe_math_frexp specs s)
           | [ "MATH_FMOD_ATAN2"; _tag; k ] -> add r_math_fmod_atan2 line (probe_math_fmod_atan2 specs k)
           | [ "POSIX_STRFTIME_DUP"; _tag; k ] -> add r_posix_strftime_dup line (probe_posix_strftime_dup specs k)
           | [ "POSIX_RECV_MSGRCV"; _tag; k ] -> add r_posix_recv_msgrcv line (probe_posix_recv_msgrcv specs k)
           | _ -> ()
         done
       with End_of_file -> close_in ic);
      let jlist r = "[" ^ String.concat "," (List.rev !r) ^ "]" in
      let entries =
        [
          ("var_scanf_dir", r_var_scanf_dir);
          ("var_lm_type", r_var_lm_type);
          ("var_static_str", r_var_static_str);
          ("ana_undef_seq", r_ana_undef_seq);
          ("ana_bitutils", r_ana_bitutils);
          ("ana_exn_disp", r_ana_exn_disp);
          ("ana_logic_deps", r_ana_logic_deps);
          ("print_dangling", r_print_dangling);
          ("print_tcast", r_print_tcast);
          ("print_asm_esc", r_print_asm_esc);
          ("print_acsl_lbl", r_print_acsl_lbl);
          ("libc_memset", r_libc_memset);
          ("libc_strtod", r_libc_strtod);
          ("libc_imaxdiv_perror", r_libc_imaxdiv_perror);
          ("math_frexp", r_math_frexp);
          ("math_fmod_atan2", r_math_fmod_atan2);
          ("posix_strftime_dup", r_posix_strftime_dup);
          ("posix_recv_msgrcv", r_posix_recv_msgrcv);
        ]
      in
      let total = List.fold_left (fun acc (_, r) -> acc + List.length !r) 0 entries in
      let oc = open_out out_file in
      Printf.fprintf oc "{%s}\n"
        (String.concat "," (List.map (fun (k, r) -> q k ^ ":" ^ jlist r) entries));
      close_out oc;
      Printf.printf "[diff-D] live kernel probe: %d cases across 18 families (all 6 pillars) written to %s\n"
        total out_file)
