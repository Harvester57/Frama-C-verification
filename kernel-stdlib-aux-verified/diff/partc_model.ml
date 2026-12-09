(* Part C model side: evaluates every seeded KernelStdlibAux_core assertion in
   partc_corpus.txt using the extracted Kernel_stdlib_aux_core_rocq operations.
   Produces verified verdict (ver), combined upstream verdict (up_all), and
   single-defect ablation verdicts (up_var01, up_var02, up_ana01, up_print01,
   up_core07, up_math01, up_math05, up_posix01, up_posix02) per program.
   Prints one JSON line per program. *)

module BigZ = Z
open Kernel_stdlib_aux_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string

let bs s = List.init (String.length s) (fun i -> z (Char.code s.[i]))

let f64_dbl_max = zs "9218868437227405311"

let f64_pow2_bits ~neg k =
  let sign = if neg then BigZ.shift_left BigZ.one 63 else BigZ.zero in
  let exp = BigZ.shift_left (z (1023 + k)) 52 in
  BigZ.logor sign exp

type flags = {
  var01 : bool;
  var02 : bool;
  ana01 : bool;
  print01 : bool;
  core07 : bool;
  math01 : bool;
  math05 : bool;
  posix01 : bool;
  posix02 : bool;
}

let all_off =
  {
    var01 = false;
    var02 = false;
    ana01 = false;
    print01 = false;
    core07 = false;
    math01 = false;
    math05 = false;
    posix01 = false;
    posix02 = false;
  }

let all_on =
  {
    var01 = true;
    var02 = true;
    ana01 = true;
    print01 = true;
    core07 = true;
    math01 = true;
    math05 = true;
    posix01 = true;
    posix02 = true;
  }

let eval_line fl toks =
  match toks with
  | [ "VAR_SCANSET"; word; sentinel_s ] ->
      let sentinel = int_of_string sentinel_s in
      let spec =
        {
          ss_suppress = false;
          ss_width = None;
          ss_lm = LMNone;
          ss_conv = SC_brackets (bs "a-z");
        }
      in
      let dir =
        if fl.var01 then api_var_scanf_arg_dir_upstream spec
        else api_var_scanf_arg_dir spec
      in
      let buf1_after =
        match dir with
        | ArgOutArray -> Char.code word.[1]
        | _ -> sentinel
      in
      buf1_after = sentinel
  | [ "VAR_MUTFMT"; init_s; target_s ] ->
      let init_v = zs init_s and target_v = zs target_s in
      let gfv =
        {
          gfv_qual = { cq_const = false; cq_volatile = false };
          gfv_init = Some (bs "abcd");
        }
      in
      let specialized =
        if fl.var02 then api_var_static_string_upstream gfv
        else api_var_static_string gfv
      in
      let x_after =
        match specialized with
        | Some _ -> init_v
        | None -> target_v
      in
      BigZ.equal x_after init_v
  | [ "VAR_SINGLE_C"; sentinel_s; expected_s ] ->
      let spec =
        {
          ss_suppress = false;
          ss_width = None;
          ss_lm = LMNone;
          ss_conv = SC_c;
        }
      in
      let dir = api_var_scanf_arg_dir spec in
      let buf1_after =
        match dir with
        | ArgOut -> zs sentinel_s
        | _ -> BigZ.zero
      in
      BigZ.equal buf1_after (zs expected_s)
  | [ "VAR_VASTART"; a_s; b_s; rhs_s ] ->
      let p1 = api_var_default_arg_promote (VTInt CIKSChar) in
      let p2 = api_var_default_arg_promote (VTInt CIKUChar) in
      let promo_ok = p1 = VTInt CIKInt && p2 = VTInt CIKInt in
      promo_ok && BigZ.equal (BigZ.add (zs a_s) (zs b_s)) (zs rhs_s)
  | [ "ANA_VLA_SWITCH"; _n_vla; base_s; delta_s ] ->
      let base = zs base_s and delta = zs delta_s in
      let prog =
        [
          { st_id = z 1; st_labels = [ LCase (z 1) ]; st_kind = SKAssign (z 42) };
          { st_id = z 2; st_labels = [ LDefault ]; st_kind = SKJump (z 99) };
          { st_id = z 3; st_labels = []; st_kind = SKAssign (z 1) };
        ]
      in
      let cases = [ z 1; z 2 ] in
      let p', cases' =
        if fl.ana01 then api_ana_expand_destructors_upstream prog cases (z 2) (z 10) (z 100)
        else api_ana_expand_destructors prog cases (z 2) (z 10) (z 100)
      in
      let tgt = api_ana_switch_dispatch p' cases' (z 3) (z 0) in
      let res = if BigZ.equal tgt (z 3) then BigZ.add base delta else base in
      BigZ.equal res (BigZ.add base delta)
  | [ "ANA_ARR_SWITCH"; base_s; _delta_s; rhs_s ] ->
      let base = zs base_s in
      let prog =
        [
          { st_id = z 1; st_labels = [ LCase (z 1) ]; st_kind = SKAssign (z 42) };
          { st_id = z 2; st_labels = [ LDefault ]; st_kind = SKJump (z 99) };
          { st_id = z 3; st_labels = []; st_kind = SKAssign (z 1) };
        ]
      in
      let tgt = api_ana_switch_dispatch prog [ z 1; z 2 ] (z 3) (z 0) in
      let res = if BigZ.equal tgt (z 2) then base else BigZ.add base (z 1) in
      BigZ.equal res (zs rhs_s)
  | [ "ANA_SEQ_FIELD"; k1_s; k2_s; rhs_s ] ->
      let a = zs k1_s and b = zs k2_s in
      let ok_fc =
        api_ana_filecheck_stmt
          [ (z 1, FCInt CIKInt); (z 2, FCInt CIKInt) ]
          (FCInt CIKInt)
          (FCSSeq
             ( FCSAssign (z 1, FCEConst (CIKInt, a)),
               FCSReturn (Some (FCEAdd (FCEVar (z 1), FCEConst (CIKInt, b)))) ))
      in
      ok_fc && BigZ.equal (BigZ.add a b) (zs rhs_s)
  | [ "ANA_STRUCT_ALIGN"; rhs_s ] ->
      let sz, al = api_ana_struct_size_aligned [ (z 1, z 1); (z 4, z 4) ] in
      BigZ.equal sz (z 8) && BigZ.equal al (zs rhs_s)
  | [ "PRINT_DANGLING"; k_s; rhs_s ] ->
      let kv = zs k_s and rhs = zs rhs_s in
      let inner_if = CSIf (z 3, CBCons (CSBreak, CBNil), CBNil) in
      let loop_s = CSLoop (false, z 2, CBCons (inner_if, CBNil)) in
      let outer_if =
        CSIf (z 1, CBCons (loop_s, CBNil), CBCons (CSAssign kv, CBNil))
      in
      let toks =
        if fl.print01 then api_print_c_stmt_upstream outer_if
        else api_print_c_stmt outer_if
      in
      let res =
        match api_parse_c_stmt toks with
        | KOk (CSIf (_, _, CBCons (CSAssign v, _))) -> v
        | _ -> BigZ.zero
      in
      BigZ.equal res rhs
  | [ "PRINT_BYTE_ESC"; b_s; rhs_s ] ->
      let bv = zs b_s and rhs = zs rhs_s in
      let enc = api_encode_c_string [ bv ] in
      (match api_decode_c_string enc with
      | KOk [ v ] -> BigZ.equal v rhs
      | _ -> false)
  | [ "PRINT_REAL_DIV"; num_s; want_s ] ->
      let nv = zs num_s in
      let t = LTBin (LBDiv, LTCoerce (LTReal, LTVar (z 0, LTInt)), LTConst (z 2)) in
      let toks = api_print_lterm false t in
      (match api_parse_lterm [ (z 0, LTInt) ] toks with
      | KOk t' ->
          let rn, rd = api_eval_lterm [ (z 0, nv) ] t' in
          let expected_n, expected_d =
            if want_s = "1" then (nv, z 2)
            else (BigZ.div nv (z 2), BigZ.one)
          in
          BigZ.equal (BigZ.mul rn expected_d) (BigZ.mul expected_n rd)
      | KErr _ -> false)
  | [ "CORE_STRCASECMP"; c1_s; c2_s ] ->
      let c1 = [ zs c1_s ] and c2 = [ zs c2_s ] in
      let cmp =
        if fl.core07 then api_libc_strcasecmp_upstream c1 c2
        else api_libc_strcasecmp c1 c2
      in
      BigZ.gt cmp BigZ.zero
  | [ "CORE_ISBLANK"; code_s ] ->
      let code = zs code_s in
      let b =
        if fl.core07 then api_libc_isblank_upstream code
        else api_libc_isblank code
      in
      not (BigZ.equal b BigZ.zero)
  | [ "CORE_MEMSET_ASCII"; byte_s; rhs_s ] ->
      let bv = zs byte_s and rhs = zs rhs_s in
      let buf = api_libc_memset 4 bv in
      api_libc_memset_post buf bv
      &&
      (match buf with
      | b0 :: _ -> BigZ.equal b0 rhs
      | [] -> false)
  | [ "CORE_IMAXDIV"; num_s; den_s; rhs_s ] ->
      let n = zs num_s and d = zs den_s and rhs = zs rhs_s in
      api_libc_imaxdiv_pre n d
      &&
      (match api_libc_imaxdiv_exec n d with
      | KOk (q, _) -> BigZ.equal q rhs
      | KErr _ -> false)
  | [ "MATH_FREXP_NEG"; k_s ] ->
      let k = int_of_string k_s in
      let x_bits = f64_pow2_bits ~neg:true k in
      let r_bits = fst (api_math_frexp_b64_normal_bits x_bits) in
      if fl.math01 then
        (* Upstream contract asserts 0.5 <= \result without \abs, rejecting the
           actual negative mantissa r_bits and proving r >= 0.5 vacuously. *)
        not (api_math_frexp_check_post_upstream x_bits r_bits)
      else
        (* Verified contract accepts negative r_bits (-0.5), so r >= 0.5 is false. *)
        (not (api_math_frexp_check_post x_bits r_bits))
  | [ "MATH_FINITE_DBLMAX" ] ->
      let fin =
        if fl.math05 then api_math_finite_double_upstream f64_dbl_max
        else api_math_finite_double f64_dbl_max
      in
      not fin
  | [ "MATH_FREXP_POS"; k_s; want_s ] ->
      let k = int_of_string k_s in
      let x_bits = f64_pow2_bits ~neg:false k in
      let r_bits = fst (api_math_frexp_b64_normal_bits x_bits) in
      let ok_range = api_math_frexp_check_post x_bits r_bits in
      if want_s = "1" then ok_range else not ok_range
  | [ "MATH_SQRT_EXACT"; k_s; rhs_s ] ->
      let kv = zs k_s and rhs = zs rhs_s in
      let exact = api_math_sqrt_exact_eq_upstream (BigZ.mul kv kv) BigZ.one rhs BigZ.one in
      api_math_sqrt_rounded_post exact exact
  | [ "POSIX_RECV_TRUNC"; pay_s; buf_s ] ->
      let pay = zs pay_s and bsz = zs buf_s in
      if fl.posix02 then
        (* Upstream post rejects pay > bsz even under MSG_TRUNC, so Eva proves n <= bsz. *)
        not (api_posix_recv_post_upstream bsz mSG_TRUNC pay bsz)
      else
        (* Verified post allows pay > bsz under MSG_TRUNC, so n <= bsz is false. *)
        (not (api_posix_recv_post bsz mSG_TRUNC pay bsz))
  | [ "POSIX_CLOCK_BAD"; bad_s ] ->
      let cid = zs bad_s in
      if fl.posix01 then
        api_posix_clock_gettime_post_upstream cid eINVAL
      else
        api_posix_clock_gettime_post cid eINVAL eINVAL
  | [ "POSIX_STRFTIME"; _yr_s; want_s ] ->
      let in_bounds = api_posix_strftime_post (z 16) (z 4) in
      if want_s = "1" then in_bounds else not in_bounds
  | [ "POSIX_RECV_NORM"; pay_s; buf_s; want_s ] ->
      let pay = zs pay_s and bsz = zs buf_s in
      let in_bounds = api_posix_recv_post bsz BigZ.zero pay pay in
      if want_s = "1" then in_bounds else not in_bounds
  | _ -> failwith ("unrecognized Part C corpus line: " ^ String.concat " " toks)

let () =
  let file = Sys.argv.(1) in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | name :: toks when name <> "" ->
           let ver = eval_line all_off toks in
           let up_all = eval_line all_on toks in
           let up_var01 = eval_line { all_off with var01 = true } toks in
           let up_var02 = eval_line { all_off with var02 = true } toks in
           let up_ana01 = eval_line { all_off with ana01 = true } toks in
           let up_print01 = eval_line { all_off with print01 = true } toks in
           let up_core07 = eval_line { all_off with core07 = true } toks in
           let up_math01 = eval_line { all_off with math01 = true } toks in
           let up_math05 = eval_line { all_off with math05 = true } toks in
           let up_posix01 = eval_line { all_off with posix01 = true } toks in
           let up_posix02 = eval_line { all_off with posix02 = true } toks in
           Printf.printf
             "{\"name\":\"%s\",\"ver\":%b,\"up_all\":%b,\"up_var01\":%b,\"up_var02\":%b,\"up_ana01\":%b,\"up_print01\":%b,\"up_core07\":%b,\"up_math01\":%b,\"up_math05\":%b,\"up_posix01\":%b,\"up_posix02\":%b}\n"
             name ver up_all up_var01 up_var02 up_ana01 up_print01 up_core07 up_math01 up_math05
             up_posix01 up_posix02
       | _ -> ()
     done
   with End_of_file -> close_in ic)
