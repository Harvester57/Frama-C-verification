(* Part D: Direct OCaml API probe linking against Frama-C 34.0~beta's live
   `qed` and `frama-c-wp.core` packages alongside extracted `Wp_qed_core_rocq`.

   Compiled as a Frama-C `.cmxs` module and loaded with `frama-c -load-module`.
   Directly invokes live Qed/WP OCaml APIs to:
     1. Reproduce internal Qed.Term / Wp.Cint / Wp.Cfloat / Wp.MemAddr defects
        (including internal Qed bugs not directly reachable from CLI syntax).
     2. Run 1,200+ seeded randomized direct comparisons between live Frama-C
        Qed/WP simplifiers and our extracted `Wp_qed_core_rocq`.

   Writes JSON report to `DIFF_UPSTREAM_OUT`. *)

module E = Wp_qed_core_rocq
module Lang = Wp.Lang
module F = Wp.Lang.F
module Cint = Wp.Cint
module Cfloat = Wp.Cfloat
module Ctypes = Wp.Ctypes
module MemAddr = Wp__MemAddr
module Factory = Wp.Factory
module WpContext = Wp.WpContext
module LogicBuiltins = Wp.LogicBuiltins

let getenv_int name default =
  match Sys.getenv_opt name with
  | Some s -> (try int_of_string s with _ -> default)
  | None -> default

let seed = getenv_int "DIFF_SEED" 42
let rng = Random.State.make [| seed |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rbool () = Random.State.bool rng
let z_of_int = Z.of_int

(* ------------------------------------------------------------------ *)
(* Minimal JSON serializer                                            *)
(* ------------------------------------------------------------------ *)

let json_str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c ->
    match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | '\n' -> Buffer.add_string b "\\n"
    | '\r' -> Buffer.add_string b "\\r"
    | '\t' -> Buffer.add_string b "\\t"
    | c when Char.code c < 32 ->
        Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c
  ) s;
  Buffer.add_char b '"';
  Buffer.contents b

let json_obj fields =
  "{" ^ String.concat ", " (List.map (fun (k, v) -> json_str k ^ ": " ^ v) fields) ^ "}"

let json_list xs = "[" ^ String.concat ", " xs ^ "]"
let json_int = string_of_int
let json_bool b = if b then "true" else "false"

let term_str t = Format.asprintf "%a" F.pp_term t
let pred_str p = Format.asprintf "%a" F.pp_pred p

let extract_z_opt (t : F.term) : Z.t option =
  match F.repr t with
  | Qed.Logic.Kint k -> Some k
  | _ -> None

let term_eq a b = F.equal a b
let pred_eq a b = F.equal (F.e_prop a) (F.e_prop b)
let subst_var v e t = F.QED.e_subst_var v e t

let extract_bool_opt (t : F.term) : bool option =
  if term_eq t F.e_true then Some true
  else if term_eq t F.e_false then Some false
  else None

let extract_pred_opt (p : F.pred) : bool option =
  if pred_eq p F.p_true then Some true
  else if pred_eq p F.p_false then Some false
  else None

(* ------------------------------------------------------------------ *)
(* Part D.1: Direct live OCaml API defect probes                      *)
(* ------------------------------------------------------------------ *)

type api_defect = {
  id : string;
  subsystem : string;
  failure_class : string;
  reproduced : bool;
  detail : string;
}

let probe_api_defects () : api_defect list =
  let defs = ref [] in
  let add id subsystem failure_class reproduced detail =
    defs := { id; subsystem; failure_class; reproduced; detail } :: !defs
  in

  (* 1. bug_qed_acst_aset_eq: e_eq (e_set m 5 0) (e_const Int 0) *)
  Lang.local (fun () ->
    let m_var = Lang.freshvar ~basename:"m" (Lang.t_array Lang.t_int) in
    let m = F.e_var m_var in
    let zero = F.e_int 0 in
    let five = F.e_int 5 in
    let acst0 = F.e_const Lang.t_int zero in
    let lhs = F.e_set m five zero in
    let eq_rw = F.e_eq lhs acst0 in
    let m_val = F.e_set acst0 five (F.e_int 1) in
    let direct = F.e_eq (F.e_set m_val five zero) acst0 in
    let after_subst = subst_var m_var m_val eq_rw in
    let direct_true = term_eq direct F.e_true in
    let subst_false = term_eq after_subst F.e_false in
    let repro = direct_true && subst_false in
    add "bug_qed_acst_aset_eq" "QedCore" "soundness" repro
      (Printf.sprintf "rewritten=%s; direct(m_val)=%s; subst(rewritten,m_val)=%s"
         (term_str eq_rw) (term_str direct) (term_str after_subst))
  ) ();

  (* 2. bug_qed_consequence_or_imply: consequence on Or and Imply *)
  Lang.local (fun () ->
    let a = F.e_var (Lang.freshvar ~basename:"a" Lang.t_bool) in
    let b = F.e_var (Lang.freshvar ~basename:"b" Lang.t_bool) in
    let c = F.e_var (Lang.freshvar ~basename:"c" Lang.t_bool) in
    let h_and = F.e_and [a; b] in
    let p_or = F.e_or [a; b] in
    let r_or = F.QED.consequence h_and p_or in
    let r_or2 = F.QED.consequence a (F.e_or [F.e_not a; b]) in
    let p_imp = F.e_imply [F.e_not a; b] c in
    let r_imp = F.QED.consequence a p_imp in
    let repro_or = term_eq r_or F.e_false || term_eq r_or2 F.e_false in
    let repro_imp = term_eq r_imp F.e_false in
    let repro = repro_or || repro_imp in
    add "bug_qed_consequence_or_imply" "QedCore" "soundness" repro
      (Printf.sprintf "conseq(a&&b, a||b)=%s; conseq(a, !a||b)=%s; conseq(a, (!a&&b)=>c)=%s"
         (term_str r_or) (term_str r_or2) (term_str r_imp))
  ) ();

  (* 3. bug_qed_acst_subst_alpha: lc_alpha/rebuild/e_forall skipping Acst *)
  Lang.local (fun () ->
    let x = Lang.freshvar ~basename:"x" Lang.t_int in
    let acst_x = F.e_const Lang.t_int (F.e_var x) in
    let acst_0 = F.e_const Lang.t_int (F.e_int 0) in
    let body = F.e_eq acst_x acst_0 in
    let q = F.QED.e_forall [x] body in
    (* Also test alpha-freshening via F.QED.e_subst_var *)
    let sub_42 = subst_var x (F.e_int 42) acst_x in
    let sub_ok = term_eq sub_42 (F.e_const Lang.t_int (F.e_int 42)) in
    let q_has_free_x = F.Vars.mem x (F.vars q) in
    let q_closed = F.QED.lc_closed q in
    (* Also check alpha-renaming via e_bind + e_unbind *)
    let y = Lang.freshvar ~basename:"y" Lang.t_int in
    let q_eq_self =
      match F.repr q with
      | Qed.Logic.Bind (_, _, lc) ->
          let opened = F.QED.e_unbind y lc in
          (* If lc_alpha skipped Acst, x is still inside opened instead of y! *)
          F.Vars.mem x (F.vars opened)
      | _ -> false
    in
    let repro = (not sub_ok) || q_has_free_x || (not q_closed) || q_eq_self in
    add "bug_qed_acst_subst_alpha" "QedCore" "soundness" repro
      (Printf.sprintf "sub_42=%s (ok=%b); forall_free_x=%b; lc_closed=%b; unbind_left_x=%b"
         (term_str sub_42) sub_ok q_has_free_x q_closed q_eq_self)
  ) ();

  (* 4. bug_cint_bittest_neg_k: bit_test (lsr x 1) (-1) vs bit_test 2 (-1) *)
  Lang.local (fun () ->
    let x_var = Lang.freshvar ~basename:"x" Lang.t_int in
    let x = F.e_var x_var in
    let p_lsr = Cint.bit_test (Cint.l_lsr x (F.e_int 1)) (F.e_int (-1)) in
    let p_lsr_at5 = F.p_bool (subst_var x_var (F.e_int 5) (F.e_prop p_lsr)) in
    let p_pow2 = Cint.bit_test (F.e_int 2) (F.e_int (-1)) in
    let lsr_5_1 = Cint.l_lsr (F.e_int 5) (F.e_int 1) in
    let repro =
      term_eq lsr_5_1 (F.e_int 2)
      && pred_eq p_lsr_at5 F.p_true
      && pred_eq p_pow2 F.p_false
    in
    add "bug_cint_bittest_neg_k" "WpBitwise" "soundness" repro
      (Printf.sprintf "lsr(5,1)=%s; bit_test(lsr(x,1),-1)=%s; at_5=%s; bit_test(2,-1)=%s"
         (term_str lsr_5_1) (pred_str p_lsr) (pred_str p_lsr_at5) (pred_str p_pow2))
  ) ();

  (* 5. bug_cint_lsl_cmp_nonzero: ((1 | x) << 1) <= ((1 | x) << 2) -> True *)
  Lang.local (fun () ->
    let x_var = Lang.freshvar ~basename:"x" Lang.t_int in
    let x = F.e_var x_var in
    let a = Cint.l_or (F.e_int 1) x in
    let p = F.p_leq (Cint.l_lsl a (F.e_int 1)) (Cint.l_lsl a (F.e_int 2)) in
    let a_neg1 = Cint.l_or (F.e_int 1) (F.e_int (-2)) in
    let p_neg1 = F.p_leq (Cint.l_lsl a_neg1 (F.e_int 1)) (Cint.l_lsl a_neg1 (F.e_int 2)) in
    let repro = pred_eq p F.p_true && pred_eq p_neg1 F.p_false in
    add "bug_cint_lsl_cmp_nonzero" "WpBitwise" "soundness" repro
      (Printf.sprintf "symbolic=%s; concrete(x=-2,a=%s)=%s"
         (pred_str p) (term_str a_neg1) (pred_str p_neg1))
  ) ();

  (* 6. bug_cint_lsl_cst_unconstrained_shift: (1 << k) == 0 -> False *)
  Lang.local (fun () ->
    let k = F.e_var (Lang.freshvar ~basename:"k" Lang.t_int) in
    let p = F.p_equal (Cint.l_lsl (F.e_int 1) k) (F.e_int 0) in
    let repro = pred_eq p F.p_false in
    add "bug_cint_lsl_cst_unconstrained_shift" "WpBitwise" "soundness" repro
      (Printf.sprintf "eq(lsl(1,k),0)=%s" (pred_str p))
  ) ();

  (* 7. bug_cint_shift_overflow_crash: l_lsl 1 (2^62) raises Z.Overflow *)
  Lang.local (fun () ->
    let big = F.e_zint (Z.shift_left Z.one 62) in
    let crashed, detail =
      try
        let t = Cint.l_lsl (F.e_int 1) big in
        (false, "no_exception: " ^ term_str t)
      with Z.Overflow ->
        (true, "raised Z.Overflow")
    in
    add "bug_cint_shift_overflow_crash" "WpBitwise" "crash" crashed detail
  ) ();

  (* 8. bug_cfloat_neg_zero_fold: -0.0f collapsed to +0.0f *)
  Lang.local (fun () ->
    let pz = Cfloat.code_lit Ctypes.Float32 0.0 (Some "0.0f") in
    let nz = Cfloat.code_lit Ctypes.Float32 (-0.0) (Some "-0.0f") in
    let neg_pz = Cfloat.fopp Ctypes.Float32 pz in
    let mul_nz = Cfloat.fmul Ctypes.Float32
        (Cfloat.code_lit Ctypes.Float32 (-1.0) (Some "-1.0f")) pz in
    let eq_lit = term_eq nz pz in
    let eq_neg = term_eq neg_pz pz in
    let eq_mul = term_eq mul_nz pz in
    let repro = eq_lit || eq_neg || eq_mul in
    add "bug_cfloat_neg_zero_fold" "WpFloat" "soundness" repro
      (Printf.sprintf "lit(-0.0)==+0.0:%b; fopp(+0.0)==+0.0:%b; fmul(-1,+0.0)==+0.0:%b"
         eq_lit eq_neg eq_mul)
  ) ();

  (* 9. bug_cfloat_round_of_real_uncond: to_f32(of_f32(x)) -> x unconditionally *)
  Lang.local (fun () ->
    let fx = F.e_var (Lang.freshvar ~basename:"fx" (Cfloat.ftau Ctypes.Float32)) in
    let r = Cfloat.float_of_real Ctypes.Float32 (Cfloat.real_of_float Ctypes.Float32 fx) in
    let repro = term_eq r fx in
    add "bug_cfloat_round_of_real_uncond" "WpFloat" "soundness" repro
      (Printf.sprintf "to_f32(of_f32(fx))=%s (equal_to_fx=%b)" (term_str r) repro)
  ) ();

  (* 10. bug_memaddr_int_of_addr_trunc: int_of_addr(addr_of_int(2^32)) -> 2^32 *)
  Lang.local (fun () ->
    let big = F.e_zint (Z.shift_left Z.one 32) in
    let rt = MemAddr.int_of_addr (MemAddr.addr_of_int big) in
    let repro = term_eq rt big in
    add "bug_memaddr_int_of_addr_trunc" "WpMemory" "soundness" repro
      (Printf.sprintf "int_of_addr(addr_of_int(2^32))=%s (untruncated=%b)" (term_str rt) repro)
  ) ();

  List.rev !defs

(* ------------------------------------------------------------------ *)
(* Part D.2: 1,200+ randomized direct comparisons Qed/WP vs Extracted *)
(* ------------------------------------------------------------------ *)

let all_cints : (Ctypes.c_int * E.cint) list = [
  (Ctypes.CBool, E.CBool);
  (Ctypes.UInt8, E.UInt8);
  (Ctypes.SInt8, E.SInt8);
  (Ctypes.UInt16, E.UInt16);
  (Ctypes.SInt16, E.SInt16);
  (Ctypes.UInt32, E.UInt32);
  (Ctypes.SInt32, E.SInt32);
  (Ctypes.UInt64, E.UInt64);
  (Ctypes.SInt64, E.SInt64);
  (Ctypes.UInt128, E.UInt128);
  (Ctypes.SInt128, E.SInt128);
]

let eval_qbool_const (b : E.qbool) : bool option =
  match b with
  | E.QBTrue -> Some true
  | E.QBFalse -> Some false
  | _ -> None

let eval_qint_const (q : E.qint) : Z.t option =
  match q with
  | E.QIKint k -> Some k
  | _ -> None

let run_direct_comparisons () =
  let comparisons = ref 0 in
  let mismatches = ref [] in
  let check name ok =
    incr comparisons;
    if not ok && List.length !mismatches < 25 then
      mismatches := name :: !mismatches
  in

  (* Group 1: 300 boolean normalization comparisons *)
  for _ = 1 to 60 do
    let b1 = rbool () and b2 = rbool () and b3 = rbool () in
    let qb1 = if b1 then E.QBTrue else E.QBFalse in
    let qb2 = if b2 then E.QBTrue else E.QBFalse in
    let qb3 = if b3 then E.QBTrue else E.QBFalse in
    let fb1 = if b1 then F.e_true else F.e_false in
    let fb2 = if b2 then F.e_true else F.e_false in
    let fb3 = if b3 then F.e_true else F.e_false in
    check "qed_not" (eval_qbool_const (E.api_qed_not qb1) = extract_bool_opt (F.e_not fb1));
    check "qed_and" (eval_qbool_const (E.api_qed_and qb1 qb2) = extract_bool_opt (F.e_and [fb1; fb2]));
    check "qed_or" (eval_qbool_const (E.api_qed_or qb1 qb2) = extract_bool_opt (F.e_or [fb1; fb2]));
    check "qed_imply" (eval_qbool_const (E.api_qed_imply qb1 qb2) = extract_bool_opt (F.e_imply [fb1] fb2));
    check "qed_if" (eval_qbool_const (E.api_qed_if qb1 qb2 qb3) = extract_bool_opt (F.e_if fb1 fb2 fb3))
  done;

  (* Group 2: 330 integer arithmetic & Cint.convert comparisons *)
  for _ = 1 to 55 do
    let a = rint (-50000) 50000 in
    let b = let v = rint (-200) 200 in if v = 0 then 7 else v in
    let za = z_of_int a and zb = z_of_int b in
    let fa = F.e_zint za and fb = F.e_zint zb in
    check "qed_add" (eval_qint_const (E.api_qed_add (E.QIKint za) (E.QIKint zb)) = extract_z_opt (F.e_add fa fb));
    check "qed_sub" (eval_qint_const (E.api_qed_sub (E.QIKint za) (E.QIKint zb)) = extract_z_opt (F.e_sub fa fb));
    check "qed_mul" (eval_qint_const (E.api_qed_mul (E.QIKint za) (E.QIKint zb)) = extract_z_opt (F.e_mul fa fb));
    check "qed_div" (eval_qint_const (E.api_qed_div (E.QIKint za) (E.QIKint zb)) = extract_z_opt (F.e_div fa fb));
    check "qed_mod" (eval_qint_const (E.api_qed_mod (E.QIKint za) (E.QIKint zb)) = extract_z_opt (F.e_mod fa fb));
    let (fc_ci, e_ci) = List.nth all_cints (rint 0 (List.length all_cints - 1)) in
    check "cint_convert" (Some (E.api_to_cint e_ci za) = extract_z_opt (Cint.convert fc_ci fa))
  done;

  (* Group 3: 360 bitwise & safe shift comparisons *)
  for _ = 1 to 60 do
    let a = rint (-100000) 100000 in
    let b = rint (-100000) 100000 in
    let sh = rint 0 20 in
    let za = z_of_int a and zb = z_of_int b and zsh = z_of_int sh in
    let fa = F.e_zint za and fb = F.e_zint zb and fsh = F.e_zint zsh in
    check "bw_lnot" (Some (E.api_z_lnot za) = extract_z_opt (Cint.l_not fa));
    check "bw_land" (Some (E.api_z_land za zb) = extract_z_opt (Cint.l_and fa fb));
    check "bw_lor" (Some (E.api_z_lor za zb) = extract_z_opt (Cint.l_or fa fb));
    check "bw_lxor" (Some (E.api_z_lxor za zb) = extract_z_opt (Cint.l_xor fa fb));
    check "bw_lsl" (E.api_smp_shift_lsl za zsh = extract_z_opt (Cint.l_lsl fa fsh));
    check "bw_lsr" (E.api_smp_shift_lsr za zsh = extract_z_opt (Cint.l_lsr fa fsh))
  done;

  (* Group 4: 300 MemAddr shift & address equality comparisons *)
  for _ = 1 to 100 do
    let b1 = rint 1 5 and o1 = rint (-50) 50 and k = rint (-30) 30 in
    let b2 = if rbool () then b1 else rint 1 5 in
    let o2 = if rbool () then o1 + k else rint (-50) 50 in
    let ep1 = { E.a_base = z_of_int b1; E.a_offset = z_of_int o1 } in
    let ep2 = { E.a_base = z_of_int b2; E.a_offset = z_of_int o2 } in
    let esh = E.api_addr_shift ep1 (z_of_int k) in
    let fp1 = MemAddr.mk_addr (F.e_int b1) (F.e_int o1) in
    let fp2 = MemAddr.mk_addr (F.e_int b2) (F.e_int o2) in
    let fsh = MemAddr.shift fp1 (F.e_int k) in
    check "addr_shift_base" (Some esh.E.a_base = extract_z_opt (MemAddr.base fsh));
    check "addr_shift_offset" (Some esh.E.a_offset = extract_z_opt (MemAddr.offset fsh));
    check "addr_eq_shift" (Some (E.api_r_eq_shift esh ep2) = extract_pred_opt (F.p_equal fsh fp2))
  done;

  (!comparisons, List.rev !mismatches)

let main () =
  let drv = LogicBuiltins.new_driver ~id:"wp_qed_diff" () in
  let setup = { Factory.default with cint = Cint.Machine; cfloat = Cfloat.Float } in
  let model = Factory.instance setup drv in
  let (defects, comparisons, mismatches) =
    WpContext.on_context (model, WpContext.Global) (fun () ->
      let defs = probe_api_defects () in
      let (cmps, mm) = run_direct_comparisons () in
      (defs, cmps, mm)
    ) ()
  in
  let reproduced_count = List.length (List.filter (fun d -> d.reproduced) defects) in
  let passed = (mismatches = []) && (reproduced_count = List.length defects) in
  let defect_json d =
    json_obj [
      ("id", json_str d.id);
      ("subsystem", json_str d.subsystem);
      ("failure_class", json_str d.failure_class);
      ("reproduced", json_bool d.reproduced);
      ("detail", json_str d.detail);
    ]
  in
  let report =
    json_obj [
      ("part", json_str "D_upstream_ocaml_api");
      ("seed", json_int seed);
      ("api_defects_tested", json_int (List.length defects));
      ("api_defects_reproduced", json_int reproduced_count);
      ("api_defects", json_list (List.map defect_json defects));
      ("direct_comparisons", json_int comparisons);
      ("direct_mismatches", json_list (List.map json_str mismatches));
      ("passed", json_bool passed);
    ]
  in
  let out_path =
    match Sys.getenv_opt "DIFF_UPSTREAM_OUT" with
    | Some p when p <> "" -> p
    | _ -> "probe_d.json"
  in
  let oc = open_out out_path in
  output_string oc report;
  output_char oc '\n';
  close_out oc;
  Printf.printf "[diff-D] API defects reproduced: %d/%d; direct comparisons: %d (mismatches: %d); passed=%b\n%!"
    reproduced_count (List.length defects) comparisons (List.length mismatches) passed

let () = Frama_c_kernel.Boot.Main.extend main
