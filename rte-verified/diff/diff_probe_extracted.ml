(* Part E: native harness over the extracted Rte_core_rocq.

   - replays every record of the Part A C99 oracle (ARITH / F2I / F2I32 /
     FADD32 / FADD64) through api_eval, api_f32_add and api_f64_add;
   - computes the model's alarms on the Part D probe statements
     (probe_cases.c), for the driver to compare with the live plug-in;
   - runs seeded randomized property sweeps: the strict left-shift test,
     wrap-around, exactness of the float_to_int guards, and soundness and
     precision of the verified generator on stored operands;
   - exercises every exported operation;
   - runs 5 intentional mutants that the checks above must catch.

   Environment: DIFF_SEED, DIFF_ORACLE_FILE, DIFF_EXTRACTED_OUT. *)

module Zt = Z
module SF = Stdlib.Float
module SI64 = Stdlib.Int64
open Rte_core_rocq

let z = Zt.of_int
let zs = Zt.of_string
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let () = Random.init (seed + 2)

let checks = ref 0
let failures = ref []
let check name ok =
  incr checks;
  if not ok then failures := name :: !failures

let touched = Hashtbl.create 64
let touch n = Hashtbl.replace touched n ()

let ops_declared = [
  "api_flags_default"; "api_flags_all"; "api_with_trivial"; "api_rte_exp"; "api_rte_exp_upstream";
  "api_rte_instr"; "api_rte_instr_upstream"; "api_crash_instr"; "api_crash_instr_upstream";
  "api_alarm_code"; "api_codes"; "api_f2i"; "api_f2i_upstream"; "api_cast_node";
  "api_cast_node_upstream"; "api_lval_assertion"; "api_lval_assertion_upstream"; "api_shl_exceeds";
  "api_shl_exceeds_upstream"; "api_cfold"; "api_create_pred"; "api_create_pred_upstream"; "api_holds";
  "api_holds_upstream"; "api_eval"; "api_exec_instr"; "api_store"; "api_typeof"; "api_sizeof";
  "api_ub_enabled"; "api_ik_min"; "api_ik_max"; "api_wrap"; "api_f64_of_bits"; "api_f32_of_bits";
  "api_bits_of_f64"; "api_bits_of_f32"; "api_zofb64"; "api_zofb32"; "api_f64_to_Q"; "api_f64_add";
  "api_f32_add"; "api_annotate"; "api_annotate_upstream"; "api_exec" ]

let fl = api_flags_default
let env : env = fun vid -> vid

(* Memory: block b of the variable with vid b; contents given as cells. *)
module CM = Map.Make (struct
  type t = Zt.t * Zt.t
  let compare (a, b) (c, d) = let r = Zt.compare a c in if r <> 0 then r else Zt.compare b d
end)

let mk_mem sizes cells =
  let cont = List.fold_left (fun m (b, o, v) -> CM.add (z b, z o) v m) CM.empty cells in
  { m_size = (fun b -> List.find_map (fun (v, s) -> if Zt.equal (z v) b then Some (z s) else None) sizes);
    m_base = (fun b -> Zt.mul b (z 256));
    m_cont = (fun b o -> CM.find_opt (b, o) cont);
    m_fun = (fun _ -> None) }

let empty_mem = mk_mem [] []

let var vid ty ~formal = { vid = z vid; vtype = ty; vglob = false; vformal = formal; vtemp = false; vaddrof = false }
let rd v = ELval (LV (LVar v, ONo))
let ti = TInt IInt
let cint n = EConst (z n, IInt)

(* ------------------------------------------------------------------------- *)
(* 1. Part A oracle replay                                                   *)
(* ------------------------------------------------------------------------- *)

let ik_of = function "int" -> IInt | "uint" -> IUInt | "ll" -> ILongLong | k -> failwith ("kind " ^ k)
let bop_of = function
  | "add" -> PlusA | "sub" -> MinusA | "mul" -> Mult | "div" -> Div | "mod" -> Mod
  | "shl" -> Shiftlt | "shr" -> Shiftrt | "band" -> BAnd | "bor" -> BOr | "bxor" -> BXor
  | o -> failwith ("op " ^ o)

let eval_int e = match api_eval fl env empty_mem e with Ok (VInt r) -> Some r | _ -> None

let oracle_records = ref 0
let oracle_facts = ref 0

let () =
  touch "api_eval"; touch "api_f64_of_bits"; touch "api_f32_of_bits"; touch "api_bits_of_f32";
  touch "api_bits_of_f64"; touch "api_f32_add"; touch "api_f64_add";
  let file = try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> "c99_gcc_O2.txt" in
  let ic = open_in file in
  (try
     while true do
       let line = input_line ic in
       match String.split_on_char ' ' line with
       | [ "ARITH"; op; k; a; b; r ] ->
         incr oracle_records;
         let ik = ik_of k in
         let e = EBinOp (bop_of op, EConst (zs a, ik), EConst (zs b, ik), TInt ik) in
         check (Printf.sprintf "oracle %s" line) (eval_int e = Some (zs r))
       | [ "F2I"; k; bits; r ] ->
         incr oracle_records;
         let e = ECast (TInt (ik_of k), EFConst64 (api_f64_of_bits (zs bits))) in
         check (Printf.sprintf "oracle %s" line) (eval_int e = Some (zs r))
       | [ "F2I32"; k; bits; r ] ->
         incr oracle_records;
         let e = ECast (TInt (ik_of k), EFConst32 (api_f32_of_bits (zs bits))) in
         check (Printf.sprintf "oracle %s" line) (eval_int e = Some (zs r))
       | [ "FADD32"; a; b; r ] ->
         incr oracle_records;
         let s = api_f32_add (api_f32_of_bits (zs a)) (api_f32_of_bits (zs b)) in
         check (Printf.sprintf "oracle %s" line) (Zt.equal (api_bits_of_f32 s) (zs r))
       | [ "FADD64"; a; b; r ] ->
         incr oracle_records;
         let s = api_f64_add (api_f64_of_bits (zs a)) (api_f64_of_bits (zs b)) in
         check (Printf.sprintf "oracle %s" line) (Zt.equal (api_bits_of_f64 s) (zs r))
       | [ "FACT"; n; v ] ->
         incr oracle_facts;
         check ("oracle fact " ^ n) (v = "1")
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic

(* ------------------------------------------------------------------------- *)
(* 2. Part D probe statements, model side                                    *)
(* ------------------------------------------------------------------------- *)

let v_r ty = var 50 ty ~formal:false
let p_d = var 1 (TFloat FDouble) ~formal:true
let p_a = var 2 (TFloat FFloat) ~formal:true
let p_x = var 3 ti ~formal:true
let p_y = var 4 ti ~formal:true
let p_i = var 5 ti ~formal:true
let t_z = TComp (true, z 4, z 4)
let p_p = var 6 (TPtr t_z) ~formal:true
let p_q = var 7 (TPtr ti) ~formal:true
let l_a0 = var 8 (TArray (ti, Some (z 0))) ~formal:false
let l_a4 = var 9 (TArray (ti, Some (z 4))) ~formal:false
let t_myint = TNamed (NOther (z 1), ti)
let t_enum = TEnum IUInt
let tll = TInt ILongLong

let set ty e = ISet (LV (LVar (v_r ty), ONo), e)
let f32 x = api_f32_of_bits (z (Int32.to_int (Int32.bits_of_float x) land 0xFFFFFFFF))

let probe_cases = [
  ("pc_add", set ti (EBinOp (PlusA, rd p_x, rd p_y, ti)));
  ("pc_deref", set ti (ELval (LV (LMem (rd p_q), ONo))));
  ("pc_div", set ti (EBinOp (Div, rd p_x, rd p_y, ti)));
  ("pc_f2i_enum", set t_enum (ECast (t_enum, rd p_d)));
  ("pc_f2i_int", set ti (ECast (ti, rd p_d)));
  ("pc_f2i_real", set ti (ECast (ti, EBinOp (PlusA, rd p_a, EFConst32 (f32 64.0), TFloat FFloat))));
  ("pc_f2i_typedef", set t_myint (ECast (t_myint, rd p_d)));
  ("pc_f2i_uint", set (TInt IUInt) (ECast (TInt IUInt, rd p_d)));
  ("pc_index", set ti (ELval (LV (LVar l_a4, OIndex (rd p_i, ONo)))));
  ("pc_mod_const", set ti (EBinOp (Mod, rd p_x, cint 7, ti)));
  ("pc_neg", set ti (EUnOp (Neg, rd p_x, ti)));
  ("pc_shift_huge", set tll (EBinOp (Shiftlt, EConst (z 1, ILongLong), EConst (zs "9223372036854775807", ILongLong), tll)));
  ("pc_shift_large", set tll (EBinOp (Shiftlt, EConst (z 1, ILongLong), EConst (z 64, ILongLong), tll)));
  ("pc_shift_max", set ti (EBinOp (Shiftlt, cint 2147483647, cint 0, ti)));
  ("pc_shift_ok", set ti (EBinOp (Shiftlt, cint 1, cint 3, ti)));
  ("pc_shift_umax", set (TInt IUInt) (EBinOp (Shiftlt, EConst (zs "4294967295", IUInt), cint 0, TInt IUInt)));
  ("pc_shift_var", set ti (EBinOp (Shiftlt, rd p_x, rd p_y, ti)));
  ("pc_zero_len", set ti (ELval (LV (LVar l_a0, OIndex (rd p_i, ONo)))));
  ("pc_zero_len_ptr", set ti (ELval (LV (LMem (rd p_p), OField (TArray (ti, Some (z 0)), z 4, OIndex (rd p_i, ONo))))));
]

let codes_json g =
  "[" ^ String.concat ", " (List.map (fun (c, inv) -> Printf.sprintf "[%s, %b]" (Zt.to_string c) inv) (api_codes g)) ^ "]"

let probe_json =
  touch "api_rte_instr"; touch "api_rte_instr_upstream"; touch "api_codes";
  touch "api_crash_instr"; touch "api_crash_instr_upstream";
  List.map (fun (n, i) ->
      Printf.sprintf "{\"case\": %S, \"upstream\": %s, \"verified\": %s, \"upstream_crash\": %b, \"verified_crash\": %b}"
        n (codes_json (api_rte_instr_upstream fl i)) (codes_json (api_rte_instr fl i))
        (api_crash_instr_upstream fl i) (api_crash_instr fl i))
    probe_cases

let count_code c g = List.length (List.filter (fun (k, _) -> Zt.equal k (z c)) (api_codes g))

(* the verified generator guards the typedef / enum conversions (#192, #193) *)
let f2i_guarded gen = List.for_all (fun n ->
    let i = List.assoc n probe_cases in count_code 9 (gen fl i) = 2) [ "pc_f2i_typedef"; "pc_f2i_enum" ]
let () = check "verified f2i typedef/enum guarded" (f2i_guarded api_rte_instr)
let () = check "verified never crashes on probes" (List.for_all (fun (_, i) -> not (api_crash_instr fl i)) probe_cases)
let () = check "verified shift_max has no invalid alarm"
    (List.for_all (fun (_, inv) -> not inv) (api_codes (api_rte_instr fl (List.assoc "pc_shift_max" probe_cases))))

(* ------------------------------------------------------------------------- *)
(* 3. Sweeps                                                                 *)
(* ------------------------------------------------------------------------- *)

let rand_z bits = let b = Random.bits () land ((1 lsl (min bits 30)) - 1) in
  let v = Zt.shift_left (z b) (max 0 (bits - 30)) in if Random.bool () then Zt.neg v else v

let maxes = [ zs "2147483647"; zs "4294967295"; zs "9223372036854775807"; zs "18446744073709551615" ]

(* S1: strict left-shift exceeding test against exact arithmetic *)
let shl_spec l r mx = Zt.lt mx (Zt.mul l (Zt.shift_left Zt.one r))
let sweep_shl impl =
  let ok = ref true in
  for _ = 1 to 3000 do
    let mx = List.nth maxes (Random.int 4) in
    let r = Random.int 200 in
    let l = match Random.int 4 with
      | 0 -> Zt.shift_right mx r          (* boundary: l * 2^r just below or at mx *)
      | 1 -> Zt.succ (Zt.shift_right mx r)
      | 2 -> if r = 0 then mx else rand_z 40
      | _ -> rand_z 70 in
    if impl l (z r) mx <> shl_spec l r mx then ok := false
  done;
  !ok
let () = touch "api_shl_exceeds"; touch "api_shl_exceeds_upstream"
let () = check "S1 strict shift test" (sweep_shl (fun l r mx -> api_shl_exceeds l r mx))
let () = check "S1 upstream >= differs at the boundary"
    (api_shl_exceeds_upstream (zs "2147483647") Zt.zero (zs "2147483647")
     && not (api_shl_exceeds (zs "2147483647") Zt.zero (zs "2147483647")))

(* S2: wrap-around against Z.erem *)
let wrap_spec s w v =
  let m = Zt.erem v (Zt.shift_left Zt.one w) in
  if s && Zt.geq m (Zt.shift_left Zt.one (w - 1)) then Zt.sub m (Zt.shift_left Zt.one w) else m
let sweep_wrap impl =
  let ok = ref true in
  for _ = 1 to 3000 do
    let w = List.nth [ 8; 16; 32; 64 ] (Random.int 4) and s = Random.bool () in
    let v = match Random.int 3 with
      | 0 -> Zt.shift_left Zt.one (w - 1)
      | 1 -> Zt.neg (Zt.shift_left Zt.one (w - 1))
      | _ -> rand_z 80 in
    if not (Zt.equal (impl s (z w) v) (wrap_spec s w v)) then ok := false
  done;
  !ok
let () = touch "api_wrap"
let () = check "S2 wrap" (sweep_wrap api_wrap)

(* S3: the verified float_to_int guards hold exactly when the conversion
   is defined (api_zofb64 in range), on stored doubles *)
let m_d x = mk_mem [ (1, 8) ] [ (1, 0, VF64 x) ]
let holds_all holds m g = List.for_all (fun (a, _) -> holds fl env m a = Some true) g
let f2i_doubles () =
  let base = [ 0.0; 0.5; -0.99; -1.0; 2147483647.0; 2147483647.99; 2147483648.0; -2147483648.0;
               -2147483648.99; -2147483649.0; 4294967295.5; 4294967296.0; 1e10; -1e10; 1e300;
               SF.infinity; SF.neg_infinity; SF.nan ] in
  base @ List.init 2000 (fun _ -> SF.ldexp (Random.float 2.0 -. 1.0) (Random.int 40))
let bits_of x = Zt.of_int64_unsigned (SI64.bits_of_float x)
let sweep_f2i holds =
  let ok = ref true and n = ref 0 in
  List.iter (fun x ->
      let xm = api_f64_of_bits (bits_of x) in
      List.iter (fun k ->
          incr n;
          let g = api_f2i (api_with_trivial fl) (TInt k) (rd p_d) in
          let defined = match api_zofb64 xm with
            | Some v -> Zt.leq (api_ik_min k) v && Zt.leq v (api_ik_max k) | None -> false in
          if holds_all holds (m_d xm) g <> defined then ok := false)
        [ IInt; IUInt; ILongLong; IUChar; IShort ])
    (f2i_doubles ());
  (!ok, !n)
let () = touch "api_f2i"; touch "api_with_trivial"; touch "api_zofb64"; touch "api_ik_min"; touch "api_ik_max"; touch "api_holds"
let s3_ok, s3_n = sweep_f2i api_holds
let () = check "S3 f2i guards exact" s3_ok

(* S4: (int)(a + b) on floats: the verified guard (on the rounded sum)
   fails whenever the conversion is undefined; the upstream predicate
   (exact real sum, #194) validates some undefined conversions *)
let m_ab a b = mk_mem [ (2, 4); (3, 4) ] [ (2, 0, VF32 a); (3, 0, VF32 b) ]
let p_b = var 3 (TFloat FFloat) ~formal:true
let e_sum = ECast (ti, EBinOp (PlusA, rd p_a, rd p_b, TFloat FFloat))
let sweep_sum holds =
  let unsound = ref 0 in
  let fs = [ 2147483520.0; 2147483392.0; 64.0; 63.0; 65.0; 128.0; 1.0; -2147483648.0; -64.0; -200.0 ] in
  List.iter (fun a -> List.iter (fun b ->
      let am = f32 a and bm = f32 b in
      let m = m_ab am bm in
      let g = List.filter (fun (a, _) -> Zt.equal (api_alarm_code a) (z 9)) (api_rte_exp (api_with_trivial fl) e_sum) in
      let ub = match api_eval fl env m e_sum with Ub UB_float_to_int -> true | _ -> false in
      if ub && holds_all holds m g then incr unsound) fs) fs;
  !unsound
let () = touch "api_rte_exp"; touch "api_alarm_code"
let s4_verified = sweep_sum api_holds
let s4_upstream = sweep_sum api_holds_upstream
let () = touch "api_holds_upstream"
let () = check "S4 verified f2i guard sound on float sums" (s4_verified = 0)
let () = check "S4 upstream real-arith guard unsound (#194)" (s4_upstream > 0)

(* S5: soundness and precision of the verified generator on stored int
   operands: all guards hold => no enabled UB; no UB => all guards hold *)
let ivals = [ "-2147483648"; "-2147483647"; "-65536"; "-7"; "-1"; "0"; "1"; "2"; "7"; "31"; "32";
              "65536"; "2147483647" ]
let uvals = [ "0"; "1"; "2"; "7"; "31"; "32"; "65536"; "2147483648"; "4294967295" ]
let s5 gen =
  let sound = ref true and precise = ref true and n = ref 0 in
  let bops = [ PlusA; MinusA; Mult; Div; Mod; Shiftlt; Shiftrt; BAnd; Lt ] in
  List.iter (fun (ty, vals) ->
      let x = var 3 ty ~formal:true and y = var 4 ty ~formal:true in
      List.iter (fun op -> List.iter (fun a -> List.iter (fun b ->
          incr n;
          let m = mk_mem [ (3, 4); (4, 4) ] [ (3, 0, VInt (zs a)); (4, 0, VInt (zs b)) ] in
          let e = EBinOp (op, rd x, rd y, (if op = Lt then ti else ty)) in
          let g = gen e in
          let hold = holds_all api_holds m g in
          (match api_eval fl env m e with
           | Ub k -> if hold && api_ub_enabled fl k then sound := false
           | Ok _ -> if not hold then precise := false
           | Stuck -> sound := false)) vals) vals) bops)
    [ (ti, ivals); (TInt IUInt, uvals) ];
  (!sound, !precise, !n)
let () = touch "api_ub_enabled"
let s5_sound, s5_precise, s5_n = s5 (fun e -> api_rte_exp fl e)
let () = check "S5 verified generator sound" s5_sound
let () = check "S5 verified generator precise" s5_precise

(* ------------------------------------------------------------------------- *)
(* 4. Remaining exported operations                                          *)
(* ------------------------------------------------------------------------- *)

let () =
  List.iter touch [ "api_flags_default"; "api_flags_all"; "api_rte_exp_upstream"; "api_cast_node";
                    "api_cast_node_upstream"; "api_f2i_upstream"; "api_lval_assertion";
                    "api_lval_assertion_upstream"; "api_cfold"; "api_create_pred"; "api_create_pred_upstream";
                    "api_exec_instr"; "api_store"; "api_typeof"; "api_sizeof"; "api_zofb32"; "api_f64_to_Q";
                    "api_annotate"; "api_annotate_upstream"; "api_exec" ];
  let dt = rd p_d in
  check "flags_all is a superset" (api_flags_all.f_unsigned_overflow && not api_flags_default.f_unsigned_overflow);
  check "rte_exp upstream misses typedef f2i" (count_code 9 (api_rte_exp_upstream fl (ECast (t_myint, dt))) = 0);
  check "cast_node verified typedef" (count_code 9 (api_cast_node fl t_myint dt) = 2);
  check "cast_node upstream typedef" (count_code 9 (api_cast_node_upstream fl t_myint dt) = 0);
  check "f2i upstream enum" (api_f2i_upstream fl t_enum dt = []);
  let zl = LV (LVar l_a0, OIndex (rd p_i, ONo)) in
  check "lval_assertion verified zero-length" (count_code 1 (api_lval_assertion fl zl) = 1);
  check "lval_assertion upstream zero-length" (count_code 1 (api_lval_assertion_upstream fl zl) = 0);
  check "cfold" (api_cfold (EBinOp (Mult, cint 6, cint 7, ti)) = Some (z 42));
  let a = AFloatToInt (EBinOp (PlusA, rd p_a, EFConst32 (f32 64.0), TFloat FFloat), zs "2147483647", Upper) in
  check "create_pred differs (#194)" (api_create_pred a <> api_create_pred_upstream a);
  let m0 = mk_mem [ (3, 4); (4, 4); (50, 4) ] [ (3, 0, VInt (z 7)); (4, 0, VInt Zt.zero) ] in
  let i_div = set ti (EBinOp (Div, rd p_x, rd p_y, ti)) in
  check "exec_instr div by zero is UB" (api_exec_instr fl env m0 i_div = Ub UB_div_zero);
  let m1 = api_store m0 (z 4) Zt.zero (VInt (z 2)) in
  (match api_exec_instr fl env m1 i_div with
   | Ok m2 -> check "exec_instr stores 7/2" (m2.m_cont (z 50) Zt.zero = Some (VInt (z 3)))
   | _ -> check "exec_instr stores 7/2" false);
  check "typeof" (api_typeof (EBinOp (Lt, cint 1, cint 2, ti)) = ti);
  check "sizeof" (Zt.equal (api_sizeof (TArray (ti, Some (z 4)))) (z 16));
  check "zofb32" (api_zofb32 (f32 3.75) = Some (z 3));
  (match api_f64_to_Q (api_f64_of_bits (bits_of 0.5)) with
   | Some qv -> check "f64_to_Q" (Zt.equal (Zt.mul qv.qnum (z 2)) qv.qden)
   | None -> check "f64_to_Q" false);
  let s = SInstr i_div in
  check "annotate stops before the division" (api_exec 20 fl env m0 (api_annotate fl s) = OAssertFail);
  check "annotate upstream stops too" (api_exec 20 fl env m0 (api_annotate_upstream fl s) = OAssertFail);
  check "unannotated division is UB" (api_exec 20 fl env m0 s = OUb UB_div_zero)

(* ------------------------------------------------------------------------- *)
(* 5. Mutants                                                                *)
(* ------------------------------------------------------------------------- *)

let mutants = [
  (* M1: left-shift test with >= (the upstream comparison of #196) *)
  ("shift_ge", not (sweep_shl (fun l r mx -> api_shl_exceeds_upstream l r mx)));
  (* M2: wrap-around with > instead of >= at the sign threshold *)
  ("wrap_threshold", not (sweep_wrap (fun s w v ->
       let w = Zt.to_int w in
       let m = Zt.erem v (Zt.shift_left Zt.one w) in
       if s && Zt.gt m (Zt.shift_left Zt.one (w - 1)) then Zt.sub m (Zt.shift_left Zt.one w) else m)));
  (* M3: float_to_int guards read in real arithmetic (#194) *)
  ("f2i_real_pred", sweep_sum api_holds_upstream > 0);
  (* M4: generator without the division_by_zero guard *)
  ("drop_div_zero", (let s, _, _ = s5 (fun e ->
       List.filter (fun (a, _) -> not (Zt.equal (api_alarm_code a) Zt.zero)) (api_rte_exp fl e)) in not s));
  (* M5: float_to_int dispatch on the raw destination type (#192, #193) *)
  ("f2i_raw_dst", not (f2i_guarded api_rte_instr_upstream));
]
let () = List.iter (fun (n, c) -> check ("mutant caught " ^ n) c) mutants

(* ------------------------------------------------------------------------- *)
(* Report                                                                    *)
(* ------------------------------------------------------------------------- *)

let () =
  let exercised = List.filter (fun n -> Hashtbl.mem touched n) ops_declared in
  List.iter (fun n -> if not (Hashtbl.mem touched n) then check ("op exercised " ^ n) false) ops_declared;
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oc = open_out out in
  let q s = Printf.sprintf "%S" s in
  Printf.fprintf oc "{\n  \"ops_declared\": %d,\n  \"ops_exercised\": %d,\n  \"checks\": %d,\n  \"failures\": [%s],\n"
    (List.length ops_declared) (List.length exercised) !checks (String.concat ", " (List.map q (List.rev !failures)));
  Printf.fprintf oc "  \"oracle_records_checked\": %d,\n  \"oracle_facts\": %d,\n" !oracle_records !oracle_facts;
  Printf.fprintf oc "  \"sweeps\": {\"shift_cases\": 3000, \"wrap_cases\": 3000, \"f2i_cases\": %d, \"sum_upstream_unsound\": %d, \"sum_verified_unsound\": %d, \"binop_cases\": %d},\n"
    s3_n s4_upstream s4_verified s5_n;
  Printf.fprintf oc "  \"probe_cases\": [\n    %s\n  ],\n" (String.concat ",\n    " probe_json);
  Printf.fprintf oc "  \"mutants\": [%s]\n}\n"
    (String.concat ", " (List.map (fun (n, c) -> Printf.sprintf "{\"name\": %s, \"caught\": %b}" (q n) c) mutants));
  close_out oc;
  Printf.printf "[diff-E] %d checks, %d failures, %d/%d ops exercised, %d oracle records, mutants caught %d/%d\n"
    !checks (List.length !failures) (List.length exercised) (List.length ops_declared) !oracle_records
    (List.length (List.filter snd mutants)) (List.length mutants);
  List.iter (fun f -> Printf.printf "[diff-E] FAILURE %s\n" f) (List.rev !failures)
