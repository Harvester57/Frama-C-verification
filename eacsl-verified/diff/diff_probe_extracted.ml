(* Part E: native OCaml harness over the extracted Eacsl_core_rocq.

   - cross-checks the C99 oracle records (ARITH, F64, F32, G12, FACT);
   - exercises every exported api_* value (68) at least once;
   - checks every _upstream model against the live Part B outcome on the
     defect reproducer AND on its control (model agreement);
   - runs seeded randomized property sweeps (interval soundness, no-overflow
     typing, RAC soundness / completeness / no UB, memory queries, floats);
   - evaluates the Part C seeded predicates with api_eval_pred;
   - runs 4 intentional mutants that the checks above must catch.

   Environment: DIFF_SEED, DIFF_ORACLE_FILE, DIFF_EXTRACTED_OUT. *)

module BigZ = Z
module E = Eacsl_core_rocq
open E
module Z = BigZ

let z = Z.of_int
let zs = Z.of_string
let zeq = Z.equal

let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let () = Random.init seed

let checks = ref 0
let failures = ref []
let check name b =
  incr checks;
  if not b then failures := name :: !failures

let used = Hashtbl.create 97
let use name = Hashtbl.replace used name ()

(* ------------------------------------------------------------------------ *)
(* Wrappers recording every exported operation                               *)
(* ------------------------------------------------------------------------ *)

let all_ops = [
  "api_cint_min"; "api_cint_max"; "api_in_cint"; "api_wrap"; "api_eval_binop"; "api_c_div_overflow";
  "api_itv_add"; "api_itv_sub"; "api_itv_mul"; "api_itv_quot"; "api_itv_shl"; "api_itv_shr";
  "api_type_of_itv"; "api_interval_of_term"; "api_type_of_term"; "api_machine_eval";
  "api_rem_type"; "api_rem_type_upstream"; "api_quantif_guard_ok"; "api_quantif_guard_ok_upstream";
  "api_range_size_ok"; "api_range_size_ok_upstream"; "api_arith_translates"; "api_arith_translates_upstream";
  "api_gmp_init_ok"; "api_gmp_init_ok_upstream"; "api_eval_term"; "api_eval_pred"; "api_rac_exec"; "api_rac_exec_typed";
  "api_rac_exec_regs_upstream"; "api_rac_exec_init_upstream"; "api_rac_forall"; "api_rac_forall_upstream";
  "api_rac_valid_range"; "api_rac_valid_range_upstream"; "api_sem_valid"; "api_sem_valid_read";
  "api_sem_initialized"; "api_rac_valid"; "api_rac_valid_read"; "api_rac_initialized";
  "api_rac_initialized_upstream"; "api_base_addr"; "api_offset"; "api_block_length"; "api_freeable";
  "api_separated"; "api_clamp_size"; "api_slice_valid"; "api_temporal_reuse"; "api_shadow_access_ok";
  "api_shadow_access_ok_upstream"; "api_f64_to_q"; "api_f32_to_q"; "api_f64_eq_real"; "api_f64_lt_real";
  "api_f64_is_finite"; "api_f64_is_nan"; "api_q_trunc"; "api_print_g12"; "api_emit_literal";
  "api_emit_literal_upstream"; "api_c_feq"; "api_rac_exists_conj"; "api_rac_exists_conj_upstream";
  "api_rac_exists_ast"; "api_rac_exists_ast_upstream";
  "api_parse_real_constant"; "api_parse_real_constant_upstream";
  "api_q_to_f64"; "api_q_to_f32"; "api_q_to_f32_double_round_upstream"; "api_q_cast_decision" ]

let eval_binop op a b = use "api_eval_binop"; api_eval_binop op a b
let eval_pred v p m x = use "api_eval_pred"; api_eval_pred v p [] m x
let eval_term v p vals m t = use "api_eval_term"; api_eval_term v p vals m t
let rac_exec v p m x = use "api_rac_exec"; api_rac_exec v p [] m x
let sem_valid m a n = use "api_sem_valid"; api_sem_valid m a n
let rac_valid m a n = use "api_rac_valid"; api_rac_valid m a n
let sem_valid_read m a n = use "api_sem_valid_read"; api_sem_valid_read m a n
let rac_valid_read m a n = use "api_rac_valid_read"; api_rac_valid_read m a n
let sem_init m a n = use "api_sem_initialized"; api_sem_initialized m a n
let rac_init m a n = use "api_rac_initialized"; api_rac_initialized m a n
let f64_to_q b = use "api_f64_to_q"; api_f64_to_q b
let print_g12 n d = use "api_print_g12"; api_print_g12 n d

(* ------------------------------------------------------------------------ *)
(* 1. C99 oracle records                                                     *)
(* ------------------------------------------------------------------------ *)

let oracle_records = ref 0

let binop_of = function
  | "add" -> Some OAdd | "sub" -> Some OSub | "mul" -> Some OMul | "div" -> Some ODiv
  | "mod" -> Some OMod | "shl" -> Some OShl | "shr" -> Some OShr | "and" -> Some OAnd
  | "or" -> Some OOr | "xor" -> Some OXor | _ -> None

(* exact rational of a decimal text such as "-1.5e-07" *)
let rational_of_decimal s =
  let s, neg = if String.length s > 0 && s.[0] = '-' then (String.sub s 1 (String.length s - 1), true) else (s, false) in
  let mant, exp =
    match String.index_opt s 'e' with
    | Some i -> (String.sub s 0 i, int_of_string (String.sub s (i + 1) (String.length s - i - 1)))
    | None -> (s, 0)
  in
  let digits, frac =
    match String.index_opt mant '.' with
    | Some i -> (String.sub mant 0 i ^ String.sub mant (i + 1) (String.length mant - i - 1), String.length mant - i - 1)
    | None -> (mant, 0)
  in
  let n = zs digits in
  let e = exp - frac in
  let n = if neg then Z.neg n else n in
  if e >= 0 then (Z.mul n (Z.pow (z 10) e), Z.one) else (n, Z.pow (z 10) (-e))

let req (a, b) (c, d) = zeq (Z.mul a d) (Z.mul c b)

let oracle_file = try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> ""

let () =
  if oracle_file <> "" then begin
    let ic = open_in oracle_file in
    (try
       while true do
         let line = input_line ic in
         match String.split_on_char ' ' line with
         | [ "FACT"; name; v ] -> incr oracle_records; check ("oracle fact " ^ name) (v = "1")
         | [ "ARITH"; op; a; b; r ] -> (
             match binop_of op with
             | Some o ->
                 incr oracle_records;
                 check ("oracle arith " ^ line) (eval_binop o (zs a) (zs b) = Some (zs r))
             | None -> check ("oracle arith op " ^ op) false)
         | [ "F64"; bits; mant; exp ] ->
             incr oracle_records;
             let e = int_of_string exp in
             let expected = if e >= 0 then (Z.mul (zs mant) (Z.pow (z 2) e), Z.one) else (zs mant, Z.pow (z 2) (-e)) in
             check ("oracle f64 " ^ line)
               (match f64_to_q (zs bits) with Some q -> req q expected | None -> false)
         | [ "F32"; b32; b64 ] ->
             incr oracle_records;
             use "api_f32_to_q";
             check ("oracle f32 " ^ line)
               (match api_f32_to_q (zs b32), f64_to_q (zs b64) with
                | Some q1, Some q2 -> req q1 q2
                | _ -> false)
         | [ "G12"; bits; text ] -> (
             incr oracle_records;
             match f64_to_q (zs bits) with
             | Some (n, d) ->
                 let printed = print_g12 n d in
                 check ("oracle g12 " ^ line) (req printed (rational_of_decimal text))
             | None -> check ("oracle g12 nonfinite " ^ line) false)
         | _ -> ()
       done
     with End_of_file -> ());
    close_in ic
  end

(* ------------------------------------------------------------------------ *)
(* 2. Live-defect model agreement: each _upstream model on bug AND control   *)
(* ------------------------------------------------------------------------ *)

let imin = zs "-2147483648" and imax = zs "2147483647"
let llmax = zs "9223372036854775807"
let llm1 = Z.pred llmax
let ullmax = zs "18446744073709551615"
let live_agreement = ref []
let agree defect role ok = live_agreement := (defect, role, ok) :: !live_agreement; check ("model " ^ defect ^ " " ^ role) ok

let block base size flags inits = (((z base, z size), z flags), List.map z inits)

let () =
  (* float_literal_trunc: bug 0.1f (and pi), control 0.5f *)
  use "api_emit_literal_upstream"; use "api_emit_literal"; use "api_c_feq";
  let f01 = zs "4591870180174331904" and pi = zs "4614256656552045848" and half = zs "4602678819172646912" in
  agree "bug_float_literal_trunc" "bug" (not (api_c_feq f01 (api_emit_literal_upstream f01)));
  agree "bug_float_literal_trunc" "bug_pi" (not (api_c_feq pi (api_emit_literal_upstream pi)));
  agree "bug_float_literal_trunc" "control" (api_c_feq half (api_emit_literal_upstream half));
  agree "bug_float_literal_trunc" "fixed" (api_c_feq f01 (api_emit_literal f01));
  (* initialized_empty_range: bug &x + (1 .. 0), control &t[0] + (2 .. 1) *)
  use "api_rac_exec_init_upstream";
  let mx = [ block 1000 4 1 [] ] and mt = [ block 2000 16 1 [] ] in
  let pni = PNot (PInitialized (0, z 4, TInt (z 1), TInt (z 0))) in
  let pnt = PNot (PInitialized (0, z 4, TInt (z 2), TInt (z 1))) in
  agree "bug_initialized_empty_range" "bug" (zeq (api_rac_exec_init_upstream [] [ z 1000 ] [] mx pni) (z 0));
  agree "bug_initialized_empty_range" "control" (zeq (api_rac_exec_init_upstream [] [ z 2000 ] [] mt pnt) (z 1));
  agree "bug_initialized_empty_range" "fixed" (zeq (rac_exec [] [ z 1000 ] mx pni) (z 1));
  (* tif_register_unguarded: bug p = NULL, control p = &x *)
  use "api_rac_exec_regs_upstream";
  let ptif c = PRel (REq, TIf (PRel (RNe, TVar 1, TInt (z 0)), TDeref (0, z 4), TInt c), TInt (z 0)) in
  agree "bug_tif_register_unguarded" "bug" (zeq (api_rac_exec_regs_upstream [ z 0; z 0 ] [ z 0 ] [] [] (ptif (z 0))) (z 2));
  agree "bug_tif_register_unguarded" "control"
    (zeq (api_rac_exec_regs_upstream [ z 0; z 1 ] [ z 1000 ] [ (z 1000, z 0) ] [ block 1000 4 1 [ 0; 1; 2; 3 ] ] (ptif (z 1))) (z 0));
  agree "bug_tif_register_unguarded" "fixed" (zeq (rac_exec [ z 0; z 0 ] [ z 0 ] [] (ptif (z 0))) (z 0));
  (* range_size_stale_n2: int variable hi (type range) *)
  use "api_range_size_ok_upstream"; use "api_range_size_ok";
  let lo = zs "-4611686018427387905" in
  agree "bug_range_size_stale_n2" "bug" (not (api_range_size_ok_upstream (z 4) lo lo imin imax));
  agree "bug_range_size_stale_n2" "control" (api_range_size_ok_upstream (z 4) (z 0) (z 0) imin imax);
  agree "bug_range_size_stale_n2" "fixed" (api_range_size_ok (z 4) lo lo imin imax);
  use "api_rac_valid_range_upstream"; use "api_rac_valid_range";
  agree "bug_range_size_stale_n2" "bug_exec"
    (fst (api_rac_valid_range_upstream (z 4) lo lo imin imax [ z 1 ] [ z 1000 ] [ block 1000 8 5 [] ] 0 (TInt lo) (TVar 0)) = z 2);
  agree "bug_range_size_stale_n2" "fixed_exec"
    (api_rac_valid_range (z 4) lo lo imin imax [ z 1 ] [ z 1000 ] [ block 1000 8 5 [] ] 0 (TInt lo) (TVar 0) = (z 0, z 0));
  (* quantif_guard_stale_bound: long long binder *)
  use "api_quantif_guard_ok_upstream"; use "api_quantif_guard_ok"; use "api_rac_forall_upstream"; use "api_rac_forall";
  agree "bug_quantif_guard_stale_bound" "bug" (not (api_quantif_guard_ok_upstream (z 64) true true llm1 llm1 llm1 llm1));
  agree "bug_quantif_guard_stale_bound" "bug_crash_variant" (not (api_quantif_guard_ok_upstream (z 64) true true llm1 llm1 llmax llmax));
  agree "bug_quantif_guard_stale_bound" "control" (api_quantif_guard_ok_upstream (z 64) true true (z 0) (z 0) (z 10) (z 10));
  agree "bug_quantif_guard_stale_bound" "control_int" (api_quantif_guard_ok_upstream (z 32) true true (Z.pred imax) (Z.pred imax) imax imax);
  agree "bug_quantif_guard_stale_bound" "control_ull"
    (api_quantif_guard_ok_upstream (z 64) false true (Z.pred ullmax) (Z.pred ullmax) ullmax ullmax);
  let body = PRel (RGt, TBound 0, TInt (z 0)) in
  agree "bug_quantif_guard_stale_bound" "bug_exec"
    (fst (api_rac_forall_upstream (z 64) true true llm1 llm1 llm1 llm1 [] (TInt llm1) (TInt llm1) body) = z 2);
  agree "bug_quantif_guard_stale_bound" "fixed_exec"
    (api_rac_forall (z 64) true true llm1 llm1 llm1 llm1 [] (TInt llm1) (TInt llm1) body = (z 0, z 1));
  (* real_cast_arith_crash *)
  use "api_arith_translates_upstream"; use "api_arith_translates";
  agree "bug_real_cast_arith_crash" "bug" (not (api_arith_translates_upstream imin imax true true));
  agree "bug_real_cast_arith_crash" "control" (api_arith_translates_upstream imin imax true false);
  agree "bug_real_cast_arith_crash" "control_integer" (api_arith_translates_upstream imin imax false true);
  agree "bug_real_cast_arith_crash" "fixed" (api_arith_translates imin imax true true);
  (* ull_bitfield_gmp_crash: lval kind 2 = bit-field *)
  use "api_gmp_init_ok_upstream"; use "api_gmp_init_ok";
  agree "bug_ull_bitfield_gmp_crash" "bug" (not (api_gmp_init_ok_upstream (z 2) (z 64) false));
  agree "bug_ull_bitfield_gmp_crash" "control" (api_gmp_init_ok_upstream (z 2) (z 32) false);
  agree "bug_ull_bitfield_gmp_crash" "fixed" (api_gmp_init_ok (z 2) (z 64) false);
  (* rem_int_min_overflow: int variables (type ranges) *)
  use "api_rem_type_upstream"; use "api_rem_type"; use "api_c_div_overflow"; use "api_machine_eval";
  let upty = api_rem_type_upstream imin imax imin imax in
  agree "bug_rem_int_min_overflow" "bug" (zeq upty (z 0) && api_c_div_overflow (z 32) true OMod imin (z (-1)));
  agree "bug_rem_int_min_overflow" "control" (not (api_c_div_overflow (z 32) true OMod imin (z (-3))));
  agree "bug_rem_int_min_overflow" "fixed" (zeq (api_rem_type imin imax imin imax) (z 1));
  agree "bug_rem_int_min_overflow" "bug_machine"
    (api_machine_eval (z 32) true [ imin; z (-1) ] [] [] [] (TBin (OMod, TVar 0, TVar 1)) = None);
  (* exists_conjunct_dropped: \exists i; 0 <= i <= 1 && i == 100 && i >= 0
     and parenthesized \exists i; 2 <= i <= 3 && (i == 100 && x5 >= i) *)
  use "api_rac_exists_conj_upstream"; use "api_rac_exists_conj";
  use "api_rac_exists_ast_upstream"; use "api_rac_exists_ast";
  let c100 = PRel (REq, TBound 0, TInt (z 100)) and cge = PRel (RGe, TBound 0, TInt (z 0)) in
  let ast_bug = PAnd (PAnd (PAnd (PRel (RLe, TInt (z 0), TBound 0), PRel (RLe, TBound 0, TInt (z 1))), c100), cge) in
  let ast_paren = PAnd (PAnd (PRel (RLe, TInt (z 2), TBound 0), PRel (RLe, TBound 0, TInt (z 3))),
                        PAnd (c100, PRel (RGe, TVar 0, TBound 0))) in
  let ast_ctrl = PAnd (PAnd (PRel (RLe, TInt (z 0), TBound 0), PRel (RLe, TBound 0, TInt (z 1))), c100) in
  agree "bug_exists_conjunct_dropped" "bug"
    (api_rac_exists_conj_upstream [] (TInt (z 0)) (TInt (z 1)) [ c100; cge ] = (z 0, z 1) &&
     api_rac_exists_ast_upstream [] ast_bug = Some (z 0, z 1));
  agree "bug_exists_conjunct_dropped" "bug_paren"
    (api_rac_exists_ast_upstream [ z 5 ] ast_paren = Some (z 0, z 1) &&
     api_rac_exists_ast [ z 5 ] ast_paren = Some (z 0, z 0));
  agree "bug_exists_conjunct_dropped" "control"
    (api_rac_exists_conj_upstream [] (TInt (z 0)) (TInt (z 1)) [ c100 ] = (z 0, z 0) &&
     api_rac_exists_ast_upstream [] ast_ctrl = Some (z 0, z 0));
  agree "bug_exists_conjunct_dropped" "fixed"
    (api_rac_exists_conj [] (TInt (z 0)) (TInt (z 1)) [ c100; cge ] = (z 0, z 0) &&
     api_rac_exists_ast [] ast_bug = Some (z 0, z 0));
  (* runtime_shadow_misaligned *)
  use "api_shadow_access_ok_upstream"; use "api_shadow_access_ok";
  agree "bug_runtime_shadow_misaligned" "bug" (not (api_shadow_access_ok_upstream (z 0) (zs "2477")));
  agree "bug_runtime_shadow_misaligned" "control" (api_shadow_access_ok_upstream (z 0) (z 4096));
  agree "bug_runtime_shadow_misaligned" "fixed" (api_shadow_access_ok (z 0) (zs "2477"))

(* ------------------------------------------------------------------------ *)
(* 3. Randomized sweeps                                                      *)
(* ------------------------------------------------------------------------ *)

let rnd_val () =
  match Random.int 6 with
  | 0 -> z (Random.int 21 - 10)
  | 1 -> z (Random.int 2001 - 1000)
  | 2 -> Z.of_int64 (Random.int64 Int64.max_int)
  | 3 -> Z.neg (z (Random.bits ()))
  | 4 -> zs (List.nth [ "2147483647"; "-2147483648"; "65536"; "-1"; "0" ] (Random.int 5))
  | _ -> z (Random.bits () land 0xffff)

let rnd_itv () = let a = rnd_val () and b = rnd_val () in if Z.leq a b then (a, b) else (b, a)
let in_range v (l, h) = Z.leq l v && Z.leq v h
let rnd_in (l, h) =
  match Random.int 3 with
  | 0 -> l
  | 1 -> h
  | _ -> Z.add l (Z.rem (Z.abs (rnd_val ())) (Z.succ (Z.sub h l)))

let rec rnd_term depth nb =
  if depth = 0 || Random.int 4 = 0 then
    match Random.int 4 with
    | 0 -> TInt (rnd_val ())
    | 1 when nb > 0 -> TBound (Random.int nb)
    | 2 -> TDeref (0, z 4)
    | _ -> TVar (Random.int 3)
  else
    match Random.int 6 with
    | 0 -> TNeg (rnd_term (depth - 1) nb)
    | 1 -> TIf (PRel (RLt, rnd_term 0 nb, rnd_term 0 nb), rnd_term (depth - 1) nb, rnd_term (depth - 1) nb)
    | 2 -> TLet (rnd_term (depth - 1) nb, rnd_term (depth - 1) (nb + 1))
    | _ ->
        let op = [| OAdd; OSub; OMul; ODiv; OMod; OShl; OShr; OAnd; OOr; OXor |].(Random.int 10) in
        let b = if op = OShl || op = OShr then TInt (z (Random.int 40)) else rnd_term (depth - 1) nb in
        TBin (op, rnd_term (depth - 1) nb, b)

let rec rnd_pred depth =
  if depth = 0 || Random.int 3 = 0 then PRel ([| RLt; RLe; RGt; RGe; REq; RNe |].(Random.int 6), rnd_term 2 0, rnd_term 2 0)
  else
    match Random.int 8 with
    | 0 -> PNot (rnd_pred (depth - 1))
    | 1 -> PAnd (rnd_pred (depth - 1), rnd_pred (depth - 1))
    | 2 -> POr (rnd_pred (depth - 1), rnd_pred (depth - 1))
    | 3 -> PImpl (rnd_pred (depth - 1), rnd_pred (depth - 1))
    | 4 ->
        let l = Random.int 7 - 3 in
        PForall (TInt (z l), TInt (z (l + Random.int 6 - 1)), PRel (RLe, TBound 0, rnd_term 1 1))
    | 5 ->
        let l = Random.int 7 - 3 in
        PExists (TInt (z l), TInt (z (l + Random.int 6 - 1)), PRel (REq, TBound 0, rnd_term 1 1))
    | 6 -> PValid (0, z 4, TInt (z (Random.int 8 - 2)), TInt (z (Random.int 8 - 2)))
    | _ -> PInitialized (0, z 4, TInt (z (Random.int 8 - 2)), TInt (z (Random.int 8 - 2)))

let rnd_mem () =
  let size = 4 * (1 + Random.int 6) in
  let inits = List.filter (fun _ -> Random.bool ()) (List.init size (fun i -> i)) in
  [ block 1000 size (1 + 4 * Random.int 2) inits; block 5000 8 (1 + 2 * Random.int 2) [ 0; 1; 2; 3; 4; 5; 6; 7 ] ]

(* mutant M1: interval multiplication with the two diagonal corners only *)
let mutant_itv_mul (al, ah) (bl, bh) = (Z.min (Z.mul al bl) (Z.mul ah bh), Z.max (Z.mul al bl) (Z.mul ah bh))
let m1_caught = ref false
let m2_caught = ref false
let m3_caught = ref false
let m4_caught = ref false

let n_interval = ref 0
let n_typing = ref 0
let n_rac = ref 0
let n_mem = ref 0
let n_float = ref 0

let () =
  for _ = 1 to 1500 do
    (* interval soundness + typing no-overflow *)
    let vitv = [ rnd_itv (); rnd_itv (); rnd_itv () ] and ditv = [ rnd_itv () ] in
    let vars = List.map rnd_in vitv and dv = rnd_in (List.hd ditv) in
    let t = rnd_term 3 0 in
    let mem = [ block 1000 4 1 [ 0; 1; 2; 3 ] ] in
    let v = eval_term vars [ z 1000 ] [ (z 1000, dv) ] mem t in
    use "api_interval_of_term";
    (match v, api_interval_of_term vitv ditv t with
     | Some x, Some (l, h) -> incr n_interval; check "interval soundness" (in_range x (l, h))
     | _ -> ());
    use "api_type_of_term";
    (match v with
     | Some x ->
         let ty = api_type_of_term vitv ditv t in
         if zeq ty (z 0) || zeq ty (z 1) then begin
           incr n_typing;
           let bits = if zeq ty (z 0) then z 32 else z 64 in
           check "typing no overflow" (api_machine_eval bits true vars [ z 1000 ] [ (z 1000, dv) ] mem t = Some x)
         end
     | None -> ());
    (* mutant M1 caught by the interval soundness property *)
    let a = rnd_itv () and b = rnd_itv () in
    let x = rnd_in a and y = rnd_in b in
    use "api_itv_mul";
    let l, h = api_itv_mul (fst a) (snd a) (fst b) (snd b) in
    check "itv_mul sound" (in_range (Z.mul x y) (l, h));
    if not (in_range (Z.mul x y) (mutant_itv_mul a b)) then m1_caught := true;
    use "api_itv_add"; use "api_itv_sub"; use "api_itv_quot"; use "api_itv_shl"; use "api_itv_shr";
    check "itv_add sound" (in_range (Z.add x y) (api_itv_add (fst a) (snd a) (fst b) (snd b)));
    check "itv_sub sound" (in_range (Z.sub x y) (api_itv_sub (fst a) (snd a) (fst b) (snd b)));
    if not (zeq y Z.zero) then check "itv_quot sound" (in_range (Z.div x y) (api_itv_quot (fst a) (snd a)));
    let n = z (Random.int 40) in
    check "itv_shl sound" (in_range (Z.shift_left x (Z.to_int n)) (api_itv_shl (fst a) (snd a) n n));
    check "itv_shr sound" (in_range (Z.shift_right x (Z.to_int n)) (api_itv_shr (fst a) (snd a)));
    (* RAC soundness / completeness / no UB (untyped + typed driven by type_of_term) *)
    let p = rnd_pred 3 in
    let m = rnd_mem () in
    let ev = eval_pred vars [ z 1000 ] m p and ex = rac_exec vars [ z 1000 ] m p in
    use "api_rac_exec_typed";
    let ex_ty = api_rac_exec_typed vitv [ (z 0, z 0) ] vars [ z 1000 ] [] m p in
    incr n_rac;
    check "rac no ub" (not (zeq ex (z 2)));
    check "rac sound" (not (zeq ex (z 0)) || zeq ev (z 1));
    check "rac complete" (not (zeq ev (z 0)) || zeq ex (z 1));
    check "rac rte abort" (not (zeq ev (z (-1))) || zeq ex (z 1));
    check "rac_typed agrees with rac" (zeq ex_ty ex);
    (* mutant M4: upstream registration (raw loads in conditional branches) *)
    let ptr = if Random.bool () then z 0 else z 1000 in
    let pt = PRel (REq, TIf (PRel (RNe, TVar 0, TInt Z.zero), TDeref (0, z 4), TInt Z.zero), TInt Z.zero) in
    if zeq (api_rac_exec_regs_upstream vars [ ptr ] [] m pt) (z 2) then m4_caught := true;
    check "verified registration no ub" (not (zeq (rac_exec vars [ ptr ] m pt) (z 2)));
    (* memory queries *)
    let a0 = z (1000 + Random.int 30 - 5) and n0 = z (Random.int 12 - 3) in
    incr n_mem;
    check "rac_valid = sem" (rac_valid m a0 n0 = sem_valid m a0 n0);
    check "rac_valid_read = sem" (rac_valid_read m a0 n0 = sem_valid_read m a0 n0);
    check "rac_init = sem" (rac_init m a0 n0 = sem_init m a0 n0);
    use "api_rac_initialized_upstream";
    if api_rac_initialized_upstream m a0 n0 <> sem_init m a0 n0 then m2_caught := true;
    use "api_base_addr"; use "api_offset"; use "api_block_length";
    (match api_base_addr m a0, api_offset m a0, api_block_length m a0 with
     | Some b, Some o, Some len -> check "base/offset/length" (zeq a0 (Z.add b o) && Z.leq Z.zero o && Z.lt o len)
     | None, None, None -> ()
     | _ -> check "base/offset/length defined together" false);
    use "api_separated";
    let a1 = z (Random.int 20) and n1 = z (Random.int 6 - 1) and a2 = z (Random.int 20) and n2 = z (Random.int 6 - 1) in
    check "separated symmetric" (api_separated a1 n1 a2 n2 = api_separated a2 n2 a1 n1);
    use "api_slice_valid";
    check "slice keeps tracked" (api_slice_valid [ z 1000 ] m a0 n0 = sem_valid m a0 n0 || not (Z.leq (z 1000) a0));
    use "api_clamp_size";
    check "clamp" (Z.geq (api_clamp_size n0) Z.zero);
    (* floats *)
    let bits = Z.of_int64 (Random.int64 Int64.max_int) in
    let bits = if Random.bool () then bits else Z.add bits (zs "9223372036854775808") in
    use "api_f64_is_finite"; use "api_f64_is_nan"; use "api_f64_eq_real"; use "api_f64_lt_real";
    incr n_float;
    if api_f64_is_finite bits then begin
      check "eq_real reflexive" (zeq (api_f64_eq_real bits bits) (z 1));
      check "emit exact" (api_c_feq bits (api_emit_literal bits));
      check "lt irreflexive" (zeq (api_f64_lt_real bits bits) (z 0));
      if not (api_c_feq bits (api_emit_literal_upstream bits)) then m3_caught := true
    end else check "nan or inf has no real value" (zeq (api_f64_eq_real bits bits) (z (-1)) || not (api_f64_is_nan bits))
  done

(* remaining scalar operations *)
let () =
  use "api_cint_min"; use "api_cint_max"; use "api_in_cint"; use "api_wrap"; use "api_type_of_itv";
  use "api_freeable"; use "api_temporal_reuse"; use "api_q_trunc"; use "api_c_div_overflow";
  use "api_parse_real_constant"; use "api_parse_real_constant_upstream";
  use "api_q_to_f64"; use "api_q_to_f32"; use "api_q_to_f32_double_round_upstream"; use "api_q_cast_decision";
  let bytes_of s = List.init (String.length s) (fun i -> z (Char.code s.[i])) in
  check "parse 0.1" (let (st, (n, d)) = api_parse_real_constant (bytes_of "0.1") in zeq st (z 0) && zeq n (z 1) && zeq d (z 10));
  check "parse 1e-5" (let (st, (n, d)) = api_parse_real_constant (bytes_of "1e-5") in zeq st (z 0) && zeq n (z 1) && zeq d (z 100000));
  check "parse hex" (let (st, (n, d)) = api_parse_real_constant (bytes_of "0x1.8p-1") in zeq st (z 0) && zeq n (z 3) && zeq d (z 4));
  check "parse 0.1L" (let (st, _) = api_parse_real_constant (bytes_of "0.1L") in zeq st (z 1));
  check "parse upstream 0.1L" (api_parse_real_constant_upstream (bytes_of "0.1L") <> None);
  check "q_to_f64 0.5" (zeq (api_q_to_f64 (z 1) (z 2)) (zs "4602678819172646912"));
  check "q_to_f32 double round"
    (let wn = BigZ.sub (BigZ.mul (zs "16777219") (zs "1073741824")) (z 1) and wd = zs "1073741824" in
     not (zeq (api_q_to_f32 wn wd) (api_q_to_f32_double_round_upstream wn wd)));
  check "q_cast_decision" (zeq (api_q_cast_decision true (z 24)) (z 0) && zeq (api_q_cast_decision true (z 53)) (z 1));
  for _ = 1 to 500 do
    let v = rnd_val () in
    let fits = api_in_cint (z 32) true v in
    check "wrap identity iff in range" (zeq (api_wrap (z 32) true v) v = fits);
    check "cint bounds" (zeq (api_cint_min (z 32) true) imin && zeq (api_cint_max (z 32) true) imax);
    let l, h = rnd_itv () in
    let ty = api_type_of_itv l h in
    if zeq ty (z 0) then check "type int fits" (api_in_cint (z 32) true l && api_in_cint (z 32) true h);
    let d = z (1 + Random.int 100) in
    check "q_trunc" (zeq (api_q_trunc v d) (Z.div v d))
  done;
  check "freeable heap base" (api_freeable [ block 1000 8 5 [] ] (z 1000));
  check "freeable stack" (not (api_freeable [ block 1000 8 1 [] ] (z 1000)));
  check "temporal reuse" (let a, b = api_temporal_reuse (z 3) (z 4096) (z 16) in a && b)

(* ------------------------------------------------------------------------ *)
(* 4. Part C seeded predicates                                               *)
(* ------------------------------------------------------------------------ *)

let seeded_total = ref 0
let seeded_agree = ref 0
let () =
  List.iter
    (fun (prog, line, xs, init_k, truth, p) ->
      incr seeded_total;
      let inits = List.init (4 * init_k) (fun i -> i) in
      let m = [ block 4096 32 1 inits ] in
      let ev = eval_pred xs [ z 4096 ] m p in
      let ok = zeq ev (if truth then z 1 else z 0) in
      if ok then incr seeded_agree;
      check (Printf.sprintf "seeded %s:%d" prog line) ok)
    Seeded_cases.cases

(* ------------------------------------------------------------------------ *)
(* 5. Report                                                                 *)
(* ------------------------------------------------------------------------ *)

let () =
  let missing = List.filter (fun n -> not (Hashtbl.mem used n)) all_ops in
  List.iter (fun n -> check ("op exercised " ^ n) false) missing;
  let mutants =
    [ ("M1_itv_mul_diagonal_corners", !m1_caught); ("M2_rac_initialized_without_size0", !m2_caught);
      ("M3_literal_g12_roundtrip", !m3_caught); ("M4_unguarded_branch_registration", !m4_caught) ] in
  List.iter (fun (n, c) -> check ("mutant caught " ^ n) c) mutants;
  let out = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json" in
  let oc = open_out out in
  let q s = "\"" ^ String.concat "\\\"" (String.split_on_char '"' s) ^ "\"" in
  Printf.fprintf oc "{\n  \"ops_declared\": %d,\n  \"ops_exercised\": %d,\n  \"checks\": %d,\n  \"failures\": [%s],\n"
    (List.length all_ops) (List.length all_ops - List.length missing) !checks
    (String.concat ", " (List.map q (List.rev !failures)));
  Printf.fprintf oc "  \"oracle_records_checked\": %d,\n  \"seeded_cases\": %d,\n  \"seeded_model_agree\": %d,\n"
    !oracle_records !seeded_total !seeded_agree;
  Printf.fprintf oc "  \"random_interval_checks\": %d,\n  \"random_typing_checks\": %d,\n  \"random_rac_checks\": %d,\n"
    !n_interval !n_typing !n_rac;
  Printf.fprintf oc "  \"random_memory_checks\": %d,\n  \"random_float_checks\": %d,\n" !n_mem !n_float;
  Printf.fprintf oc "  \"live_model_agreement\": [%s],\n"
    (String.concat ", "
       (List.map (fun (d, r, ok) -> Printf.sprintf "{\"defect\": %s, \"case\": %s, \"agrees\": %b}" (q d) (q r) ok)
          (List.rev !live_agreement)));
  Printf.fprintf oc "  \"mutants\": [%s]\n}\n"
    (String.concat ", " (List.map (fun (n, c) -> Printf.sprintf "{\"name\": %s, \"caught\": %b}" (q n) c) mutants));
  close_out oc;
  Printf.printf "[diff-E] %d checks, %d failures, %d/%d ops exercised, %d oracle records, %d/%d seeded cases, mutants caught %d/4\n"
    !checks (List.length !failures) (List.length all_ops - List.length missing) (List.length all_ops)
    !oracle_records !seeded_agree !seeded_total (List.length (List.filter snd mutants));
  List.iter (fun f -> print_endline ("[diff-E] FAIL " ^ f)) (List.rev !failures)
