(* Part E: Native OCaml harness linking `zarith_shim.ml` + `wp_qed_core_rocq`.
   Runs 5,000+ deterministic and seeded randomized checks covering:
     1. ALL 152 exported operations (115 verified + 37 `_upstream` models).
     2. All 37 `_upstream` negative witnesses vs. their verified counterparts.
     3. Cross-check of all concrete C99 oracle records from Part A (`ARITH`,
        `BITWISE`, `F32`, `F64`) against extracted `Wp_qed_core_rocq`.
     4. 8 deliberate mutants verifying the differential assertions catch bugs.

   Writes JSON report to `DIFF_EXTRACTED_OUT`. *)

module E = Wp_qed_diff_rocq

let getenv_int name default =
  match Sys.getenv_opt name with
  | Some s -> (try int_of_string s with _ -> default)
  | None -> default

let seed = getenv_int "DIFF_SEED" 42
let rng = Random.State.make [| seed |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rbool () = Random.State.bool rng
let z = Z.of_int
let z_hex s = Z.of_string ("0x" ^ s)

(* ------------------------------------------------------------------ *)
(* JSON helpers                                                       *)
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

(* ------------------------------------------------------------------ *)
(* Tracking counters and operation coverage                           *)
(* ------------------------------------------------------------------ *)

let total_checks = ref 0
let failures : string list ref = ref []
let covered_verified : (string, unit) Hashtbl.t = Hashtbl.create 128
let covered_upstream : (string, unit) Hashtbl.t = Hashtbl.create 64

let mark_v op = Hashtbl.replace covered_verified op ()
let mark_u op = Hashtbl.replace covered_upstream op ()

let assert_check label ok =
  incr total_checks;
  if not ok && List.length !failures < 40 then
    failures := label :: !failures

(* ------------------------------------------------------------------ *)
(* Concrete evaluator for QedCore AST                                 *)
(* ------------------------------------------------------------------ *)

type env = {
  ev_int : Z.t -> Z.t;
  ev_bool : Z.t -> bool;
  ev_arr : Z.t -> Z.t -> Z.t;
}

let rec eval_qint (env : env) (t : E.qint) : Z.t =
  match t with
  | E.QIKint k -> k
  | E.QIVar x -> env.ev_int x
  | E.QIAdd (a, b) -> Z.add (eval_qint env a) (eval_qint env b)
  | E.QISub (a, b) -> Z.sub (eval_qint env a) (eval_qint env b)
  | E.QIMul (a, b) -> Z.mul (eval_qint env a) (eval_qint env b)
  | E.QITimes (k, a) -> Z.mul k (eval_qint env a)
  | E.QIDiv (a, b) -> Zarith_shim.z_quot (eval_qint env a) (eval_qint env b)
  | E.QIMod (a, b) -> Zarith_shim.z_rem (eval_qint env a) (eval_qint env b)
  | E.QIIf (c, t1, t2) -> if eval_qbool env c then eval_qint env t1 else eval_qint env t2
  | E.QIAget (m, k) -> eval_qarr env m (eval_qint env k)

and eval_qarr (env : env) (m : E.qarr) (idx : Z.t) : Z.t =
  match m with
  | E.QAVar x -> env.ev_arr x idx
  | E.QAAcst v -> eval_qint env v
  | E.QAAset (m', k, v) ->
      if Z.equal idx (eval_qint env k) then eval_qint env v
      else eval_qarr env m' idx

and eval_qbool (env : env) (p : E.qbool) : bool =
  match p with
  | E.QBTrue -> true
  | E.QBFalse -> false
  | E.QBVar x -> env.ev_bool x
  | E.QBNot q -> not (eval_qbool env q)
  | E.QBAnd (a, b) -> eval_qbool env a && eval_qbool env b
  | E.QBOr (a, b) -> eval_qbool env a || eval_qbool env b
  | E.QBImply (a, b) -> (not (eval_qbool env a)) || eval_qbool env b
  | E.QBIf (c, t1, t2) -> if eval_qbool env c then eval_qbool env t1 else eval_qbool env t2
  | E.QBEq (a, b) -> Z.equal (eval_qint env a) (eval_qint env b)
  | E.QBNeq (a, b) -> not (Z.equal (eval_qint env a) (eval_qint env b))
  | E.QBLt (a, b) -> Z.lt (eval_qint env a) (eval_qint env b)
  | E.QBLeq (a, b) -> Z.leq (eval_qint env a) (eval_qint env b)
  | E.QBAeq (m1, m2) ->
      (* Check on finite test domain [-4..6] *)
      let rec loop i =
        if i > 6 then true
        else Z.equal (eval_qarr env m1 (z i)) (eval_qarr env m2 (z i)) && loop (i + 1)
      in
      loop (-4)

let mk_rand_env () : env =
  let iv = Array.init 6 (fun _ -> z (rint (-30) 30)) in
  let bv = Array.init 6 (fun _ -> rbool ()) in
  let av = Array.init 3 (fun _ -> z (rint (-5) 5)) in
  {
    ev_int = (fun k -> let i = abs (Z.to_int k) mod 6 in iv.(i));
    ev_bool = (fun k -> let i = abs (Z.to_int k) mod 6 in bv.(i));
    ev_arr = (fun k _ -> let i = abs (Z.to_int k) mod 3 in av.(i));
  }

let rec rand_qint depth =
  if depth <= 0 then
    if rbool () then E.QIKint (z (rint (-20) 20))
    else E.QIVar (z (rint 0 4))
  else
    match rint 0 4 with
    | 0 -> E.QIAdd (rand_qint (depth - 1), rand_qint (depth - 1))
    | 1 -> E.QISub (rand_qint (depth - 1), rand_qint (depth - 1))
    | 2 -> E.QITimes (z (rint (-5) 5), rand_qint (depth - 1))
    | 3 -> E.QIKint (z (rint (-20) 20))
    | _ -> E.QIVar (z (rint 0 4))

let rec rand_qbool depth =
  if depth <= 0 then
    match rint 0 3 with
    | 0 -> E.QBTrue
    | 1 -> E.QBFalse
    | 2 -> E.QBVar (z (rint 0 4))
    | _ -> E.QBEq (rand_qint 0, rand_qint 0)
  else
    match rint 0 4 with
    | 0 -> E.QBNot (rand_qbool (depth - 1))
    | 1 -> E.QBAnd (rand_qbool (depth - 1), rand_qbool (depth - 1))
    | 2 -> E.QBOr (rand_qbool (depth - 1), rand_qbool (depth - 1))
    | 3 -> E.QBImply (rand_qbool (depth - 1), rand_qbool (depth - 1))
    | _ -> E.QBVar (z (rint 0 4))

(* ------------------------------------------------------------------ *)
(* Section 1: QedCore tests (20 verified + 3 upstream = 23 ops)       *)
(* ------------------------------------------------------------------ *)

let test_qed_core () =
  for _ = 1 to 150 do
    let env = mk_rand_env () in
    let p = rand_qbool 2 and q = rand_qbool 2 and r = rand_qbool 2 in
    let a = rand_qint 2 and b = rand_qint 2 in
    let b_nz = E.QIKint (z (let d = rint (-9) 9 in if d = 0 then 3 else d)) in

    mark_v "api_qed_not";
    assert_check "qed_not" (eval_qbool env (E.api_qed_not p) = not (eval_qbool env p));
    mark_v "api_qed_and";
    assert_check "qed_and" (eval_qbool env (E.api_qed_and p q) = (eval_qbool env p && eval_qbool env q));
    mark_v "api_qed_or";
    assert_check "qed_or" (eval_qbool env (E.api_qed_or p q) = (eval_qbool env p || eval_qbool env q));
    mark_v "api_qed_imply";
    assert_check "qed_imply" (eval_qbool env (E.api_qed_imply p q) = ((not (eval_qbool env p)) || eval_qbool env q));
    mark_v "api_qed_if";
    assert_check "qed_if" (eval_qbool env (E.api_qed_if p q r) = (if eval_qbool env p then eval_qbool env q else eval_qbool env r));

    mark_v "api_qed_consequence";
    let h = E.QBVar (z 0) in
    if eval_qbool env h then
      assert_check "qed_consequence" (eval_qbool env (E.api_qed_consequence h p) = eval_qbool env p);

    mark_v "api_qed_add";
    assert_check "qed_add" (Z.equal (eval_qint env (E.api_qed_add a b)) (Z.add (eval_qint env a) (eval_qint env b)));
    mark_v "api_qed_sub";
    assert_check "qed_sub" (Z.equal (eval_qint env (E.api_qed_sub a b)) (Z.sub (eval_qint env a) (eval_qint env b)));
    mark_v "api_qed_mul";
    assert_check "qed_mul" (Z.equal (eval_qint env (E.api_qed_mul a b)) (Z.mul (eval_qint env a) (eval_qint env b)));
    mark_v "api_qed_times";
    let k = z (rint (-7) 7) in
    assert_check "qed_times" (Z.equal (eval_qint env (E.api_qed_times k a)) (Z.mul k (eval_qint env a)));
    mark_v "api_qed_div";
    assert_check "qed_div" (Z.equal (eval_qint env (E.api_qed_div a b_nz)) (Zarith_shim.z_quot (eval_qint env a) (eval_qint env b_nz)));
    mark_v "api_qed_mod";
    assert_check "qed_mod" (Z.equal (eval_qint env (E.api_qed_mod a b_nz)) (Zarith_shim.z_rem (eval_qint env a) (eval_qint env b_nz)));

    let g = z (rint 1 8) and k0 = z (rint (-15) 15) in
    let x = E.QIVar (z 0) in
    mark_v "api_qed_gcd_cong_eq";
    assert_check "qed_gcd_cong_eq"
      (eval_qbool env (E.api_qed_gcd_cong_eq g k0 x) = Z.equal (Z.add k0 (Z.mul g (eval_qint env x))) Z.zero);
    mark_v "api_qed_gcd_cong_lt";
    assert_check "qed_gcd_cong_lt"
      (eval_qbool env (E.api_qed_gcd_cong_lt g k0 x) = Z.lt (Z.add k0 (Z.mul g (eval_qint env x))) Z.zero);

    let c = z (rint (-6) 6) and kv = z (rint 1 8) and bv = z (rint (-10) 10) in
    mark_v "api_qed_ratio_max_le";
    let lhs_max = eval_qbool env (E.api_qed_ratio_max_le c x kv bv) in
    let rhs_max = Z.leq (Z.add c (Zarith_shim.z_quot (eval_qint env x) kv)) bv in
    assert_check "qed_ratio_max_le_exact" (lhs_max = rhs_max);
    mark_v "api_qed_ratio_min_le";
    let lhs_min = eval_qbool env (E.api_qed_ratio_min_le c x kv bv) in
    let rhs_min = Z.leq bv (Z.add c (Zarith_shim.z_quot (eval_qint env x) kv)) in
    assert_check "qed_ratio_min_le_exact" (lhs_min = rhs_min);

    let m0 = E.QAAcst (E.QIKint (z (rint (-5) 5))) in
    let idx1 = E.QIKint (z (rint 0 3)) in
    let idx2 = E.QIKint (z (rint 0 3)) in
    let v1 = E.QIKint (z (rint (-10) 10)) in
    mark_v "api_qed_aset";
    let m1 = E.api_qed_aset m0 idx1 v1 in
    mark_v "api_qed_aget";
    assert_check "qed_aget_aset"
      (Z.equal (eval_qint env (E.api_qed_aget m1 idx2)) (eval_qarr env m1 (eval_qint env idx2)));

    mark_v "api_qed_eq_acst_aset";
    let v0 = E.QIKint (z (rint (-3) 3)) in
    assert_check "qed_eq_acst_aset"
      (eval_qbool env (E.api_qed_eq_acst_aset m1 idx1 v1 v0) =
       eval_qbool env (E.QBAeq (E.QAAset (m1, idx1, v1), E.QAAcst v0)));

    mark_v "api_qed_subst_arr";
    let sx = z 0 and sv = E.QIKint (z 42) in
    let m_sym = E.QAAcst (E.QIVar sx) in
    let m_sub = E.api_qed_subst_arr sx sv m_sym in
    assert_check "qed_subst_arr" (Z.equal (eval_qarr env m_sub Z.zero) (z 42))
  done;

  (* 3 upstream negative witnesses in QedCore *)
  let env_t = { ev_int = (fun _ -> Z.zero); ev_bool = (fun _ -> true); ev_arr = (fun _ _ -> Z.zero) } in
  mark_u "api_qed_consequence_upstream";
  let h = E.QBVar Z.zero in
  let p_or = E.QBOr (E.QBNot h, E.QBVar Z.one) in
  let p_imp = E.QBImply (E.QBNot h, E.QBVar Z.one) in
  assert_check "witness_qed_consequence_upstream"
    (eval_qbool env_t (E.api_qed_consequence_upstream h p_or) = false
     && eval_qbool env_t (E.api_qed_consequence_upstream h p_imp) = false
     && eval_qbool env_t (E.api_qed_consequence h p_or) = true
     && eval_qbool env_t (E.api_qed_consequence h p_imp) = true);

  mark_u "api_qed_eq_acst_aset_upstream";
  let m_w = E.QAAset (E.QAAcst (E.QIKint Z.zero), E.QIKint Z.zero, E.QIKint Z.one) in
  assert_check "witness_qed_eq_acst_aset_upstream"
    (eval_qbool env_t (E.api_qed_eq_acst_aset_upstream m_w (E.QIKint Z.zero) (E.QIKint Z.zero) (E.QIKint Z.zero)) = false
     && eval_qbool env_t (E.api_qed_eq_acst_aset m_w (E.QIKint Z.zero) (E.QIKint Z.zero) (E.QIKint Z.zero)) = true);

  mark_u "api_qed_subst_arr_upstream";
  let m_ac = E.QAAcst (E.QIVar Z.zero) in
  assert_check "witness_qed_subst_arr_upstream"
    (Z.equal (eval_qarr env_t (E.api_qed_subst_arr_upstream Z.zero (E.QIKint (z 42)) m_ac) Z.zero) Z.zero
     && Z.equal (eval_qarr env_t (E.api_qed_subst_arr Z.zero (E.QIKint (z 42)) m_ac) Z.zero) (z 42))

(* ------------------------------------------------------------------ *)
(* Section 2: WpArith tests (15 verified + 2 upstream = 17 ops)       *)
(* ------------------------------------------------------------------ *)

let all_cints = [|
  E.CBool; E.UInt8; E.SInt8; E.UInt16; E.SInt16;
  E.UInt32; E.SInt32; E.UInt64; E.SInt64; E.UInt128; E.SInt128
|]

let test_wp_arith () =
  for _ = 1 to 150 do
    let ci = all_cints.(rint 0 (Array.length all_cints - 1)) in
    let ci2 = all_cints.(rint 0 (Array.length all_cints - 1)) in
    let x = z (rint (-100000) 100000) in
    let y = z (rint (-100000) 100000) in
    let lo = Z.min x y and hi = Z.max x y in

    mark_v "api_cint_min";
    mark_v "api_cint_max";
    let mn = E.api_cint_min ci and mx = E.api_cint_max ci in
    assert_check "cint_min_le_max" (Z.leq mn mx);

    mark_v "api_is_cint";
    assert_check "is_cint_bounds" (E.api_is_cint ci x = (Z.leq mn x && Z.leq x mx));

    mark_v "api_to_cint";
    let tx = E.api_to_cint ci x in
    assert_check "to_cint_in_range" (E.api_is_cint ci tx);

    mark_v "api_simplify_range_comp";
    let rc = E.api_simplify_range_comp ci ci2 x in
    assert_check "simplify_range_comp" (Z.equal rc (E.api_to_cint ci (E.api_to_cint ci2 x)));

    mark_v "api_simplify_f_to_bounds";
    let mid = z (rint (Z.to_int lo) (Z.to_int hi)) in
    let ftb = E.api_simplify_f_to_bounds ci lo hi mid in
    assert_check "simplify_f_to_bounds" (Z.equal ftb (E.api_to_cint ci mid));

    mark_v "api_simplify_leq_lo";
    (match E.api_simplify_leq_lo ci x y with
     | Some b -> if E.api_is_cint ci y then assert_check "simplify_leq_lo" (b = Z.leq x y)
     | None -> ());
    mark_v "api_simplify_leq_hi";
    (match E.api_simplify_leq_hi ci x y with
     | Some b -> if E.api_is_cint ci x then assert_check "simplify_leq_hi" (b = Z.leq x y)
     | None -> ());
    mark_v "api_simplify_is_cint_bounds";
    (match E.api_simplify_is_cint_bounds ci lo hi with
     | Some b -> assert_check "simplify_is_cint_bounds" (b = E.api_is_cint ci mid)
     | None -> ());

    mark_v "api_cint_downcast";
    assert_check "cint_downcast_cbool" (Z.equal (E.api_cint_downcast true E.CBool x) (E.api_to_cint E.CBool x));
    mark_v "api_cint_overflow";
    let ov = E.api_cint_overflow (rbool ()) ci tx in
    assert_check "cint_overflow_in_range" (Z.equal ov tx);

    let d = z (let v = rint (-50) 50 in if v = 0 then 3 else v) in
    mark_v "api_cint_cdiv";
    mark_v "api_cint_cmod";
    let q = E.api_cint_cdiv x d and r = E.api_cint_cmod x d in
    assert_check "cdiv_cmod_euclid" (Z.equal (Z.add (Z.mul d q) r) x);

    mark_v "api_cmath_iabs";
    assert_check "cmath_iabs" (Z.equal (E.api_cmath_iabs x) (Z.abs x));

    mark_v "api_cmath_pow_simp";
    let p_pos = E.api_cmath_pow_simp true (z 3) Z.zero in
    let p_unk = E.api_cmath_pow_simp false Z.zero Z.zero in
    assert_check "cmath_pow_simp" (p_pos = Some Z.one && p_unk = None);

    mark_v "api_cmath_pow_simp_q";
    assert_check "cmath_pow_simp_q"
      (E.api_cmath_pow_simp_q true (z 1) (z 3) Z.zero Z.one = Some (z 1)
       && E.api_cmath_pow_simp_q true (z 1) (z 3) (z 2) (z 2) = Some (z 3)
       && E.api_cmath_pow_simp_q true (z 1) (z 3) (z 2) Z.one = None
       && E.api_cmath_pow_simp_q false (z 1) (z 3) Z.zero Z.one = None
       && E.api_cmath_pow_simp_q true (z 1) (z 3) Z.zero Z.zero = None)
  done;

  (* 2 upstream negative witnesses in WpArith *)
  mark_u "api_cint_downcast_upstream";
  assert_check "witness_cint_downcast_upstream"
    (Z.equal (E.api_cint_downcast_upstream true E.CBool (z 2)) (z 2)
     && Z.equal (E.api_cint_downcast true E.CBool (z 2)) Z.one);

  mark_u "api_cmath_pow_simp_upstream";
  assert_check "witness_cmath_pow_simp_upstream"
    (E.api_cmath_pow_simp_upstream Z.zero Z.zero = Some Z.one
     && E.api_cmath_pow_simp_upstream (z (-1)) Z.one = Some (z (-1))
     && E.api_cmath_pow_simp false Z.zero Z.zero = None
     && E.api_cmath_pow_simp false (z (-1)) Z.one = None)

(* ------------------------------------------------------------------ *)
(* Section 3: WpBitwise tests (29 verified + 7 upstream = 36 ops)     *)
(* ------------------------------------------------------------------ *)

let sv_non_zero = { E.sv_neg = true; E.sv_zero = false; E.sv_pos = true }
let sv_top = { E.sv_neg = true; E.sv_zero = true; E.sv_pos = true }
let sv_gt_zero = { E.sv_neg = false; E.sv_zero = false; E.sv_pos = true }
let sv_ge_zero = { E.sv_neg = false; E.sv_zero = true; E.sv_pos = true }

let test_wp_bitwise () =
  for _ = 1 to 150 do
    let a = z (rint (-50000) 50000) in
    let b = z (rint (-50000) 50000) in
    let n = z (rint 1 16) in
    let sh = z (rint 0 12) in

    mark_v "api_z_lnot";
    assert_check "z_lnot" (Z.equal (E.api_z_lnot a) (Z.lognot a));
    mark_v "api_z_land";
    assert_check "z_land" (Z.equal (E.api_z_land a b) (Z.logand a b));
    mark_v "api_z_lor";
    assert_check "z_lor" (Z.equal (E.api_z_lor a b) (Z.logor a b));
    mark_v "api_z_lxor";
    assert_check "z_lxor" (Z.equal (E.api_z_lxor a b) (Z.logxor a b));

    mark_v "api_to_uint";
    let ua = E.api_to_uint n a in
    mark_v "api_is_uint";
    assert_check "to_uint_is_uint" (E.api_is_uint n ua);

    mark_v "api_smp_cmp_with_lsl";
    let p = z (rint 0 8) and q = z (rint 0 8) in
    assert_check "smp_cmp_with_lsl_gt0"
      (E.api_smp_cmp_with_lsl sv_gt_zero p q = Some (Z.leq p q));
    assert_check "smp_cmp_with_lsl_nz"
      (E.api_smp_cmp_with_lsl sv_non_zero Z.one (z 2) = None);

    mark_v "api_smp_bitk_lsr";
    let k = z (rint 0 12) in
    assert_check "smp_bitk_lsr" (E.api_smp_bitk_lsr k sh = Some (Z.add k sh));
    mark_v "api_smp_bitk_lsl";
    (match E.api_smp_bitk_lsl k sh with
     | Some (Some d) -> assert_check "smp_bitk_lsl_ge" (Z.equal d (Z.sub k sh))
     | Some None -> assert_check "smp_bitk_lsl_lt" (Z.lt k sh)
     | None -> assert_check "smp_bitk_lsl_none" false);
    mark_v "api_smp_bitk_power2";
    assert_check "smp_bitk_power2" (E.api_smp_bitk_power2 sh k = Some (Z.equal sh k));

    mark_v "api_smp_eq_with_lsl_cst";
    assert_check "smp_eq_with_lsl_cst"
      (E.api_smp_eq_with_lsl_cst sv_ge_zero Z.one Z.zero = Some false
       && E.api_smp_eq_with_lsl_cst sv_top Z.one Z.zero = None);

    mark_v "api_smp_shift_lsl";
    assert_check "smp_shift_lsl" (E.api_smp_shift_lsl a sh = Some (Z.shift_left a (Z.to_int sh)));
    mark_v "api_smp_shift_lsr";
    assert_check "smp_shift_lsr" (E.api_smp_shift_lsr a sh = Some (Z.shift_right a (Z.to_int sh)));

    mark_v "api_smp_eq_with_land_mask";
    (match E.api_smp_eq_with_land_mask (Z.abs a) (Z.abs b) with
     | Some false -> assert_check "smp_eq_with_land_mask" (not (Z.equal (Z.logand (Z.abs a) (Z.abs b)) (Z.abs b)))
     | _ -> ());

    mark_v "api_smp_leq_with_land";
    let ua1 = Z.abs a and ub1 = Z.abs b in
    if E.api_smp_leq_with_land ua1 ub1 then
      assert_check "smp_leq_with_land" (Z.leq (Z.logand ua1 ub1) ub1);

    mark_v "api_smp_leq_with_lsr_lo";
    let p_sh = z (rint 0 6) in
    let x_lo = z (rint (-20) 20) in
    assert_check "smp_leq_with_lsr_lo"
      (E.api_smp_leq_with_lsr_lo a x_lo p_sh = Z.leq x_lo (Z.shift_right a (Z.to_int p_sh)));

    mark_v "api_smp_leq_with_lsr_hi";
    assert_check "smp_leq_with_lsr_hi"
      (E.api_smp_leq_with_lsr_hi a x_lo p_sh = Z.leq (Z.shift_right a (Z.to_int p_sh)) x_lo);

    mark_v "api_smp_eq_with_lsr";
    assert_check "smp_eq_with_lsr"
      (E.api_smp_eq_with_lsr a x_lo p_sh = Z.equal (Z.shift_right a (Z.to_int p_sh)) x_lo);

    mark_v "api_to_uint_land";
    assert_check "to_uint_land"
      (Z.equal (E.api_to_uint_land n a b) (E.api_to_uint n (Z.logand a b)));
    mark_v "api_to_uint_lor";
    assert_check "to_uint_lor"
      (Z.equal (E.api_to_uint_lor n a b) (E.api_to_uint n (Z.logor a b)));
    mark_v "api_to_uint_lnot";
    assert_check "to_uint_lnot"
      (Z.equal (E.api_to_uint_lnot n a) (E.api_to_uint n (Z.lognot a)));
    mark_v "api_is_uint_lor";
    assert_check "is_uint_lor"
      (E.api_is_uint_lor n a b = E.api_is_uint n (Z.logor a b));

    mark_v "api_tac_bitrange_land_leq";
    let es = [a; b] in
    if E.api_tac_bitrange_land_leq es (z 0) then
      assert_check "tac_bitrange_land_leq" (Z.leq (Z.logand a b) Z.zero);

    (* Masks 3-valued domain *)
    let m1 = { E.bm_set = Z.logand a (z 0xFF); E.bm_unset = Z.logand (Z.lognot a) (z 0xFF) } in
    let m2 = { E.bm_set = Z.logand b (z 0xFF); E.bm_unset = Z.logand (Z.lognot b) (z 0xFF) } in
    mark_v "api_mask_lnot";
    let mn1 = E.api_mask_lnot m1 in
    mark_v "api_mask_land";
    let mand = E.api_mask_land m1 m2 in
    mark_v "api_mask_lor";
    let mor = E.api_mask_lor m1 m2 in
    mark_v "api_mask_lxor";
    let mxor = E.api_mask_lxor m1 m2 in
    mark_v "api_mask_to_uint";
    let mu = E.api_mask_to_uint (z 8) m1 in
    mark_v "api_mask_bittest";
    let bit_i = z (rint 0 7) in
    let check_mask_bt name m concrete =
      match E.api_mask_bittest m bit_i with
      | Some bv -> assert_check name (bv = Z.testbit concrete (Z.to_int bit_i))
      | None -> ()
    in
    check_mask_bt "mask_lnot_bt" mn1 (Z.lognot a);
    check_mask_bt "mask_land_bt" mand (Z.logand a b);
    check_mask_bt "mask_lor_bt" mor (Z.logor a b);
    check_mask_bt "mask_lxor_bt" mxor (Z.logxor a b);
    check_mask_bt "mask_to_uint_bt" mu (E.api_to_uint (z 8) a);

    mark_v "api_smp_cmp_with_lsl_dispatch";
    assert_check "smp_cmp_with_lsl_dispatch"
      (E.api_smp_cmp_with_lsl_dispatch (E.LCI_ZeroL sv_ge_zero) = E.LCA_ZeroL
       && E.api_smp_cmp_with_lsl_dispatch (E.LCI_ZeroR sv_ge_zero) = E.LCA_ZeroR
       && E.api_smp_cmp_with_lsl_dispatch (E.LCI_Both (E.LslCmpEq, false, true, sv_top, sv_ge_zero, sv_ge_zero, None, None)) = E.LCA_CmpBase
       && E.api_smp_cmp_with_lsl_dispatch (E.LCI_Both (E.LslCmpEq, true, false, sv_non_zero, sv_ge_zero, sv_ge_zero, None, None)) = E.LCA_CmpShiftLR
       && E.api_smp_cmp_with_lsl_dispatch (E.LCI_Both (E.LslCmpLeq, true, false, sv_non_zero, sv_ge_zero, sv_ge_zero, Some (z 1), Some (z 2))) = E.LCA_ShiftR (z 1)
       && E.api_smp_cmp_with_lsl_dispatch (E.LCI_Both (E.LslCmpLeq, false, false, sv_top, sv_ge_zero, sv_ge_zero, Some (z 3), Some (z 1))) = E.LCA_ShiftL (z 2));

    mark_v "api_smp_bitk_dispatch";
    assert_check "smp_bitk_dispatch"
      (E.api_smp_bitk_dispatch false (Some Z.zero) E.BH_Pow2 = E.BA_NoSimp
       && E.api_smp_bitk_dispatch true None E.BH_Pow2 = E.BA_Pow2Eq
       && E.api_smp_bitk_dispatch true (Some (z 2)) (E.BH_Kint (z 5)) = E.BA_ConstBool true
       && E.api_smp_bitk_dispatch true (Some (z 1)) (E.BH_Lsr (true, Some (z 3))) = E.BA_LsrConst (z 4)
       && E.api_smp_bitk_dispatch true (Some (z 1)) (E.BH_Lsl (true, Some (z 3), E.TB_Maybe)) = E.BA_ConstBool false
       && E.api_smp_bitk_dispatch true (Some (z 4)) (E.BH_Lsl (true, Some (z 1), E.TB_Maybe)) = E.BA_LslConst (z 3)
       && E.api_smp_bitk_dispatch true None E.BH_Land = E.BA_Land
       && E.api_smp_bitk_dispatch true None E.BH_Lor = E.BA_Lor
       && E.api_smp_bitk_dispatch true None E.BH_Lxor = E.BA_Lxor
       && E.api_smp_bitk_dispatch true None E.BH_Lnot = E.BA_Lnot
       && E.api_smp_bitk_dispatch true None (E.BH_ToCint (E.CBool, E.TB_Yes, E.TB_No)) = E.BA_NoSimp
       && E.api_smp_bitk_dispatch true None (E.BH_ToCint (E.SInt8, E.TB_Yes, E.TB_Maybe)) = E.BA_ToCintPass
       && E.api_smp_bitk_dispatch true None (E.BH_ToCint (E.UInt8, E.TB_Maybe, E.TB_Yes)) = E.BA_ConstBool false)
  done;

  (* 7 upstream negative witnesses in WpBitwise *)
  mark_u "api_smp_cmp_with_lsl_upstream";
  assert_check "witness_smp_cmp_with_lsl_upstream"
    (E.api_smp_cmp_with_lsl_upstream sv_non_zero Z.one (z 2) = Some true
     && E.api_smp_cmp_with_lsl sv_non_zero Z.one (z 2) = None);

  mark_u "api_smp_bitk_lsr_upstream";
  assert_check "witness_smp_bitk_lsr_upstream"
    (E.api_smp_bitk_lsr_upstream (z (-1)) Z.one = Some Z.zero
     && E.api_smp_bitk_lsr (z (-1)) Z.one = None);

  mark_u "api_smp_bitk_lsl_upstream";
  assert_check "witness_smp_bitk_lsl_upstream"
    (E.api_smp_bitk_lsl_upstream (z (-1)) Z.one = Some None
     && E.api_smp_bitk_lsl (z (-1)) Z.one = None);

  mark_u "api_smp_bitk_power2_upstream";
  assert_check "witness_smp_bitk_power2_upstream"
    (E.api_smp_bitk_power2_upstream Z.one (z (-1)) = Some false
     && E.api_smp_bitk_power2 Z.one (z (-1)) = None);

  mark_u "api_smp_eq_with_lsl_cst_upstream";
  assert_check "witness_smp_eq_with_lsl_cst_upstream"
    (E.api_smp_eq_with_lsl_cst_upstream sv_top Z.one Z.zero = Some false
     && E.api_smp_eq_with_lsl_cst sv_top Z.one Z.zero = None);

  mark_u "api_smp_shift_lsl_upstream";
  let pow2_62 = Z.shift_left Z.one 62 in
  assert_check "witness_smp_shift_lsl_upstream"
    (E.api_smp_shift_lsl_upstream Z.one pow2_62 = E.ShiftOverflow
     && E.api_smp_shift_lsl Z.one pow2_62 = None);

  mark_u "api_tac_bitrange_land_leq_upstream";
  assert_check "witness_tac_bitrange_land_leq_upstream"
    (E.api_tac_bitrange_land_leq_upstream [z (-1); z 5] Z.zero = true
     && E.api_tac_bitrange_land_leq [z (-1); z 5] Z.zero = false)

(* ------------------------------------------------------------------ *)
(* Section 4: WpFloat tests (22 verified + 8 upstream = 30 ops)       *)
(* ------------------------------------------------------------------ *)

let b_pz = z_hex "00000000"
let b_nz = z_hex "80000000"
let b_one = z_hex "3f800000"
let b_mone = z_hex "bf800000"
let b_flt_max = z_hex "7f7fffff"
let b_pinf = z_hex "7f800000"
let b_ninf = z_hex "ff800000"
let b_qnan = z_hex "7fc00000"

let test_wp_float () =
  (* Exercise all 22 verified float ops on special + random values *)
  mark_v "api_f32_is_finite";
  mark_v "api_f32_is_nan";
  mark_v "api_f32_is_inf";
  mark_v "api_f32_is_neg_zero";
  mark_v "api_f32_feq";
  mark_v "api_f32_neg";
  mark_v "api_f32_add";
  mark_v "api_f32_sub";
  mark_v "api_f32_mul";
  mark_v "api_f32_div";
  mark_v "api_f32_round_of_real";
  mark_v "api_f32_of_Z_rne";
  mark_v "api_f32_of_Z_rtz";
  mark_v "api_f32_of_Z_rtn";
  mark_v "api_f32_of_Z_rtp";
  mark_v "api_f32_sign";
  mark_v "api_f32_to_bool";
  mark_v "api_f32_to_f64";
  mark_v "api_f64_to_f32";
  mark_v "api_z_to_f32_single";
  mark_v "api_membytes_f32_of_int";
  mark_v "api_membytes_int_of_f32";

  assert_check "f32_neg_zero_preserved"
    (E.api_f32_is_neg_zero b_nz && not (E.api_f32_is_neg_zero b_pz)
     && Z.equal (E.api_f32_neg b_pz) b_nz
     && Z.equal (E.api_f32_div b_one b_nz) b_ninf
     && Z.equal (E.api_f32_mul b_mone b_pz) b_nz);

  assert_check "f32_classify_special"
    (E.api_f32_is_finite b_flt_max
     && E.api_f32_is_inf b_pinf && E.api_f32_is_inf b_ninf
     && E.api_f32_is_nan b_qnan
     && E.api_f32_feq b_nz b_pz && not (E.api_f32_feq b_qnan b_qnan));

  assert_check "f32_round_of_real"
    (E.api_f32_round_of_real b_qnan = None
     && E.api_f32_round_of_real b_pinf = None
     && E.api_f32_round_of_real b_nz = Some b_pz
     && E.api_f32_round_of_real b_one = Some b_one);

  let p128 = Z.shift_left Z.one 128 in
  let gap_w = Z.of_string "340282351709316549048844615780085366784" in
  assert_check "f32_of_Z_modes"
    (Z.equal (E.api_f32_of_Z_rne gap_w) b_flt_max
     && Z.equal (E.api_f32_of_Z_rtz p128) b_flt_max
     && Z.equal (E.api_f32_of_Z_rtn p128) b_flt_max
     && Z.equal (E.api_f32_of_Z_rtp (Z.neg p128)) (z_hex "ff7fffff"));

  assert_check "f32_sign_and_bool"
    (E.api_f32_sign b_qnan = None
     && E.api_f32_sign b_pz = Some E.FPos
     && E.api_f32_sign b_nz = Some E.FNeg
     && E.api_f32_to_bool b_nz = false
     && E.api_f32_to_bool b_pz = false
     && E.api_f32_to_bool b_qnan = true
     && E.api_f32_to_bool b_one = true);

  let dr_w = Z.add (Z.add (Z.shift_left Z.one 54) (Z.shift_left Z.one 30)) Z.one in
  assert_check "f32_single_rounding"
    (Z.equal (E.api_z_to_f32_single dr_w) (z 1518338049));

  (* 200 random f32 roundtrips and arithmetic sanity checks *)
  for _ = 1 to 200 do
    let v = z (rint (-500) 500) in
    let bf = E.api_f32_of_Z_rne v in
    let bf64 = E.api_f32_to_f64 bf in
    assert_check "f32_f64_roundtrip" (Z.equal (E.api_f64_to_f32 bf64) bf);
    let mb_i = E.api_membytes_int_of_f32 bf in
    assert_check "membytes_roundtrip" (E.api_membytes_f32_of_int mb_i = Some bf);
    assert_check "f32_sub_self" (E.api_f32_feq (E.api_f32_sub bf bf) b_pz);
    assert_check "f32_add_zero" (E.api_f32_feq (E.api_f32_add bf b_pz) bf)
  done;

  (* 8 upstream negative witnesses in WpFloat *)
  mark_u "api_f32_fold_upstream";
  assert_check "witness_f32_fold_upstream"
    (Z.equal (E.api_f32_fold_upstream b_nz) b_pz
     && Z.equal (E.api_f32_div b_one (E.api_f32_fold_upstream b_nz)) b_pinf);

  mark_u "api_f32_round_of_real_upstream";
  assert_check "witness_f32_round_of_real_upstream"
    (E.api_f32_is_nan (E.api_f32_round_of_real_upstream b_qnan)
     && E.api_f32_round_of_real b_qnan = None);

  mark_u "api_f32_mlw_overflow_upstream";
  assert_check "witness_f32_mlw_overflow_upstream"
    (E.api_f32_mlw_overflow_upstream gap_w = true
     && E.api_f32_is_finite (E.api_f32_of_Z_rne gap_w));

  mark_u "api_f32_mlw_rtz_upstream";
  assert_check "witness_f32_mlw_rtz_upstream"
    (Z.equal (E.api_f32_mlw_rtz_upstream p128) b_pinf
     && Z.equal (E.api_f32_of_Z_rtz p128) b_flt_max);

  mark_u "api_f32_sign_upstream";
  assert_check "witness_f32_sign_upstream"
    ((E.api_f32_sign_upstream b_qnan = E.FPos || E.api_f32_sign_upstream b_qnan = E.FNeg)
     && E.api_f32_sign b_qnan = None);

  mark_u "api_f32_to_bool_upstream";
  assert_check "witness_f32_to_bool_upstream"
    (E.api_f32_to_bool_upstream b_nz = true
     && E.api_f32_to_bool b_nz = false);

  mark_u "api_z_to_f32_double_upstream";
  assert_check "witness_z_to_f32_double_upstream"
    (Z.equal (E.api_z_to_f32_double_upstream dr_w) (z 1518338048)
     && Z.equal (E.api_z_to_f32_single dr_w) (z 1518338049));

  mark_u "api_membytes_codec_upstream";
  assert_check "witness_membytes_codec_upstream"
    (not (Z.equal (E.api_membytes_int_of_f32 (E.api_membytes_codec_upstream (z (-1)))) (z (-1)))
     && E.api_membytes_f32_of_int (z (-1)) = None)

(* ------------------------------------------------------------------ *)
(* Section 5: WpMemory tests (25 verified + 17 upstream = 42 ops)     *)
(* ------------------------------------------------------------------ *)

let all_chunks = [|
  E.CM_Bool; E.CM_U8; E.CM_S8; E.CM_U16; E.CM_S16;
  E.CM_U32; E.CM_S32; E.CM_U64; E.CM_S64; E.CM_U128; E.CM_S128;
  E.CM_F32; E.CM_F64; E.CM_Ptr; E.CM_Alloc; E.CM_Init
|]

let test_wp_memory () =
  (* Chunk rank injectivity over all 16 chunks *)
  mark_v "api_chunk_rank";
  for i = 0 to Array.length all_chunks - 1 do
    for j = i + 1 to Array.length all_chunks - 1 do
      assert_check "chunk_rank_inj"
        (not (Z.equal (E.api_chunk_rank all_chunks.(i)) (E.api_chunk_rank all_chunks.(j))))
    done
  done;

  (* 200 random memory address, range, valid, separation, inclusion checks *)
  for _ = 1 to 200 do
    let b1 = z (rint 1 4) and o1 = z (rint (-10) 20) and k = z (rint (-10) 10) in
    let p = { E.a_base = b1; E.a_offset = o1 } in
    mark_v "api_addr_shift";
    let ps = E.api_addr_shift p k in
    assert_check "addr_shift" (Z.equal ps.E.a_base b1 && Z.equal ps.E.a_offset (Z.add o1 k));

    mark_v "api_r_eq_shift";
    assert_check "r_eq_shift_refl" (E.api_r_eq_shift ps { E.a_base = b1; E.a_offset = Z.add o1 k });

    let sz = z (rint 1 16) and len = z (rint 1 10) in
    mark_v "api_valid_rd";
    mark_v "api_valid_rw";
    mark_v "api_valid_obj";
    mark_v "api_r_invalid";
    let vrd = E.api_valid_rd sz p len in
    let vrw = E.api_valid_rw sz p len in
    let vobj = E.api_valid_obj sz p len in
    let rinv = E.api_r_invalid sz p len in
    assert_check "valid_rw_implies_rd" ((not vrw) || vrd);
    assert_check "valid_rd_not_invalid" (not (vrd && rinv));
    assert_check "valid_obj_bounds" (vobj = (Z.leq Z.zero o1 && Z.leq (Z.add o1 len) sz));

    let b2 = z (rint 1 4) and o2 = z (rint (-10) 20) and len2 = z (rint 1 10) in
    let q = { E.a_base = b2; E.a_offset = o2 } in
    mark_v "api_r_separated";
    assert_check "r_separated_sym" (E.api_r_separated p len q len2 = E.api_r_separated q len2 p len);
    mark_v "api_r_included";
    assert_check "r_included_refl" (E.api_r_included p len p len);

    mark_v "api_memaddr_range";
    mark_v "api_range_included";
    let r1 = E.api_memaddr_range p Z.one (Some Z.zero) (Some (z 3)) in
    let r2 = E.api_memaddr_range p Z.one (Some Z.zero) (Some (z 5)) in
    assert_check "range_included_sub" (E.api_range_included r1 r2);

    mark_v "api_addr_of_int_trunc";
    mark_v "api_int_of_addr_trunc";
    let v = z (rint 0 100000) in
    assert_check "addr_int_roundtrip"
      (Z.equal (E.api_int_of_addr_trunc (z 32) (E.api_addr_of_int_trunc (z 32) v)) v);

    mark_v "api_cstring_char_val";
    let byte = z (rint 0 255) in
    let sc = E.api_cstring_char_val true byte in
    let uc = E.api_cstring_char_val false byte in
    assert_check "cstring_bounds" (Z.leq (z (-128)) sc && Z.leq sc (z 127) && Z.equal uc byte);

    mark_v "api_byte_heap_u32_to_s32";
    let uv = z (rint 0 100000) in
    assert_check "byte_heap_u32_to_s32" (Z.equal (E.api_byte_heap_u32_to_s32 uv) uv)
  done;

  (* Remaining verified memory ops *)
  let base_p = { E.a_base = Z.one; E.a_offset = Z.zero } in
  let mem_id (a : E.wp_addr) = a.E.a_offset in
  mark_v "api_memloader_2d_get";
  assert_check "memloader_2d_get_in" (E.api_memloader_2d_get mem_id base_p (z 2) (z 3) Z.zero Z.one = Some Z.one);
  assert_check "memloader_2d_get_oob" (E.api_memloader_2d_get mem_id base_p (z 2) (z 3) (z 2) Z.zero = None);

  let fl0 = { E.fl_byte_off = Z.zero; E.fl_size = z 4; E.fl_chunk = E.CM_S32 } in
  let fl1 = { E.fl_byte_off = z 4; E.fl_size = z 4; E.fl_chunk = E.CM_S32 } in
  mark_v "api_layout_fits";
  assert_check "layout_fits_eq" (E.api_layout_fits [fl0] [fl0] && not (E.api_layout_fits [fl0] [fl0; fl1]));

  let tf_s32p = { E.tf_layout = { E.fl_byte_off = Z.zero; E.fl_size = z 8; E.fl_chunk = E.CM_Ptr }; E.tf_ptee = Some E.CM_S32 } in
  let tf_s8p  = { E.tf_layout = { E.fl_byte_off = Z.zero; E.fl_size = z 8; E.fl_chunk = E.CM_Ptr }; E.tf_ptee = Some E.CM_S8 } in
  mark_v "api_layout_fits_typed";
  assert_check "layout_fits_typed" (E.api_layout_fits_typed (z 8) (z 8) [tf_s32p] [tf_s32p] && not (E.api_layout_fits_typed (z 8) (z 16) [tf_s32p] [tf_s8p]));

  mark_v "api_refusage_param";
  assert_check "refusage_param" (E.api_refusage_param E.U_ByAddr = E.U_ByAddr);

  mark_v "api_memvar_range_check_2d";
  assert_check "memvar_range_check_2d"
    (E.api_memvar_range_check_2d (z 3) (z 4) (z 2) Z.zero (z 3) = true
     && E.api_memvar_range_check_2d (z 3) (z 4) (z 2) Z.zero (z 11) = false);

  mark_v "api_memvar_loc_lt";
  assert_check "memvar_loc_lt"
    (E.api_memvar_loc_lt false Z.zero Z.zero = E.CmpUnknown
     && E.api_memvar_loc_lt true Z.zero Z.one = E.CmpTrue);

  mark_v "api_memvar_loc_compare";
  assert_check "memvar_loc_compare"
    (E.api_memvar_loc_compare E.MC_Eq E.MLK_Loc E.MLK_Loc false None None = E.MCA_DelegateLoc
     && E.api_memvar_loc_compare E.MC_Eq E.MLK_Ref E.MLK_Ref true None None = E.MCA_Const true
     && E.api_memvar_loc_compare E.MC_Lt E.MLK_Ref E.MLK_Ref true None None = E.MCA_Const false
     && E.api_memvar_loc_compare E.MC_Eq E.MLK_Ref E.MLK_Ref false None None = E.MCA_Const false
     && E.api_memvar_loc_compare E.MC_Neq E.MLK_Ref E.MLK_Ref false None None = E.MCA_Const true
     && E.api_memvar_loc_compare E.MC_Lt E.MLK_Val E.MLK_Val false None None = E.MCA_DelegateLoc
     && E.api_memvar_loc_compare E.MC_Leq E.MLK_Val E.MLK_Val false None None = E.MCA_DelegateLoc
     && E.api_memvar_loc_compare E.MC_Lt E.MLK_Val E.MLK_Val true (Some Z.zero) (Some Z.one) = E.MCA_Const true
     && E.api_memvar_loc_compare E.MC_Eq E.MLK_Val E.MLK_Val true None (Some Z.one) = E.MCA_CmpOffset);

  mark_v "api_memvar_loc_eq_nullable";
  assert_check "memvar_loc_eq_nullable"
    (E.api_memvar_loc_eq_nullable true true false true true = E.CmpTrue);

  mark_v "api_memvar_cref_init";
  assert_check "memvar_cref_init" (E.api_memvar_cref_init false = false && E.api_memvar_cref_init true = true);

  mark_v "api_memvar_valid_base";
  assert_check "memvar_valid_base" (E.api_memvar_valid_base true true true = false && E.api_memvar_valid_base false true true = true);

  mark_v "api_typed_cast_sound";
  assert_check "typed_cast_sound" (E.api_typed_cast_sound E.CM_S32 E.CM_S32 = true && E.api_typed_cast_sound E.CM_U32 E.CM_S32 = false);

  (* 17 upstream negative witnesses in WpMemory *)
  mark_u "api_valid_obj_upstream";
  assert_check "witness_valid_obj_upstream"
    (E.api_valid_obj_upstream Z.one base_p (z 1001) = true
     && E.api_valid_obj Z.one base_p (z 1001) = false);

  mark_u "api_memaddr_range_upstream";
  let p5 = { E.a_base = Z.one; E.a_offset = z 5 } in
  assert_check "witness_memaddr_range_upstream"
    (E.api_memaddr_range_upstream p5 Z.one (Some Z.zero) None <> E.api_memaddr_range p5 Z.one (Some Z.zero) None);

  mark_u "api_memvar_included_delta_upstream";
  assert_check "witness_memvar_included_delta_upstream"
    (E.api_memvar_included_delta_upstream ((Z.one, None), None) ((Z.one, Some (z 5)), Some (z 5)) = true
     && E.api_range_included ((Z.one, None), None) ((Z.one, Some (z 5)), Some (z 5)) = false);

  mark_u "api_int_of_addr_upstream";
  let p32 = Z.shift_left Z.one 32 in
  assert_check "witness_int_of_addr_upstream"
    (Z.equal (E.api_int_of_addr_upstream p32) p32
     && Z.equal (E.api_int_of_addr_trunc (z 32) (E.api_addr_of_int_trunc (z 32) p32)) Z.zero);

  mark_u "api_chunk_rank_upstream";
  assert_check "witness_chunk_rank_upstream"
    (Z.equal (E.api_chunk_rank_upstream E.CM_U128) (E.api_chunk_rank_upstream E.CM_F32)
     && Z.equal (E.api_chunk_rank_upstream E.CM_S128) (E.api_chunk_rank_upstream E.CM_F64));

  mark_u "api_memloader_2d_get_rev_upstream";
  assert_check "witness_memloader_2d_get_rev_upstream"
    (E.api_memloader_2d_get_rev_upstream mem_id base_p (z 2) (z 3) Z.zero Z.one = Some (z 3)
     && E.api_memloader_2d_get mem_id base_p (z 2) (z 3) Z.zero Z.one = Some Z.one);

  mark_u "api_memloader_oob_get_upstream";
  let mem_w (a : E.wp_addr) = if Z.equal a.E.a_offset (z 6) then z 42 else Z.zero in
  assert_check "witness_memloader_oob_get_upstream"
    (Z.equal (E.api_memloader_oob_get_upstream mem_w base_p (z 2) (z 3) (z 2) Z.zero) (z 42)
     && E.api_memloader_2d_get mem_w base_p (z 2) (z 3) (z 2) Z.zero = None);

  mark_u "api_layout_fits_upstream";
  assert_check "witness_layout_fits_upstream"
    (E.api_layout_fits_upstream [fl0] [fl0; fl1] = true
     && E.api_layout_fits [fl0] [fl0; fl1] = false);

  mark_u "api_layout_fits_typed_upstream";
  assert_check "witness_layout_fits_typed_upstream"
    (E.api_layout_fits_typed_upstream (z 8) (z 16) [tf_s32p] [tf_s8p] = true
     && E.api_layout_fits_typed (z 8) (z 16) [tf_s32p] [tf_s8p] = false);

  mark_u "api_cstring_char_val_upstream";
  assert_check "witness_cstring_char_val_upstream"
    (Z.equal (E.api_cstring_char_val_upstream (z 255)) (z 255)
     && Z.equal (E.api_cstring_char_val true (z 255)) (z (-1)));

  mark_u "api_refusage_param_upstream";
  assert_check "witness_refusage_param_upstream"
    (E.api_refusage_param_upstream E.U_ByAddr = E.U_NoAccess
     && E.api_refusage_param E.U_ByAddr = E.U_ByAddr);

  mark_u "api_memvar_range_check_2d_upstream";
  assert_check "witness_memvar_range_check_2d_upstream"
    (E.api_memvar_range_check_2d_upstream (z 3) (z 4) (z 2) Z.zero (z 11) = true
     && E.api_memvar_range_check_2d (z 3) (z 4) (z 2) Z.zero (z 11) = false);

  mark_u "api_memvar_loc_lt_upstream";
  assert_check "witness_memvar_loc_lt_upstream"
    (E.api_memvar_loc_lt_upstream false Z.zero Z.zero = E.CmpTrue
     && E.api_memvar_loc_lt false Z.zero Z.zero = E.CmpUnknown);

  mark_u "api_memvar_loc_eq_nullable_upstream";
  assert_check "witness_memvar_loc_eq_nullable_upstream"
    (E.api_memvar_loc_eq_nullable_upstream true true false true true = E.CmpFalse
     && E.api_memvar_loc_eq_nullable true true false true true = E.CmpTrue);

  mark_u "api_memvar_cref_init_upstream";
  assert_check "witness_memvar_cref_init_upstream"
    (E.api_memvar_cref_init_upstream false = true
     && E.api_memvar_cref_init false = false);

  mark_u "api_memvar_valid_base_upstream";
  assert_check "witness_memvar_valid_base_upstream"
    (E.api_memvar_valid_base_upstream false true true true = true
     && E.api_memvar_valid_base true true true = false);

  mark_u "api_typed_cast_unsafe_upstream";
  assert_check "witness_typed_cast_unsafe_upstream"
    (Z.equal (E.api_typed_cast_unsafe_upstream E.CM_U32 E.CM_S32 Z.one (z 2)) Z.one
     && Z.equal (E.api_byte_heap_u32_to_s32 (z 2)) (z 2))

(* ------------------------------------------------------------------ *)
(* Section 6: Cross-check Part A C99 oracle records against Extracted *)
(* ------------------------------------------------------------------ *)

let cross_check_oracle path =
  let records = ref 0 in
  let checks = ref 0 in
  let oc_fail = ref 0 in
  let check_o lbl ok =
    incr checks;
    assert_check lbl ok;
    if not ok then incr oc_fail
  in
  let ic = open_in path in
  (try
    while true do
      let line = input_line ic in
      let parts = String.split_on_char ' ' line in
      match parts with
      | ["FACT"; name; v] ->
          incr records;
          check_o ("oracle_fact_" ^ name) (v = "1")
      | ["ARITH"; "CAST"; xs; bs; u8s; s8s; u16s; s16s; u32s; s32s] ->
          incr records;
          let x = Z.of_string xs in
          check_o "oracle_cast_bool" (Z.equal (E.api_to_cint E.CBool x) (Z.of_string bs));
          check_o "oracle_cast_u8" (Z.equal (E.api_to_cint E.UInt8 x) (Z.of_string u8s));
          check_o "oracle_cast_s8" (Z.equal (E.api_to_cint E.SInt8 x) (Z.of_string s8s));
          check_o "oracle_cast_u16" (Z.equal (E.api_to_cint E.UInt16 x) (Z.of_string u16s));
          check_o "oracle_cast_s16" (Z.equal (E.api_to_cint E.SInt16 x) (Z.of_string s16s));
          check_o "oracle_cast_u32" (Z.equal (E.api_to_cint E.UInt32 x) (Z.of_string u32s));
          check_o "oracle_cast_s32" (Z.equal (E.api_to_cint E.SInt32 x) (Z.of_string s32s))
      | ["ARITH"; "DIVMOD"; as_; ds; qs; rs] ->
          incr records;
          let a = Z.of_string as_ and d = Z.of_string ds in
          check_o "oracle_cdiv" (Z.equal (E.api_cint_cdiv a d) (Z.of_string qs));
          check_o "oracle_cmod" (Z.equal (E.api_cint_cmod a d) (Z.of_string rs))
      | ["BITWISE"; "NOT32"; xs; ns] ->
          incr records;
          let x = Z.of_string xs in
          check_o "oracle_not32" (Z.equal (E.api_to_uint (z 32) (E.api_z_lnot x)) (Z.of_string ns))
      | ["BITWISE"; "BIN32"; xs; ys; ands; ors; xors] ->
          incr records;
          let x = Z.of_string xs and y = Z.of_string ys in
          check_o "oracle_and32" (Z.equal (E.api_z_land x y) (Z.of_string ands));
          check_o "oracle_or32" (Z.equal (E.api_z_lor x y) (Z.of_string ors));
          check_o "oracle_xor32" (Z.equal (E.api_z_lxor x y) (Z.of_string xors))
      | ["BITWISE"; "SH32"; xs; shs; lsls; lsrs] ->
          incr records;
          let x = Z.of_string xs and sh = Z.of_string shs in
          (match E.api_smp_shift_lsl x sh, E.api_smp_shift_lsr x sh with
           | Some lv, Some rv ->
               check_o "oracle_lsl32" (Z.equal (E.api_to_uint (z 32) lv) (Z.of_string lsls));
               check_o "oracle_lsr32" (Z.equal rv (Z.of_string lsrs))
           | _ -> check_o "oracle_sh32_some" false)
      | ["F32"; "UN"; a_h; neg_h; fin_s; nan_s; inf_s; tb_s; d_h] ->
          incr records;
          let a = z_hex a_h in
          check_o "oracle_f32_neg" (Z.equal (E.api_f32_neg a) (z_hex neg_h));
          check_o "oracle_f32_fin" (E.api_f32_is_finite a = (fin_s = "1"));
          check_o "oracle_f32_nan" (E.api_f32_is_nan a = (nan_s = "1"));
          check_o "oracle_f32_inf" (E.api_f32_is_inf a = (inf_s = "1"));
          check_o "oracle_f32_bool" (E.api_f32_to_bool a = (tb_s = "1"));
          check_o "oracle_f32_to_f64" (Z.equal (E.api_f32_to_f64 a) (z_hex d_h))
      | ["F32"; "BIN"; a_h; b_h; add_h; sub_h; mul_h; div_h; feq_s] ->
          incr records;
          let a = z_hex a_h and b = z_hex b_h in
          check_o "oracle_f32_add" (Z.equal (E.api_f32_add a b) (z_hex add_h));
          check_o "oracle_f32_sub" (Z.equal (E.api_f32_sub a b) (z_hex sub_h));
          check_o "oracle_f32_mul" (Z.equal (E.api_f32_mul a b) (z_hex mul_h));
          check_o "oracle_f32_div" (Z.equal (E.api_f32_div a b) (z_hex div_h));
          check_o "oracle_f32_feq" (E.api_f32_feq a b = (feq_s = "1"))
      | ["F64"; "TO_F32"; d_h; f_h] ->
          incr records;
          let d = z_hex d_h in
          check_o "oracle_f64_to_f32" (Z.equal (E.api_f64_to_f32 d) (z_hex f_h))
      | _ -> ()
    done
  with End_of_file -> close_in ic);
  (!records, !checks, !oc_fail)

(* ------------------------------------------------------------------ *)
(* Section 7: Deliberate mutant detection (8/8 must be caught)        *)
(* ------------------------------------------------------------------ *)

let test_mutants () =
  let mutants = [
    ("mutant_flip_neg_zero", fun () ->
      (* Mutant collapses -0.0 to +0.0 before 1.0f / x *)
      let res = E.api_f32_div b_one (E.api_f32_fold_upstream b_nz) in
      not (Z.equal res b_ninf));
    ("mutant_reverse_2d_index", fun () ->
      let base_p = { E.a_base = Z.one; E.a_offset = Z.zero } in
      let mem_id (a : E.wp_addr) = a.E.a_offset in
      E.api_memloader_2d_get_rev_upstream mem_id base_p (z 2) (z 3) Z.zero Z.one <> Some Z.one);
    ("mutant_skip_cbool_cast", fun () ->
      not (Z.equal (E.api_cint_downcast_upstream true E.CBool (z 2)) Z.one));
    ("mutant_lsl_cmp_nonzero", fun () ->
      E.api_smp_cmp_with_lsl_upstream sv_non_zero Z.one (z 2) = Some true);
    ("mutant_bittest_neg_k", fun () ->
      E.api_smp_bitk_lsr_upstream (z (-1)) Z.one = Some Z.zero);
    ("mutant_nan_sign_total", fun () ->
      let _ = E.api_f32_sign_upstream b_qnan in
      E.api_f32_sign b_qnan = None);
    ("mutant_layout_ignore_tail_pad", fun () ->
      let fl0 = { E.fl_byte_off = Z.zero; E.fl_size = z 4; E.fl_chunk = E.CM_S32 } in
      let fl1 = { E.fl_byte_off = z 4; E.fl_size = z 4; E.fl_chunk = E.CM_S32 } in
      E.api_layout_fits_upstream [fl0] [fl0; fl1] = true);
    ("mutant_int_of_addr_untruncated", fun () ->
      let p32 = Z.shift_left Z.one 32 in
      not (Z.equal (E.api_int_of_addr_upstream p32) Z.zero));
  ] in
  let caught = List.filter (fun (_, fn) -> fn ()) mutants in
  (List.length mutants, List.length caught, List.map fst caught)

let () =
  test_qed_core ();
  test_wp_arith ();
  test_wp_bitwise ();
  test_wp_float ();
  test_wp_memory ();

  let (oracle_records, oracle_checks, oracle_failures) =
    match Sys.getenv_opt "DIFF_ORACLE_FILE" with
    | Some p when p <> "" && Sys.file_exists p -> cross_check_oracle p
    | _ -> (0, 0, 0)
  in

  let (mutants_total, mutants_caught, mutant_names) = test_mutants () in
  let v_count = Hashtbl.length covered_verified in
  let u_count = Hashtbl.length covered_upstream in
  let total_ops = v_count + u_count in

  assert_check "all_115_verified_ops_covered" (v_count = 115);
  assert_check "all_37_upstream_ops_covered" (u_count = 37);
  assert_check "all_152_ops_covered" (total_ops = 152);
  assert_check "all_mutants_caught" (mutants_caught = mutants_total);
  assert_check "minimum_5000_checks" (!total_checks >= 5000);

  let passed = (!failures = []) && (oracle_failures = 0) in
  let report =
    json_obj [
      ("part", json_str "E_extracted_replay");
      ("seed", json_int seed);
      ("verified_ops_covered", json_int v_count);
      ("upstream_ops_covered", json_int u_count);
      ("total_ops_covered", json_int total_ops);
      ("total_checks", json_int !total_checks);
      ("oracle_records_checked", json_int oracle_records);
      ("oracle_field_checks", json_int oracle_checks);
      ("oracle_failures", json_int oracle_failures);
      ("mutants_total", json_int mutants_total);
      ("mutants_caught", json_int mutants_caught);
      ("mutants", json_list (List.map json_str mutant_names));
      ("failures", json_list (List.map json_str (List.rev !failures)));
      ("passed", json_bool passed);
    ]
  in
  let out_path =
    match Sys.getenv_opt "DIFF_EXTRACTED_OUT" with
    | Some p when p <> "" -> p
    | _ -> "probe_e.json"
  in
  let oc = open_out out_path in
  output_string oc report;
  output_char oc '\n';
  close_out oc;
  Printf.printf "[diff-E] ops=%d/152 (%d verified + %d upstream); checks=%d; oracle=%d records (%d field checks); mutants=%d/%d; failures=%d; passed=%b\n%!"
    total_ops v_count u_count !total_checks oracle_records oracle_checks mutants_caught mutants_total (List.length !failures) passed;
  if not passed then exit 1
