(* Parts D and E of the LogicEvalExt_core differential suite.

   Compiled inside framac-analysis:latest as a Frama-C .cmxs module, with
   the Zarith and float shims and the extracted Logic_eval_ext_core_rocq,
   and run by `frama-c -no-autoload-plugins -load-module`.

   Part D (direct OCaml checks): the extracted classification predicates
   and reductions of double intervals against the installed
   Frama_c_kernel.Fval, and the extracted interval membership against the
   installed Ival.

   Part E (extracted core replay): soundness of every extracted operation
   on random concrete instances (reals, extremum, lifetime, bytes,
   under-approximation, labels, behaviors, \from checks), the replay of
   the seven negative witnesses, and mutants that the checks must catch.

   Writes a JSON object to DIFF_PROBE_OUT. *)

module E = Logic_eval_ext_core_rocq
module Fval = Frama_c_kernel.Fval
module Ival = Frama_c_kernel.Ival
module Abstract_interp = Frama_c_kernel.Abstract_interp

let getenv_int name default =
  match Sys.getenv_opt name with
  | Some s -> (try int_of_string s with _ -> default)
  | None -> default

let seed = getenv_int "DIFF_SEED" 42
let cases = getenv_int "DIFF_RANDOM_CASES" 400
let rng = Random.State.make [| seed |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rbool () = Random.State.bool rng
let z = Z.of_int
let q_of (x : E.q) : Q.t = Q.make x.E.qnum x.E.qden
let eq_of (x : Q.t) : E.q = E.api_q (Q.num x) (Q.den x)

(* ------------------------------------------------------------------ *)
(* JSON                                                               *)
(* ------------------------------------------------------------------ *)

let json_str s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (fun c -> match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"';
  Buffer.contents b

let json_obj fields = "{" ^ String.concat ", " (List.map (fun (k, v) -> json_str k ^ ": " ^ v) fields) ^ "}"
let json_list l = "[" ^ String.concat ", " l ^ "]"
let json_int = string_of_int
let json_bool b = if b then "true" else "false"

(* ------------------------------------------------------------------ *)
(* Part D: installed Fval and Ival                                    *)
(* ------------------------------------------------------------------ *)

let interesting = [| 0.0; -0.0; 1.0; -1.0; 0.5; -2.5; 1e308; -1e308; 4.9e-324; -4.9e-324;
                     max_float; -.max_float; infinity; neg_infinity; 3.0; 1e-5 |]

let rand_double () =
  if rint 0 3 = 0 then interesting.(rint 0 (Array.length interesting - 1))
  else ldexp (Random.State.float rng 2.0 -. 1.0) (rint (-30) 30)

let rand_fval () : E.fval =
  if rint 0 15 = 0 then E.FNaN
  else
    let a = rand_double () and b = rand_double () in
    let lo, hi = if Float.compare a b <= 0 then (a, b) else (b, a) in
    let lo, hi = if lo = 0.0 && hi = 0.0 && Float.sign_bit hi && not (Float.sign_bit lo) then (hi, lo) else (lo, hi) in
    E.FItv (lo, hi, rint 0 3 = 0)

let to_fc (v : E.fval) : Fval.t =
  match v with
  | E.FNaN -> Fval.nan
  | E.FItv (lo, hi, nan) -> Fval.inject ~nan Fval.Double (Fval.F.of_float lo) (Fval.F.of_float hi)

let of_fc (x : Fval.t) : E.fval =
  match Fval.min_and_max x with
  | None, _ -> E.FNaN
  | Some (lo, hi), nan -> E.FItv (Fval.F.to_float lo, Fval.F.to_float hi, nan)

let st_of_fc = function
  | Abstract_interp.True -> E.STrue
  | Abstract_interp.False -> E.SFalse
  | Abstract_interp.Unknown -> E.SUnknown

let same_fval (a : E.fval) (b : E.fval) =
  match a, b with
  | E.FNaN, E.FNaN -> true
  | E.FItv (l1, h1, n1), E.FItv (l2, h2, n2) ->
    Int64.equal (Int64.bits_of_float l1) (Int64.bits_of_float l2)
    && Int64.equal (Int64.bits_of_float h1) (Int64.bits_of_float h2) && n1 = n2
  | _ -> false

let same_ob a b =
  match a, b with
  | E.Bottom, `Bottom -> true
  | E.Value x, `Value y -> same_fval x (of_fc y)
  | _ -> false

let part_d () =
  let comparisons = ref 0 and mismatches = ref [] in
  let cmp name ok = incr comparisons; if not ok && List.length !mismatches < 20 then mismatches := name :: !mismatches in
  let pinf = Fval.pos_infinity Fval.Single and minf = Fval.neg_infinity Fval.Single in
  for _ = 1 to cases do
    let v = rand_fval () in
    let fv = to_fc v in
    cmp "is_finite" (E.api_is_finite v = st_of_fc (Fval.is_finite fv));
    cmp "is_infinite" (E.api_is_infinite v = st_of_fc (Fval.is_infinite fv));
    cmp "is_nan" (E.api_is_nan v = E.api_st_not (st_of_fc (Fval.is_not_nan fv)));
    cmp "is_plus_infinity" (E.api_is_plus_infinity v = st_of_fc (Fval.forward_comp Frama_c_kernel.Cil_types.Req fv pinf));
    cmp "is_minus_infinity" (E.api_is_minus_infinity v = st_of_fc (Fval.forward_comp Frama_c_kernel.Cil_types.Req fv minf));
    let pos = rbool () in
    cmp "reduce_is_finite" (same_ob (E.api_reduce_is_finite pos v) (Fval.backward_is_finite ~positive:pos Fval.Double fv));
    cmp "reduce_is_nan" (same_ob (E.api_reduce_is_nan pos v) (Fval.backward_is_nan ~positive:pos fv));
    let lo = rint (-20) 20 and hi = rint (-20) 20 in
    let lo, hi = (min lo hi, max lo hi) in
    let x = rint (-25) 25 in
    cmp "itv_mem" (E.api_itv_mem (z x) (E.api_itv_range (Some (z lo)) (Some (z hi)))
                   = Ival.is_included (Ival.inject_singleton (z x)) (Ival.inject_range (Some (z lo)) (Some (z hi))))
  done;
  json_obj [ "comparisons", json_int !comparisons;
             "mismatches", json_int (List.length !mismatches);
             "mismatch_examples", json_list (List.map json_str !mismatches);
             "operations", json_list (List.map json_str
               [ "is_finite"; "is_infinite"; "is_nan"; "is_plus_infinity"; "is_minus_infinity";
                 "reduce_is_finite"; "reduce_is_nan"; "itv_mem" ]) ],
  !mismatches = []

(* ------------------------------------------------------------------ *)
(* Part E: replay of the extracted core                               *)
(* ------------------------------------------------------------------ *)

let failures = ref []
let checks = Hashtbl.create 16
let check family ok =
  Hashtbl.replace checks family (1 + (try Hashtbl.find checks family with Not_found -> 0));
  if not ok && List.length !failures < 30 then failures := family :: !failures

let rand_q () = Q.make (z (rint (-40) 40)) (z (rint 1 6))
let rand_ritv () =
  let a = rand_q () and b = rand_q () in
  let lo, hi = if Q.leq a b then (a, b) else (b, a) in
  let x = Q.add lo (Q.mul (Q.sub hi lo) (Q.make (z (rint 0 4)) (z 4))) in
  let blo = if rint 0 5 = 0 then None else Some (eq_of lo) in
  let bhi = if rint 0 5 = 0 then None else Some (eq_of hi) in
  (E.api_r_range blo bhi, x)

let mem r x = E.api_r_mem r (eq_of x)

let qmax a b = if Q.leq a b then b else a
let qmin a b = if Q.leq a b then a else b

let real_rel r x y =
  match r with
  | E.QLt -> Q.lt x y | E.QLe -> Q.leq x y | E.QGt -> Q.lt y x
  | E.QGe -> Q.leq y x | E.QEq -> Q.equal x y | E.QNe -> not (Q.equal x y)

let status_ok s b = match s with E.STrue -> b | E.SFalse -> not b | E.SUnknown -> true

let replay_reals () =
  for _ = 1 to cases do
    let (a, x) = rand_ritv () and (b, y) = rand_ritv () in
    check "real_add" (mem (E.api_r_add a b) (Q.add x y));
    check "real_sub" (mem (E.api_r_sub a b) (Q.sub x y));
    check "real_neg" (mem (E.api_r_neg a) (Q.neg x));
    let c = rand_q () in
    check "real_scale" (mem (E.api_r_scale (eq_of c) a) (Q.mul c x));
    if not (Q.equal c Q.zero) then check "real_divc" (mem (E.api_r_divc a (eq_of c)) (Q.div x c));
    check "real_min" (mem (E.api_r_min a b) (qmin x y));
    check "real_max" (mem (E.api_r_max a b) (qmax x y));
    check "real_abs" (mem (E.api_r_abs a) (Q.abs x));
    check "real_abs_is_qabs" (Q.equal (q_of (E.api_qabs (eq_of x))) (Q.abs x));
    List.iter (fun r -> check "real_cmp" (status_ok (E.api_r_cmp r a b) (real_rel r x y)))
      [ E.QLt; E.QLe; E.QGt; E.QGe; E.QEq; E.QNe ]
  done

let rec rand_rexpr d : E.rexpr =
  if d = 0 then (if rbool () then E.EVar else E.EConst (eq_of (rand_q ())))
  else match rint 0 4 with
    | 0 -> E.EAdd (rand_rexpr (d - 1), rand_rexpr (d - 1))
    | 1 -> E.ESub (rand_rexpr (d - 1), rand_rexpr (d - 1))
    | 2 -> E.EScale (eq_of (rand_q ()), rand_rexpr (d - 1))
    | 3 -> E.EDivC (rand_rexpr (d - 1), eq_of (Q.make (z (rint 1 5)) Z.one))
    | _ -> E.EVar

let rec has_arith_on_var (e : E.rexpr) =
  match e with
  | E.EVar | E.EConst _ -> false
  | E.EAdd (a, b) | E.ESub (a, b) -> contains_var a || contains_var b
  | E.EScale (_, a) | E.EDivC (a, _) -> contains_var a
and contains_var e =
  match e with
  | E.EVar -> true | E.EConst _ -> false
  | E.EAdd (a, b) | E.ESub (a, b) -> contains_var a || contains_var b
  | E.EScale (_, a) | E.EDivC (a, _) -> contains_var a

let nmem v x = match v with E.NBot -> false | E.NTop -> true | E.NReal r -> mem r x

let replay_extremum () =
  let crashes = ref 0 in
  for _ = 1 to cases do
    let e = rand_rexpr (rint 0 3) in
    let lo = rint (-5) 5 in
    let hi = lo + rint 0 8 in
    (match E.api_extremum (z lo) (z hi) e with
     | None -> check "extremum_total" false
     | Some v ->
       for i = lo to hi do
         match E.api_ceval e (z i) with
         | Some x -> check "extremum_contains_body" (nmem v (q_of x))
         | None -> ()
       done;
       (match E.api_cmax e (z lo) (z hi) with
        | Some m -> check "extremum_contains_max" (nmem v (q_of m))
        | None -> ()));
    let up = E.api_extremum_upstream (z lo) (z hi) e in
    if up = None then incr crashes;
    check "extremum_upstream_crash_iff_arith_on_var" ((up = None) = has_arith_on_var e)
  done;
  !crashes

(* Lifetime: random concrete lifetimes and a sound abstraction of them. *)
let replay_lifetime () =
  let upstream_unsound = ref 0 in
  for _ = 1 to cases do
    let nb = 3 in
    let heap = Array.init nb (fun _ -> rint 0 2 > 0) in
    let alive = Array.init nb (fun _ -> rbool ()) in
    let alloc = List.filter (fun b -> heap.(b) && (alive.(b) || rbool ())) (List.init nb Fun.id) in
    let may_alive = Array.mapi (fun i a -> a || rint 0 3 = 0) alive in
    let may_dead = Array.mapi (fun i a -> (not a) || rint 0 3 = 0) alive in
    let idx b = let i = Z.to_int b in if i >= 0 && i < nb then i else 0 in
    let a = { E.a_kind = (fun b -> if heap.(idx b) then E.KHeap else E.KStack);
              E.a_life = (fun b -> { E.may_alive = may_alive.(idx b); E.may_dead = may_dead.(idx b) });
              E.a_alloc = List.map z alloc } in
    let b = rint 0 (nb - 1) and o = rint 0 1 in
    let p = [ (z b, if rbool () then E.api_itv_single (z o) else E.api_itv_range (Some Z.zero) (Some Z.one)) ] in
    let conc = heap.(b) && alive.(b) && o = 0 in
    check "freeable_sound" (status_ok (E.api_freeable a p) conc);
    if not (status_ok (E.api_freeable_upstream a p) conc) then incr upstream_unsound;
    check "allocable_sound" (status_ok (E.api_allocable a [ z b ]) (not alive.(b)));
    let alive' = Array.map (fun x -> x || rbool ()) alive in
    let a' = { a with E.a_life = (fun bb -> { E.may_alive = alive'.(idx bb) || may_alive.(idx bb);
                                             E.may_dead = (not alive'.(idx bb)) || may_dead.(idx bb) }) } in
    check "fresh_sound" (status_ok (E.api_fresh a a' (z b)) ((not alive.(b)) && alive'.(b)))
  done;
  !upstream_unsound

type cbyte = CVal | CUninit | CEsc

let replay_bytes () =
  for _ = 1 to cases do
    let n = rint 1 4 in
    let conc = List.init n (fun _ -> match rint 0 2 with 0 -> CVal | 1 -> CUninit | _ -> CEsc) in
    let abs = List.map (fun c ->
        { E.ab_val = c = CVal || rint 0 3 = 0; E.ab_uninit = c = CUninit || rint 0 3 = 0;
          E.ab_esc = c = CEsc || rint 0 3 = 0 }) conc in
    let all_init = List.for_all (fun c -> c <> CUninit) conc in
    let all_dang = List.for_all (fun c -> c = CEsc) conc in
    check "initialized_sound" (status_ok (E.api_initialized abs) all_init);
    check "dangling_sound" (status_ok (E.api_dangling abs) all_dang);
    let gam a c = match c with CVal -> a.E.ab_val | CUninit -> a.E.ab_uninit | CEsc -> a.E.ab_esc in
    if all_init then
      check "reduce_initialized_keeps"
        (match E.api_reduce_initialized abs with Some l -> List.for_all2 gam l conc | None -> false);
    if all_dang then
      check "reduce_dangling_keeps"
        (match E.api_reduce_dangling abs with Some l -> List.for_all2 gam l conc | None -> false)
  done

(* Under-approximation: brute-force witness search. *)
let reads (om : E.binding list) size o v =
  List.exists (fun bd ->
      Z.equal bd.E.b_value (z v) && Z.equal bd.E.b_voffset Z.zero && Z.equal bd.E.b_vsize (z size)
      && Z.leq bd.E.b_start (z o) && Z.leq (z (o + size - 1)) bd.E.b_stop
      && Z.equal (Z.erem (Z.sub (z o) bd.E.b_start) (z size)) Z.zero) om

let replay_under () =
  let upstream_unsound = ref 0 in
  for _ = 1 to cases do
    let size = [| 8; 16; 32 |].(rint 0 2) in
    let rec mk pos acc =
      if pos >= 256 then List.rev acc
      else
        let len = rint 1 80 in
        let vs = [| 8; 16; 32 |].(rint 0 2) in
        let bd = { E.b_start = z pos; E.b_stop = z (pos + len - 1); E.b_value = z (rint 0 3);
                   E.b_vsize = z vs; E.b_voffset = z (if rint 0 4 = 0 then 8 else 0) } in
        mk (pos + len) (bd :: acc)
    in
    let om = mk 0 [] in
    let mn = rint 0 100 and modu = [| 8; 16; 24; 32; 48 |].(rint 0 4) in
    let mx = mn + modu * rint 0 8 in
    let witness v =
      let rec go o = o <= mx && (reads om size o v || go (o + modu)) in go mn in
    List.iter (fun v -> check "under_sound" (witness (Z.to_int v)))
      (E.api_under om (z mn) (z mx) (z modu) (z size));
    if not (List.for_all (fun v -> witness (Z.to_int v)) (E.api_under_upstream om (z mn) (z mx) (z modu) (z size)))
    then incr upstream_unsound
  done;
  !upstream_unsound

let replay_labels () =
  for _ = 1 to cases do
    let pre = Array.init 3 (fun _ -> rint (-10) 10) and here = Array.init 3 (fun _ -> rint (-10) 10) in
    let widen k = let d = rint 0 3 in E.api_itv_range (Some (z (k - d))) (Some (z (k + d))) in
    let am arr = fun c -> let i = Z.to_int c in if i >= 0 && i < 3 then widen arr.(i) else E.api_itv_range None None in
    let a_pre = am pre and a_here = am here in
    let aenv : E.aenv = function
      | E.LPre | E.LOld -> if rint 0 5 = 0 then None else Some a_pre
      | E.LHere -> Some a_here
      | _ -> None in
    let cenv : E.cenv = function
      | E.LPre | E.LOld -> Some (fun c -> z pre.(Z.to_int c))
      | E.LHere -> Some (fun c -> z here.(Z.to_int c))
      | _ -> None in
    let c1 = rint 0 2 and c2 = rint 0 2 in
    let t1 = E.TAt (E.LPre, E.TAdd (E.TCell (z c1), E.TConst (z (rint (-3) 3)))) and t2 = E.TCell (z c2) in
    (match E.api_ceval_at cenv E.LHere t1, E.api_ceval_at cenv E.LHere t2 with
     | Some v1, Some v2 ->
       (match E.api_aeval_at aenv E.LHere t1 with
        | Some i -> check "at_eval_sound" (E.api_itv_mem v1 i)
        | None -> check "at_eval_top" true);
       check "le_at_sound" (status_ok (E.api_le_at aenv t1 t2) (Z.leq v1 v2))
     | _ -> check "at_eval_defined" false);
    check "missing_loop_entry_top" (E.api_aeval_at aenv E.LHere (E.TAt (E.LLoopEntry, E.TCell Z.zero)) = None)
  done

let all_status = [ E.STrue; E.SFalse; E.SUnknown ]

(* Behaviors: every pair of statuses and every small set of states. *)
let replay_behaviors () =
  let states = List.concat_map (fun a -> List.map (fun b -> (a, b)) [ 0; 1; 2 ]) [ 0; 1; 2 ] in
  let preds = [ (fun (a, b) -> a = b); (fun (a, b) -> a <> b); (fun (a, _) -> a = 1); (fun (_, b) -> b > 0);
                (fun _ -> true); (fun _ -> false) ] in
  let sound_for s_set p = function
    | E.STrue -> List.for_all p s_set | E.SFalse -> List.for_all (fun x -> not (p x)) s_set | E.SUnknown -> true in
  let upstream_unsound = ref 0 in
  let subsets = List.init 64 (fun m -> List.filteri (fun i _ -> (m lsr (i mod 6)) land 1 = 1 && i < 6) states) in
  List.iter (fun s_set ->
      List.iter (fun assumes ->
          List.iter (fun clause ->
              List.iter (fun a ->
                  List.iter (fun pst ->
                      (* the clause status is evaluated with no reduction (S itself) *)
                      if sound_for s_set assumes a && sound_for s_set clause pst then begin
                        let imp x = (not (assumes x)) || clause x in
                        check "behavior_clause_sound" (sound_for s_set imp (E.api_behavior_clause a pst));
                        check "for_behavior_sound" (sound_for s_set imp (E.api_for_behavior a pst));
                        if not (sound_for s_set imp (E.api_per_behavior_upstream a pst)) then incr upstream_unsound
                      end) all_status) all_status) preds) preds) subsets;
  check "active_behaviors_keeps_unknown" (E.api_active_behaviors all_status = [ true; false; true ]);
  !upstream_unsound

let replay_from () =
  let upstream_unsound = ref 0 in
  for _ = 1 to cases do
    let over = List.filter (fun _ -> rbool ()) [ 1; 2; 3; 4 ] in
    let under = if rbool () then over else List.filter (fun _ -> rbool ()) over in
    let deps_tbl = Array.init 6 (fun _ -> List.filter (fun _ -> rint 0 2 = 0) [ 10; 11; 12 ]) in
    let deps w = List.map z deps_tbl.(Z.to_int w) in
    let stated = List.filter (fun _ -> rbool ()) [ 10; 11; 12 ] in
    let spec_holds = List.for_all (fun w -> List.for_all (fun d -> List.mem d stated) deps_tbl.(w)) over in
    let zl = List.map z in
    if E.api_check_from (zl under) (zl over) (zl stated) deps = E.STrue then check "check_from_sound" spec_holds
    else check "check_from_sound" true;
    if E.api_check_from_upstream (zl under) (zl over) (zl stated) deps = E.STrue && not spec_holds then
      incr upstream_unsound
  done;
  List.iter (fun e -> List.iter (fun av ->
      check "use_spec_needs_hypothesis" (E.api_use_spec_post e av <> E.CValid || av)) [ true; false ]) all_status;
  !upstream_unsound

(* Mutants: wrong variants of verified operations that the checks above
   must reject on the same random instances. *)
let mutants () =
  let caught_neg = ref false in
  for _ = 1 to cases do
    let (a, x) = rand_ritv () in
    (* mutant 1: negation that keeps the bounds *)
    if not (mem a (Q.neg x)) && not (Q.equal x Q.zero) then caught_neg := true
  done;
  let caught_impl =
    (* mutant 2: emission that keeps the raw status, i.e. the upstream one *)
    E.api_per_behavior_upstream E.SUnknown E.SFalse = E.SFalse in
  [ ("negation_without_swap", !caught_neg); ("raw_status_emission", caught_impl) ]

(* Replay of the negative witnesses on their concrete inputs. *)
let witness_replays () =
  let st alive dead = { E.a_kind = (fun _ -> E.KHeap); E.a_life = (fun _ -> { E.may_alive = alive; E.may_dead = dead });
                        E.a_alloc = [ Z.one ] } in
  let p0 = [ (Z.one, E.api_itv_single Z.zero) ] in
  let half = E.EDivC (E.EVar, E.api_q (z 2) Z.one) in
  let bd s e v vs vo = { E.b_start = z s; E.b_stop = z e; E.b_value = z v; E.b_vsize = z vs; E.b_voffset = z vo } in
  let om = [ bd 0 47 7 32 0; bd 48 55 1 8 0; bd 56 63 7 32 24; bd 64 511 0 32 0 ] in
  let has7 l = List.exists (Z.equal (z 7)) l in
  let deps w = if Z.equal w Z.one || Z.equal w (z 2) then [ z 3 ] else [] in
  [ ("live_freeable_ignores_free",
     E.api_freeable_upstream (st false true) p0 = E.STrue, E.api_freeable (st false true) p0 = E.SFalse);
    ("live_extremum_real_empty_range_crash",
     E.api_extremum_upstream Z.zero (z 19) half = None,
     (match E.api_extremum Z.zero (z 19) half with Some v -> nmem v (Q.make (z 19) (z 2)) | None -> false));
    ("live_offsm_under_interval_misaligned",
     has7 (E.api_under_upstream om (z 32) (z 288) (z 32) (z 32)),
     not (has7 (E.api_under om (z 32) (z 288) (z 32) (z 32))));
    ("live_from_verify_under_assigns_zone",
     E.api_check_from_upstream [] [ Z.one; z 2 ] [] deps = E.STrue,
     E.api_check_from [] [ Z.one; z 2 ] [] deps = E.SUnknown);
    ("live_use_spec_post_valid_without_hyps",
     E.api_use_spec_post_upstream E.STrue false = E.CValid, E.api_use_spec_post E.STrue false = E.CUnknown);
    ("live_per_behavior_unknown_assumes_active",
     E.api_per_behavior_upstream E.SUnknown E.SFalse = E.SFalse, E.api_behavior_clause E.SUnknown E.SFalse = E.SUnknown);
    ("live_for_behavior_annot_raw_status",
     E.api_for_behavior_upstream E.SUnknown E.SFalse = E.SFalse, E.api_for_behavior E.SUnknown E.SFalse = E.SUnknown) ]

(* Classification of the doubles of the C99 oracle, as singletons, through
   the extracted predicates: "finite nan inf posinf neginf" as 1/0/u. *)
let oracle_values = [| 0.0; -0.0; 1.0; -1.0; 0.5; -2.5; 1e308; -1e308; 4.9e-324; -4.9e-324;
                       max_float; -.max_float; 3.0; 1e-5 |]

let singleton_classes () =
  let s = function E.STrue -> "1" | E.SFalse -> "0" | E.SUnknown -> "u" in
  let cls x =
    let v = if Float.is_nan x then E.FNaN else E.FItv (x, x, false) in
    String.concat " " [ s (E.api_is_finite v); s (E.api_is_nan v); s (E.api_is_infinite v);
                        s (E.api_is_plus_infinity v); s (E.api_is_minus_infinity v) ] in
  let entries = ref [] in
  Array.iteri (fun i x ->
      entries := (Printf.sprintf "dbl_%d" i, json_str (cls x))
                 :: (Printf.sprintf "dbl_x2_%d" i, json_str (cls (x *. 2.0))) :: !entries) oracle_values;
  entries := ("nan_0", json_str (cls Float.nan)) :: ("inf_0", json_str (cls infinity))
             :: ("minf_0", json_str (cls neg_infinity)) :: !entries;
  json_obj (List.rev !entries)

let main () =
  let d_json, d_ok = part_d () in
  let classes = singleton_classes () in
  replay_reals ();
  let extremum_crashes = replay_extremum () in
  let freeable_up = replay_lifetime () in
  replay_bytes ();
  let under_up = replay_under () in
  replay_labels ();
  let behav_up = replay_behaviors () in
  let from_up = replay_from () in
  let muts = mutants () in
  let wits = witness_replays () in
  let fam = Hashtbl.fold (fun k v acc -> (k, json_int v) :: acc) checks [] |> List.sort compare in
  let total = Hashtbl.fold (fun _ v acc -> acc + v) checks 0 in
  let e_ok = !failures = [] && List.for_all snd muts
             && List.for_all (fun (_, u, f) -> u && f) wits in
  let e_json = json_obj [
      "checks_total", json_int total;
      "checks_by_family", json_obj fam;
      "failures", json_int (List.length !failures);
      "failure_examples", json_list (List.map json_str !failures);
      "upstream_model_unsound_instances", json_obj [
        "extremum_crashes", json_int extremum_crashes;
        "freeable", json_int freeable_up;
        "under_approximation", json_int under_up;
        "per_behavior_emission", json_int behav_up;
        "check_from", json_int from_up ];
      "mutants", json_list (List.map (fun (n, c) -> json_obj [ "name", json_str n; "caught", json_bool c ]) muts);
      "witness_replays", json_list (List.map (fun (id, u, f) ->
          json_obj [ "id", json_str id; "upstream_model_reproduces", json_bool u; "verified_function_fixed", json_bool f ])
          wits);
      "status", json_str (if e_ok then "passed" else "failed") ] in
  let out = json_obj [
      "seed", json_int seed; "random_cases", json_int cases;
      "singleton_classes", classes;
      "part_d_direct_ocaml", json_obj [ "result", d_json; "status", json_str (if d_ok then "passed" else "failed") ];
      "part_e_extracted_core", e_json ] in
  let path = match Sys.getenv_opt "DIFF_PROBE_OUT" with Some p -> p | None -> "probe_de.json" in
  let ch = open_out_bin path in
  output_string ch out; output_char ch '\n'; close_out ch;
  Printf.printf "[diff] Parts D and E: direct checks %s, %d replay checks, probe status %s\n%!"
    (if d_ok then "passed" else "failed") total (if d_ok && e_ok then "passed" else "failed")

let () = main ()
