(* Parts D and E of the Numerors_core differential suite.

   Loaded into Frama-C (frama-c -load-module diff_probe.cmxs), it calls the
   live Eva modules directly: Fclib.Rational, Eva Field_interval.Make, and
   IEEE754.Make instantiated with a copy of the Numerors model of
   plugins/eva/src/domains/numerors/domain.ml (lines 34-104, the module is
   not exported).  The same cases run on the verified extraction
   (Numerors_core_rocq).  Concrete truth: exact rationals (Zarith) and the
   OCaml binary64 operations (correctly rounded, round to nearest even).

   Writes DIFF_OUT (JSON); exits 0 when every check passed. *)

open Frama_c_kernel
open Fclib
open Eva__

module Identity = struct
  include Identity
  type context = unit
  let resolve () x = x
end

module A = Field_interval.Make (Rational) (Identity)

(* plugins/eva/src/domains/numerors/domain.ml, Model (verbatim logic). *)
module Model = struct
  module Scalar = Rational
  type scalar = Rational.t
  module Context = Unit_context
  module Computation = Identity
  type 'a computation = 'a Computation.t
  module Additive = A
  module Multiplicative = A
  module Exact = A
  module Absolute = A
  module Relative = A
  type exact = A.t
  type absolute = A.t
  type relative = A.t
  let name = "Numerors.Value"
  let between lower upper = A.join (A.singleton lower) (A.singleton upper)
  let new_absolute_elementary_error _ bound =
    let upper = Scalar.abs bound in between (Scalar.neg upper) upper
  let new_relative_elementary_error _ bound =
    let upper = Scalar.abs bound in between (Scalar.neg upper) upper
  let mode () = Parameters.NumerorsInteraction.get ()
  let do_reduce_absolute_with_relative () = List.mem (mode ()) [ "absolute"; "both" ]
  let do_reduce_relative_with_absolute () = List.mem (mode ()) [ "relative"; "both" ]
  let recompute_absolute ~(exact : exact) ~(relative : relative) = A.(exact * relative)
  let recompute_relative ~(exact : exact) ~(absolute : absolute) = A.(absolute / exact)
  let a_x_plus_b_y_over_x_plus_y ~a ~x ~b ~y =
    let bounds s = let b = A.bounds s in [ b.Field.lower ; b.Field.upper ] in
    let permutations l r = List.(map (fun l -> map (fun r -> l, r) r) l |> flatten) in
    let compute ((a, x), (b, y)) = Scalar.((a * x + b * y) / (x + y)) in
    let ax = permutations (bounds a) (bounds x) in
    let by = permutations (bounds b) (bounds y) in
    let values = List.map compute (permutations ax by) in
    let lower = List.fold_left Scalar.min Scalar.pos_inf values in
    let upper = List.fold_left Scalar.max Scalar.neg_inf values in
    between lower upper
end

module N = IEEE754.Make (Model)
module E = Numerors_core_rocq

(* ------------------------------------------------------------------------ *)
(* Conversions and helpers.                                                 *)
(* ------------------------------------------------------------------------ *)

let to_e (q : Q.t) : E.q = { E.qnum = Q.num q; E.qden = Q.den q }
let of_e (q : E.q) : Q.t = Q.make q.E.qnum q.E.qden
let a_itv lo hi = A.between lo hi
let e_itv lo hi : E.itv = { E.lo = Some (to_e lo); E.hi = Some (to_e hi) }

(* An upstream bound may be infinite (Zarith 1/0): it becomes an open bound. *)
let finite q = match Q.classify q with Q.ZERO | Q.NZERO -> true | Q.INF | Q.MINF | Q.UNDEF -> false
let e_itv_ext lo hi : E.itv =
  { E.lo = (if finite lo then Some (to_e lo) else None); E.hi = (if finite hi then Some (to_e hi) else None) }
let a_mem (i : A.t) x =
  let b = A.bounds i in
  Q.leq b.Field.lower x && Q.leq x b.Field.upper
let e_mem (i : E.itv) x =
  (match i.E.lo with None -> true | Some l -> Q.leq (of_e l) x)
  && (match i.E.hi with None -> true | Some h -> Q.leq x (of_e h))
let e_sub (a : E.itv) (b : E.itv) = (* is a included in b *)
  E.api_itv_is_included a b

let checks = ref []
let record name ok detail = checks := (name, ok, detail) :: !checks
let counters = Hashtbl.create 16
let bump k = Hashtbl.replace counters k (1 + try Hashtbl.find counters k with Not_found -> 0)
let count k = try Hashtbl.find counters k with Not_found -> 0

let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42
let cases = try int_of_string (Sys.getenv "DIFF_RANDOM_CASES") with _ -> 3000

let rand_q () =
  let n = Random.int 2001 - 1000 and d = 1 + Random.int 64 in
  Q.make (Z.of_int n) (Z.of_int d)

let rand_itv () =
  let a = rand_q () and b = rand_q () in
  if Q.leq a b then (a, b) else (b, a)

let points (lo, hi) =
  let mid = Q.div (Q.add lo hi) (Q.of_int 2) in
  let r = Q.add lo (Q.mul (Q.sub hi lo) (Q.of_ints (Random.int 97) 97)) in
  [ lo; hi; mid; r ]

(* A double with a full mantissa in [2^-20, 2^20], random sign. *)
let rand_double () =
  let m = Random.float 1.0 +. 1.0 in
  let x = ldexp m (Random.int 41 - 20) in
  if Random.bool () then -. x else x

let ctx = { Abstract_value.from_domains = () }
let dbl = Typed_float.Double
let n_single (x : Q.t) = N.make (A.singleton x) A.zero A.zero dbl

let e_single (x : Q.t) : E.value =
  E.VRepr { E.exact = E.api_itv_singleton (to_e x); absolute = E.api_itv_singleton (to_e Q.zero);
            relative = E.api_itv_singleton (to_e Q.zero); format = E.F64 }

let e_abs (v : E.value) = match v with E.VRepr r -> Some r.E.absolute | _ -> None

(* ------------------------------------------------------------------------ *)
(* D1: Rational.log2 and the elementary crash (#130).                       *)
(* ------------------------------------------------------------------------ *)

let d1 () =
  let crashed = try ignore (Rational.log2 Rational.zero); false with Invalid_argument _ -> true in
  record "D1_rational_log2_zero_raises" crashed "Rational.log2 0 raises Invalid_argument";
  let e400 = Q.make Z.one (Z.pow (Z.of_int 10) 400) in
  let x = N.make (A.singleton e400) (A.singleton (Q.neg e400)) (A.singleton Q.minus_one) dbl in
  let three = n_single (Q.of_int 3) in
  let upstream_crash = try ignore N.(x * three); false with Invalid_argument _ -> true in
  record "D1_upstream_mul_crashes_on_zero_float_interval" upstream_crash
    "IEEE754.Make.( * ): fl(1e-400) * 3.0 raises Invalid_argument";
  let ex = E.VRepr { E.exact = E.api_itv_singleton (to_e e400);
                     absolute = E.api_itv_singleton (to_e (Q.neg e400));
                     relative = E.api_itv_top; format = E.F64 } in
  let r = E.api_value_mul ex (e_single (Q.of_int 3)) in
  record "E1_extracted_mul_zero_error" (match e_abs r with
      | Some a -> e_mem a (Q.neg (Q.mul e400 (Q.of_int 3)))
      | None -> true)
    "extracted mul keeps the propagated error -3e-400, elementary error 0"

(* ------------------------------------------------------------------------ *)
(* D2: Rational.sqrt bounds (finite positive rationals).                    *)
(* ------------------------------------------------------------------------ *)

let d2 () =
  for _ = 1 to cases / 10 do
    let q = Q.make (Z.of_int (1 + Random.int 100000)) (Z.of_int (1 + Random.int 997)) in
    let b = Rational.sqrt q in
    let sound lo hi = Q.leq (Q.mul lo lo) q && Q.leq q (Q.mul hi hi) && Q.leq Q.zero lo in
    if not (sound b.Field.lower b.Field.upper) then bump "D2_upstream_sqrt_unsound";
    let lo = of_e (E.api_qsqrt_lo (to_e q)) and hi = of_e (E.api_qsqrt_hi (to_e q)) in
    if not (sound lo hi) then bump "E2_extracted_sqrt_unsound";
    if Q.gt (Q.sub hi lo) (Q.make Z.one (Z.pow (Z.of_int 10) 32)) then bump "E2_extracted_sqrt_imprecise";
    bump "D2_cases"
  done;
  record "D2_upstream_sqrt_sound" (count "D2_upstream_sqrt_unsound" = 0) "lower^2 <= q <= upper^2";
  record "E2_extracted_sqrt_sound_and_precise"
    (count "E2_extracted_sqrt_unsound" = 0 && count "E2_extracted_sqrt_imprecise" = 0)
    "lower^2 <= q <= upper^2, width <= 1e-32"

(* ------------------------------------------------------------------------ *)
(* D3: Field_interval on random finite intervals (soundness, precision).    *)
(* ------------------------------------------------------------------------ *)

let d3 () =
  let binops = [
    ("add", (fun a b -> A.( + ) a b), E.api_itv_add, Q.add, fun _ -> true);
    ("sub", (fun a b -> A.( - ) a b), E.api_itv_sub, Q.sub, fun _ -> true);
    ("mul", (fun a b -> A.( * ) a b), E.api_itv_mul, Q.mul, fun _ -> true);
    ("div", (fun a b -> A.( / ) a b), E.api_itv_div, Q.div, fun y -> not (Q.equal y Q.zero));
    ("join_l", A.join, E.api_itv_join, (fun x _ -> x), fun _ -> true);
  ] in
  for _ = 1 to cases do
    let (l1, h1) = rand_itv () and (l2, h2) = rand_itv () in
    let a1 = a_itv l1 h1 and a2 = a_itv l2 h2 in
    let e1 = e_itv l1 h1 and e2 = e_itv l2 h2 in
    List.iter (fun (name, fa, fe, fq, ok_y) ->
        let ra = fa a1 a2 and re = fe e1 e2 in
        List.iter (fun x ->
            List.iter (fun y ->
                if ok_y y then begin
                  let z = fq x y in
                  if not (a_mem ra z) then bump ("D3_upstream_unsound_" ^ name);
                  if not (e_mem re z) then bump ("E3_extracted_unsound_" ^ name)
                end) (points (l2, h2))) (points (l1, h1));
        let rb = A.bounds ra in
        let ra_e = e_itv_ext rb.Field.lower rb.Field.upper in
        if e_sub re ra_e && e_sub ra_e re then bump ("D3_equal_" ^ name)
        else if e_sub ra_e re then bump ("D3_extracted_wider_" ^ name)
        else bump ("D3_upstream_wider_" ^ name)) binops;
    (* narrow and backward comparisons *)
    (match A.narrow a1 a2, E.api_itv_narrow e1 e2 with
     | `Bottom, None -> ()
     | `Value _, Some _ -> ()
     | _ -> bump "D3_narrow_disagree");
    bump "D3_cases"
  done;
  let unsound p =
    Hashtbl.fold (fun k v acc -> if String.length k > String.length p
                                     && String.sub k 0 (String.length p) = p then acc + v else acc)
      counters 0 in
  record "D3_upstream_field_interval_sound" (unsound "D3_upstream_unsound" = 0) "sampled points";
  record "E3_extracted_field_interval_sound" (unsound "E3_extracted_unsound" = 0) "sampled points";
  record "D3_narrow_agrees" (count "D3_narrow_disagree" = 0) "bottom iff bottom"

(* ------------------------------------------------------------------------ *)
(* D4: IEEE754 values on random binary64 singletons (interaction both).     *)
(* ------------------------------------------------------------------------ *)

let fop op a b = match op with
  | "+" -> a +. b | "-" -> a -. b | "*" -> a *. b | _ -> a /. b

let qop op a b = match op with
  | "+" -> Q.add a b | "-" -> Q.sub a b | "*" -> Q.mul a b | _ -> Q.div a b

let nop op a b = match op with
  | "+" -> N.(a + b) | "-" -> N.(a - b) | "*" -> N.(a * b) | _ -> N.(a / b)

let eop op a b = match op with
  | "+" -> E.api_value_add a b | "-" -> E.api_value_sub a b
  | "*" -> E.api_value_mul a b | _ -> E.api_value_div a b

let d4 () =
  Parameters.NumerorsInteraction.set "both";
  List.iter (fun op ->
      for _ = 1 to cases / 4 do
        let a = rand_double () and b = rand_double () in
        let f = fop op a b in
        let err = Q.sub (Q.of_float f) (qop op (Q.of_float a) (Q.of_float b)) in
        let rn = nop op (n_single (Q.of_float a)) (n_single (Q.of_float b)) in
        let abs_n = N.absolute rn in
        if not (a_mem abs_n err) then bump ("D4_upstream_unsound_" ^ op);
        (match e_abs (eop op (e_single (Q.of_float a)) (e_single (Q.of_float b))) with
         | Some ae ->
           if not (e_mem ae err) then bump ("E4_extracted_unsound_" ^ op)
         | None -> bump ("E4_extracted_top_" ^ op));
        bump "D4_cases"
      done) [ "+"; "-"; "*"; "/" ];
  let total p = List.fold_left (fun acc op -> acc + count (p ^ op)) 0 [ "+"; "-"; "*"; "/" ] in
  record "D4_upstream_ieee754_sound_on_singletons" (total "D4_upstream_unsound_" = 0)
    "binary64 operands in [2^-20, 2^20], interaction both";
  record "E4_extracted_value_sound_on_singletons" (total "E4_extracted_unsound_" = 0)
    "same cases on the extraction"

(* ------------------------------------------------------------------------ *)
(* D5: API-level reproductions of the witnesses; E5: the extraction.        *)
(* ------------------------------------------------------------------------ *)

let d5 () =
  (* #131: 3 * 2^-1074 * 0.5 *)
  let x3 = Q.make (Z.of_int 3) (Z.shift_left Z.one 1074) and half = Q.make Z.one (Z.of_int 2) in
  let r = N.(n_single x3 * n_single half) in
  let true_err = Q.sub (Q.make Z.one (Z.shift_left Z.one 1073)) (Q.mul x3 half) in
  record "D5_pow2_scaling_underflow_reproduced" (not (a_mem (N.absolute r) true_err))
    "upstream absolute excludes the rounding error 2^-1075";
  (match e_abs (E.api_value_mul (e_single x3) (e_single half)) with
   | Some ae -> record "E5_pow2_scaling_underflow_fixed" (e_mem ae true_err) "extracted contains it"
   | None -> record "E5_pow2_scaling_underflow_fixed" true "extracted top");
  (* #132: backward Gt on a = 1e16 + 1 (real), b = 1e16 *)
  let e16 = Q.of_bigint (Z.pow (Z.of_int 10) 16) in
  let a = N.make (A.singleton (Q.add e16 Q.one)) (A.between Q.minus_one Q.one) A.top dbl in
  let b = n_single e16 in
  let bottom = match N.backward_binop ctx ~input_type:Cil_const.doubleType
                       ~resulting_type:Cil_const.intType Eva_ast.Gt ~left:a ~right:b ~result:N.zero with
    | `Bottom -> true | `Value _ -> false in
  record "D5_backward_compare_on_reals_reproduced" bottom "upstream backward_binop Gt false gives Bottom";
  let ea = E.VRepr { E.exact = E.api_itv_singleton (to_e (Q.add e16 Q.one));
                     absolute = e_itv Q.minus_one Q.one; relative = E.api_itv_top; format = E.F64 } in
  record "E5_backward_compare_on_reals_fixed"
    (E.api_value_backward_le ea (e_single e16) <> None) "extracted keeps the pair";
  (* #135: sqrt propagation under interaction none: x = 1/16, f = 9/16 *)
  Parameters.NumerorsInteraction.set "none";
  let v = N.make (A.singleton (Q.of_ints 1 16)) (A.singleton (Q.of_ints 1 2)) (A.singleton (Q.of_int 8)) dbl in
  let s = N.sqrt v in
  record "D5_sqrt_absolute_scale_reproduced" (not (a_mem (N.absolute s) (Q.of_ints 1 2)))
    "upstream (none) absolute excludes 3/4 - 1/4";
  Parameters.NumerorsInteraction.set "both";
  let ev = E.VRepr { E.exact = E.api_itv_singleton (to_e (Q.of_ints 1 16));
                     absolute = E.api_itv_singleton (to_e (Q.of_ints 1 2)); relative = E.api_itv_top;
                     format = E.F64 } in
  (match e_abs (E.api_value_sqrt ev) with
   | Some ae -> record "E5_sqrt_absolute_scale_fixed" (e_mem ae (Q.of_ints 1 2)) "extracted contains 1/2"
   | None -> record "E5_sqrt_absolute_scale_fixed" true "extracted top");
  (* #138: (float) g for g = fl32(0.1) - 0.09375, real 1/160 *)
  let g = Q.make (Z.of_int 838861) (Z.shift_left Z.one 27) and r160 = Q.of_ints 1 160 in
  let vg = N.make (A.singleton r160) (A.singleton (Q.sub g r160)) (A.singleton (Q.div (Q.sub g r160) r160)) dbl in
  let cast = N.forward_cast ctx ~src_type:(Eval_typ.TSFloat Cil_types.FDouble)
      ~dst_type:(Eval_typ.TSFloat Cil_types.FFloat) vg in
  (match cast with
   | `Value c ->
     record "D5_cast_singleton_real_rounding_reproduced" (not (a_mem (N.absolute c) (Q.sub g r160)))
       "upstream absolute excludes g - 1/160"
   | `Bottom -> record "D5_cast_singleton_real_rounding_reproduced" false "bottom");
  let eg = E.VRepr { E.exact = E.api_itv_singleton (to_e r160); absolute = E.api_itv_singleton (to_e (Q.sub g r160));
                     relative = E.api_itv_top; format = E.F64 } in
  (match e_abs (E.api_value_cast E.F32 eg) with
   | Some ae -> record "E5_cast_singleton_real_rounding_fixed" (e_mem ae (Q.sub g r160)) "extracted contains it"
   | None -> record "E5_cast_singleton_real_rounding_fixed" true "extracted top");
  (* #139, a regression of master: [0 .. 4] - [0 .. 1] is declared exact there, and keeps an error on
     34.0~beta. run_diff.sh says in LIVE_TARGET which of the two this Frama-C is. *)
  let l = N.make (A.between Q.zero (Q.of_int 4)) A.zero A.zero dbl in
  let r' = N.make (A.between Q.zero Q.one) A.zero A.zero dbl in
  let d = N.(l - r') in
  let ab = A.bounds (N.absolute d) in
  let zero_error = Q.equal ab.Field.lower Q.zero && Q.equal ab.Field.upper Q.zero in
  (match (try Sys.getenv "LIVE_TARGET" with Not_found -> "beta") with
   | "master" ->
     record "D5_sterbenz_zero_endpoint_reproduced" zero_error "master declares [0 .. 4] - [0 .. 1] exact"
   | _ ->
     record "D5_sterbenz_zero_endpoint_control_beta" (not zero_error)
       "34.0~beta keeps a non-zero error (the master regression is checked live)");
  record "E5_sterbenz_zero_endpoint_fixed"
    (not (E.api_linear_exact (e_itv Q.zero (Q.of_int 4)) (e_itv Q.zero Q.one))) "not exact"

(* ------------------------------------------------------------------------ *)
(* Report.                                                                   *)
(* ------------------------------------------------------------------------ *)

let json_escape s = String.concat "\\\"" (String.split_on_char '"' s)

let () =
  Random.init seed;
  let run name f = try f () with e -> record (name ^ "_exception") false (Printexc.to_string e) in
  run "D1" d1; run "D2" d2; run "D3" d3; run "D4" d4; run "D5" d5;
  let checks = List.rev !checks in
  let passed = List.for_all (fun (_, ok, _) -> ok) checks in
  let out = try Sys.getenv "DIFF_OUT" with Not_found -> "probe.json" in
  let oc = open_out out in
  Printf.fprintf oc "{\n \"passed\": %b,\n \"seed\": %d,\n \"random_cases\": %d,\n \"checks\": [\n" passed seed cases;
  List.iteri (fun i (n, ok, d) ->
      Printf.fprintf oc "  {\"name\": \"%s\", \"ok\": %b, \"detail\": \"%s\"}%s\n" n ok (json_escape d)
        (if i = List.length checks - 1 then "" else ",")) checks;
  Printf.fprintf oc " ],\n \"counters\": {\n";
  let ks = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) counters []) in
  List.iteri (fun i (k, v) ->
      Printf.fprintf oc "  \"%s\": %d%s\n" k v (if i = List.length ks - 1 then "" else ",")) ks;
  Printf.fprintf oc " }\n}\n";
  close_out oc;
  List.iter (fun (n, ok, _) -> Printf.printf "[probe] %s %s\n" (if ok then "ok  " else "FAIL") n) checks;
  if not passed then exit 1
