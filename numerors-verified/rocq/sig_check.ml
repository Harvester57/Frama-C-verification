(* Signature and witness smoke check for the extracted Numerors_core.
   verify.sh (gate 5) checks that the BEGIN/END SIGNATURE block lists exactly
   the api_* values of extracted/numerors_core_rocq.mli, replaces
   __API_VALS__ by their number, and links this file against the extraction
   and the audited Zarith shim.  Each SMOKE line replays one negative witness
   of NegativeWitnesses.v on the extracted code. *)

module M = Numerors_core_rocq

(* BEGIN SIGNATURE *)
module type NUMERORS_CORE = sig
  (* Field_interval over rationals *)
  val api_itv_singleton : M.q -> M.itv
  val api_itv_top : M.itv
  val api_itv_join : M.itv -> M.itv -> M.itv
  val api_itv_is_included : M.itv -> M.itv -> bool
  val api_itv_narrow : M.itv -> M.itv -> M.itv option
  val api_itv_neg : M.itv -> M.itv
  val api_itv_add : M.itv -> M.itv -> M.itv
  val api_itv_sub : M.itv -> M.itv -> M.itv
  val api_itv_mul : M.itv -> M.itv -> M.itv
  val api_itv_div : M.itv -> M.itv -> M.itv
  val api_itv_sqrt : M.itv -> M.itv
  val api_itv_backward_le : M.itv -> M.itv -> M.itv option
  val api_itv_backward_ge : M.itv -> M.itv -> M.itv option
  val api_itv_abs_bounds : M.itv -> (M.q * M.q) option
  val api_qsqrt_lo : M.q -> M.q
  val api_qsqrt_hi : M.q -> M.q
  val api_qlog2_floor : M.q -> Zarith_shim.z
  (* IEEE754 error semantics *)
  val api_elementary_abs : M.fmt -> M.itv -> M.itv
  val api_linear_exact : M.itv -> M.itv -> bool
  val api_pow2_of : M.itv -> Zarith_shim.z option
  val api_normal_range : M.fmt -> M.itv -> bool
  (* Numerors values *)
  val api_value_add : M.value -> M.value -> M.value
  val api_value_sub : M.value -> M.value -> M.value
  val api_value_mul : M.value -> M.value -> M.value
  val api_value_div : M.value -> M.value -> M.value
  val api_value_neg : M.value -> M.value
  val api_value_sqrt : M.value -> M.value
  val api_value_cast : M.fmt -> M.value -> M.value
  val api_value_int_cast : M.fmt -> M.itv0 -> M.value
  val api_value_double_interval : M.value -> M.value -> M.value
  val api_value_constant : M.fmt -> M.q -> M.value
  val api_value_backward_le : M.value -> M.value -> (M.value * M.value) option
  val api_value_backward_eq : M.value -> M.value -> (M.value * M.value) option
  val api_value_join : M.value -> M.value -> M.value
  val api_value_is_included : M.value -> M.value -> bool
  val api_value_narrow : M.value -> M.value -> M.value option
  val api_value_widen : M.q list -> M.q list -> M.value -> M.value -> M.value
  val api_value_make : M.itv -> M.itv -> M.fmt -> M.value
  (* Simple_memory domain *)
  val api_env_assign : Zarith_shim.z -> M.value -> M.env -> M.env
  val api_env_remove : Zarith_shim.z -> M.env -> M.env
  val api_env_join : M.env -> M.env -> M.env
  val api_env_is_included : M.env -> M.env -> bool
  val api_env_find : Zarith_shim.z -> M.env -> M.value option
  (* Upstream models (refuted) *)
  val api_elementary_upstream : M.fmt -> M.itv -> M.itv option
  val api_mul_exact_upstream : M.itv -> M.itv -> bool
  val api_linear_exact_master : M.itv -> M.itv -> bool
  val api_backward_gt_false_upstream : M.repr -> M.repr -> (M.itv * M.itv) option
  val api_backward_ne_false_upstream : M.repr -> M.repr -> M.itv option
  val api_int_cast_upstream : M.fmt -> M.itv0 -> M.value
  val api_double_interval_upstream : M.repr -> M.repr -> M.value
  val api_exported_ops : Zarith_shim.z
end
(* END SIGNATURE *)

module Check : NUMERORS_CORE = M

let q n d : M.q = { M.qnum = n; M.qden = d }
let qi n = q (Z.of_int n) Z.one
let pow2 k = Z.shift_left Z.one k
let sgl x : M.itv = { M.lo = Some x; M.hi = Some x }
let itv a b : M.itv = { M.lo = Some a; M.hi = Some b }
let q_le (a : M.q) (b : M.q) = Z.leq (Z.mul a.M.qnum b.M.qden) (Z.mul b.M.qnum a.M.qden)
let q_sub (a : M.q) (b : M.q) =
  q (Z.sub (Z.mul a.M.qnum b.M.qden) (Z.mul b.M.qnum a.M.qden)) (Z.mul a.M.qden b.M.qden)
let mem (i : M.itv) x =
  (match i.M.lo with None -> true | Some l -> q_le l x)
  && (match i.M.hi with None -> true | Some h -> q_le x h)
let zero = sgl (qi 0)
let fail () = exit 3

let () =
  (* 1. bug_elementary_log2_zero (#130): a float interval [0 .. 0] crashes upstream. *)
  let e400 = q Z.one (Z.pow (Z.of_int 10) 400) in
  let ap = Check.api_itv_mul (Check.api_itv_add (sgl e400) (sgl (q (Z.neg Z.one) (Z.pow (Z.of_int 10) 400)))) (sgl (qi 3)) in
  if Check.api_mul_exact_upstream (sgl e400) (sgl (qi 3)) then fail ();
  if Check.api_elementary_upstream M.F64 ap <> None then fail ();
  let e = Check.api_elementary_abs M.F64 ap in
  if not (mem e (qi 0)) then fail ();
  print_endline "SMOKE bug_elementary_log2_zero ok";

  (* 2. bug_pow2_scaling_underflow (#131): 3 * 2^-1074 * 0.5 is rounded. *)
  let x3 = q (Z.of_int 3) (pow2 1074) and half = q Z.one (Z.of_int 2) in
  if not (Check.api_mul_exact_upstream (sgl x3) (sgl half)) then fail ();
  if Check.api_normal_range M.F64 (Check.api_itv_mul (sgl x3) (sgl half)) then fail ();
  print_endline "SMOKE bug_pow2_scaling_underflow ok";

  (* 3. bug_backward_compare_on_reals (#132): a = 1e16 + 1.0, b = 1e16. *)
  let e16 = Z.pow (Z.of_int 10) 16 in
  let ra = { M.exact = sgl (q (Z.succ e16) Z.one); absolute = itv (qi (-1)) (qi 1);
             relative = Check.api_itv_top; format = M.F64 } in
  let rb = { M.exact = sgl (q e16 Z.one); absolute = zero; relative = zero; format = M.F64 } in
  if Check.api_backward_gt_false_upstream ra rb <> None then fail ();
  if Check.api_backward_ne_false_upstream ra rb <> None then fail ();
  (match Check.api_value_backward_le (M.VRepr ra) (M.VRepr rb) with
   | Some (M.VRepr a', _) -> if not (mem a'.M.exact (q (Z.succ e16) Z.one)) then fail ()
   | _ -> fail ());
  (match Check.api_value_backward_eq (M.VRepr ra) (M.VRepr rb) with Some _ -> () | None -> fail ());
  print_endline "SMOKE bug_backward_compare_on_reals ok";

  (* 4. bug_int_to_float_cast_exact (#133): (float) 16777217. *)
  let n24 = Z.succ (pow2 24) in
  let iv = { M.min = Some n24; M.max = Some n24; M.rem = Z.zero; M.modu = Z.one } in
  (match Check.api_int_cast_upstream M.F32 iv with
   | M.VRepr r -> if mem r.M.absolute (qi (-1)) then fail ()
   | _ -> fail ());
  (match Check.api_value_int_cast M.F32 iv with
   | M.VRepr r -> if not (mem r.M.absolute (qi (-1))) then fail ()
   | _ -> fail ());
  print_endline "SMOKE bug_int_to_float_cast_exact ok";

  (* 5. bug_sqrt_infinite_bound_hang (#134): sqrt of [1 .. +inf] terminates. *)
  let s = Check.api_itv_sqrt { M.lo = Some (qi 1); M.hi = None } in
  if s.M.hi <> None then fail ();
  print_endline "SMOKE bug_sqrt_infinite_bound_hang ok";

  (* 6. bug_sqrt_absolute_scale (#135): x = 1/16, error 1/2, sqrt error 1/2. *)
  let v = M.VRepr { M.exact = sgl (q Z.one (Z.of_int 16)); absolute = sgl half;
                    relative = Check.api_itv_top; format = M.F64 } in
  (match Check.api_value_sqrt v with
   | M.VRepr r -> if not (mem r.M.absolute half) then fail ()
   | _ -> fail ());
  print_endline "SMOKE bug_sqrt_absolute_scale ok";

  (* 7. bug_double_interval_real_bounds (#136): bound (double)0.1f. *)
  let f01 = q (Z.of_int 13421773) (pow2 27) and tenth = q Z.one (Z.of_int 10) in
  let r0 = { M.exact = zero; absolute = zero; relative = zero; format = M.F64 } in
  let rb' = { M.exact = sgl tenth; absolute = sgl (q_sub f01 tenth); relative = Check.api_itv_top;
              format = M.F64 } in
  (match Check.api_double_interval_upstream r0 rb' with
   | M.VRepr r -> if mem r.M.exact f01 then fail ()
   | _ -> fail ());
  (match Check.api_value_double_interval (M.VRepr r0) (M.VRepr rb') with
   | M.VRepr r -> if not (mem r.M.exact f01) then fail ()
   | _ -> fail ());
  print_endline "SMOKE bug_double_interval_real_bounds ok";

  (* 8. bug_represents_double_rounding (#137): 1 + 2^-24 + 10^-35 as a float. *)
  let p35 = Z.pow (Z.of_int 10) 35 in
  let den = Z.mul (pow2 24) p35 in
  let qdr = q (Z.add (Z.add den p35) (pow2 24)) den in
  let w = q (Z.succ (pow2 23)) (pow2 23) in
  (match Check.api_value_constant M.F32 qdr with
   | M.VRepr r -> if not (mem r.M.absolute (q_sub w qdr)) then fail ()
   | _ -> fail ());
  print_endline "SMOKE bug_represents_double_rounding ok";

  (* 9. bug_cast_singleton_real_rounding (#138): g = fl32(0.1) - 0.09375. *)
  let r160 = q Z.one (Z.of_int 160) and g1 = q (Z.of_int 838861) (pow2 27) in
  let vg = M.VRepr { M.exact = sgl r160; absolute = sgl (q_sub g1 r160); relative = Check.api_itv_top;
                     format = M.F64 } in
  (match Check.api_value_cast M.F32 vg with
   | M.VRepr r -> if not (mem r.M.absolute (q_sub g1 r160)) then fail ()
   | _ -> fail ());
  print_endline "SMOKE bug_cast_singleton_real_rounding ok";

  (* 10. bug_sterbenz_zero_endpoint (#139): [0 .. 4] - [0 .. 1]. *)
  let i04 = itv (qi 0) (qi 4) and i01 = itv (qi 0) (qi 1) in
  if not (Check.api_linear_exact_master i04 i01) then fail ();
  if Check.api_linear_exact i04 i01 then fail ();
  print_endline "SMOKE bug_sterbenz_zero_endpoint ok";

  let n = Z.to_int Check.api_exported_ops in
  if n <> __API_VALS__ - 1 then fail ();
  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml NUMERORS_CORE signature + witness smoke checks passed."
