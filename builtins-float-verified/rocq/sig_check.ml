(* Signature and witness smoke check for the extracted BuiltinsFloat_core.
   verify.sh (gate 5) checks that the BEGIN/END SIGNATURE block lists exactly
   the api_* values of extracted/builtins_float_core_rocq.mli, replaces
   __API_VALS__ by their number, and links this file against the extraction,
   the Zarith shim and the audited Float shim.  The libm arguments are the
   host OCaml functions (Float.pow, Float.rem, ...), i.e. the C libm. *)

module M = Builtins_float_core_rocq

(* BEGIN SIGNATURE *)
module type BUILTINS_FLOAT_CORE = sig
  (* Float_interval transformers behind builtins_float.ml *)
  val api_exp : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_atan : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_log : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_log10 : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_asin : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_acos : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_cos : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_sin : M.fprec -> (M.fl -> M.fl) -> M.fv -> M.fv
  val api_pow : M.fprec -> (M.fl -> M.fl -> M.fl) -> M.fv -> M.fv -> M.fv
  val api_pow_upstream : M.fprec -> (M.fl -> M.fl -> M.fl) -> M.fv -> M.fv -> M.fv
  val api_fmod : M.fprec -> (M.fl -> M.fl -> M.fl) -> M.fv -> M.fv -> M.fv
  val api_atan2 : M.fprec -> (M.fl -> M.fl -> M.fl) -> M.fv -> M.fv -> M.fv
  val api_sqrt : M.fprec -> M.fv -> M.fv
  val api_fabs : M.fprec -> M.fv -> M.fv
  val api_floor : M.fprec -> M.fv -> M.fv
  val api_ceil : M.fprec -> M.fv -> M.fv
  val api_trunc : M.fprec -> M.fv -> M.fv
  val api_round : M.fprec -> M.fv -> M.fv
  val api_next_float : M.fprec -> M.fl -> M.fl
  val api_prev_float : M.fprec -> M.fl -> M.fl
  val api_pi_up : M.fprec -> M.fl
  (* Cvalue wrapper (arity1 / arity2 / remove_special_float) *)
  val api_remove_special : M.fprec -> M.special_float_mode -> M.fv -> M.fv option
  val api_builtin_arity1_double : M.special_float_mode -> (M.fv -> M.fv) -> M.cval -> M.cval list
  val api_builtin_arity2_double : M.special_float_mode -> (M.fv -> M.fv -> M.fv) -> M.cval -> M.cval -> M.cval list
  val api_builtin_arity1_float : M.special_float_mode -> (M.fv -> M.fv) -> M.cval -> M.cval list
  val api_builtin_arity2_float : M.special_float_mode -> (M.fv -> M.fv -> M.fv) -> M.cval -> M.cval -> M.cval list
  (* Split, watchpoint and min/max builtins *)
  val api_split_v : Zarith_shim.z -> M.split_val -> M.split_val list
  val api_aux_split : Zarith_shim.z -> M.split_val -> M.split_outcome
  val api_aux_split_upstream : Zarith_shim.z -> M.split_val -> M.split_outcome
  val api_add_watch : Zarith_shim.z option -> Zarith_shim.z option -> M.split_val -> M.split_val M.watch_outcome
  val api_add_watch_upstream : Zarith_shim.z option -> Zarith_shim.z option -> M.split_val -> M.split_val M.watch_outcome
  val api_abstract_min : Zarith_shim.z list -> Zarith_shim.z option
  val api_abstract_max : Zarith_shim.z list -> Zarith_shim.z option
  (* Contract-only builtins *)
  val api_interval_contract : Zarith_shim.z -> Zarith_shim.z -> (Zarith_shim.z * Zarith_shim.z) option
  val api_float_interval_contract : M.fprec -> M.fl -> M.fl -> M.fcontract
  (* Operation count (single source of truth) *)
  val api_exported_ops : Zarith_shim.z
end
(* END SIGNATURE *)

module Check : BUILTINS_FLOAT_CORE = M

let zi = Z.of_int
let itv b e n = M.FItv (b, e, n)

let mem_f x v =
  match v with
  | M.FNaN -> Float.is_nan x
  | M.FItv (b, e, n) ->
    if Float.is_nan x then n
    else Float_shim.f_total_compare b x <= 0 && Float_shim.f_total_compare x e <= 0

let () =
  (* 1. bug_pow_nan_special_values (#106): pow(NaN, [-0..1]) and pow([0..1], NaN) contain 1. *)
  let y01 = itv (-0.0) 1.0 false and x01 = itv 0.0 1.0 false in
  assert (Check.api_pow_upstream M.Double Float.pow M.FNaN y01 = M.FNaN);
  assert (Check.api_pow_upstream M.Double Float.pow x01 M.FNaN = M.FNaN);
  assert (mem_f (Float.pow Float.nan 0.0) (Check.api_pow M.Double Float.pow M.FNaN y01));
  assert (mem_f (Float.pow 1.0 Float.nan) (Check.api_pow M.Double Float.pow x01 M.FNaN));
  print_endline "SMOKE bug_pow_nan_special_values ok";

  (* 2. bug_split_level_overflow (#107): a split level of 2^62 crashes upstream. *)
  let s = { M.sv_set = [ zi 0; zi 1; zi 2; zi 3 ]; sv_uninit = false } in
  let big = Z.shift_left Z.one 62 in
  assert (Check.api_aux_split_upstream big s = M.SplitCrash);
  (match Check.api_aux_split big s with
   | M.SplitStates l -> assert (List.length l = 4)
   | M.SplitCrash -> assert (1 = 0));
  print_endline "SMOKE bug_split_level_overflow ok";

  (* 3. bug_watch_outside_fatal (#110): a non-constant size is ignored. *)
  assert (Check.api_add_watch_upstream None (Some (zi 2)) s = M.WatchFatal);
  assert (Check.api_add_watch None (Some (zi 2)) s = M.WatchStates [ s ]);
  print_endline "SMOKE bug_watch_outside_fatal ok";

  (* 4. Wrapper: pointer topified, bottom gives no state, sqrt(-1) in non-finite mode gives no state. *)
  let ptr = M.CVMap [ (Z.one, M.ISet [ zi 4 ]) ] in
  (match Check.api_builtin_arity1_double M.SF_NonFinite (Check.api_sqrt M.Double) ptr with
   | [ M.CVTop (_, _) ] -> ()
   | _ -> assert (1 = 0));
  assert (Check.api_builtin_arity1_double M.SF_None (Check.api_sqrt M.Double) (M.CVMap []) = []);
  let neg1 = M.CVMap [ (Z.zero, M.IFloat64 (itv (-1.0) (-1.0) false)) ] in
  assert (Check.api_builtin_arity1_double M.SF_NonFinite (Check.api_sqrt M.Double) neg1 = []);
  (match Check.api_builtin_arity1_double M.SF_None (Check.api_sqrt M.Double) neg1 with
   | [ M.CVMap [ (_, M.IFloat64 M.FNaN) ] ] -> ()
   | _ -> assert (1 = 0));
  print_endline "SMOKE builtin_wrapper ok";

  (* 5. fmod keeps the sign of x and |r| < |y|. *)
  let rf = Check.api_fmod M.Double Float.rem (itv (-7.0) (-5.0) false) (itv 2.0 3.0 false) in
  List.iter
    (fun (a, c) -> assert (mem_f (Float.rem a c) rf))
    [ (-7.0, 2.0); (-5.0, 3.0); (-6.5, 2.5); (-7.0, 3.0); (-6.0, 2.0) ];
  (match rf with M.FItv (_, hi, _) -> assert (Float_shim.f_total_compare hi (-0.0) <= 0) | M.FNaN -> assert (1 = 0));
  print_endline "SMOKE fmod ok";

  (* 6. Contracts: inverted bounds are an alarm. *)
  assert (Check.api_interval_contract (zi 10) (zi 5) = None);
  assert (Check.api_float_interval_contract M.Double 1.0 (-1.0) = M.FC_Alarm);
  (* IEEE order: 0.0 <= -0.0 holds, and both zeros are possible results. *)
  (match Check.api_float_interval_contract M.Double 0.0 (-0.0) with
   | M.FC_Result v -> assert (mem_f (-0.0) v && mem_f 0.0 v)
   | M.FC_Alarm -> assert (1 = 0));
  (match Check.api_float_interval_contract M.Double 0.0 0.0 with
   | M.FC_Result v -> assert (mem_f (-0.0) v && mem_f 0.0 v)
   | M.FC_Alarm -> assert (1 = 0));
  print_endline "SMOKE contracts ok";

  (* 7. 4-precision support: Single, Long_Double, Real on fmod / atan2 / exp / sqrt. *)
  let rf_ld = Check.api_fmod M.Long_Double Float.rem (itv 1.0 5.0 false) (itv 2.0 3.0 false) in
  assert (mem_f (Float.rem 5.0 3.0) rf_ld && mem_f (Float.rem 1.0 2.0) rf_ld);
  let rf_real = Check.api_fmod M.Real Float.rem (itv 1.0 5.0 false) (itv 2.0 3.0 false) in
  assert (mem_f (Float.rem 5.0 3.0) rf_real);
  (match Check.api_sqrt M.Real (itv 2.0 2.0 false) with
   | M.FItv (lo, hi, false) -> assert (lo < hi)
   | _ -> assert (1 = 0));
  let at_real = Check.api_atan2 M.Real Float.atan2 (itv 1.0 2.0 false) (itv 1.0 2.0 false) in
  assert (mem_f (Float.atan2 1.5 1.5) at_real);
  let ex_s = Check.api_exp M.Single Float.exp (itv 0.0 1.0 false) in
  assert (mem_f (Float.exp 0.5) ex_s);
  print_endline "SMOKE four_precisions ok";

  let n = Z.to_int Check.api_exported_ops in
  assert (n = __API_VALS__ - 1);
  Printf.printf "API_EXPORTED_OPS=%d\n" n;
  print_endline "OCaml BUILTINS_FLOAT_CORE signature + witness smoke checks passed."
