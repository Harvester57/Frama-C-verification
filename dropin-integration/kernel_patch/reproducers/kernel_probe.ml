(* Direct calls to the kernel operations of issues #1, #2, #3, #4, #8, #38,
   #106, and Cvalue_core defects (Int_val.forward_comp, cast_int_to_float_inverse,
   type-punned float crashes in merge_distinct_bits/cast_int_to_int/widen),
   loaded with -load-module into the native and the verified-kernel Frama-C.
   Every check is decided on bounds read back with min_and_max or exception
   safety, never with the (possibly patched) lattice operations themselves.
   Writes one JSON object per line to the file named by KPROBE_OUT. *)

open Frama_c_kernel

let z = Z.of_int

let bounds_to_string = function
  | None -> "-oo"
  | Some b -> Z.to_string b

let itv_str t =
  let mn, mx = Int_interval.min_and_max t in
  Printf.sprintf "[%s..%s]" (bounds_to_string mn) (bounds_to_string mx)

let within lo hi = function
  | `Bottom -> true
  | `Value t ->
    (match Int_interval.min_and_max t with
     | Some a, Some b -> Z.leq lo a && Z.leq b hi
     | _ -> false)

let contains x (mn, mx) =
  (match mn with None -> true | Some a -> Z.leq a x)
  && (match mx with None -> true | Some b -> Z.leq x b)

let fval_str v = Format.asprintf "%a" Fval.pretty v

let fval_contains f v =
  match Fval.min_and_max v with
  | None, _ -> false
  | Some (b, e), _ -> Float.compare (Fval.F.to_float b) f <= 0
                      && Float.compare f (Fval.F.to_float e) <= 0

let lines = ref []
let record id ~observed ~sound =
  lines :=
    Printf.sprintf "{\"id\": \"%s\", \"observed\": \"%s\", \"sound\": %b}"
      id (String.escaped observed) sound
    :: !lines

let run_probe () =
  Ast.compute ();
  (* #1: complement_under ~min:0 ~max:255 {-2} must stay within [0..255]. *)
  let r = Int_interval.complement_under ~min:Z.zero ~max:(z 255)
      (Int_interval.inject_range (Some (z (-2))) (Some (z (-2)))) in
  record "k1_complement_under"
    ~observed:(match r with `Bottom -> "Bottom" | `Value t -> itv_str t)
    ~sound:(within Z.zero (z 255) r);
  (* #2: c_rem [1..10] [-10..0] must contain 1 % -3 = 1. *)
  let r = Int_interval.c_rem
      (Int_interval.inject_range (Some (z 1)) (Some (z 10)))
      (Int_interval.inject_range (Some (z (-10))) (Some Z.zero)) in
  record "k2_c_rem"
    ~observed:(match r with `Bottom -> "Bottom" | `Value t -> itv_str t)
    ~sound:(match r with
        | `Bottom -> false
        | `Value t -> contains Z.one (Int_interval.min_and_max t));
  (* #3: backward_mult_int_left right=[-10..10] result=[1..10] must keep
     x = -1 ((-1) * (-1) = 1). *)
  let r = Ival.backward_mult_int_left
      ~right:(Ival.inject_range (Some (z (-10))) (Some (z 10)))
      ~result:(Ival.inject_range (Some (z 1)) (Some (z 10))) in
  record "k3_backward_mult_int_left"
    ~observed:(match r with
        | `Bottom -> "Bottom"
        | `Value None -> "None"
        | `Value (Some v) -> Format.asprintf "Some %a" Ival.pretty v)
    ~sound:(match r with
        | `Bottom -> false
        | `Value None -> true
        | `Value (Some v) -> Ival.contains_non_zero v
                             && contains Z.minus_one (Ival.min_and_max v));
  (* #4: backward_cast Double -> Single of [-inf..+inf] must keep +inf. *)
  let all = Fval.inject ~nan:false Fval.Double
      (Fval.F.of_float Float.neg_infinity) (Fval.F.of_float Float.infinity) in
  let r = Fval.backward_cast ~src:Fval.Double ~dst:Fval.Single all in
  record "k4_backward_cast_d2s"
    ~observed:(match r with `Bottom -> "Bottom" | `Value v -> fval_str v)
    ~sound:(match r with
        | `Bottom -> false
        | `Value v -> fval_contains Float.infinity v
                      && fval_contains Float.neg_infinity v);
  (* #106: pow(NaN, [0..1]) must contain 1 (pow(x, 0) = 1). *)
  let y = Fval.inject ~nan:false Fval.Double (Fval.F.of_float 0.0) (Fval.F.of_float 1.0) in
  let r = Fval.pow Fval.Double Fval.nan y in
  record "k106_pow_nan_y"
    ~observed:(fval_str r) ~sound:(fval_contains 1.0 r);
  (* #8 (Cvalue_core): Ival.narrow {0} {-0.0} must return Bottom (not {-0.0}). *)
  let neg_zero = Ival.inject_float Fval.minus_zero in
  let r = Ival.narrow Ival.zero neg_zero in
  record "k8_ival_narrow_signed_zero"
    ~observed:(Format.asprintf "%a" Ival.pretty r)
    ~sound:(Ival.is_bottom r);
  (* #38 (Cvalue_core / BitwiseOffsm): Ival.bitwise_signed_not on Float {1.0}
     must return sound top instead of crashing with Assert_failure. *)
  let f1 = Ival.inject_float (Fval.inject_singleton (Fval.F.of_float 1.0)) in
  let obs, snd =
    try
      let r = Ival.bitwise_signed_not f1 in
      Format.asprintf "%a" Ival.pretty r, Ival.equal r Ival.top
    with exn -> Printexc.to_string exn, false
  in
  record "k38_ival_bnot_float" ~observed:obs ~sound:snd;
  (* Cvalue_core (int_val.ml:549): Int_val.forward_comp Req on disjoint
     congruences [0..20],0%2 and [1..21],1%2 must return False (not Unknown). *)
  let evens = Int_val.inject_interval ~min:(Some Z.zero) ~max:(Some (z 20))
      ~rem:Z.zero ~modu:(z 2) in
  let odds = Int_val.inject_interval ~min:(Some Z.one) ~max:(Some (z 21))
      ~rem:Z.one ~modu:(z 2) in
  let c = Int_val.forward_comp Cil_types.Req evens odds in
  let c_str = match c with
    | Abstract_interp.True -> "True"
    | Abstract_interp.False -> "False"
    | Abstract_interp.Unknown -> "Unknown"
  in
  record "kc_int_val_forward_comp"
    ~observed:c_str ~sound:(c = Abstract_interp.False);
  (* Cvalue_core (ival.ml:260): Ival.cast_int_to_float_inverse on Int {5}
     must not crash with Assert_failure. *)
  let obs, snd =
    try
      let r = Ival.cast_int_to_float_inverse ~single_precision:false (Ival.of_int 5) in
      Format.asprintf "%a" Ival.pretty r, Ival.is_bottom r
    with exn -> Printexc.to_string exn, false
  in
  record "kc_ival_cast_i2f_inv_int" ~observed:obs ~sound:snd;
  (* Cvalue_core (ival.ml:424): Cvalue.V.merge_distinct_bits on Float {1.0}
     and {1} must not crash with Assert_failure. *)
  let obs, snd =
    try
      let r = Cvalue.V.merge_distinct_bits ~conflate_bottom:false
          ~topify:Origin.Merge
          (Cvalue.V.inject_ival f1) (Cvalue.V.inject_int Z.one) in
      Format.asprintf "%a" Cvalue.V.pretty r, not (Cvalue.V.is_bottom r)
    with exn -> Printexc.to_string exn, false
  in
  record "kc_cvalue_merge_distinct_float" ~observed:obs ~sound:snd;
  (* Cvalue_core (ival.ml:512): Cvalue.V.cast_int_to_int ~size:8 ~signed:false
     on Float {1.0} must return [0..255] cleanly instead of crashing. *)
  let obs, snd =
    try
      let r = Cvalue.V.cast_int_to_int ~size:(z 8) ~signed:false (Cvalue.V.inject_ival f1) in
      Format.asprintf "%a" Cvalue.V.pretty r,
      Cvalue.V.is_included (Cvalue.V.inject_int (z 255)) r
      && Cvalue.V.is_included (Cvalue.V.inject_int Z.zero) r
    with exn -> Printexc.to_string exn, false
  in
  record "kc_cvalue_cast_i2i_float" ~observed:obs ~sound:snd;
  (* Cvalue_core (ival.ml:140): Ival.widen [--..--] Float {1.0} must return top
     cleanly instead of crashing with Assert_failure. *)
  let obs, snd =
    try
      let r = Ival.widen Ival.top f1 in
      Format.asprintf "%a" Ival.pretty r, Ival.equal r Ival.top
    with exn -> Printexc.to_string exn, false
  in
  record "kc_ival_widen_int_float" ~observed:obs ~sound:snd;
  match Sys.getenv_opt "KPROBE_OUT" with
  | None -> List.iter print_endline (List.rev !lines)
  | Some path ->
    let oc = open_out path in
    List.iter (fun l -> output_string oc (l ^ "\n")) (List.rev !lines);
    close_out oc

let () = Boot.Main.extend run_probe
