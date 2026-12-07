(* Direct calls to the kernel operations of issues #1, #2, #3, #4 and #106,
   loaded with -load-module into the native and the verified-kernel Frama-C.
   Every check is decided on bounds read back with min_and_max, never with
   the (possibly patched) lattice operations themselves.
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

let () =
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
  match Sys.getenv_opt "KPROBE_OUT" with
  | None -> List.iter print_endline (List.rev !lines)
  | Some path ->
    let oc = open_out path in
    List.iter (fun l -> output_string oc (l ^ "\n")) (List.rev !lines);
    close_out oc
