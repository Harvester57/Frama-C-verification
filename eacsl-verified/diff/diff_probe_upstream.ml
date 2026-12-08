(* Part D: direct OCaml probe of live Frama-C 35.0~~dev kernel functions used
   by E-ACSL, compiled as a .cmxs and loaded with `frama-c -load-module`.

   1. Floating_point.pretty (the printer of CReal constants without source
      text, root cause of bug_float_literal_trunc) on seeded random and edge
      doubles, compared with the extracted model api_print_g12 and with the
      exact value (the C constant read back differs from the literal).
   2. Ival.c_rem (the interval of [%] in analyses/interval.ml, root cause of
      bug_rem_int_min_overflow) on seeded random int intervals, compared with
      the extracted api_rem_type_upstream / api_rem_type typing decisions.

   Environment: DIFF_SEED, DIFF_UPSTREAM_OUT. *)

open Frama_c_kernel
module E = Eacsl_core_rocq

let z = Z.of_int
let zs = Z.of_string
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
let () = Random.init (seed + 1)

let rational_of_decimal s =
  let s, neg = if String.length s > 0 && s.[0] = '-' then (String.sub s 1 (String.length s - 1), true) else (s, false) in
  let s = if String.length s > 0 && s.[String.length s - 1] = '.' then String.sub s 0 (String.length s - 1) else s in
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
  let n = Z.of_string digits in
  let e = exp - frac in
  let n = if neg then Z.neg n else n in
  if e >= 0 then (Z.mul n (Z.pow (z 10) e), Z.one) else (n, Z.pow (z 10) (-e))

let req (a, b) (c, d) = Z.equal (Z.mul a d) (Z.mul c b)

let g12_total = ref 0
let g12_agree = ref 0
let g12_inexact = ref 0
let g12_fail = ref []

let probe_double f =
  if Float.is_finite f && f <> 0.0 then begin
    incr g12_total;
    let bits = Z.of_int64 (Int64.bits_of_float f) in
    let bits = if Z.lt bits Z.zero then Z.add bits (Z.shift_left Z.one 64) else bits in
    let text = Format.asprintf "%a" Floating_point.pretty f in
    let printed = rational_of_decimal text in
    (match E.api_f64_to_q bits with
     | Some (n, d) ->
         let model = E.api_print_g12 n d in
         if req model printed then incr g12_agree else g12_fail := text :: !g12_fail;
         if not (req printed (n, d)) then incr g12_inexact
     | None -> g12_fail := ("nonfinite " ^ text) :: !g12_fail)
  end

let () =
  List.iter probe_double
    [ 0.1; Int32.float_of_bits 0x3dcccccdl; 3.141592653589793; 0.5; 1e16; 1e-300; 123456.789;
      Int32.float_of_bits 0x3eaaaaabl; 1.0000000000000002; 2.220446049250313e-16 ];
  for _ = 1 to 2000 do
    let f =
      match Random.int 3 with
      | 0 -> Int64.float_of_bits (Random.int64 Int64.max_int)
      | 1 -> Int32.float_of_bits (Random.int32 Int32.max_int)
      | _ -> Random.float 1000.0 -. 500.0
    in
    probe_double f
  done

(* Ival.c_rem versus the typing models *)
let rem_total = ref 0
let rem_agree = ref 0
let rem_ub_upstream = ref 0
let rem_fail = ref []

let imin = -2147483648 and imax = 2147483647

let rnd_int () =
  match Random.int 4 with
  | 0 -> imin + Random.int 3
  | 1 -> imax - Random.int 3
  | 2 -> Random.int 21 - 10
  | _ -> (Random.bits () - (1 lsl 29)) * 2

let rnd_itv () = let a = rnd_int () and b = rnd_int () in if a <= b then (a, b) else (b, a)

let fits_int (l, h) = Z.leq (z imin) l && Z.leq h (z imax)

let () =
  let cases = ((imin, imin), (-1, -1)) :: ((imin, imax), (imin, imax)) :: List.init 1500 (fun _ -> (rnd_itv (), rnd_itv ())) in
  List.iter
    (fun ((al, ah), (bl, bh)) ->
      incr rem_total;
      let iv l h = Ival.inject_range (Some (z l)) (Some (z h)) in
      (* a divisor interval [0, 0] has no remainder (Error_Bottom) *)
      let r = try Some (Ival.min_and_max (Ival.c_rem (iv al ah) (iv bl bh))) with _ -> None in
      match r with
      | Some (Some rl, Some rh) ->
          (* E-ACSL types [x % y] by the result interval: int iff it fits *)
          let live_int = fits_int (rl, rh) in
          let model_int = Z.equal (E.api_rem_type_upstream (z al) (z ah) (z bl) (z bh)) Z.zero in
          if live_int = model_int then incr rem_agree
          else rem_fail := Printf.sprintf "[%d,%d] %% [%d,%d]" al ah bl bh :: !rem_fail;
          (* overflow reachable in the int computation chosen upstream *)
          if live_int && al = imin && bl <= -1 && -1 <= bh then begin
            incr rem_ub_upstream;
            if Z.equal (E.api_rem_type (z al) (z ah) (z bl) (z bh)) Z.zero then
              rem_fail := "verified rem typed int with MIN % -1 reachable" :: !rem_fail
          end
      | _ -> incr rem_agree (* bottom or unbounded: no C int chosen by either *))
    cases

let () =
  let out = try Sys.getenv "DIFF_UPSTREAM_OUT" with Not_found -> "probe_d.json" in
  let oc = open_out out in
  let q s = "\"" ^ String.concat "\\\"" (String.split_on_char '"' s) ^ "\"" in
  Printf.fprintf oc
    "{\n  \"g12_total\": %d,\n  \"g12_model_agree\": %d,\n  \"g12_inexact_roundtrip\": %d,\n  \"g12_failures\": [%s],\n"
    !g12_total !g12_agree !g12_inexact (String.concat ", " (List.map q !g12_fail));
  Printf.fprintf oc
    "  \"rem_total\": %d,\n  \"rem_model_agree\": %d,\n  \"rem_upstream_int_with_min_rem_minus_one\": %d,\n  \"rem_failures\": [%s]\n}\n"
    !rem_total !rem_agree !rem_ub_upstream (String.concat ", " (List.map q !rem_fail));
  close_out oc;
  Printf.printf "[diff-D] Floating_point.pretty: %d/%d agree with api_print_g12 (%d not exact); Ival.c_rem: %d/%d agree, %d int-typed MIN %% -1 cases\n"
    !g12_agree !g12_total !g12_inexact !rem_agree !rem_total !rem_ub_upstream
