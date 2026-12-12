(* Differential probe for BuiltinsFloat_core, loaded into Frama-C 34.0~beta
   (frama-c -load-module diff_probe.cmxs).

   Part D  direct checks of the live transformers called by the Eva float
           builtins (Frama_c_kernel.Fval: exp log log10 sqrt cos sin acos asin
           atan floor ceil trunc round pow fmod atan2):
           D1  random binary64 intervals, concrete samples from the host libm
               (OCaml Float = C libm);
           D2  oracle-driven binary32 and binary64 checks: the inputs and the
               results of c99_builtins_float_oracle.c (C99_ORACLE_FILE).
           A sample outside the abstract result is a soundness failure; each
           failure is attributed to a known defect id or to "unexplained".
   Part E  the same cases on the verified extraction (Builtins_float_core_rocq,
           libm functions passed as arguments; in D2 the libm is the oracle
           table, and off the table the C function of the format, see
           [host_un] and [host_bin]), plus a precision comparison against the
           live transformer.

   Writes DIFF_OUT (JSON) and exits 1 when Part E has a soundness failure or a
   crash, or when Part D has an unexplained failure. *)

module K = Frama_c_kernel
module Fval = K.Fval
module R = Builtins_float_core_rocq

let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42
let random_cases = try int_of_string (Sys.getenv "DIFF_RANDOM_CASES") with _ -> 4000
let rng = Random.State.make [| seed |]

let key x =
  let b = Int64.bits_of_float x in
  if Int64.compare b 0L >= 0 then b else Int64.logxor b Int64.max_int

let tle a b = Int64.compare (key a) (key b) <= 0
let single x = Int32.float_of_bits (Int32.bits_of_float x)

(* --------------------------------------------------------------------------- *)
(* Abstract values on both sides                                               *)
(* --------------------------------------------------------------------------- *)

type itv = { lo : float; hi : float; nan : bool; only_nan : bool }

let live_of kind i =
  if i.only_nan then Fval.nan
  else Fval.inject ~nan:i.nan kind (Fval.F.of_float i.lo) (Fval.F.of_float i.hi)

let rocq_of i = if i.only_nan then R.FNaN else R.FItv (i.lo, i.hi, i.nan)

type repr = RNaN | RItv of float * float * bool

let repr_live v =
  match Fval.min_and_max v with
  | None, _ -> RNaN
  | Some (b, e), n -> RItv (Fval.F.to_float b, Fval.F.to_float e, n)

let repr_rocq = function R.FNaN -> RNaN | R.FItv (b, e, n) -> RItv (b, e, n)

let mem x = function
  | RNaN -> Float.is_nan x
  | RItv (b, e, n) -> if Float.is_nan x then n else tle b x && tle x e

let included a b =
  match a, b with
  | RNaN, RNaN -> true
  | RNaN, RItv (_, _, n) -> n
  | RItv _, RNaN -> false
  | RItv (b1, e1, n1), RItv (b2, e2, n2) -> tle b2 b1 && tle e1 e2 && ((not n1) || n2)

let pp_repr = function
  | RNaN -> "NaN"
  | RItv (b, e, n) -> Printf.sprintf "[%h..%h]%s" b e (if n then "+NaN" else "")

let pp_itv i = if i.only_nan then "NaN" else Printf.sprintf "[%h..%h]%s" i.lo i.hi (if i.nan then "+NaN" else "")

(* --------------------------------------------------------------------------- *)
(* Operations                                                                  *)
(* --------------------------------------------------------------------------- *)

type un = {
  uname : string;
  live1 : Fval.kind -> Fval.t -> Fval.t;
  rocq1 : R.fprec -> (float -> float) -> R.fv -> R.fv;
  conc1 : float -> float;
}

type bin = {
  bname : string;
  live2 : Fval.kind -> Fval.t -> Fval.t -> Fval.t;
  rocq2 : R.fprec -> (float -> float -> float) -> R.fv -> R.fv -> R.fv;
  conc2 : float -> float -> float;
}

let no_libm f p _ v = f p v

let unops = [
  { uname = "exp"; live1 = Fval.exp; rocq1 = R.api_exp; conc1 = Float.exp };
  { uname = "log"; live1 = Fval.log; rocq1 = R.api_log; conc1 = Float.log };
  { uname = "log10"; live1 = Fval.log10; rocq1 = R.api_log10; conc1 = Float.log10 };
  { uname = "sqrt"; live1 = Fval.sqrt; rocq1 = no_libm R.api_sqrt; conc1 = Float.sqrt };
  { uname = "cos"; live1 = Fval.cos; rocq1 = R.api_cos; conc1 = Float.cos };
  { uname = "sin"; live1 = Fval.sin; rocq1 = R.api_sin; conc1 = Float.sin };
  { uname = "acos"; live1 = Fval.acos; rocq1 = R.api_acos; conc1 = Float.acos };
  { uname = "asin"; live1 = Fval.asin; rocq1 = R.api_asin; conc1 = Float.asin };
  { uname = "atan"; live1 = Fval.atan; rocq1 = R.api_atan; conc1 = Float.atan };
  { uname = "floor"; live1 = Fval.floor; rocq1 = no_libm R.api_floor; conc1 = Float.floor };
  { uname = "ceil"; live1 = Fval.ceil; rocq1 = no_libm R.api_ceil; conc1 = Float.ceil };
  { uname = "trunc"; live1 = Fval.trunc; rocq1 = no_libm R.api_trunc; conc1 = Float.trunc };
  { uname = "round"; live1 = Fval.round; rocq1 = no_libm R.api_round; conc1 = Float.round };
]

let binops = [
  { bname = "pow"; live2 = Fval.pow; rocq2 = R.api_pow; conc2 = Float.pow };
  { bname = "fmod"; live2 = Fval.fmod; rocq2 = R.api_fmod; conc2 = Float.rem };
  { bname = "atan2"; live2 = Fval.atan2; rocq2 = R.api_atan2; conc2 = Float.atan2 };
]

(* The libm of a format at a point the oracle table does not hold: the C function of the host for
   binary64, and for binary32 the C function Frama-C links (Typed_float calls powf, expf and the
   others). The extraction asks its libm for points of its own choosing (pow asks at the integers
   next to the bounds of the exponent): a libm that answers NaN there is not a power function, and
   the theorems say nothing about it. *)
module TF = K.Typed_float

(* The same point of the oracle table: bit for bit, and any NaN for a NaN. OCaml's [=] and [compare]
   take -0 for +0, and pow(-0, -7) = -infinity is not pow(+0, -7) = +infinity. *)
let same_point u v =
  (Float.is_nan u && Float.is_nan v) || Int64.equal (Int64.bits_of_float u) (Int64.bits_of_float v)

let host_un is32 op x =
  if not is32 then op.conc1 x
  else
    let f = match op.uname with
      | "exp" -> Some TF.exp | "log" -> Some TF.log | "log10" -> Some TF.log10
      | "cos" -> Some TF.cos | "sin" -> Some TF.sin
      | "acos" -> Some TF.acos | "asin" -> Some TF.asin | "atan" -> Some TF.atan
      | _ -> None in
    match f with Some f -> TF.to_float (f (TF.single x)) | None -> Float.nan

let host_bin is32 op a c =
  if not is32 then op.conc2 a c
  else
    let f = match op.bname with
      | "pow" -> Some TF.pow | "fmod" -> Some TF.fmod | "atan2" -> Some TF.atan2
      | _ -> None in
    match f with Some f -> TF.to_float (f (TF.single a) (TF.single c)) | None -> Float.nan

(* --------------------------------------------------------------------------- *)
(* Statistics                                                                  *)
(* --------------------------------------------------------------------------- *)

type stats = {
  mutable cases : int;
  mutable samples : int;
  mutable live_unsound : int;
  mutable live_crash : int;
  mutable rocq_unsound : int;
  mutable rocq_crash : int;
  mutable equal : int;
  mutable rocq_tighter : int;
  mutable live_tighter : int;
  mutable incomparable : int;
  mutable libm_off_table : int;  (* D2: calls of the libm at a point the oracle table does not hold *)
  attribution : (string, int) Hashtbl.t;
  mutable samples_out : string list;
}

let new_stats () = {
  cases = 0; samples = 0; live_unsound = 0; live_crash = 0; rocq_unsound = 0; rocq_crash = 0;
  equal = 0; rocq_tighter = 0; live_tighter = 0; incomparable = 0; libm_off_table = 0;
  attribution = Hashtbl.create 7; samples_out = [];
}

let table : (string, stats) Hashtbl.t = Hashtbl.create 31
let stats_of name =
  match Hashtbl.find_opt table name with
  | Some s -> s
  | None -> let s = new_stats () in Hashtbl.replace table name s; s

let attribute st id msg =
  Hashtbl.replace st.attribution id (1 + Option.value ~default:0 (Hashtbl.find_opt st.attribution id));
  if List.length st.samples_out < 4 then st.samples_out <- (id ^ ": " ^ msg) :: st.samples_out

(* Known defect classes of the live transformers. *)
let classify_bin name a c r =
  if name = "pow" && r = 1.0 && (Float.is_nan a || Float.is_nan c) then "bug_pow_nan_special_values"
  else "unexplained"

let compare_precision st live rocq =
  let a = included rocq live and b = included live rocq in
  if a && b then st.equal <- st.equal + 1
  else if a then st.rocq_tighter <- st.rocq_tighter + 1
  else if b then st.live_tighter <- st.live_tighter + 1
  else st.incomparable <- st.incomparable + 1

let check_un st op kind prec libm i samples =
  st.cases <- st.cases + 1;
  let live = try Some (repr_live (op.live1 kind (live_of kind i))) with _ -> None in
  let rocq = try Some (repr_rocq (op.rocq1 prec libm (rocq_of i))) with _ -> None in
  (match live with None -> st.live_crash <- st.live_crash + 1 | Some _ -> ());
  (match rocq with None -> st.rocq_crash <- st.rocq_crash + 1 | Some _ -> ());
  List.iter
    (fun (x, r) ->
       st.samples <- st.samples + 1;
       (match live with
        | Some l when not (mem r l) ->
          st.live_unsound <- st.live_unsound + 1;
          attribute st "unexplained" (Printf.sprintf "%s(%h)=%h not in %s for %s" op.uname x r (pp_repr l) (pp_itv i))
        | _ -> ());
       (match rocq with
        | Some v when not (mem r v) ->
          st.rocq_unsound <- st.rocq_unsound + 1;
          attribute st "rocq" (Printf.sprintf "rocq %s(%h)=%h not in %s" op.uname x r (pp_repr v))
        | _ -> ()))
    samples;
  match live, rocq with Some l, Some v -> compare_precision st l v | _ -> ()

let check_bin st op kind prec libm i j samples =
  st.cases <- st.cases + 1;
  let live = try Some (repr_live (op.live2 kind (live_of kind i) (live_of kind j))) with _ -> None in
  let rocq = try Some (repr_rocq (op.rocq2 prec libm (rocq_of i) (rocq_of j))) with _ -> None in
  (match live with None -> st.live_crash <- st.live_crash + 1 | Some _ -> ());
  (match rocq with None -> st.rocq_crash <- st.rocq_crash + 1 | Some _ -> ());
  List.iter
    (fun (a, c, r) ->
       st.samples <- st.samples + 1;
       (match live with
        | Some l when not (mem r l) ->
          st.live_unsound <- st.live_unsound + 1;
          attribute st (classify_bin op.bname a c r)
            (Printf.sprintf "%s(%h,%h)=%h not in %s for %s,%s" op.bname a c r (pp_repr l) (pp_itv i) (pp_itv j))
        | _ -> ());
       (match rocq with
        | Some v when not (mem r v) ->
          st.rocq_unsound <- st.rocq_unsound + 1;
          attribute st "rocq" (Printf.sprintf "rocq %s(%h,%h)=%h not in %s" op.bname a c r (pp_repr v))
        | _ -> ()))
    samples;
  match live, rocq with Some l, Some v -> compare_precision st l v | _ -> ()

(* --------------------------------------------------------------------------- *)
(* D1: random binary64 intervals                                               *)
(* --------------------------------------------------------------------------- *)

let specials = [ 0.0; -0.0; 1.0; -1.0; 2.0; -2.0; 0.5; -0.5; 3.0; -3.0; infinity; neg_infinity;
                 4.9e-324; -4.9e-324; 2.2250738585072014e-308; 1e20; -1e20; 1.5707963267948966;
                 3.141592653589793; -3.141592653589793; 0.7853981633974483; 1e-300; 1e300; 7.0 ]

let pick () = List.nth specials (Random.State.int rng (List.length specials))
let rnd () =
  match Random.State.int rng 4 with
  | 0 -> pick ()
  | 1 -> Random.State.float rng 10.0 -. 5.0
  | 2 -> Float.of_int (Random.State.int rng 21 - 10)
  | _ -> (Random.State.float rng 2.0 -. 1.0) *. (10.0 ** Float.of_int (Random.State.int rng 40 - 20))

let gen_itv () =
  if Random.State.int rng 12 = 0 then { lo = 0.; hi = 0.; nan = true; only_nan = true }
  else
    let x = rnd () and y = rnd () in
    let lo, hi = if tle x y then x, y else y, x in
    let lo, hi = if Random.State.int rng 5 = 0 then lo, lo else lo, hi in
    { lo; hi; nan = Random.State.int rng 6 = 0; only_nan = false }

let sample_points i =
  if i.only_nan then [ Float.nan ]
  else
    let inside = List.filter (fun v -> tle i.lo v && tle v i.hi) specials in
    let r = List.init 5 (fun _ ->
        let t = Random.State.float rng 1.0 in
        let v = i.lo +. t *. (i.hi -. i.lo) in
        if Float.is_nan v || not (tle i.lo v && tle v i.hi) then i.lo else v) in
    let base = (i.lo :: i.hi :: inside) @ r in
    if i.nan then Float.nan :: base else base

let run_d1 () =
  for _ = 1 to random_cases do
    List.iter (fun op ->
        let i = gen_itv () in
        let st = stats_of ("D1." ^ op.uname) in
        check_un st op Fval.Double R.Double op.conc1 i
          (List.map (fun x -> (x, op.conc1 x)) (sample_points i)))
      unops;
    List.iter (fun op ->
        let i = gen_itv () and j = gen_itv () in
        let st = stats_of ("D1." ^ op.bname) in
        let si = sample_points i and sj = sample_points j in
        check_bin st op Fval.Double R.Double op.conc2 i j
          (List.concat_map (fun a -> List.map (fun c -> (a, c, op.conc2 a c)) sj) si))
      binops
  done

(* --------------------------------------------------------------------------- *)
(* D2: oracle-driven binary32 / binary64 checks                                *)
(* --------------------------------------------------------------------------- *)

let oracle_un : (string, (float * float) list) Hashtbl.t = Hashtbl.create 31
let oracle_bin : (string, (float * float * float) list) Hashtbl.t = Hashtbl.create 7
let premises = ref []

let of_hex is32 s =
  if is32 then Int32.float_of_bits (Int32.of_string ("0x" ^ s))
  else Int64.float_of_bits (Int64.of_string ("0x" ^ s))

let load_oracle () =
  match Sys.getenv_opt "C99_ORACLE_FILE" with
  | None -> ()
  | Some path ->
    let ic = open_in path in
    (try
       while true do
         match String.split_on_char ' ' (input_line ic) with
         | [ "R"; f; x; r ] ->
           let is32 = String.length x = 8 in
           let l = Option.value ~default:[] (Hashtbl.find_opt oracle_un f) in
           Hashtbl.replace oracle_un f ((of_hex is32 x, of_hex is32 r) :: l)
         | [ "R"; f; x; y; r ] ->
           let is32 = String.length x = 8 in
           let l = Option.value ~default:[] (Hashtbl.find_opt oracle_bin f) in
           Hashtbl.replace oracle_bin f ((of_hex is32 x, of_hex is32 y, of_hex is32 r) :: l)
         | [ "P"; name; n ] -> premises := (name, int_of_string n) :: !premises
         | _ -> ()
       done
     with End_of_file -> ());
    close_in ic

let run_d2 () =
  let points l = List.sort_uniq compare (List.filter (fun x -> not (Float.is_nan x)) l) in
  List.iter
    (fun (suffix, kind, prec) ->
       let is32 = suffix = "f" in
       List.iter (fun op ->
           let name = op.uname ^ suffix in
           match Hashtbl.find_opt oracle_un name with
           | None -> ()
           | Some tab ->
             let st = stats_of ("D2." ^ name) in
             let libm x =
               match List.find_opt (fun (v, _) -> same_point v x) tab with
               | Some (_, r) -> r
               | None -> st.libm_off_table <- st.libm_off_table + 1; host_un is32 op x in
             let xs = points (List.map fst tab) in
             (* singletons, then every interval between two oracle points *)
             List.iter (fun x ->
                 List.iter (fun y ->
                     if tle x y then
                       let i = { lo = x; hi = y; nan = false; only_nan = false } in
                       let samples = List.filter (fun (v, _) -> tle x v && tle v y) tab in
                       check_un st op kind prec libm i samples)
                   xs)
               xs)
         unops;
       List.iter (fun op ->
           let name = op.bname ^ suffix in
           match Hashtbl.find_opt oracle_bin name with
           | None -> ()
           | Some tab ->
             let libm a c =
               match List.find_opt (fun (x, y, _) -> same_point x a && same_point y c) tab with
               | Some (_, _, r) -> r
               | None ->
                 let st = stats_of ("D2." ^ name) in
                 st.libm_off_table <- st.libm_off_table + 1; host_bin is32 op a c in
             let st = stats_of ("D2." ^ name) in
             let xs = points (List.map (fun (x, _, _) -> x) tab) in
             let pairs = List.filter (fun (x, y) -> tle x y) (List.concat_map (fun x -> List.map (fun y -> (x, y)) xs) xs) in
             let n = List.length pairs in
             let pick_pair () = List.nth pairs (Random.State.int rng n) in
             for _ = 1 to 600 do
               let (a1, b1) = pick_pair () and (a2, b2) = pick_pair () in
               let i = { lo = a1; hi = b1; nan = Random.State.bool rng; only_nan = false }
               and j = { lo = a2; hi = b2; nan = Random.State.bool rng; only_nan = false } in
               let samples = List.filter (fun (x, y, _) ->
                   (if Float.is_nan x then i.nan else tle a1 x && tle x b1)
                   && (if Float.is_nan y then j.nan else tle a2 y && tle y b2)) tab in
               check_bin st op kind prec libm i j samples
             done)
         binops)
    [ ("", Fval.Double, R.Double); ("f", Fval.Single, R.Single) ]

(* --------------------------------------------------------------------------- *)
(* E2: the remaining extracted operations                                      *)
(*   next_float / prev_float against a bit-level total-order successor (and   *)
(*   the live Fval.F.next_float / prev_float, reported for information);      *)
(*   the interval contract against the IEEE comparison of OCaml floats;       *)
(*   split against its cover / inclusion specification;                       *)
(*   watchpoints, abstract min / max, remove_special and the wrappers.        *)
(* --------------------------------------------------------------------------- *)

type extra = { mutable checks : int; mutable failures : int; mutable live_diff : int; mutable notes : string list }
let extras : (string, extra) Hashtbl.t = Hashtbl.create 7
let extra name =
  match Hashtbl.find_opt extras name with
  | Some e -> e
  | None -> let e = { checks = 0; failures = 0; live_diff = 0; notes = [] } in Hashtbl.replace extras name e; e
let check e ok msg =
  e.checks <- e.checks + 1;
  if not ok then begin
    e.failures <- e.failures + 1;
    if List.length e.notes < 4 then e.notes <- msg :: e.notes
  end

(* Total-order successor on binary64 / binary32 bits (-0 < +0, inf fixed). *)
let succ64 x =
  if Float.is_nan x then x
  else if x = infinity then x
  else if Int64.bits_of_float x = Int64.min_int then 0.0
  else
    let b = Int64.bits_of_float x in
    Int64.float_of_bits (if Int64.compare b 0L >= 0 then Int64.succ b else Int64.pred b)

let succ32 x =
  if Float.is_nan x then x
  else if x = infinity then x
  else if Int32.bits_of_float x = Int32.min_int then 0.0
  else
    let b = Int32.bits_of_float x in
    Int32.float_of_bits (if Int32.compare b 0l >= 0 then Int32.succ b else Int32.pred b)

let pred_of succ x = -.(succ (-.x))

let run_e2 () =
  let pts = List.filter (fun x -> not (Float.is_nan x)) (specials @ List.init 2000 (fun _ -> rnd ())) in
  let e = extra "next_prev_float" in
  List.iter (fun x ->
      let x32 = single x in
      let same a b = Int64.equal (Int64.bits_of_float a) (Int64.bits_of_float b) in
      check e (same (R.api_next_float R.Double x) (succ64 x)) (Printf.sprintf "next64 %h" x);
      check e (same (R.api_prev_float R.Double x) (pred_of succ64 x)) (Printf.sprintf "prev64 %h" x);
      check e (same (R.api_next_float R.Single x32) (succ32 x32)) (Printf.sprintf "next32 %h" x32);
      check e (same (R.api_prev_float R.Single x32) (pred_of succ32 x32)) (Printf.sprintf "prev32 %h" x32);
      let live = Fval.F.next_float Fval.Double x in
      if not (same live (succ64 x)) then e.live_diff <- e.live_diff + 1)
    pts;
  (* Contract: IEEE <= (OCaml float comparison) decides the alarm. *)
  let c = extra "float_interval_contract" in
  let cpts = List.filter (fun x -> not (Float.is_nan x)) specials in
  List.iter (fun mn ->
      List.iter (fun mx ->
          match R.api_float_interval_contract R.Double mn mx with
          | R.FC_Alarm -> check c (not (mn <= mx)) (Printf.sprintf "alarm on %h <= %h" mn mx)
          | R.FC_Result v ->
            check c (mn <= mx) (Printf.sprintf "no alarm on %h > %h" mn mx);
            List.iter (fun r -> if mn <= r && r <= mx then
                          check c (mem r (repr_rocq v)) (Printf.sprintf "%h in [%h, %h] dropped" r mn mx))
              (0.0 :: -0.0 :: cpts))
        cpts)
    cpts;
  (* Split: cover and inclusion for every level, including 2^62 and 2^63 - 1. *)
  let s = extra "split" in
  let levels = [ Z.minus_one; Z.zero; Z.one; Z.of_int 3; Z.of_int 4; Z.of_int 10;
                 Z.shift_left Z.one 62; Z.pred (Z.shift_left Z.one 63) ] in
  for _ = 1 to 500 do
    let n = Random.State.int rng 8 in
    let set = List.sort_uniq Z.compare (List.init n (fun _ -> Z.of_int (Random.State.int rng 20 - 5))) in
    let sv = { R.sv_set = set; sv_uninit = Random.State.bool rng } in
    List.iter (fun lvl ->
        match R.api_aux_split lvl sv with
        | R.SplitCrash -> check s false "crash"
        | R.SplitStates pieces ->
          List.iter (fun z -> check s (List.exists (fun p -> List.exists (Z.equal z) p.R.sv_set) pieces) "cover") set;
          List.iter (fun p -> List.iter (fun z -> check s (List.exists (Z.equal z) set) "inclusion") p.R.sv_set) pieces;
          List.iter (fun p -> check s (p.R.sv_uninit = sv.R.sv_uninit) "flags") pieces;
          if Z.leq (Z.of_int (List.length set)) lvl && set <> [] then
            check s (List.length pieces = List.length set) "one piece per value")
      levels
  done;
  (* Watchpoints, abstract min / max. *)
  let w = extra "watch_min_max" in
  let sv = { R.sv_set = [ Z.one ]; sv_uninit = false } in
  List.iter (fun (a, b) -> check w (R.api_add_watch a b sv = R.WatchStates [ sv ]) "watch total")
    [ (None, None); (Some Z.one, None); (None, Some Z.one); (Some Z.one, Some Z.one) ];
  for _ = 1 to 500 do
    let l = List.init (1 + Random.State.int rng 6) (fun _ -> Z.of_int (Random.State.int rng 100 - 50)) in
    (match R.api_abstract_min l, R.api_abstract_max l with
     | Some mn, Some mx -> List.iter (fun z -> check w (Z.leq mn z && Z.leq z mx) "min/max bound") l
     | _ -> check w false "min/max none")
  done;
  (* remove_special in the three -warn-special-float modes. *)
  let r = extra "remove_special" in
  for _ = 1 to 2000 do
    let i = gen_itv () in
    let v = rocq_of i in
    List.iter (fun x ->
        List.iter (fun (m, allowed) ->
            if allowed x then
              match R.api_remove_special R.Double m v with
              | Some w -> check r (mem x (repr_rocq w)) "kept value dropped"
              | None -> check r false "allowed value removed")
          [ (R.SF_None, (fun _ -> true)); (R.SF_NaN, (fun x -> not (Float.is_nan x)));
            (R.SF_NonFinite, Float.is_finite) ])
      (sample_points i)
  done

(* --------------------------------------------------------------------------- *)
(* Report                                                                      *)
(* --------------------------------------------------------------------------- *)

let json_escape s =
  let b = Buffer.create (String.length s) in
  String.iter (fun c -> match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | c when Char.code c < 32 -> Buffer.add_char b ' '
      | c -> Buffer.add_char b c) s;
  Buffer.contents b

let run () =
  let t0 = Unix.gettimeofday () in
  load_oracle ();
  run_d1 ();
  run_d2 ();
  run_e2 ();
  let extra_names = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) extras []) in
  let extra_fail = List.fold_left (fun acc n -> acc + (Hashtbl.find extras n).failures) 0 extra_names in
  let extra_json =
    String.concat ","
      (List.map (fun n ->
           let e = Hashtbl.find extras n in
           Printf.sprintf "\"%s\":{\"checks\":%d,\"failures\":%d,\"live_differences\":%d,\"failure_samples\":[%s]}"
             n e.checks e.failures e.live_diff
             (String.concat "," (List.map (fun m -> "\"" ^ m ^ "\"") (List.rev e.notes))))
         extra_names) in
  let names = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) table []) in
  let tot f = List.fold_left (fun acc n -> acc + f (Hashtbl.find table n)) 0 names in
  let unexplained = tot (fun s -> Option.value ~default:0 (Hashtbl.find_opt s.attribution "unexplained")) in
  let known = tot (fun s -> Option.value ~default:0 (Hashtbl.find_opt s.attribution "bug_pow_nan_special_values")) in
  let rocq_bad = tot (fun s -> s.rocq_unsound + s.rocq_crash) in
  let premise_violations = List.fold_left (fun acc (_, n) -> acc + n) 0 !premises in
  let passed = unexplained = 0 && rocq_bad = 0 && premise_violations = 0 && extra_fail = 0 in
  let ops_json =
    String.concat ","
      (List.map (fun n ->
           let s = Hashtbl.find table n in
           let attr = String.concat ","
               (Hashtbl.fold (fun k v acc -> Printf.sprintf "\"%s\":%d" k v :: acc) s.attribution []) in
           Printf.sprintf
             "\"%s\":{\"cases\":%d,\"samples\":%d,\"live_unsound\":%d,\"live_crash\":%d,\"rocq_unsound\":%d,\"rocq_crash\":%d,\"equal\":%d,\"rocq_tighter\":%d,\"live_tighter\":%d,\"incomparable\":%d,\"libm_off_table\":%d,\"attribution\":{%s},\"failure_samples\":[%s]}"
             n s.cases s.samples s.live_unsound s.live_crash s.rocq_unsound s.rocq_crash s.equal s.rocq_tighter
             s.live_tighter s.incomparable s.libm_off_table attr
             (String.concat "," (List.map (fun m -> "\"" ^ json_escape m ^ "\"") (List.rev s.samples_out))))
         names) in
  let prem_json = String.concat "," (List.map (fun (k, v) -> Printf.sprintf "\"%s\":%d" k v) (List.rev !premises)) in
  let json =
    Printf.sprintf
      "{\"seed\":%d,\"random_cases\":%d,\"seconds\":%.3f,\"frama_c\":\"%s\",\"part_d_e\":{\"operations\":%d,\"cases\":%d,\"samples\":%d,\"live_unsound\":%d,\"live_unsound_known_bug_pow_nan_special_values\":%d,\"live_unsound_unexplained\":%d,\"live_crash\":%d,\"rocq_unsound\":%d,\"rocq_crash\":%d,\"equal\":%d,\"rocq_tighter\":%d,\"live_tighter\":%d,\"incomparable\":%d,\"by_operation\":{%s}},\"part_e_other_operations\":{%s},\"oracle_premises\":{%s},\"passed\":%b}"
      seed random_cases (Unix.gettimeofday () -. t0) (json_escape K.System_config.Version.id) (List.length names)
      (tot (fun s -> s.cases)) (tot (fun s -> s.samples)) (tot (fun s -> s.live_unsound)) known unexplained
      (tot (fun s -> s.live_crash)) (tot (fun s -> s.rocq_unsound)) (tot (fun s -> s.rocq_crash))
      (tot (fun s -> s.equal)) (tot (fun s -> s.rocq_tighter)) (tot (fun s -> s.live_tighter))
      (tot (fun s -> s.incomparable)) ops_json extra_json prem_json passed in
  let out = Option.value ~default:"probe_report.json" (Sys.getenv_opt "DIFF_OUT") in
  let oc = open_out out in
  output_string oc json;
  output_char oc '\n';
  close_out oc;
  Printf.printf "[probe] cases=%d samples=%d live_unsound=%d (known pow=%d, unexplained=%d) rocq_unsound=%d rocq_crash=%d passed=%b\n%!"
    (tot (fun s -> s.cases)) (tot (fun s -> s.samples)) (tot (fun s -> s.live_unsound)) known unexplained
    (tot (fun s -> s.rocq_unsound)) (tot (fun s -> s.rocq_crash)) passed;
  if not passed then exit 1

let () = K.Boot.Main.extend run
