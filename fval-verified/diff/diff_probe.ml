(* Differential verification harness comparing:
     - Verified Track: Rocq + Flocq verified & extracted OCaml (`Fval_entry`)
     - Reference: Live Frama-C 34.0~beta (`Frama_c_kernel.Fval` + `Ival`)
     - C99 Oracle: Real C99 IEEE-754 gcc/clang execution (`c99_float_oracle.c`)

   Compiled inside `framac-analysis:latest` as a Frama-C `.cmxs` plugin and
   executed via `frama-c -no-autoload-plugins -load-module`.

   Checks across all 45 `FVAL_CORE` operations for both `Single` (binary32)
   and `Double` (binary64):
     1. Well-formedness (`wf`) of every output floating-point interval.
     2. Concrete-point IEEE-754 soundness against independent reference semantics
        (exact binary64 + double-rounding-free Zarith binary32 subnormal oracle).
     3. Precision comparison between verified `Fval_core` and Frama-C 34.0~beta.
     4. Explicit reproduction of all 3 known Frama-C 34.0~beta float bugs
        (`bug_fval_backward_cast`, `bug_fval_backward_add`, `bug_fval_backward_sub`)
        where Frama-C fails/crashes while verified `Fval_core` succeeds cleanly.
     5. Full C99 gcc/clang oracle verification on singletons, 4 enclosing
        interval shapes (bounded, zero-straddling, infinite, NaN-flagged),
        and backward constraints.

   Emits structured JSON report to `DIFF_OUT` (default: stdout) and exits with
   code 0 iff `Fval_core` has zero failures, the C99 oracle has zero failures,
   all 45 operations are tested, and all 3 known Frama-C bugs reproduce while
   succeeding on `Fval_core`. *)

module type FVAL_CORE = sig
  type fprec = Single | Double | Long_Double | Real
  type fval = FNaN | FItv of float * float * bool
  type 'a or_bottom = Bottom | Value of 'a
  type relation = Lt | Le | Gt | Ge | Eq | Ne
  type truth = True | False | Unknown

  (* 22 lattice & predicate ops *)
  val nan : fval
  val pos_infinity : fprec -> fval
  val neg_infinity : fprec -> fval
  val singleton : fprec -> float -> fval
  val inject : fprec -> bool -> float -> float -> fval or_bottom
  val top : fprec -> fval
  val top_finite : fprec -> fval
  val is_included : fval -> fval -> bool
  val join : fval -> fval -> fval
  val narrow : fval -> fval -> fval or_bottom
  val widen : fprec -> float list -> fval -> fval -> fval
  val is_finite : fval -> truth
  val is_infinite : fval -> truth
  val is_not_nan : fval -> truth
  val is_negative : fval -> truth
  val contains_a_zero : fval -> bool
  val contains_pos_zero : fval -> bool
  val contains_neg_zero : fval -> bool
  val contains_non_zero : fval -> bool
  val contains_pos_infinity : fval -> bool
  val contains_neg_infinity : fval -> bool
  val contains_nan : fval -> bool

  (* 11 forward arithmetic & unary ops *)
  val neg : fval -> fval
  val abs : fprec -> fval -> fval
  val add : fprec -> fval -> fval -> fval
  val sub : fprec -> fval -> fval -> fval
  val mul : fprec -> fval -> fval -> fval
  val div : fprec -> fval -> fval -> fval
  val sqrt : fprec -> fval -> fval
  val floor : fprec -> fval -> fval
  val ceil : fprec -> fval -> fval
  val trunc : fprec -> fval -> fval
  val round : fprec -> fval -> fval

  (* 8 comparison & backward ops *)
  val forward_comp : relation -> fval -> fval -> truth
  val backward_comp_left_true : relation -> fprec -> fval -> fval -> fval or_bottom
  val backward_comp_left_false : relation -> fprec -> fval -> fval -> fval or_bottom
  val backward_is_finite : fprec -> bool -> fval -> fval or_bottom
  val backward_is_infinite : fprec -> bool -> fval -> fval or_bottom
  val backward_is_nan : bool -> fval -> fval or_bottom
  val backward_add : fprec -> fval -> fval -> fval -> (fval * fval) or_bottom
  val backward_sub : fprec -> fval -> fval -> fval -> (fval * fval) or_bottom

  (* 4 cast ops *)
  val forward_cast : fprec -> fprec -> fval -> fval
  val backward_cast : fprec -> fprec -> fval -> fval or_bottom
  val cast_int_to_float : fprec -> Z.t option -> Z.t option -> fval
  val cast_float_to_int : fprec -> bool -> Z.t -> fval -> (Z.t * Z.t) or_bottom
end

(* Compile-time signature conformance check for extracted verified module *)
module Verified_raw : FVAL_CORE = Fval_entry

(* Canonical shared types used throughout the harness *)
type fprec = Single | Double
type fval = FNaN | FItv of float * float * bool
type 'a or_bottom = Bottom | Value of 'a
type relation = Lt | Le | Gt | Ge | Eq | Ne
type truth = True | False | Unknown

module Lift (M : FVAL_CORE) = struct
  let to_m_prec = function
    | Single -> M.Single
    | Double -> M.Double

  let to_m = function
    | FNaN -> M.FNaN
    | FItv (lo, hi, n) -> M.FItv (lo, hi, n)

  let of_m = function
    | M.FNaN -> FNaN
    | M.FItv (lo, hi, n) -> FItv (lo, hi, n)

  let of_m_ob f = function
    | M.Bottom -> Bottom
    | M.Value x -> Value (f x)

  let to_m_rel = function
    | Lt -> M.Lt
    | Le -> M.Le
    | Gt -> M.Gt
    | Ge -> M.Ge
    | Eq -> M.Eq
    | Ne -> M.Ne

  let of_m_truth = function
    | M.True -> True
    | M.False -> False
    | M.Unknown -> Unknown

  let nan = of_m M.nan
  let pos_infinity p = of_m (M.pos_infinity (to_m_prec p))
  let neg_infinity p = of_m (M.neg_infinity (to_m_prec p))
  let singleton p x = of_m (M.singleton (to_m_prec p) x)
  let inject p n lo hi = of_m_ob of_m (M.inject (to_m_prec p) n lo hi)
  let top p = of_m (M.top (to_m_prec p))
  let top_finite p = of_m (M.top_finite (to_m_prec p))
  let is_included a b = M.is_included (to_m a) (to_m b)
  let join a b = of_m (M.join (to_m a) (to_m b))
  let narrow a b = of_m_ob of_m (M.narrow (to_m a) (to_m b))
  let widen p hints a b = of_m (M.widen (to_m_prec p) hints (to_m a) (to_m b))
  let is_finite a = of_m_truth (M.is_finite (to_m a))
  let is_infinite a = of_m_truth (M.is_infinite (to_m a))
  let is_not_nan a = of_m_truth (M.is_not_nan (to_m a))
  let is_negative a = of_m_truth (M.is_negative (to_m a))
  let contains_a_zero a = M.contains_a_zero (to_m a)
  let contains_pos_zero a = M.contains_pos_zero (to_m a)
  let contains_neg_zero a = M.contains_neg_zero (to_m a)
  let contains_non_zero a = M.contains_non_zero (to_m a)
  let contains_pos_infinity a = M.contains_pos_infinity (to_m a)
  let contains_neg_infinity a = M.contains_neg_infinity (to_m a)
  let contains_nan a = M.contains_nan (to_m a)
  let neg a = of_m (M.neg (to_m a))
  let abs p a = of_m (M.abs (to_m_prec p) (to_m a))
  let add p a b = of_m (M.add (to_m_prec p) (to_m a) (to_m b))
  let sub p a b = of_m (M.sub (to_m_prec p) (to_m a) (to_m b))
  let mul p a b = of_m (M.mul (to_m_prec p) (to_m a) (to_m b))
  let div p a b = of_m (M.div (to_m_prec p) (to_m a) (to_m b))
  let sqrt p a = of_m (M.sqrt (to_m_prec p) (to_m a))
  let floor p a = of_m (M.floor (to_m_prec p) (to_m a))
  let ceil p a = of_m (M.ceil (to_m_prec p) (to_m a))
  let trunc p a = of_m (M.trunc (to_m_prec p) (to_m a))
  let round p a = of_m (M.round (to_m_prec p) (to_m a))
  let forward_comp rel a b = of_m_truth (M.forward_comp (to_m_rel rel) (to_m a) (to_m b))

  let backward_comp_left_true rel p a b =
    of_m_ob of_m (M.backward_comp_left_true (to_m_rel rel) (to_m_prec p) (to_m a) (to_m b))

  let backward_comp_left_false rel p a b =
    of_m_ob of_m (M.backward_comp_left_false (to_m_rel rel) (to_m_prec p) (to_m a) (to_m b))

  let backward_is_finite p pos a =
    of_m_ob of_m (M.backward_is_finite (to_m_prec p) pos (to_m a))

  let backward_is_infinite p pos a =
    of_m_ob of_m (M.backward_is_infinite (to_m_prec p) pos (to_m a))

  let backward_is_nan pos a = of_m_ob of_m (M.backward_is_nan pos (to_m a))

  let backward_add p l r res =
    of_m_ob (fun (a, b) -> (of_m a, of_m b)) (M.backward_add (to_m_prec p) (to_m l) (to_m r) (to_m res))

  let backward_sub p l r res =
    of_m_ob (fun (a, b) -> (of_m a, of_m b)) (M.backward_sub (to_m_prec p) (to_m l) (to_m r) (to_m res))

  let forward_cast src dst a = of_m (M.forward_cast (to_m_prec src) (to_m_prec dst) (to_m a))

  let backward_cast src dst a =
    of_m_ob of_m (M.backward_cast (to_m_prec src) (to_m_prec dst) (to_m a))

  let cast_int_to_float p lo hi = of_m (M.cast_int_to_float (to_m_prec p) lo hi)

  let cast_float_to_int p signed sz a =
    of_m_ob (fun x -> x) (M.cast_float_to_int (to_m_prec p) signed sz (to_m a))
end

module V = Lift (Verified_raw)

(* ---------- IEEE-754 low-level reference helpers ---------- *)

let is_nan (x : float) : bool = Float.is_nan x
let is_inf (x : float) : bool = classify_float x = FP_infinite
let is_finite (x : float) : bool = Float.is_finite x
let sign_bit (x : float) : bool = Int64.compare (Int64.bits_of_float x) 0L < 0

let neg_float (x : float) : float =
  if is_nan x then x
  else Int64.float_of_bits (Int64.logxor (Int64.bits_of_float x) Int64.min_int)

let abs_float (x : float) : float =
  if is_nan x then x
  else Int64.float_of_bits (Int64.logand (Int64.bits_of_float x) Int64.max_int)

let round_to_prec (prec : fprec) (x : float) : float =
  match prec with
  | Single ->
    if is_nan x then Float.nan
    else Int32.float_of_bits (Int32.bits_of_float x)
  | Double -> x

let is_prec_representable (prec : fprec) (x : float) : bool =
  match prec with
  | Double -> true
  | Single ->
    is_nan x
    || Int64.equal (Int64.bits_of_float x) (Int64.bits_of_float (round_to_prec Single x))

(* Exact total order on non-NaNs: -inf < neg finite < -0.0 < +0.0 < pos finite < +inf *)
let flt_total_compare (a : float) (b : float) : int =
  let ba = Int64.bits_of_float a in
  let bb = Int64.bits_of_float b in
  if Int64.equal ba bb then 0
  else
    let sa = Int64.compare ba 0L < 0 in
    let sb = Int64.compare bb 0L < 0 in
    match sa, sb with
    | true, false -> -1
    | false, true -> 1
    | false, false -> Int64.unsigned_compare ba bb
    | true, true -> Int64.unsigned_compare bb ba

let flt_min (a : float) (b : float) : float = if flt_total_compare a b <= 0 then a else b
let flt_max (a : float) (b : float) : float = if flt_total_compare a b >= 0 then a else b

let max_fin_of = function
  | Single -> Int32.float_of_bits 0x7f7fffffl
  | Double -> Int64.float_of_bits 0x7fefffffffffffffL

let min_norm_of = function
  | Single -> Int32.float_of_bits 0x00800000l
  | Double -> Int64.float_of_bits 0x0010000000000000L

let max_sub_of = function
  | Single -> Int32.float_of_bits 0x007fffffl
  | Double -> Int64.float_of_bits 0x000fffffffffffffL

let min_sub_of = function
  | Single -> Int32.float_of_bits 0x00000001l
  | Double -> Int64.float_of_bits 0x0000000000000001L

let next_float (prec : fprec) (x : float) : float =
  if is_nan x then x
  else
    match prec with
    | Single ->
      let b = Int32.bits_of_float x in
      if Int32.equal b 0x7f800000l then infinity
      else if Int32.equal b Int32.min_int then 0.0
      else if Int32.compare b 0l < 0 then Int32.float_of_bits (Int32.sub b 1l)
      else Int32.float_of_bits (Int32.add b 1l)
    | Double ->
      let b = Int64.bits_of_float x in
      if Int64.equal b 0x7ff0000000000000L then infinity
      else if Int64.equal b Int64.min_int then 0.0
      else if Int64.compare b 0L < 0 then Int64.float_of_bits (Int64.sub b 1L)
      else Int64.float_of_bits (Int64.add b 1L)

let prev_float (prec : fprec) (x : float) : float =
  if is_nan x then x else neg_float (next_float prec (neg_float x))

(* ---------- Live Frama-C 34.0~beta reference adapter ---------- *)

module FC = struct
  module Fval = Frama_c_kernel.Fval
  module Ival = Frama_c_kernel.Ival
  module Cil_types = Frama_c_kernel.Cil_types
  module Abstract_interp = Frama_c_kernel.Abstract_interp
  module Datatype = Frama_c_kernel.Datatype

  let to_fc_prec = function
    | Single -> Fval.Single
    | Double -> Fval.Double

  let to_fc_fval (prec : fprec) (fv : fval) : Fval.t =
    match fv with
    | FNaN -> Fval.nan
    | FItv (lo, hi, nan) ->
      Fval.inject ~nan (to_fc_prec prec) (Fval.F.of_float lo) (Fval.F.of_float hi)

  let of_fc_fval (x : Fval.t) : fval =
    match Fval.min_and_max x with
    | None, _ -> FNaN
    | Some (lo, hi), nan -> FItv (Fval.F.to_float lo, Fval.F.to_float hi, nan)

  let of_fc_ob f = function
    | `Bottom -> Bottom
    | `Value x -> Value (f x)

  let to_fc_rel = function
    | Lt -> Cil_types.Rlt
    | Le -> Cil_types.Rle
    | Gt -> Cil_types.Rgt
    | Ge -> Cil_types.Rge
    | Eq -> Cil_types.Req
    | Ne -> Cil_types.Rneq

  let of_fc_truth = function
    | Abstract_interp.True -> True
    | Abstract_interp.False -> False
    | Abstract_interp.Unknown -> Unknown

  let nan = of_fc_fval Fval.nan
  let pos_infinity p = of_fc_fval (Fval.pos_infinity (to_fc_prec p))
  let neg_infinity p = of_fc_fval (Fval.neg_infinity (to_fc_prec p))

  let singleton p x =
    if is_nan x then FNaN
    else
      let xr = round_to_prec p x in
      of_fc_fval (Fval.inject ~nan:false (to_fc_prec p) (Fval.F.of_float xr) (Fval.F.of_float xr))

  let inject p nan lo hi =
    if is_nan lo || is_nan hi || flt_total_compare lo hi > 0 then Bottom
    else
      let lo_r = round_to_prec p lo and hi_r = round_to_prec p hi in
      if flt_total_compare lo_r hi_r > 0 then Bottom
      else Value (of_fc_fval (Fval.inject ~nan (to_fc_prec p) (Fval.F.of_float lo_r) (Fval.F.of_float hi_r)))

  let top _p = of_fc_fval Fval.top
  let top_finite p = of_fc_fval (Fval.top_finite (to_fc_prec p))
  let is_included p a b = Fval.is_included (to_fc_fval p a) (to_fc_fval p b)
  let join p a b = of_fc_fval (Fval.join (to_fc_fval p a) (to_fc_fval p b))
  let narrow p a b = of_fc_ob of_fc_fval (Fval.narrow (to_fc_fval p a) (to_fc_fval p b))

  let widen p hints a b =
    let hint = Datatype.Float.Set.of_list hints in
    of_fc_fval (Fval.widen ~hint (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))

  let is_finite p a = of_fc_truth (Fval.is_finite (to_fc_fval p a))
  let is_infinite p a = of_fc_truth (Fval.is_infinite (to_fc_fval p a))
  let is_not_nan p a = of_fc_truth (Fval.is_not_nan (to_fc_fval p a))
  let is_negative p a = of_fc_truth (Fval.is_negative (to_fc_fval p a))
  let contains_a_zero p a = Fval.contains_a_zero (to_fc_fval p a)
  let contains_pos_zero p a = Fval.contains_pos_zero (to_fc_fval p a)
  let contains_neg_zero p a = Fval.contains_neg_zero (to_fc_fval p a)
  let contains_non_zero p a = Fval.contains_non_zero (to_fc_fval p a)
  let contains_pos_infinity p a = Fval.contains_pos_infinity (to_fc_fval p a)
  let contains_neg_infinity p a = Fval.contains_neg_infinity (to_fc_fval p a)
  let contains_nan p a = Fval.contains_nan (to_fc_fval p a)

  let neg p a = of_fc_fval (Fval.neg (to_fc_fval p a))
  let abs p a = of_fc_fval (Fval.abs (to_fc_prec p) (to_fc_fval p a))
  let add p a b = of_fc_fval (Fval.add (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))
  let sub p a b = of_fc_fval (Fval.sub (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))
  let mul p a b = of_fc_fval (Fval.mul (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))
  let div p a b = of_fc_fval (Fval.div (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))
  let sqrt p a = of_fc_fval (Fval.sqrt (to_fc_prec p) (to_fc_fval p a))
  let floor p a = of_fc_fval (Fval.floor (to_fc_prec p) (to_fc_fval p a))
  let ceil p a = of_fc_fval (Fval.ceil (to_fc_prec p) (to_fc_fval p a))
  let trunc p a = of_fc_fval (Fval.trunc (to_fc_prec p) (to_fc_fval p a))
  let round p a = of_fc_fval (Fval.round (to_fc_prec p) (to_fc_fval p a))

  let forward_comp rel p a b =
    of_fc_truth (Fval.forward_comp (to_fc_rel rel) (to_fc_fval p a) (to_fc_fval p b))

  let backward_comp_left_true rel p a b =
    of_fc_ob of_fc_fval
      (Fval.backward_comp_left_true (to_fc_rel rel) (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))

  let backward_comp_left_false rel p a b =
    of_fc_ob of_fc_fval
      (Fval.backward_comp_left_false (to_fc_rel rel) (to_fc_prec p) (to_fc_fval p a) (to_fc_fval p b))

  let backward_is_finite p positive a =
    of_fc_ob of_fc_fval (Fval.backward_is_finite ~positive (to_fc_prec p) (to_fc_fval p a))

  let backward_is_infinite p positive a =
    of_fc_ob of_fc_fval (Fval.backward_is_infinite ~positive (to_fc_prec p) (to_fc_fval p a))

  let backward_is_nan p positive a =
    of_fc_ob of_fc_fval (Fval.backward_is_nan ~positive (to_fc_fval p a))

  let backward_add p left right result =
    of_fc_ob
      (fun (l', r') -> (of_fc_fval l', of_fc_fval r'))
      (Fval.backward_add (to_fc_prec p) ~left:(to_fc_fval p left) ~right:(to_fc_fval p right)
         ~result:(to_fc_fval p result))

  let backward_sub p left right result =
    of_fc_ob
      (fun (l', r') -> (of_fc_fval l', of_fc_fval r'))
      (Fval.backward_sub (to_fc_prec p) ~left:(to_fc_fval p left) ~right:(to_fc_fval p right)
         ~result:(to_fc_fval p result))

  let forward_cast src dst a =
    of_fc_fval (Fval.forward_cast ~dst:(to_fc_prec dst) (to_fc_fval src a))

  let backward_cast src dst a =
    of_fc_ob of_fc_fval
      (Fval.backward_cast ~src:(to_fc_prec src) ~dst:(to_fc_prec dst) (to_fc_fval dst a))

  let cast_int_to_float p lo hi =
    of_fc_fval (Fval.cast_int_to_float (to_fc_prec p) lo hi)

  let cast_float_to_int p signed sz a =
    let iv = Ival.inject_float (to_fc_fval p a) in
    let res = Ival.cast_float_to_int ~signed ~size:(Z.to_int sz) iv in
    if Ival.is_bottom res then Bottom
    else
      match Ival.min_and_max res with
      | Some lo, Some hi -> Value (lo, hi)
      | _ -> failwith "Unexpected unbounded result from Ival.cast_float_to_int"
end

(* ---------- Minimal JSON emitter ---------- *)

module J = struct
  let escape s =
    let buf = Buffer.create (String.length s + 8) in
    String.iter
      (fun c ->
        match c with
        | '"' -> Buffer.add_string buf "\\\""
        | '\\' -> Buffer.add_string buf "\\\\"
        | '\n' -> Buffer.add_string buf "\\n"
        | '\r' -> Buffer.add_string buf "\\r"
        | '\t' -> Buffer.add_string buf "\\t"
        | c when Char.code c < 0x20 ->
          Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
        | c -> Buffer.add_char buf c)
      s;
    Buffer.contents buf

  let str s = Printf.sprintf "\"%s\"" (escape s)
  let bool b = if b then "true" else "false"
  let int i = string_of_int i
  let float f = Printf.sprintf "%.3f" f
  let list items = "[" ^ String.concat "," items ^ "]"

  let obj fields =
    let parts = List.map (fun (k, v) -> Printf.sprintf "%s:%s" (str k) v) fields in
    "{" ^ String.concat "," parts ^ "}"
end

(* ---------- Pretty printing & formatting ---------- *)

let pp_prec = function
  | Single -> "f32"
  | Double -> "f64"

let pp_flt (x : float) =
  if is_nan x then "NaN"
  else if x = 0.0 && sign_bit x then "-0.0"
  else if x = 0.0 then "+0.0"
  else if x = infinity then "+inf"
  else if x = neg_infinity then "-inf"
  else Printf.sprintf "%.17g(0x%016Lx)" x (Int64.bits_of_float x)

let pp_fval = function
  | FNaN -> "FNaN"
  | FItv (lo, hi, nan) ->
    Printf.sprintf "[%s .. %s]%s" (pp_flt lo) (pp_flt hi) (if nan then "+NaN" else "")

let pp_fval_ob = function
  | Bottom -> "Bottom"
  | Value v -> pp_fval v

let pp_fval_pair_ob = function
  | Bottom -> "Bottom"
  | Value (a, b) -> Printf.sprintf "(%s, %s)" (pp_fval a) (pp_fval b)

let pp_z_pair_ob = function
  | Bottom -> "Bottom"
  | Value (lo, hi) -> Printf.sprintf "[%s .. %s]" (Z.to_string lo) (Z.to_string hi)

let pp_truth = function
  | True -> "True"
  | False -> "False"
  | Unknown -> "Unknown"

let pp_rel = function
  | Lt -> "Lt"
  | Le -> "Le"
  | Gt -> "Gt"
  | Ge -> "Ge"
  | Eq -> "Eq"
  | Ne -> "Ne"

let clean_exn exn =
  let raw =
    match exn with
    | Frama_c_kernel.Log.AbortFatal ev ->
      "AbortFatal: " ^ Frama_c_kernel.Rich_text.plain ev.Frama_c_kernel.Log.evt_message
    | Frama_c_kernel.Log.AbortError ev ->
      "AbortError: " ^ Frama_c_kernel.Rich_text.plain ev.Frama_c_kernel.Log.evt_message
    | _ -> Printexc.to_string exn
  in
  raw |> String.split_on_char '\n' |> List.map String.trim
  |> List.filter (fun s -> s <> "")
  |> String.concat " "

(* ---------- Reference mathematical semantics (independent IEEE-754 oracle) ---------- *)

let check_wf (prec : fprec) (fv : fval) : bool =
  match fv with
  | FNaN -> true
  | FItv (lo, hi, _has_nan) ->
    (not (is_nan lo))
    && (not (is_nan hi))
    && flt_total_compare lo hi <= 0
    && is_prec_representable prec lo
    && is_prec_representable prec hi

let mem_ref (x : float) (fv : fval) : bool =
  match fv with
  | FNaN -> is_nan x
  | FItv (lo, hi, has_nan) ->
    if is_nan x then has_nan
    else flt_total_compare lo x <= 0 && flt_total_compare x hi <= 0

let fval_equal (a : fval) (b : fval) : bool =
  match a, b with
  | FNaN, FNaN -> true
  | FItv (la, ha, na), FItv (lb, hb, nb) ->
    na = nb && flt_total_compare la lb = 0 && flt_total_compare ha hb = 0
  | _ -> false

let is_included_ref (a : fval) (b : fval) : bool =
  match a, b with
  | FNaN, FNaN -> true
  | FNaN, FItv (_, _, nb) -> nb
  | FItv _, FNaN -> false
  | FItv (la, ha, na), FItv (lb, hb, nb) ->
    (not na || nb) && flt_total_compare lb la <= 0 && flt_total_compare ha hb <= 0

let join_ref (a : fval) (b : fval) : fval =
  match a, b with
  | FNaN, FNaN -> FNaN
  | FNaN, FItv (lo, hi, _) | FItv (lo, hi, _), FNaN -> FItv (lo, hi, true)
  | FItv (la, ha, na), FItv (lb, hb, nb) -> FItv (flt_min la lb, flt_max ha hb, na || nb)

(* Exact decomposition of finite non-zero float into (sign, mant_z, exp2) where
   x = (-1)^sign * mant_z * 2^exp2 *)
let decompose_nonzero_finite (x : float) : bool * Z.t * int =
  let bits = Int64.bits_of_float x in
  let neg = Int64.compare bits 0L < 0 in
  let exp_biased = Int64.to_int (Int64.logand (Int64.shift_right_logical bits 52) 0x7ffL) in
  let frac = Int64.logand bits 0x000fffffffffffffL in
  if exp_biased = 0 then (neg, Z.of_int64 frac, -1074)
  else (neg, Z.of_int64 (Int64.logor frac 0x0010000000000000L), exp_biased - 1023 - 52)

(* Exact RN-even rounding of (-1)^neg * (num / den) * 2^exp2 into binary32 subnormal/min-normal
   quantum 2^-149, used ONLY when double-precision mul/div lands in binary32 subnormal range
   so double rounding is impossible. *)
let round_rat_to_f32_sub (neg : bool) (num : Z.t) (den : Z.t) (exp2 : int) : float =
  let shift = exp2 + 149 in
  let n_scaled, d_scaled =
    if shift >= 0 then (Z.shift_left num shift, den)
    else (num, Z.shift_left den (-shift))
  in
  let q, rem = Z.ediv_rem n_scaled d_scaled in
  let two_rem = Z.shift_left rem 1 in
  let cmp = Z.compare two_rem d_scaled in
  let q' = if cmp > 0 || (cmp = 0 && Z.is_odd q) then Z.succ q else q in
  let mag = Int32.of_int (Z.to_int q') in
  let bits = if neg then Int32.logor Int32.min_int mag else mag in
  Int32.float_of_bits bits

let concrete_mul (prec : fprec) (x : float) (y : float) : float =
  match prec with
  | Double -> x *. y
  | Single ->
    let r64 = x *. y in
    if is_nan r64 || is_inf r64 || r64 = 0.0 || abs_float r64 >= min_norm_of Single then
      round_to_prec Single r64
    else
      let sx, mx, ex = decompose_nonzero_finite x in
      let sy, my, ey = decompose_nonzero_finite y in
      round_rat_to_f32_sub (sx <> sy) (Z.mul mx my) Z.one (ex + ey)

let concrete_div (prec : fprec) (x : float) (y : float) : float =
  match prec with
  | Double -> x /. y
  | Single ->
    let r64 = x /. y in
    if is_nan r64 || is_inf r64 || r64 = 0.0 || abs_float r64 >= min_norm_of Single then
      round_to_prec Single r64
    else
      let sx, mx, ex = decompose_nonzero_finite x in
      let sy, my, ey = decompose_nonzero_finite y in
      round_rat_to_f32_sub (sx <> sy) mx my (ex - ey)

let concrete_add (prec : fprec) (x : float) (y : float) : float =
  (* No double rounding possible for f32 add in f64 (normal: 53 >= 2*24+2; subnormal: exact) *)
  round_to_prec prec (x +. y)

let concrete_sub (prec : fprec) (x : float) (y : float) : float =
  round_to_prec prec (x -. y)

let concrete_sqrt (prec : fprec) (x : float) : float =
  (* sqrt(min_sub_f32) = 2^-74.5 >> 2^-126, never subnormal, zero double rounding *)
  round_to_prec prec (Float.sqrt x)

let concrete_floor (prec : fprec) (x : float) : float = round_to_prec prec (Float.floor x)
let concrete_ceil (prec : fprec) (x : float) : float = round_to_prec prec (Float.ceil x)
let concrete_trunc (prec : fprec) (x : float) : float = round_to_prec prec (Float.trunc x)
let concrete_round (prec : fprec) (x : float) : float = round_to_prec prec (Float.round x)

let eval_rel (rel : relation) (x : float) (y : float) : bool =
  if is_nan x || is_nan y then
    match rel with
    | Ne -> true
    | _ -> false
  else
    match rel with
    | Lt -> x < y
    | Le -> x <= y
    | Gt -> x > y
    | Ge -> x >= y
    | Eq -> x = y
    | Ne -> x <> y

(* Exact double-rounding-free Z.t -> float (RN-even) *)
let z_to_float_rn (prec : fprec) (z : Z.t) : float =
  if Z.equal z Z.zero then 0.0
  else
    let neg = Z.lt z Z.zero in
    let a = Z.abs z in
    let p, emax = match prec with Single -> (24, 128) | Double -> (53, 1024) in
    let n = Z.numbits a in
    let mag_f =
      if n <= p then Z.to_float a
      else
        let shift = n - p in
        let q = Z.shift_right a shift in
        let rem = Z.sub a (Z.shift_left q shift) in
        let half = Z.shift_left Z.one (shift - 1) in
        let cmp = Z.compare rem half in
        let q' = if cmp > 0 || (cmp = 0 && Z.is_odd q) then Z.succ q else q in
        let carry_lim = Z.shift_left Z.one p in
        let mant, exp =
          if Z.equal q' carry_lim then (Z.shift_right q' 1, n) else (q', n - 1)
        in
        if exp >= emax then infinity
        else Float.ldexp (Z.to_float mant) (exp - (p - 1))
    in
    if neg then neg_float mag_f else mag_f

(* Exact truncation of any finite float toward zero to Z.t option *)
let float_trunc_to_z (x : float) : Z.t option =
  if not (is_finite x) then None
  else
    let bits = Int64.bits_of_float x in
    let neg = Int64.compare bits 0L < 0 in
    let exp_biased = Int64.to_int (Int64.logand (Int64.shift_right_logical bits 52) 0x7ffL) in
    let frac = Int64.logand bits 0x000fffffffffffffL in
    if exp_biased = 0 then Some Z.zero
    else
      let e = exp_biased - 1023 in
      if e < 0 then Some Z.zero
      else
        let mant = Z.of_int64 (Int64.logor frac 0x0010000000000000L) in
        let shift = e - 52 in
        let mag = if shift >= 0 then Z.shift_left mant shift else Z.shift_right mant (-shift) in
        Some (if neg then Z.neg mag else mag)

let int_bounds (signed : bool) (sz : Z.t) : Z.t * Z.t =
  let bits = Z.to_int sz in
  if signed then
    let half = Z.shift_left Z.one (bits - 1) in
    (Z.neg half, Z.pred half)
  else (Z.zero, Z.pred (Z.shift_left Z.one bits))

let dedup_floats (xs : float list) : float list =
  let has_nan = List.exists is_nan xs in
  let non_nan = List.filter (fun x -> not (is_nan x)) xs in
  let sorted = List.sort flt_total_compare non_nan in
  let rec go acc = function
    | [] -> List.rev acc
    | [ x ] -> List.rev (x :: acc)
    | x :: (y :: _ as tl) ->
      if flt_total_compare x y = 0 then go acc tl else go (x :: acc) tl
  in
  let res = go [] sorted in
  if has_nan then Float.nan :: res else res

let anchor_floats (prec : fprec) : float list =
  let min_sub = min_sub_of prec in
  let max_sub = max_sub_of prec in
  let min_norm = min_norm_of prec in
  let max_fin = max_fin_of prec in
  List.map (round_to_prec prec)
    [
      neg_infinity;
      neg_float max_fin;
      -16777216.0;
      -2147483648.0;
      -32768.0;
      -129.5;
      -128.5;
      -128.0;
      -2.5;
      -2.0;
      -1.5;
      -1.0;
      -0.5;
      -0.25;
      neg_float min_norm;
      neg_float max_sub;
      neg_float min_sub;
      -0.0;
      0.0;
      min_sub;
      max_sub;
      min_norm;
      0.25;
      0.5;
      1.0;
      1.5;
      2.0;
      2.5;
      127.0;
      127.5;
      128.0;
      255.0;
      255.5;
      256.0;
      32767.0;
      65535.0;
      16777215.0;
      16777216.0;
      max_fin;
      infinity;
    ]

(* Deterministic concrete point sampler for any well-formed fval *)
let sample_points (prec : fprec) (fv : fval) : float list =
  if not (check_wf prec fv) then []
  else
    match fv with
    | FNaN -> [ Float.nan ]
    | FItv (lo, hi, has_nan) ->
      let acc = ref (if has_nan then [ Float.nan ] else []) in
      let add x = if mem_ref x fv then acc := x :: !acc in
      add lo;
      add (next_float prec lo);
      add (next_float prec (next_float prec lo));
      add hi;
      add (prev_float prec hi);
      add (prev_float prec (prev_float prec hi));
      if is_finite lo && is_finite hi then (
        let mid = round_to_prec prec ((lo *. 0.5) +. (hi *. 0.5)) in
        if not (is_nan mid) then add mid);
      List.iter add (anchor_floats prec);
      dedup_floats !acc

(* ---------- Precision comparison ---------- *)

type prec_cmp = Equal | LeftTighter | RightTighter | Incomparable

let compare_fval_prec (a : fval) (b : fval) : prec_cmp =
  if fval_equal a b then Equal
  else
    match is_included_ref a b, is_included_ref b a with
    | true, true -> Equal
    | true, false -> LeftTighter
    | false, true -> RightTighter
    | false, false -> Incomparable

let compare_ob_prec (a : fval or_bottom) (b : fval or_bottom) : prec_cmp =
  match a, b with
  | Bottom, Bottom -> Equal
  | Bottom, Value _ -> LeftTighter
  | Value _, Bottom -> RightTighter
  | Value x, Value y -> compare_fval_prec x y

let compare_pair_ob_prec (a : (fval * fval) or_bottom) (b : (fval * fval) or_bottom) : prec_cmp =
  match a, b with
  | Bottom, Bottom -> Equal
  | Bottom, Value _ -> LeftTighter
  | Value _, Bottom -> RightTighter
  | Value (a1, a2), Value (b1, b2) ->
    let ab = is_included_ref a1 b1 && is_included_ref a2 b2 in
    let ba = is_included_ref b1 a1 && is_included_ref b2 a2 in
    match ab, ba with
    | true, true -> Equal
    | true, false -> LeftTighter
    | false, true -> RightTighter
    | false, false -> Incomparable

let compare_zpair_ob_prec (a : (Z.t * Z.t) or_bottom) (b : (Z.t * Z.t) or_bottom) : prec_cmp =
  match a, b with
  | Bottom, Bottom -> Equal
  | Bottom, Value _ -> LeftTighter
  | Value _, Bottom -> RightTighter
  | Value (la, ha), Value (lb, hb) ->
    let ab = Z.leq lb la && Z.leq ha hb in
    let ba = Z.leq la lb && Z.leq hb ha in
    match ab, ba with
    | true, true -> Equal
    | true, false -> LeftTighter
    | false, true -> RightTighter
    | false, false -> Incomparable

let compare_truth_prec (a : truth) (b : truth) : prec_cmp =
  if a = b then Equal
  else
    match a, b with
    | (True | False), Unknown -> LeftTighter
    | Unknown, (True | False) -> RightTighter
    | _ -> Incomparable

let compare_bool_prec (a : bool) (b : bool) : prec_cmp =
  if a = b then Equal else if not a && b then LeftTighter else RightTighter

(* ---------- Statistics accumulation ---------- *)

type pair_prec = {
  mutable equal : int;
  mutable left_tighter : int;
  mutable right_tighter : int;
  mutable incomparable : int;
  mutable skipped_unsound : int;
}

let mk_pair_prec () =
  { equal = 0; left_tighter = 0; right_tighter = 0; incomparable = 0; skipped_unsound = 0 }

let bump_prec (p : pair_prec) = function
  | Equal -> p.equal <- p.equal + 1
  | LeftTighter -> p.left_tighter <- p.left_tighter + 1
  | RightTighter -> p.right_tighter <- p.right_tighter + 1
  | Incomparable -> p.incomparable <- p.incomparable + 1

type track_stats = {
  mutable total : int;
  mutable wf_failures : int;
  mutable soundness_failures : int;
  mutable crashes : int;
}

let mk_track_stats () = { total = 0; wf_failures = 0; soundness_failures = 0; crashes = 0 }

type op_stats = {
  op_name : string;
  mutable cases : int;
  v_stats : track_stats;
  fc_stats : track_stats;
  v_vs_fc : pair_prec;
}

let op_table : (string, op_stats) Hashtbl.t = Hashtbl.create 64
let op_order : string list ref = ref []

let get_op_stats (name : string) : op_stats =
  match Hashtbl.find_opt op_table name with
  | Some s -> s
  | None ->
    let s =
      {
        op_name = name;
        cases = 0;
        v_stats = mk_track_stats ();
        fc_stats = mk_track_stats ();
        v_vs_fc = mk_pair_prec ();
      }
    in
    Hashtbl.add op_table name s;
    op_order := name :: !op_order;
    s

type failure_sample = {
  track : string;
  op : string;
  kind : string;
  detail : string;
}

let max_samples_per_track = 40
let failure_samples : failure_sample list ref = ref []
let sample_counts : (string, int) Hashtbl.t = Hashtbl.create 8

let record_failure ~track ~op ~kind ~detail =
  let cur = Option.value ~default:0 (Hashtbl.find_opt sample_counts track) in
  if cur < max_samples_per_track then (
    Hashtbl.replace sample_counts track (cur + 1);
    failure_samples := { track; op; kind; detail } :: !failure_samples)

type 'a eval_outcome =
  | Ok_sound of 'a
  | Fail_wf of 'a * string
  | Fail_sound of 'a * string
  | Fail_crash of string

let run_one ~track ~op (st : track_stats) ~eval ~check_wf_out ~check_sound_out =
  st.total <- st.total + 1;
  try
    let res = eval () in
    match check_wf_out res with
    | Some msg ->
      st.wf_failures <- st.wf_failures + 1;
      record_failure ~track ~op ~kind:"wf" ~detail:msg;
      Fail_wf (res, msg)
    | None -> (
      match check_sound_out res with
      | Some msg ->
        st.soundness_failures <- st.soundness_failures + 1;
        record_failure ~track ~op ~kind:"soundness" ~detail:msg;
        Fail_sound (res, msg)
      | None -> Ok_sound res)
  with exn ->
    let msg = clean_exn exn in
    st.crashes <- st.crashes + 1;
    record_failure ~track ~op ~kind:"crash" ~detail:msg;
    Fail_crash msg

let check_case ~op ~eval_v ~eval_fc ~check_wf_out ~check_sound_out ~cmp_prec =
  let os = get_op_stats op in
  os.cases <- os.cases + 1;
  let rv = run_one ~track:"fval_core" ~op os.v_stats ~eval:eval_v ~check_wf_out ~check_sound_out in
  let rfc = run_one ~track:"framac" ~op os.fc_stats ~eval:eval_fc ~check_wf_out ~check_sound_out in
  match rv, rfc with
  | Ok_sound vv, Ok_sound vfc -> bump_prec os.v_vs_fc (cmp_prec vv vfc)
  | _ -> os.v_vs_fc.skipped_unsound <- os.v_vs_fc.skipped_unsound + 1

(* ---------- Reusable outcome validators ---------- *)

let wf_fval_opt prec fv =
  if check_wf prec fv then None else Some ("ill-formed fval: " ^ pp_fval fv)

let wf_ob_opt prec = function
  | Bottom -> None
  | Value v -> wf_fval_opt prec v

let wf_pair_ob_opt prec = function
  | Bottom -> None
  | Value (a, b) -> (
    match wf_fval_opt prec a with
    | Some _ as e -> e
    | None -> wf_fval_opt prec b)

let wf_zpair_ob_opt = function
  | Bottom -> None
  | Value (lo, hi) ->
    if Z.leq lo hi then None
    else Some (Printf.sprintf "ill-formed Z pair: [%s..%s]" (Z.to_string lo) (Z.to_string hi))

let wf_none _ = None

let check_unary_over ~label ~prec ~concrete_fn a (res : fval) =
  let pts = sample_points prec a in
  let rec go = function
    | [] -> None
    | x :: tl ->
      let y = concrete_fn x in
      if mem_ref y res then go tl
      else
        Some
          (Printf.sprintf "%s[%s](%s) -> %s misses f(%s)=%s" label (pp_prec prec) (pp_fval a)
             (pp_fval res) (pp_flt x) (pp_flt y))
  in
  go pts

let check_binary_over ~label ~prec ~concrete_fn a b (res : fval) =
  let pts1 = sample_points prec a in
  let pts2 = sample_points prec b in
  let rec go1 = function
    | [] -> None
    | x :: tl1 ->
      let rec go2 = function
        | [] -> go1 tl1
        | y :: tl2 ->
          let z = concrete_fn x y in
          if mem_ref z res then go2 tl2
          else
            Some
              (Printf.sprintf "%s[%s](%s, %s) -> %s misses f(%s,%s)=%s" label (pp_prec prec)
                 (pp_fval a) (pp_fval b) (pp_fval res) (pp_flt x) (pp_flt y) (pp_flt z))
      in
      go2 pts2
  in
  go1 pts1

let check_truth_pred ~label ~prec ~concrete_pred a (res : truth) =
  match res with
  | Unknown -> None
  | True | False ->
    let want = res = True in
    let pts = sample_points prec a in
    let rec go = function
      | [] -> None
      | x :: tl ->
        if concrete_pred x = want then go tl
        else
          Some
            (Printf.sprintf "%s[%s](%s) -> %s contradicted by %s" label (pp_prec prec) (pp_fval a)
               (pp_truth res) (pp_flt x))
    in
    go pts

let check_is_negative_sound ~prec a (res : truth) =
  match res with
  | Unknown -> None
  | True | False ->
    if mem_ref Float.nan a then
      Some (Printf.sprintf "is_negative(%s) -> %s despite NaN membership" (pp_fval a) (pp_truth res))
    else check_truth_pred ~label:"is_negative" ~prec ~concrete_pred:sign_bit a res

let check_contains_sound ~label ~prec ~concrete_pred a (res : bool) =
  if res then None
  else
    let pts = sample_points prec a in
    let rec go = function
      | [] -> None
      | x :: tl ->
        if not (concrete_pred x) then go tl
        else
          Some
            (Printf.sprintf "%s(%s) -> false contradicted by %s" label (pp_fval a) (pp_flt x))
    in
    go pts

let check_forward_comp_sound ~prec rel a b (res : truth) =
  match res with
  | Unknown -> None
  | True | False ->
    let want = res = True in
    let pts1 = sample_points prec a in
    let pts2 = sample_points prec b in
    let rec go1 = function
      | [] -> None
      | x :: tl1 ->
        let rec go2 = function
          | [] -> go1 tl1
          | y :: tl2 ->
            if eval_rel rel x y = want then go2 tl2
            else
              Some
                (Printf.sprintf "forward_comp(%s, %s, %s) -> %s contradicted by (%s, %s)"
                   (pp_rel rel) (pp_fval a) (pp_fval b) (pp_truth res) (pp_flt x) (pp_flt y))
        in
        go2 pts2
    in
    go1 pts1

let check_backward_comp_left_sound ~want ~prec rel a b (res : fval or_bottom) =
  let pts1 = sample_points prec a in
  let pts2 = sample_points prec b in
  let rec go1 = function
    | [] -> None
    | x :: tl1 ->
      let rec go2 = function
        | [] -> go1 tl1
        | y :: tl2 ->
          if eval_rel rel x y <> want then go2 tl2
          else
            match res with
            | Bottom ->
              Some
                (Printf.sprintf "backward_comp_left_%b(%s, %s, %s) -> Bottom drops x=%s (y=%s)"
                   want (pp_rel rel) (pp_fval a) (pp_fval b) (pp_flt x) (pp_flt y))
            | Value rv ->
              if mem_ref x rv then go2 tl2
              else
                Some
                  (Printf.sprintf "backward_comp_left_%b(%s, %s, %s) -> %s drops x=%s (y=%s)"
                     want (pp_rel rel) (pp_fval a) (pp_fval b) (pp_fval rv) (pp_flt x) (pp_flt y))
      in
      go2 pts2
  in
  go1 pts1

let check_backward_pred_sound ~label ~prec ~pred ~positive a (res : fval or_bottom) =
  let pts = sample_points prec a in
  let rec go = function
    | [] -> None
    | x :: tl ->
      if pred x <> positive then go tl
      else
        match res with
        | Bottom ->
          Some
            (Printf.sprintf "%s(pos=%b, %s) -> Bottom drops witness %s" label positive (pp_fval a)
               (pp_flt x))
        | Value rv ->
          if mem_ref x rv then go tl
          else
            Some
              (Printf.sprintf "%s(pos=%b, %s) -> %s drops witness %s" label positive (pp_fval a)
                 (pp_fval rv) (pp_flt x))
  in
  go pts

let check_backward_bin_sound ~label ~prec ~concrete_fn left right result
    (res : (fval * fval) or_bottom) =
  let pts_l = sample_points prec left in
  let pts_r = sample_points prec right in
  let rec go_l = function
    | [] -> None
    | x :: tll ->
      let rec go_r = function
        | [] -> go_l tll
        | y :: tlr ->
          let z = concrete_fn x y in
          if not (mem_ref z result) then go_r tlr
          else
            match res with
            | Bottom ->
              Some
                (Printf.sprintf "%s[%s](l=%s, r=%s, res=%s) -> Bottom drops (%s, %s) -> %s" label
                   (pp_prec prec) (pp_fval left) (pp_fval right) (pp_fval result) (pp_flt x)
                   (pp_flt y) (pp_flt z))
            | Value (l', r') ->
              if mem_ref x l' && mem_ref y r' then go_r tlr
              else
                Some
                  (Printf.sprintf "%s[%s](l=%s, r=%s, res=%s) -> (%s, %s) drops (%s, %s) -> %s"
                     label (pp_prec prec) (pp_fval left) (pp_fval right) (pp_fval result)
                     (pp_fval l') (pp_fval r') (pp_flt x) (pp_flt y) (pp_flt z))
      in
      go_r pts_r
  in
  go_l pts_l

let check_backward_cast_sound ~src ~dst b (res : fval or_bottom) =
  (* Sample critical src-precision points including +-inf, NaN, FLT/DBL boundaries, and anchors *)
  let extra_src =
    if src = Double && dst = Single then
      [
        neg_infinity;
        neg_float (max_fin_of Double);
        -0x1p+128;
        -0x1.ffffffp+127;
        -0x1.fffffep+127;
        -0x1p-149;
        -0x1p-150;
        0x1p-150;
        0x1p-149;
        0x1.fffffep+127;
        0x1.ffffffp+127;
        0x1p+128;
        max_fin_of Double;
        infinity;
        Float.nan;
      ]
    else [ Float.nan ]
  in
  let pts = dedup_floats (anchor_floats src @ extra_src) in
  let rec go = function
    | [] -> None
    | x :: tl ->
      let y = round_to_prec dst x in
      if not (mem_ref y b) then go tl
      else
        match res with
        | Bottom ->
          Some
            (Printf.sprintf "backward_cast(%s->%s, %s) -> Bottom drops x=%s (cast=%s)" (pp_prec src)
               (pp_prec dst) (pp_fval b) (pp_flt x) (pp_flt y))
        | Value rv ->
          if mem_ref x rv then go tl
          else
            Some
              (Printf.sprintf "backward_cast(%s->%s, %s) -> %s drops x=%s (cast=%s)" (pp_prec src)
                 (pp_prec dst) (pp_fval b) (pp_fval rv) (pp_flt x) (pp_flt y))
  in
  go pts

let check_cast_f2i_sound ~prec ~signed ~sz a (res : (Z.t * Z.t) or_bottom) =
  let imin, imax = int_bounds signed sz in
  let pts = sample_points prec a in
  let rec go = function
    | [] -> None
    | x :: tl -> (
      match float_trunc_to_z x with
      | None -> go tl
      | Some z ->
        if Z.lt z imin || Z.gt z imax then go tl
        else
          match res with
          | Bottom ->
            Some
              (Printf.sprintf "cast_float_to_int[%s->%s%s](%s) -> Bottom drops x=%s (z=%s)"
                 (pp_prec prec)
                 (if signed then "i" else "u")
                 (Z.to_string sz) (pp_fval a) (pp_flt x) (Z.to_string z))
          | Value (lo, hi) ->
            if Z.leq lo z && Z.leq z hi then go tl
            else
              Some
                (Printf.sprintf "cast_float_to_int[%s->%s%s](%s) -> [%s..%s] drops x=%s (z=%s)"
                   (pp_prec prec)
                   (if signed then "i" else "u")
                   (Z.to_string sz) (pp_fval a) (Z.to_string lo) (Z.to_string hi) (pp_flt x)
                   (Z.to_string z)))
  in
  go pts

(* ---------- Configuration, boundary grids & seeded RNG ---------- *)

let env_or key default =
  match Sys.getenv_opt key with
  | Some v when String.trim v <> "" -> String.trim v
  | _ -> default

let seed = int_of_string (env_or "DIFF_SEED" "42")
let random_cases = max 10 (int_of_string (env_or "DIFF_RANDOM_CASES" "150"))
let out_path = Sys.getenv_opt "DIFF_OUT"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"

let rng = Random.State.make [| seed; 0x517cc1b7 |]
let rng_int n = Random.State.int rng n
let rng_bool () = Random.State.bool rng
let pick_arr arr = arr.(rng_int (Array.length arr))

let mk_fval prec ?(nan = false) lo hi : fval =
  let lo = round_to_prec prec lo in
  let hi = round_to_prec prec hi in
  let a, b = if flt_total_compare lo hi <= 0 then (lo, hi) else (hi, lo) in
  let fv = FItv (a, b, nan) in
  assert (check_wf prec fv);
  fv

let fval_grid (prec : fprec) : fval list =
  let min_sub = min_sub_of prec in
  let max_sub = max_sub_of prec in
  let min_norm = min_norm_of prec in
  let max_fin = max_fin_of prec in
  [
    FNaN;
    mk_fval prec neg_infinity neg_infinity;
    mk_fval prec ~nan:true neg_infinity neg_infinity;
    mk_fval prec infinity infinity;
    mk_fval prec (neg_float max_fin) (neg_float max_fin);
    mk_fval prec (-0.0) (-0.0);
    mk_fval prec 0.0 0.0;
    mk_fval prec (-0.0) 0.0;
    mk_fval prec ~nan:true (-0.0) 0.0;
    mk_fval prec (-1.0) (-1.0);
    mk_fval prec 1.0 1.0;
    mk_fval prec (neg_float min_sub) min_sub;
    mk_fval prec (neg_float max_sub) max_sub;
    mk_fval prec min_norm 2.5;
    mk_fval prec (-2.5) (-0.5);
    mk_fval prec 0.5 2.5;
    mk_fval prec (-1.5) 1.5;
    mk_fval prec ~nan:true (-1.5) 1.5;
    mk_fval prec (-129.5) 127.5;
    mk_fval prec 16777215.0 16777216.0;
    mk_fval prec 0.0 max_fin;
    mk_fval prec (neg_float max_fin) max_fin;
    mk_fval prec neg_infinity (-1.0);
    mk_fval prec 1.0 infinity;
    mk_fval prec neg_infinity infinity;
    mk_fval prec ~nan:true neg_infinity infinity;
  ]

let random_float_point (prec : fprec) : float =
  let anchors = Array.of_list (anchor_floats prec) in
  match rng_int 4 with
  | 0 -> pick_arr anchors
  | 1 ->
    let base = pick_arr anchors in
    let steps = rng_int 5 - 2 in
    let rec go k v =
      if k = 0 then v
      else if k > 0 then go (k - 1) (next_float prec v)
      else go (k + 1) (prev_float prec v)
    in
    go steps base
  | 2 -> (
    match prec with
    | Single ->
      let sign = if rng_bool () then Int32.min_int else 0l in
      let exp =
        match rng_int 5 with
        | 0 -> 0l
        | 1 -> 1l
        | 2 -> 254l
        | 3 -> Int32.of_int (120 + rng_int 20)
        | _ -> Int32.of_int (rng_int 255)
      in
      let mant = Int32.of_int (rng_int 0x800000) in
      Int32.float_of_bits (Int32.logor sign (Int32.logor (Int32.shift_left exp 23) mant))
    | Double ->
      let sign = if rng_bool () then Int64.min_int else 0L in
      let exp =
        match rng_int 5 with
        | 0 -> 0L
        | 1 -> 1L
        | 2 -> 2046L
        | 3 -> Int64.of_int (1015 + rng_int 25)
        | _ -> Int64.of_int (rng_int 2047)
      in
      let mant = Random.State.int64 rng (Int64.shift_left 1L 52) in
      Int64.float_of_bits (Int64.logor sign (Int64.logor (Int64.shift_left exp 52) mant)))
  | _ ->
    let num = float_of_int (rng_int 401 - 200) in
    let den = float_of_int (pick_arr [| 1; 2; 3; 4; 5; 7; 8; 10; 16 |]) in
    round_to_prec prec (num /. den)

let random_fval (prec : fprec) : fval =
  match rng_int 12 with
  | 0 -> FNaN
  | 1 | 2 ->
    let a = random_float_point prec in
    let b =
      match rng_int 3 with
      | 0 -> a
      | 1 -> next_float prec a
      | _ -> next_float prec (next_float prec a)
    in
    mk_fval prec ~nan:(rng_int 5 = 0) a b
  | _ ->
    let a = random_float_point prec in
    let b = random_float_point prec in
    mk_fval prec ~nan:(rng_int 4 = 0) a b

let all_relations = [ Lt; Le; Gt; Ge; Eq; Ne ]
let all_precs = [ Single; Double ]

(* ---------- Explicit 3 Known Frama-C 34.0~beta Float Bug Reproductions ---------- *)

type bug_repro_result = {
  bug_id : string;
  op : string;
  description : string;
  framac_out : string;
  framac_sound : bool;
  framac_detail : string;
  fval_core_out : string;
  fval_core_sound : bool;
}

let run_known_bugs () : bug_repro_result list =
  let check_bug ~bug_id ~op ~description ~eval_v ~eval_fc ~pp ~wf ~sound =
    let run_track fn =
      try
        let v = fn () in
        match wf v with
        | Some msg -> (pp v, false, "wf: " ^ msg)
        | None -> (
          match sound v with
          | Some msg -> (pp v, false, msg)
          | None -> (pp v, true, "ok"))
      with exn -> ("CRASH(" ^ clean_exn exn ^ ")", false, clean_exn exn)
    in
    let v_out, v_ok, _ = run_track eval_v in
    let fc_out, fc_ok, fc_det = run_track eval_fc in
    {
      bug_id;
      op;
      description;
      framac_out = fc_out;
      framac_sound = fc_ok;
      framac_detail = fc_det;
      fval_core_out = v_out;
      fval_core_sound = v_ok;
    }
  in
  let b1 =
    let b = mk_fval Single neg_infinity infinity in
    check_bug ~bug_id:"bug_fval_backward_cast" ~op:"backward_cast"
      ~description:
        "backward_cast Double->Single [-inf..+inf]: Frama-C applies next_float(-inf)/prev_float(+inf) and drops +-inf"
      ~eval_v:(fun () -> V.backward_cast Double Single b)
      ~eval_fc:(fun () -> FC.backward_cast Double Single b)
      ~pp:pp_fval_ob ~wf:(wf_ob_opt Double)
      ~sound:(check_backward_cast_sound ~src:Double ~dst:Single b)
  in
  let b2 =
    let left = mk_fval Double neg_infinity neg_infinity in
    let right = mk_fval Double 1.0 2.0 in
    let result = mk_fval Double (neg_float (max_fin_of Double)) 1.0 in
    check_bug ~bug_id:"bug_fval_backward_add" ~op:"backward_add"
      ~description:
        "backward_add Double l={-inf} r=[1..2] res=[-DBL_MAX..1]: Frama-C computes (-inf)-(-inf)=-nan and crashes with Kernel.fatal"
      ~eval_v:(fun () -> V.backward_add Double left right result)
      ~eval_fc:(fun () -> FC.backward_add Double left right result)
      ~pp:pp_fval_pair_ob ~wf:(wf_pair_ob_opt Double)
      ~sound:
        (check_backward_bin_sound ~label:"backward_add" ~prec:Double
           ~concrete_fn:(concrete_add Double) left right result)
  in
  let b3 =
    let left = mk_fval Double 1.0 2.0 in
    let right = mk_fval Double infinity infinity in
    let result = mk_fval Double (neg_float (max_fin_of Double)) 1.0 in
    check_bug ~bug_id:"bug_fval_backward_sub" ~op:"backward_sub"
      ~description:
        "backward_sub Double l=[1..2] r={+inf} res=[-DBL_MAX..1]: Frama-C negates right to {-inf} and crashes in backward_add with Kernel.fatal"
      ~eval_v:(fun () -> V.backward_sub Double left right result)
      ~eval_fc:(fun () -> FC.backward_sub Double left right result)
      ~pp:pp_fval_pair_ob ~wf:(wf_pair_ob_opt Double)
      ~sound:
        (check_backward_bin_sound ~label:"backward_sub" ~prec:Double
           ~concrete_fn:(concrete_sub Double) left right result)
  in
  [ b1; b2; b3 ]

(* ---------- Full sweep across all 45 FVAL_CORE operations ---------- *)

let run_all_ops () =
  (* 1. nan *)
  check_case ~op:"nan"
    ~eval_v:(fun () -> V.nan)
    ~eval_fc:(fun () -> FC.nan)
    ~check_wf_out:(wf_fval_opt Double)
    ~check_sound_out:(fun r ->
      if mem_ref Float.nan r && not (mem_ref 0.0 r) then None
      else Some ("nan unexpected value: " ^ pp_fval r))
    ~cmp_prec:compare_fval_prec;

  List.iter
    (fun prec ->
      let grid = fval_grid prec in
      let max_fin = max_fin_of prec in
      let unary_inputs = grid @ List.init (random_cases / 2) (fun _ -> random_fval prec) in

      (* 2. pos_infinity *)
      check_case ~op:"pos_infinity"
        ~eval_v:(fun () -> V.pos_infinity prec)
        ~eval_fc:(fun () -> FC.pos_infinity prec)
        ~check_wf_out:(wf_fval_opt prec)
        ~check_sound_out:(fun r ->
          if mem_ref infinity r && (not (mem_ref max_fin r)) && not (mem_ref Float.nan r) then None
          else Some ("pos_infinity unexpected: " ^ pp_fval r))
        ~cmp_prec:compare_fval_prec;

      (* 3. neg_infinity *)
      check_case ~op:"neg_infinity"
        ~eval_v:(fun () -> V.neg_infinity prec)
        ~eval_fc:(fun () -> FC.neg_infinity prec)
        ~check_wf_out:(wf_fval_opt prec)
        ~check_sound_out:(fun r ->
          if
            mem_ref neg_infinity r
            && (not (mem_ref (neg_float max_fin) r))
            && not (mem_ref Float.nan r)
          then None
          else Some ("neg_infinity unexpected: " ^ pp_fval r))
        ~cmp_prec:compare_fval_prec;

      (* 4. singleton *)
      List.iter
        (fun x ->
          check_case ~op:"singleton"
            ~eval_v:(fun () -> V.singleton prec x)
            ~eval_fc:(fun () -> FC.singleton prec x)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:(fun r ->
              if mem_ref x r then None
              else Some (Printf.sprintf "singleton(%s) -> %s misses x" (pp_flt x) (pp_fval r)))
            ~cmp_prec:compare_fval_prec)
        (Float.nan :: anchor_floats prec);

      (* 5. inject *)
      let inject_cases =
        [
          (false, -1.0, 1.0);
          (true, -1.0, 1.0);
          (false, -0.0, 0.0);
          (false, 0.0, -0.0);
          (false, 2.0, 1.0);
          (false, Float.nan, 1.0);
          (true, 1.0, Float.nan);
          (false, neg_infinity, infinity);
          (true, neg_float max_fin, max_fin);
        ]
      in
      List.iter
        (fun (nan_b, lo, hi) ->
          check_case ~op:"inject"
            ~eval_v:(fun () -> V.inject prec nan_b lo hi)
            ~eval_fc:(fun () -> FC.inject prec nan_b lo hi)
            ~check_wf_out:(wf_ob_opt prec)
            ~check_sound_out:(fun r ->
              let invalid = is_nan lo || is_nan hi || flt_total_compare lo hi > 0 in
              match invalid, r with
              | true, Bottom -> None
              | true, Value rv -> Some ("inject expected Bottom, got " ^ pp_fval rv)
              | false, Bottom -> Some "inject unexpectedly returned Bottom"
              | false, Value rv ->
                if mem_ref lo rv && mem_ref hi rv && (not nan_b || mem_ref Float.nan rv) then None
                else Some ("inject missing endpoints: " ^ pp_fval rv))
            ~cmp_prec:compare_ob_prec)
        inject_cases;

      (* 6. top *)
      check_case ~op:"top"
        ~eval_v:(fun () -> V.top prec)
        ~eval_fc:(fun () -> FC.top prec)
        ~check_wf_out:(wf_fval_opt prec)
        ~check_sound_out:(fun r ->
          if mem_ref Float.nan r && List.for_all (fun x -> mem_ref x r) (anchor_floats prec) then
            None
          else Some ("top misses anchor: " ^ pp_fval r))
        ~cmp_prec:compare_fval_prec;

      (* 7. top_finite *)
      check_case ~op:"top_finite"
        ~eval_v:(fun () -> V.top_finite prec)
        ~eval_fc:(fun () -> FC.top_finite prec)
        ~check_wf_out:(wf_fval_opt prec)
        ~check_sound_out:(fun r ->
          let fin_anchors = List.filter is_finite (anchor_floats prec) in
          if
            List.for_all (fun x -> mem_ref x r) fin_anchors
            && (not (mem_ref infinity r))
            && (not (mem_ref neg_infinity r))
            && not (mem_ref Float.nan r)
          then None
          else Some ("top_finite mismatch: " ^ pp_fval r))
        ~cmp_prec:compare_fval_prec;

      (* Unary predicates & arithmetic (ops 12..33 & 37..39) *)
      List.iter
        (fun a ->
          (* 12. is_finite *)
          check_case ~op:"is_finite"
            ~eval_v:(fun () -> V.is_finite a)
            ~eval_fc:(fun () -> FC.is_finite prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:(check_truth_pred ~label:"is_finite" ~prec ~concrete_pred:is_finite a)
            ~cmp_prec:compare_truth_prec;

          (* 13. is_infinite *)
          check_case ~op:"is_infinite"
            ~eval_v:(fun () -> V.is_infinite a)
            ~eval_fc:(fun () -> FC.is_infinite prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:(check_truth_pred ~label:"is_infinite" ~prec ~concrete_pred:is_inf a)
            ~cmp_prec:compare_truth_prec;

          (* 14. is_not_nan *)
          check_case ~op:"is_not_nan"
            ~eval_v:(fun () -> V.is_not_nan a)
            ~eval_fc:(fun () -> FC.is_not_nan prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_truth_pred ~label:"is_not_nan" ~prec ~concrete_pred:(fun x -> not (is_nan x)) a)
            ~cmp_prec:compare_truth_prec;

          (* 15. is_negative *)
          check_case ~op:"is_negative"
            ~eval_v:(fun () -> V.is_negative a)
            ~eval_fc:(fun () -> FC.is_negative prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:(check_is_negative_sound ~prec a)
            ~cmp_prec:compare_truth_prec;

          (* 16. contains_a_zero *)
          check_case ~op:"contains_a_zero"
            ~eval_v:(fun () -> V.contains_a_zero a)
            ~eval_fc:(fun () -> FC.contains_a_zero prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_a_zero" ~prec
                 ~concrete_pred:(fun x -> (not (is_nan x)) && x = 0.0) a)
            ~cmp_prec:compare_bool_prec;

          (* 17. contains_pos_zero *)
          check_case ~op:"contains_pos_zero"
            ~eval_v:(fun () -> V.contains_pos_zero a)
            ~eval_fc:(fun () -> FC.contains_pos_zero prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_pos_zero" ~prec
                 ~concrete_pred:(fun x -> (not (is_nan x)) && x = 0.0 && not (sign_bit x)) a)
            ~cmp_prec:compare_bool_prec;

          (* 18. contains_neg_zero *)
          check_case ~op:"contains_neg_zero"
            ~eval_v:(fun () -> V.contains_neg_zero a)
            ~eval_fc:(fun () -> FC.contains_neg_zero prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_neg_zero" ~prec
                 ~concrete_pred:(fun x -> (not (is_nan x)) && x = 0.0 && sign_bit x) a)
            ~cmp_prec:compare_bool_prec;

          (* 19. contains_non_zero *)
          check_case ~op:"contains_non_zero"
            ~eval_v:(fun () -> V.contains_non_zero a)
            ~eval_fc:(fun () -> FC.contains_non_zero prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_non_zero" ~prec
                 ~concrete_pred:(fun x -> is_nan x || x <> 0.0) a)
            ~cmp_prec:compare_bool_prec;

          (* 20. contains_pos_infinity *)
          check_case ~op:"contains_pos_infinity"
            ~eval_v:(fun () -> V.contains_pos_infinity a)
            ~eval_fc:(fun () -> FC.contains_pos_infinity prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_pos_infinity" ~prec
                 ~concrete_pred:(fun x -> x = infinity) a)
            ~cmp_prec:compare_bool_prec;

          (* 21. contains_neg_infinity *)
          check_case ~op:"contains_neg_infinity"
            ~eval_v:(fun () -> V.contains_neg_infinity a)
            ~eval_fc:(fun () -> FC.contains_neg_infinity prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_neg_infinity" ~prec
                 ~concrete_pred:(fun x -> x = neg_infinity) a)
            ~cmp_prec:compare_bool_prec;

          (* 22. contains_nan *)
          check_case ~op:"contains_nan"
            ~eval_v:(fun () -> V.contains_nan a)
            ~eval_fc:(fun () -> FC.contains_nan prec a)
            ~check_wf_out:wf_none
            ~check_sound_out:
              (check_contains_sound ~label:"contains_nan" ~prec ~concrete_pred:is_nan a)
            ~cmp_prec:compare_bool_prec;

          (* 23. neg *)
          check_case ~op:"neg"
            ~eval_v:(fun () -> V.neg a)
            ~eval_fc:(fun () -> FC.neg prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:(check_unary_over ~label:"neg" ~prec ~concrete_fn:neg_float a)
            ~cmp_prec:compare_fval_prec;

          (* 24. abs *)
          check_case ~op:"abs"
            ~eval_v:(fun () -> V.abs prec a)
            ~eval_fc:(fun () -> FC.abs prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:(check_unary_over ~label:"abs" ~prec ~concrete_fn:abs_float a)
            ~cmp_prec:compare_fval_prec;

          (* 29. sqrt *)
          check_case ~op:"sqrt"
            ~eval_v:(fun () -> V.sqrt prec a)
            ~eval_fc:(fun () -> FC.sqrt prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_unary_over ~label:"sqrt" ~prec ~concrete_fn:(concrete_sqrt prec) a)
            ~cmp_prec:compare_fval_prec;

          (* 30. floor *)
          check_case ~op:"floor"
            ~eval_v:(fun () -> V.floor prec a)
            ~eval_fc:(fun () -> FC.floor prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_unary_over ~label:"floor" ~prec ~concrete_fn:(concrete_floor prec) a)
            ~cmp_prec:compare_fval_prec;

          (* 31. ceil *)
          check_case ~op:"ceil"
            ~eval_v:(fun () -> V.ceil prec a)
            ~eval_fc:(fun () -> FC.ceil prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_unary_over ~label:"ceil" ~prec ~concrete_fn:(concrete_ceil prec) a)
            ~cmp_prec:compare_fval_prec;

          (* 32. trunc *)
          check_case ~op:"trunc"
            ~eval_v:(fun () -> V.trunc prec a)
            ~eval_fc:(fun () -> FC.trunc prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_unary_over ~label:"trunc" ~prec ~concrete_fn:(concrete_trunc prec) a)
            ~cmp_prec:compare_fval_prec;

          (* 33. round *)
          check_case ~op:"round"
            ~eval_v:(fun () -> V.round prec a)
            ~eval_fc:(fun () -> FC.round prec a)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_unary_over ~label:"round" ~prec ~concrete_fn:(concrete_round prec) a)
            ~cmp_prec:compare_fval_prec;

          (* 37, 38, 39. backward_is_finite / backward_is_infinite / backward_is_nan *)
          List.iter
            (fun positive ->
              check_case ~op:"backward_is_finite"
                ~eval_v:(fun () -> V.backward_is_finite prec positive a)
                ~eval_fc:(fun () -> FC.backward_is_finite prec positive a)
                ~check_wf_out:(wf_ob_opt prec)
                ~check_sound_out:
                  (check_backward_pred_sound ~label:"backward_is_finite" ~prec ~pred:is_finite
                     ~positive a)
                ~cmp_prec:compare_ob_prec;

              check_case ~op:"backward_is_infinite"
                ~eval_v:(fun () -> V.backward_is_infinite prec positive a)
                ~eval_fc:(fun () -> FC.backward_is_infinite prec positive a)
                ~check_wf_out:(wf_ob_opt prec)
                ~check_sound_out:
                  (check_backward_pred_sound ~label:"backward_is_infinite" ~prec ~pred:is_inf
                     ~positive a)
                ~cmp_prec:compare_ob_prec;

              check_case ~op:"backward_is_nan"
                ~eval_v:(fun () -> V.backward_is_nan positive a)
                ~eval_fc:(fun () -> FC.backward_is_nan prec positive a)
                ~check_wf_out:(wf_ob_opt prec)
                ~check_sound_out:
                  (check_backward_pred_sound ~label:"backward_is_nan" ~prec ~pred:is_nan ~positive a)
                ~cmp_prec:compare_ob_prec)
            [ true; false ])
        unary_inputs;

      (* Binary pairs: deterministic grid subset + seeded random pairs *)
      let binary_pairs =
        let acc = ref [] in
        List.iteri
          (fun i a ->
            List.iteri
              (fun j b ->
                if (i + j) mod 3 = 0 || (i < 5 && j < 5) then acc := (a, b) :: !acc)
              grid)
          grid;
        for _ = 1 to random_cases do
          acc := (random_fval prec, random_fval prec) :: !acc
        done;
        List.rev !acc
      in

      let widen_hints = [ -128.0; -10.0; -1.0; 0.0; 1.0; 10.0; 127.0; 255.0 ] in
      List.iter
        (fun (a, b) ->
          (* 8. is_included *)
          check_case ~op:"is_included"
            ~eval_v:(fun () -> V.is_included a b)
            ~eval_fc:(fun () -> FC.is_included prec a b)
            ~check_wf_out:wf_none
            ~check_sound_out:(fun inc ->
              if not inc then None
              else if List.for_all (fun x -> mem_ref x b) (sample_points prec a) then None
              else
                Some
                  (Printf.sprintf "is_included(%s, %s) = true contradicted" (pp_fval a) (pp_fval b)))
            ~cmp_prec:(fun x y -> if x = y then Equal else if x then LeftTighter else RightTighter);

          (* 9. join *)
          check_case ~op:"join"
            ~eval_v:(fun () -> V.join a b)
            ~eval_fc:(fun () -> FC.join prec a b)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:(fun r ->
              if
                List.for_all (fun x -> mem_ref x r) (sample_points prec a)
                && List.for_all (fun y -> mem_ref y r) (sample_points prec b)
              then None
              else Some (Printf.sprintf "join(%s, %s) -> %s misses point" (pp_fval a) (pp_fval b) (pp_fval r)))
            ~cmp_prec:compare_fval_prec;

          (* 10. narrow *)
          check_case ~op:"narrow"
            ~eval_v:(fun () -> V.narrow a b)
            ~eval_fc:(fun () -> FC.narrow prec a b)
            ~check_wf_out:(wf_ob_opt prec)
            ~check_sound_out:(fun r ->
              let common =
                List.filter
                  (fun x -> mem_ref x a && mem_ref x b)
                  (dedup_floats (sample_points prec a @ sample_points prec b))
              in
              match r with
              | Bottom -> (
                match common with
                | [] -> None
                | x :: _ ->
                  Some
                    (Printf.sprintf "narrow(%s, %s) -> Bottom drops %s" (pp_fval a) (pp_fval b)
                       (pp_flt x)))
              | Value rv ->
                if List.for_all (fun x -> mem_ref x rv) common then None
                else
                  Some
                    (Printf.sprintf "narrow(%s, %s) -> %s drops common point" (pp_fval a)
                       (pp_fval b) (pp_fval rv)))
            ~cmp_prec:compare_ob_prec;

          (* 11. widen (precondition a <= b_joined) *)
          let b_joined = join_ref a b in
          check_case ~op:"widen"
            ~eval_v:(fun () -> V.widen prec widen_hints a b_joined)
            ~eval_fc:(fun () -> FC.widen prec widen_hints a b_joined)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:(fun r ->
              if
                List.for_all (fun x -> mem_ref x r) (sample_points prec a)
                && List.for_all (fun y -> mem_ref y r) (sample_points prec b_joined)
              then None
              else
                Some
                  (Printf.sprintf "widen(%s, %s) -> %s misses point" (pp_fval a) (pp_fval b_joined)
                     (pp_fval r)))
            ~cmp_prec:compare_fval_prec;

          (* 25. add *)
          check_case ~op:"add"
            ~eval_v:(fun () -> V.add prec a b)
            ~eval_fc:(fun () -> FC.add prec a b)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_binary_over ~label:"add" ~prec ~concrete_fn:(concrete_add prec) a b)
            ~cmp_prec:compare_fval_prec;

          (* 26. sub *)
          check_case ~op:"sub"
            ~eval_v:(fun () -> V.sub prec a b)
            ~eval_fc:(fun () -> FC.sub prec a b)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_binary_over ~label:"sub" ~prec ~concrete_fn:(concrete_sub prec) a b)
            ~cmp_prec:compare_fval_prec;

          (* 27. mul *)
          check_case ~op:"mul"
            ~eval_v:(fun () -> V.mul prec a b)
            ~eval_fc:(fun () -> FC.mul prec a b)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_binary_over ~label:"mul" ~prec ~concrete_fn:(concrete_mul prec) a b)
            ~cmp_prec:compare_fval_prec;

          (* 28. div *)
          check_case ~op:"div"
            ~eval_v:(fun () -> V.div prec a b)
            ~eval_fc:(fun () -> FC.div prec a b)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:
              (check_binary_over ~label:"div" ~prec ~concrete_fn:(concrete_div prec) a b)
            ~cmp_prec:compare_fval_prec)
        binary_pairs;

      (* 34, 35, 36. forward_comp, backward_comp_left_true, backward_comp_left_false *)
      let comp_pairs =
        let acc = ref [] in
        List.iteri
          (fun i a ->
            List.iteri
              (fun j b -> if (i + j) mod 5 = 0 then acc := (a, b) :: !acc)
              grid)
          grid;
        for _ = 1 to random_cases / 2 do
          acc := (random_fval prec, random_fval prec) :: !acc
        done;
        List.rev !acc
      in
      List.iter
        (fun (a, b) ->
          List.iter
            (fun rel ->
              check_case ~op:"forward_comp"
                ~eval_v:(fun () -> V.forward_comp rel a b)
                ~eval_fc:(fun () -> FC.forward_comp rel prec a b)
                ~check_wf_out:wf_none
                ~check_sound_out:(check_forward_comp_sound ~prec rel a b)
                ~cmp_prec:compare_truth_prec;

              check_case ~op:"backward_comp_left_true"
                ~eval_v:(fun () -> V.backward_comp_left_true rel prec a b)
                ~eval_fc:(fun () -> FC.backward_comp_left_true rel prec a b)
                ~check_wf_out:(wf_ob_opt prec)
                ~check_sound_out:(check_backward_comp_left_sound ~want:true ~prec rel a b)
                ~cmp_prec:compare_ob_prec;

              check_case ~op:"backward_comp_left_false"
                ~eval_v:(fun () -> V.backward_comp_left_false rel prec a b)
                ~eval_fc:(fun () -> FC.backward_comp_left_false rel prec a b)
                ~check_wf_out:(wf_ob_opt prec)
                ~check_sound_out:(check_backward_comp_left_sound ~want:false ~prec rel a b)
                ~cmp_prec:compare_ob_prec)
            all_relations)
        comp_pairs;

      (* 40, 41. backward_add & backward_sub *)
      let bwd_triples =
        let acc = ref [] in
        let small = List.filteri (fun i _ -> i < 8) grid in
        List.iteri
          (fun i l ->
            List.iteri
              (fun j r ->
                List.iteri
                  (fun k res -> if (i + j + k) mod 4 = 0 then acc := (l, r, res) :: !acc)
                  small)
              small)
          small;
        (* Regression triples hitting Frama-C's (-inf)-(-inf)=-nan crash *)
        acc :=
          ( mk_fval prec neg_infinity neg_infinity,
            mk_fval prec 1.0 2.0,
            mk_fval prec (neg_float max_fin) 1.0 )
          :: ( mk_fval prec 1.0 2.0,
               mk_fval prec infinity infinity,
               mk_fval prec (neg_float max_fin) 1.0 )
          :: !acc;
        for _ = 1 to random_cases / 2 do
          acc := (random_fval prec, random_fval prec, random_fval prec) :: !acc
        done;
        List.rev !acc
      in
      List.iter
        (fun (l, r, res) ->
          check_case ~op:"backward_add"
            ~eval_v:(fun () -> V.backward_add prec l r res)
            ~eval_fc:(fun () -> FC.backward_add prec l r res)
            ~check_wf_out:(wf_pair_ob_opt prec)
            ~check_sound_out:
              (check_backward_bin_sound ~label:"backward_add" ~prec
                 ~concrete_fn:(concrete_add prec) l r res)
            ~cmp_prec:compare_pair_ob_prec;

          check_case ~op:"backward_sub"
            ~eval_v:(fun () -> V.backward_sub prec l r res)
            ~eval_fc:(fun () -> FC.backward_sub prec l r res)
            ~check_wf_out:(wf_pair_ob_opt prec)
            ~check_sound_out:
              (check_backward_bin_sound ~label:"backward_sub" ~prec
                 ~concrete_fn:(concrete_sub prec) l r res)
            ~cmp_prec:compare_pair_ob_prec)
        bwd_triples;

      (* 44. cast_int_to_float *)
      let z_ranges =
        [
          (None, None);
          (Some Z.zero, None);
          (None, Some Z.zero);
          (Some Z.zero, Some Z.zero);
          (Some (Z.of_int (-128)), Some (Z.of_int 127));
          (Some (Z.of_int 16777215), Some (Z.of_int 16777217));
          (Some (Z.of_string "-16777217"), Some (Z.of_string "-16777215"));
          (Some (Z.of_string "9007199254740991"), Some (Z.of_string "9007199254740993"));
          (Some (Z.of_string "-9223372036854775808"), Some (Z.of_string "9223372036854775807"));
          (Some Z.zero, Some (Z.of_string "18446744073709551615"));
          (Some (Z.shift_left Z.one 127), Some (Z.shift_left Z.one 129));
          (Some (Z.neg (Z.shift_left Z.one 129)), Some (Z.neg (Z.shift_left Z.one 127)));
        ]
      in
      let z_anchors =
        List.map Z.of_string
          [
            "-9223372036854775808";
            "-9007199254740993";
            "-16777217";
            "-16777216";
            "-128";
            "-1";
            "0";
            "1";
            "127";
            "16777215";
            "16777216";
            "16777217";
            "9007199254740991";
            "9007199254740992";
            "9007199254740993";
            "9223372036854775807";
            "18446744073709551615";
          ]
      in
      List.iter
        (fun (lo, hi) ->
          check_case ~op:"cast_int_to_float"
            ~eval_v:(fun () -> V.cast_int_to_float prec lo hi)
            ~eval_fc:(fun () -> FC.cast_int_to_float prec lo hi)
            ~check_wf_out:(wf_fval_opt prec)
            ~check_sound_out:(fun r ->
              let samples =
                let base =
                  (match lo with Some a -> [ a; Z.succ a ] | None -> [])
                  @ (match hi with Some b -> [ b; Z.pred b ] | None -> [])
                  @ z_anchors
                in
                List.filter
                  (fun z ->
                    (match lo with None -> true | Some a -> Z.leq a z)
                    && match hi with None -> true | Some b -> Z.leq z b)
                  base
              in
              let rec go = function
                | [] -> None
                | z :: tl ->
                  let f = z_to_float_rn prec z in
                  if mem_ref f r then go tl
                  else
                    Some
                      (Printf.sprintf "cast_int_to_float[%s] -> %s misses z=%s (f=%s)"
                         (pp_prec prec) (pp_fval r) (Z.to_string z) (pp_flt f))
              in
              go samples)
            ~cmp_prec:compare_fval_prec)
        z_ranges;

      (* 45. cast_float_to_int *)
      let int_specs =
        [
          (true, Z.of_int 8);
          (false, Z.of_int 8);
          (true, Z.of_int 16);
          (false, Z.of_int 16);
          (true, Z.of_int 32);
          (false, Z.of_int 32);
          (true, Z.of_int 64);
        ]
      in
      List.iter
        (fun a ->
          List.iter
            (fun (signed, sz) ->
              check_case ~op:"cast_float_to_int"
                ~eval_v:(fun () -> V.cast_float_to_int prec signed sz a)
                ~eval_fc:(fun () -> FC.cast_float_to_int prec signed sz a)
                ~check_wf_out:wf_zpair_ob_opt
                ~check_sound_out:(check_cast_f2i_sound ~prec ~signed ~sz a)
                ~cmp_prec:compare_zpair_ob_prec)
            int_specs)
        grid)
    all_precs;

  (* 42, 43. forward_cast & backward_cast across all (src, dst) pairs *)
  List.iter
    (fun (src, dst) ->
      List.iter
        (fun a ->
          check_case ~op:"forward_cast"
            ~eval_v:(fun () -> V.forward_cast src dst a)
            ~eval_fc:(fun () -> FC.forward_cast src dst a)
            ~check_wf_out:(wf_fval_opt dst)
            ~check_sound_out:
              (check_unary_over ~label:"forward_cast" ~prec:src
                 ~concrete_fn:(round_to_prec dst) a)
            ~cmp_prec:compare_fval_prec)
        (fval_grid src @ List.init (random_cases / 4) (fun _ -> random_fval src));

      List.iter
        (fun b ->
          check_case ~op:"backward_cast"
            ~eval_v:(fun () -> V.backward_cast src dst b)
            ~eval_fc:(fun () -> FC.backward_cast src dst b)
            ~check_wf_out:(wf_ob_opt src)
            ~check_sound_out:(check_backward_cast_sound ~src ~dst b)
            ~cmp_prec:compare_ob_prec)
        (fval_grid dst @ List.init (random_cases / 4) (fun _ -> random_fval dst)))
    [ (Single, Double); (Double, Single); (Single, Single); (Double, Double) ]

(* ---------- Real C99 IEEE-754 gcc/clang ground-truth oracle checker ---------- *)

type c99_oracle_stats = {
  enabled : bool;
  mutable records : int;
  mutable checks : int;
  mutable fval_core_failures : int;
  mutable elapsed_seconds : float;
  mutable failure_samples : failure_sample list;
}

let parse_c99_prec = function
  | "f32" -> Single
  | "f64" -> Double
  | s -> failwith ("Unknown C99 float precision tag: " ^ s)

let parse_c99_int_type = function
  | "i8" -> (true, Z.of_int 8)
  | "u8" -> (false, Z.of_int 8)
  | "i16" -> (true, Z.of_int 16)
  | "u16" -> (false, Z.of_int 16)
  | "i32" -> (true, Z.of_int 32)
  | "u32" -> (false, Z.of_int 32)
  | "i64" -> (true, Z.of_int 64)
  | "u64" -> (false, Z.of_int 64)
  | s -> failwith ("Unknown C99 int type tag: " ^ s)

let parse_c99_rel = function
  | "lt" -> Lt
  | "le" -> Le
  | "gt" -> Gt
  | "ge" -> Ge
  | "eq" -> Eq
  | "ne" -> Ne
  | s -> failwith ("Unknown C99 rel tag: " ^ s)

let parse_c99_float (prec : fprec) (tok : string) : float =
  if tok = "NAN" then Float.nan
  else
    match prec with
    | Single -> Int32.float_of_bits (Int32.of_string tok)
    | Double -> Int64.float_of_bits (Int64.of_string tok)

let singleton_of_float (x : float) : fval =
  if is_nan x then FNaN else FItv (x, x, false)

(* Deterministic enclosing interval around x cycling across 4 shapes:
   0: bounded ULP neighborhood [prev(x)..next(x)]
   1: zero-straddling [min(x,-0.5)..max(x,+0.5)]
   2: infinite-bounded [-inf..x] or [x..+inf]
   3: NaN-flagged [prev(x)..next(x)] + NaN *)
let enclose_float (idx : int) (prec : fprec) (x : float) : fval =
  if is_nan x then
    match idx mod 4 with
    | 0 -> FNaN
    | 1 -> mk_fval prec ~nan:true (-0.5) 0.5
    | 2 -> mk_fval prec ~nan:true neg_infinity infinity
    | _ -> mk_fval prec ~nan:true (-1.0) 1.0
  else
    match idx mod 4 with
    | 0 -> FItv (prev_float prec x, next_float prec x, false)
    | 1 -> FItv (flt_min x (-0.5), flt_max x 0.5, false)
    | 2 ->
      if (idx / 4) mod 2 = 0 then FItv (neg_infinity, x, false) else FItv (x, infinity, false)
    | _ -> FItv (prev_float prec x, next_float prec x, true)

let enclose_z_bounds (idx : int) (z : Z.t) : Z.t option * Z.t option =
  match idx mod 3 with
  | 0 -> (Some (Z.sub z (Z.of_int 3)), Some (Z.add z (Z.of_int 5)))
  | 1 -> (Some (Z.sub z (Z.of_int 2)), None)
  | _ -> (None, Some (Z.add z (Z.of_int 2)))

let run_c99_oracle () : c99_oracle_stats =
  let st =
    {
      enabled = false;
      records = 0;
      checks = 0;
      fval_core_failures = 0;
      elapsed_seconds = 0.0;
      failure_samples = [];
    }
  in
  match c99_oracle_path with
  | None -> st
  | Some p when String.trim p = "" -> st
  | Some p ->
    let t0 = Unix.gettimeofday () in
    let st = { st with enabled = true } in
    let add_fail ~op ~detail =
      st.fval_core_failures <- st.fval_core_failures + 1;
      if List.length st.failure_samples < 30 then
        st.failure_samples <-
          { track = "fval_core"; op = "c99_" ^ op; kind = "c99_oracle"; detail }
          :: st.failure_samples
    in
    let check_fval ~prec ~op ~expected (out : fval) =
      st.checks <- st.checks + 1;
      if not (check_wf prec out) then add_fail ~op ~detail:("ill-formed: " ^ pp_fval out)
      else if not (mem_ref expected out) then
        add_fail ~op
          ~detail:(Printf.sprintf "expected %s not in %s" (pp_flt expected) (pp_fval out))
    in
    let check_fval_ob ~prec ~op ~expected = function
      | Bottom ->
        st.checks <- st.checks + 1;
        add_fail ~op ~detail:(Printf.sprintf "Bottom drops expected %s" (pp_flt expected))
      | Value rv -> check_fval ~prec ~op ~expected rv
    in
    let check_fval_pair_ob ~prec ~op ~exp_l ~exp_r = function
      | Bottom ->
        st.checks <- st.checks + 1;
        add_fail ~op
          ~detail:(Printf.sprintf "Bottom drops (%s, %s)" (pp_flt exp_l) (pp_flt exp_r))
      | Value (l', r') ->
        st.checks <- st.checks + 1;
        if (not (check_wf prec l')) || not (check_wf prec r') then
          add_fail ~op ~detail:(Printf.sprintf "ill-formed pair (%s, %s)" (pp_fval l') (pp_fval r'))
        else if (not (mem_ref exp_l l')) || not (mem_ref exp_r r') then
          add_fail ~op
            ~detail:
              (Printf.sprintf "pair (%s, %s) drops (%s, %s)" (pp_fval l') (pp_fval r')
                 (pp_flt exp_l) (pp_flt exp_r))
    in
    let check_truth_singleton ~op ~expected_bool (tr : truth) =
      st.checks <- st.checks + 1;
      let want = if expected_bool then True else False in
      if tr <> want then
        add_fail ~op ~detail:(Printf.sprintf "expected %s got %s" (pp_truth want) (pp_truth tr))
    in
    let check_truth_interval ~op ~expected_bool (tr : truth) =
      st.checks <- st.checks + 1;
      let bad = if expected_bool then False else True in
      if tr = bad then
        add_fail ~op
          ~detail:(Printf.sprintf "contradicted truth=%s (expected %b)" (pp_truth tr) expected_bool)
    in
    let check_zpair_ob ~op ~expected = function
      | Bottom ->
        st.checks <- st.checks + 1;
        add_fail ~op ~detail:(Printf.sprintf "Bottom drops expected %s" (Z.to_string expected))
      | Value (lo, hi) ->
        st.checks <- st.checks + 1;
        if Z.gt lo hi || Z.lt expected lo || Z.gt expected hi then
          add_fail ~op
            ~detail:
              (Printf.sprintf "expected %s not in [%s..%s]" (Z.to_string expected) (Z.to_string lo)
                 (Z.to_string hi))
    in
    let ch = open_in (String.trim p) in
    let idx = ref 0 in
    (try
       while true do
         let line = input_line ch in
         if String.trim line <> "" then (
           st.records <- st.records + 1;
           let i = !idx in
           incr idx;
           let parts = String.split_on_char ' ' line in
           match parts with
           | [ "UN"; p_s; op; x_s; r_s ] ->
             let prec = parse_c99_prec p_s in
             let x = parse_c99_float prec x_s and r = parse_c99_float prec r_s in
             let sx = singleton_of_float x and ix = enclose_float i prec x in
             let fn =
               match op with
               | "neg" -> V.neg
               | "abs" -> V.abs prec
               | "sqrt" -> V.sqrt prec
               | "floor" -> V.floor prec
               | "ceil" -> V.ceil prec
               | "trunc" -> V.trunc prec
               | "round" -> V.round prec
               | other -> failwith ("Unknown C99 unary op: " ^ other)
             in
             check_fval ~prec ~op ~expected:r (fn sx);
             check_fval ~prec ~op:(op ^ "_enc") ~expected:r (fn ix)
           | [ "PRED"; p_s; op; x_s; b_s ] ->
             let prec = parse_c99_prec p_s in
             let x = parse_c99_float prec x_s in
             let expected_bool = b_s = "1" in
             let sx = singleton_of_float x and ix = enclose_float i prec x in
             (match op with
             | "isfinite" ->
               check_truth_singleton ~op ~expected_bool (V.is_finite sx);
               check_truth_interval ~op:(op ^ "_enc") ~expected_bool (V.is_finite ix);
               check_fval_ob ~prec ~op:"bwd_isfinite" ~expected:x
                 (V.backward_is_finite prec expected_bool sx);
               check_fval_ob ~prec ~op:"bwd_isfinite_enc" ~expected:x
                 (V.backward_is_finite prec expected_bool ix)
             | "isinf" ->
               check_truth_singleton ~op ~expected_bool (V.is_infinite sx);
               check_truth_interval ~op:(op ^ "_enc") ~expected_bool (V.is_infinite ix);
               check_fval_ob ~prec ~op:"bwd_isinf" ~expected:x
                 (V.backward_is_infinite prec expected_bool sx);
               check_fval_ob ~prec ~op:"bwd_isinf_enc" ~expected:x
                 (V.backward_is_infinite prec expected_bool ix)
             | "isnan" ->
               let not_nan = not expected_bool in
               check_truth_singleton ~op:"is_not_nan" ~expected_bool:not_nan (V.is_not_nan sx);
               check_truth_interval ~op:"is_not_nan_enc" ~expected_bool:not_nan (V.is_not_nan ix);
               check_fval_ob ~prec ~op:"bwd_isnan" ~expected:x
                 (V.backward_is_nan expected_bool sx);
               check_fval_ob ~prec ~op:"bwd_isnan_enc" ~expected:x
                 (V.backward_is_nan expected_bool ix)
             | "signbit" ->
               check_truth_singleton ~op:"is_negative" ~expected_bool (V.is_negative sx);
               check_truth_interval ~op:"is_negative_enc" ~expected_bool (V.is_negative ix)
             | other -> failwith ("Unknown C99 pred op: " ^ other))
           | [ "BIN"; p_s; op; x_s; y_s; r_s ] ->
             let prec = parse_c99_prec p_s in
             let x = parse_c99_float prec x_s
             and y = parse_c99_float prec y_s
             and r = parse_c99_float prec r_s in
             let sx = singleton_of_float x
             and sy = singleton_of_float y
             and sr = singleton_of_float r in
             let ix = enclose_float i prec x
             and iy = enclose_float (i + 1) prec y
             and ir = enclose_float (i + 2) prec r in
             let fn =
               match op with
               | "add" -> V.add prec
               | "sub" -> V.sub prec
               | "mul" -> V.mul prec
               | "div" -> V.div prec
               | other -> failwith ("Unknown C99 bin op: " ^ other)
             in
             check_fval ~prec ~op ~expected:r (fn sx sy);
             check_fval ~prec ~op:(op ^ "_enc") ~expected:r (fn ix iy);
             (match op with
             | "add" ->
               check_fval_pair_ob ~prec ~op:"bwd_add" ~exp_l:x ~exp_r:y
                 (V.backward_add prec sx sy sr);
               check_fval_pair_ob ~prec ~op:"bwd_add_enc" ~exp_l:x ~exp_r:y
                 (V.backward_add prec ix iy ir)
             | "sub" ->
               check_fval_pair_ob ~prec ~op:"bwd_sub" ~exp_l:x ~exp_r:y
                 (V.backward_sub prec sx sy sr);
               check_fval_pair_ob ~prec ~op:"bwd_sub_enc" ~exp_l:x ~exp_r:y
                 (V.backward_sub prec ix iy ir)
             | _ -> ())
           | [ "CMP"; p_s; rel_s; x_s; y_s; b_s ] ->
             let prec = parse_c99_prec p_s in
             let rel = parse_c99_rel rel_s in
             let x = parse_c99_float prec x_s and y = parse_c99_float prec y_s in
             let expected_bool = b_s = "1" in
             let sx = singleton_of_float x and sy = singleton_of_float y in
             let ix = enclose_float i prec x and iy = enclose_float (i + 1) prec y in
             check_truth_singleton ~op:("cmp_" ^ rel_s) ~expected_bool (V.forward_comp rel sx sy);
             check_truth_interval ~op:("cmp_enc_" ^ rel_s) ~expected_bool
               (V.forward_comp rel ix iy);
             if expected_bool then (
               check_fval_ob ~prec ~op:("bwd_cmp_true_" ^ rel_s) ~expected:x
                 (V.backward_comp_left_true rel prec sx sy);
               check_fval_ob ~prec ~op:("bwd_cmp_true_enc_" ^ rel_s) ~expected:x
                 (V.backward_comp_left_true rel prec ix iy))
             else (
               check_fval_ob ~prec ~op:("bwd_cmp_false_" ^ rel_s) ~expected:x
                 (V.backward_comp_left_false rel prec sx sy);
               check_fval_ob ~prec ~op:("bwd_cmp_false_enc_" ^ rel_s) ~expected:x
                 (V.backward_comp_left_false rel prec ix iy))
           | [ "FCAST"; src_s; dst_s; x_s; r_s ] ->
             let src = parse_c99_prec src_s and dst = parse_c99_prec dst_s in
             let x = parse_c99_float src x_s and r = parse_c99_float dst r_s in
             let sx = singleton_of_float x and sr = singleton_of_float r in
             let ix = enclose_float i src x and ir = enclose_float (i + 1) dst r in
             check_fval ~prec:dst ~op:"fcast" ~expected:r (V.forward_cast src dst sx);
             check_fval ~prec:dst ~op:"fcast_enc" ~expected:r (V.forward_cast src dst ix);
             check_fval_ob ~prec:src ~op:"bwd_fcast" ~expected:x (V.backward_cast src dst sr);
             check_fval_ob ~prec:src ~op:"bwd_fcast_enc" ~expected:x (V.backward_cast src dst ir)
           | [ "I2F"; _ity; dst_s; z_s; r_s ] ->
             let dst = parse_c99_prec dst_s in
             let z = Z.of_string z_s and r = parse_c99_float dst r_s in
             let lo, hi = enclose_z_bounds i z in
             check_fval ~prec:dst ~op:"i2f" ~expected:r (V.cast_int_to_float dst (Some z) (Some z));
             check_fval ~prec:dst ~op:"i2f_enc" ~expected:r (V.cast_int_to_float dst lo hi)
           | [ "F2I"; src_s; ity; x_s; z_s ] ->
             let src = parse_c99_prec src_s in
             let signed, sz = parse_c99_int_type ity in
             let x = parse_c99_float src x_s and z = Z.of_string z_s in
             let sx = singleton_of_float x and ix = enclose_float i src x in
             check_zpair_ob ~op:"f2i" ~expected:z (V.cast_float_to_int src signed sz sx);
             check_zpair_ob ~op:"f2i_enc" ~expected:z (V.cast_float_to_int src signed sz ix)
           | _ -> failwith ("Malformed C99 float oracle line: " ^ line))
       done
     with End_of_file -> ());
    close_in ch;
    st.elapsed_seconds <- Unix.gettimeofday () -. t0;
    st

(* ---------- JSON serialization & main entrypoint ---------- *)

let json_of_track_stats (s : track_stats) =
  J.obj
    [
      ("total", J.int s.total);
      ("wf_failures", J.int s.wf_failures);
      ("soundness_failures", J.int s.soundness_failures);
      ("crashes", J.int s.crashes);
    ]

let json_of_pair_prec ~left_key ~right_key (p : pair_prec) =
  J.obj
    [
      ("equal", J.int p.equal);
      (left_key ^ "_tighter", J.int p.left_tighter);
      (right_key ^ "_tighter", J.int p.right_tighter);
      ("incomparable", J.int p.incomparable);
      ("skipped_unsound", J.int p.skipped_unsound);
    ]

let json_of_op_stats (os : op_stats) =
  J.obj
    [
      ("op", J.str os.op_name);
      ("cases", J.int os.cases);
      ("fval_core", json_of_track_stats os.v_stats);
      ("framac", json_of_track_stats os.fc_stats);
      ("fval_core_vs_framac", json_of_pair_prec ~left_key:"fval_core" ~right_key:"framac" os.v_vs_fc);
    ]

let json_of_bug (b : bug_repro_result) =
  J.obj
    [
      ("bug_id", J.str b.bug_id);
      ("op", J.str b.op);
      ("description", J.str b.description);
      ("framac_out", J.str b.framac_out);
      ("framac_sound", J.bool b.framac_sound);
      ("framac_detail", J.str b.framac_detail);
      ("fval_core_out", J.str b.fval_core_out);
      ("fval_core_sound", J.bool b.fval_core_sound);
      ("reproduced_and_fixed", J.bool ((not b.framac_sound) && b.fval_core_sound));
    ]

let json_of_failure (f : failure_sample) =
  J.obj
    [
      ("track", J.str f.track);
      ("op", J.str f.op);
      ("kind", J.str f.kind);
      ("detail", J.str f.detail);
    ]

let json_of_c99_oracle (st : c99_oracle_stats) =
  J.obj
    [
      ("enabled", J.bool st.enabled);
      ("records", J.int st.records);
      ("checks", J.int st.checks);
      ("fval_core_failures", J.int st.fval_core_failures);
      ("elapsed_seconds", J.float st.elapsed_seconds);
      ("failure_samples", J.list (List.map json_of_failure (List.rev st.failure_samples)));
    ]

let sum_track f =
  let acc = mk_track_stats () in
  Hashtbl.iter
    (fun _ os ->
      let s = f os in
      acc.total <- acc.total + s.total;
      acc.wf_failures <- acc.wf_failures + s.wf_failures;
      acc.soundness_failures <- acc.soundness_failures + s.soundness_failures;
      acc.crashes <- acc.crashes + s.crashes)
    op_table;
  acc

let sum_prec f =
  let acc = mk_pair_prec () in
  Hashtbl.iter
    (fun _ os ->
      let p = f os in
      acc.equal <- acc.equal + p.equal;
      acc.left_tighter <- acc.left_tighter + p.left_tighter;
      acc.right_tighter <- acc.right_tighter + p.right_tighter;
      acc.incomparable <- acc.incomparable + p.incomparable;
      acc.skipped_unsound <- acc.skipped_unsound + p.skipped_unsound)
    op_table;
  acc

(* ---------- Conversion round trips ----------
   float_interval.ml (Fc_verified) converts between Frama-C's FRange.t and the core's
   fval by copying constructors: FRange.Itv (b, e, n) <-> FItv (b, e, n) and
   FRange.NaN <-> FNaN. FRange is not exported, so the round trip is checked through
   Fval.inject / Fval.min_and_max, which build and read the same constructors: a core
   value survives core -> Frama-C -> core unchanged (bitwise on its bounds, so -0.0
   and 0.0 stay distinct), and a Frama-C value, including the results of Frama-C's
   own join, neg and add, survives Frama-C -> core -> Frama-C (Fval.equal) as a
   well-formed core value. *)

type round_trips = { mutable rt_cases : int; mutable rt_failures : int; mutable rt_samples : string list }

let run_conversion_round_trips () =
  let st = { rt_cases = 0; rt_failures = 0; rt_samples = [] } in
  let fail detail =
    st.rt_failures <- st.rt_failures + 1;
    if List.length st.rt_samples < 20 then st.rt_samples <- detail :: st.rt_samples
  in
  let core_to_fc_to_core prec v =
    st.rt_cases <- st.rt_cases + 1;
    match FC.of_fc_fval (FC.to_fc_fval prec v) with
    | back when fval_equal back v -> ()
    | back -> fail (Printf.sprintf "core->fc->core %s -> %s" (pp_fval v) (pp_fval back))
    | exception e -> fail (Printf.sprintf "core->fc->core %s raised %s" (pp_fval v) (Printexc.to_string e))
  in
  let fc_to_core_to_fc prec (x : FC.Fval.t) =
    st.rt_cases <- st.rt_cases + 1;
    match FC.of_fc_fval x with
    | exception e -> fail ("fc->core raised " ^ Printexc.to_string e)
    | v ->
      if not (check_wf prec v) then fail ("fc->core not well formed: " ^ pp_fval v)
      else (
        match FC.to_fc_fval prec v with
        | y when FC.Fval.equal x y -> ()
        | _ -> fail ("fc->core->fc changed " ^ pp_fval v)
        | exception e -> fail (Printf.sprintf "fc->core->fc %s raised %s" (pp_fval v) (Printexc.to_string e)))
  in
  List.iter
    (fun prec ->
      let inputs =
        List.filter (check_wf prec) (fval_grid prec @ List.init random_cases (fun _ -> random_fval prec))
      in
      List.iter (core_to_fc_to_core prec) inputs;
      let fc = List.map (FC.to_fc_fval prec) inputs in
      List.iter (fc_to_core_to_fc prec) fc;
      let rec pairs = function
        | a :: (b :: _ as rest) ->
          let p = FC.to_fc_prec prec in
          List.iter
            (fun mk ->
              match mk () with
              | x -> fc_to_core_to_fc prec x
              | exception e -> fail ("Frama-C operation raised " ^ Printexc.to_string e))
            [
              (fun () -> FC.Fval.join a b);
              (fun () -> FC.Fval.neg a);
              (fun () -> FC.Fval.add p a b);
            ];
          pairs rest
        | _ -> ()
      in
      pairs fc)
    [ Single; Double ];
  st

let () =
  let t0 = Unix.gettimeofday () in
  let bugs = run_known_bugs () in
  run_all_ops ();
  let c99 = run_c99_oracle () in
  let rt = run_conversion_round_trips () in
  let elapsed = Unix.gettimeofday () -. t0 in
  let tot_v = sum_track (fun os -> os.v_stats) in
  let tot_fc = sum_track (fun os -> os.fc_stats) in
  let prec_vfc = sum_prec (fun os -> os.v_vs_fc) in
  let all_bugs_repro = List.for_all (fun b -> (not b.framac_sound) && b.fval_core_sound) bugs in
  let verified_ok =
    tot_v.wf_failures = 0
    && tot_v.soundness_failures = 0
    && tot_v.crashes = 0
    && c99.fval_core_failures = 0
  in
  let ordered_ops =
    List.rev !op_order |> List.map (fun name -> json_of_op_stats (Hashtbl.find op_table name))
  in
  let passed =
    verified_ok && all_bugs_repro && List.length ordered_ops = 45 && c99.enabled && c99.records > 0
    && rt.rt_failures = 0 && rt.rt_cases > 0
  in
  let report =
    J.obj
      [
        ("schema_version", J.int 1);
        ("seed", J.int seed);
        ("random_cases", J.int random_cases);
        ("elapsed_seconds", J.float elapsed);
        ("passed", J.bool passed);
        ("ops_tested", J.int (List.length ordered_ops));
        ("total_cases", J.int tot_v.total);
        ("fval_core", json_of_track_stats tot_v);
        ("framac", json_of_track_stats tot_fc);
        ("fval_core_vs_framac", json_of_pair_prec ~left_key:"fval_core" ~right_key:"framac" prec_vfc);
        ("known_bugs", J.list (List.map json_of_bug bugs));
        ("c99_oracle", json_of_c99_oracle c99);
        ( "conversion_round_trips",
          J.obj
            [
              ("cases", J.int rt.rt_cases);
              ("failures", J.int rt.rt_failures);
              ("samples", J.list (List.map J.str (List.rev rt.rt_samples)));
            ] );
        ("per_op", J.list ordered_ops);
        ("failure_samples", J.list (List.map json_of_failure (List.rev !failure_samples)));
      ]
  in
  (match out_path with
  | Some p when String.trim p <> "" ->
    let ch = open_out_bin (String.trim p) in
    output_string ch report;
    output_char ch '\n';
    close_out ch
  | _ -> print_endline report);
  Printf.printf
    "DIFF SUMMARY: ops=%d cases=%d c99_records=%d c99_checks=%d elapsed=%.3fs | FvalCore(wf=%d,sound=%d,crash=%d,c99=%d) | FramaC(wf=%d,sound=%d,crash=%d) | KnownBugs3/3=%b | RoundTrips(cases=%d,fail=%d) | PASSED=%b\n%!"
    (List.length ordered_ops) tot_v.total c99.records c99.checks elapsed
    tot_v.wf_failures tot_v.soundness_failures tot_v.crashes c99.fval_core_failures
    tot_fc.wf_failures tot_fc.soundness_failures tot_fc.crashes
    all_bugs_repro rt.rt_cases rt.rt_failures passed;
  if not passed then exit 1
