(* Differential verification harness comparing:
     - Verified Track: Rocq verified & extracted OCaml (`Offsetmap_entry`)
     - Reference: Live Frama-C 34.0~beta (`Frama_c_kernel.{Int_Intervals, Tr_offset, Cvalue}`)
     - C99 Oracle: Real C99 byte-level memory gcc/clang execution (`c99_mem_oracle.c`)

   Compiled inside `framac-analysis:latest` as a Frama-C `.cmxs` plugin and
   executed via `frama-c -no-autoload-plugins -load-module`.

   Checks across all 66 `OFFSETMAP_CORE` operations (15 `Int_Intervals`,
   3 `Tr_offset`, 23 `V_Or_Uninitialized`, 25 `Offsetmap`):
     1. Well-formedness (`wf`) of every output across all 4 abstract domains.
     2. Concrete bit/byte-level soundness against independent reference semantics.
     3. Precision comparison between verified `Offsetmap_core` and Frama-C 34.0~beta.
     4. Explicit live reproduction of all 4 refuted Frama-C 34.0~beta bugs
        (`bug_paste_slice_bottom`, `bug_update_under_overlap`,
        `bug_v_or_uninit_widen`, `bug_update_itv_isotropic`) where Frama-C
        crashes or is unsound while verified `Offsetmap_core` succeeds cleanly.
     5. Full C99 gcc/clang byte-memory oracle verification across all records
        (STORE_LOAD, MEMSET, MEMCPY, BITFIELD, PUN, and multi-step SEQ) on both
        exact singleton offsetmaps and enclosing abstract offsetmaps.

   Emits structured JSON report to `DIFF_OUT` (default: stdout) and exits with
   code 0 iff `Offsetmap_core` has zero failures, the C99 oracle has zero
   failures, all 66 operations are tested, and all 4 known Frama-C bugs
   reproduce while succeeding on `Offsetmap_core`. *)

(* Canonical shared types mirroring OffsetmapApi.v *)
type 'a or_bottom = Bottom | Value of 'a
type ival_in = IBot | IRange of Z.t option * Z.t option * Z.t * Z.t
type int_intervals = IItvBot | IItvTop | IItvList of (Z.t * Z.t) list

type base_validity =
  | VInvalid
  | VEmpty
  | VKnown of Z.t * Z.t
  | VUnknown of Z.t * Z.t * Z.t
  | VVariable of bool * Z.t * Z.t

type tr_offset =
  | TrInvalid
  | TrSet of Z.t list
  | TrInterval of Z.t * Z.t * Z.t
  | TrOverlap of Z.t * Z.t

type v_flags = { v_init : bool; v_esc : bool }
type v_scalar = VBot | VZero | VInt of Z.t option * Z.t option * Z.t * Z.t | VTop
type v_or_uninit = { vou_flags : v_flags; vou_val : v_scalar }

type slice = {
  sl_lo : Z.t;
  sl_hi : Z.t;
  sl_rem : Z.t;
  sl_modu : Z.t;
  sl_val : v_or_uninit;
}

type offsetmap = slice list

(* Compile-time signature conformance check for extracted verified module *)
module type OFFSETMAP_CORE = sig
  type 'a or_bottom = Bottom | Value of 'a
  type ival_in = IBot | IRange of Z.t option * Z.t option * Z.t * Z.t
  type int_intervals = IItvBot | IItvTop | IItvList of (Z.t * Z.t) list

  type base_validity =
    | VInvalid
    | VEmpty
    | VKnown of Z.t * Z.t
    | VUnknown of Z.t * Z.t * Z.t
    | VVariable of bool * Z.t * Z.t

  type tr_offset =
    | TrInvalid
    | TrSet of Z.t list
    | TrInterval of Z.t * Z.t * Z.t
    | TrOverlap of Z.t * Z.t

  type v_flags = { v_init : bool; v_esc : bool }
  type v_scalar = VBot | VZero | VInt of Z.t option * Z.t option * Z.t * Z.t | VTop
  type v_or_uninit = { vou_flags : v_flags; vou_val : v_scalar }

  type slice = {
    sl_lo : Z.t;
    sl_hi : Z.t;
    sl_rem : Z.t;
    sl_modu : Z.t;
    sl_val : v_or_uninit;
  }

  type offsetmap = slice list

  (* 15 Int_Intervals ops *)
  val itv_bottom : int_intervals
  val itv_top : int_intervals
  val itv_is_top : int_intervals -> bool
  val itv_is_bottom : int_intervals -> bool
  val itv_mem : Z.t -> int_intervals -> bool
  val itv_inject_bounds : Z.t -> Z.t -> int_intervals
  val itv_inject_list : (Z.t * Z.t) list -> int_intervals
  val itv_is_included : int_intervals -> int_intervals -> bool
  val itv_intersects : int_intervals -> int_intervals -> bool
  val itv_join : int_intervals -> int_intervals -> int_intervals
  val itv_narrow : int_intervals -> int_intervals -> int_intervals
  val itv_diff : int_intervals -> int_intervals -> int_intervals
  val itv_project_singleton : int_intervals -> (Z.t * Z.t) option
  val itv_from_ival_size : ival_in -> Z.t -> int_intervals
  val itv_from_ival_size_under : ival_in -> Z.t -> int_intervals

  (* 3 Tr_offset ops *)
  val is_weak_validity : base_validity -> bool
  val size_from_validity : base_validity -> Z.t or_bottom
  val trim_by_validity : ival_in -> Z.t -> base_validity -> tr_offset

  (* 23 V_Or_Uninitialized ops *)
  val vou_bottom : v_or_uninit
  val vou_uninitialized : v_or_uninit
  val vou_zero : v_or_uninit
  val vou_top : v_or_uninit
  val vou_singleton : Z.t -> v_or_uninit
  val vou_of_ival : ival_in -> v_or_uninit
  val vou_is_bottom : v_or_uninit -> bool
  val vou_is_isotropic : v_or_uninit -> bool
  val vou_topify : v_or_uninit -> v_or_uninit
  val vou_anisotropic_cast : Z.t -> v_or_uninit -> v_or_uninit
  val vou_extract_bits : bool -> Z.t -> Z.t -> Z.t -> v_or_uninit -> v_or_uninit
  val vou_shift_bits : Z.t -> v_or_uninit -> v_or_uninit
  val vou_merge_distinct_bits : bool -> v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_merge_neutral_element : v_or_uninit
  val vou_is_included : v_or_uninit -> v_or_uninit -> bool
  val vou_join : v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_narrow : v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_narrow_reinterpret : bool -> Z.t -> v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_widen : v_or_uninit -> v_or_uninit -> v_or_uninit
  val vou_cardinal_zero_or_one : v_or_uninit -> bool
  val vou_reduce_by_initializedness : bool -> v_or_uninit -> v_or_uninit
  val vou_reduce_by_danglingness : bool -> v_or_uninit -> v_or_uninit
  val vou_remove_indeterminateness : v_or_uninit -> v_or_uninit

  (* 25 Offsetmap ops *)
  val om_empty : offsetmap
  val om_create : Z.t -> v_or_uninit -> Z.t -> offsetmap
  val om_create_isotropic : Z.t -> v_or_uninit -> offsetmap
  val om_size : offsetmap -> Z.t
  val om_bounds : offsetmap -> (Z.t * Z.t) option
  val om_is_single_interval : offsetmap -> bool
  val om_single_interval_value : offsetmap -> v_or_uninit option
  val om_is_same_value : offsetmap -> v_or_uninit -> bool
  val om_cardinal_zero_or_one : offsetmap -> bool
  val om_is_included : offsetmap -> offsetmap -> bool
  val om_join : offsetmap -> offsetmap -> offsetmap
  val om_narrow : offsetmap -> offsetmap -> offsetmap or_bottom
  val om_narrow_reinterpret : bool -> offsetmap -> offsetmap -> offsetmap or_bottom
  val om_widen : offsetmap -> offsetmap -> offsetmap
  val om_map_on_values : (v_or_uninit -> v_or_uninit) -> offsetmap -> offsetmap
  val om_find : bool -> bool -> base_validity -> ival_in -> Z.t -> offsetmap -> v_or_uninit
  val om_find_single : bool -> bool -> Z.t -> Z.t -> offsetmap -> v_or_uninit
  val om_find_imprecise : int_intervals -> offsetmap -> v_or_uninit
  val om_find_imprecise_everywhere : offsetmap -> v_or_uninit
  val om_add : bool -> Z.t -> Z.t -> Z.t -> Z.t -> v_or_uninit -> offsetmap -> offsetmap
  val om_update :
    bool -> bool -> base_validity -> ival_in -> Z.t -> v_or_uninit -> Z.t -> offsetmap -> offsetmap or_bottom
  val om_update_under :
    bool -> bool -> base_validity -> ival_in -> Z.t -> v_or_uninit -> Z.t -> offsetmap -> offsetmap or_bottom
  val om_update_imprecise_everywhere : base_validity -> v_or_uninit -> offsetmap -> offsetmap or_bottom
  val om_copy_slice : Z.t -> Z.t -> offsetmap -> offsetmap or_bottom
  val om_paste_slice :
    base_validity -> bool -> offsetmap -> Z.t -> ival_in -> offsetmap -> offsetmap or_bottom
end

module Verified_raw : OFFSETMAP_CORE = Offsetmap_entry

module Lift (M : OFFSETMAP_CORE) = struct
  let of_m_ob f = function
    | M.Bottom -> Bottom
    | M.Value x -> Value (f x)

  let to_m_ival = function
    | IBot -> M.IBot
    | IRange (lo, hi, r, m) -> M.IRange (lo, hi, r, m)

  let to_m_itv = function
    | IItvBot -> M.IItvBot
    | IItvTop -> M.IItvTop
    | IItvList l -> M.IItvList l

  let of_m_itv = function
    | M.IItvBot -> IItvBot
    | M.IItvTop -> IItvTop
    | M.IItvList l -> IItvList l

  let to_m_val = function
    | VInvalid -> M.VInvalid
    | VEmpty -> M.VEmpty
    | VKnown (lo, hi) -> M.VKnown (lo, hi)
    | VUnknown (lo, kh, mh) -> M.VUnknown (lo, kh, mh)
    | VVariable (w, mn, mx) -> M.VVariable (w, mn, mx)

  let of_m_tr = function
    | M.TrInvalid -> TrInvalid
    | M.TrSet l -> TrSet l
    | M.TrInterval (lo, hi, m) -> TrInterval (lo, hi, m)
    | M.TrOverlap (lo, hi) -> TrOverlap (lo, hi)

  let to_m_scalar = function
    | VBot -> M.VBot
    | VZero -> M.VZero
    | VInt (lo, hi, r, m) -> M.VInt (lo, hi, r, m)
    | VTop -> M.VTop

  let of_m_scalar = function
    | M.VBot -> VBot
    | M.VZero -> VZero
    | M.VInt (lo, hi, r, m) -> VInt (lo, hi, r, m)
    | M.VTop -> VTop

  let to_m_vou (v : v_or_uninit) : M.v_or_uninit =
    { M.vou_flags = { M.v_init = v.vou_flags.v_init; M.v_esc = v.vou_flags.v_esc };
      M.vou_val = to_m_scalar v.vou_val }

  let of_m_vou (v : M.v_or_uninit) : v_or_uninit =
    { vou_flags = { v_init = v.M.vou_flags.M.v_init; v_esc = v.M.vou_flags.M.v_esc };
      vou_val = of_m_scalar v.M.vou_val }

  let to_m_slice (s : slice) : M.slice =
    { M.sl_lo = s.sl_lo; M.sl_hi = s.sl_hi; M.sl_rem = s.sl_rem; M.sl_modu = s.sl_modu;
      M.sl_val = to_m_vou s.sl_val }

  let of_m_slice (s : M.slice) : slice =
    { sl_lo = s.M.sl_lo; sl_hi = s.M.sl_hi; sl_rem = s.M.sl_rem; sl_modu = s.M.sl_modu;
      sl_val = of_m_vou s.M.sl_val }

  let to_m_om (m : offsetmap) : M.offsetmap = List.map to_m_slice m
  let of_m_om (m : M.offsetmap) : offsetmap = List.map of_m_slice m

  (* Int_Intervals *)
  let itv_bottom = of_m_itv M.itv_bottom
  let itv_top = of_m_itv M.itv_top
  let itv_is_top s = M.itv_is_top (to_m_itv s)
  let itv_is_bottom s = M.itv_is_bottom (to_m_itv s)
  let itv_mem p s = M.itv_mem p (to_m_itv s)
  let itv_inject_bounds lo hi = of_m_itv (M.itv_inject_bounds lo hi)
  let itv_inject_list l = of_m_itv (M.itv_inject_list l)
  let itv_is_included a b = M.itv_is_included (to_m_itv a) (to_m_itv b)
  let itv_intersects a b = M.itv_intersects (to_m_itv a) (to_m_itv b)
  let itv_join a b = of_m_itv (M.itv_join (to_m_itv a) (to_m_itv b))
  let itv_narrow a b = of_m_itv (M.itv_narrow (to_m_itv a) (to_m_itv b))
  let itv_diff a b = of_m_itv (M.itv_diff (to_m_itv a) (to_m_itv b))
  let itv_project_singleton s = M.itv_project_singleton (to_m_itv s)
  let itv_from_ival_size iv sz = of_m_itv (M.itv_from_ival_size (to_m_ival iv) sz)
  let itv_from_ival_size_under iv sz = of_m_itv (M.itv_from_ival_size_under (to_m_ival iv) sz)

  (* Tr_offset *)
  let is_weak_validity v = M.is_weak_validity (to_m_val v)
  let size_from_validity v = of_m_ob (fun x -> x) (M.size_from_validity (to_m_val v))
  let trim_by_validity iv sz v = of_m_tr (M.trim_by_validity (to_m_ival iv) sz (to_m_val v))

  (* V_Or_Uninitialized *)
  let vou_bottom = of_m_vou M.vou_bottom
  let vou_uninitialized = of_m_vou M.vou_uninitialized
  let vou_zero = of_m_vou M.vou_zero
  let vou_top = of_m_vou M.vou_top
  let vou_singleton z = of_m_vou (M.vou_singleton z)
  let vou_of_ival iv = of_m_vou (M.vou_of_ival (to_m_ival iv))
  let vou_is_bottom v = M.vou_is_bottom (to_m_vou v)
  let vou_is_isotropic v = M.vou_is_isotropic (to_m_vou v)
  let vou_topify v = of_m_vou (M.vou_topify (to_m_vou v))
  let vou_anisotropic_cast sz v = of_m_vou (M.vou_anisotropic_cast sz (to_m_vou v))
  let vou_extract_bits le st sp sz v = of_m_vou (M.vou_extract_bits le st sp sz (to_m_vou v))
  let vou_shift_bits sh v = of_m_vou (M.vou_shift_bits sh (to_m_vou v))
  let vou_merge_distinct_bits cb v1 v2 =
    of_m_vou (M.vou_merge_distinct_bits cb (to_m_vou v1) (to_m_vou v2))
  let vou_merge_neutral_element = of_m_vou M.vou_merge_neutral_element
  let vou_is_included v1 v2 = M.vou_is_included (to_m_vou v1) (to_m_vou v2)
  let vou_join v1 v2 = of_m_vou (M.vou_join (to_m_vou v1) (to_m_vou v2))
  let vou_narrow v1 v2 = of_m_vou (M.vou_narrow (to_m_vou v1) (to_m_vou v2))
  let vou_narrow_reinterpret le w v1 v2 =
    of_m_vou (M.vou_narrow_reinterpret le w (to_m_vou v1) (to_m_vou v2))
  let vou_widen v1 v2 = of_m_vou (M.vou_widen (to_m_vou v1) (to_m_vou v2))
  let vou_cardinal_zero_or_one v = M.vou_cardinal_zero_or_one (to_m_vou v)
  let vou_reduce_by_initializedness b v = of_m_vou (M.vou_reduce_by_initializedness b (to_m_vou v))
  let vou_reduce_by_danglingness b v = of_m_vou (M.vou_reduce_by_danglingness b (to_m_vou v))
  let vou_remove_indeterminateness v = of_m_vou (M.vou_remove_indeterminateness (to_m_vou v))

  (* Offsetmap *)
  let om_empty = of_m_om M.om_empty
  let om_create sz v szv = of_m_om (M.om_create sz (to_m_vou v) szv)
  let om_create_isotropic sz v = of_m_om (M.om_create_isotropic sz (to_m_vou v))
  let om_size m = M.om_size (to_m_om m)
  let om_bounds m = M.om_bounds (to_m_om m)
  let om_is_single_interval m = M.om_is_single_interval (to_m_om m)
  let om_single_interval_value m =
    Option.map of_m_vou (M.om_single_interval_value (to_m_om m))
  let om_is_same_value m v = M.om_is_same_value (to_m_om m) (to_m_vou v)
  let om_cardinal_zero_or_one m = M.om_cardinal_zero_or_one (to_m_om m)
  let om_is_included m1 m2 = M.om_is_included (to_m_om m1) (to_m_om m2)
  let om_join m1 m2 = of_m_om (M.om_join (to_m_om m1) (to_m_om m2))
  let om_narrow m1 m2 = of_m_ob of_m_om (M.om_narrow (to_m_om m1) (to_m_om m2))
  let om_narrow_reinterpret le m1 m2 =
    of_m_ob of_m_om (M.om_narrow_reinterpret le (to_m_om m1) (to_m_om m2))
  let om_widen m1 m2 = of_m_om (M.om_widen (to_m_om m1) (to_m_om m2))
  let om_map_on_values f m =
    of_m_om (M.om_map_on_values (fun x -> to_m_vou (f (of_m_vou x))) (to_m_om m))
  let om_find le cb validity offsets sz m =
    of_m_vou (M.om_find le cb (to_m_val validity) (to_m_ival offsets) sz (to_m_om m))
  let om_find_single le cb off sz m = of_m_vou (M.om_find_single le cb off sz (to_m_om m))
  let om_find_imprecise iv m = of_m_vou (M.om_find_imprecise (to_m_itv iv) (to_m_om m))
  let om_find_imprecise_everywhere m = of_m_vou (M.om_find_imprecise_everywhere (to_m_om m))
  let om_add exact lo hi rem modu v m =
    of_m_om (M.om_add exact lo hi rem modu (to_m_vou v) (to_m_om m))
  let om_update le exact validity offsets sz v plevel m =
    of_m_ob of_m_om
      (M.om_update le exact (to_m_val validity) (to_m_ival offsets) sz (to_m_vou v) plevel (to_m_om m))
  let om_update_under le exact validity offsets sz v plevel m =
    of_m_ob of_m_om
      (M.om_update_under le exact (to_m_val validity) (to_m_ival offsets) sz (to_m_vou v) plevel (to_m_om m))
  let om_update_imprecise_everywhere validity v m =
    of_m_ob of_m_om (M.om_update_imprecise_everywhere (to_m_val validity) (to_m_vou v) (to_m_om m))
  let om_copy_slice st sp m = of_m_ob of_m_om (M.om_copy_slice st sp (to_m_om m))
  let om_paste_slice validity exact src sz offsets dst =
    of_m_ob of_m_om
      (M.om_paste_slice (to_m_val validity) exact (to_m_om src) sz (to_m_ival offsets) (to_m_om dst))
end

module V = Lift (Verified_raw)

(* ---------- Configuration & PRNG ---------- *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> (try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 150
let out_path = Sys.getenv_opt "DIFF_OUT"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"

let rng_state = ref (Int64.logxor (Int64.of_int seed) 0x9e3779b97f4a7c15L)

let next_u64 () =
  let x = !rng_state in
  let x = Int64.logxor x (Int64.shift_right_logical x 12) in
  let x = Int64.logxor x (Int64.shift_left x 25) in
  let x = Int64.logxor x (Int64.shift_right_logical x 27) in
  rng_state := x;
  Int64.mul x 0x2545F4914F6CDD1DL

let rng_int bound =
  if bound <= 0 then 0
  else Int64.to_int (Int64.unsigned_rem (next_u64 ()) (Int64.of_int bound))

let rng_range lo hi = lo + rng_int (hi - lo + 1)
let rng_bool () = rng_int 2 = 0
let pick arr = arr.(rng_int (Array.length arr))

(* ---------- Math & bit-level helpers ---------- *)

let z = Z.of_int
let z_emod a m = Z.erem a m

let z_round_up a rem modu =
  let d = z_emod (Z.sub rem (z_emod a modu)) modu in
  Z.add a d

let z_round_down a rem modu =
  let d = z_emod (Z.sub (z_emod a modu) rem) modu in
  Z.sub a d

let z_testbit n k =
  if k < 0 then false else Z.testbit n k

let z_mask w = Z.pred (Z.shift_left Z.one w)

let bit_pos le w k = if le then k else w - 1 - k

type cbit = CB_bit of bool | CB_uninit | CB_esc

let cword_of_z le w n =
  Array.init w (fun k -> CB_bit (z_testbit n (bit_pos le w k)))

let cword_to_z_opt le cw =
  let w = Array.length cw in
  let acc = ref Z.zero in
  let ok = ref true in
  for k = 0 to w - 1 do
    match cw.(k) with
    | CB_bit b ->
      if b then acc := Z.logor !acc (Z.shift_left Z.one (bit_pos le w k))
    | CB_uninit | CB_esc -> ok := false
  done;
  if !ok then Some !acc else None

let cword_has_uninit cw = Array.exists (function CB_uninit -> true | _ -> false) cw
let cword_has_esc cw = Array.exists (function CB_esc -> true | _ -> false) cw

(* ---------- Independent Well-Formedness & Concretization Reference Semantics ---------- *)

let wf_ival_ref = function
  | IBot -> true
  | IRange (lo, hi, rem, modu) ->
    Z.gt modu Z.zero
    && Z.leq Z.zero rem
    && Z.lt rem modu
    && (match lo with None -> true | Some a -> Z.equal (z_emod a modu) rem)
    && (match hi with None -> true | Some b -> Z.equal (z_emod b modu) rem)
    && (match lo, hi with Some a, Some b -> Z.leq a b | _ -> true)

let gamma_ival_ref iv x =
  match iv with
  | IBot -> false
  | IRange (lo, hi, rem, modu) ->
    (match lo with None -> true | Some a -> Z.leq a x)
    && (match hi with None -> true | Some b -> Z.leq x b)
    && Z.equal (z_emod x modu) rem

let wf_itv_ref = function
  | IItvBot | IItvTop -> true
  | IItvList [] -> false
  | IItvList l ->
    let rec go prev = function
      | [] -> true
      | (lo, hi) :: tl ->
        Z.leq lo hi
        && (match prev with None -> true | Some p -> Z.lt (Z.succ p) lo)
        && go (Some hi) tl
    in
    go None l

let gamma_itv_ref s p =
  match s with
  | IItvBot -> false
  | IItvTop -> true
  | IItvList l -> List.exists (fun (lo, hi) -> Z.leq lo p && Z.leq p hi) l

let validity_bounds_ref = function
  | VInvalid | VEmpty -> None
  | VKnown (lo, hi) -> if Z.leq lo hi then Some (lo, hi) else None
  | VUnknown (lo, _, mh) -> if Z.leq lo mh then Some (lo, mh) else None
  | VVariable (_, _, mxa) -> if Z.leq Z.zero mxa then Some (Z.zero, mxa) else None

let valid_access_ref validity o sz =
  Z.gt sz Z.zero
  &&
  match validity_bounds_ref validity with
  | None -> false
  | Some (vmin, vmax) -> Z.leq vmin o && Z.leq (Z.pred (Z.add o sz)) vmax

let wf_tr_ref sz validity = function
  | TrInvalid -> true
  | TrSet l ->
    Z.gt sz Z.zero && l <> [] && List.for_all (fun o -> valid_access_ref validity o sz) l
  | TrInterval (lo, hi, modu) ->
    Z.gt sz Z.zero
    && Z.leq sz modu
    && Z.leq lo hi
    && Z.equal (z_emod (Z.sub hi lo) modu) Z.zero
    && valid_access_ref validity lo sz
    && valid_access_ref validity hi sz
  | TrOverlap (lo, hi) ->
    Z.gt sz Z.zero
    && Z.leq (Z.pred (Z.add lo sz)) hi
    &&
    (match validity_bounds_ref validity with
    | None -> false
    | Some (vmin, vmax) -> Z.leq vmin lo && Z.leq hi vmax)

let tr_covers_ref sz tr o =
  match tr with
  | TrInvalid -> false
  | TrSet l -> List.exists (Z.equal o) l
  | TrInterval (lo, hi, modu) ->
    Z.leq lo o && Z.leq o hi && Z.equal (z_emod (Z.sub o lo) modu) Z.zero
  | TrOverlap (lo, hi) -> Z.leq lo o && Z.leq (Z.pred (Z.add o sz)) hi

let wf_vou_ref v =
  match v.vou_val with
  | VBot | VZero | VTop -> true
  | VInt (lo, hi, r, m) -> wf_ival_ref (IRange (lo, hi, r, m))

let vou_is_iso_ref v =
  match v.vou_val with
  | VBot | VZero | VTop -> true
  | VInt _ -> false

let gamma_bit_ref v = function
  | CB_uninit -> not v.vou_flags.v_init
  | CB_esc -> v.vou_flags.v_esc
  | CB_bit b ->
    (match v.vou_val with
    | VBot -> false
    | VZero -> not b
    | VInt _ | VTop -> true)

(* Check whether integer n (mod 2^w) is represented by scalar s *)
let z_matches_scalar_mod_w w s u =
  match s with
  | VBot -> false
  | VZero -> Z.equal (z_emod u (Z.shift_left Z.one w)) Z.zero
  | VTop -> true
  | VInt (lo, hi, rem, modu) ->
    let two_w = Z.shift_left Z.one w in
    let iv = IRange (lo, hi, rem, modu) in
    let u_pos = z_emod u two_w in
    let u_neg = Z.sub u_pos two_w in
    if gamma_ival_ref iv u_pos || gamma_ival_ref iv u_neg then true
    else (
      (* Start directly at the first k >= ceil((lo - u_pos) / 2^w) (no 1000-clamp!) *)
      let k_start =
        match lo with
        | Some a -> Z.cdiv (Z.sub a u_pos) two_w
        | None ->
          (match hi with
          | Some b -> Z.sub (Z.fdiv (Z.sub b u_pos) two_w) (z 64)
          | None -> z (-32))
      in
      let k_end =
        match hi with
        | Some b -> Z.min (Z.add k_start (z 128)) (Z.fdiv (Z.sub b u_pos) two_w)
        | None -> Z.add k_start (z 128)
      in
      let found = ref false in
      let k = ref k_start in
      while Z.leq !k k_end && not !found do
        let cand = Z.add u_pos (Z.mul !k two_w) in
        if gamma_ival_ref iv cand then found := true;
        k := Z.succ !k
      done;
      !found)

let gamma_v_ref le w v cw =
  match v.vou_val with
  | VBot | VZero | VTop -> Array.for_all (gamma_bit_ref v) cw
  | VInt _ ->
    let flags_ok =
      (not (cword_has_uninit cw) || not v.vou_flags.v_init)
      && (not (cword_has_esc cw) || v.vou_flags.v_esc)
    in
    if not flags_ok then false
    else (
      match cword_to_z_opt le cw with
      | Some u -> z_matches_scalar_mod_w w v.vou_val u
      | None ->
        (* Partial uninit/esc bits: check if some concrete completion in VInt agrees on all CB_bit positions *)
        let match_n n =
          let ok = ref true in
          for k = 0 to w - 1 do
            match cw.(k) with
            | CB_bit b -> if z_testbit n (bit_pos le w k) <> b then ok := false
            | CB_uninit | CB_esc -> ()
          done;
          !ok
        in
        (match v.vou_val with
        | VInt (Some a, Some b, rem, modu) when Z.leq (Z.sub b a) (Z.mul (z 64) modu) ->
          let cur = ref a in
          let found = ref false in
          while Z.leq !cur b && not !found do
            if match_n !cur then found := true;
            cur := Z.add !cur modu
          done;
          !found
        | _ -> true))

let gamma_v_conflated_ref le w v cw =
  let hu = cword_has_uninit cw in
  let he = cword_has_esc cw in
  if hu && not v.vou_flags.v_init && ((not he) || v.vou_flags.v_esc) then true
  else if he && v.vou_flags.v_esc && ((not hu) || not v.vou_flags.v_init) then true
  else gamma_v_ref le w v cw

let gamma_vou_int_ref v n =
  match v.vou_val with
  | VBot -> false
  | VZero -> Z.equal n Z.zero
  | VTop -> true
  | VInt (lo, hi, r, m) -> gamma_ival_ref (IRange (lo, hi, r, m)) n

let vou_eq_ref a b =
  a.vou_flags = b.vou_flags
  &&
  match a.vou_val, b.vou_val with
  | VBot, VBot | VZero, VZero | VTop, VTop -> true
  | VInt (l1, h1, r1, m1), VInt (l2, h2, r2, m2) ->
    Option.equal Z.equal l1 l2
    && Option.equal Z.equal h1 h2
    && Z.equal r1 r2
    && Z.equal m1 m2
  | _ -> false

let slices_can_coalesce_ref s1 s2 =
  let abs_rem s = z_emod (Z.add s.sl_lo s.sl_rem) s.sl_modu in
  vou_eq_ref s1.sl_val s2.sl_val
  && Z.equal s1.sl_modu s2.sl_modu
  && Z.equal (abs_rem s1) (abs_rem s2)
  && Z.equal s2.sl_rem Z.zero

let wf_slice_ref s =
  Z.leq s.sl_lo s.sl_hi
  && Z.gt s.sl_modu Z.zero
  && Z.leq Z.zero s.sl_rem
  && Z.lt s.sl_rem s.sl_modu
  && wf_vou_ref s.sl_val
  && ((not (vou_is_iso_ref s.sl_val)) || (Z.equal s.sl_rem Z.zero && Z.equal s.sl_modu Z.one))

let wf_om_ref m =
  let rec go expected = function
    | [] -> true
    | s :: tl ->
      wf_slice_ref s
      && Z.equal s.sl_lo expected
      && (match tl with [] -> true | s2 :: _ -> not (slices_can_coalesce_ref s s2))
      && go (Z.succ s.sl_hi) tl
  in
  go Z.zero m

let om_size_ref m =
  match List.rev m with
  | [] -> Z.zero
  | last :: _ -> Z.succ last.sl_hi

(* Check gamma_offsetmap le m M on a concrete bit array M of length om_size m *)
let gamma_om_ref le m (mem : cbit array) =
  let total = Array.length mem in
  if Z.to_int (om_size_ref m) <> total then false
  else
    List.for_all
      (fun s ->
        let lo = Z.to_int s.sl_lo and hi = Z.to_int s.sl_hi in
        if vou_is_iso_ref s.sl_val then (
          let ok = ref true in
          for p = lo to hi do
            if not (gamma_bit_ref s.sl_val mem.(p)) then ok := false
          done;
          !ok)
        else (
          let modu = Z.to_int s.sl_modu in
          let rem = Z.to_int s.sl_rem in
          let first_base =
            let b = lo + rem in
            if b > lo then b - modu else b
          in
          let ok = ref true in
          let base = ref first_base in
          while !base <= hi && !ok do
            let w_end = !base + modu - 1 in
            let a = max lo !base and b = min hi w_end in
            if a <= b then (
              if a = !base && b = w_end then (
                let cw = Array.init modu (fun k -> mem.(!base + k)) in
                if not (gamma_v_ref le modu s.sl_val cw) then ok := false)
              else (
                (* Partial window: check bits inside [a..b] match some word in gamma_v *)
                let cw =
                  Array.init modu (fun k ->
                    let p = !base + k in
                    if p >= a && p <= b then mem.(p) else CB_uninit)
                in
                (* Relax flags when checking partial slice match *)
                let v_rel =
                  { vou_flags = { v_init = false; v_esc = true }; vou_val = s.sl_val.vou_val }
                in
                (* Also verify real bit flags on [a..b] *)
                for p = a to b do
                  if not (gamma_bit_ref s.sl_val mem.(p)) then ok := false
                done;
                if !ok && not (gamma_v_ref le modu v_rel cw) then ok := false));
            base := !base + modu
          done;
          !ok))
      m

(* ---------- Live Frama-C 34.0~beta Reference Adapter ---------- *)

module FC = struct
  module II = Frama_c_kernel.Int_Intervals
  module Tr = Frama_c_kernel.Tr_offset
  module Iv = Frama_c_kernel.Ival
  module Bs = Frama_c_kernel.Base
  module Vc = Frama_c_kernel.Cvalue.V
  module Vou = Frama_c_kernel.Cvalue.V_Or_Uninitialized
  module Om = Frama_c_kernel.Cvalue.V_Offsetmap
  module Rel = Frama_c_kernel.Abstract_interp.Rel
  module Origin = Frama_c_kernel.Origin
  module Zot = Frama_c_kernel.Z_or_top

  let to_fc_ival = function
    | IBot -> Iv.bottom
    | IRange (lo, hi, rem, modu) -> Iv.inject_interval ~min:lo ~max:hi ~rem ~modu

  let of_fc_ival (iv : Iv.t) : ival_in =
    if Iv.is_bottom iv then IBot
    else
      let lo, hi, rem, modu = Iv.min_max_r_mod iv in
      if lo <> None && Option.equal Z.equal lo hi then IRange (lo, hi, Z.zero, Z.one)
      else if Z.leq modu Z.zero then IRange (lo, hi, Z.zero, Z.one)
      else IRange (lo, hi, z_emod rem modu, modu)

  let to_fc_itv = function
    | IItvBot -> II.bottom
    | IItvTop -> II.top
    | IItvList l -> II.inject l

  let of_fc_itv (s : II.t) : int_intervals =
    if II.equal s II.bottom then IItvBot
    else if II.is_top s then IItvTop
    else IItvList (II.project_set s)

  let to_fc_val = function
    | VInvalid -> Bs.Invalid
    | VEmpty -> Bs.Empty
    | VKnown (lo, hi) -> Bs.Known (lo, hi)
    | VUnknown (lo, kh, mh) ->
      let kh_opt = if Z.lt kh lo then None else Some kh in
      Bs.Unknown (lo, kh_opt, mh)
    | VVariable (weak, min_alloc, max_alloc) ->
      Bs.Variable (Bs.create_variable_validity ~weak ~min_alloc ~max_alloc)

  let of_fc_tr = function
    | Tr.Invalid -> TrInvalid
    | Tr.Set [] -> TrInvalid
    | Tr.Set l -> TrSet l
    | Tr.Interval (lo, hi, m) -> TrInterval (lo, hi, m)
    | Tr.Overlap (lo, hi, _) -> TrOverlap (lo, hi)

  let to_fc_scalar = function
    | VBot -> Vc.bottom
    | VZero -> Vc.inject_int Z.zero
    | VTop -> Vc.top_int
    | VInt (lo, hi, r, m) -> Vc.inject_ival (Iv.inject_interval ~min:lo ~max:hi ~rem:r ~modu:m)

  let of_fc_scalar (v : Vc.t) : v_scalar =
    if Vc.is_bottom v then VBot
    else if Vc.is_topint v || Vc.is_imprecise v then VTop
    else
      try
        let iv = Vc.project_ival v in
        if Iv.is_bottom iv then VBot
        else if Iv.is_zero iv then VZero
        else
          let lo, hi, r, m = Iv.min_max_r_mod iv in
          if lo <> None && Option.equal Z.equal lo hi then VInt (lo, hi, Z.zero, Z.one)
          else if Z.leq m Z.zero then VInt (lo, hi, Z.zero, Z.one)
          else if lo = None && hi = None && Z.equal m Z.one then VTop
          else VInt (lo, hi, z_emod r m, m)
      with _ -> VTop

  let to_fc_vou (v : v_or_uninit) : Vou.t =
    Vou.make ~initialized:v.vou_flags.v_init ~escaping:v.vou_flags.v_esc (to_fc_scalar v.vou_val)

  let of_fc_vou (v : Vou.t) : v_or_uninit =
    { vou_flags = { v_init = Vou.is_initialized v; v_esc = not (Vou.is_noesc v) };
      vou_val = of_fc_scalar (Vou.get_v v) }

  let to_fc_om (m : offsetmap) : Om.t =
    match m with
    | [] -> Om.empty
    | _ ->
      let sz = om_size_ref m in
      let base = Om.create_isotropic ~size:sz Vou.bottom in
      List.fold_left
        (fun acc s ->
          let rel = Rel.sub_abs s.sl_rem Z.zero in
          Om.add ~exact:true (s.sl_lo, s.sl_hi) (to_fc_vou s.sl_val, s.sl_modu, rel) acc)
        base m

  let of_fc_om (m : Om.t) : offsetmap =
    let slices_rev =
      Om.fold
        (fun (lo, hi) (v, modu, rel) acc ->
          let vou = of_fc_vou v in
          let sl_rem, sl_modu =
            if vou_is_iso_ref vou then (Z.zero, Z.one)
            else (z_emod (Rel.add_abs Z.zero rel) modu, modu)
          in
          { sl_lo = lo; sl_hi = hi; sl_rem; sl_modu; sl_val = vou } :: acc)
        m []
    in
    List.rev slices_rev

  let of_fc_ob f = function
    | `Bottom -> Bottom
    | `Value x -> Value (f x)

  (* Int_Intervals *)
  let itv_bottom = of_fc_itv II.bottom
  let itv_top = of_fc_itv II.top
  let itv_is_top s = II.is_top (to_fc_itv s)
  let itv_is_bottom s = II.equal (to_fc_itv s) II.bottom
  let itv_mem p s = II.is_included (II.inject_bounds p p) (to_fc_itv s)
  let itv_inject_bounds lo hi =
    if Z.gt lo hi then IItvBot else of_fc_itv (II.inject_bounds lo hi)
  let itv_inject_list l =
    let valid = List.filter (fun (a, b) -> Z.leq a b) l in
    of_fc_itv (II.inject valid)
  let itv_is_included a b = II.is_included (to_fc_itv a) (to_fc_itv b)
  let itv_intersects a b = II.intersects (to_fc_itv a) (to_fc_itv b)
  let itv_join a b = of_fc_itv (II.join (to_fc_itv a) (to_fc_itv b))
  let itv_narrow a b = of_fc_itv (II.narrow (to_fc_itv a) (to_fc_itv b))
  let itv_diff a b = of_fc_itv (II.diff (to_fc_itv a) (to_fc_itv b))
  let itv_project_singleton s = II.project_singleton (to_fc_itv s)
  let itv_from_ival_size iv sz =
    if Z.leq sz Z.zero then IItvBot
    else of_fc_itv (II.from_ival_size (to_fc_ival iv) (Zot.inject sz))
  let itv_from_ival_size_under iv sz =
    if Z.leq sz Z.zero then IItvBot
    else of_fc_itv (II.from_ival_size_under (to_fc_ival iv) (Zot.inject sz))

  (* Tr_offset *)
  let is_weak_validity v = Bs.is_weak_validity (to_fc_val v)
  let size_from_validity v = of_fc_ob (fun x -> x) (Om.size_from_validity (to_fc_val v))
  let trim_by_validity iv sz v = of_fc_tr (Tr.trim_by_validity (to_fc_ival iv) sz (to_fc_val v))

  (* V_Or_Uninitialized *)
  let vou_bottom = of_fc_vou Vou.bottom
  let vou_uninitialized = of_fc_vou Vou.uninitialized
  let vou_zero = of_fc_vou (Vou.initialized (Vc.inject_int Z.zero))
  let vou_top = of_fc_vou (Vou.make ~initialized:false ~escaping:true Vc.top_int)
  let vou_singleton x = of_fc_vou (Vou.initialized (Vc.inject_int x))
  let vou_of_ival iv = of_fc_vou (Vou.initialized (Vc.inject_ival (to_fc_ival iv)))
  let vou_is_bottom v = Vou.is_bottom (to_fc_vou v)
  let vou_is_isotropic v = Vou.is_isotropic (to_fc_vou v)
  let vou_topify v = of_fc_vou (Vou.topify_with_origin Origin.unknown (to_fc_vou v))
  let vou_anisotropic_cast sz v = of_fc_vou (Vou.anisotropic_cast ~size:sz (to_fc_vou v))
  let vou_extract_bits _le st sp sz v =
    if Z.lt st Z.zero || Z.lt sp st || Z.leq sz sp then
      { vou_flags = v.vou_flags; vou_val = VTop }
    else
      let _, res = Vou.extract_bits ~topify:Origin.Merge ~start:st ~stop:sp ~size:sz (to_fc_vou v) in
      of_fc_vou res
  let vou_shift_bits sh v =
    if Z.lt sh Z.zero then vou_topify v
    else
      let sz = Z.add sh (z 64) in
      of_fc_vou (Vou.shift_bits ~topify:Origin.Merge ~offset:sh ~size:sz (to_fc_vou v))
  let vou_merge_distinct_bits cb v1 v2 =
    of_fc_vou
      (Vou.merge_distinct_bits ~topify:Origin.Merge ~conflate_bottom:cb (to_fc_vou v1) (to_fc_vou v2))
  let vou_merge_neutral_element = of_fc_vou Vou.merge_neutral_element
  let vou_is_included v1 v2 = Vou.is_included (to_fc_vou v1) (to_fc_vou v2)
  let vou_join v1 v2 = of_fc_vou (Vou.join (to_fc_vou v1) (to_fc_vou v2))
  let vou_narrow v1 v2 = of_fc_vou (Vou.narrow (to_fc_vou v1) (to_fc_vou v2))
  let vou_narrow_reinterpret _le w v1 v2 =
    let m1 = Om.create ~size:w (to_fc_vou v1) ~size_v:w in
    let m2 = Om.create ~size:w (to_fc_vou v2) ~size_v:w in
    match Om.narrow_reinterpret m1 m2 with
    | `Bottom -> vou_bottom
    | `Value m ->
      let validity = Bs.Known (Z.zero, Z.pred w) in
      (match Om.find ~validity ~conflate_bottom:false ~offsets:(Iv.inject_singleton Z.zero) ~size:w m with
      | `Bottom -> vou_bottom
      | `Value rv -> of_fc_vou rv)
  let vou_widen v1 v2 = of_fc_vou (Vou.widen (to_fc_vou v1) (to_fc_vou v2))
  let vou_cardinal_zero_or_one v = Vou.cardinal_zero_or_one (to_fc_vou v)
  let vou_reduce_by_initializedness b v = of_fc_vou (Vou.reduce_by_initializedness b (to_fc_vou v))
  let vou_reduce_by_danglingness b v = of_fc_vou (Vou.reduce_by_danglingness b (to_fc_vou v))
  let vou_remove_indeterminateness v = of_fc_vou (Vou.remove_indeterminateness (to_fc_vou v))

  (* Offsetmap *)
  let om_empty = of_fc_om Om.empty
  let om_create sz v szv =
    if Z.leq sz Z.zero then []
    else of_fc_om (Om.create ~size:sz (to_fc_vou v) ~size_v:szv)
  let om_create_isotropic sz v =
    if Z.leq sz Z.zero then []
    else of_fc_om (Om.create_isotropic ~size:sz (to_fc_vou v))
  let om_size m = om_size_ref (of_fc_om (to_fc_om m))
  let om_bounds m =
    let fm = to_fc_om m in
    let r = ref None in
    Om.iter
      (fun (lo, hi) _ ->
        match !r with
        | None -> r := Some (lo, hi)
        | Some (a, b) -> r := Some (Z.min a lo, Z.max b hi))
      fm;
    !r
  let om_is_single_interval m = Om.is_single_interval (to_fc_om m)
  let om_single_interval_value m = Option.map of_fc_vou (Om.single_interval_value (to_fc_om m))
  let om_is_same_value m v = Om.is_same_value (to_fc_om m) (to_fc_vou v)
  let om_cardinal_zero_or_one m = Om.cardinal_zero_or_one (to_fc_om m)
  let om_is_included m1 m2 = Om.is_included (to_fc_om m1) (to_fc_om m2)
  let om_join m1 m2 = of_fc_om (Om.join (to_fc_om m1) (to_fc_om m2))
  let om_narrow m1 m2 = of_fc_ob of_fc_om (Om.narrow (to_fc_om m1) (to_fc_om m2))
  let om_narrow_reinterpret _le m1 m2 =
    of_fc_ob of_fc_om (Om.narrow_reinterpret (to_fc_om m1) (to_fc_om m2))
  let om_widen m1 m2 = of_fc_om (Om.widen (to_fc_om m1) (to_fc_om m2))
  let om_map_on_values f m =
    of_fc_om (Om.map_on_values (fun v -> to_fc_vou (f (of_fc_vou v))) (to_fc_om m))
  let om_find _le cb validity offsets sz m =
    match
      Om.find ~validity:(to_fc_val validity) ~conflate_bottom:cb ~offsets:(to_fc_ival offsets)
        ~size:sz (to_fc_om m)
    with
    | `Bottom -> vou_bottom
    | `Value v -> of_fc_vou v
  let om_find_single _le cb off sz m =
    let total = om_size_ref m in
    if Z.leq total Z.zero || Z.leq sz Z.zero then vou_bottom
    else
      let validity = Bs.Known (Z.zero, Z.pred total) in
      match
        Om.find ~validity ~conflate_bottom:cb ~offsets:(Iv.inject_singleton off) ~size:sz (to_fc_om m)
      with
      | `Bottom -> vou_bottom
      | `Value v -> of_fc_vou v
  let om_find_imprecise iv m =
    match iv with
    | IItvBot -> vou_bottom
    | IItvTop ->
      (match Om.find_imprecise_everywhere (to_fc_om m) with
      | `Bottom -> vou_bottom
      | `Value v -> of_fc_vou v)
    | IItvList l ->
      let fm = to_fc_om m in
      let acc =
        List.fold_left
          (fun acc (lo, hi) ->
            let v =
              match Om.find_imprecise ~validity:(Bs.Known (lo, hi)) fm with
              | `Bottom -> Vou.bottom
              | `Value x -> x
            in
            Vou.join acc v)
          Vou.bottom l
      in
      of_fc_vou acc
  let om_find_imprecise_everywhere m =
    match Om.find_imprecise_everywhere (to_fc_om m) with
    | `Bottom -> vou_bottom
    | `Value v -> of_fc_vou v
  let om_add exact lo hi rem modu v m =
    let rel = Rel.sub_abs rem Z.zero in
    of_fc_om (Om.add ~exact (lo, hi) (to_fc_vou v, modu, rel) (to_fc_om m))
  let om_update _le exact validity offsets sz v _plevel m =
    of_fc_ob of_fc_om
      (Om.update ~validity:(to_fc_val validity) ~exact ~offsets:(to_fc_ival offsets) ~size:sz
         (to_fc_vou v) (to_fc_om m))
  let om_update_under _le exact validity offsets sz v _plevel m =
    of_fc_ob of_fc_om
      (Om.update_under ~validity:(to_fc_val validity) ~exact ~offsets:(to_fc_ival offsets) ~size:sz
         (to_fc_vou v) (to_fc_om m))
  let om_update_imprecise_everywhere validity v m =
    of_fc_ob of_fc_om
      (Om.update_imprecise_everywhere ~validity:(to_fc_val validity) Origin.unknown (to_fc_vou v)
         (to_fc_om m))
  let om_copy_slice st sp m =
    if Z.lt sp st then Value []
    else
      let total = om_size_ref m in
      if Z.lt st Z.zero || Z.leq total sp then Bottom
      else
        let validity = Bs.Known (Z.zero, Z.pred total) in
        of_fc_ob of_fc_om
          (Om.copy_slice ~validity ~offsets:(Iv.inject_singleton st) ~size:(Z.succ (Z.sub sp st))
             (to_fc_om m))
  let om_paste_slice validity exact src sz offsets dst =
    of_fc_ob of_fc_om
      (Om.paste_slice ~validity:(to_fc_val validity) ~exact ~from:(to_fc_om src) ~size:sz
         ~offsets:(to_fc_ival offsets) (to_fc_om dst))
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

(* ---------- Pretty printing ---------- *)

let pp_opt_z = function None -> "--" | Some x -> Z.to_string x

let pp_ival = function
  | IBot -> "IBot"
  | IRange (lo, hi, r, m) ->
    Printf.sprintf "[%s..%s]%s%%%s" (pp_opt_z lo) (pp_opt_z hi) (Z.to_string r) (Z.to_string m)

let pp_itv = function
  | IItvBot -> "Bottom"
  | IItvTop -> "Top"
  | IItvList l ->
    "{" ^ String.concat "; " (List.map (fun (a, b) -> Printf.sprintf "[%s..%s]" (Z.to_string a) (Z.to_string b)) l) ^ "}"

let pp_tr = function
  | TrInvalid -> "Invalid"
  | TrSet l -> "Set[" ^ String.concat "," (List.map Z.to_string l) ^ "]"
  | TrInterval (a, b, m) -> Printf.sprintf "Interval(%s,%s,%s)" (Z.to_string a) (Z.to_string b) (Z.to_string m)
  | TrOverlap (a, b) -> Printf.sprintf "Overlap(%s,%s)" (Z.to_string a) (Z.to_string b)

let pp_scalar = function
  | VBot -> "Bot"
  | VZero -> "{0}"
  | VTop -> "Top"
  | VInt (lo, hi, r, m) -> pp_ival (IRange (lo, hi, r, m))

let pp_vou v =
  let fl =
    match v.vou_flags.v_init, v.vou_flags.v_esc with
    | true, false -> "init_noesc"
    | false, false -> "uninit_noesc"
    | true, true -> "init_esc"
    | false, true -> "uninit_esc"
  in
  Printf.sprintf "%s(%s)" fl (pp_scalar v.vou_val)

let pp_om m =
  "["
  ^ String.concat "; "
      (List.map
         (fun s ->
           Printf.sprintf "[%s..%s]:(%s,%s,%s)" (Z.to_string s.sl_lo) (Z.to_string s.sl_hi)
             (Z.to_string s.sl_rem) (Z.to_string s.sl_modu) (pp_vou s.sl_val))
         m)
  ^ "]"

let pp_om_ob = function
  | Bottom -> "Bottom"
  | Value m -> pp_om m

let clean_exn exn =
  let raw =
    match exn with
    | Frama_c_kernel.Log.AbortFatal ev ->
      "AbortFatal: " ^ Frama_c_kernel.Rich_text.plain ev.Frama_c_kernel.Log.evt_message
    | Frama_c_kernel.Log.AbortError ev ->
      "AbortError: " ^ Frama_c_kernel.Rich_text.plain ev.Frama_c_kernel.Log.evt_message
    | _ -> Printexc.to_string exn
  in
  raw |> String.split_on_char '\n' |> List.map String.trim |> List.filter (fun s -> s <> "")
  |> String.concat " "

(* ---------- Statistics tracking ---------- *)

type prec_cmp = Equal | LeftTighter | RightTighter | Incomparable

type track_stats = {
  mutable total : int;
  mutable wf_failures : int;
  mutable soundness_failures : int;
  mutable crashes : int;
}

type pair_prec = {
  mutable equal : int;
  mutable left_tighter : int;
  mutable right_tighter : int;
  mutable incomparable : int;
  mutable skipped_unsound : int;
}

type op_stats = {
  op_name : string;
  mutable cases : int;
  v_stats : track_stats;
  fc_stats : track_stats;
  v_vs_fc : pair_prec;
}

type failure_sample = {
  track : string;
  op : string;
  kind : string;
  detail : string;
}

type bug_repro_result = {
  bug_id : string;
  op : string;
  description : string;
  framac_out : string;
  framac_sound : bool;
  framac_detail : string;
  offsetmap_core_out : string;
  offsetmap_core_sound : bool;
}

type c99_oracle_stats = {
  enabled : bool;
  mutable records : int;
  mutable checks : int;
  mutable offsetmap_core_failures : int;
  mutable elapsed_seconds : float;
  mutable failure_samples : failure_sample list;
}

let mk_track_stats () = { total = 0; wf_failures = 0; soundness_failures = 0; crashes = 0 }
let mk_pair_prec () = { equal = 0; left_tighter = 0; right_tighter = 0; incomparable = 0; skipped_unsound = 0 }

let op_table : (string, op_stats) Hashtbl.t = Hashtbl.create 96
let op_order : string list ref = ref []
let failure_samples : failure_sample list ref = ref []

let get_op name =
  match Hashtbl.find_opt op_table name with
  | Some os -> os
  | None ->
    let os =
      { op_name = name; cases = 0; v_stats = mk_track_stats (); fc_stats = mk_track_stats ();
        v_vs_fc = mk_pair_prec () }
    in
    Hashtbl.add op_table name os;
    op_order := name :: !op_order;
    os

let record_sample ~track ~op ~kind ~detail =
  if List.length !failure_samples < 60 then
    failure_samples := { track; op; kind; detail } :: !failure_samples

let record_prec p = function
  | Equal -> p.equal <- p.equal + 1
  | LeftTighter -> p.left_tighter <- p.left_tighter + 1
  | RightTighter -> p.right_tighter <- p.right_tighter + 1
  | Incomparable -> p.incomparable <- p.incomparable + 1

let eval_safe f =
  try Ok (f ()) with exn -> Error (clean_exn exn)

let run_case ~op ~check_wf ~check_sound ~cmp_prec v_thunk fc_thunk =
  let os = get_op op in
  os.cases <- os.cases + 1;
  os.v_stats.total <- os.v_stats.total + 1;
  os.fc_stats.total <- os.fc_stats.total + 1;
  let v_res = eval_safe v_thunk in
  let fc_res = eval_safe fc_thunk in
  let eval_track track st = function
    | Error msg ->
      st.crashes <- st.crashes + 1;
      record_sample ~track ~op ~kind:"crash" ~detail:msg;
      None
    | Ok out ->
      if not (check_wf out) then (
        st.wf_failures <- st.wf_failures + 1;
        record_sample ~track ~op ~kind:"wf" ~detail:"ill-formed output";
        None)
      else (
        match check_sound out with
        | None -> Some out
        | Some detail ->
          st.soundness_failures <- st.soundness_failures + 1;
          record_sample ~track ~op ~kind:"soundness" ~detail;
          None)
  in
  let v_ok = eval_track "offsetmap_core" os.v_stats v_res in
  let fc_ok = eval_track "framac" os.fc_stats fc_res in
  match v_ok, fc_ok with
  | Some vo, Some fco -> record_prec os.v_vs_fc (cmp_prec vo fco)
  | _ -> os.v_vs_fc.skipped_unsound <- os.v_vs_fc.skipped_unsound + 1

(* ---------- Semantic precision comparators ---------- *)

let cmp_bool_eq a b = if a = b then Equal else Incomparable
let cmp_opt_zpair a b =
  if Option.equal (fun (x1, y1) (x2, y2) -> Z.equal x1 x2 && Z.equal y1 y2) a b then Equal
  else Incomparable
let cmp_z_ob a b =
  match a, b with
  | Bottom, Bottom -> Equal
  | Value x, Value y when Z.equal x y -> Equal
  | _ -> Incomparable

let cmp_itv_prec a b =
  let ab = V.itv_is_included a b and ba = V.itv_is_included b a in
  match ab, ba with
  | true, true -> Equal
  | true, false -> LeftTighter
  | false, true -> RightTighter
  | false, false -> Incomparable

let cmp_tr_prec sz validity a b =
  match validity_bounds_ref validity with
  | None -> if a = b then Equal else Incomparable
  | Some (vmin, vmax) ->
    let lo = Z.to_int vmin and hi = Z.to_int vmax in
    if hi - lo > 512 then (
      if a = b then Equal else Incomparable)
    else (
      let ab = ref true and ba = ref true in
      for o = lo to hi do
        let ca = tr_covers_ref sz a (z o) and cb = tr_covers_ref sz b (z o) in
        if ca && not cb then ab := false;
        if cb && not ca then ba := false
      done;
      match !ab, !ba with
      | true, true -> Equal
      | true, false -> LeftTighter
      | false, true -> RightTighter
      | false, false -> Incomparable)

let vou_sem_included (a : v_or_uninit) (b : v_or_uninit) : bool =
  let flags_ok =
    (a.vou_flags.v_init || not b.vou_flags.v_init)
    && ((not a.vou_flags.v_esc) || b.vou_flags.v_esc)
  in
  if not flags_ok then false
  else
    match a.vou_val, b.vou_val with
    | VBot, _ -> true
    | _, VTop -> true
    | VTop, _ -> false
    | VZero, VZero -> true
    | VZero, VBot -> false
    | VZero, VInt (lo, hi, r, m) -> gamma_ival_ref (IRange (lo, hi, r, m)) Z.zero
    | VInt _, VBot -> false
    | VInt (Some x, Some y, _, _), VZero -> Z.equal x Z.zero && Z.equal y Z.zero
    | VInt _, VZero -> false
    | VInt (Some x, Some y, _, _), VInt (l2, h2, r2, m2) when Z.equal x y ->
      gamma_ival_ref (IRange (l2, h2, r2, m2)) x
    | VInt (l1, h1, r1, m1), VInt (l2, h2, r2, m2) ->
      let lo_ok =
        match l2, l1 with
        | None, _ -> true
        | Some _, None -> false
        | Some a2, Some a1 -> Z.leq a2 a1
      in
      let hi_ok =
        match h2, h1 with
        | None, _ -> true
        | Some _, None -> false
        | Some b2, Some b1 -> Z.leq b1 b2
      in
      lo_ok && hi_ok && Z.equal (z_emod m1 m2) Z.zero && Z.equal (z_emod r1 m2) r2

let cmp_vou_prec a b =
  let ab = vou_sem_included a b and ba = vou_sem_included b a in
  match ab, ba with
  | true, true -> Equal
  | true, false -> LeftTighter
  | false, true -> RightTighter
  | false, false -> Incomparable

let cmp_vou_opt_prec a b =
  match a, b with
  | None, None -> Equal
  | Some x, Some y -> cmp_vou_prec x y
  | _ -> Incomparable

let cmp_om_prec m1 m2 =
  if not (Z.equal (om_size_ref m1) (om_size_ref m2)) then Incomparable
  else
    let ab = V.om_is_included m1 m2 and ba = V.om_is_included m2 m1 in
    match ab, ba with
    | true, true -> Equal
    | true, false -> LeftTighter
    | false, true -> RightTighter
    | false, false -> Incomparable

let cmp_om_ob_prec a b =
  match a, b with
  | Bottom, Bottom -> Equal
  | Bottom, Value _ -> LeftTighter
  | Value _, Bottom -> RightTighter
  | Value x, Value y -> cmp_om_prec x y

(* ---------- Part 1: Known Frama-C 34.0~beta Bugs (4 live reproducers) ---------- *)

let run_known_bugs () : bug_repro_result list =
  let v0 = V.vou_zero in
  let v1 = V.vou_singleton (z 1) in
  let vff = V.vou_singleton (z 255) in

  (* Bug 1: bug_paste_slice_bottom (offsetmap.ml:2022-2023) *)
  let b1 =
    let val32 = VKnown (z 0, z 31) in
    let dst = V.om_create_isotropic (z 32) v0 in
    let src8 = V.om_create (z 8) v1 (z 8) in
    let fc_out, fc_sound, fc_detail =
      match eval_safe (fun () -> FC.om_paste_slice val32 true src8 (z 8) IBot dst) with
      | Error msg -> ("CRASH(" ^ msg ^ ")", false, msg)
      | Ok Bottom -> ("Bottom", true, "unexpectedly fixed")
      | Ok (Value m) -> (pp_om m, false, "expected Bottom on IBot offsets")
    in
    let v_res = V.om_paste_slice val32 true src8 (z 8) IBot dst in
    let v_inv = V.om_paste_slice VInvalid true V.om_empty (z 0) (IRange (Some (z 0), Some (z 0), z 0, z 1)) dst in
    let v_ok = v_res = Bottom && v_inv = Bottom in
    {
      bug_id = "bug_paste_slice_bottom";
      op = "om_paste_slice";
      description =
        "paste_slice with offsets=Ival.bottom crashes in Frama-C with unhandled Error_Bottom (and Invalid/size=0 returns Value instead of Bottom)";
      framac_out = fc_out;
      framac_sound = fc_sound;
      framac_detail = fc_detail;
      offsetmap_core_out = pp_om_ob v_res;
      offsetmap_core_sound = v_ok;
    }
  in

  (* Bug 2: bug_update_under_overlap (offsetmap.ml:1795, 1878-1889) *)
  let b2 =
    let val72 = VKnown (z 0, z 71) in
    let dst = V.om_create_isotropic (z 72) v0 in
    let offs_ov = IRange (Some (z 0), Some (z 64), z 0, z 4) in
    let fc_out, fc_sound, fc_detail =
      match eval_safe (fun () -> FC.om_update_under true false val72 offs_ov (z 8) v1 (z 200) dst) with
      | Error msg -> ("CRASH(" ^ msg ^ ")", false, msg)
      | Ok Bottom -> ("Bottom", false, "unexpected Bottom")
      | Ok (Value m) ->
        let unchanged = cmp_om_prec m dst = Equal in
        (pp_om m, unchanged,
         if unchanged then "unchanged" else "overwrote [0..71] with topified [--..--] instead of leaving dst unchanged")
    in
    let v_res = V.om_update_under true false val72 offs_ov (z 8) v1 (z 200) dst in
    let v_ok =
      match v_res with
      | Value m -> wf_om_ref m && cmp_om_prec m dst = Equal
      | Bottom -> false
    in
    {
      bug_id = "bug_update_under_overlap";
      op = "om_update_under";
      description =
        "update_under on overlapping offsets [0..64]0%4 size=8 topifies and overwrites dst with [--..--] instead of leaving dst unchanged";
      framac_out = fc_out;
      framac_sound = fc_sound;
      framac_detail = fc_detail;
      offsetmap_core_out = pp_om_ob v_res;
      offsetmap_core_sound = v_ok;
    }
  in

  (* Bug 3: bug_v_or_uninit_widen (cvalue.ml:714-715) *)
  let b3 =
    let w1 = { vou_flags = { v_init = false; v_esc = false }; vou_val = VZero } in
    let w2 = { vou_flags = { v_init = true; v_esc = false }; vou_val = VInt (Some (z 1), Some (z 1), z 0, z 1) } in
    let fc_out, fc_sound, fc_detail =
      match eval_safe (fun () -> FC.vou_widen w1 w2) with
      | Error msg -> ("CRASH(" ^ msg ^ ")", false, msg)
      | Ok w ->
        let ok = V.vou_is_included w1 w && V.vou_is_included w2 w in
        (pp_vou w, ok,
         if ok then "sound" else "V_Or_Uninitialized.widen dropped uninit flag from t1 (is_included t1 w = false)")
    in
    let vw = V.vou_widen w1 w2 in
    let v_ok = wf_vou_ref vw && V.vou_is_included w1 vw && V.vou_is_included w2 vw in
    {
      bug_id = "bug_v_or_uninit_widen";
      op = "vou_widen";
      description =
        "V_Or_Uninitialized.widen (C_uninit_noesc {0}) (C_init_noesc {1}) takes get_flags t2 only and drops t1's uninitialized flag";
      framac_out = fc_out;
      framac_sound = fc_sound;
      framac_detail = fc_detail;
      offsetmap_core_out = pp_vou vw;
      offsetmap_core_sound = v_ok;
    }
  in

  (* Bug 4: bug_update_itv_isotropic (offsetmap.ml:1666, 1683) — newly discovered live soundness bug! *)
  let b4 =
    let val16 = VKnown (z 0, z 15) in
    let m0 = V.om_create_isotropic (z 16) v0 in
    let m1 =
      match V.om_update true true val16 (IRange (Some (z 4), Some (z 4), z 0, z 1)) (z 8) vff (z 200) m0 with
      | Value m -> m
      | Bottom -> assert false
    in
    (* Weak add of 8-bit isotropic {0} over [0..15]: concrete write at offset 0 overwrites bits [4..7]
       with 0 while keeping [8..11]=0xF, so reading 8 bits at offset 4 yields 240 (0xF0)! *)
    let v240 = V.vou_singleton (z 240) in
    let fc_out, fc_sound, fc_detail =
      match eval_safe (fun () ->
        let m_fc = FC.om_add false (z 0) (z 15) (z 0) (z 8) v0 m1 in
        let r4 = FC.om_find true true val16 (IRange (Some (z 4), Some (z 4), z 0, z 1)) (z 8) m_fc in
        (m_fc, r4))
      with
      | Error msg -> ("CRASH(" ^ msg ^ ")", false, msg)
      | Ok (_m_fc, r4) ->
        let ok = V.vou_is_included v240 r4 in
        (pp_vou r4, ok,
         if ok then "sound"
         else
           Printf.sprintf
             "update_itv_with_rem off-by-one/isotropic shortcut yields %s at offset 4, unsoundly dropping 240 (0xF0)"
             (pp_vou r4))
    in
    let m_v = V.om_add false (z 0) (z 15) (z 0) (z 8) v0 m1 in
    let r4_v = V.om_find true true val16 (IRange (Some (z 4), Some (z 4), z 0, z 1)) (z 8) m_v in
    let v_ok = wf_om_ref m_v && wf_vou_ref r4_v && V.vou_is_included v240 r4_v in
    {
      bug_id = "bug_update_itv_isotropic";
      op = "om_add";
      description =
        "update_itv_with_rem (offsetmap.ml:1666,1683) computes off-by-one new_node_size and skips topification on weak isotropic write over [4..11]->{255}, dropping 240 (0xF0)";
      framac_out = fc_out;
      framac_sound = fc_sound;
      framac_detail = fc_detail;
      offsetmap_core_out = pp_vou r4_v;
      offsetmap_core_sound = v_ok;
    }
  in
  [ b1; b2; b3; b4 ]

(* ---------- Part 2: Sweep generators & 66-op differential suites ---------- *)

let rand_itv () =
  match rng_int 10 with
  | 0 -> IItvBot
  | 1 -> IItvTop
  | _ ->
    let k = rng_range 1 4 in
    let rec mk n acc =
      if n = 0 then acc
      else
        let a = rng_range (-16) 40 in
        let b = a + rng_range 0 12 in
        mk (n - 1) ((z a, z b) :: acc)
    in
    V.itv_inject_list (mk k [])

let canonical_itvs =
  [|
    IItvBot;
    IItvTop;
    V.itv_inject_bounds (z 0) (z 0);
    V.itv_inject_bounds (z 0) (z 7);
    V.itv_inject_bounds (z 8) (z 15);
    V.itv_inject_bounds (z (-10)) (z (-2));
    V.itv_inject_list [ (z 0, z 3); (z 6, z 9) ];
    V.itv_inject_list [ (z 0, z 5); (z 10, z 15); (z 20, z 25) ];
    V.itv_inject_list [ (z (-5), z 0); (z 4, z 12) ];
    V.itv_inject_bounds (z 20) (z 30);
  |]

let rand_ival () =
  match rng_int 10 with
  | 0 -> IBot
  | 1 ->
    let x = rng_range (-16) 64 in
    IRange (Some (z x), Some (z x), z 0, z 1)
  | 2 ->
    let m = pick [| 1; 2; 4; 8; 16 |] in
    let r = rng_int m in
    IRange (None, None, z r, z m)
  | _ ->
    let m = pick [| 1; 2; 3; 4; 8; 12; 16 |] in
    let r = rng_int m in
    let a = z_round_up (z (rng_range (-16) 48)) (z r) (z m) in
    let span = rng_range 0 8 in
    let b = Z.add a (Z.mul (z span) (z m)) in
    (match rng_int 6 with
    | 0 -> IRange (None, Some b, z r, z m)
    | 1 -> IRange (Some a, None, z r, z m)
    | _ -> IRange (Some a, Some b, z r, z m))

let run_int_intervals_suite () =
  let pts = List.init 81 (fun i -> z (i - 20)) in
  let check_itv_exact ~op expected_fn v_th fc_th =
    run_case ~op ~check_wf:wf_itv_ref
      ~check_sound:(fun out ->
        let bad = List.find_opt (fun p -> gamma_itv_ref out p <> expected_fn p) pts in
        Option.map (fun p -> Printf.sprintf "point %s mismatch in %s" (Z.to_string p) (pp_itv out)) bad)
      ~cmp_prec:cmp_itv_prec v_th fc_th
  in

  (* 1. itv_bottom, 2. itv_top *)
  check_itv_exact ~op:"itv_bottom" (fun _ -> false) (fun () -> V.itv_bottom) (fun () -> FC.itv_bottom);
  check_itv_exact ~op:"itv_top" (fun _ -> true) (fun () -> V.itv_top) (fun () -> FC.itv_top);

  (* 3-5. is_top, is_bottom, mem, project_singleton *)
  let pool = Array.append canonical_itvs (Array.init random_cases (fun _ -> rand_itv ())) in
  Array.iter
    (fun s ->
      run_case ~op:"itv_is_top" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b -> if b = (s = IItvTop) then None else Some "wrong is_top")
        ~cmp_prec:cmp_bool_eq (fun () -> V.itv_is_top s) (fun () -> FC.itv_is_top s);
      run_case ~op:"itv_is_bottom" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b -> if b = (s = IItvBot) then None else Some "wrong is_bottom")
        ~cmp_prec:cmp_bool_eq (fun () -> V.itv_is_bottom s) (fun () -> FC.itv_is_bottom s);
      let p = z (rng_range (-20) 50) in
      run_case ~op:"itv_mem" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b -> if b = gamma_itv_ref s p then None else Some "wrong mem")
        ~cmp_prec:cmp_bool_eq (fun () -> V.itv_mem p s) (fun () -> FC.itv_mem p s);
      run_case ~op:"itv_project_singleton" ~check_wf:(fun _ -> true)
        ~check_sound:(fun res ->
          let exp = match s with IItvList [ pair ] -> Some pair | _ -> None in
          if Option.equal (fun (a, b) (c, d) -> Z.equal a c && Z.equal b d) res exp then None
          else Some "wrong project_singleton")
        ~cmp_prec:cmp_opt_zpair
        (fun () -> V.itv_project_singleton s)
        (fun () -> FC.itv_project_singleton s))
    pool;

  (* 6-7. inject_bounds, inject_list *)
  for i = 0 to random_cases do
    let a = z (if i = 0 then 5 else rng_range (-20) 40) in
    let b = z (if i = 0 then 2 else rng_range (-20) 40) in
    check_itv_exact ~op:"itv_inject_bounds"
      (fun p -> Z.leq a b && Z.leq a p && Z.leq p b)
      (fun () -> V.itv_inject_bounds a b)
      (fun () -> FC.itv_inject_bounds a b);
    let k = rng_range 0 4 in
    let l = List.init k (fun _ ->
      let x = rng_range (-15) 35 in
      let y = x + rng_range (-2) 10 in
      (z x, z y))
    in
    check_itv_exact ~op:"itv_inject_list"
      (fun p -> List.exists (fun (x, y) -> Z.leq x y && Z.leq x p && Z.leq p y) l)
      (fun () -> V.itv_inject_list l)
      (fun () -> FC.itv_inject_list l)
  done;

  (* 8-12. is_included, intersects, join, narrow, diff *)
  for i = 0 to Array.length canonical_itvs - 1 do
    for j = 0 to Array.length canonical_itvs - 1 do
      let a = canonical_itvs.(i) and b = canonical_itvs.(j) in
      let exact_incl =
        match a, b with
        | IItvBot, _ | _, IItvTop -> true
        | IItvTop, _ | _, IItvBot -> false
        | _ -> List.for_all (fun p -> (not (gamma_itv_ref a p)) || gamma_itv_ref b p) pts
      in
      let exact_inter =
        match a, b with
        | IItvBot, _ | _, IItvBot -> false
        | IItvTop, _ | _, IItvTop -> true
        | _ -> List.exists (fun p -> gamma_itv_ref a p && gamma_itv_ref b p) pts
      in
      run_case ~op:"itv_is_included" ~check_wf:(fun _ -> true)
        ~check_sound:(fun r -> if r = exact_incl then None else Some "wrong is_included")
        ~cmp_prec:cmp_bool_eq (fun () -> V.itv_is_included a b) (fun () -> FC.itv_is_included a b);
      run_case ~op:"itv_intersects" ~check_wf:(fun _ -> true)
        ~check_sound:(fun r -> if r = exact_inter then None else Some "wrong intersects")
        ~cmp_prec:cmp_bool_eq (fun () -> V.itv_intersects a b) (fun () -> FC.itv_intersects a b);
      check_itv_exact ~op:"itv_join"
        (fun p -> gamma_itv_ref a p || gamma_itv_ref b p)
        (fun () -> V.itv_join a b) (fun () -> FC.itv_join a b);
      check_itv_exact ~op:"itv_narrow"
        (fun p -> gamma_itv_ref a p && gamma_itv_ref b p)
        (fun () -> V.itv_narrow a b) (fun () -> FC.itv_narrow a b);
      run_case ~op:"itv_diff" ~check_wf:wf_itv_ref
        ~check_sound:(fun out ->
          let bad =
            List.find_opt
              (fun p ->
                let need = gamma_itv_ref a p && not (gamma_itv_ref b p) in
                need && not (gamma_itv_ref out p))
              pts
          in
          Option.map (fun p -> Printf.sprintf "diff dropped %s" (Z.to_string p)) bad)
        ~cmp_prec:cmp_itv_prec (fun () -> V.itv_diff a b) (fun () -> FC.itv_diff a b)
    done
  done;
  for _ = 1 to random_cases do
    let a = rand_itv () and b = rand_itv () in
    run_case ~op:"itv_is_included" ~check_wf:(fun _ -> true) ~check_sound:(fun _ -> None)
      ~cmp_prec:cmp_bool_eq (fun () -> V.itv_is_included a b) (fun () -> FC.itv_is_included a b);
    run_case ~op:"itv_intersects" ~check_wf:(fun _ -> true) ~check_sound:(fun _ -> None)
      ~cmp_prec:cmp_bool_eq (fun () -> V.itv_intersects a b) (fun () -> FC.itv_intersects a b);
    run_case ~op:"itv_join" ~check_wf:wf_itv_ref
      ~check_sound:(fun out ->
        if List.exists (fun p -> (gamma_itv_ref a p || gamma_itv_ref b p) && not (gamma_itv_ref out p)) pts then
          Some "join dropped point"
        else None)
      ~cmp_prec:cmp_itv_prec (fun () -> V.itv_join a b) (fun () -> FC.itv_join a b);
    run_case ~op:"itv_narrow" ~check_wf:wf_itv_ref
      ~check_sound:(fun out ->
        if List.exists (fun p -> gamma_itv_ref a p && gamma_itv_ref b p && not (gamma_itv_ref out p)) pts then
          Some "narrow dropped point"
        else None)
      ~cmp_prec:cmp_itv_prec (fun () -> V.itv_narrow a b) (fun () -> FC.itv_narrow a b);
    run_case ~op:"itv_diff" ~check_wf:wf_itv_ref
      ~check_sound:(fun out ->
        if List.exists (fun p -> gamma_itv_ref a p && not (gamma_itv_ref b p) && not (gamma_itv_ref out p)) pts then
          Some "diff dropped point"
        else None)
      ~cmp_prec:cmp_itv_prec (fun () -> V.itv_diff a b) (fun () -> FC.itv_diff a b)
  done;

  (* 14-15. from_ival_size, from_ival_size_under *)
  for _ = 1 to random_cases do
    let iv = rand_ival () in
    let sz = z (pick [| 0; 1; 4; 8; 16 |]) in
    run_case ~op:"itv_from_ival_size" ~check_wf:wf_itv_ref
      ~check_sound:(fun out ->
        if Z.leq sz Z.zero then None
        else
          let bad = ref None in
          List.iter
            (fun o ->
              if !bad = None && gamma_ival_ref iv o then
                for k = 0 to Z.to_int sz - 1 do
                  let p = Z.add o (z k) in
                  if not (gamma_itv_ref out p) then
                    bad := Some (Printf.sprintf "missed bit %s from offset %s" (Z.to_string p) (Z.to_string o))
                done)
            pts;
          !bad)
      ~cmp_prec:cmp_itv_prec
      (fun () -> V.itv_from_ival_size iv sz)
      (fun () -> FC.itv_from_ival_size iv sz);
    run_case ~op:"itv_from_ival_size_under" ~check_wf:wf_itv_ref
      ~check_sound:(fun out ->
        if out = IItvTop then Some "under-approx returned Top"
        else if Z.leq sz Z.zero then (if out = IItvBot then None else Some "non-bottom for size<=0")
        else
          let bad =
            List.find_opt
              (fun p ->
                gamma_itv_ref out p
                && not
                     (let ok = ref false in
                      for k = 0 to Z.to_int sz - 1 do
                        if gamma_ival_ref iv (Z.sub p (z k)) then ok := true
                      done;
                      !ok))
              pts
          in
          Option.map (fun p -> Printf.sprintf "under-approx spuriously included %s" (Z.to_string p)) bad)
      ~cmp_prec:cmp_itv_prec
      (fun () -> V.itv_from_ival_size_under iv sz)
      (fun () -> FC.itv_from_ival_size_under iv sz)
  done

let run_tr_offset_suite () =
  let validities =
    [|
      VInvalid;
      VEmpty;
      VKnown (z 0, z 7);
      VKnown (z 0, z 31);
      VKnown (z 0, z 63);
      VKnown (z 8, z 39);
      VUnknown (z 0, z (-1), z 31);
      VUnknown (z 0, z 15, z 63);
      VVariable (false, z (-1), z 31);
      VVariable (false, z 15, z 63);
      VVariable (true, z (-1), z 63);
      VVariable (true, z 7, z 127);
    |]
  in
  Array.iter
    (fun v ->
      run_case ~op:"is_weak_validity" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b ->
          let exp = match v with VVariable (w, _, _) -> w | _ -> false in
          if b = exp then None else Some "wrong is_weak_validity")
        ~cmp_prec:cmp_bool_eq
        (fun () -> V.is_weak_validity v)
        (fun () -> FC.is_weak_validity v);
      run_case ~op:"size_from_validity"
        ~check_wf:(function Bottom -> true | Value sz -> Z.geq sz Z.zero)
        ~check_sound:(fun res ->
          match v, res with
          | VInvalid, Bottom -> None
          | VEmpty, Value sz when Z.equal sz Z.zero -> None
          | (VKnown (_, hi) | VUnknown (_, _, hi)), Value sz when Z.equal sz (Z.succ hi) -> None
          | VVariable (_, _, hi), Value sz when Z.geq sz (Z.succ hi) -> None
          | _ -> Some "wrong size_from_validity")
        ~cmp_prec:(fun a b ->
          match a, b with
          | Bottom, Bottom -> Equal
          | Value x, Value y ->
            let c = Z.compare x y in
            if c = 0 then Equal else if c < 0 then LeftTighter else RightTighter
          | _ -> Incomparable)
        (fun () -> V.size_from_validity v)
        (fun () -> FC.size_from_validity v))
    validities;

  let sizes = [| 0; 1; 4; 8; 16; 32 |] in
  for _ = 1 to random_cases + 50 do
    let validity = pick validities in
    let sz = z (pick sizes) in
    let iv = rand_ival () in
    run_case ~op:"trim_by_validity" ~check_wf:(wf_tr_ref sz validity)
      ~check_sound:(fun tr ->
        match validity_bounds_ref validity with
        | None -> if tr = TrInvalid then None else Some ("expected TrInvalid, got " ^ pp_tr tr)
        | Some (vmin, vmax) ->
          if Z.leq sz Z.zero then
            if tr = TrInvalid then None else Some ("expected TrInvalid for size<=0, got " ^ pp_tr tr)
          else
            let bad = ref None in
            for o = Z.to_int vmin to Z.to_int vmax do
              let oz = z o in
              if !bad = None && gamma_ival_ref iv oz && valid_access_ref validity oz sz then
                if not (tr_covers_ref sz tr oz) then
                  bad := Some (Printf.sprintf "dropped valid offset %d in %s" o (pp_tr tr))
            done;
            !bad)
      ~cmp_prec:(cmp_tr_prec sz validity)
      (fun () -> V.trim_by_validity iv sz validity)
      (fun () -> FC.trim_by_validity iv sz validity)
  done

let canonical_vous =
  let mk i e s = { vou_flags = { v_init = i; v_esc = e }; vou_val = s } in
  [|
    mk true false VBot;
    mk false false VBot;
    mk true true VBot;
    mk false true VBot;
    mk true false VZero;
    mk false false VZero;
    mk true true VZero;
    mk false true VZero;
    mk true false VTop;
    mk false true VTop;
    mk true false (VInt (Some (z 1), Some (z 1), z 0, z 1));
    mk true false (VInt (Some (z (-1)), Some (z (-1)), z 0, z 1));
    mk true false (VInt (Some (z 255), Some (z 255), z 0, z 1));
    mk true false (VInt (Some (z 0), Some (z 15), z 0, z 1));
    mk true false (VInt (Some (z 2), Some (z 14), z 2, z 4));
    mk false false (VInt (Some (z 1), Some (z 7), z 1, z 2));
    mk true true (VInt (Some (z (-8)), Some (z 8), z 0, z 2));
    mk false true (VInt (Some (z 0), Some (z 255), z 0, z 1));
    mk true false (VInt (Some (z 0x1234), Some (z 0x1234), z 0, z 1));
    mk true false (VInt (None, Some (z 10), z 0, z 2));
    mk true false (VInt (Some (z 0), None, z 0, z 4));
  |]

let rand_vou () =
  let v_init = rng_bool () in
  let v_esc = rng_bool () in
  let vou_val =
    match rng_int 10 with
    | 0 -> VBot
    | 1 -> VZero
    | 2 -> VTop
    | _ ->
      (match rand_ival () with
      | IBot -> VBot
      | IRange (Some a, Some b, _, _) when Z.equal a Z.zero && Z.equal b Z.zero -> VZero
      | IRange (None, None, _, m) when Z.equal m Z.one -> VTop
      | IRange (lo, hi, r, m) -> VInt (lo, hi, r, m))
  in
  { vou_flags = { v_init; v_esc }; vou_val }

let sample_ints_of_vou v =
  match v.vou_val with
  | VBot -> []
  | VZero -> [ Z.zero ]
  | VTop -> [ z (-128); z (-1); z 0; z 1; z 42; z 255; z 0x1234 ]
  | VInt (lo, hi, r, m) ->
    let acc = ref [] in
    let add x = if gamma_vou_int_ref v x then acc := x :: !acc in
    (match lo, hi with
    | Some a, Some b ->
      add a;
      add b;
      add (Z.add a m);
      add (Z.sub b m);
      let mid = z_round_up (Z.div (Z.add a b) (z 2)) r m in
      add mid
    | Some a, None ->
      add a;
      add (Z.add a m);
      add (Z.add a (Z.mul (z 5) m))
    | None, Some b ->
      add b;
      add (Z.sub b m);
      add (Z.sub b (Z.mul (z 5) m))
    | None, None ->
      add r;
      add (Z.add r m);
      add (Z.sub r m));
    List.sort_uniq Z.compare !acc

let run_vou_suite () =
  (* 1-6. Constants & constructors *)
  run_case ~op:"vou_bottom" ~check_wf:wf_vou_ref
    ~check_sound:(fun v -> if v.vou_flags.v_init && not v.vou_flags.v_esc && v.vou_val = VBot then None else Some "bad bottom")
    ~cmp_prec:cmp_vou_prec (fun () -> V.vou_bottom) (fun () -> FC.vou_bottom);
  run_case ~op:"vou_uninitialized" ~check_wf:wf_vou_ref
    ~check_sound:(fun v -> if not v.vou_flags.v_init && not v.vou_flags.v_esc && v.vou_val = VBot then None else Some "bad uninit")
    ~cmp_prec:cmp_vou_prec (fun () -> V.vou_uninitialized) (fun () -> FC.vou_uninitialized);
  run_case ~op:"vou_zero" ~check_wf:wf_vou_ref
    ~check_sound:(fun v -> if v.vou_flags.v_init && not v.vou_flags.v_esc && v.vou_val = VZero then None else Some "bad zero")
    ~cmp_prec:cmp_vou_prec (fun () -> V.vou_zero) (fun () -> FC.vou_zero);
  run_case ~op:"vou_top" ~check_wf:wf_vou_ref
    ~check_sound:(fun v -> if not v.vou_flags.v_init && v.vou_flags.v_esc && v.vou_val = VTop then None else Some "bad top")
    ~cmp_prec:cmp_vou_prec (fun () -> V.vou_top) (fun () -> FC.vou_top);
  run_case ~op:"vou_merge_neutral_element" ~check_wf:wf_vou_ref
    ~check_sound:(fun v -> if v.vou_flags.v_init && not v.vou_flags.v_esc && v.vou_val = VZero then None else Some "bad neutral")
    ~cmp_prec:cmp_vou_prec (fun () -> V.vou_merge_neutral_element) (fun () -> FC.vou_merge_neutral_element);

  List.iter
    (fun n ->
      run_case ~op:"vou_singleton" ~check_wf:wf_vou_ref
        ~check_sound:(fun v -> if gamma_vou_int_ref v n then None else Some "singleton dropped n")
        ~cmp_prec:cmp_vou_prec (fun () -> V.vou_singleton n) (fun () -> FC.vou_singleton n))
    [ z (-128); z (-1); z 0; z 1; z 42; z 255; z 65535; z 0x12345678 ];

  for _ = 1 to 60 do
    let iv = rand_ival () in
    run_case ~op:"vou_of_ival" ~check_wf:wf_vou_ref
      ~check_sound:(fun v ->
        let pts = sample_ints_of_vou { vou_flags = { v_init = true; v_esc = false };
          vou_val = (match iv with IBot -> VBot | IRange (a, b, r, m) -> VInt (a, b, r, m)) } in
        if List.for_all (gamma_vou_int_ref v) pts then None else Some "of_ival dropped point")
      ~cmp_prec:cmp_vou_prec (fun () -> V.vou_of_ival iv) (fun () -> FC.vou_of_ival iv)
  done;

  (* Unary predicates & transformers *)
  let pool = Array.append canonical_vous (Array.init random_cases (fun _ -> rand_vou ())) in
  Array.iter
    (fun v ->
      run_case ~op:"vou_is_bottom" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b ->
          let exp = v.vou_flags.v_init && not v.vou_flags.v_esc && v.vou_val = VBot in
          if b = exp then None else Some "wrong is_bottom")
        ~cmp_prec:cmp_bool_eq (fun () -> V.vou_is_bottom v) (fun () -> FC.vou_is_bottom v);
      run_case ~op:"vou_is_isotropic" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b -> if b = vou_is_iso_ref v then None else Some "wrong is_isotropic")
        ~cmp_prec:cmp_bool_eq (fun () -> V.vou_is_isotropic v) (fun () -> FC.vou_is_isotropic v);
      run_case ~op:"vou_topify" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          if not (vou_is_iso_ref out) then Some "topify not isotropic"
          else if not (V.vou_is_included v out) then Some "topify dropped v"
          else None)
        ~cmp_prec:cmp_vou_prec (fun () -> V.vou_topify v) (fun () -> FC.vou_topify v);
      let sz = z (pick [| 1; 8; 16; 32 |]) in
      run_case ~op:"vou_anisotropic_cast" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          let pts = sample_ints_of_vou v in
          if List.for_all (fun n -> gamma_v_ref true (Z.to_int sz) out (cword_of_z true (Z.to_int sz) n)) pts
          then None else Some "anisotropic_cast dropped concrete word")
        ~cmp_prec:cmp_vou_prec
        (fun () -> V.vou_anisotropic_cast sz v)
        (fun () -> FC.vou_anisotropic_cast sz v);
      run_case ~op:"vou_cardinal_zero_or_one" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b ->
          if b then
            let pts = sample_ints_of_vou v in
            let extra = (if not v.vou_flags.v_init then 1 else 0) + (if v.vou_flags.v_esc then 1 else 0) in
            if List.length pts + extra > 1 then Some "cardinal_zero_or_one true on >=2 values" else None
          else None)
        ~cmp_prec:cmp_bool_eq
        (fun () -> V.vou_cardinal_zero_or_one v)
        (fun () -> FC.vou_cardinal_zero_or_one v);
      List.iter
        (fun flag ->
          run_case ~op:"vou_reduce_by_initializedness" ~check_wf:wf_vou_ref
            ~check_sound:(fun out ->
              if flag then
                let pts = sample_ints_of_vou v in
                if List.for_all (gamma_vou_int_ref out) pts then None else Some "dropped init value"
              else if (not v.vou_flags.v_init) && out.vou_flags.v_init then Some "dropped uninit"
              else None)
            ~cmp_prec:cmp_vou_prec
            (fun () -> V.vou_reduce_by_initializedness flag v)
            (fun () -> FC.vou_reduce_by_initializedness flag v);
          run_case ~op:"vou_reduce_by_danglingness" ~check_wf:wf_vou_ref
            ~check_sound:(fun out ->
              if not flag then
                let pts = sample_ints_of_vou v in
                if List.for_all (gamma_vou_int_ref out) pts then None else Some "dropped non-esc value"
              else if v.vou_flags.v_esc && not out.vou_flags.v_esc then Some "dropped esc"
              else None)
            ~cmp_prec:cmp_vou_prec
            (fun () -> V.vou_reduce_by_danglingness flag v)
            (fun () -> FC.vou_reduce_by_danglingness flag v))
        [ true; false ];
      run_case ~op:"vou_remove_indeterminateness" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          let pts = sample_ints_of_vou v in
          if not out.vou_flags.v_init || out.vou_flags.v_esc then Some "still indeterminate"
          else if List.for_all (gamma_vou_int_ref out) pts then None
          else Some "dropped concrete int")
        ~cmp_prec:cmp_vou_prec
        (fun () -> V.vou_remove_indeterminateness v)
        (fun () -> FC.vou_remove_indeterminateness v);

      (* extract_bits (LE, matching Frama-C host little-endian) *)
      let esz = pick [| 8; 16; 32 |] in
      let st = rng_range 0 (esz - 1) in
      let sp = rng_range st (esz - 1) in
      let w = sp - st + 1 in
      run_case ~op:"vou_extract_bits" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          let pts = sample_ints_of_vou v in
          let bad =
            List.find_opt
              (fun n ->
                let ext = Z.logand (Z.shift_right n st) (z_mask w) in
                not (gamma_v_ref true w out (cword_of_z true w ext)))
              pts
          in
          Option.map (fun n -> Printf.sprintf "extract_bits dropped n=%s" (Z.to_string n)) bad)
        ~cmp_prec:cmp_vou_prec
        (fun () -> V.vou_extract_bits true (z st) (z sp) (z esz) v)
        (fun () -> FC.vou_extract_bits true (z st) (z sp) (z esz) v);

      (* shift_bits (for non-negative extracted bit-words matching Frama-C restrict_topint_to_size) *)
      let sh = pick [| 0; 1; 4; 8; 16 |] in
      run_case ~op:"vou_shift_bits" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          let pts = List.filter (fun n -> Z.geq n Z.zero) (sample_ints_of_vou v) in
          let bad =
            List.find_opt (fun n -> not (gamma_vou_int_ref out (Z.shift_left n sh))) pts
          in
          Option.map (fun n -> Printf.sprintf "shift_bits dropped n=%s<<%d" (Z.to_string n) sh) bad)
        ~cmp_prec:cmp_vou_prec
        (fun () -> V.vou_shift_bits (z sh) v)
        (fun () -> FC.vou_shift_bits (z sh) v))
    pool;

  (* Binary V_Or_Uninitialized ops: is_included, join, narrow, narrow_reinterpret, widen, merge_distinct_bits *)
  let pairs =
    let l = ref [] in
    for i = 0 to Array.length canonical_vous - 1 do
      for j = 0 to Array.length canonical_vous - 1 do
        if (i + j) mod 3 = 0 || i < 6 || j < 6 then l := (canonical_vous.(i), canonical_vous.(j)) :: !l
      done
    done;
    for _ = 1 to random_cases do
      l := (rand_vou (), rand_vou ()) :: !l
    done;
    List.rev !l
  in
  List.iter
    (fun (v1, v2) ->
      let pts1 = sample_ints_of_vou v1 and pts2 = sample_ints_of_vou v2 in
      run_case ~op:"vou_is_included" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b ->
          if b then
            if (not v1.vou_flags.v_init && v2.vou_flags.v_init)
               || (v1.vou_flags.v_esc && not v2.vou_flags.v_esc)
               || List.exists (fun n -> not (gamma_vou_int_ref v2 n)) pts1
            then Some "unsound is_included=true"
            else None
          else None)
        ~cmp_prec:cmp_bool_eq (fun () -> V.vou_is_included v1 v2) (fun () -> FC.vou_is_included v1 v2);
      run_case ~op:"vou_join" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          if not (vou_sem_included v1 out && vou_sem_included v2 out) then Some "join dropped operand"
          else None)
        ~cmp_prec:cmp_vou_prec (fun () -> V.vou_join v1 v2) (fun () -> FC.vou_join v1 v2);
      run_case ~op:"vou_narrow" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          let common = List.filter (gamma_vou_int_ref v2) pts1 in
          if ((not v1.vou_flags.v_init) && (not v2.vou_flags.v_init) && out.vou_flags.v_init)
             || (v1.vou_flags.v_esc && v2.vou_flags.v_esc && not out.vou_flags.v_esc)
             || List.exists (fun n -> not (gamma_vou_int_ref out n)) common
          then Some "narrow dropped common value"
          else None)
        ~cmp_prec:cmp_vou_prec (fun () -> V.vou_narrow v1 v2) (fun () -> FC.vou_narrow v1 v2);
      let w = pick [| 8; 16 |] in
      run_case ~op:"vou_narrow_reinterpret" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          let bad =
            List.find_opt
              (fun n ->
                let cw = cword_of_z true w n in
                gamma_v_ref true w v1 cw && gamma_v_ref true w v2 cw && not (gamma_v_ref true w out cw))
              (pts1 @ pts2)
          in
          Option.map (fun n -> Printf.sprintf "narrow_reinterpret dropped n=%s" (Z.to_string n)) bad)
        ~cmp_prec:cmp_vou_prec
        (fun () -> V.vou_narrow_reinterpret true (z w) v1 v2)
        (fun () -> FC.vou_narrow_reinterpret true (z w) v1 v2);
      run_case ~op:"vou_widen" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          if not (vou_sem_included v1 out && vou_sem_included v2 out) then
            Some (Printf.sprintf "widen(%s, %s) -> %s violates join <= widen" (pp_vou v1) (pp_vou v2) (pp_vou out))
          else None)
        ~cmp_prec:cmp_vou_prec (fun () -> V.vou_widen v1 v2) (fun () -> FC.vou_widen v1 v2);

      (* merge_distinct_bits on disjoint low/high 4-bit nibbles *)
      let lo_v = V.vou_extract_bits true (z 0) (z 3) (z 8) v1 in
      let hi_v = V.vou_shift_bits (z 4) (V.vou_extract_bits true (z 0) (z 3) (z 8) v2) in
      List.iter
        (fun cb ->
          run_case ~op:"vou_merge_distinct_bits" ~check_wf:wf_vou_ref
            ~check_sound:(fun out ->
              let p1 = sample_ints_of_vou lo_v and p2 = sample_ints_of_vou hi_v in
              let bad = ref None in
              List.iter
                (fun x ->
                  List.iter
                    (fun y ->
                      if !bad = None && Z.equal (Z.logand x y) Z.zero then
                        if not (gamma_vou_int_ref out (Z.logor x y)) then
                          bad := Some (Printf.sprintf "dropped %s|%s" (Z.to_string x) (Z.to_string y)))
                    p2)
                p1;
              !bad)
            ~cmp_prec:cmp_vou_prec
            (fun () -> V.vou_merge_distinct_bits cb lo_v hi_v)
            (fun () -> FC.vou_merge_distinct_bits cb lo_v hi_v))
        [ true; false ])
    pairs

(* ---------- Part 3: Offsetmap (25 ops) differential suite ---------- *)

let mk_conc_mem_and_om (size_bits : int) : cbit array * offsetmap =
  let mem =
    Array.init size_bits (fun _ ->
      match rng_int 12 with
      | 0 -> CB_uninit
      | 1 -> CB_esc
      | _ -> CB_bit (rng_bool ()))
  in
  let val_all = VKnown (z 0, z (size_bits - 1)) in
  let m = ref (V.om_create_isotropic (z size_bits) V.vou_zero) in
  let i = ref 0 in
  while !i < size_bits do
    let w = min (pick [| 1; 4; 8; 16 |]) (size_bits - !i) in
    let cw = Array.sub mem !i w in
    let vou =
      if Array.for_all (( = ) CB_uninit) cw then V.vou_uninitialized
      else if Array.for_all (( = ) CB_esc) cw then
        { vou_flags = { v_init = true; v_esc = true }; vou_val = VBot }
      else
        match cword_to_z_opt true cw with
        | Some u -> V.vou_singleton u
        | None ->
          { vou_flags = { v_init = not (cword_has_uninit cw); v_esc = cword_has_esc cw };
            vou_val = VTop }
    in
    (match V.om_update true true val_all (IRange (Some (z !i), Some (z !i), z 0, z 1)) (z w) vou (z 200) !m with
    | Value m' -> m := m'
    | Bottom -> assert false);
    i := !i + w
  done;
  (mem, !m)

let read_mem_word (mem : cbit array) off w = Array.sub mem off w

let write_mem_word (mem : cbit array) off cw =
  let out = Array.copy mem in
  Array.blit cw 0 out off (Array.length cw);
  out

let run_offsetmap_suite () =
  let v0 = V.vou_zero in
  let v1 = V.vou_singleton (z 1) in
  let vff = V.vou_singleton (z 255) in
  let vtop = V.vou_top in
  let vun = V.vou_uninitialized in

  (* 1. om_empty *)
  run_case ~op:"om_empty" ~check_wf:wf_om_ref
    ~check_sound:(fun m -> if m = [] then None else Some "om_empty non-empty")
    ~cmp_prec:cmp_om_prec (fun () -> V.om_empty) (fun () -> FC.om_empty);

  (* 2-3. om_create, om_create_isotropic *)
  let create_cases =
    [ (8, v0, 8); (16, v1, 8); (32, vff, 8); (32, v1, 16); (64, v0, 1); (16, vun, 1); (16, vtop, 1);
      (24, V.vou_singleton (z 0x1234), 16) ]
  in
  List.iter
    (fun (sz, v, szv) ->
      run_case ~op:"om_create" ~check_wf:wf_om_ref
        ~check_sound:(fun m ->
          if not (Z.equal (om_size_ref m) (z sz)) then Some "wrong size" else None)
        ~cmp_prec:cmp_om_prec
        (fun () -> V.om_create (z sz) v (z szv))
        (fun () -> FC.om_create (z sz) v (z szv)))
    create_cases;

  List.iter
    (fun (sz, v) ->
      run_case ~op:"om_create_isotropic" ~check_wf:wf_om_ref
        ~check_sound:(fun m ->
          if not (Z.equal (om_size_ref m) (z sz)) then Some "wrong size" else None)
        ~cmp_prec:cmp_om_prec
        (fun () -> V.om_create_isotropic (z sz) v)
        (fun () -> FC.om_create_isotropic (z sz) v))
    [ (8, v0); (16, v0); (32, vun); (64, vtop); (16, V.vou_bottom) ];

  (* Shape & unary ops on diverse offsetmaps *)
  let sample_oms =
    let l = ref [ V.om_empty; V.om_create (z 8) v1 (z 8); V.om_create_isotropic (z 32) v0; V.om_create_isotropic (z 16) vun ] in
    for _ = 1 to 60 do
      let sz = pick [| 8; 16; 32; 64 |] in
      let _, m1 = mk_conc_mem_and_om sz in
      let _, m2 = mk_conc_mem_and_om sz in
      l := m1 :: V.om_join m1 m2 :: !l
    done;
    List.rev !l
  in
  List.iter
    (fun m ->
      run_case ~op:"om_size" ~check_wf:(fun _ -> true)
        ~check_sound:(fun sz -> if Z.equal sz (om_size_ref m) then None else Some "wrong om_size")
        ~cmp_prec:(fun a b -> if Z.equal a b then Equal else Incomparable)
        (fun () -> V.om_size m) (fun () -> FC.om_size m);
      run_case ~op:"om_bounds" ~check_wf:(fun _ -> true)
        ~check_sound:(fun res ->
          let exp =
            let sz = om_size_ref m in
            if Z.equal sz Z.zero then None else Some (Z.zero, Z.pred sz)
          in
          if cmp_opt_zpair res exp = Equal then None else Some "wrong om_bounds")
        ~cmp_prec:cmp_opt_zpair
        (fun () -> V.om_bounds m) (fun () -> FC.om_bounds m);
      run_case ~op:"om_is_single_interval" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b -> if b = (List.length m = 1) then None else Some "wrong is_single_interval")
        ~cmp_prec:cmp_bool_eq
        (fun () -> V.om_is_single_interval m) (fun () -> FC.om_is_single_interval m);
      run_case ~op:"om_single_interval_value"
        ~check_wf:(function None -> true | Some v -> wf_vou_ref v)
        ~check_sound:(fun res ->
          match m, res with
          | [ s ], Some v when vou_eq_ref s.sl_val v -> None
          | [], None -> None
          | _ :: _ :: _, None -> None
          | s :: tl, Some v ->
            if List.for_all (fun s' -> vou_eq_ref s'.sl_val v && vou_eq_ref s.sl_val v) tl then None
            else Some "single_interval_value disagreed with multi-value map"
          | _ -> Some "wrong single_interval_value")
        ~cmp_prec:cmp_vou_opt_prec
        (fun () -> V.om_single_interval_value m) (fun () -> FC.om_single_interval_value m);
      let tv = pick [| v0; v1; vun; vtop |] in
      run_case ~op:"om_is_same_value" ~check_wf:(fun _ -> true)
        ~check_sound:(fun b ->
          let exp = match m with [] -> true | [ s ] -> vou_eq_ref s.sl_val tv | _ -> false in
          if b = exp then None else Some "wrong is_same_value")
        ~cmp_prec:cmp_bool_eq
        (fun () -> V.om_is_same_value m tv) (fun () -> FC.om_is_same_value m tv);
      run_case ~op:"om_cardinal_zero_or_one" ~check_wf:(fun _ -> true)
        ~check_sound:(fun _ -> None)
        ~cmp_prec:cmp_bool_eq
        (fun () -> V.om_cardinal_zero_or_one m) (fun () -> FC.om_cardinal_zero_or_one m);
      run_case ~op:"om_map_on_values" ~check_wf:wf_om_ref
        ~check_sound:(fun out -> if Z.equal (om_size_ref out) (om_size_ref m) then None else Some "size changed")
        ~cmp_prec:cmp_om_prec
        (fun () -> V.om_map_on_values V.vou_remove_indeterminateness m)
        (fun () -> FC.om_map_on_values V.vou_remove_indeterminateness m);
      run_case ~op:"om_find_imprecise_everywhere" ~check_wf:wf_vou_ref
        ~check_sound:(fun out ->
          if List.for_all (fun s -> V.vou_is_included s.sl_val out) m then None
          else Some "find_imprecise_everywhere dropped slice value")
        ~cmp_prec:cmp_vou_prec
        (fun () -> V.om_find_imprecise_everywhere m)
        (fun () -> FC.om_find_imprecise_everywhere m);
      let sz = Z.to_int (om_size_ref m) in
      if sz > 0 then (
        let a = rng_range 0 (sz - 1) in
        let b = rng_range a (sz - 1) in
        let iv = V.itv_inject_bounds (z a) (z b) in
        run_case ~op:"om_find_imprecise" ~check_wf:wf_vou_ref
          ~check_sound:(fun out ->
            let ok =
              List.for_all
                (fun s ->
                  if Z.to_int s.sl_hi < a || Z.to_int s.sl_lo > b then true
                  else V.vou_is_included s.sl_val out)
                m
            in
            if ok then None else Some "find_imprecise dropped overlapping slice")
          ~cmp_prec:cmp_vou_prec
          (fun () -> V.om_find_imprecise iv m)
          (fun () -> FC.om_find_imprecise iv m)))
    sample_oms;

  (* Main random & edge-case sweep for lattice, read, write, and slice ops *)
  for trial = 1 to random_cases + 40 do
    let sz_bits = pick [| 8; 16; 32; 64 |] in
    let val_full = VKnown (z 0, z (sz_bits - 1)) in
    let mem1, om1 = mk_conc_mem_and_om sz_bits in
    let mem2, om2 = mk_conc_mem_and_om sz_bits in
    let _mem3, om3 = mk_conc_mem_and_om sz_bits in
    let a = V.om_join om1 om2 in
    let b = V.om_join om1 om3 in
    (* Note: mem1 is concretely in BOTH a and b! *)

    (* om_is_included *)
    run_case ~op:"om_is_included" ~check_wf:(fun _ -> true)
      ~check_sound:(fun res ->
        if res && not (gamma_om_ref true b mem1 && gamma_om_ref true b mem2) then
          Some "is_included=true yet concrete memory of left not in right"
        else None)
      ~cmp_prec:cmp_bool_eq (fun () -> V.om_is_included a b) (fun () -> FC.om_is_included a b);

    (* om_join *)
    run_case ~op:"om_join" ~check_wf:wf_om_ref
      ~check_sound:(fun out ->
        if gamma_om_ref true out mem1 && gamma_om_ref true out mem2 then None
        else Some "om_join dropped concrete witness memory")
      ~cmp_prec:cmp_om_prec (fun () -> V.om_join om1 om2) (fun () -> FC.om_join om1 om2);

    (* om_narrow *)
    run_case ~op:"om_narrow"
      ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
      ~check_sound:(fun _ -> None)
      ~cmp_prec:cmp_om_ob_prec (fun () -> V.om_narrow a b) (fun () -> FC.om_narrow a b);

    (* om_narrow_reinterpret *)
    run_case ~op:"om_narrow_reinterpret"
      ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
      ~check_sound:(function
        | Bottom -> Some "narrow_reinterpret returned Bottom despite shared concrete mem1"
        | Value out ->
          if gamma_om_ref true out mem1 then None
          else Some "narrow_reinterpret dropped shared concrete witness mem1")
      ~cmp_prec:cmp_om_ob_prec
      (fun () -> V.om_narrow_reinterpret true a b)
      (fun () -> FC.om_narrow_reinterpret true a b);

    (* om_widen *)
    run_case ~op:"om_widen" ~check_wf:wf_om_ref
      ~check_sound:(fun out ->
        if gamma_om_ref true out mem1 && gamma_om_ref true out mem2 then None
        else Some "om_widen dropped concrete witness memory")
      ~cmp_prec:cmp_om_prec (fun () -> V.om_widen om1 a) (fun () -> FC.om_widen om1 a);

    (* om_find_single *)
    let rsz = min (pick [| 1; 3; 4; 8; 16 |]) sz_bits in
    let roff = rng_range 0 (sz_bits - rsz) in
    let cb = rng_bool () in
    run_case ~op:"om_find_single" ~check_wf:wf_vou_ref
      ~check_sound:(fun out ->
        let check_w w =
          if cb then gamma_v_conflated_ref true rsz out w else gamma_v_ref true rsz out w
        in
        if check_w (read_mem_word mem1 roff rsz) && check_w (read_mem_word mem2 roff rsz) then None
        else Some (Printf.sprintf "om_find_single off=%d sz=%d cb=%b dropped concrete word" roff rsz cb))
      ~cmp_prec:cmp_vou_prec
      (fun () -> V.om_find_single true cb (z roff) (z rsz) a)
      (fun () -> FC.om_find_single true cb (z roff) (z rsz) a);

    (* om_find (singleton, periodic, and overlapping offsets) *)
    let period = pick [| rsz; max 1 (rsz / 2); rsz + 4; rsz * 2 |] in
    let mn = rng_range 0 (sz_bits - rsz) in
    let mx = mn + (rng_range 0 (max 0 ((sz_bits - rsz - mn) / period))) * period in
    let iv_off = IRange (Some (z mn), Some (z mx), z_emod (z mn) (z period), z period) in
    run_case ~op:"om_find" ~check_wf:wf_vou_ref
      ~check_sound:(fun out ->
        let check_w w =
          if cb then gamma_v_conflated_ref true rsz out w else gamma_v_ref true rsz out w
        in
        let bad = ref None in
        let o = ref mn in
        while !o <= mx && !bad = None do
          if not (check_w (read_mem_word mem1 !o rsz)) || not (check_w (read_mem_word mem2 !o rsz)) then
            bad := Some (Printf.sprintf "om_find dropped concrete read at offset %d" !o);
          o := !o + period
        done;
        !bad)
      ~cmp_prec:cmp_vou_prec
      (fun () -> V.om_find true cb val_full iv_off (z rsz) a)
      (fun () -> FC.om_find true cb val_full iv_off (z rsz) a);

    (* om_add (both exact=true and exact=false, including canonical weak-isotropic misalignment cases!) *)
    if trial <= 5 then (
      (* Canonical bug_update_itv_isotropic sweep: 16-bit map with [4..11]->{255}, weak isotropic {0} over [0..15] *)
      let val16 = VKnown (z 0, z 15) in
      let m0_iso = V.om_create_isotropic (z 16) v0 in
      let vpat = V.vou_singleton (z (match trial with 1 -> 255 | 2 -> 0xab | 3 -> 0x55 | 4 -> 0xfe | _ -> 0x81)) in
      let m1_iso =
        match V.om_update true true val16 (IRange (Some (z 4), Some (z 4), z 0, z 1)) (z 8) vpat (z 200) m0_iso with
        | Value m -> m
        | Bottom -> assert false
      in
      let base_mem = Array.make 16 (CB_bit false) in
      let pat_cw = cword_of_z true 8 (z (match trial with 1 -> 255 | 2 -> 0xab | 3 -> 0x55 | 4 -> 0xfe | _ -> 0x81)) in
      Array.blit pat_cw 0 base_mem 4 8;
      let m_after_0 = write_mem_word base_mem 0 (Array.make 8 (CB_bit false)) in
      run_case ~op:"om_add" ~check_wf:wf_om_ref
        ~check_sound:(fun out ->
          if gamma_om_ref true out base_mem && gamma_om_ref true out m_after_0 then None
          else Some "weak isotropic om_add over misaligned non-isotropic [4..11] dropped concrete write at offset 0")
        ~cmp_prec:cmp_om_prec
        (fun () -> V.om_add false (z 0) (z 15) (z 0) (z 8) v0 m1_iso)
        (fun () -> FC.om_add false (z 0) (z 15) (z 0) (z 8) v0 m1_iso));
    let w_modu = min (pick [| 1; 4; 8; 16 |]) sz_bits in
    let lo_w = rng_range 0 (sz_bits - w_modu) in
    let hi_w = min (sz_bits - 1) (lo_w + w_modu * rng_range 1 3 - 1) in
    let exact = rng_bool () in
    let w_val_z = z (rng_range 0 255) in
    let w_vou = if trial mod 5 = 0 then v0 else V.vou_singleton w_val_z in
    let conc_cw =
      if w_vou = v0 then Array.make w_modu (CB_bit false) else cword_of_z true w_modu w_val_z
    in
    run_case ~op:"om_add" ~check_wf:wf_om_ref
      ~check_sound:(fun out ->
        if exact then (
          let m_after = Array.copy mem1 in
          for p = lo_w to hi_w do
            m_after.(p) <- conc_cw.((p - lo_w) mod w_modu)
          done;
          if gamma_om_ref true out m_after then None else Some "exact om_add dropped written memory")
        else
          (* Weak add: must contain original mem1 AND any single concrete write of width w_modu inside [lo_w..hi_w] *)
          let m_one = write_mem_word mem1 lo_w conc_cw in
          if gamma_om_ref true out mem1 && gamma_om_ref true out m_one then None
          else Some (Printf.sprintf "weak om_add [%d..%d] modu=%d dropped concrete memory" lo_w hi_w w_modu))
      ~cmp_prec:cmp_om_prec
      (fun () -> V.om_add exact (z lo_w) (z hi_w) (z 0) (z w_modu) w_vou a)
      (fun () -> FC.om_add exact (z lo_w) (z hi_w) (z 0) (z w_modu) w_vou a);

    (* om_update *)
    let u_sz = min (pick [| 1; 4; 8; 16 |]) sz_bits in
    let u_per = pick [| u_sz; max 1 (u_sz / 2); u_sz * 2 |] in
    let u_mn = rng_range 0 (sz_bits - u_sz) in
    let u_mx = u_mn + (rng_range 0 (max 0 ((sz_bits - u_sz - u_mn) / u_per))) * u_per in
    let u_iv = IRange (Some (z u_mn), Some (z u_mx), z_emod (z u_mn) (z u_per), z u_per) in
    let u_exact = u_mn = u_mx && rng_bool () in
    let u_val_z = z (rng_range 0 255) in
    let u_vou = if trial mod 4 = 0 then v0 else V.vou_singleton u_val_z in
    let u_cw =
      if u_vou = v0 then Array.make u_sz (CB_bit false) else cword_of_z true u_sz u_val_z
    in
    run_case ~op:"om_update"
      ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
      ~check_sound:(function
        | Bottom -> Some "om_update returned Bottom on valid offset"
        | Value out ->
          let m_written = write_mem_word mem1 u_mn u_cw in
          if not (gamma_om_ref true out m_written) then Some "om_update dropped concrete written memory"
          else if (not u_exact) && not (gamma_om_ref true out mem1) then Some "weak om_update dropped old memory"
          else None)
      ~cmp_prec:cmp_om_ob_prec
      (fun () -> V.om_update true u_exact val_full u_iv (z u_sz) u_vou (z 200) a)
      (fun () -> FC.om_update true u_exact val_full u_iv (z u_sz) u_vou (z 200) a);

    (* om_update_under (on valid non-overlapping AND overlapping offsets!) *)
    let uu_iv =
      if trial mod 7 = 0 && sz_bits >= 32 then
        (* Trigger overlap *)
        IRange (Some (z 0), Some (z (sz_bits - 8)), z 0, z 4)
      else u_iv
    in
    let uu_sz = if trial mod 7 = 0 && sz_bits >= 32 then 8 else u_sz in
    let uu_exact = uu_iv = u_iv && u_exact in
    run_case ~op:"om_update_under"
      ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
      ~check_sound:(function
        | Bottom -> Some "update_under returned Bottom on valid offsets"
        | Value out ->
          (* Under-approximation contract: for TrOverlap, must NOT over-approximate / topify! *)
          (match V.trim_by_validity uu_iv (z uu_sz) val_full with
          | TrOverlap _ ->
            if cmp_om_prec out a = Equal then None
            else Some "update_under modified offsetmap on TrOverlap (violates no-overapprox contract)"
          | _ -> None))
      ~cmp_prec:cmp_om_ob_prec
      (fun () -> V.om_update_under true uu_exact val_full uu_iv (z uu_sz) u_vou (z 200) a)
      (fun () -> FC.om_update_under true uu_exact val_full uu_iv (z uu_sz) u_vou (z 200) a);

    (* om_update_imprecise_everywhere *)
    run_case ~op:"om_update_imprecise_everywhere"
      ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
      ~check_sound:(function
        | Bottom -> Some "update_imprecise_everywhere returned Bottom on Known validity"
        | Value out ->
          let m_written = write_mem_word mem1 0 u_cw in
          if gamma_om_ref true out mem1 && gamma_om_ref true out m_written then None
          else Some "update_imprecise_everywhere dropped concrete memory")
      ~cmp_prec:cmp_om_ob_prec
      (fun () -> V.om_update_imprecise_everywhere val_full u_vou a)
      (fun () -> FC.om_update_imprecise_everywhere val_full u_vou a);

    (* om_copy_slice *)
    let csz = min (pick [| 1; 4; 8; 16 |]) sz_bits in
    let c_st = rng_range 0 (sz_bits - csz) in
    let c_sp = c_st + csz - 1 in
    run_case ~op:"om_copy_slice"
      ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
      ~check_sound:(function
        | Bottom -> Some "copy_slice returned Bottom on valid range"
        | Value sub ->
          let sub_mem = read_mem_word mem1 c_st csz in
          if gamma_om_ref true sub sub_mem then None
          else Some "copy_slice dropped concrete sub-slice")
      ~cmp_prec:cmp_om_ob_prec
      (fun () -> V.om_copy_slice (z c_st) (z c_sp) a)
      (fun () -> FC.om_copy_slice (z c_st) (z c_sp) a);

    (* om_paste_slice (including IBot on every 20th trial to exercise bug_paste_slice_bottom live!) *)
    let src_sub =
      match V.om_copy_slice (z c_st) (z c_sp) om1 with
      | Value s -> s
      | Bottom -> assert false
    in
    let src_mem = read_mem_word mem1 c_st csz in
    if trial mod 20 = 0 then (
      run_case ~op:"om_paste_slice"
        ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
        ~check_sound:(function
          | Bottom -> None
          | Value _ -> Some "paste_slice on IBot offsets must return Bottom")
        ~cmp_prec:cmp_om_ob_prec
        (fun () -> V.om_paste_slice val_full true src_sub (z csz) IBot b)
        (fun () -> FC.om_paste_slice val_full true src_sub (z csz) IBot b))
    else (
      let dst_off = rng_range 0 (sz_bits - csz) in
      let p_exact = rng_bool () in
      let p_iv = IRange (Some (z dst_off), Some (z dst_off), z 0, z 1) in
      run_case ~op:"om_paste_slice"
        ~check_wf:(function Bottom -> true | Value m -> wf_om_ref m)
        ~check_sound:(function
          | Bottom -> Some "paste_slice returned Bottom on valid offset"
          | Value out ->
            let m_pasted = write_mem_word mem1 dst_off src_mem in
            if not (gamma_om_ref true out m_pasted) then Some "paste_slice dropped concrete pasted memory"
            else if (not p_exact) && not (gamma_om_ref true out mem1) then Some "weak paste_slice dropped old memory"
            else None)
        ~cmp_prec:cmp_om_ob_prec
        (fun () -> V.om_paste_slice val_full p_exact src_sub (z csz) p_iv b)
        (fun () -> FC.om_paste_slice val_full p_exact src_sub (z csz) p_iv b))
  done

(* ---------- Part 4: Real C99 gcc/clang Byte-Memory Ground-Truth Oracle ---------- *)

let hex_nibble c =
  match c with
  | '0' .. '9' -> Char.code c - Char.code '0'
  | 'a' .. 'f' -> 10 + Char.code c - Char.code 'a'
  | 'A' .. 'F' -> 10 + Char.code c - Char.code 'A'
  | _ -> failwith (Printf.sprintf "Invalid hex nibble: %c" c)

let bytes_of_hex (s : string) : int array =
  let n = String.length s / 2 in
  Array.init n (fun i -> (hex_nibble s.[2 * i] lsl 4) lor hex_nibble s.[2 * i + 1])

let parse_c99_ty = function
  | "u8" -> (false, 8)
  | "i8" -> (true, 8)
  | "u16" -> (false, 16)
  | "i16" -> (true, 16)
  | "u32" -> (false, 32)
  | "i32" -> (true, 32)
  | "u64" -> (false, 64)
  | "i64" -> (true, 64)
  | other -> failwith ("Unknown C99 type: " ^ other)

let om_of_bytes (le : bool) (bytes : int array) : offsetmap =
  let n = Array.length bytes in
  let total_bits = n * 8 in
  let validity = VKnown (z 0, z (total_bits - 1)) in
  let m = ref (V.om_create_isotropic (z total_bits) V.vou_zero) in
  for i = 0 to n - 1 do
    let b = bytes.(i) in
    if b <> 0 then
      match V.om_update le true validity (IRange (Some (z (i * 8)), Some (z (i * 8)), z 0, z 1))
              (z 8) (V.vou_singleton (z b)) (z 200) !m
      with
      | Value m' -> m := m'
      | Bottom -> assert false
  done;
  !m

(* Enclosing abstract offsetmap around a concrete byte buffer (joined with a patterned buffer) *)
let enclose_om (le : bool) (idx : int) (bytes : int array) (exact_om : offsetmap) : offsetmap =
  let n = Array.length bytes in
  let alt = Array.init n (fun i -> (bytes.(i) lxor ((idx + i * 37 + 0x55) land 0xff))) in
  V.om_join exact_om (om_of_bytes le alt)

let enclose_val (idx : int) (v : Z.t) : v_or_uninit =
  match idx mod 3 with
  | 0 -> V.vou_of_ival (IRange (Some (Z.sub v (z 3)), Some (Z.add v (z 5)), z 0, z 1))
  | 1 -> V.vou_of_ival (IRange (Some (Z.sub v (z 4)), Some (Z.add v (z 4)), z_emod v (z 2), z 2))
  | _ -> V.vou_join (V.vou_singleton v) V.vou_zero

let run_c99_oracle () : c99_oracle_stats =
  let st =
    {
      enabled = false;
      records = 0;
      checks = 0;
      offsetmap_core_failures = 0;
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
    let is_le = ref true in
    let add_fail ~op ~detail =
      st.offsetmap_core_failures <- st.offsetmap_core_failures + 1;
      if List.length st.failure_samples < 30 then
        st.failure_samples <-
          { track = "offsetmap_core"; op = "c99_" ^ op; kind = "c99_oracle"; detail }
          :: st.failure_samples
    in
    let check_om_load ~op ~bit_off ~bit_w ~expected_val (m : offsetmap) =
      st.checks <- st.checks + 1;
      if not (wf_om_ref m) then add_fail ~op ~detail:"ill-formed offsetmap"
      else
        let total = om_size_ref m in
        let validity = VKnown (z 0, Z.pred total) in
        let res =
          V.om_find !is_le true validity (IRange (Some (z bit_off), Some (z bit_off), z 0, z 1)) (z bit_w) m
        in
        if not (wf_vou_ref res) then add_fail ~op ~detail:("ill-formed find output: " ^ pp_vou res)
        else
          let cw = cword_of_z !is_le bit_w expected_val in
          if not (gamma_v_conflated_ref !is_le bit_w res cw) then
            add_fail ~op
              ~detail:
                (Printf.sprintf "load(off=%d,w=%d): expected %s not in %s" bit_off bit_w
                   (Z.to_string expected_val) (pp_vou res))
    in
    let check_final_bytes ~op (expected_bytes : int array) (m : offsetmap) =
      let n = Array.length expected_bytes in
      let total = z (n * 8) in
      let validity = VKnown (z 0, Z.pred total) in
      for i = 0 to n - 1 do
        st.checks <- st.checks + 1;
        let res =
          V.om_find !is_le true validity (IRange (Some (z (i * 8)), Some (z (i * 8)), z 0, z 1)) (z 8) m
        in
        let cw = cword_of_z !is_le 8 (z expected_bytes.(i)) in
        if not (gamma_v_conflated_ref !is_le 8 res cw) then
          add_fail ~op
            ~detail:
              (Printf.sprintf "byte[%d]: expected 0x%02x not in %s" i expected_bytes.(i) (pp_vou res))
      done
    in
    let apply_store ~exact ~validity ~byte_off ~bits ~val_vou (m : offsetmap) =
      let bit_off = z (byte_off * 8) in
      match V.om_update !is_le exact validity (IRange (Some bit_off, Some bit_off, z 0, z 1))
              (z bits) val_vou (z 200) m
      with
      | Value m' -> m'
      | Bottom -> failwith "unexpected Bottom in C99 store"
    in
    let apply_memset ~exact ~byte_off ~fill_byte ~len_bytes (m : offsetmap) =
      let lo = z (byte_off * 8) in
      let hi = z ((byte_off + len_bytes) * 8 - 1) in
      let fv = if fill_byte = 0 then V.vou_zero else V.vou_singleton (z fill_byte) in
      V.om_add exact lo hi (z 0) (z 8) fv m
    in
    let apply_memcpy ~exact ~validity ~src_off ~dst_off ~len_bytes (src_om : offsetmap) (dst_om : offsetmap) =
      let s_lo = z (src_off * 8) in
      let s_hi = z ((src_off + len_bytes) * 8 - 1) in
      let sz = z (len_bytes * 8) in
      let d_off = z (dst_off * 8) in
      match V.om_copy_slice s_lo s_hi src_om with
      | Bottom -> failwith "unexpected Bottom in C99 copy_slice"
      | Value sl ->
        (match V.om_paste_slice validity exact sl sz (IRange (Some d_off, Some d_off, z 0, z 1)) dst_om with
        | Value m' -> m'
        | Bottom -> failwith "unexpected Bottom in C99 paste_slice")
    in

    (* State for SEQ_BEGIN .. SEQ_END multi-step mutation sequences *)
    let seq_n = ref 0 in
    let seq_exact = ref V.om_empty in
    let seq_enc = ref V.om_empty in

    let ch = open_in (String.trim p) in
    let idx = ref 0 in
    (try
       while true do
         let line = input_line ch in
         if String.trim line <> "" then (
           st.records <- st.records + 1;
           let i = !idx in
           incr idx;
           match String.split_on_char ' ' line with
           | [ "ENDIAN"; e ] -> is_le := (e = "le")
           | [ "STORE_LOAD"; n_s; init_h; sty; soff_s; sval_s; lty; loff_s; lval_s; fin_h ] ->
             let n = int_of_string n_s in
             let init_b = bytes_of_hex init_h and fin_b = bytes_of_hex fin_h in
             let _, sbits = parse_c99_ty sty and _, lbits = parse_c99_ty lty in
             let soff = int_of_string soff_s and loff = int_of_string loff_s in
             let sval = Z.of_string sval_s and lval = Z.of_string lval_s in
             let validity = VKnown (z 0, z (n * 8 - 1)) in
             let m0 = om_of_bytes !is_le init_b in
             let m1 = apply_store ~exact:true ~validity ~byte_off:soff ~bits:sbits ~val_vou:(V.vou_singleton sval) m0 in
             check_om_load ~op:"store_load" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval m1;
             if i mod 10 = 0 then check_final_bytes ~op:"store_load_bytes" fin_b m1;
             let m0_enc = enclose_om !is_le i init_b m0 in
             let m1_enc = apply_store ~exact:(i mod 2 = 0) ~validity ~byte_off:soff ~bits:sbits ~val_vou:(enclose_val i sval) m0_enc in
             check_om_load ~op:"store_load_enc" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval m1_enc
           | [ "MEMSET"; _n_s; init_h; off_s; fill_s; len_s; lty; loff_s; lval_s; fin_h ] ->
             let init_b = bytes_of_hex init_h and fin_b = bytes_of_hex fin_h in
             let off = int_of_string off_s and fill = int_of_string fill_s and len = int_of_string len_s in
             let _, lbits = parse_c99_ty lty and loff = int_of_string loff_s in
             let lval = Z.of_string lval_s in
             let m0 = om_of_bytes !is_le init_b in
             let m1 = apply_memset ~exact:true ~byte_off:off ~fill_byte:fill ~len_bytes:len m0 in
             check_om_load ~op:"memset" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval m1;
             check_final_bytes ~op:"memset_bytes" fin_b m1;
             let m0_enc = enclose_om !is_le i init_b m0 in
             let m1_enc = apply_memset ~exact:false ~byte_off:off ~fill_byte:fill ~len_bytes:len m0_enc in
             check_om_load ~op:"memset_enc" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval m1_enc
           | [ "MEMCPY"; n_s; src_h; dst_h; soff_s; doff_s; len_s; lty; loff_s; lval_s; fin_h ] ->
             let n = int_of_string n_s in
             let src_b = bytes_of_hex src_h and dst_b = bytes_of_hex dst_h and fin_b = bytes_of_hex fin_h in
             let soff = int_of_string soff_s and doff = int_of_string doff_s and len = int_of_string len_s in
             let _, lbits = parse_c99_ty lty and loff = int_of_string loff_s in
             let lval = Z.of_string lval_s in
             let validity = VKnown (z 0, z (n * 8 - 1)) in
             let m_src = om_of_bytes !is_le src_b and m_dst = om_of_bytes !is_le dst_b in
             let m1 = apply_memcpy ~exact:true ~validity ~src_off:soff ~dst_off:doff ~len_bytes:len m_src m_dst in
             check_om_load ~op:"memcpy" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval m1;
             check_final_bytes ~op:"memcpy_bytes" fin_b m1;
             let m_src_enc = enclose_om !is_le i src_b m_src in
             let m_dst_enc = enclose_om !is_le (i + 1) dst_b m_dst in
             let m1_enc = apply_memcpy ~exact:false ~validity ~src_off:soff ~dst_off:doff ~len_bytes:len m_src_enc m_dst_enc in
             check_om_load ~op:"memcpy_enc" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval m1_enc
           | [ "BITFIELD"; _n_s; init_h; boff_s; bw_s; exp_s ] ->
             let init_b = bytes_of_hex init_h in
             let boff = int_of_string boff_s and bw = int_of_string bw_s in
             let exp = Z.of_string exp_s in
             let m0 = om_of_bytes !is_le init_b in
             check_om_load ~op:"bitfield" ~bit_off:boff ~bit_w:bw ~expected_val:exp m0;
             let m0_enc = enclose_om !is_le i init_b m0 in
             check_om_load ~op:"bitfield_enc" ~bit_off:boff ~bit_w:bw ~expected_val:exp m0_enc
           | [ "PUN"; _n_s; hex; ty1; off1_s; v1_s; ty2; off2_s; v2_s ] ->
             let b = bytes_of_hex hex in
             let _, w1 = parse_c99_ty ty1 and off1 = int_of_string off1_s and v1 = Z.of_string v1_s in
             let _, w2 = parse_c99_ty ty2 and off2 = int_of_string off2_s and v2 = Z.of_string v2_s in
             let m0 = om_of_bytes !is_le b in
             check_om_load ~op:"pun" ~bit_off:(off1 * 8) ~bit_w:w1 ~expected_val:v1 m0;
             check_om_load ~op:"pun" ~bit_off:(off2 * 8) ~bit_w:w2 ~expected_val:v2 m0;
             let m0_enc = enclose_om !is_le i b m0 in
             check_om_load ~op:"pun_enc" ~bit_off:(off1 * 8) ~bit_w:w1 ~expected_val:v1 m0_enc;
             check_om_load ~op:"pun_enc" ~bit_off:(off2 * 8) ~bit_w:w2 ~expected_val:v2 m0_enc
           | [ "SEQ_BEGIN"; _id; n_s; init_h ] ->
             let n = int_of_string n_s in
             let init_b = bytes_of_hex init_h in
             seq_n := n;
             seq_exact := om_of_bytes !is_le init_b;
             seq_enc := enclose_om !is_le i init_b !seq_exact
           | [ "SEQ_STORE"; sty; soff_s; sval_s ] ->
             let _, sbits = parse_c99_ty sty in
             let soff = int_of_string soff_s and sval = Z.of_string sval_s in
             let validity = VKnown (z 0, z (!seq_n * 8 - 1)) in
             seq_exact := apply_store ~exact:true ~validity ~byte_off:soff ~bits:sbits ~val_vou:(V.vou_singleton sval) !seq_exact;
             seq_enc := apply_store ~exact:false ~validity ~byte_off:soff ~bits:sbits ~val_vou:(enclose_val i sval) !seq_enc
           | [ "SEQ_MEMSET"; off_s; fill_s; len_s ] ->
             let off = int_of_string off_s and fill = int_of_string fill_s and len = int_of_string len_s in
             seq_exact := apply_memset ~exact:true ~byte_off:off ~fill_byte:fill ~len_bytes:len !seq_exact;
             seq_enc := apply_memset ~exact:false ~byte_off:off ~fill_byte:fill ~len_bytes:len !seq_enc
           | [ "SEQ_MEMCPY"; soff_s; doff_s; len_s ] ->
             let soff = int_of_string soff_s and doff = int_of_string doff_s and len = int_of_string len_s in
             let validity = VKnown (z 0, z (!seq_n * 8 - 1)) in
             seq_exact := apply_memcpy ~exact:true ~validity ~src_off:soff ~dst_off:doff ~len_bytes:len !seq_exact !seq_exact;
             seq_enc := apply_memcpy ~exact:false ~validity ~src_off:soff ~dst_off:doff ~len_bytes:len !seq_enc !seq_enc
           | [ "SEQ_CHECK"; lty; loff_s; lval_s ] ->
             let _, lbits = parse_c99_ty lty in
             let loff = int_of_string loff_s and lval = Z.of_string lval_s in
             check_om_load ~op:"seq_check" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval !seq_exact;
             check_om_load ~op:"seq_check_enc" ~bit_off:(loff * 8) ~bit_w:lbits ~expected_val:lval !seq_enc
           | [ "SEQ_END"; fin_h ] ->
             let fin_b = bytes_of_hex fin_h in
             check_final_bytes ~op:"seq_end" fin_b !seq_exact;
             check_final_bytes ~op:"seq_end_enc" fin_b !seq_enc
           | _ -> failwith ("Malformed C99 memory oracle line: " ^ line))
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
      ("offsetmap_core", json_of_track_stats os.v_stats);
      ("framac", json_of_track_stats os.fc_stats);
      ( "offsetmap_core_vs_framac",
        json_of_pair_prec ~left_key:"offsetmap_core" ~right_key:"framac" os.v_vs_fc );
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
      ("offsetmap_core_out", J.str b.offsetmap_core_out);
      ("offsetmap_core_sound", J.bool b.offsetmap_core_sound);
      ("reproduced_and_fixed", J.bool ((not b.framac_sound) && b.offsetmap_core_sound));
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
      ("offsetmap_core_failures", J.int st.offsetmap_core_failures);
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
   offsetmap.ml (dropin-integration/kernel_v11_patch) converts Frama-C values to the core's
   by field and constructor copies: Int_Intervals <-> int_intervals (to_om_itvs, which lists
   the intervals of the hash-consed tree, and of_om_itvs, which rebuilds it), Base.validity ->
   base_validity (validity_to_om; an unknown upper part, None, becomes -1) and Ival.t ->
   ival_in_ext (ival_to_om_ext: a small set as its list of points, otherwise min, max,
   remainder and modulus). The checks below run the same conversions on the public API:
   a core value survives core -> Frama-C -> core unchanged, a Frama-C value (including the
   results of Frama-C's join, narrow and diff) survives Frama-C -> core -> Frama-C, and an
   Ival denotes the same set of points as the ival_in_ext built from it. *)

type rt_ival_ext = RBot | RSet of Z.t list | RItv of Z.t option * Z.t option * Z.t * Z.t

(* ival_to_om_ext of offsetmap.ml *)
let rt_ival_to_ext (iv : FC.Iv.t) : rt_ival_ext =
  if FC.Iv.is_bottom iv then RBot
  else
    match FC.Iv.project_small_set iv with
    | Some l -> RSet l
    | None ->
      let mn, mx, r, m = FC.Iv.min_max_r_mod iv in
      if Z.sign m <= 0 then RItv (mn, mx, Z.zero, Z.one) else RItv (mn, mx, r, m)

let rt_ival_of_ext = function
  | RBot -> FC.Iv.bottom
  | RSet l -> List.fold_left (fun acc x -> FC.Iv.join acc (FC.Iv.inject_singleton x)) FC.Iv.bottom l
  | RItv (mn, mx, r, m) -> FC.Iv.inject_interval ~min:mn ~max:mx ~rem:r ~modu:m

(* validity_to_om of offsetmap.ml *)
let rt_validity_to_core : FC.Bs.validity -> base_validity = function
  | FC.Bs.Invalid -> VInvalid
  | FC.Bs.Empty -> VEmpty
  | FC.Bs.Known (b, e) -> VKnown (b, e)
  | FC.Bs.Unknown (b, k, e) -> VUnknown (b, (match k with None -> Z.minus_one | Some m -> m), e)
  | FC.Bs.Variable v -> VVariable (v.FC.Bs.weak, v.FC.Bs.min_alloc, v.FC.Bs.max_alloc)

let rt_fc_validity_equal (a : FC.Bs.validity) (b : FC.Bs.validity) =
  match a, b with
  | FC.Bs.Invalid, FC.Bs.Invalid | FC.Bs.Empty, FC.Bs.Empty -> true
  | FC.Bs.Known (a1, a2), FC.Bs.Known (b1, b2) -> Z.equal a1 b1 && Z.equal a2 b2
  | FC.Bs.Unknown (a1, ak, a2), FC.Bs.Unknown (b1, bk, b2) ->
    Z.equal a1 b1 && Option.equal Z.equal ak bk && Z.equal a2 b2
  | FC.Bs.Variable va, FC.Bs.Variable vb ->
    Bool.equal va.FC.Bs.weak vb.FC.Bs.weak
    && Z.equal va.FC.Bs.min_alloc vb.FC.Bs.min_alloc
    && Z.equal va.FC.Bs.max_alloc vb.FC.Bs.max_alloc
  | _ -> false

let rt_validity_equal (a : base_validity) (b : base_validity) =
  match a, b with
  | VInvalid, VInvalid | VEmpty, VEmpty -> true
  | VKnown (a1, a2), VKnown (b1, b2) -> Z.equal a1 b1 && Z.equal a2 b2
  | VUnknown (a1, a2, a3), VUnknown (b1, b2, b3) -> Z.equal a1 b1 && Z.equal a2 b2 && Z.equal a3 b3
  | VVariable (a1, a2, a3), VVariable (b1, b2, b3) -> Bool.equal a1 b1 && Z.equal a2 b2 && Z.equal a3 b3
  | _ -> false

let rt_itv_equal (a : int_intervals) (b : int_intervals) =
  match a, b with
  | IItvBot, IItvBot | IItvTop, IItvTop -> true
  | IItvList l1, IItvList l2 ->
    List.equal (fun (a1, a2) (b1, b2) -> Z.equal a1 b1 && Z.equal a2 b2) l1 l2
  | _ -> false

type round_trips = { mutable rt_cases : int; mutable rt_failures : int; mutable rt_samples : string list }

let run_conversion_round_trips () =
  let st = { rt_cases = 0; rt_failures = 0; rt_samples = [] } in
  let check name ok =
    st.rt_cases <- st.rt_cases + 1;
    match ok () with
    | true -> ()
    | false | (exception _) ->
      st.rt_failures <- st.rt_failures + 1;
      if List.length st.rt_samples < 20 then st.rt_samples <- name :: st.rt_samples
  in
  (* Int_Intervals *)
  let itvs = Array.to_list canonical_itvs @ List.init random_cases (fun _ -> rand_itv ()) in
  List.iter
    (fun v ->
      check ("itv core->fc->core " ^ pp_itv v) (fun () ->
        wf_itv_ref v && rt_itv_equal (FC.of_fc_itv (FC.to_fc_itv v)) v))
    itvs;
  let fc_itvs = List.map FC.to_fc_itv itvs in
  let rec pairs = function
    | a :: (b :: _ as rest) -> FC.II.join a b :: FC.II.narrow a b :: FC.II.diff a b :: pairs rest
    | _ -> []
  in
  List.iter
    (fun x ->
      check "itv fc->core->fc" (fun () ->
        let v = FC.of_fc_itv x in
        wf_itv_ref v && FC.II.equal x (FC.to_fc_itv v)))
    (fc_itvs @ pairs fc_itvs);
  (* Base.validity *)
  let validities =
    [ VInvalid; VEmpty; VUnknown (z 0, z (-1), z 31); VUnknown (z 8, z (-1), z 63) ]
    @ List.concat
        (List.init random_cases (fun _ ->
           let lo = z (rng_range 0 32) in
           let hi = Z.add lo (z (rng_range 0 96)) in
           let k = Z.add lo (z (rng_range 0 (Z.to_int (Z.sub hi lo)))) in
           [ VKnown (lo, hi); VUnknown (lo, k, hi);
             VVariable (rng_bool (), (if rng_bool () then z (-1) else lo), hi) ]))
  in
  List.iter
    (fun v ->
      check "validity core->fc->core" (fun () -> rt_validity_equal (rt_validity_to_core (FC.to_fc_val v)) v);
      check "validity fc->core->fc" (fun () ->
        let x = FC.to_fc_val v in
        rt_fc_validity_equal x (FC.to_fc_val (rt_validity_to_core x))))
    validities;
  (* Ival -> ival_in_ext *)
  let small_sets =
    List.init random_cases (fun _ ->
      let n = rng_range 1 7 in
      List.fold_left
        (fun acc _ -> FC.Iv.join acc (FC.Iv.inject_singleton (z (rng_range (-32) 64))))
        FC.Iv.bottom (List.init n Fun.id))
  in
  let ivals = List.map FC.to_fc_ival (List.init random_cases (fun _ -> rand_ival ())) @ small_sets in
  List.iter
    (fun iv ->
      check ("ival fc->ext->fc " ^ pp_ival (FC.of_fc_ival iv)) (fun () ->
        let back = rt_ival_of_ext (rt_ival_to_ext iv) in
        FC.Iv.is_included iv back && FC.Iv.is_included back iv))
    ivals;
  st

let () =
  Frama_c_kernel.Ast.compute ();
  let t0 = Unix.gettimeofday () in
  let bugs = run_known_bugs () in
  run_int_intervals_suite ();
  run_tr_offset_suite ();
  run_vou_suite ();
  run_offsetmap_suite ();
  let c99 = run_c99_oracle () in
  let rt = run_conversion_round_trips () in
  let elapsed = Unix.gettimeofday () -. t0 in
  let tot_v = sum_track (fun os -> os.v_stats) in
  let tot_fc = sum_track (fun os -> os.fc_stats) in
  let prec_vfc = sum_prec (fun os -> os.v_vs_fc) in
  let all_bugs_repro = List.for_all (fun b -> (not b.framac_sound) && b.offsetmap_core_sound) bugs in
  let verified_ok =
    tot_v.wf_failures = 0
    && tot_v.soundness_failures = 0
    && tot_v.crashes = 0
    && c99.offsetmap_core_failures = 0
  in
  let ordered_ops =
    List.rev !op_order |> List.map (fun name -> json_of_op_stats (Hashtbl.find op_table name))
  in
  let passed =
    verified_ok && all_bugs_repro && List.length ordered_ops = 66 && c99.enabled && c99.records > 0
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
        ("offsetmap_core", json_of_track_stats tot_v);
        ("framac", json_of_track_stats tot_fc);
        ( "offsetmap_core_vs_framac",
          json_of_pair_prec ~left_key:"offsetmap_core" ~right_key:"framac" prec_vfc );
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
    "DIFF SUMMARY: ops=%d cases=%d c99_records=%d c99_checks=%d elapsed=%.3fs | OffsetmapCore(wf=%d,sound=%d,crash=%d,c99=%d) | FramaC(wf=%d,sound=%d,crash=%d) | KnownBugs4/4=%b | RoundTrips(cases=%d,fail=%d) | PASSED=%b\n%!"
    (List.length ordered_ops) tot_v.total c99.records c99.checks elapsed
    tot_v.wf_failures tot_v.soundness_failures tot_v.crashes c99.offsetmap_core_failures
    tot_fc.wf_failures tot_fc.soundness_failures tot_fc.crashes
    all_bugs_repro rt.rt_cases rt.rt_failures passed;
  if not passed then exit 1
