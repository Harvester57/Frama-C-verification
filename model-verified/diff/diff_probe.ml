(* Differential verification harness comparing:
     - Verified track: Rocq-verified Model_core, extracted to OCaml
       (`Model_core_rocq`, every operation exported as `api_*`);
     - Reference: live Frama-C 34.0~beta (`Memory_zone`, `Locations`,
       `Addresses.Bits`, `Lmap_bitwise.Make_bitwise` for both values of
       `default_is_bottom`, `Cvalue.Model`);
     - C99 oracle: real multi-object C99 executions (`c99_model_oracle.c`,
       gcc/clang, -O2/-O0), replayed on both tracks.

   Compiled inside `framac-analysis:latest` as a Frama-C `.cmxs` plugin and run
   with `frama-c -load-module diff_probe.cmxs dummy.c` (see run_diff.sh).

   For every case the probe checks, on both tracks: crash freedom (every
   exception is caught and recorded), well-formedness of the Model_core
   output, and soundness against an independent concrete semantics written
   below (sets of (base, bit) points sampled on a fixed universe, concrete
   multi-base bit memories, the documented contracts).  It never calls the
   extracted code to decide soundness.  Relative precision is recorded as
   equal / model_core_tighter / framac_tighter / incomparable, or
   skipped_unsound when either side failed.

   Known Frama-C 34.0~beta defects are re-checked live; a candidate whose
   live behaviour does not show the defect is reported under
   `rejected_candidates` with its live output, never under `known_bugs`.
   Every Frama-C failure of the random suites is attributed to a defect
   signature computed from its inputs (`framac_failure_attribution`), the
   rest is counted as `unexplained` with samples.

   Limits (stated in the report too): point sets are sampled on a fixed
   window of bases and offsets; Frama-C values are converted to congruence
   intervals (small sets are hulled); precision of whole states is decided
   with Model_core's m_is_included on the converted Frama-C state; a weak
   base is modelled by one concrete block (writes to it must also keep the
   unchanged block); writes to read-only bases have no concrete counterpart
   and are not checked; allocated offsetmaps are padded with UNINITIALIZED
   beyond max_alloc on the Frama-C side.

   Exit code 0 iff Model_core has zero wf / soundness / crash failures, the
   C99 oracle has zero Model_core failures, every `api_*` operation of the
   extraction is exercised (and their number equals api_exported_ops), no
   known-bug reproducer raised, every pre-confirmed defect still shows, and
   every `known_bugs` entry of category soundness / crash / precision_defect
   reproduces on Frama-C while Model_core is sound. *)

module M = Model_core_rocq
module K = Frama_c_kernel
module Base = K.Base
module Ival = K.Ival
module II = K.Int_Intervals
module MZ = K.Memory_zone
module Loc = K.Locations
module Bits = K.Addresses.Bits
module Bytes_a = K.Addresses.Bytes
module Cv = K.Cvalue
module Vc = Cv.V
module Vou = Cv.V_Or_Uninitialized
module Om = Cv.V_Offsetmap
module FM = Cv.Model
module Rel = K.Abstract_interp.Rel
module Origin = K.Origin
module Cil = K.Cil
module Cil_types = K.Cil_types

(* ------------------------------------------------------------------------ *)
(* Configuration, PRNG, JSON                                                *)
(* ------------------------------------------------------------------------ *)

let getenv_int name default =
  match Sys.getenv_opt name with
  | None -> default
  | Some s -> ( try int_of_string (String.trim s) with _ -> default)

let seed = getenv_int "DIFF_SEED" 42
let random_cases = getenv_int "DIFF_RANDOM_CASES" 150
let out_path = Sys.getenv_opt "DIFF_OUT"
let c99_oracle_path = Sys.getenv_opt "C99_ORACLE_FILE"
let api_ops_path = Sys.getenv_opt "DIFF_API_OPS_FILE"

let rng_state = ref (Int64.logxor (Int64.of_int seed) 0x9e3779b97f4a7c15L)

let next_u64 () =
  let x = !rng_state in
  let x = Int64.logxor x (Int64.shift_right_logical x 12) in
  let x = Int64.logxor x (Int64.shift_left x 25) in
  let x = Int64.logxor x (Int64.shift_right_logical x 27) in
  rng_state := x;
  Int64.mul x 0x2545F4914F6CDD1DL

let rng_int bound =
  if bound <= 0 then 0 else Int64.to_int (Int64.unsigned_rem (next_u64 ()) (Int64.of_int bound))

let rng_range lo hi = lo + rng_int (hi - lo + 1)
let rng_bool () = rng_int 2 = 0
let pick arr = arr.(rng_int (Array.length arr))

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
        | c when Char.code c < 0x20 || Char.code c > 0x7e -> Buffer.add_char buf '?'
        | c -> Buffer.add_char buf c)
      s;
    Buffer.contents buf

  let str s = Printf.sprintf "\"%s\"" (escape s)
  let bool b = if b then "true" else "false"
  let int i = string_of_int i
  let float f = Printf.sprintf "%.3f" f
  let list items = "[" ^ String.concat "," items ^ "]"

  let obj fields =
    "{" ^ String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%s:%s" (str k) v) fields) ^ "}"
end

(* ------------------------------------------------------------------------ *)
(* Integer and bit helpers                                                  *)
(* ------------------------------------------------------------------------ *)

let z = Z.of_int
let zi = Z.to_int
let z_emod a m = Z.erem a m
let z_testbit n k = if k < 0 then false else Z.testbit (z_emod n (Z.shift_left Z.one (k + 1))) k
let bit_pos le w k = if le then k else w - 1 - k

type cbit = CB_bit of bool | CB_uninit | CB_esc

let cword_of_z le w n = Array.init w (fun k -> CB_bit (z_testbit n (bit_pos le w k)))

let cword_to_z_opt le cw =
  let w = Array.length cw in
  let acc = ref Z.zero and ok = ref true in
  for k = 0 to w - 1 do
    match cw.(k) with
    | CB_bit b -> if b then acc := Z.logor !acc (Z.shift_left Z.one (bit_pos le w k))
    | CB_uninit | CB_esc -> ok := false
  done;
  if !ok then Some !acc else None

let cword_has_uninit cw = Array.exists (function CB_uninit -> true | _ -> false) cw
let cword_has_esc cw = Array.exists (function CB_esc -> true | _ -> false) cw

(* ------------------------------------------------------------------------ *)
(* Independent reference semantics (never calls the extraction)             *)
(* ------------------------------------------------------------------------ *)

let opt_le_lo lo x = match lo with None -> true | Some a -> Z.leq a x
let opt_le_hi hi x = match hi with None -> true | Some b -> Z.leq x b

let wf_ival_ref = function
  | M.IBot -> true
  | M.IRange (lo, hi, rem, modu) ->
    Z.gt modu Z.zero && Z.leq Z.zero rem && Z.lt rem modu
    && (match lo with None -> true | Some a -> Z.equal (z_emod a modu) rem)
    && (match hi with None -> true | Some b -> Z.equal (z_emod b modu) rem)
    && match lo, hi with Some a, Some b -> Z.leq a b | _ -> true

let gamma_ival_ref iv x =
  match iv with
  | M.IBot -> false
  | M.IRange (lo, hi, rem, modu) ->
    opt_le_lo lo x && opt_le_hi hi x && Z.equal (z_emod x modu) rem

(* Enumerates the points of an ival inside [lo_win, hi_win]. *)
let ival_points_in iv lo_win hi_win =
  match iv with
  | M.IBot -> []
  | M.IRange (lo, hi, rem, modu) ->
    let a = match lo with None -> lo_win | Some x -> Z.max x lo_win in
    let c = match hi with None -> hi_win | Some y -> Z.min y hi_win in
    let a = Z.add a (z_emod (Z.sub rem a) modu) in
    let rec go x acc = if Z.gt x c then List.rev acc else go (Z.add x modu) (x :: acc) in
    go a []

let ival_is_bounded = function
  | M.IBot -> true
  | M.IRange (Some _, Some _, _, _) -> true
  | _ -> false

let wf_itv_ref = function
  | M.IItvBot | M.IItvTop -> true
  | M.IItvList [] -> false
  | M.IItvList l ->
    let rec go prev = function
      | [] -> true
      | (lo, hi) :: tl ->
        Z.leq lo hi && (match prev with None -> true | Some p -> Z.lt (Z.succ p) lo) && go (Some hi) tl
    in
    go None l

let gamma_itv_ref s p =
  match s with
  | M.IItvBot -> false
  | M.IItvTop -> true
  | M.IItvList l -> List.exists (fun (lo, hi) -> Z.leq lo p && Z.leq p hi) l

let validity_bounds_ref = function
  | M.VInvalid | M.VEmpty -> None
  | M.VKnown (lo, hi) -> if Z.leq lo hi then Some (lo, hi) else None
  | M.VUnknown (lo, _, mh) -> if Z.leq lo mh then Some (lo, mh) else None
  | M.VVariable (_, _, mxa) -> if Z.leq Z.zero mxa then Some (Z.zero, mxa) else None

(* Possibly valid: inside the validity bounds (the frozen [valid_access]). *)
let valid_access_ref validity o sz =
  Z.gt sz Z.zero
  &&
  match validity_bounds_ref validity with
  | None -> false
  | Some (vmin, vmax) -> Z.leq vmin o && Z.leq (Z.pred (Z.add o sz)) vmax

(* Surely valid: inside the guaranteed part of the validity
   (Base.validity documentation: Unknown's known part, Variable's min_alloc). *)
let surely_valid_ref validity o sz =
  Z.gt sz Z.zero
  &&
  let last = Z.pred (Z.add o sz) in
  match validity with
  | M.VKnown (lo, hi) -> Z.leq lo o && Z.leq last hi
  | M.VUnknown (lo, kh, _) -> Z.leq lo o && Z.leq last kh
  | M.VVariable (_, mn, _) -> Z.leq Z.zero o && Z.leq last mn
  | M.VInvalid | M.VEmpty -> false

let msize_of_validity = function
  | M.VInvalid -> None
  | M.VEmpty -> Some Z.zero
  | M.VKnown (_, hi) -> if Z.leq Z.zero (Z.succ hi) then Some (Z.succ hi) else None
  | M.VUnknown (_, _, mh) -> if Z.leq Z.zero (Z.succ mh) then Some (Z.succ mh) else None
  | M.VVariable (_, _, mx) -> if Z.leq Z.zero (Z.succ mx) then Some (Z.succ mx) else None

let is_weak_validity_ref = function M.VVariable (w, _, _) -> w | _ -> false

let vou_flags_v i e = { M.v_init = i; v_esc = e }
let vou_mk i e v = { M.vou_flags = vou_flags_v i e; vou_val = v }
let vou_bottom_r = vou_mk true false M.VBot
let vou_uninit_r = vou_mk false false M.VBot
let vou_zero_r = vou_mk true false M.VZero
let vou_top_r = vou_mk false true M.VTop

let vou_single_r x =
  if Z.equal x Z.zero then vou_zero_r else vou_mk true false (M.VInt (Some x, Some x, Z.zero, Z.one))

let vou_range_r lo hi =
  if Z.equal lo hi then vou_single_r lo else vou_mk true false (M.VInt (Some lo, Some hi, Z.zero, Z.one))

let wf_vou_ref v =
  match v.M.vou_val with
  | M.VBot | M.VZero | M.VTop -> true
  | M.VInt (lo, hi, r, m) -> wf_ival_ref (M.IRange (lo, hi, r, m))

let vou_is_iso_ref v = match v.M.vou_val with M.VInt _ -> false | _ -> true

let gamma_bit_ref v = function
  | CB_uninit -> not v.M.vou_flags.M.v_init
  | CB_esc -> v.M.vou_flags.M.v_esc
  | CB_bit b -> ( match v.M.vou_val with M.VBot -> false | M.VZero -> not b | M.VInt _ | M.VTop -> true)

(* Is integer u (read on w bits) represented by the scalar, modulo 2^w? *)
let z_matches_scalar_mod_w w s u =
  match s with
  | M.VBot -> false
  | M.VZero -> Z.equal (z_emod u (Z.shift_left Z.one w)) Z.zero
  | M.VTop -> true
  | M.VInt (lo, hi, rem, modu) ->
    let iv = M.IRange (lo, hi, rem, modu) in
    let two_w = Z.shift_left Z.one w in
    let u_pos = z_emod u two_w in
    if gamma_ival_ref iv u_pos || gamma_ival_ref iv (Z.sub u_pos two_w) then true
    else
      let k_start =
        match lo with
        | Some a -> Z.cdiv (Z.sub a u_pos) two_w
        | None -> ( match hi with Some b -> Z.sub (Z.fdiv (Z.sub b u_pos) two_w) (z 64) | None -> z (-32))
      in
      let k_end =
        match hi with
        | Some b -> Z.min (Z.add k_start (z 128)) (Z.fdiv (Z.sub b u_pos) two_w)
        | None -> Z.add k_start (z 128)
      in
      let found = ref false and k = ref k_start in
      while Z.leq !k k_end && not !found do
        if gamma_ival_ref iv (Z.add u_pos (Z.mul !k two_w)) then found := true;
        k := Z.succ !k
      done;
      !found

let gamma_v_ref le w v cw =
  match v.M.vou_val with
  | M.VBot | M.VZero | M.VTop -> Array.for_all (gamma_bit_ref v) cw
  | M.VInt _ -> (
    let flags_ok =
      ((not (cword_has_uninit cw)) || not v.M.vou_flags.M.v_init)
      && ((not (cword_has_esc cw)) || v.M.vou_flags.M.v_esc)
    in
    if not flags_ok then false
    else
      match cword_to_z_opt le cw with
      | Some u -> z_matches_scalar_mod_w w v.M.vou_val u
      | None -> (
        let match_n n =
          let ok = ref true in
          for k = 0 to w - 1 do
            match cw.(k) with
            | CB_bit b -> if z_testbit n (bit_pos le w k) <> b then ok := false
            | CB_uninit | CB_esc -> ()
          done;
          !ok
        in
        match v.M.vou_val with
        | M.VInt (Some a, Some b, _, modu) when Z.leq (Z.sub b a) (Z.mul (z 64) modu) ->
          let cur = ref a and found = ref false in
          while Z.leq !cur b && not !found do
            if match_n !cur then found := true;
            cur := Z.add !cur modu
          done;
          !found
        | _ -> true))

let gamma_v_conflated_ref le w v cw =
  let hu = cword_has_uninit cw and he = cword_has_esc cw in
  if hu && (not v.M.vou_flags.M.v_init) && ((not he) || v.M.vou_flags.M.v_esc) then true
  else if he && v.M.vou_flags.M.v_esc && ((not hu) || not v.M.vou_flags.M.v_init) then true
  else gamma_v_ref le w v cw

let opt_z_eq a b = Option.equal Z.equal a b

let vou_eq_ref a b =
  a.M.vou_flags = b.M.vou_flags
  &&
  match a.M.vou_val, b.M.vou_val with
  | M.VBot, M.VBot | M.VZero, M.VZero | M.VTop, M.VTop -> true
  | M.VInt (l1, h1, r1, m1), M.VInt (l2, h2, r2, m2) ->
    opt_z_eq l1 l2 && opt_z_eq h1 h2 && Z.equal r1 r2 && Z.equal m1 m2
  | _ -> false

let abs_rem_ref s = z_emod (Z.add s.M.sl_lo s.M.sl_rem) s.M.sl_modu

let slices_can_coalesce_ref s1 s2 =
  vou_eq_ref s1.M.sl_val s2.M.sl_val
  && Z.equal s1.M.sl_modu s2.M.sl_modu
  && Z.equal (abs_rem_ref s1) (abs_rem_ref s2)
  && Z.equal s2.M.sl_rem Z.zero

let wf_slice_ref s =
  Z.leq s.M.sl_lo s.M.sl_hi && Z.gt s.M.sl_modu Z.zero && Z.leq Z.zero s.M.sl_rem
  && Z.lt s.M.sl_rem s.M.sl_modu && wf_vou_ref s.M.sl_val
  && ((not (vou_is_iso_ref s.M.sl_val)) || (Z.equal s.M.sl_rem Z.zero && Z.equal s.M.sl_modu Z.one))

let wf_om_ref m =
  let rec go expected = function
    | [] -> true
    | s :: tl ->
      wf_slice_ref s && Z.equal s.M.sl_lo expected
      && (match tl with [] -> true | s2 :: _ -> not (slices_can_coalesce_ref s s2))
      && go (Z.succ s.M.sl_hi) tl
  in
  go Z.zero m

let om_size_ref m = match List.rev m with [] -> Z.zero | last :: _ -> Z.succ last.M.sl_hi

(* gamma_offsetmap le m M on a concrete bit array of length om_size m. *)
let gamma_om_ref le m (mem : cbit array) =
  Z.to_int (om_size_ref m) = Array.length mem
  && List.for_all
       (fun s ->
         let lo = zi s.M.sl_lo and hi = zi s.M.sl_hi in
         if vou_is_iso_ref s.M.sl_val then (
           let ok = ref true in
           for p = lo to hi do
             if not (gamma_bit_ref s.M.sl_val mem.(p)) then ok := false
           done;
           !ok)
         else
           let modu = zi s.M.sl_modu and rem = zi s.M.sl_rem in
           let first_base = let b = lo + rem in if b > lo then b - modu else b in
           let ok = ref true and base = ref first_base in
           while !base <= hi && !ok do
             let w_end = !base + modu - 1 in
             let a = max lo !base and b = min hi w_end in
             (if a <= b then
                if a = !base && b = w_end then (
                  let cw = Array.init modu (fun k -> mem.(!base + k)) in
                  if not (gamma_v_ref true modu s.M.sl_val cw) then ok := false)
                else (
                  let cw =
                    Array.init modu (fun k -> let p = !base + k in if p >= a && p <= b then mem.(p) else CB_uninit)
                  in
                  let v_rel = { M.vou_flags = vou_flags_v false true; vou_val = s.M.sl_val.M.vou_val } in
                  for p = a to b do
                    if not (gamma_bit_ref s.M.sl_val mem.(p)) then ok := false
                  done;
                  if !ok && not (gamma_v_ref true modu v_rel cw) then ok := false));
             base := !base + modu
           done;
           !ok)
       m

let vou_sem_included a b =
  let fa = a.M.vou_flags and fb = b.M.vou_flags in
  let flags_ok = (fa.M.v_init || not fb.M.v_init) && ((not fa.M.v_esc) || fb.M.v_esc) in
  flags_ok
  &&
  match a.M.vou_val, b.M.vou_val with
  | M.VBot, _ -> true
  | _, M.VTop -> true
  | M.VTop, _ -> false
  | M.VZero, M.VZero -> true
  | M.VZero, M.VBot -> false
  | M.VZero, M.VInt (lo, hi, r, m) -> gamma_ival_ref (M.IRange (lo, hi, r, m)) Z.zero
  | M.VInt _, M.VBot -> false
  | M.VInt (Some x, Some y, _, _), M.VZero -> Z.equal x Z.zero && Z.equal y Z.zero
  | M.VInt _, M.VZero -> false
  | M.VInt (Some x, Some y, _, _), M.VInt (l2, h2, r2, m2) when Z.equal x y ->
    gamma_ival_ref (M.IRange (l2, h2, r2, m2)) x
  | M.VInt (l1, h1, r1, m1), M.VInt (l2, h2, r2, m2) ->
    let lo_ok = match l2, l1 with None, _ -> true | Some _, None -> false | Some a2, Some a1 -> Z.leq a2 a1 in
    let hi_ok = match h2, h1 with None, _ -> true | Some _, None -> false | Some b2, Some b1 -> Z.leq b1 b2 in
    lo_ok && hi_ok && Z.equal (z_emod m1 m2) Z.zero && Z.equal (z_emod r1 m2) r2

(* A concrete integer value of a v_or_uninit (None if none). *)
let vou_sample v =
  match v.M.vou_val with
  | M.VBot -> None
  | M.VZero -> Some Z.zero
  | M.VTop -> Some (z (rng_int 256))
  | M.VInt (lo, hi, r, m) -> (
    match lo, hi with
    | Some a, Some b ->
      let n = Z.to_int (Z.min (z 64) (Z.fdiv (Z.sub b a) m)) in
      Some (Z.add a (Z.mul m (z (rng_int (n + 1)))))
    | Some a, None -> Some a
    | None, Some b -> Some b
    | None, None -> Some r)

let canon_slices (l : M.slice list) : M.slice list =
  let rec go acc = function
    | [] -> List.rev acc
    | s :: tl -> (
      match acc with
      | p :: acc' when slices_can_coalesce_ref p s -> go ({ p with M.sl_hi = s.M.sl_hi } :: acc') tl
      | _ -> go (s :: acc) tl)
  in
  go [] l

let iso_slice lo hi v = { M.sl_lo = z lo; sl_hi = z hi; sl_rem = Z.zero; sl_modu = Z.one; sl_val = v }

let om_iso size v = if size <= 0 then [] else [ iso_slice 0 (size - 1) v ]

(* Exact canonical offsetmap of a concrete bit array whose bytes are either
   fully initialized or fully uninitialized (a trailing partial byte must be
   all zero or all uninitialized). *)
let om_of_bits (mem : cbit array) : M.slice list =
  let n = Array.length mem in
  let slices = ref [] in
  let j = ref 0 in
  while !j < n do
    let hi = min (n - 1) (!j + 7) in
    let chunk = Array.sub mem !j (hi - !j + 1) in
    let s =
      if Array.for_all (fun c -> c = CB_uninit) chunk then iso_slice !j hi vou_uninit_r
      else if Array.for_all (fun c -> c = CB_bit false) chunk then iso_slice !j hi vou_zero_r
      else if hi - !j = 7 then (
        match cword_to_z_opt true chunk with
        | Some v ->
          { M.sl_lo = z !j; sl_hi = z hi; sl_rem = Z.zero; sl_modu = z 8;
            sl_val = vou_mk true false (M.VInt (Some v, Some v, Z.zero, Z.one)) }
        | None -> iso_slice !j hi vou_top_r)
      else iso_slice !j hi vou_top_r
    in
    slices := s :: !slices;
    j := hi + 1
  done;
  canon_slices (List.rev !slices)

(* ------------------------------------------------------------------------ *)
(* Base universe (one table for Frama-C bases and the model environment)    *)
(* ------------------------------------------------------------------------ *)

type ctx = {
  env : M.model_env;
  fcb : int -> Base.t; (* raises Not_found outside the context *)
  idb : Base.t -> int; (* raises Not_found outside the context *)
  ids : unit -> int list; (* ids with a known Frama-C base *)
}

let msize ctx b = msize_of_validity (ctx.env (z b)).M.bi_validity

let fsize ctx b =
  match Om.size_from_validity (Base.validity (ctx.fcb b)) with `Bottom -> None | `Value s -> Some s

let of_fc_validity = function
  | Base.Invalid -> M.VInvalid
  | Base.Empty -> M.VEmpty
  | Base.Known (a, b) -> M.VKnown (a, b)
  | Base.Unknown (a, Some k, m) -> M.VUnknown (a, k, m)
  | Base.Unknown (a, None, m) -> M.VUnknown (a, Z.pred a, m)
  | Base.Variable v -> M.VVariable (v.Base.weak, v.Base.min_alloc, v.Base.max_alloc)

let kind_of_fc_base = function
  | Base.Null -> M.BKNull
  | Base.Var (vi, _) -> if vi.Cil_types.vglob then M.BKGlobal else if vi.Cil_types.vformal then M.BKFormal else M.BKLocal
  | Base.CLogic_Var _ -> M.BKLogic
  | Base.Allocated _ -> M.BKAllocated
  | Base.Absolute _ -> M.BKAbsolute

let bi_of_fc_base ?kind b =
  { M.bi_kind = (match kind with Some k -> k | None -> kind_of_fc_base b);
    bi_validity = of_fc_validity (Base.validity b); bi_read_only = Base.is_read_only b }

let default_bi = { M.bi_kind = M.BKGlobal; bi_validity = M.VInvalid; bi_read_only = false }

let mk_typ ?(attrs = []) tnode = { Cil_types.tnode; tattr = attrs }

let char_array ?(const = false) nbytes =
  let loc = K.Current_loc.get () in
  let attrs = if const then [ ("const", []) ] else [] in
  mk_typ ~attrs (Cil_types.TArray (mk_typ ~attrs (Cil_types.TInt Cil_types.IChar), Some (Cil.integer ~loc nbytes)))

let fresh_name =
  let c = ref 0 in
  fun prefix -> incr c; Printf.sprintf "%s_%d" prefix !c

let mk_global ?const name nbytes = Base.of_varinfo (Cil.makeGlobalVar (fresh_name name) (char_array ?const nbytes))

let mk_memory_var name nbytes validity =
  Base.register_memory_var (Cil.makeGlobalVar ~source:false (fresh_name name) (char_array nbytes)) validity

let mk_allocated name nbytes ~weak ~min_alloc ~max_alloc =
  let vi = Cil.makeGlobalVar ~source:false (fresh_name name) (char_array nbytes) in
  Base.register_allocated_var vi Base.Malloc
    (Base.Variable (Base.create_variable_validity ~weak ~min_alloc:(z min_alloc) ~max_alloc:(z max_alloc)))

(* Fixed universe, ids 0..11. *)
let u_names =
  [| "NULL"; "g8"; "g32"; "g64"; "g128"; "l32"; "heap_strong64"; "heap_weak32_64"; "ro_g32";
     "empty"; "unknown_0_15_63"; "known_1_6" |]

let u_fc : Base.t array ref = ref [||]
let u_bi : M.base_info array ref = ref [||]
let u_tbl : (int, int) Hashtbl.t = Hashtbl.create 32

let build_universe () =
  let bases =
    [| Base.null; mk_global "dh_g8" 1; mk_global "dh_g32" 4; mk_global "dh_g64" 8; mk_global "dh_g128" 16;
       mk_global "dh_l32" 4;
       mk_allocated "dh_hs" 8 ~weak:false ~min_alloc:63 ~max_alloc:63;
       mk_allocated "dh_hw" 8 ~weak:true ~min_alloc:31 ~max_alloc:63;
       mk_global ~const:true "dh_ro" 4;
       mk_memory_var "dh_empty" 1 Base.Empty;
       mk_memory_var "dh_unk" 8 (Base.Unknown (Z.zero, Some (z 15), z 63));
       mk_memory_var "dh_k16" 1 (Base.Known (Z.one, z 6)) |]
  in
  u_fc := bases;
  u_bi := Array.mapi (fun i b -> bi_of_fc_base ?kind:(if i = 5 then Some M.BKLocal else None) b) bases;
  Array.iteri (fun i b -> Hashtbl.replace u_tbl (Base.id b) i) bases

let n_universe () = Array.length !u_fc

let uctx () =
  { env = (fun b -> let i = Z.to_int b in if Z.leq Z.zero b && i < n_universe () then !u_bi.(i) else default_bi);
    fcb = (fun i -> if i >= 0 && i < n_universe () then !u_fc.(i) else raise Not_found);
    idb = (fun b -> Hashtbl.find u_tbl (Base.id b));
    ids = (fun () -> List.init (n_universe ()) (fun i -> i)) }

let id_or_999 ctx b = try ctx.idb b with Not_found -> 999

(* ------------------------------------------------------------------------ *)
(* Conversions Model_core <-> Frama-C                                       *)
(* ------------------------------------------------------------------------ *)

let to_fc_ival = function
  | M.IBot -> Ival.bottom
  | M.IRange (lo, hi, rem, modu) -> Ival.inject_interval ~min:lo ~max:hi ~rem ~modu

let of_fc_ival (iv : Ival.t) : M.ival_in =
  if Ival.is_bottom iv then M.IBot
  else
    let lo, hi, rem, modu = Ival.min_max_r_mod iv in
    if lo <> None && opt_z_eq lo hi then M.IRange (lo, hi, Z.zero, Z.one)
    else if Z.leq modu Z.zero then M.IRange (lo, hi, Z.zero, Z.one)
    else M.IRange (lo, hi, z_emod rem modu, modu)

let fc_ival_mem iv p = (not (Ival.is_bottom iv)) && Ival.is_included (Ival.inject_singleton p) iv

let to_fc_itv = function M.IItvBot -> II.bottom | M.IItvTop -> II.top | M.IItvList l -> II.inject l

let of_fc_itv (s : II.t) : M.int_intervals =
  if II.equal s II.bottom then M.IItvBot else if II.is_top s then M.IItvTop else M.IItvList (II.project_set s)

let to_fc_scalar = function
  | M.VBot -> Vc.bottom
  | M.VZero -> Vc.inject_int Z.zero
  | M.VTop -> Vc.top_int
  | M.VInt (lo, hi, r, m) -> Vc.inject_ival (Ival.inject_interval ~min:lo ~max:hi ~rem:r ~modu:m)

let of_fc_scalar (v : Vc.t) : M.v_scalar =
  if Vc.is_bottom v then M.VBot
  else if Vc.is_topint v || Vc.is_imprecise v then M.VTop
  else
    try
      let iv = Vc.project_ival v in
      if Ival.is_bottom iv then M.VBot
      else if Ival.is_zero iv then M.VZero
      else
        let lo, hi, r, m = Ival.min_max_r_mod iv in
        if lo <> None && opt_z_eq lo hi then M.VInt (lo, hi, Z.zero, Z.one)
        else if Z.leq m Z.zero then M.VInt (lo, hi, Z.zero, Z.one)
        else if lo = None && hi = None && Z.equal m Z.one then M.VTop
        else M.VInt (lo, hi, z_emod r m, m)
    with _ -> M.VTop

let to_fc_vou (v : M.v_or_uninit) : Vou.t =
  Vou.make ~initialized:v.M.vou_flags.M.v_init ~escaping:v.M.vou_flags.M.v_esc (to_fc_scalar v.M.vou_val)

let of_fc_vou (v : Vou.t) : M.v_or_uninit =
  { M.vou_flags = vou_flags_v (Vou.is_initialized v) (not (Vou.is_noesc v)); vou_val = of_fc_scalar (Vou.get_v v) }

(* Frama-C offsetmaps of allocated bases span [0, max_allocable]; the model
   ones span [0, max_alloc]: pad / truncate when converting.  The padding
   (bits that no valid access reaches) is UNINITIALIZED: a Bottom padding
   would make every Frama-C narrow of two such states Bottom. *)
let to_fc_om ?size (m : M.slice list) : Om.t =
  let sz = match size with Some s -> Z.max s (om_size_ref m) | None -> om_size_ref m in
  if Z.leq sz Z.zero then Om.empty
  else
    List.fold_left
      (fun acc s ->
        Om.add ~exact:true (s.M.sl_lo, s.M.sl_hi) (to_fc_vou s.M.sl_val, s.M.sl_modu, Rel.sub_abs s.M.sl_rem Z.zero) acc)
      (Om.create_isotropic ~size:sz (if Z.gt sz (om_size_ref m) then Vou.uninitialized else Vou.bottom)) m

let om_truncate (m : M.slice list) sz =
  List.filter_map
    (fun s ->
      if Z.geq s.M.sl_lo sz then None
      else if Z.lt s.M.sl_hi sz then Some s
      else Some { s with M.sl_hi = Z.pred sz })
    m

let of_fc_om ?size (m : Om.t) : M.slice list =
  let l =
    List.rev
      (Om.fold
         (fun (lo, hi) (v, modu, rel) acc ->
           let vou = of_fc_vou v in
           let sl_rem, sl_modu =
             if vou_is_iso_ref vou then (Z.zero, Z.one) else (z_emod (Rel.add_abs Z.zero rel) modu, modu)
           in
           { M.sl_lo = lo; sl_hi = hi; sl_rem; sl_modu; sl_val = vou } :: acc)
         m [])
  in
  match size with Some s -> canon_slices (om_truncate l s) | None -> l

let to_fc_bs ctx = function
  | M.BSTop -> Base.SetLattice.top
  | M.BSFin l -> Base.SetLattice.inject (List.fold_left (fun s b -> Base.Hptset.add (ctx.fcb (zi b)) s) Base.Hptset.empty l)

let of_fc_bs ctx = function
  | Base.SetLattice.Top -> M.BSTop
  | Base.SetLattice.Set s -> M.BSFin (List.sort Z.compare (Base.Hptset.fold (fun b acc -> z (id_or_999 ctx b) :: acc) s []))

let sort_keys l = List.sort (fun (a, _) (b, _) -> Z.compare a b) l

exception Unrepresentable of string

let to_fc_zone ctx = function
  | M.ZTop (M.BSTop, _) -> MZ.top
  | M.ZTop (M.BSFin _, _) -> raise (Unrepresentable "Memory_zone.Top over a finite base set")
  | M.ZMap l -> List.fold_left (fun acc (b, s) -> MZ.add (ctx.fcb (zi b)) (to_fc_itv s) acc) MZ.bottom l

let of_fc_zone ctx (zn : MZ.t) : M.zone =
  match zn with
  | MZ.Top (Base.SetLattice.Top, _) -> M.ZTop (M.BSTop, Z.zero)
  | MZ.Top (s, _) -> M.ZTop (of_fc_bs ctx s, Z.zero)
  | MZ.Map _ -> M.ZMap (sort_keys (MZ.fold_i (fun b s acc -> (z (id_or_999 ctx b), of_fc_itv s) :: acc) zn []))

let to_fc_bits ctx = function
  | M.ABTop (M.BSTop, _) -> Bits.top
  | M.ABTop (bs, _) -> Bits.inject_top_origin Origin.unknown (Base.SetLattice.project (to_fc_bs ctx bs))
  | M.ABMap l -> List.fold_left (fun acc (b, iv) -> Bits.add (ctx.fcb (zi b)) (to_fc_ival iv) acc) Bits.bottom l

let to_fc_bytes ctx = function
  | M.ABTop (M.BSTop, _) -> Bytes_a.top
  | M.ABTop (bs, _) -> Bytes_a.inject_top_origin Origin.unknown (Base.SetLattice.project (to_fc_bs ctx bs))
  | M.ABMap l -> List.fold_left (fun acc (b, iv) -> Bytes_a.add (ctx.fcb (zi b)) (to_fc_ival iv) acc) Bytes_a.bottom l

let of_fc_bits ctx (a : Bits.t) : M.addr_bits =
  match a with
  | Bits.Top (Base.SetLattice.Top, _) -> M.ABTop (M.BSTop, Z.zero)
  | Bits.Top (s, _) -> M.ABTop (of_fc_bs ctx s, Z.zero)
  | Bits.Map _ -> M.ABMap (sort_keys (Bits.fold_i (fun b iv acc -> (z (id_or_999 ctx b), of_fc_ival iv) :: acc) a []))

let of_fc_bytes ctx (a : Bytes_a.t) : M.addr_bits =
  match a with
  | Bytes_a.Top (Base.SetLattice.Top, _) -> M.ABTop (M.BSTop, Z.zero)
  | Bytes_a.Top (s, _) -> M.ABTop (of_fc_bs ctx s, Z.zero)
  | Bytes_a.Map _ ->
    M.ABMap (sort_keys (Bytes_a.fold_i (fun b iv acc -> (z (id_or_999 ctx b), of_fc_ival iv) :: acc) a []))

(* Frama-C-native membership (no ival hull). *)
let fc_bits_mem ctx (a : Bits.t) b p =
  match a with
  | Bits.Top (Base.SetLattice.Top, _) -> b >= 0
  | Bits.Top (Base.SetLattice.Set s, _) -> ( try Base.Hptset.mem (ctx.fcb b) s with Not_found -> false)
  | Bits.Map _ -> ( try fc_ival_mem (Bits.find (ctx.fcb b) a) p with Not_found -> false)

let fc_bytes_mem ctx (a : Bytes_a.t) b p =
  match a with
  | Bytes_a.Top (Base.SetLattice.Top, _) -> b >= 0
  | Bytes_a.Top (Base.SetLattice.Set s, _) -> ( try Base.Hptset.mem (ctx.fcb b) s with Not_found -> false)
  | Bytes_a.Map _ -> ( try fc_ival_mem (Bytes_a.find (ctx.fcb b) a) p with Not_found -> false)

let to_fc_size = function M.SValue n -> `Value n | M.STop -> `Top
let to_fc_loc ctx (l : M.location) = Loc.make (to_fc_bits ctx l.M.loc_addr) (to_fc_size l.M.loc_size)

let of_fc_loc ctx (l : Loc.t) : M.location =
  { M.loc_addr = of_fc_bits ctx l.Loc.addr;
    loc_size = (match l.Loc.size with `Value n -> M.SValue n | `Top -> M.STop) }

let to_fc_model ctx (st : M.model) : FM.t =
  match st with
  | M.MBottom -> FM.bottom
  | M.MTop -> FM.top
  | M.MMap l ->
    List.fold_left
      (fun acc (b, om) ->
        let bi = ctx.fcb (zi b) in
        FM.add_base bi (to_fc_om ?size:(fsize ctx (zi b)) om) acc)
      FM.empty_map l

let of_fc_model ctx (st : FM.t) : M.model =
  match st with
  | FM.Bottom -> M.MBottom
  | FM.Top -> M.MTop
  | FM.Map mm ->
    M.MMap
      (sort_keys
         (FM.fold
            (fun b om acc ->
              let id = id_or_999 ctx b in
              let size = if id = 999 then None else msize ctx id in
              (z id, of_fc_om ?size om) :: acc)
            mm []))

let to_fc_access ak n =
  match ak with
  | M.AKRead -> Base.Read n
  | M.AKWrite -> Base.Write n
  | M.AKObjectPointer -> Base.Object_pointer
  | M.AKAnyPointer -> Base.Any_pointer

let to_fc_loc_access = function
  | M.AKRead -> Loc.Read
  | M.AKWrite -> Loc.Write
  | M.AKObjectPointer -> Loc.Object_pointer
  | M.AKAnyPointer -> Loc.Any_pointer

(* ------------------------------------------------------------------------ *)
(* Pretty printers                                                          *)
(* ------------------------------------------------------------------------ *)

let pp_oz = function None -> "--" | Some x -> Z.to_string x

let pp_ival = function
  | M.IBot -> "Bot"
  | M.IRange (lo, hi, r, m) ->
    if lo <> None && opt_z_eq lo hi then "{" ^ pp_oz lo ^ "}"
    else Printf.sprintf "[%s..%s],%s%%%s" (pp_oz lo) (pp_oz hi) (Z.to_string r) (Z.to_string m)

let pp_itv = function
  | M.IItvBot -> "Bot"
  | M.IItvTop -> "Top"
  | M.IItvList l -> String.concat "U" (List.map (fun (a, b) -> Printf.sprintf "[%s..%s]" (Z.to_string a) (Z.to_string b)) l)

let pp_bs = function
  | M.BSTop -> "AllBases"
  | M.BSFin l -> "{" ^ String.concat "," (List.map Z.to_string l) ^ "}"

let pp_zone = function
  | M.ZTop (bs, _) -> "ZTop" ^ pp_bs bs
  | M.ZMap [] -> "ZBot"
  | M.ZMap l -> "{" ^ String.concat "; " (List.map (fun (b, s) -> "b" ^ Z.to_string b ^ ":" ^ pp_itv s) l) ^ "}"

let pp_addr = function
  | M.ABTop (bs, _) -> "ABTop" ^ pp_bs bs
  | M.ABMap [] -> "ABBot"
  | M.ABMap l -> "{" ^ String.concat "; " (List.map (fun (b, iv) -> "b" ^ Z.to_string b ^ ":" ^ pp_ival iv) l) ^ "}"

let pp_size = function M.SValue n -> Z.to_string n | M.STop -> "Top"
let pp_loc (l : M.location) = pp_addr l.M.loc_addr ^ "/" ^ pp_size l.M.loc_size

let pp_scalar = function
  | M.VBot -> "Bot"
  | M.VZero -> "0"
  | M.VTop -> "Top"
  | M.VInt (lo, hi, r, m) -> pp_ival (M.IRange (lo, hi, r, m))

let pp_vou v =
  pp_scalar v.M.vou_val
  ^ (if v.M.vou_flags.M.v_init then "" else "|UNINIT")
  ^ if v.M.vou_flags.M.v_esc then "|ESC" else ""

let pp_om m =
  "["
  ^ String.concat ";"
      (List.map
         (fun s ->
           Printf.sprintf "%s..%s:%s%s" (Z.to_string s.M.sl_lo) (Z.to_string s.M.sl_hi) (pp_vou s.M.sl_val)
             (if Z.equal s.M.sl_modu Z.one then "" else Printf.sprintf "@%s%%%s" (Z.to_string s.M.sl_rem) (Z.to_string s.M.sl_modu)))
         m)
  ^ "]"

let pp_model = function
  | M.MBottom -> "Bottom"
  | M.MTop -> "Top"
  | M.MMap l -> "{" ^ String.concat " " (List.map (fun (b, om) -> "b" ^ Z.to_string b ^ "=" ^ pp_om om) l) ^ "}"

let pp_bo bo = String.concat ";" (List.map (fun ((a, b), v) -> Printf.sprintf "%s..%s:%b" (Z.to_string a) (Z.to_string b) v) bo)

let pp_lmb = function
  | M.LMBBottom -> "Bottom"
  | M.LMBTop -> "Top"
  | M.LMBMap l -> "{" ^ String.concat " " (List.map (fun (b, bo) -> "b" ^ Z.to_string b ^ "=[" ^ pp_bo bo ^ "]") l) ^ "}"

let pp_obool = function None -> "Bottom" | Some b -> string_of_bool b
let fmt_fc pp x = Format.asprintf "%a" pp x

let clean_exn exn =
  let raw =
    match exn with
    | K.Log.AbortFatal ev -> "AbortFatal: " ^ K.Rich_text.plain ev.K.Log.evt_message
    | K.Log.AbortError ev -> "AbortError: " ^ K.Rich_text.plain ev.K.Log.evt_message
    | _ -> Printexc.to_string exn
  in
  raw |> String.split_on_char '\n' |> List.map String.trim |> List.filter (fun s -> s <> "") |> String.concat " "

(* ------------------------------------------------------------------------ *)
(* Statistics                                                               *)
(* ------------------------------------------------------------------------ *)

type track = { mutable total : int; mutable wf_failures : int; mutable soundness_failures : int; mutable crashes : int; mutable design : int }

type prec = {
  mutable equal : int;
  mutable mc_tighter : int;
  mutable fc_tighter : int;
  mutable incomparable : int;
  mutable skipped_unsound : int;
}

type opst = { op : string; mutable cases : int; mc : track; fc : track; pr : prec }
type pk = Equal | McT | FcT | Incomp
type sample = { s_track : string; s_op : string; s_kind : string; s_detail : string }

let mk_track () = { total = 0; wf_failures = 0; soundness_failures = 0; crashes = 0; design = 0 }
let mk_prec () = { equal = 0; mc_tighter = 0; fc_tighter = 0; incomparable = 0; skipped_unsound = 0 }
let op_table : (string, opst) Hashtbl.t = Hashtbl.create 128
let op_order : string list ref = ref []
let failure_samples : sample list ref = ref []
let n_samples = ref 0
let fc_failure_kinds : (string, int * string) Hashtbl.t = Hashtbl.create 32

let get_op name =
  match Hashtbl.find_opt op_table name with
  | Some o -> o
  | None ->
    let o = { op = name; cases = 0; mc = mk_track (); fc = mk_track (); pr = mk_prec () } in
    Hashtbl.add op_table name o;
    op_order := name :: !op_order;
    o

(* Lazily printed description of the current inputs, appended to samples. *)
let case_ctx : (unit -> string) ref = ref (fun () -> "")
let set_ctx f = case_ctx := f
let prec_samples : sample list ref = ref []

let with_ctx detail =
  let c = try !case_ctx () with _ -> "?" in
  if c = "" then detail else detail ^ " | in: " ^ c

let record_sample track op kind detail =
  let detail = with_ctx detail in
  (if track = "framac" then
     let key = op ^ "/" ^ kind in
     match Hashtbl.find_opt fc_failure_kinds key with
     | Some (n, d) -> Hashtbl.replace fc_failure_kinds key (n + 1, d)
     | None -> Hashtbl.replace fc_failure_kinds key (1, detail));
  let per_op = List.length (List.filter (fun s -> s.s_op = op && s.s_track = track) !failure_samples) in
  if !n_samples < 80 && per_op < 3 then (
    incr n_samples;
    failure_samples := { s_track = track; s_op = op; s_kind = kind; s_detail = detail } :: !failure_samples)

let record_prec p = function
  | Equal -> p.equal <- p.equal + 1
  | McT -> p.mc_tighter <- p.mc_tighter + 1
  | FcT -> p.fc_tighter <- p.fc_tighter + 1
  | Incomp -> p.incomparable <- p.incomparable + 1

let under_ops =
  [ "api_ab_to_bytes_under"; "api_loc_enumerate_bits_under"; "api_loc_enumerate_valid_bits_under"; "api_z_link";
    "api_loc_enumerate_bits_under_ext"; "api_loc_enumerate_valid_bits_under_ext" ]

let guard f = try Ok (f ()) with Stack_overflow -> Error "Stack_overflow" | exn -> Error (clean_exn exn)

(* Attribution of every Frama-C failure of the random suites to a known
   defect signature (computed from the inputs), or "unexplained". *)
let fc_attr : (string, int) Hashtbl.t = Hashtbl.create 16
let unexplained_samples : sample list ref = ref []

let attribute op kind detail (attr : (unit -> string option) option) =
  let id =
    if String.length detail > 7 && String.sub detail 0 7 = "design:" then Some "design_assumption"
    else match attr with Some f -> (try f () with _ -> None) | None -> None
  in
  let key = match id with Some i -> i | None -> "unexplained" in
  Hashtbl.replace fc_attr key (1 + Option.value (Hashtbl.find_opt fc_attr key) ~default:0);
  if id = None && List.length !unexplained_samples < 30 then
    unexplained_samples := { s_track = "framac"; s_op = op; s_kind = kind; s_detail = with_ctx detail } :: !unexplained_samples

let has_prefix p s = String.length s >= String.length p && String.sub s 0 (String.length p) = p

(* One differential case.  [mc_sound]/[fc_sound] return [Some detail] on a
   soundness failure.  [fc = None]: no Frama-C counterpart for this input. *)
let run_case ?(pf : ('b -> string) option) ?(attr : (unit -> string option) option) op ~(mc : unit -> 'a)
    ~(mc_wf : 'a -> bool) ~(mc_sound : 'a -> string option) ~(pm : 'a -> string)
    ~(fc : (unit -> 'b) option) ~(fc_sound : 'b -> string option) ~(cmp : 'a -> 'b -> pk) =
  let o = get_op op in
  o.cases <- o.cases + 1;
  o.mc.total <- o.mc.total + 1;
  let mres = guard mc in
  let mok =
    match mres with
    | Error e ->
      o.mc.crashes <- o.mc.crashes + 1;
      record_sample "model_core" op "crash" e;
      None
    | Ok r -> (
      if not (try mc_wf r with _ -> false) then (
        o.mc.wf_failures <- o.mc.wf_failures + 1;
        record_sample "model_core" op "wf" ("ill-formed output " ^ (try pm r with _ -> "?"));
        None)
      else
        match (try mc_sound r with e -> Some ("checker exception " ^ clean_exn e)) with
        | None -> Some r
        | Some d ->
          o.mc.soundness_failures <- o.mc.soundness_failures + 1;
          record_sample "model_core" op "soundness" (d ^ " | out=" ^ (try pm r with _ -> "?"));
          None)
  in
  match fc with
  | None -> ()
  | Some f -> (
    o.fc.total <- o.fc.total + 1;
    let fok =
      match guard f with
      | Error e ->
        o.fc.crashes <- o.fc.crashes + 1;
        record_sample "framac" op "crash" e;
        attribute op "crash" e attr;
        None
      | Ok r -> (
        match (try fc_sound r with e -> Some ("checker exception " ^ clean_exn e)) with
        | None -> Some r
        (* "reduce:" properties (result included in the input) are theorems of
           the model, but only a precision matter for Frama-C. *)
        | Some d when has_prefix "reduce:" d -> Some r
        | Some d ->
          if has_prefix "design:" d then o.fc.design <- o.fc.design + 1 else o.fc.soundness_failures <- o.fc.soundness_failures + 1;
          record_sample "framac" op (if has_prefix "design:" d then "design_assumption" else "soundness") d;
          attribute op "soundness" d attr;
          None)
    in
    match mok, fok with
    | Some a, Some b ->
      let k = try cmp a b with _ -> Incomp in
      (* under-approximations: the larger result is the tighter one *)
      let k = if List.mem op under_ops then (match k with McT -> FcT | FcT -> McT | x -> x) else k in
      record_prec o.pr k;
      if (k = FcT || k = Incomp)
         && List.length (List.filter (fun s -> s.s_op = op) !prec_samples) < 2 && List.length !prec_samples < 40 then
        prec_samples :=
          { s_track = "precision"; s_op = op; s_kind = (if k = FcT then "framac_tighter" else "incomparable");
            s_detail = with_ctx ("model_core=" ^ (try pm a with _ -> "?") ^ " framac=" ^ (match pf with Some p -> (try p b with _ -> "?") | None -> "n/a")) }
          :: !prec_samples
    | _ -> o.pr.skipped_unsound <- o.pr.skipped_unsound + 1)

let cmp_sets (a : bool array) (b : bool array) =
  let ab = ref true and ba = ref true in
  Array.iteri (fun i x -> if x && not b.(i) then ab := false; if b.(i) && not x then ba := false) a;
  match !ab, !ba with true, true -> Equal | true, false -> McT | false, true -> FcT | false, false -> Incomp

(* "may" answers: false is tighter; "must" answers: true is tighter. *)
let cmp_may a b = if a = b then Equal else if not a then McT else FcT
let cmp_must a b = if a = b then Equal else if a then McT else FcT
let cmp_eq a b = if a = b then Equal else Incomp

let cmp_vou a b =
  match vou_sem_included a b, vou_sem_included b a with
  | true, true -> Equal
  | true, false -> McT
  | false, true -> FcT
  | false, false -> Incomp

let ok_if b msg = if b then None else Some msg

(* ------------------------------------------------------------------------ *)
(* Sampled point sets on the universe                                       *)
(* ------------------------------------------------------------------------ *)

let sample_bases = 13 (* ids 0..12; 12 is outside the universe *)

let sample_offs =
  Array.of_list
    (List.map z
       (List.init 9 (fun i -> i - 9) @ List.init 200 (fun i -> i) @ List.init 220 (fun i -> 200 + (2 * i))
       @ [ 641; 700; 1000; 1001 ])
    @ [ Z.shift_left Z.one 40 ])

let n_offs = Array.length sample_offs
let pset (mem : int -> Z.t -> bool) = Array.init (sample_bases * n_offs) (fun i -> mem (i / n_offs) sample_offs.(i mod n_offs))

let subset_detail what (a : bool array) (b : bool array) =
  let bad = ref None in
  Array.iteri (fun i x -> if x && (not b.(i)) && !bad = None then bad := Some i) a;
  match !bad with
  | None -> None
  | Some i -> Some (Printf.sprintf "%s: point (b%d,%s) missing" what (i / n_offs) (Z.to_string sample_offs.(i mod n_offs)))

let bs_mem_ref b = function M.BSTop -> b >= 0 | M.BSFin l -> List.exists (Z.equal (z b)) l

let wf_bs_ref = function
  | M.BSTop -> true
  | M.BSFin l ->
    let rec sorted = function [] | [ _ ] -> true | a :: (b :: _ as r) -> Z.lt a b && sorted r in
    sorted l && List.for_all (fun b -> Z.geq b Z.zero) l

let keys_sorted l =
  let rec go = function [] | [ _ ] -> true | (a, _) :: ((b, _) :: _ as r) -> Z.lt a b && go r in
  go l

let wf_zone_ref = function
  | M.ZTop (bs, _) -> wf_bs_ref bs
  | M.ZMap l -> keys_sorted l && List.for_all (fun (b, s) -> Z.geq b Z.zero && wf_itv_ref s && s <> M.IItvBot) l

let gamma_zone_ref zn b p =
  match zn with
  | M.ZTop (bs, _) -> bs_mem_ref b bs
  | M.ZMap l -> ( match List.assoc_opt (z b) (List.map (fun (k, v) -> (k, v)) l) with Some s -> gamma_itv_ref s p | None -> false)

let zone_set zn = pset (gamma_zone_ref zn)

let wf_addr_ref = function
  | M.ABTop (bs, _) -> wf_bs_ref bs
  | M.ABMap l -> keys_sorted l && List.for_all (fun (b, iv) -> Z.geq b Z.zero && wf_ival_ref iv && iv <> M.IBot) l

let addr_find a b = match a with M.ABMap l -> List.find_opt (fun (k, _) -> Z.equal k (z b)) l |> Option.map snd | M.ABTop _ -> None

let gamma_addr_ref a b o =
  match a with
  | M.ABTop (bs, _) -> bs_mem_ref b bs
  | M.ABMap _ -> ( match addr_find a b with Some iv -> gamma_ival_ref iv o | None -> false)

let addr_set a = pset (gamma_addr_ref a)

let wf_loc_ref (l : M.location) =
  wf_addr_ref l.M.loc_addr && match l.M.loc_size with M.SValue n -> Z.geq n Z.zero | M.STop -> true

(* Offsets of an address in base b (bounded window; None for a Top address). *)
let addr_offsets a b =
  match a with
  | M.ABTop (bs, _) -> if bs_mem_ref b bs then None else Some []
  | M.ABMap _ -> ( match addr_find a b with Some iv -> Some (ival_points_in iv (z (-1100)) (z 2100)) | None -> Some [])

(* ------------------------------------------------------------------------ *)
(* Generators                                                               *)
(* ------------------------------------------------------------------------ *)

let valid_ids = [| 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11 |]
let any_ids = [| 0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11 |]

let normalize_itvs l =
  let l = List.sort (fun (a, _) (b, _) -> compare a b) l in
  let rec go acc = function
    | [] -> List.rev acc
    | (a, b) :: tl -> (
      match acc with
      | (pa, pb) :: acc' when a <= pb + 1 -> go ((pa, max pb b) :: acc') tl
      | _ -> go ((a, b) :: acc) tl)
  in
  go [] l

let rand_itvs () =
  if rng_int 12 = 0 then M.IItvTop
  else
    let k = rng_range 1 3 in
    let l = List.init k (fun _ -> let a = rng_range (-4) 136 in (a, a + rng_int (if rng_bool () then 8 else 40))) in
    M.IItvList (List.map (fun (a, b) -> (z a, z b)) (normalize_itvs l))

let rand_bs () =
  if rng_int 6 = 0 then M.BSTop
  else M.BSFin (List.map z (List.sort_uniq compare (List.init (rng_int 4) (fun _ -> pick any_ids))))

let rand_zone () =
  match rng_int 14 with
  | 0 -> M.ZTop (M.BSTop, Z.zero)
  | 1 -> M.ZMap []
  | _ ->
    let ids = List.sort_uniq compare (List.init (rng_range 1 3) (fun _ -> pick any_ids)) in
    M.ZMap (List.map (fun b -> (z b, rand_itvs ())) ids)

let mk_range lo hi rem modu = (* lo, hi already congruent *) M.IRange (lo, hi, rem, modu)

let rand_ival () =
  match rng_int 12 with
  | 0 -> M.IRange (None, None, Z.zero, Z.one)
  | 1 ->
    let m = pick [| 1; 8 |] in
    let a = rng_range 0 8 * m in
    mk_range (Some (z a)) None (z_emod (z a) (z m)) (z m)
  | 2 | 3 | 4 | 5 ->
    let o = if rng_int 4 = 0 then rng_range (-8) 136 else 8 * rng_range (-1) 17 in
    M.IRange (Some (z o), Some (z o), Z.zero, Z.one)
  | _ ->
    let m = pick [| 1; 2; 8; 8; 16; 32 |] in
    let r = if m = 1 then 0 else if rng_int 3 = 0 then rng_int m else 0 in
    let a = (rng_range (-1) 12 * m) + r in
    let k = rng_range 1 5 in
    mk_range (Some (z a)) (Some (z (a + (k * m)))) (z r) (z m)

let rand_addr () =
  match rng_int 16 with
  | 0 -> M.ABTop (M.BSTop, Z.zero)
  | 1 -> M.ABTop (M.BSFin (List.map z (List.sort_uniq compare [ 0; pick valid_ids; pick valid_ids ])), Z.zero)
  | 2 -> M.ABMap []
  | _ ->
    let ids = List.sort_uniq compare (List.init (if rng_int 3 = 0 then 2 else 1) (fun _ -> pick any_ids)) in
    M.ABMap (List.map (fun b -> (z b, rand_ival ())) ids)

let rand_size () =
  match rng_int 14 with
  | 0 -> M.STop
  | 1 -> M.SValue (z 1)
  | 2 -> M.SValue (z 0)
  | _ -> M.SValue (z (pick [| 8; 8; 16; 32; 64 |]))

let rand_loc () = { M.loc_addr = rand_addr (); loc_size = rand_size () }
let rand_ak () = pick [| M.AKRead; M.AKRead; M.AKWrite; M.AKWrite; M.AKObjectPointer; M.AKAnyPointer |]

let ival_single o = M.IRange (Some o, Some o, Z.zero, Z.one)
let loc1 b o n = { M.loc_addr = M.ABMap [ (z b, ival_single (z o)) ]; loc_size = M.SValue (z n) }

(* ------------------------------------------------------------------------ *)
(* Suite 1: Memory_zone                                                     *)
(* ------------------------------------------------------------------------ *)

let fc_bs_mem ctx s b =
  match s with
  | Base.SetLattice.Top -> b >= 0
  | Base.SetLattice.Set hs -> ( try Base.Hptset.mem (ctx.fcb b) hs with Not_found -> false)

let bs_set bs = Array.init sample_bases (fun b -> bs_mem_ref b bs)
let fc_bs_set ctx s = Array.init sample_bases (fun b -> fc_bs_mem ctx s b)

let fc_zone_set ctx zn = zone_set (of_fc_zone ctx zn)

let zone_suite ctx =
  let env = ctx.env in
  let rec loop i =
    if i < random_cases + 12 then (
      let edge = i < 12 in
      let z1 = if edge then (match i mod 4 with 0 -> M.ZTop (M.BSTop, Z.zero) | 1 -> M.ZMap [] | _ -> rand_zone ()) else rand_zone () in
      let z2 = if edge then (match i / 4 with 0 -> M.ZMap [] | 1 -> M.ZTop (M.BSTop, Z.zero) | _ -> rand_zone ()) else rand_zone () in
      let s1 = rand_bs () and s2 = rand_bs () in
      let fz1 () = to_fc_zone ctx z1 and fz2 () = to_fc_zone ctx z2 in
      let set1 = zone_set z1 and set2 = zone_set z2 in
      set_ctx (fun () -> Printf.sprintf "z1=%s z2=%s s1=%s s2=%s" (pp_zone z1) (pp_zone z2) (pp_bs s1) (pp_bs s2));
      (* base sets *)
      let in_both f = Array.init sample_bases (fun b -> f (bs_mem_ref b s1) (bs_mem_ref b s2)) in
      let bsub a b = let r = ref None in Array.iteri (fun i x -> if x && not b.(i) && !r = None then r := Some (Printf.sprintf "base %d" i)) a; !r in
      run_case "api_bs_union" ~mc:(fun () -> M.api_bs_union s1 s2) ~mc_wf:wf_bs_ref ~pm:pp_bs
        ~mc_sound:(fun r -> bsub (in_both ( || )) (bs_set r))
        ~fc:(Some (fun () -> Base.SetLattice.join (to_fc_bs ctx s1) (to_fc_bs ctx s2)))
        ~fc_sound:(fun r -> bsub (in_both ( || )) (fc_bs_set ctx r))
        ~cmp:(fun a b -> cmp_sets (bs_set a) (fc_bs_set ctx b));
      run_case "api_bs_inter" ~mc:(fun () -> M.api_bs_inter s1 s2) ~mc_wf:wf_bs_ref ~pm:pp_bs
        ~mc_sound:(fun r -> bsub (in_both ( && )) (bs_set r))
        ~fc:(Some (fun () -> Base.SetLattice.inter (to_fc_bs ctx s1) (to_fc_bs ctx s2)))
        ~fc_sound:(fun r -> bsub (in_both ( && )) (fc_bs_set ctx r))
        ~cmp:(fun a b -> cmp_sets (bs_set a) (fc_bs_set ctx b));
      let incl_ok r = if r then bsub (bs_set s1) (bs_set s2) else None in
      run_case "api_bs_included" ~mc:(fun () -> M.api_bs_included s1 s2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:incl_ok ~fc:(Some (fun () -> Base.SetLattice.is_included (to_fc_bs ctx s1) (to_fc_bs ctx s2)))
        ~fc_sound:incl_ok ~cmp:cmp_must;
      let inter_ok r = if r then None else ok_if (not (Array.exists (fun x -> x) (in_both ( && )))) "said disjoint" in
      run_case "api_bs_intersects" ~mc:(fun () -> M.api_bs_intersects s1 s2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:inter_ok ~fc:(Some (fun () -> Base.SetLattice.intersects (to_fc_bs ctx s1) (to_fc_bs ctx s2)))
        ~fc_sound:inter_ok ~cmp:cmp_may;
      (* zone constants and tests *)
      if i = 0 then (
        run_case "api_z_bottom" ~mc:(fun () -> M.api_z_bottom) ~mc_wf:wf_zone_ref ~pm:pp_zone
          ~mc_sound:(fun r -> ok_if (not (Array.exists (fun x -> x) (zone_set r))) "bottom not empty")
          ~fc:(Some (fun () -> MZ.bottom)) ~fc_sound:(fun _ -> None)
          ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b));
        run_case "api_z_top" ~mc:(fun () -> M.api_z_top) ~mc_wf:wf_zone_ref ~pm:pp_zone
          ~mc_sound:(fun r -> subset_detail "top" (pset (fun b _ -> b >= 0)) (zone_set r))
          ~fc:(Some (fun () -> MZ.top)) ~fc_sound:(fun r -> subset_detail "top" (pset (fun b _ -> b >= 0)) (fc_zone_set ctx r))
          ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b)));
      let is_bot_ok r = if r then ok_if (not (Array.exists (fun x -> x) set1)) "is_bottom on non-empty" else None in
      run_case "api_z_is_bottom" ~mc:(fun () -> M.api_z_is_bottom z1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:is_bot_ok ~fc:(Some (fun () -> MZ.is_bottom (fz1 ()))) ~fc_sound:is_bot_ok ~cmp:cmp_eq;
      let is_top_ok r = if r then subset_detail "is_top" (pset (fun b _ -> b >= 0)) set1 else None in
      run_case "api_z_is_top" ~mc:(fun () -> M.api_z_is_top z1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:is_top_ok ~fc:(Some (fun () -> MZ.is_top (fz1 ()))) ~fc_sound:is_top_ok ~cmp:cmp_eq;
      let b = pick any_ids and s = rand_itvs () in
      let s = if s = M.IItvBot then M.IItvTop else s in
      let inj = pset (fun b' p -> b' = b && gamma_itv_ref s p) in
      run_case "api_z_inject" ~mc:(fun () -> M.api_z_inject (z b) s) ~mc_wf:wf_zone_ref ~pm:pp_zone
        ~mc_sound:(fun r -> subset_detail "inject" inj (zone_set r))
        ~fc:(Some (fun () -> MZ.inject (ctx.fcb b) (to_fc_itv s)))
        ~fc_sound:(fun r -> subset_detail "inject" inj (fc_zone_set ctx r))
        ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b));
      let added = pset (fun b' p -> (b' = b && gamma_itv_ref s p) || (b' <> b && gamma_zone_ref z1 b' p)) in
      run_case "api_z_add" ~mc:(fun () -> M.api_z_add (z b) s z1) ~mc_wf:wf_zone_ref ~pm:pp_zone
        ~mc_sound:(fun r -> subset_detail "add" added (zone_set r))
        ~fc:(Some (fun () -> MZ.add (ctx.fcb b) (to_fc_itv s) (fz1 ())))
        ~fc_sound:(fun r -> subset_detail "add" added (fc_zone_set ctx r))
        ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b));
      let fset s = Array.init n_offs (fun k -> gamma_itv_ref s sample_offs.(k)) in
      let row = Array.init n_offs (fun k -> set1.((b * n_offs) + k)) in
      let find_ok s = let r = ref None in Array.iteri (fun k x -> if x && not (fset s).(k) && !r = None then r := Some "find misses a bit") row; !r in
      run_case "api_z_find" ~mc:(fun () -> M.api_z_find (z b) z1) ~mc_wf:wf_itv_ref ~pm:pp_itv ~mc_sound:find_ok
        ~fc:(Some (fun () -> of_fc_itv (MZ.find (ctx.fcb b) (fz1 ())))) ~fc_sound:find_ok
        ~cmp:(fun a b -> let fa = fset a and fb = fset b in cmp_sets fa fb);
      let memb_ok r = if r then None else ok_if (not (Array.exists (fun x -> x) row)) "mem_base false on a bound base" in
      run_case "api_z_mem_base" ~mc:(fun () -> M.api_z_mem_base (z b) z1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:memb_ok ~fc:(Some (fun () -> MZ.mem_base (ctx.fcb b) (fz1 ()))) ~fc_sound:memb_ok ~cmp:cmp_may;
      let bases_of set = Array.init sample_bases (fun b -> let r = ref false in for k = 0 to n_offs - 1 do if set.((b * n_offs) + k) then r := true done; !r) in
      run_case "api_z_get_bases" ~mc:(fun () -> M.api_z_get_bases z1) ~mc_wf:wf_bs_ref ~pm:pp_bs
        ~mc_sound:(fun r -> bsub (bases_of set1) (bs_set r))
        ~fc:(Some (fun () -> MZ.get_bases (fz1 ())))
        ~fc_sound:(fun r -> bsub (bases_of set1) (fc_bs_set ctx r))
        ~cmp:(fun a b -> cmp_sets (bs_set a) (fc_bs_set ctx b));
      (* of_bases *)
      let l = List.sort_uniq compare (List.init (rng_range 1 3) (fun _ -> pick valid_ids)) in
      let cover = pset (fun b' p -> List.mem b' l && match msize ctx b' with Some sz -> Z.leq Z.zero p && Z.lt p sz | None -> false) in
      run_case "api_z_of_bases" ~mc:(fun () -> M.api_z_of_bases env (List.map z l)) ~mc_wf:wf_zone_ref ~pm:pp_zone
        ~mc_sound:(fun r -> subset_detail "of_bases" cover (zone_set r))
        ~fc:(Some (fun () -> MZ.of_bases (List.fold_left (fun s b -> Base.Hptset.add (ctx.fcb b) s) Base.Hptset.empty l)))
        ~fc_sound:(fun r -> subset_detail "of_bases" cover (fc_zone_set ctx r))
        ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b));
      let zincl_ok r = if r then subset_detail "is_included" set1 set2 else None in
      run_case "api_z_is_included" ~mc:(fun () -> M.api_z_is_included z1 z2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:zincl_ok ~fc:(Some (fun () -> MZ.is_included (fz1 ()) (fz2 ()))) ~fc_sound:zincl_ok ~cmp:cmp_must;
      let un = Array.mapi (fun k x -> x || set2.(k)) set1 and inter = Array.mapi (fun k x -> x && set2.(k)) set1 in
      let diff = Array.mapi (fun k x -> x && not set2.(k)) set1 in
      let zcase name mcf fcf want =
        run_case name ~pf:(fun r -> pp_zone (of_fc_zone ctx r)) ~mc:mcf ~mc_wf:wf_zone_ref ~pm:pp_zone
          ~mc_sound:(fun r -> want (zone_set r)) ~fc:(Some fcf)
          ~fc_sound:(fun r -> want (fc_zone_set ctx r))
          ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b))
      in
      zcase "api_z_join" (fun () -> M.api_z_join z1 z2) (fun () -> MZ.join (fz1 ()) (fz2 ())) (subset_detail "join" un);
      zcase "api_z_narrow" (fun () -> M.api_z_narrow z1 z2) (fun () -> MZ.narrow (fz1 ()) (fz2 ())) (subset_detail "narrow" inter);
      zcase "api_z_diff" (fun () -> M.api_z_diff z1 z2) (fun () -> MZ.diff (fz1 ()) (fz2 ()))
        (fun r -> match subset_detail "diff" diff r with Some d -> Some d | None -> subset_detail "reduce: diff" r set1);
      zcase "api_z_link" (fun () -> M.api_z_link z1 z2) (fun () -> MZ.link (fz1 ()) (fz2 ())) (fun r -> subset_detail "link-under" r un);
      let zint_ok r = if r then None else ok_if (not (Array.exists (fun x -> x) inter)) "intersects=false on overlapping zones" in
      run_case "api_z_intersects" ~mc:(fun () -> M.api_z_intersects z1 z2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:zint_ok ~fc:(Some (fun () -> MZ.intersects (fz1 ()) (fz2 ()))) ~fc_sound:zint_ok ~cmp:cmp_may;
      let valid_bit b p = b < n_universe () && match validity_bounds_ref (env (z b)).M.bi_validity with Some (lo, hi) -> Z.leq lo p && Z.leq p hi | None -> false in
      let vinter = Array.mapi (fun k x -> x && valid_bit (k / n_offs) sample_offs.(k mod n_offs)) inter in
      let zvint_ok r = if r then None else ok_if (not (Array.exists (fun x -> x) vinter)) "valid_intersects=false on a shared valid bit" in
      run_case "api_z_valid_intersects" ~mc:(fun () -> M.api_z_valid_intersects env z1 z2) ~mc_wf:(fun _ -> true)
        ~pm:string_of_bool ~mc_sound:zvint_ok ~fc:(Some (fun () -> MZ.valid_intersects (fz1 ()) (fz2 ())))
        ~fc_sound:zvint_ok ~cmp:cmp_may;
      let vrow s = Array.init n_offs (fun k -> gamma_itv_ref s sample_offs.(k)) in
      let vwant = Array.init n_offs (fun k -> valid_bit b sample_offs.(k)) in
      let vit_ok s = let r = ref None in Array.iteri (fun k x -> if x && not (vrow s).(k) && !r = None then r := Some "valid bit missing") vwant; !r in
      run_case "api_valid_itvs" ~mc:(fun () -> M.api_valid_itvs env (z b)) ~mc_wf:wf_itv_ref ~pm:pp_itv ~mc_sound:vit_ok
        ~fc:(Some (fun () ->
                 match Base.valid_range (Base.validity (ctx.fcb b)) with
                 | Base.Invalid_range -> M.IItvBot
                 | Base.Valid_range None -> M.IItvBot
                 | Base.Valid_range (Some (lo, hi)) -> of_fc_itv (II.inject_bounds lo hi)))
        ~fc_sound:vit_ok ~cmp:(fun a b -> cmp_sets (vrow a) (vrow b));
      let keep = Array.init sample_bases (fun _ -> rng_bool ()) in
      let f b = let i = zi b in i >= 0 && i < sample_bases && keep.(i) in
      let filt = Array.mapi (fun k x -> x && keep.(k / n_offs)) set1 in
      zcase "api_z_filter_base" (fun () -> M.api_z_filter_base f z1)
        (fun () -> MZ.filter_base (fun fb -> keep.(id_or_999 ctx fb mod sample_bases) && id_or_999 ctx fb < sample_bases) (fz1 ()))
        (fun r -> match subset_detail "filter" filt r with Some d -> Some d | None -> subset_detail "reduce: filter" r set1);
      loop (i + 1))
  in
  loop 0

(* ------------------------------------------------------------------------ *)
(* Suite 2: Addresses.Bits and Locations                                    *)
(* ------------------------------------------------------------------------ *)

let fc_bits_set ctx a = pset (fc_bits_mem ctx a)
let fc_bytes_set ctx a = pset (fc_bytes_mem ctx a)
let shift8 = function M.IBot -> M.IBot | M.IRange (lo, hi, r, m) -> M.IRange (Option.map (Z.add (z 8)) lo, Option.map (Z.add (z 8)) hi, z_emod (Z.add r (z 8)) m, m)

(* Possibly valid accesses (reference): read/write in bounds, writes not on
   read-only bases; pointer accesses: offsets within [vmin, vmax]. *)
let possibly_valid_ref ctx ak n b o =
  b < n_universe ()
  &&
  let bi = ctx.env (z b) in
  match ak with
  | M.AKRead -> valid_access_ref bi.M.bi_validity o n
  | M.AKWrite -> (not bi.M.bi_read_only) && valid_access_ref bi.M.bi_validity o n
  | M.AKObjectPointer | M.AKAnyPointer -> (
    match validity_bounds_ref bi.M.bi_validity with Some (lo, hi) -> Z.leq lo o && Z.leq o hi | None -> false)

let surely_valid_acc_ref ctx ak n b o =
  b < n_universe ()
  &&
  let bi = ctx.env (z b) in
  match ak with
  | M.AKRead -> surely_valid_ref bi.M.bi_validity o n
  | M.AKWrite -> (not bi.M.bi_read_only) && surely_valid_ref bi.M.bi_validity o n
  | _ -> true

let checkable_ak ak n = match ak with M.AKRead | M.AKWrite -> Z.gt n Z.zero | _ -> false

let loc_suite ctx =
  let env = ctx.env in
  for i = 0 to random_cases + 12 do
    let a1 = if i = 0 then M.ABTop (M.BSTop, Z.zero) else if i = 1 then M.ABMap [] else rand_addr () in
    let a2 = rand_addr () in
    let set1 = addr_set a1 and set2 = addr_set a2 in
    set_ctx (fun () -> Printf.sprintf "a1=%s a2=%s" (pp_addr a1) (pp_addr a2));
    let fa1 () = to_fc_bits ctx a1 and fa2 () = to_fc_bits ctx a2 in
    let acase name mcf fcf want =
      run_case name ~pf:(fun r -> pp_addr (of_fc_bits ctx r)) ~mc:mcf ~mc_wf:wf_addr_ref ~pm:pp_addr ~mc_sound:(fun r -> want (addr_set r)) ~fc:(Some fcf)
        ~fc_sound:(fun r -> want (fc_bits_set ctx r)) ~cmp:(fun a b -> cmp_sets (addr_set a) (fc_bits_set ctx b))
    in
    if i = 0 then (
      acase "api_ab_bottom" (fun () -> M.api_ab_bottom) (fun () -> Bits.bottom) (fun r -> ok_if (not (Array.exists (fun x -> x) r)) "not empty");
      acase "api_ab_top" (fun () -> M.api_ab_top) (fun () -> Bits.top) (subset_detail "top" (pset (fun b _ -> b >= 0))));
    let b = pick any_ids and iv = rand_ival () in
    let inj = pset (fun b' o -> b' = b && gamma_ival_ref iv o) in
    acase "api_ab_inject" (fun () -> M.api_ab_inject (z b) iv) (fun () -> Bits.inject (ctx.fcb b) (to_fc_ival iv)) (subset_detail "inject" inj);
    (* Common requirement: Frama-C documents add as a rebinding of b
       (addresses.mli), the model joins into the old binding (a superset). *)
    let added = Array.mapi (fun k x -> if k / n_offs = b then inj.(k) else x) set1 in
    acase "api_ab_add" (fun () -> M.api_ab_add (z b) iv a1) (fun () -> Bits.add (ctx.fcb b) (to_fc_ival iv) (fa1 ())) (subset_detail "add" added);
    let keep = Array.init sample_bases (fun _ -> rng_bool ()) in
    let f b = let i = zi b in i >= 0 && i < sample_bases && keep.(i) in
    let ffc fb = let i = id_or_999 ctx fb in i < sample_bases && keep.(i) in
    let filt = Array.mapi (fun k x -> x && keep.(k / n_offs)) set1 in
    acase "api_ab_filter_base" (fun () -> M.api_ab_filter_base f a1) (fun () -> Bits.filter_base ffc (fa1 ()))
      (fun r -> match subset_detail "filter" filt r with Some d -> Some d | None -> subset_detail "reduce: filter" r set1);
    let addr_card a =
      match a with
      | M.ABTop _ -> max_int
      | M.ABMap l ->
        if List.for_all (fun (_, iv) -> ival_is_bounded iv) l then
          List.fold_left (fun n (_, iv) -> n + List.length (ival_points_in iv (z (-100000)) (z 100000))) 0 l
        else max_int
    in
    let card_ok r = if r then ok_if (addr_card a1 <= 1) "cardinal_zero_or_one on several addresses" else None in
    run_case "api_ab_cardinal_zero_or_one" ~mc:(fun () -> M.api_ab_cardinal_zero_or_one env a1) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:card_ok ~fc:(Some (fun () -> Bits.cardinal_zero_or_one (fa1 ()))) ~fc_sound:card_ok ~cmp:cmp_must;
    let shifted = pset (fun b' o -> gamma_addr_ref a1 b' (Z.sub o (z 8))) in
    let shifted = match a1 with M.ABTop _ -> set1 | _ -> shifted in
    acase "api_ab_map_ival" (fun () -> M.api_ab_map_ival shift8 a1)
      (fun () ->
        match fa1 () with
        | Bits.Top _ as t -> t
        | a -> Bits.fold_i (fun fb iv acc -> Bits.add fb (Ival.add_singleton_int (z 8) iv) acc) a Bits.bottom)
      (subset_detail "map_ival" shifted);
    (* bytes <-> bits *)
    let scaled = pset (fun b' o -> Z.equal (z_emod o (z 8)) Z.zero && gamma_addr_ref a1 b' (Z.fdiv o (z 8))) in
    let scaled = match a1 with M.ABTop _ -> set1 | _ -> scaled in
    acase "api_ab_of_bytes" (fun () -> M.api_ab_of_bytes a1) (fun () -> Bits.of_bytes (to_fc_bytes ctx a1)) (subset_detail "of_bytes" scaled);
    let down = pset (fun b' ob -> List.exists (fun k -> gamma_addr_ref a1 b' (Z.add (Z.mul ob (z 8)) (z k))) [ 0; 1; 2; 3; 4; 5; 6; 7 ]) in
    let down = match a1 with M.ABTop _ -> set1 | _ -> down in
    let bcase name mcf fcf want =
      run_case name ~mc:mcf ~mc_wf:wf_addr_ref ~pm:pp_addr ~mc_sound:(fun r -> want (addr_set r)) ~fc:(Some fcf)
        ~fc_sound:(fun r -> want (fc_bytes_set ctx r)) ~cmp:(fun a b -> cmp_sets (addr_set a) (fc_bytes_set ctx b))
    in
    bcase "api_ab_to_bytes" (fun () -> M.api_ab_to_bytes a1) (fun () -> Bits.to_bytes (fa1 ())) (subset_detail "to_bytes" down);
    let under_ok r =
      let bad = ref None in
      Array.iteri (fun k x -> let b' = k / n_offs and ob = sample_offs.(k mod n_offs) in
                    if x && (not (gamma_addr_ref a1 b' (Z.mul ob (z 8)))) && !bad = None then
                      bad := Some (Printf.sprintf "to_bytes_under: byte (b%d,%s) but bit %s not in input" b' (Z.to_string ob) (Z.to_string (Z.mul ob (z 8))))) r;
      !bad
    in
    (* Two contracts: the model proves "byte ob => bit 8*ob in the input";
       Frama-C implements Ival.scale_div_under, an under-approximation of
       {o e_div 8 | o in input} (ival.mli:236-241).  Each track is checked
       against its own contract; the divergence is a design_assumption entry. *)
    let under_fc_ok r =
      let bad = ref None in
      Array.iteri (fun k x -> let b' = k / n_offs and ob = sample_offs.(k mod n_offs) in
                    if x && (not (List.exists (fun d -> gamma_addr_ref a1 b' (Z.add (Z.mul ob (z 8)) (z d))) [ 0; 1; 2; 3; 4; 5; 6; 7 ]))
                       && !bad = None then
                      bad := Some (Printf.sprintf "to_bytes_under: byte (b%d,%s) contains no input bit" b' (Z.to_string ob))) r;
      !bad
    in
    run_case "api_ab_to_bytes_under" ~pf:(fun r -> pp_addr (of_fc_bytes ctx r)) ~mc:(fun () -> M.api_ab_to_bytes_under a1)
      ~mc_wf:wf_addr_ref ~pm:pp_addr ~mc_sound:(fun r -> match a1 with M.ABTop _ -> None | _ -> under_ok (addr_set r))
      ~fc:(Some (fun () -> Bits.to_bytes_under (fa1 ())))
      ~fc_sound:(fun r -> match a1 with M.ABTop _ -> None | _ -> under_fc_ok (fc_bytes_set ctx r))
      ~cmp:(fun a b -> cmp_sets (addr_set a) (fc_bytes_set ctx b));
    let inter = Array.mapi (fun k x -> x && set2.(k)) set1 in
    let ai_ok r = if r then None else ok_if (not (Array.exists (fun x -> x) inter)) "intersects=false with a common address" in
    run_case "api_ab_intersects" ~mc:(fun () -> M.api_ab_intersects a1 a2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
      ~mc_sound:ai_ok ~fc:(Some (fun () -> Bits.intersects (fa1 ()) (fa2 ()))) ~fc_sound:ai_ok ~cmp:cmp_may;
    (* validity of offsets *)
    let vb = pick any_ids and ak = rand_ak () and bf = rng_bool () in
    set_ctx (fun () -> Printf.sprintf "base=%d (%s) bitfield=%b access=%s" vb u_names.(vb) bf
                (match ak with M.AKRead -> "read" | M.AKWrite -> "write" | M.AKObjectPointer -> "objptr" | M.AKAnyPointer -> "anyptr"));
    let n = match ak with M.AKRead | M.AKWrite -> z (pick [| 1; 8; 16; 32 |]) | _ -> Z.zero in
    let bi = env (z vb) in
    let offs = List.init 160 (fun k -> z (k - 10)) in
    let need o = checkable_ak ak n && possibly_valid_ref ctx ak n vb o && (bf || Z.equal (z_emod o (z 8)) Z.zero) in
    let vo_ok iv = match List.find_opt (fun o -> need o && not (gamma_ival_ref iv o)) offs with
      | None -> None | Some o -> Some ("possibly valid offset " ^ Z.to_string o ^ " missing") in
    let vo_fc_ok iv = match List.find_opt (fun o -> need o && not (fc_ival_mem iv o)) offs with
      | None -> None | Some o -> Some ("possibly valid offset " ^ Z.to_string o ^ " missing") in
    let ivset_m iv = Array.of_list (List.map (gamma_ival_ref iv) offs) and ivset_f iv = Array.of_list (List.map (fc_ival_mem iv) offs) in
    let plain = not (bi.M.bi_read_only || bi.M.bi_kind = M.BKNull) in
    let need_val o = checkable_ak ak n && valid_access_ref bi.M.bi_validity o n && (bf || Z.equal (z_emod o (z 8)) Z.zero) in
    let vo_val_ok iv = match List.find_opt (fun o -> need_val o && not (gamma_ival_ref iv o)) offs with
      | None -> None | Some o -> Some ("in-bounds offset " ^ Z.to_string o ^ " missing") in
    let bf_attr () =
      (* Known(lo, hi) with no multiple of 8 in [lo, last valid offset] *)
      match bi.M.bi_validity with
      | M.VKnown (lo, hi) when (not bf) && Z.gt (Z.add lo (z_emod (Z.neg lo) (z 8))) (Z.succ hi) ->
        Some "bug_base_offset_for_validity_bitfield_false"
      | _ -> None
    in
    run_case "api_offset_for_validity" ~attr:bf_attr ~mc:(fun () -> M.api_offset_for_validity bf ak n bi.M.bi_validity) ~mc_wf:wf_ival_ref
      ~pm:pp_ival ~mc_sound:vo_val_ok
      ~fc:(if plain then Some (fun () -> Base.valid_offset ~bitfield:bf (to_fc_access ak n) (ctx.fcb vb)) else None)
      ~fc_sound:vo_fc_ok ~cmp:(fun a b -> cmp_sets (ivset_m a) (ivset_f b));
    run_case "api_valid_offset" ~attr:bf_attr ~mc:(fun () -> M.api_valid_offset env bf ak n (z vb)) ~mc_wf:wf_ival_ref ~pm:pp_ival
      ~mc_sound:vo_ok ~fc:(Some (fun () -> Base.valid_offset ~bitfield:bf (to_fc_access ak n) (ctx.fcb vb)))
      ~fc_sound:vo_fc_ok ~cmp:(fun a b -> cmp_sets (ivset_m a) (ivset_f b));
    let qiv = rand_ival () in
    let surely_all ro_check r =
      if not r then None
      else if not (checkable_ak ak n) then None
      else if not (ival_is_bounded qiv) then Some "valid on an unbounded offset set"
      else
        match List.find_opt (fun o -> not (if ro_check then surely_valid_acc_ref ctx ak n vb o else surely_valid_ref bi.M.bi_validity o n))
                (ival_points_in qiv (z (-1000)) (z 100000)) with
        | None -> None
        | Some o -> Some ("offset " ^ Z.to_string o ^ " not surely valid")
    in
    run_case "api_offset_is_in_validity" ~mc:(fun () -> M.api_offset_is_in_validity ak n bi.M.bi_validity qiv) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:(surely_all false)
      ~fc:(if plain then Some (fun () -> Base.is_valid_offset (to_fc_access ak n) (ctx.fcb vb) (to_fc_ival qiv)) else None)
      ~fc_sound:(surely_all false) ~cmp:cmp_must;
    run_case "api_is_valid_offset" ~mc:(fun () -> M.api_is_valid_offset env ak n (z vb) qiv) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:(surely_all true)
      ~fc:(Some (fun () -> Base.is_valid_offset (to_fc_access ak n) (ctx.fcb vb) (to_fc_ival qiv)))
      ~fc_sound:(surely_all true) ~cmp:cmp_must;
    (* locations *)
    let l1 = { M.loc_addr = a1; loc_size = rand_size () } and l2 = { M.loc_addr = a2; loc_size = rand_size () } in
    let fl1 () = to_fc_loc ctx l1 and fl2 () = to_fc_loc ctx l2 in
    set_ctx (fun () -> Printf.sprintf "l1=%s l2=%s" (pp_loc l1) (pp_loc l2));
    let lset l = addr_set l.M.loc_addr and fc_lset l = fc_bits_set ctx l.Loc.addr in
    let lcase ?attr name mcf fcf want =
      run_case ?attr name ~mc:mcf ~mc_wf:wf_loc_ref ~pm:pp_loc ~mc_sound:(fun r -> want r (lset r)) ~fc:(Some fcf)
        ~fc_sound:(fun r -> want (of_fc_loc ctx r) (fc_lset r)) ~cmp:(fun a b -> cmp_sets (lset a) (fc_lset b))
    in
    if i = 0 then (
      lcase "api_loc_bottom" (fun () -> M.api_loc_bottom) (fun () -> Loc.bottom) (fun _ s -> ok_if (not (Array.exists (fun x -> x) s)) "not empty");
      lcase "api_loc_top" (fun () -> M.api_loc_top) (fun () -> Loc.top) (fun _ s -> subset_detail "top" (pset (fun b _ -> b >= 0)) s));
    lcase "api_loc_make" (fun () -> M.api_loc_make a1 l1.M.loc_size) (fun () -> Loc.make (fa1 ()) (to_fc_size l1.M.loc_size))
      (fun r s -> match subset_detail "make" set1 s with Some d -> Some d | None -> ok_if (r.M.loc_size = l1.M.loc_size) "size changed");
    bcase "api_loc_addr_bytes" (fun () -> M.api_loc_addr_bytes l1) (fun () -> Loc.addr_bytes (fl1 ())) (subset_detail "addr_bytes" down);
    let lsz l = match l.M.loc_size with M.SValue n -> Some n | M.STop -> None in
    let lak = rand_ak () in
    let isv_ok r =
      if not r then None
      else
        match lsz l1 with
        | None -> Some "valid with Top size"
        | Some n ->
          if not (checkable_ak lak n) then None
          else (
            match a1 with
            | M.ABTop _ -> Some "valid on a garbled address"
            | M.ABMap l ->
              let bad = ref None in
              List.iter (fun (b, iv) ->
                  if not (ival_is_bounded iv) then bad := Some "valid on unbounded offsets"
                  else List.iter (fun o -> if (not (surely_valid_acc_ref ctx lak n (zi b) o)) && !bad = None then
                                     bad := Some (Printf.sprintf "(b%s,%s) not surely valid" (Z.to_string b) (Z.to_string o)))
                      (ival_points_in iv (z (-100000)) (z 100000))) l;
              !bad)
    in
    run_case "api_loc_is_valid" ~mc:(fun () -> M.api_loc_is_valid env lak l1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
      ~mc_sound:isv_ok ~fc:(Some (fun () -> Loc.is_valid (to_fc_loc_access lak) (fl1 ()))) ~fc_sound:isv_ok ~cmp:cmp_must;
    let vp_bf = rng_bool () in
    let vp_n = match lsz l1 with Some n -> n | None -> Z.zero in
    let vp_need = pset (fun b o -> gamma_addr_ref a1 b o && checkable_ak lak vp_n && possibly_valid_ref ctx lak vp_n b o
                                   && (vp_bf || Z.equal (z_emod o (z 8)) Z.zero)) in
    let vp_attr () =
      let bad_base b =
        match (env b).M.bi_validity with
        | M.VKnown (lo, hi) -> Z.gt (Z.add lo (z_emod (Z.neg lo) (z 8))) (Z.succ hi)
        | _ -> false
      in
      if (not vp_bf) && (match a1 with M.ABMap l -> List.exists (fun (b, _) -> bad_base b) l | M.ABTop (M.BSFin l, _) -> List.exists bad_base l | _ -> false)
      then Some "bug_base_offset_for_validity_bitfield_false" else None
    in
    lcase ~attr:vp_attr "api_loc_valid_part" (fun () -> M.api_loc_valid_part env lak vp_bf l1)
      (fun () -> Loc.valid_part (to_fc_loc_access lak) ~bitfield:vp_bf (fl1 ()))
      (fun _ s -> match subset_detail "valid_part" vp_need s with Some d -> Some d | None -> subset_detail "reduce: valid_part" s set1);
    let lcard_ok r = if r then ok_if (addr_card a1 <= 1) "cardinal_zero_or_one on several addresses" else None in
    run_case "api_loc_cardinal_zero_or_one" ~mc:(fun () -> M.api_loc_cardinal_zero_or_one env l1) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:lcard_ok ~fc:(Some (fun () -> Loc.cardinal_zero_or_one (fl1 ()))) ~fc_sound:lcard_ok ~cmp:cmp_must;
    let fw = rng_bool () in
    let vcard_ok r =
      if not r then None
      else
        match lsz l1 with
        | None -> None
        | Some n ->
          let ak = if fw then M.AKWrite else M.AKRead in
          if not (checkable_ak ak n) then None
          else (
            match a1 with
            | M.ABTop _ -> Some "valid_cardinal on garbled"
            | M.ABMap l ->
              let pts = List.concat_map (fun (b, iv) -> List.filter_map (fun o -> if possibly_valid_ref ctx ak n (zi b) o then Some (b, o) else None) (ival_points_in iv (z (-1000)) (z 10000))) l in
              ok_if (List.length pts <= 1) (Printf.sprintf "%d possibly valid targets" (List.length pts)))
    in
    run_case "api_loc_valid_cardinal_zero_or_one" ~mc:(fun () -> M.api_loc_valid_cardinal_zero_or_one env fw l1) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:vcard_ok ~fc:(Some (fun () -> Loc.valid_cardinal_zero_or_one ~for_writing:fw (fl1 ())))
      ~fc_sound:vcard_ok ~cmp:cmp_must;
    lcase "api_loc_filter_base" (fun () -> M.api_loc_filter_base f l1) (fun () -> Loc.filter_base ffc (fl1 ()))
      (fun _ s -> match subset_detail "filter" filt s with Some d -> Some d | None -> subset_detail "reduce: filter" s set1);
    (* overlaps *)
    let partial = rng_bool () in
    let l2 = if rng_int 3 = 0 then { l2 with M.loc_addr = a1 } else l2 in
    set_ctx (fun () -> Printf.sprintf "l1=%s l2=%s partial=%b ak=%s" (pp_loc l1) (pp_loc l2) partial
                (match lak with M.AKRead -> "read" | M.AKWrite -> "write" | M.AKObjectPointer -> "objptr" | M.AKAnyPointer -> "anyptr"));
    let ov_need =
      match lsz l1, lsz l2 with
      | Some n1, Some n2 ->
        let found = ref false in
        for b = 0 to sample_bases - 1 do
          match addr_offsets l1.M.loc_addr b, addr_offsets l2.M.loc_addr b with
          | Some o1s, Some o2s ->
            List.iter (fun o1 -> List.iter (fun o2 ->
                if Z.gt n1 Z.zero && Z.gt n2 Z.zero && Z.lt o1 (Z.add o2 n2) && Z.lt o2 (Z.add o1 n1)
                   && ((not partial) || not (Z.equal o1 o2 && Z.equal n1 n2)) then found := true) o2s) o1s
          | None, Some (_ :: _) | Some (_ :: _), None -> found := !found || (Z.gt n1 Z.zero && Z.gt n2 Z.zero)
          | None, None -> found := !found || (Z.gt n1 Z.zero && Z.gt n2 Z.zero)
          | _ -> ()
        done;
        !found
      | _ -> false
    in
    let ov_ok r = if r then None else ok_if (not ov_need) "overlaps=false on overlapping locations" in
    let fl2' () = to_fc_loc ctx l2 in
    let ov_attr () =
      (* partial mode, different sizes, and a common start offset *)
      match lsz l1, lsz l2 with
      | Some n1, Some n2 when partial && not (Z.equal n1 n2) ->
        let common = ref false in
        for b = 0 to sample_bases - 1 do
          match addr_offsets l1.M.loc_addr b, addr_offsets l2.M.loc_addr b with
          | Some o1s, Some o2s -> if List.exists (fun o -> List.exists (Z.equal o) o2s) o1s then common := true
          | None, Some (_ :: _) | Some (_ :: _), None | None, None -> common := true
          | _ -> ()
        done;
        if !common then Some "bug_locations_overlaps_partial_prefix" else None
      | _ -> None
    in
    run_case "api_loc_overlaps" ~attr:ov_attr ~mc:(fun () -> M.api_loc_overlaps partial l1 l2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
      ~mc_sound:ov_ok ~fc:(Some (fun () -> Loc.overlaps ~partial (fl1 ()) (fl2' ()))) ~fc_sound:ov_ok ~cmp:cmp_may;
    ignore fl2;
    (* enumerations *)
    let covered ?(valid = None) l = pset (fun b p ->
        match l.M.loc_size with
        | M.STop -> ( match addr_offsets l.M.loc_addr b with None -> true | Some os -> os <> [] && valid = None)
        | M.SValue n ->
          (match addr_offsets l.M.loc_addr b with
           | None -> valid = None && Z.gt n Z.zero
           | Some os -> List.exists (fun o -> Z.leq o p && Z.lt p (Z.add o n)
                                             && match valid with None -> true | Some ak -> possibly_valid_ref ctx ak n b o) os)) in
    let zcase name mcf fcf want =
      run_case name ~mc:mcf ~mc_wf:wf_zone_ref ~pm:pp_zone ~mc_sound:(fun r -> want (zone_set r)) ~fc:(Some fcf)
        ~fc_sound:(fun r -> want (fc_zone_set ctx r)) ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b))
    in
    zcase "api_loc_enumerate_bits" (fun () -> M.api_loc_enumerate_bits l1) (fun () -> Loc.enumerate_bits (fl1 ()))
      (subset_detail "enumerate_bits" (covered l1));
    let under_cover l = pset (fun b p ->
        b < n_universe () && (not (is_weak_validity_ref (env (z b)).M.bi_validity)) &&
        match l.M.loc_size, l.M.loc_addr with
        | M.SValue n, M.ABMap _ -> ( match addr_offsets l.M.loc_addr b with Some os -> List.exists (fun o -> Z.leq o p && Z.lt p (Z.add o n)) os | None -> false)
        | _ -> false) in
    zcase "api_loc_enumerate_bits_under" (fun () -> M.api_loc_enumerate_bits_under env l1) (fun () -> Loc.enumerate_bits_under (fl1 ()))
      (fun r -> subset_detail "enumerate_bits_under" r (under_cover l1));
    let ev_ak = pick [| M.AKRead; M.AKWrite |] in
    let ev_need = match l1.M.loc_size with M.SValue n when Z.gt n Z.zero -> covered ~valid:(Some ev_ak) l1 | _ -> pset (fun _ _ -> false) in
    zcase "api_loc_enumerate_valid_bits" (fun () -> M.api_loc_enumerate_valid_bits env ev_ak l1)
      (fun () -> Loc.enumerate_valid_bits (to_fc_loc_access ev_ak) (fl1 ())) (subset_detail "enumerate_valid_bits" ev_need);
    let vunder = pset (fun b p ->
        b < n_universe () && (not (is_weak_validity_ref (env (z b)).M.bi_validity)) &&
        match l1.M.loc_size, l1.M.loc_addr with
        | M.SValue n, M.ABMap _ -> ( match addr_offsets l1.M.loc_addr b with
            | Some os -> List.exists (fun o -> Z.leq o p && Z.lt p (Z.add o n) && possibly_valid_ref ctx ev_ak n b o) os | None -> false)
        | _ -> false) in
    zcase "api_loc_enumerate_valid_bits_under" (fun () -> M.api_loc_enumerate_valid_bits_under env ev_ak l1)
      (fun () -> Loc.enumerate_valid_bits_under (to_fc_loc_access ev_ak) (fl1 ()))
      (fun r -> subset_detail "enumerate_valid_bits_under" r vunder)
  done

(* ------------------------------------------------------------------------ *)
(* Suite 2b: locations whose offsets may be a set (Locations on small Ival   *)
(* sets).  The reference semantics is that of Suite 2, taken on the points   *)
(* of the set; Frama-C receives the same offsets as an Ival built by joining *)
(* singletons.  A set such as {0; 32; 96} is not the image of any location   *)
(* of Suite 2.                                                               *)
(* ------------------------------------------------------------------------ *)

let ext_points_in iv lo hi =
  match iv with
  | M.IExtBot -> []
  | M.IExtSet l -> List.sort_uniq Z.compare (List.filter (fun o -> Z.leq lo o && Z.leq o hi) l)
  | M.IExtItv (a, b, r, m) -> ival_points_in (M.IRange (a, b, r, m)) lo hi

let ext_is_bounded = function M.IExtItv (lo, hi, r, m) -> ival_is_bounded (M.IRange (lo, hi, r, m)) | _ -> true

let gamma_ext_ival_ref iv o =
  match iv with
  | M.IExtBot -> false
  | M.IExtSet l -> List.exists (Z.equal o) l
  | M.IExtItv (lo, hi, r, m) -> gamma_ival_ref (M.IRange (lo, hi, r, m)) o

let ext_find a b =
  match a with
  | M.ABExtMap l -> List.find_opt (fun (k, _) -> Z.equal k (z b)) l |> Option.map snd
  | M.ABExtTop _ -> None

let gamma_addr_ext_ref a b o =
  match a with
  | M.ABExtTop (bs, _) -> bs_mem_ref b bs
  | M.ABExtMap _ -> ( match ext_find a b with Some iv -> gamma_ext_ival_ref iv o | None -> false)

let addr_ext_set a = pset (gamma_addr_ext_ref a)

(* a bound offset is not bottom: neither IExtBot nor the empty set *)
let wf_ext_ival_ref = function
  | M.IExtBot | M.IExtSet [] -> false
  | M.IExtSet _ -> true
  | M.IExtItv (lo, hi, r, m) -> wf_ival_ref (M.IRange (lo, hi, r, m))

let wf_addr_ext_ref = function
  | M.ABExtTop (bs, _) -> wf_bs_ref bs
  | M.ABExtMap l -> keys_sorted l && List.for_all (fun (b, iv) -> Z.geq b Z.zero && wf_ext_ival_ref iv) l

let wf_loc_ext_ref (l : M.location_ext) =
  wf_addr_ext_ref l.M.loc_ext_addr && match l.M.loc_ext_size with M.SValue n -> Z.geq n Z.zero | M.STop -> true

(* Offsets of an extended address in base b (bounded window; None for a Top address). *)
let ext_offsets a b =
  match a with
  | M.ABExtTop (bs, _) -> if bs_mem_ref b bs then None else Some []
  | M.ABExtMap _ -> ( match ext_find a b with Some iv -> Some (ext_points_in iv (z (-1100)) (z 2100)) | None -> Some [])

(* The embedding of the locations of Suite 2, written again here. *)
let ext_of_ival_ref = function M.IBot -> M.IExtBot | M.IRange (lo, hi, r, m) -> M.IExtItv (lo, hi, r, m)

let ext_of_addr_ref = function
  | M.ABTop (bs, org) -> M.ABExtTop (bs, org)
  | M.ABMap l -> M.ABExtMap (List.map (fun (b, iv) -> (b, ext_of_ival_ref iv)) l)

let to_fc_ival_ext = function
  | M.IExtBot -> Ival.bottom
  | M.IExtSet l -> List.fold_left (fun acc o -> Ival.join acc (Ival.inject_singleton o)) Ival.bottom l
  | M.IExtItv (lo, hi, rem, modu) -> Ival.inject_interval ~min:lo ~max:hi ~rem ~modu

let to_fc_bits_ext ctx = function
  | M.ABExtTop (M.BSTop, _) -> Bits.top
  | M.ABExtTop (bs, _) -> Bits.inject_top_origin Origin.unknown (Base.SetLattice.project (to_fc_bs ctx bs))
  | M.ABExtMap l -> List.fold_left (fun acc (b, iv) -> Bits.add (ctx.fcb (zi b)) (to_fc_ival_ext iv) acc) Bits.bottom l

let to_fc_loc_ext ctx (l : M.location_ext) = Loc.make (to_fc_bits_ext ctx l.M.loc_ext_addr) (to_fc_size l.M.loc_ext_size)

let pp_ext_ival = function
  | M.IExtBot -> "bot"
  | M.IExtSet l -> "{" ^ String.concat ";" (List.map Z.to_string l) ^ "}"
  | M.IExtItv (lo, hi, r, m) ->
    let o = function None -> "-" | Some x -> Z.to_string x in
    Printf.sprintf "[%s..%s]%s%%%s" (o lo) (o hi) (Z.to_string r) (Z.to_string m)

let pp_addr_ext = function
  | M.ABExtTop (M.BSTop, _) -> "Top"
  | M.ABExtTop (M.BSFin l, _) -> "Top{" ^ String.concat "," (List.map Z.to_string l) ^ "}"
  | M.ABExtMap l -> "{" ^ String.concat ", " (List.map (fun (b, iv) -> "b" ^ Z.to_string b ^ ":" ^ pp_ext_ival iv) l) ^ "}"

let pp_loc_ext (l : M.location_ext) = pp_addr_ext l.M.loc_ext_addr ^ "/" ^ pp_size l.M.loc_ext_size

let rand_ext_ival () =
  if rng_int 3 = 0 then (
    (* any set of offsets, in any order one time in five *)
    let l = List.init (rng_range 1 5) (fun _ -> z (if rng_int 4 = 0 then rng_range (-8) 136 else 8 * rng_range (-1) 17)) in
    M.IExtSet (if rng_int 5 = 0 then l else List.sort_uniq Z.compare l))
  else ext_of_ival_ref (rand_ival ())

let rand_addr_ext () =
  match rng_int 16 with
  | 0 -> M.ABExtTop (M.BSTop, Z.zero)
  | 1 -> M.ABExtTop (M.BSFin (List.map z (List.sort_uniq compare [ 0; pick valid_ids; pick valid_ids ])), Z.zero)
  | 2 -> M.ABExtMap []
  | _ ->
    let ids = List.sort_uniq compare (List.init (if rng_int 3 = 0 then 2 else 1) (fun _ -> pick any_ids)) in
    M.ABExtMap (List.map (fun b -> (z b, rand_ext_ival ())) ids)

let loc_ext_suite ctx =
  let env = ctx.env in
  (* the enumeration bound of stock Frama-C (Offsetmap.plevel) *)
  let plevel = z 200 in
  let no_fc = (None : (unit -> unit) option) in
  for i = 0 to random_cases + 12 do
    (* the embedding: same points, and the image written in ext_of_addr_ref *)
    let pa = if i = 0 then M.ABTop (M.BSTop, Z.zero) else if i = 1 then M.ABMap [] else rand_addr () in
    let pl = { M.loc_addr = pa; loc_size = rand_size () } in
    set_ctx (fun () -> Printf.sprintf "l=%s" (pp_loc pl));
    let same_points what s =
      match subset_detail what (addr_set pa) s with Some d -> Some d | None -> subset_detail (what ^ " (added)") s (addr_set pa)
    in
    run_case "api_addr_to_ext" ~mc:(fun () -> M.api_addr_to_ext pa) ~mc_wf:wf_addr_ext_ref ~pm:pp_addr_ext
      ~mc_sound:(fun r ->
          match same_points "addr_to_ext" (addr_ext_set r) with
          | Some d -> Some d
          | None -> ok_if (r = ext_of_addr_ref pa) "not the image of the address")
      ~fc:no_fc ~fc_sound:(fun _ -> None) ~cmp:(fun _ _ -> Equal);
    run_case "api_loc_to_ext" ~mc:(fun () -> M.api_loc_to_ext pl) ~mc_wf:wf_loc_ext_ref ~pm:pp_loc_ext
      ~mc_sound:(fun r ->
          match same_points "loc_to_ext" (addr_ext_set r.M.loc_ext_addr) with
          | Some d -> Some d
          | None ->
            ok_if (r.M.loc_ext_addr = ext_of_addr_ref pa && r.M.loc_ext_size = pl.M.loc_size) "not the image of the location")
      ~fc:no_fc ~fc_sound:(fun _ -> None) ~cmp:(fun _ _ -> Equal);
    (* locations: Top, empty, the set {0; 32; 96}, images of Suite 2 locations, and sets *)
    let a1 =
      if i = 0 then M.ABExtTop (M.BSTop, Z.zero)
      else if i = 1 then M.ABExtMap []
      else if i = 2 then M.ABExtMap [ (z 1, M.IExtSet [ z 0; z 32; z 96 ]) ]
      else if i mod 5 = 0 then ext_of_addr_ref pa
      else rand_addr_ext ()
    in
    let a2 = rand_addr_ext () in
    let l1 = { M.loc_ext_addr = a1; loc_ext_size = (if i = 2 then M.SValue (z 8) else rand_size ()) } in
    let l2 = { M.loc_ext_addr = a2; loc_ext_size = rand_size () } in
    let set1 = addr_ext_set a1 in
    let fl1 () = to_fc_loc_ext ctx l1 in
    set_ctx (fun () -> Printf.sprintf "l1=%s l2=%s" (pp_loc_ext l1) (pp_loc_ext l2));
    let lset (l : M.location_ext) = addr_ext_set l.M.loc_ext_addr and fc_lset l = fc_bits_set ctx l.Loc.addr in
    let lsz (l : M.location_ext) = match l.M.loc_ext_size with M.SValue n -> Some n | M.STop -> None in
    let lcase ?attr name mcf fcf want =
      run_case ?attr name ~mc:mcf ~mc_wf:wf_loc_ext_ref ~pm:pp_loc_ext ~mc_sound:(fun r -> want (lset r)) ~fc:(Some fcf)
        ~fc_sound:(fun r -> want (fc_lset r)) ~cmp:(fun a b -> cmp_sets (lset a) (fc_lset b))
    in
    let lak = rand_ak () in
    let isv_ok r =
      if not r then None
      else
        match lsz l1 with
        | None -> Some "valid with Top size"
        | Some n ->
          if not (checkable_ak lak n) then None
          else (
            match a1 with
            | M.ABExtTop _ -> Some "valid on a garbled address"
            | M.ABExtMap l ->
              let bad = ref None in
              List.iter (fun (b, iv) ->
                  if not (ext_is_bounded iv) then bad := Some "valid on unbounded offsets"
                  else List.iter (fun o -> if (not (surely_valid_acc_ref ctx lak n (zi b) o)) && !bad = None then
                                     bad := Some (Printf.sprintf "(b%s,%s) not surely valid" (Z.to_string b) (Z.to_string o)))
                      (ext_points_in iv (z (-100000)) (z 100000))) l;
              !bad)
    in
    run_case "api_loc_is_valid_ext" ~mc:(fun () -> M.api_loc_is_valid_ext env lak l1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
      ~mc_sound:isv_ok ~fc:(Some (fun () -> Loc.is_valid (to_fc_loc_access lak) (fl1 ()))) ~fc_sound:isv_ok ~cmp:cmp_must;
    let vp_bf = rng_bool () in
    let vp_n = match lsz l1 with Some n -> n | None -> Z.zero in
    let vp_need = pset (fun b o -> gamma_addr_ext_ref a1 b o && checkable_ak lak vp_n && possibly_valid_ref ctx lak vp_n b o
                                   && (vp_bf || Z.equal (z_emod o (z 8)) Z.zero)) in
    let vp_attr () =
      let bad_base b =
        match (env b).M.bi_validity with
        | M.VKnown (lo, hi) -> Z.gt (Z.add lo (z_emod (Z.neg lo) (z 8))) (Z.succ hi)
        | _ -> false
      in
      if (not vp_bf) && (match a1 with M.ABExtMap l -> List.exists (fun (b, _) -> bad_base b) l | M.ABExtTop (M.BSFin l, _) -> List.exists bad_base l | _ -> false)
      then Some "bug_base_offset_for_validity_bitfield_false" else None
    in
    lcase ~attr:vp_attr "api_loc_valid_part_ext" (fun () -> M.api_loc_valid_part_ext env lak vp_bf l1)
      (fun () -> Loc.valid_part (to_fc_loc_access lak) ~bitfield:vp_bf (fl1 ()))
      (fun s -> match subset_detail "valid_part" vp_need s with Some d -> Some d | None -> subset_detail "reduce: valid_part" s set1);
    let ext_card a =
      match a with
      | M.ABExtTop _ -> max_int
      | M.ABExtMap l ->
        if List.for_all (fun (_, iv) -> ext_is_bounded iv) l then
          List.fold_left (fun n (_, iv) -> n + List.length (ext_points_in iv (z (-100000)) (z 100000))) 0 l
        else max_int
    in
    let lcard_ok r = if r then ok_if (ext_card a1 <= 1) "cardinal_zero_or_one on several addresses" else None in
    run_case "api_loc_cardinal_zero_or_one_ext" ~mc:(fun () -> M.api_loc_cardinal_zero_or_one_ext env l1) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:lcard_ok ~fc:(Some (fun () -> Loc.cardinal_zero_or_one (fl1 ()))) ~fc_sound:lcard_ok ~cmp:cmp_must;
    let fw = rng_bool () in
    let vcard_ok r =
      if not r then None
      else
        match lsz l1 with
        | None -> None
        | Some n ->
          let ak = if fw then M.AKWrite else M.AKRead in
          if not (checkable_ak ak n) then None
          else (
            match a1 with
            | M.ABExtTop _ -> Some "valid_cardinal on garbled"
            | M.ABExtMap l ->
              let pts = List.concat_map (fun (b, iv) -> List.filter_map (fun o -> if possibly_valid_ref ctx ak n (zi b) o then Some (b, o) else None) (ext_points_in iv (z (-1000)) (z 10000))) l in
              ok_if (List.length pts <= 1) (Printf.sprintf "%d possibly valid targets" (List.length pts)))
    in
    run_case "api_loc_valid_cardinal_zero_or_one_ext" ~mc:(fun () -> M.api_loc_valid_cardinal_zero_or_one_ext env fw l1) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:vcard_ok ~fc:(Some (fun () -> Loc.valid_cardinal_zero_or_one ~for_writing:fw (fl1 ())))
      ~fc_sound:vcard_ok ~cmp:cmp_must;
    let keep = Array.init sample_bases (fun _ -> rng_bool ()) in
    let f b = let i = zi b in i >= 0 && i < sample_bases && keep.(i) in
    let ffc fb = let i = id_or_999 ctx fb in i < sample_bases && keep.(i) in
    let filt = Array.mapi (fun k x -> x && keep.(k / n_offs)) set1 in
    lcase "api_loc_filter_base_ext" (fun () -> M.api_loc_filter_base_ext f l1) (fun () -> Loc.filter_base ffc (fl1 ()))
      (fun s -> match subset_detail "filter" filt s with Some d -> Some d | None -> subset_detail "reduce: filter" s set1);
    (* overlaps *)
    let partial = rng_bool () in
    let l2 = if rng_int 3 = 0 then { l2 with M.loc_ext_addr = a1 } else l2 in
    set_ctx (fun () -> Printf.sprintf "l1=%s l2=%s partial=%b ak=%s" (pp_loc_ext l1) (pp_loc_ext l2) partial
                (match lak with M.AKRead -> "read" | M.AKWrite -> "write" | M.AKObjectPointer -> "objptr" | M.AKAnyPointer -> "anyptr"));
    let ov_need =
      match lsz l1, lsz l2 with
      | Some n1, Some n2 ->
        let found = ref false in
        for b = 0 to sample_bases - 1 do
          match ext_offsets l1.M.loc_ext_addr b, ext_offsets l2.M.loc_ext_addr b with
          | Some o1s, Some o2s ->
            List.iter (fun o1 -> List.iter (fun o2 ->
                if Z.gt n1 Z.zero && Z.gt n2 Z.zero && Z.lt o1 (Z.add o2 n2) && Z.lt o2 (Z.add o1 n1)
                   && ((not partial) || not (Z.equal o1 o2 && Z.equal n1 n2)) then found := true) o2s) o1s
          | None, Some (_ :: _) | Some (_ :: _), None -> found := !found || (Z.gt n1 Z.zero && Z.gt n2 Z.zero)
          | None, None -> found := !found || (Z.gt n1 Z.zero && Z.gt n2 Z.zero)
          | _ -> ()
        done;
        !found
      | _ -> false
    in
    let ov_ok r = if r then None else ok_if (not ov_need) "overlaps=false on overlapping locations" in
    let ov_attr () =
      (* partial mode, different sizes, and a common start offset *)
      match lsz l1, lsz l2 with
      | Some n1, Some n2 when partial && not (Z.equal n1 n2) ->
        let common = ref false in
        for b = 0 to sample_bases - 1 do
          match ext_offsets l1.M.loc_ext_addr b, ext_offsets l2.M.loc_ext_addr b with
          | Some o1s, Some o2s -> if List.exists (fun o -> List.exists (Z.equal o) o2s) o1s then common := true
          | None, Some (_ :: _) | Some (_ :: _), None | None, None -> common := true
          | _ -> ()
        done;
        if !common then Some "bug_locations_overlaps_partial_prefix" else None
      | _ -> None
    in
    run_case "api_loc_overlaps_ext" ~attr:ov_attr ~mc:(fun () -> M.api_loc_overlaps_ext partial l1 l2) ~mc_wf:(fun _ -> true)
      ~pm:string_of_bool ~mc_sound:ov_ok
      ~fc:(Some (fun () -> Loc.overlaps ~partial (fl1 ()) (to_fc_loc_ext ctx l2))) ~fc_sound:ov_ok ~cmp:cmp_may;
    (* enumerations.  [hits]: some offset o of the address in base b has bit p in [o, o+n). *)
    let hits ?(valid = None) a n b p =
      let rec go o =
        Z.leq o p
        && ((gamma_addr_ext_ref a b o && (match valid with None -> true | Some ak -> possibly_valid_ref ctx ak n b o)) || go (Z.succ o))
      in
      Z.gt n Z.zero && go (Z.succ (Z.sub p n))
    in
    let on_top (l : M.location_ext) b = match l.M.loc_ext_addr with M.ABExtTop (bs, _) -> bs_mem_ref b bs | M.ABExtMap _ -> false in
    let covered ?(valid = None) (l : M.location_ext) = pset (fun b p ->
        match l.M.loc_ext_size with
        | M.STop -> on_top l b || (valid = None && (match ext_offsets l.M.loc_ext_addr b with Some (_ :: _) -> true | _ -> false))
        | M.SValue n -> if on_top l b then valid = None && Z.gt n Z.zero else hits ~valid l.M.loc_ext_addr n b p) in
    let under_cover ?(valid = None) (l : M.location_ext) = pset (fun b p ->
        b < n_universe () && (not (is_weak_validity_ref (env (z b)).M.bi_validity)) &&
        match l.M.loc_ext_size, l.M.loc_ext_addr with
        | M.SValue n, M.ABExtMap _ -> hits ~valid l.M.loc_ext_addr n b p
        | _ -> false) in
    let zcase name mcf fcf mc_want fc_want =
      run_case name ~mc:mcf ~mc_wf:wf_zone_ref ~pm:pp_zone ~mc_sound:(fun r -> mc_want (zone_set r)) ~fc:(Some fcf)
        ~fc_sound:(fun r -> fc_want (fc_zone_set ctx r)) ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b))
    in
    (* loc_enumerate_bits_ext_set_exact: one base bound to a set, a positive size *)
    let exact = match a1, l1.M.loc_ext_size with M.ABExtMap [ (_, M.IExtSet _) ], M.SValue n -> Z.gt n Z.zero | _ -> false in
    let enum_sound = subset_detail "enumerate_bits" (covered l1) in
    zcase "api_loc_enumerate_bits_ext" (fun () -> M.api_loc_enumerate_bits_ext plevel l1) (fun () -> Loc.enumerate_bits (fl1 ()))
      (fun s -> match enum_sound s with
         | Some d -> Some d
         | None -> if exact then subset_detail "enumerate_bits of a set (a bit outside it)" s (covered l1) else None)
      enum_sound;
    let under_sound r = subset_detail "enumerate_bits_under" r (under_cover l1) in
    zcase "api_loc_enumerate_bits_under_ext" (fun () -> M.api_loc_enumerate_bits_under_ext plevel env l1)
      (fun () -> Loc.enumerate_bits_under (fl1 ())) under_sound under_sound;
    let ev_ak = pick [| M.AKRead; M.AKWrite |] in
    let ev_need = match l1.M.loc_ext_size with M.SValue n when Z.gt n Z.zero -> covered ~valid:(Some ev_ak) l1 | _ -> pset (fun _ _ -> false) in
    let ev_sound = subset_detail "enumerate_valid_bits" ev_need in
    zcase "api_loc_enumerate_valid_bits_ext" (fun () -> M.api_loc_enumerate_valid_bits_ext plevel env ev_ak l1)
      (fun () -> Loc.enumerate_valid_bits (to_fc_loc_access ev_ak) (fl1 ())) ev_sound ev_sound;
    let vunder_sound r = subset_detail "enumerate_valid_bits_under" r (under_cover ~valid:(Some ev_ak) l1) in
    zcase "api_loc_enumerate_valid_bits_under_ext" (fun () -> M.api_loc_enumerate_valid_bits_under_ext plevel env ev_ak l1)
      (fun () -> Loc.enumerate_valid_bits_under (to_fc_loc_access ev_ak) (fl1 ())) vunder_sound vunder_sound
  done

(* ------------------------------------------------------------------------ *)
(* Suite 3: Lmap_bitwise (bool lattice, both default_is_bottom values)      *)
(* ------------------------------------------------------------------------ *)

module BoolBot = struct
  include K.Datatype.Bool

  let name = "dh_model_lmb_bool_bot"
  let datatype_name = "dh_model_lmb_bool_bot"
  let join = ( || )
  let is_included a b = (not a) || b
  let top = true
  let default = false
  let default_is_bottom = true
end

module BoolTop = struct
  include BoolBot

  let name = "dh_model_lmb_bool_top"
  let datatype_name = "dh_model_lmb_bool_top"
  let default = true
  let default_is_bottom = false
end

module LBB = K.Lmap_bitwise.Make_bitwise (BoolBot)
module LBT = K.Lmap_bitwise.Make_bitwise (BoolTop)

module type LMB = K.Lmap_bitwise.Location_map_bitwise with type v = bool

let wf_bo_ref size (bo : bool M.bit_offsetmap) =
  Z.leq Z.zero size
  &&
  let rec go start = function
    | [] -> Z.equal start size
    | ((lo, hi), _) :: r -> Z.equal lo start && Z.leq lo hi && go (Z.succ hi) r
  in
  go Z.zero bo

let bo_get_ref p (bo : bool M.bit_offsetmap) =
  List.find_map (fun ((lo, hi), v) -> if Z.leq lo p && Z.leq p hi then Some v else None) bo

let rand_bo size =
  let size = zi size in
  if size <= 0 then []
  else
    let cuts = List.sort_uniq compare (List.init (rng_int 4) (fun _ -> rng_range 1 (max 1 (size - 1)))) in
    let cuts = List.filter (fun c -> c > 0 && c < size) cuts in
    let bounds = (0 :: cuts) @ [ size ] in
    let rec mk = function a :: (b :: _ as r) -> ((z a, z (b - 1)), rng_bool ()) :: mk r | _ -> [] in
    mk bounds

let lmb_state_ids = [| 1; 2; 3; 4; 5; 6; 7; 8; 10; 11 |]

module LmbSuite (L : LMB) (P : sig val dib : bool end) = struct
  let dib = P.dib
  let dflt = not dib
  let ops = M.api_bool_lat_ops dib

  let bo_to_fc fsz (bo : bool M.bit_offsetmap) =
    if Z.leq fsz Z.zero then L.LOffset.empty
    else
      let validity = Base.Known (Z.zero, Z.pred fsz) in
      List.fold_left
        (fun acc ((lo, hi), v) ->
          match L.LOffset.add_binding_intervals ~validity ~exact:true (II.inject_bounds lo hi) v acc with
          | `Value x -> x
          | `Bottom -> acc)
        (L.LOffset.create ~size:fsz dflt) bo

  let bo_of_fc ?size (lo : L.LOffset.t) : bool M.bit_offsetmap =
    let l = L.LOffset.fold (fun itvs v acc -> List.map (fun (a, b) -> ((a, b), v)) (II.project_set itvs) @ acc) lo [] in
    let l = List.sort (fun ((a, _), _) ((b, _), _) -> Z.compare a b) l in
    match size with
    | None -> l
    | Some s ->
      List.filter_map (fun ((a, b), v) -> if Z.geq a s then None else Some ((a, Z.min b (Z.pred s)), v)) l

  let to_fc ctx = function
    | M.LMBBottom -> L.bottom
    | M.LMBTop -> L.top
    | M.LMBMap l ->
      List.fold_left
        (fun acc (b, bo) ->
          let fsz = match fsize ctx (zi b) with Some s -> s | None -> Z.zero in
          L.add_base (ctx.fcb (zi b)) (bo_to_fc fsz bo) acc)
        L.empty l

  let of_fc ctx (m : L.t) : bool M.lmap_bitwise =
    match m with
    | L.Bottom -> M.LMBBottom
    | L.Top -> M.LMBTop
    | L.Map mm ->
      M.LMBMap
        (sort_keys
           (L.fold_base (fun b lo acc -> let id = id_or_999 ctx b in (z id, bo_of_fc ?size:(if id = 999 then None else msize ctx id) lo) :: acc) mm []))

  (* Concrete points of the universe: valid bits only (bits outside the
     validity bounds, e.g. bit 0 of a Known(1,6) base, are never accessed). *)
  let points ctx =
    List.concat_map
      (fun b ->
        match msize ctx b, validity_bounds_ref (ctx.env (z b)).M.bi_validity with
        | Some s, Some (lo, hi) when Z.gt s Z.zero ->
          List.filter (fun (_, p) -> Z.leq lo (z p) && Z.leq (z p) hi) (List.init (zi s) (fun p -> (b, p)))
        | _ -> [])
      (ctx.ids ())

  (* value of an in-range point; None for Bottom *)
  let value_at ctx (m : bool M.lmap_bitwise) b p =
    match m with
    | M.LMBBottom -> None
    | M.LMBTop -> Some true
    | M.LMBMap l -> (
      match List.assoc_opt (z b) l with
      | Some bo -> bo_get_ref (z p) bo
      | None -> ( match msize ctx b with Some s when Z.lt (z p) s -> Some dflt | _ -> None))

  let wf_lmb_ref ctx = function
    | M.LMBBottom | M.LMBTop -> true
    | M.LMBMap l ->
      keys_sorted l && List.for_all (fun (b, bo) -> match msize ctx (zi b) with Some s -> wf_bo_ref s bo | None -> false) l

  (* gamma: every point where f is true must be true in m *)
  let gamma_ref ctx m (f : int -> int -> bool) =
    match m with
    | M.LMBBottom -> ( match List.find_opt (fun _ -> true) (points ctx) with None -> None | Some _ -> Some "bottom state")
    | M.LMBTop -> None
    | _ ->
      List.find_map
        (fun (b, p) ->
          if not (f b p) then None
          else match value_at ctx m b p with Some true -> None | _ -> Some (Printf.sprintf "bit (b%d,%d) lost" b p))
        (points ctx)

  let witness ctx m = match m with M.LMBBottom -> None | _ -> Some (fun b p -> value_at ctx m b p = Some true)

  let rand_state ctx =
    match rng_int 20 with
    | 0 -> M.LMBTop
    | 1 -> M.LMBBottom
    | 2 -> M.LMBMap []
    | _ ->
      let ids = List.sort_uniq compare (List.init (rng_range 1 3) (fun _ -> pick lmb_state_ids)) in
      M.LMBMap (List.map (fun b -> (z b, rand_bo (Option.get (msize ctx b)))) ids)

  let cmp_state ctx a b =
    let pts = points ctx in
    let le x y = List.for_all (fun (bb, p) -> match value_at ctx x bb p, value_at ctx y bb p with
        | None, _ -> true | Some _, None -> false | Some u, Some w -> (not u) || w) pts in
    let b' = of_fc ctx b in
    if (a = M.LMBBottom) <> (b' = M.LMBBottom) then (if a = M.LMBBottom then McT else FcT)
    else match le a b', le b' a with true, true -> Equal | true, false -> McT | false, true -> FcT | _ -> Incomp

  let lcase ?attr ctx name ~mc ~fc ~want =
    run_case ?attr name ~pf:(fun r -> pp_lmb (of_fc ctx r)) ~mc ~mc_wf:(wf_lmb_ref ctx) ~pm:pp_lmb ~mc_sound:want ~fc:(Some fc)
      ~fc_sound:(fun r -> want (of_fc ctx r)) ~cmp:(cmp_state ctx)

  let zone_pts_memb zn b p = gamma_zone_ref zn b (z p)

  let run ctx =
    let env = ctx.env in
    (* lattice operations of the instance *)
    run_case "api_bool_lat_ops" ~mc:(fun () -> M.api_bool_lat_ops dib) ~mc_wf:(fun _ -> true) ~pm:(fun _ -> "ops")
      ~mc_sound:(fun o ->
        let bs = [ false; true ] in
        let ok =
          List.for_all (fun a -> List.for_all (fun b -> o.M.lo_join a b = (a || b) && o.M.lo_is_included a b = ((not a) || b) && o.M.lo_eqb a b = (a = b)) bs) bs
          && o.M.lo_top = true && o.M.lo_bottom = false && o.M.lo_default = dflt && o.M.lo_default_is_bottom = dib
        in
        ok_if ok "lattice operations differ from the bool lattice")
      ~fc:(Some (fun () -> (BoolBot.join, (if dib then BoolBot.default else BoolTop.default), (if dib then BoolBot.default_is_bottom else BoolTop.default_is_bottom))))
      ~fc_sound:(fun (j, d, dbot) -> ok_if (j true false && d = dflt && dbot = dib) "bool lattice mismatch")
      ~cmp:(fun _ _ -> Equal);
    lcase ctx "api_lmb_bottom" ~mc:(fun () -> M.api_lmb_bottom) ~fc:(fun () -> L.bottom) ~want:(fun r -> ok_if (r = M.LMBBottom) "not bottom");
    lcase ctx "api_lmb_top" ~mc:(fun () -> M.api_lmb_top) ~fc:(fun () -> L.top) ~want:(fun r -> gamma_ref ctx r (fun _ _ -> true));
    lcase ctx "api_lmb_empty" ~mc:(fun () -> M.api_lmb_empty) ~fc:(fun () -> L.empty)
      ~want:(fun r -> gamma_ref ctx r (fun _ _ -> dflt));
    for i = 0 to random_cases do
      let sz = z (rng_range 1 64) in
      let bo1 = rand_bo sz and bo2 = rand_bo sz in
      let fsz_val = Base.Known (Z.zero, Z.pred sz) in
      let bo_arr bo = Array.init (zi sz) (fun p -> bo_get_ref (z p) bo) in
      let fb1 () = bo_to_fc sz bo1 and fb2 () = bo_to_fc sz bo2 in
      let bcase name ~mc ~fc ~want =
        run_case name ~mc ~mc_wf:(wf_bo_ref sz) ~pm:pp_bo ~mc_sound:want ~fc:(Some fc)
          ~fc_sound:(fun r -> want (bo_of_fc ~size:sz r))
          ~cmp:(fun a b -> cmp_sets (Array.map (fun x -> x = Some true) (bo_arr a)) (Array.map (fun x -> x = Some true) (bo_arr (bo_of_fc ~size:sz b))))
      in
      let pointwise want r =
        let ra = bo_arr r in
        let bad = ref None in
        Array.iteri (fun p w -> if w && ra.(p) <> Some true && !bad = None then bad := Some (Printf.sprintf "bit %d lost" p)) want;
        !bad
      in
      let v = rng_bool () in
      bcase "api_bo_create" ~mc:(fun () -> M.api_bo_create sz v) ~fc:(fun () -> L.LOffset.create ~size:sz v)
        ~want:(fun r -> ok_if (Array.for_all (fun x -> x = Some v) (bo_arr r)) "create content");
      let p = rng_int (zi sz) in
      run_case "api_bo_get" ~mc:(fun () -> M.api_bo_get (z p) bo1) ~mc_wf:(fun _ -> true) ~pm:pp_obool
        ~mc_sound:(fun r -> ok_if (r = bo_get_ref (z p) bo1) "get value")
        ~fc:(Some (fun () -> match L.LOffset.find (z p, z p) (fb1 ()) with `Bottom -> None | `Value x -> Some x))
        ~fc_sound:(fun r -> ok_if (r = None || r = bo_get_ref (z p) bo1 || r = Some true) "get value") ~cmp:cmp_eq;
      let g = pick [| (fun x -> not x); (fun x -> x); (fun _ -> true); (fun _ -> false) |] in
      bcase "api_bo_map" ~mc:(fun () -> M.api_bo_map g bo1) ~fc:(fun () -> L.LOffset.map g (fb1 ()))
        ~want:(pointwise (Array.map (function Some x -> g x | None -> false) (bo_arr bo1)));
      let lo = rng_int (zi sz) in
      let hi = lo + rng_int (zi sz - lo) in
      let exact = rng_bool () in
      let old = Array.map (fun x -> x = Some true) (bo_arr bo1) in
      let upd inside = Array.mapi (fun p o -> if inside p then (if exact then v else o || v) else o) old in
      bcase "api_bo_add" ~mc:(fun () -> M.api_bo_add ops exact (z lo) (z hi) v bo1)
        ~fc:(fun () -> match L.LOffset.add_binding_intervals ~validity:fsz_val ~exact (II.inject_bounds (z lo) (z hi)) v (fb1 ()) with `Value x -> x | `Bottom -> raise Exit)
        ~want:(pointwise (upd (fun p -> p >= lo && p <= hi)));
      let any_true l = List.exists (fun p -> p >= 0 && p < zi sz && old.(p)) l in
      let range a b = List.init (max 0 (b - a + 1)) (fun k -> a + k) in
      let find_ok pts r = if any_true pts && r <> Some true then Some "join of the bits lost a true" else None in
      run_case "api_bo_find_itv" ~mc:(fun () -> M.api_bo_find_itv ops (z lo) (z hi) bo1) ~mc_wf:(fun _ -> true) ~pm:pp_obool
        ~mc_sound:(find_ok (range lo hi))
        ~fc:(Some (fun () -> match L.LOffset.find (z lo, z hi) (fb1 ()) with `Bottom -> None | `Value x -> Some x))
        ~fc_sound:(find_ok (range lo hi)) ~cmp:(fun a b -> if a = b then Equal else if b = Some true then McT else if a = Some true then FcT else Incomp);
      run_case "api_bo_join_all" ~mc:(fun () -> M.api_bo_join_all ops bo1) ~mc_wf:(fun _ -> true) ~pm:pp_obool
        ~mc_sound:(find_ok (range 0 (zi sz - 1)))
        ~fc:(Some (fun () -> match L.LOffset.find (Z.zero, Z.pred sz) (fb1 ()) with `Bottom -> None | `Value x -> Some x))
        ~fc_sound:(find_ok (range 0 (zi sz - 1))) ~cmp:(fun a b -> if a = b then Equal else if b = Some true then McT else if a = Some true then FcT else Incomp);
      let s =
        let k = rng_range 1 2 in
        M.IItvList (List.map (fun (a, b) -> (z a, z b))
                      (normalize_itvs (List.init k (fun _ -> let a = rng_int (zi sz) in (a, a + rng_int (zi sz - a))))))
      in
      let in_s p = gamma_itv_ref s (z p) in
      let s_pts = List.filter in_s (range 0 (zi sz - 1)) in
      run_case "api_bo_find_iset" ~mc:(fun () -> M.api_bo_find_iset ops s bo1) ~mc_wf:(fun _ -> true) ~pm:pp_obool
        ~mc_sound:(find_ok s_pts)
        ~fc:(Some (fun () -> match L.LOffset.find_iset ~validity:fsz_val (to_fc_itv s) (fb1 ()) with `Bottom -> None | `Value x -> Some x))
        ~fc_sound:(find_ok s_pts) ~cmp:(fun a b -> if a = b then Equal else if b = Some true then McT else if a = Some true then FcT else Incomp);
      let msz_val = M.VKnown (Z.zero, Z.pred sz) in
      bcase "api_bo_add_iset"
        ~mc:(fun () -> match M.api_bo_add_iset ops exact msz_val s v bo1 with M.Value x -> x | M.Bottom -> raise Exit)
        ~fc:(fun () -> match L.LOffset.add_binding_intervals ~validity:fsz_val ~exact (to_fc_itv s) v (fb1 ()) with `Value x -> x | `Bottom -> raise Exit)
        ~want:(pointwise (upd in_s));
      (* Also check VInvalid and VEmpty validity handling *)
      run_case "api_bo_add_iset"
        ~mc:(fun () -> M.api_bo_add_iset ops exact M.VInvalid s v bo1)
        ~mc_wf:(function M.Bottom -> true | M.Value _ -> false)
        ~pm:(function M.Bottom -> "Bottom" | M.Value b -> "Value(" ^ pp_bo b ^ ")")
        ~mc_sound:(function M.Bottom -> None | M.Value _ -> Some "VInvalid did not return Bottom")
        ~fc:(Some (fun () -> match L.LOffset.add_binding_intervals ~validity:Base.Invalid ~exact (to_fc_itv s) v (fb1 ()) with `Bottom -> M.Bottom | `Value x -> M.Value (bo_of_fc ~size:sz x)))
        ~fc_sound:(function M.Bottom -> None | M.Value _ -> Some "FC Invalid did not return Bottom")
        ~cmp:(fun a b -> cmp_eq (a = M.Bottom) (b = M.Bottom));
      bcase "api_bo_add_iset"
        ~mc:(fun () -> match M.api_bo_add_iset ops exact M.VEmpty s v bo1 with M.Value x -> x | M.Bottom -> raise Exit)
        ~fc:(fun () -> match L.LOffset.add_binding_intervals ~validity:Base.Empty ~exact (to_fc_itv s) v (fb1 ()) with `Value x -> x | `Bottom -> raise Exit)
        ~want:(pointwise old);
      let old2 = Array.map (fun x -> x = Some true) (bo_arr bo2) in
      bcase "api_bo_join" ~mc:(fun () -> M.api_bo_join ops bo1 bo2) ~fc:(fun () -> L.LOffset.join (fb1 ()) (fb2 ()))
        ~want:(pointwise (Array.mapi (fun p x -> x || old2.(p)) old));
      let incl_ok r = if r then ok_if (Array.for_all (fun x -> x) (Array.mapi (fun p x -> (not x) || old2.(p)) old)) "included but a bit is larger" else None in
      run_case "api_bo_is_included" ~mc:(fun () -> M.api_bo_is_included ops bo1 bo2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:incl_ok ~fc:(Some (fun () -> L.LOffset.is_included (fb1 ()) (fb2 ()))) ~fc_sound:incl_ok ~cmp:cmp_must;
      let all_default = Array.for_all (fun x -> x = Some dflt) (bo_arr bo1) in
      let isd_ok r = if r then ok_if all_default "is_default on a non-default map" else None in
      run_case "api_bo_is_default" ~mc:(fun () -> M.api_bo_is_default ops bo1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:isd_ok ~fc:(Some (fun () -> L.LOffset.is_same_value (fb1 ()) dflt)) ~fc_sound:isd_ok ~cmp:cmp_must;
      let canon_ok = function None -> ok_if all_default "dropped a non-default map" | Some b -> ok_if (b = bo1) "changed the map" in
      run_case "api_bo_canon" ~mc:(fun () -> M.api_bo_canon ops bo1) ~mc_wf:(function None -> true | Some b -> wf_bo_ref sz b)
        ~pm:(function None -> "None" | Some b -> pp_bo b) ~mc_sound:canon_ok
        ~fc:(Some (fun () -> if L.LOffset.is_same_value (fb1 ()) dflt then None else Some bo1)) ~fc_sound:canon_ok
        ~cmp:(fun a b -> cmp_eq (a = None) (b = None));
      (* lmb states *)
      let m1 = if i = 0 then M.LMBMap [] else rand_state ctx and m2 = rand_state ctx in
      set_ctx (fun () -> Printf.sprintf "dib=%b bo1=%s bo2=%s m1=%s m2=%s" dib (pp_bo bo1) (pp_bo bo2) (pp_lmb m1) (pp_lmb m2));
      let fm1 () = to_fc ctx m1 and fm2 () = to_fc ctx m2 in
      let isb_ok r = ok_if (r = (m1 = M.LMBBottom)) "is_bottom" in
      run_case "api_lmb_is_bottom" ~mc:(fun () -> M.api_lmb_is_bottom m1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:isb_ok ~fc:(Some (fun () -> L.is_bottom (fm1 ()))) ~fc_sound:isb_ok ~cmp:cmp_eq;
      let all_dflt = (match m1 with M.LMBMap _ -> true | _ -> false)
                     && List.for_all (fun (bb, pp) -> value_at ctx m1 bb pp = Some dflt) (points ctx) in
      let ise_ok r = if r then ok_if all_dflt "is_empty on a non-default state" else None in
      run_case "api_lmb_is_empty" ~mc:(fun () -> M.api_lmb_is_empty m1) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:ise_ok ~fc:(Some (fun () -> L.is_empty (fm1 ()))) ~fc_sound:ise_ok ~cmp:cmp_must;
      let b = pick any_ids in
      let mm1 = match m1 with M.LMBMap l -> l | _ -> [] in
      let dbo_ok = function
        | None -> ok_if (msize ctx b = None) "no default for a valid base"
        | Some bo -> (match msize ctx b with
            | Some s -> ok_if (wf_bo_ref s bo && List.for_all (fun (_, x) -> x = dflt) bo) "default map content"
            | None -> Some "default for an invalid base")
      in
      run_case "api_lmb_default_bo" ~mc:(fun () -> M.api_lmb_default_bo ops env (z b)) ~mc_wf:(fun _ -> true)
        ~pm:(function None -> "None" | Some bo -> pp_bo bo) ~mc_sound:dbo_ok
        ~fc:(Some (fun () -> match L.LOffset.size_from_validity (Base.validity (ctx.fcb b)) with
            | `Bottom -> None
            | `Value s -> Some (bo_of_fc ?size:(msize ctx b) (if Z.gt s Z.zero then L.LOffset.create ~size:s dflt else L.LOffset.empty))))
        ~fc_sound:dbo_ok ~cmp:(fun a b -> cmp_eq a b);
      let fbo_want = match List.assoc_opt (z b) mm1 with Some bo -> Some bo | None -> (match msize ctx b with Some s -> Some (if Z.gt s Z.zero then [ ((Z.zero, Z.pred s), dflt) ] else []) | None -> None) in
      let fbo_ok r = match r, fbo_want with
        | None, None -> None
        | Some x, Some y -> ok_if (List.for_all (fun p -> bo_get_ref (z p) x = bo_get_ref (z p) y) (range 0 (match msize ctx b with Some s -> zi s - 1 | None -> -1))) "find_bo content"
        | _ -> Some "find_bo presence" in
      run_case "api_lmb_find_bo" ~mc:(fun () -> M.api_lmb_find_bo ops env (z b) mm1) ~mc_wf:(fun _ -> true)
        ~pm:(function None -> "None" | Some bo -> pp_bo bo) ~mc_sound:fbo_ok ~fc:None ~fc_sound:(fun _ -> None) ~cmp:(fun _ _ -> Equal);
      let p = match msize ctx b with Some s when Z.gt s Z.zero -> rng_int (zi s) | _ -> 0 in
      let get_want = value_at ctx (M.LMBMap mm1) b p in
      run_case "api_lmb_get" ~mc:(fun () -> M.api_lmb_get ops env mm1 (z b) (z p)) ~mc_wf:(fun _ -> true) ~pm:pp_obool
        ~mc_sound:(fun r -> ok_if (r = get_want) "get value")
        ~fc:(Some (fun () -> match L.find (to_fc ctx (M.LMBMap mm1)) (MZ.inject (ctx.fcb b) (II.inject_bounds (z p) (z p))) with
            | `Bottom -> None | `Value x -> Some x))
        ~fc_sound:(fun r -> if get_want = Some true then ok_if (r = Some true) "get lost a true" else None) ~cmp:cmp_eq;
      let zn = rand_zone () in
      let zb = pick any_ids and zp = rng_range (-2) 130 in
      let memb_want = gamma_zone_ref zn zb (z zp) in
      run_case "api_zone_memb" ~mc:(fun () -> M.api_zone_memb zn (z zb) (z zp)) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:(fun r -> ok_if (r = memb_want) "zone_memb")
        ~fc:(Some (fun () -> MZ.intersects (to_fc_zone ctx zn) (MZ.inject (ctx.fcb zb) (II.inject_bounds (z zp) (z zp)))))
        ~fc_sound:(fun r -> if memb_want then ok_if r "membership lost" else None) ~cmp:cmp_eq;
      (* add_binding *)
      let w1 = witness ctx m1 in
      let pts = points ctx in
      let fprime f inside = fun bb pp -> if inside bb pp then (if exact then v else f bb pp || v) else f bb pp in
      let add_ok f' r = match w1 with None -> None | Some _ -> gamma_ref ctx r f' in
      (match w1 with
       | _ ->
         let f = match w1 with Some f -> f | None -> (fun _ _ -> false) in
         let f' = fprime f (fun bb pp -> zone_pts_memb zn bb pp) in
         lcase ctx "api_lmb_add_binding" ~mc:(fun () -> M.api_lmb_add_binding ops env exact m1 zn v)
           ~fc:(fun () -> L.add_binding ~exact (fm1 ()) (to_fc_zone ctx zn) v) ~want:(add_ok f'));
      let find_ok r =
        match w1 with
        | None -> None
        | Some f ->
          if List.exists (fun (bb, pp) -> zone_pts_memb zn bb pp && f bb pp) pts && r <> Some true then Some "find lost a true bit" else None
      in
      run_case "api_lmb_find" ~mc:(fun () -> M.api_lmb_find ops env m1 zn) ~mc_wf:(fun _ -> true) ~pm:pp_obool ~mc_sound:find_ok
        ~fc:(Some (fun () -> match L.find (fm1 ()) (to_fc_zone ctx zn) with `Bottom -> None | `Value x -> Some x))
        ~fc_sound:find_ok ~cmp:(fun a b -> if a = b then Equal else if b = Some true || a = None then McT else if a = Some true || b = None then FcT else Incomp);
      let w2 = witness ctx m2 in
      lcase ctx "api_lmb_join" ~mc:(fun () -> M.api_lmb_join ops env m1 m2) ~fc:(fun () -> L.join (fm1 ()) (fm2 ()))
        ~want:(fun r ->
          match (match w1 with Some f -> gamma_ref ctx r f | None -> None) with
          | Some d -> Some d
          | None -> ( match w2 with Some f -> gamma_ref ctx r f | None -> None));
      let lincl_ok r = if r then (match w1 with Some f -> gamma_ref ctx m2 f | None -> None) else None in
      run_case "api_lmb_is_included" ~attr:(fun () -> match m1, m2 with M.LMBMap l1, M.LMBMap l2 when not dib && List.exists (fun (b, _) -> match List.assoc_opt b l1 with None -> true | Some bo -> List.for_all (fun (_, x) -> x = dflt) bo) l2 -> Some "bug_lmap_bitwise_is_included_fast_path" | _ -> None) ~mc:(fun () -> M.api_lmb_is_included ops env m1 m2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:lincl_ok ~fc:(Some (fun () -> L.is_included (fm1 ()) (fm2 ()))) ~fc_sound:lincl_ok ~cmp:cmp_must;
      let ab = pick lmb_state_ids in
      let abo = rand_bo (Option.get (msize ctx ab)) in
      let f1 = match w1 with Some f -> f | None -> (fun _ _ -> false) in
      let f_add bb pp = if bb = ab then bo_get_ref (z pp) abo = Some true else f1 bb pp in
      lcase ctx "api_lmb_add_base" ~mc:(fun () -> M.api_lmb_add_base (z ab) abo m1)
        ~fc:(fun () -> L.add_base (ctx.fcb ab) (bo_to_fc (Option.get (fsize ctx ab)) abo) (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r f_add);
      let f_rm bb pp = if bb = ab then dflt else f1 bb pp in
      lcase ctx "api_lmb_remove_base" ~mc:(fun () -> M.api_lmb_remove_base (z ab) m1) ~fc:(fun () -> L.remove_base (ctx.fcb ab) (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r f_rm);
      let keep = Array.init sample_bases (fun _ -> rng_bool ()) in
      let f_flt bb pp = if keep.(bb) then f1 bb pp else dflt in
      lcase ctx "api_lmb_filter_base" ~mc:(fun () -> M.api_lmb_filter_base (fun b -> let i = zi b in i >= 0 && i < sample_bases && keep.(i)) m1)
        ~fc:(fun () -> L.filter_base (fun fb -> let i = id_or_999 ctx fb in i < sample_bases && keep.(i)) (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r f_flt);
      (* map with a monotone g such that g default <= default *)
      let g = if dib then pick [| (fun x -> x); (fun _ -> false) |] else pick [| (fun x -> x); (fun _ -> false); (fun _ -> true) |] in
      lcase ctx "api_lmb_map" ~mc:(fun () -> M.api_lmb_map g m1) ~fc:(fun () -> L.map g (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r (fun bb pp -> g (f1 bb pp)));
      (* ---- the bit offsetmap behind Offsetmap_bitwise: one segment, one value ---- *)
      (* Frama-C keeps one segment per run of equal values: it is compared on the merged map *)
      let rec merge_equal = function
        | ((lo, _), x) :: ((_, hi), y) :: r when x = y -> merge_equal (((lo, hi), x) :: r)
        | s :: r -> s :: merge_equal r
        | [] -> []
      in
      let uniform x = Array.for_all (fun y -> y = Some x) (bo_arr bo1) in
      List.iter (fun (bo, with_fc) ->
          let single = (match bo with [ _ ] -> true | _ -> false) in
          run_case "api_bo_is_single_interval" ~mc:(fun () -> M.api_bo_is_single_interval bo) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
            ~mc_sound:(fun r ->
                if r && not (uniform true || uniform false) then Some "one segment on two values"
                else ok_if (r = single) "is_single_interval is not 'exactly one segment'")
            ~fc:(if with_fc then Some (fun () -> L.LOffset.is_single_interval (fb1 ())) else None)
            ~fc_sound:(fun r -> if r then ok_if (uniform true || uniform false) "single interval on two values" else None) ~cmp:cmp_must;
          let siv_want = match bo with [ (_, x) ] -> Some x | _ -> None in
          run_case "api_bo_single_interval_value" ~mc:(fun () -> M.api_bo_single_interval_value bo) ~mc_wf:(fun _ -> true) ~pm:pp_obool
            ~mc_sound:(fun r -> ok_if (r = siv_want) "not the value of the only segment")
            ~fc:(if with_fc then Some (fun () -> L.LOffset.single_interval_value (fb1 ())) else None)
            ~fc_sound:(function Some x -> ok_if (uniform x) "single interval value on another content" | None -> None)
            ~cmp:(fun a b -> if a = b then Equal else if a <> None then McT else FcT))
        [ (bo1, false); (merge_equal bo1, true) ];
      let sv = rng_bool () in
      run_case "api_bo_is_same_value" ~mc:(fun () -> M.api_bo_is_same_value ops bo1 sv) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:(fun r -> ok_if (r = uniform sv) "is_same_value is not 'every bit has the value'")
        ~fc:(Some (fun () -> L.LOffset.is_same_value (fb1 ()) sv))
        ~fc_sound:(fun r -> if r then ok_if (uniform sv) "same value on another content" else None) ~cmp:cmp_must;
      (* a write of [wsize] bits at each offset of a set, into a base valid on [0, sz-1] *)
      let woffs =
        if rng_int 3 = 0 then (
          let wlo = rng_range (-2) (zi sz) and wm = pick [| 1; 2; 4; 8 |] in
          M.IExtItv (Some (z wlo), Some (z (wlo + (wm * rng_int 4))), z_emod (z wlo) (z wm), z wm))
        else M.IExtSet (List.sort_uniq Z.compare (List.init (rng_range 1 3) (fun _ -> z (rng_range (-2) (zi sz + 1)))))
      in
      let wsize = match rng_int 8 with 0 -> M.STop | 1 -> M.SValue Z.zero | _ -> M.SValue (z (pick [| 1; 1; 2; 4; 8 |])) in
      let wexact = rng_bool () in
      set_ctx (fun () -> Printf.sprintf "dib=%b bo1=%s offsets=%s size=%s exact=%b v=%b" dib (pp_bo bo1) (pp_ext_ival woffs) (pp_size wsize) wexact v);
      let wpts = ext_points_in woffs (z (-64)) (z 256) in
      let valid_offs n = List.filter (fun o -> Z.geq o Z.zero && Z.leq (Z.add o n) sz) wpts in
      let write_want n =
        let vo = valid_offs n in
        let covered p = List.exists (fun o -> Z.leq o (z p) && Z.lt (z p) (Z.add o n)) vo in
        let strong = wexact && (match vo with [ _ ] -> true | _ -> false) in
        Array.mapi (fun p o -> if covered p then (if strong then v else o || v) else o) old
      in
      let abi_sound (r : bool M.bit_offsetmap M.or_bottom) =
        match wsize, r with
        | M.SValue n, M.Bottom when Z.gt n Z.zero -> ok_if (valid_offs n = []) "bottom although an access is valid"
        | M.SValue n, M.Value bo when Z.gt n Z.zero -> pointwise (write_want n) bo
        | M.SValue _, M.Bottom -> Some "bottom on a write of no bit"
        | M.SValue _, M.Value bo -> pointwise old bo
        | M.STop, M.Bottom -> Some "bottom on a write of unknown size"
        | M.STop, M.Value bo -> pointwise (Array.map (fun o -> o || v) old) bo
      in
      (* through a set of offsets the result is the pointwise update, bit for bit *)
      let abi_exact (r : bool M.bit_offsetmap M.or_bottom) =
        match abi_sound r with
        | Some d -> Some d
        | None -> (
          match wsize, woffs, r with
          | M.SValue n, M.IExtSet _, M.Value bo when Z.gt n Z.zero ->
            ok_if (Array.map (fun x -> x = Some true) (bo_arr bo) = write_want n) "a bit differs from the pointwise update"
          | _ -> None)
      in
      (* Frama-C keeps ~exact as given when several offsets are valid: the defect already recorded for add_binding_loc *)
      let abi_attr () =
        match wsize with
        | M.SValue n when Z.gt n Z.zero && wexact && List.length (valid_offs n) >= 2 ->
          Some "bug_lmap_bitwise_add_binding_loc_exact_imprecise"
        | _ -> None
      in
      run_case "api_bo_add_binding_ival" ~attr:abi_attr
        ~mc:(fun () -> M.api_bo_add_binding_ival ops (z 200) wexact (M.VKnown (Z.zero, Z.pred sz)) woffs wsize v bo1)
        ~mc_wf:(function M.Bottom -> true | M.Value bo -> wf_bo_ref sz bo)
        ~pm:(function M.Bottom -> "Bottom" | M.Value bo -> pp_bo bo) ~mc_sound:abi_exact
        ~fc:(Some (fun () ->
                 match L.LOffset.add_binding_ival ~validity:fsz_val ~exact:wexact (to_fc_ival_ext woffs) ~size:(to_fc_size wsize) v (fb1 ()) with
                 | `Bottom -> M.Bottom
                 | `Value x -> M.Value (bo_of_fc ~size:sz x)))
        ~fc_sound:abi_sound
        ~cmp:(fun a b ->
            match a, b with
            | M.Bottom, M.Bottom -> Equal
            | M.Bottom, _ -> McT
            | _, M.Bottom -> FcT
            | M.Value x, M.Value y ->
              cmp_sets (Array.map (fun q -> q = Some true) (bo_arr x)) (Array.map (fun q -> q = Some true) (bo_arr y)));
      set_ctx (fun () -> Printf.sprintf "dib=%b m1=%s m2=%s" dib (pp_lmb m1) (pp_lmb m2));
      (* ---- per-base steps of Lmap_bitwise: one base, an absent binding has the default content ---- *)
      let sb = pick lmb_state_ids in
      let ssz = Option.get (msize ctx sb) in
      let dbo = if Z.gt ssz Z.zero then [ ((Z.zero, Z.pred ssz), dflt) ] else [] in
      let ob1 = if rng_int 4 = 0 then None else Some (rand_bo ssz) in
      let ob2 = if rng_int 4 = 0 then None else Some (rand_bo ssz) in
      let bits o = Array.init (zi ssz) (fun p -> match o with Some bo -> bo_get_ref (z p) bo = Some true | None -> dflt) in
      let c1 = bits ob1 and c2 = bits ob2 in
      let all_dflt a = Array.for_all (fun x -> x = dflt) a in
      let pp_obo = function None -> "None" | Some bo -> pp_bo bo in
      let wf_obo = function None -> true | Some bo -> wf_bo_ref ssz bo in
      let st o = M.LMBMap (match o with Some bo -> [ (z sb, bo) ] | None -> []) in
      let fst_of o = to_fc ctx (st o) in
      (* the bits of the base in a Frama-C state; the valid bits only are compared *)
      let fc_bits (m : L.t) =
        match of_fc ctx m with
        | M.LMBMap l -> Some (bits (List.assoc_opt (z sb) l))
        | M.LMBTop -> Some (Array.make (zi ssz) true)
        | M.LMBBottom -> None
      in
      let vp = List.filter_map (fun (b, p) -> if b = sb && p < zi ssz then Some p else None) (points ctx) in
      let fc_at_least want = function
        | None -> Some "bottom"
        | Some a -> ok_if (List.for_all (fun p -> (not want.(p)) || a.(p)) vp) "a bit of the base is lost"
      in
      let cmp_bits a b = match b with None -> Incomp | Some fb -> cmp_sets (bits a) fb in
      set_ctx (fun () -> Printf.sprintf "dib=%b base=%d o1=%s o2=%s" dib sb (pp_obo ob1) (pp_obo ob2));
      let joined = Array.mapi (fun p x -> x || c2.(p)) c1 in
      run_case "api_lmb_join_base_step" ~mc:(fun () -> M.api_lmb_join_base_step ops dbo ob1 ob2) ~mc_wf:wf_obo ~pm:pp_obo
        ~mc_sound:(fun r ->
            if bits r <> joined then Some "the binding is not the pointwise join"
            else ok_if ((r = None) = all_dflt joined) "a binding is absent exactly when its content is the default")
        ~fc:(Some (fun () -> fc_bits (L.join (fst_of ob1) (fst_of ob2))))
        ~fc_sound:(fc_at_least joined) ~cmp:cmp_bits;
      let incl = Array.for_all (fun x -> x) (Array.mapi (fun p x -> (not x) || c2.(p)) c1) in
      run_case "api_lmb_is_included_base_step"
        ~attr:(fun () ->
            if (not dib) && ob2 <> None && all_dflt c1 then Some "bug_lmap_bitwise_is_included_fast_path" else None)
        ~mc:(fun () -> M.api_lmb_is_included_base_step ops dbo ob1 ob2) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:(fun r -> ok_if (r = incl) "not the pointwise inclusion")
        ~fc:(Some (fun () -> L.is_included (fst_of ob1) (fst_of ob2)))
        ~fc_sound:(fun r -> if r then ok_if (List.for_all (fun p -> (not c1.(p)) || c2.(p)) vp) "included but a bit is larger" else None)
        ~cmp:cmp_must;
      let ss =
        M.IItvList (List.map (fun (a, b) -> (z a, z b))
                      (normalize_itvs (List.init (rng_range 1 2) (fun _ -> let a = rng_int (zi ssz) in (a, a + rng_int (zi ssz - a))))))
      in
      let in_ss p = gamma_itv_ref ss (z p) in
      set_ctx (fun () -> Printf.sprintf "dib=%b base=%d o1=%s itvs=%s exact=%b v=%b" dib sb (pp_obo ob1) (pp_zone (M.ZMap [ (z sb, ss) ])) exact v);
      let upd1 = Array.mapi (fun p o -> if in_ss p then (if exact then v else o || v) else o) c1 in
      run_case "api_lmb_add_binding_base_step" ~mc:(fun () -> M.api_lmb_add_binding_base_step ops exact ss v ob1) ~mc_wf:wf_obo ~pm:pp_obo
        ~mc_sound:(fun r ->
            match ob1 with
            | None -> ok_if (r = None) "a binding appeared for an absent base"
            | Some _ ->
              if bits r <> upd1 then Some "the binding is not the pointwise update"
              else ok_if ((r = None) = all_dflt upd1) "a binding is absent exactly when its content is the default")
        ~fc:(if ob1 = None then None
             else Some (fun () -> fc_bits (L.add_binding ~exact (fst_of ob1) (MZ.inject (ctx.fcb sb) (to_fc_itv ss)) v)))
        ~fc_sound:(fc_at_least upd1) ~cmp:cmp_bits;
      let acc = pick [| None; Some false; Some true |] in
      let read_true ps = List.exists (fun p -> in_ss p && c1.(p)) ps in
      run_case "api_lmb_find_base_step" ~mc:(fun () -> M.api_lmb_find_base_step ops ss ob1 acc) ~mc_wf:(fun _ -> true) ~pm:pp_obool
        ~mc_sound:(fun r ->
            match ob1 with
            | None -> ok_if (r = acc) "an absent base changed the accumulator"
            | Some _ ->
              ok_if ((r = Some true) = (acc = Some true || read_true (range 0 (zi ssz - 1)))) "not the join of the accumulator and the bits read")
        ~fc:(if ob1 = None then None
             else Some (fun () ->
                 match L.find (fst_of ob1) (MZ.inject (ctx.fcb sb) (to_fc_itv ss)) with
                 | `Bottom -> acc
                 | `Value x -> Some (x || acc = Some true)))
        ~fc_sound:(fun r -> if acc = Some true || read_true vp then ok_if (r = Some true) "find lost a true bit" else None)
        ~cmp:(fun a b -> if a = b then Equal else if b = Some true then McT else if a = Some true then FcT else Incomp);
      (* ---- the Top/Bottom wrappers of Lmap_bitwise, around the operations on maps ---- *)
      set_ctx (fun () -> Printf.sprintf "dib=%b m1=%s m2=%s" dib (pp_lmb m1) (pp_lmb m2));
      let to_st = function M.LMBBottom -> M.LMBottom | M.LMBTop -> M.LMTop | M.LMBMap l -> M.LMMap l in
      let of_st = function M.LMBottom -> M.LMBBottom | M.LMTop -> M.LMBTop | M.LMMap l -> M.LMBMap l in
      let on_map f l = match f (M.LMBMap l) with M.LMBMap l' -> l' | _ -> failwith "the operation on maps left the maps" in
      let on_maps f l1 l2 = match f (M.LMBMap l1) (M.LMBMap l2) with M.LMBMap l' -> l' | _ -> failwith "the operation on maps left the maps" in
      run_case "api_lmb_top_bot_is_bottom" ~mc:(fun () -> M.api_lmb_top_bot_is_bottom (to_st m1)) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:isb_ok ~fc:(Some (fun () -> L.is_bottom (fm1 ()))) ~fc_sound:isb_ok ~cmp:cmp_eq;
      run_case "api_lmb_top_bot_is_empty"
        ~mc:(fun () -> M.api_lmb_top_bot_is_empty (fun l -> M.api_lmb_is_empty (M.LMBMap l)) (to_st m1)) ~mc_wf:(fun _ -> true)
        ~pm:string_of_bool
        ~mc_sound:(fun r -> match ise_ok r with Some d -> Some d | None -> (match m1 with
                                                               | M.LMBMap _ -> ok_if (r = M.api_lmb_is_empty m1) "on a map, not is_empty of the map"
                                                               | _ -> ok_if (not r) "Top and Bottom are not the empty map"))
        ~fc:(Some (fun () -> L.is_empty (fm1 ()))) ~fc_sound:ise_ok ~cmp:cmp_must;
      let join_want r =
        match (match w1 with Some f -> gamma_ref ctx r f | None -> None) with
        | Some d -> Some d
        | None -> ( match w2 with Some f -> gamma_ref ctx r f | None -> None)
      in
      (* with a Top or a Bottom operand the result is one of the operands *)
      let join_dispatch = match m1, m2 with
        | M.LMBBottom, x | x, M.LMBBottom -> Some x
        | M.LMBTop, _ | _, M.LMBTop -> Some M.LMBTop
        | _ -> None
      in
      run_case "api_lmb_top_bot_join" ~pf:(fun r -> pp_lmb (of_fc ctx r))
        ~mc:(fun () -> of_st (M.api_lmb_top_bot_join (on_maps (M.api_lmb_join ops env)) (to_st m1) (to_st m2)))
        ~mc_wf:(wf_lmb_ref ctx) ~pm:pp_lmb
        ~mc_sound:(fun r ->
            match join_want r with
            | Some d -> Some d
            | None -> (
              match join_dispatch with
              | Some x -> ok_if (r = x) "join with Top or Bottom is not the expected operand"
              | None -> ok_if (r = M.api_lmb_join ops env m1 m2) "on two maps, not the join of the maps"))
        ~fc:(Some (fun () -> L.join (fm1 ()) (fm2 ()))) ~fc_sound:(fun r -> join_want (of_fc ctx r)) ~cmp:(cmp_state ctx);
      run_case "api_lmb_top_bot_is_included"
        ~attr:(fun () ->
            match m1, m2 with
            | M.LMBMap l1, M.LMBMap l2
              when (not dib) && List.exists (fun (b, _) -> match List.assoc_opt b l1 with None -> true | Some bo -> List.for_all (fun (_, x) -> x = dflt) bo) l2 ->
              Some "bug_lmap_bitwise_is_included_fast_path"
            | _ -> None)
        ~mc:(fun () ->
            M.api_lmb_top_bot_is_included (fun l1 l2 -> M.api_lmb_is_included ops env (M.LMBMap l1) (M.LMBMap l2)) (to_st m1) (to_st m2))
        ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:(fun r ->
            match lincl_ok r with
            | Some d -> Some d
            | None -> (
              match m1, m2 with
              | M.LMBBottom, _ | _, M.LMBTop -> ok_if r "Bottom is included in every state, and every state in Top"
              | M.LMBTop, _ | M.LMBMap _, M.LMBBottom -> ok_if (not r) "Top is included in Top only, and a map never in Bottom"
              | _ -> ok_if (r = M.api_lmb_is_included ops env m1 m2) "on two maps, not the inclusion of the maps"))
        ~fc:(Some (fun () -> L.is_included (fm1 ()) (fm2 ()))) ~fc_sound:lincl_ok ~cmp:cmp_must;
      (* a wrapper applies the operation to a map and leaves Top and Bottom as they are *)
      let keep_pred b = let i = zi b in i >= 0 && i < sample_bases && keep.(i) in
      let wcase name ~mc ~fc ~want ~whole =
        run_case name ~pf:(fun r -> pp_lmb (of_fc ctx r)) ~mc:(fun () -> of_st (mc (to_st m1))) ~mc_wf:(wf_lmb_ref ctx) ~pm:pp_lmb
          ~mc_sound:(fun r ->
              match want r with
              | Some d -> Some d
              | None -> (
                match m1 with
                | M.LMBMap _ -> ok_if (r = whole ()) "on a map, not the operation on the map"
                | x -> ok_if (r = x) "Top and Bottom are left as they are"))
          ~fc:(Some fc) ~fc_sound:(fun r -> want (of_fc ctx r)) ~cmp:(cmp_state ctx)
      in
      wcase "api_lmb_top_bot_add_base" ~mc:(M.api_lmb_top_bot_add_base (on_map (M.api_lmb_add_base (z ab) abo)))
        ~fc:(fun () -> L.add_base (ctx.fcb ab) (bo_to_fc (Option.get (fsize ctx ab)) abo) (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r f_add)
        ~whole:(fun () -> M.api_lmb_add_base (z ab) abo m1);
      wcase "api_lmb_top_bot_remove_base" ~mc:(M.api_lmb_top_bot_remove_base (on_map (M.api_lmb_remove_base (z ab))))
        ~fc:(fun () -> L.remove_base (ctx.fcb ab) (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r f_rm)
        ~whole:(fun () -> M.api_lmb_remove_base (z ab) m1);
      wcase "api_lmb_top_bot_filter_base"
        ~mc:(M.api_lmb_top_bot_filter_base (on_map (M.api_lmb_filter_base keep_pred)))
        ~fc:(fun () -> L.filter_base (fun fb -> let i = id_or_999 ctx fb in i < sample_bases && keep.(i)) (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r f_flt)
        ~whole:(fun () -> M.api_lmb_filter_base keep_pred m1);
      wcase "api_lmb_top_bot_map" ~mc:(M.api_lmb_top_bot_map (on_map (M.api_lmb_map g)))
        ~fc:(fun () -> L.map g (fm1 ()))
        ~want:(fun r -> if w1 = None then None else gamma_ref ctx r (fun bb pp -> g (f1 bb pp)))
        ~whole:(fun () -> M.api_lmb_map g m1);
      (* locations seen as written zones *)
      let loc = rand_loc () in
      set_ctx (fun () -> Printf.sprintf "dib=%b m1=%s m2=%s zone=%s loc=%s exact=%b v=%b" dib (pp_lmb m1) (pp_lmb m2) (pp_zone zn) (pp_loc loc) exact v);
      let floc () = to_fc_loc ctx loc in
      (* bits written by a valid access through loc (an invalid access has no
         concrete execution) *)
      let covers bb pp =
        let valid o n = bb < n_universe () && valid_access_ref (env (z bb)).M.bi_validity o n in
        match loc.M.loc_size, addr_offsets loc.M.loc_addr bb with
        | _, Some [] -> false
        | M.STop, _ -> true
        | M.SValue n, None -> Z.gt n Z.zero && List.exists (fun o -> valid o n && Z.leq o (z pp) && Z.lt (z pp) (Z.add o n)) (List.init 200 (fun k -> z (k - 64)))
        | M.SValue n, Some os -> List.exists (fun o -> valid o n && Z.leq o (z pp) && Z.lt (z pp) (Z.add o n)) os
      in
      let lb = pick any_ids and lp = rng_range (-2) 130 in
      let lm_want = covers lb lp in
      run_case "api_loc_memb" ~mc:(fun () -> M.api_loc_memb loc (z lb) (z lp)) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:(fun r -> if lm_want then ok_if r "loc_memb misses a covered bit" else None)
        ~fc:(Some (fun () -> gamma_zone_ref (of_fc_zone ctx (Loc.enumerate_bits (floc ()))) lb (z lp)))
        ~fc_sound:(fun r -> if lm_want then ok_if r "enumerate_bits misses a covered bit" else None) ~cmp:cmp_may;
      let cov = pset (fun bb pp -> bb < n_universe () && Z.leq Z.zero pp && Z.lt pp (z 1000) && covers bb (zi pp)) in
      run_case "api_loc_zone" ~mc:(fun () -> M.api_loc_zone loc) ~mc_wf:wf_zone_ref ~pm:pp_zone
        ~mc_sound:(fun r -> subset_detail "loc_zone" cov (zone_set r)) ~fc:(Some (fun () -> Loc.enumerate_bits (floc ())))
        ~fc_sound:(fun r -> subset_detail "enumerate_bits" cov (fc_zone_set ctx r))
        ~cmp:(fun a b -> cmp_sets (zone_set a) (fc_zone_set ctx b));
      let single_pts =
        match loc.M.loc_addr, loc.M.loc_size with
        | M.ABMap l, M.SValue _ ->
          if List.for_all (fun (_, iv) -> ival_is_bounded iv) l then
            Some (List.concat_map (fun (b, iv) -> List.map (fun o -> (b, o)) (ival_points_in iv (z (-100000)) (z 100000))) l)
          else None
        | _ -> None
      in
      let single_ok r = if r then ok_if (match single_pts with Some [ _ ] -> true | _ -> false) "single on several targets" else None in
      run_case "api_loc_is_single" ~mc:(fun () -> M.api_loc_is_single loc) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:single_ok ~fc:(Some (fun () -> Loc.cardinal_zero_or_one (floc ()) && not (Loc.is_bottom (floc ()))))
        ~fc_sound:single_ok ~cmp:cmp_must;
      let exact_ok r =
        if r then
          ok_if (match single_pts with Some [ (b, _) ] -> not (is_weak_validity_ref (env b).M.bi_validity) | _ -> false) "exact on a weak or multiple target"
        else None
      in
      run_case "api_lmb_loc_exact" ~mc:(fun () -> M.api_lmb_loc_exact env loc) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:exact_ok
        ~fc:(Some (fun () ->
                 let fl = floc () in
                 Loc.cardinal_zero_or_one fl && (not (Loc.is_bottom fl))
                 && not (Bits.exists (fun fb _ -> Base.is_weak fb) fl.Loc.addr)))
        ~fc_sound:exact_ok ~cmp:cmp_must;
      let strong = exact && (match single_pts with Some [ (b, _) ] -> not (is_weak_validity_ref (env b).M.bi_validity) | _ -> false) in
      let f'l bb pp = if covers bb pp then (if strong then v else f1 bb pp || v) else f1 bb pp in
      (* a strong write whose single access is invalid has no concrete
         execution (undefined behaviour): nothing to check *)
      let strong_invalid =
        strong && (match single_pts, loc.M.loc_size with
                   | Some [ (b, o) ], M.SValue n -> not (zi b < n_universe () && valid_access_ref (env b).M.bi_validity o n)
                   | _ -> false)
      in
      lcase ~attr:(fun () -> if exact && not strong then Some "bug_lmap_bitwise_add_binding_loc_exact_imprecise" else None) ctx "api_lmb_add_binding_loc" ~mc:(fun () -> M.api_lmb_add_binding_loc ops env exact m1 loc v)
        ~fc:(fun () -> L.add_binding_loc ~exact (fm1 ()) (floc ()) v)
        ~want:(fun r -> if w1 = None || strong_invalid then None else gamma_ref ctx r f'l)
    done
end

module SuiteB = LmbSuite (LBB) (struct let dib = true end)
module SuiteT = LmbSuite (LBT) (struct let dib = false end)

(* ------------------------------------------------------------------------ *)
(* Suite 4: Lmap / Cvalue.Model against concrete multi-base memories        *)
(* ------------------------------------------------------------------------ *)

type cst = { live : bool array; mem : cbit array array }

let cs_copy cs = { live = Array.copy cs.live; mem = Array.map Array.copy cs.mem }

let default_value_ref = function
  | M.BKGlobal | M.BKLocal | M.BKFormal | M.BKLogic -> vou_uninit_r
  | M.BKNull | M.BKAllocated | M.BKAbsolute -> vou_bottom_r

let default_om_ref (bi : M.base_info) =
  match msize_of_validity bi.M.bi_validity with
  | None -> None
  | Some s -> Some (om_iso (zi s) (default_value_ref bi.M.bi_kind))

let gamma_model_ref ctx (st : M.model) cs =
  match st with
  | M.MBottom -> Some "bottom state"
  | M.MTop -> None
  | M.MMap l ->
    List.find_map
      (fun id ->
        let bi = ctx.env (z id) in
        if bi.M.bi_validity = M.VInvalid then None
        else
          let live = cs.live.(id) in
          if bi.M.bi_kind <> M.BKAllocated && not live then Some (Printf.sprintf "static base %d dead" id)
          else if not live then None
          else
            let om = match List.assoc_opt (z id) l with Some om -> Some om | None -> default_om_ref bi in
            match om with
            | None -> Some (Printf.sprintf "base %d has no offsetmap" id)
            | Some om ->
              if gamma_om_ref true om cs.mem.(id) then None
              else
                let mem_s =
                  String.concat ","
                    (List.init ((Array.length cs.mem.(id) + 7) / 8) (fun j ->
                         let hi = min (Array.length cs.mem.(id) - 1) ((8 * j) + 7) in
                         let ch = Array.sub cs.mem.(id) (8 * j) (hi - (8 * j) + 1) in
                         if Array.exists (fun c -> c = CB_uninit) ch then "U"
                         else match cword_to_z_opt true ch with Some v -> Z.to_string v | None -> "?"))
                in
                Some (Printf.sprintf "base %d contents lost: om=%s concrete bytes=[%s]" id (pp_om om) mem_s))
      (ctx.ids ())

let wf_model_ref ctx = function
  | M.MBottom | M.MTop -> true
  | M.MMap l ->
    keys_sorted l
    && List.for_all
         (fun (b, om) -> Z.geq b Z.zero && wf_om_ref om && msize ctx (zi b) = Some (om_size_ref om))
         l

let state_ids = [| 1; 2; 3; 4; 5; 6; 7; 8; 10; 11 |]

let rand_chunk full =
  match rng_int 4 with
  | 0 -> `Uninit
  | 1 -> `Zero
  | _ -> if full then `Byte (rng_range 1 255) else if rng_bool () then `Zero else `Uninit

let fill_bits arr =
  let n = Array.length arr in
  let j = ref 0 in
  while !j < n do
    let hi = min (n - 1) (!j + 7) in
    (match rand_chunk (hi - !j = 7) with
     | `Uninit -> for p = !j to hi do arr.(p) <- CB_uninit done
     | `Zero -> for p = !j to hi do arr.(p) <- CB_bit false done
     | `Byte v -> for p = !j to hi do arr.(p) <- CB_bit (v land (1 lsl (p - !j)) <> 0) done);
    j := hi + 1
  done

let gen_cstate ctx =
  let n = n_universe () in
  let live = Array.init n (fun id -> let bi = ctx.env (z id) in bi.M.bi_kind <> M.BKAllocated || rng_int 4 <> 0) in
  let mem =
    Array.init n (fun id ->
        let sz = match msize ctx id with Some s -> zi s | None -> 0 in
        let a = Array.make sz CB_uninit in
        fill_bits a;
        a)
  in
  { live; mem }

let exact_state ctx cs =
  M.MMap
    (List.filter_map
       (fun id ->
         match msize ctx id with
         | Some s when Z.gt s Z.zero && cs.live.(id) -> Some (z id, om_of_bits cs.mem.(id))
         | _ -> None)
       (ctx.ids ()))

let cs_set_default ctx cs id =
  let bi = ctx.env (z id) in
  if bi.M.bi_kind = M.BKAllocated then cs.live.(id) <- false
  else Array.fill cs.mem.(id) 0 (Array.length cs.mem.(id)) CB_uninit

(* Concrete targets (base, bit offset) of an access of n bits through an
   address, restricted to valid accesses on live bases (writes: not RO). *)
let targets ctx cs ~write (a : M.addr_bits) n =
  if Z.leq n Z.zero then []
  else
    List.concat_map
      (fun id ->
        let bi = ctx.env (z id) in
        let os =
          match addr_offsets a id with
          | Some os -> os
          | None -> ( match msize ctx id with Some s -> List.init (zi s) (fun k -> z k) | None -> [])
        in
        List.filter_map
          (fun o ->
            if cs.live.(id) && valid_access_ref bi.M.bi_validity o n && not (write && bi.M.bi_read_only) then Some (id, zi o)
            else None)
          os)
      (List.filter (fun id -> id < Array.length cs.mem) (ctx.ids ()))

let read_bits cs id o n = Array.sub cs.mem.(id) o n

let write_bits cs id o (cw : cbit array) =
  let cs' = cs_copy cs in
  Array.blit cw 0 cs'.mem.(id) o (Array.length cw);
  cs'

let first_some f l = List.find_map f l

let cmp_state ctx a b =
  let b' = of_fc_model ctx b in
  if a = b' then Equal
  else
    match a, b' with
    | M.MBottom, _ -> McT
    | _, M.MBottom -> FcT
    | _ -> (
      let env = ctx.env in
      match (try M.api_m_is_included env a b' with _ -> false), (try M.api_m_is_included env b' a with _ -> false) with
      | true, true -> Equal
      | true, false -> McT
      | false, true -> FcT
      | false, false -> Incomp)

let cmp_om a b =
  match a, b with
  | M.Bottom, `Bottom -> Equal
  | M.Bottom, _ -> McT
  | _, `Bottom -> FcT
  | M.Value x, `Value y ->
    let fx = to_fc_om x in
    let ab = Om.is_included fx y and ba = Om.is_included y fx in
    (match ab, ba with true, true -> Equal | true, false -> McT | false, true -> FcT | _ -> Incomp)

let rand_mloc () =
  let mk_iv b =
    let sz = match msize (uctx ()) b with Some s -> zi s | None -> 8 in
    match rng_int 6 with
    | 0 -> let a = 8 * rng_int (max 1 (sz / 8)) in M.IRange (Some (z a), Some (z (a + 8 * rng_range 1 3)), Z.zero, z 8)
    | 1 -> ival_single (z (rng_int (max 1 sz)))
    | 2 -> M.IRange (Some Z.zero, None, Z.zero, z 8)
    | _ -> ival_single (z (8 * rng_int (max 1 (sz / 8))))
  in
  let addr =
    match rng_int 18 with
    | 0 -> M.ABTop (M.BSTop, Z.zero)
    | 1 -> M.ABTop (M.BSFin [ Z.zero; z (pick state_ids) ], Z.zero)
    | 2 -> M.ABMap []
    | 3 -> M.ABMap [ (z (pick [| 0; 9 |]), ival_single Z.zero) ]
    | _ ->
      let ids = List.sort_uniq compare (List.init (if rng_int 4 = 0 then 2 else 1) (fun _ -> pick state_ids)) in
      M.ABMap (List.map (fun b -> (z b, mk_iv b)) ids)
  in
  let size = match rng_int 16 with 0 -> M.STop | 1 -> M.SValue (z 7) | 2 -> M.SValue (z 1) | _ -> M.SValue (z (pick [| 8; 8; 16; 32; 64 |])) in
  { M.loc_addr = addr; loc_size = size }

let rand_value_vou n =
  let maxv = if n >= 62 then 1 lsl 30 else (1 lsl n) - 1 in
  match rng_int 5 with
  | 0 -> vou_zero_r
  | 1 -> let a = rng_int (min maxv 200) in vou_range_r (z a) (z (a + rng_range 1 5))
  | _ -> vou_single_r (z (rng_int (min maxv 100000) + 1))

let model_suite ctx =
  let env = ctx.env in
  let le = true in
  run_case "api_model_plevel" ~mc:(fun () -> M.api_model_plevel) ~mc_wf:(fun p -> Z.gt p Z.zero) ~pm:Z.to_string
    ~mc_sound:(fun _ -> None) ~fc:None ~fc_sound:(fun _ -> None) ~cmp:(fun _ _ -> Equal);
  let scase ?attr name ~mc ~fc ~want =
    run_case ?attr name ~pf:(fun r -> pp_model (of_fc_model ctx r)) ~mc ~mc_wf:(wf_model_ref ctx) ~pm:pp_model ~mc_sound:want ~fc:(Some fc)
      ~fc_sound:(fun r -> want (of_fc_model ctx r)) ~cmp:(cmp_state ctx)
  in
  scase "api_m_bottom" ~mc:(fun () -> M.api_m_bottom) ~fc:(fun () -> FM.bottom) ~want:(fun r -> ok_if (r = M.MBottom) "not bottom");
  scase "api_m_top" ~mc:(fun () -> M.api_m_top) ~fc:(fun () -> FM.top) ~want:(fun r -> ok_if (r = M.MTop) "not top");
  let cs_empty = let cs = gen_cstate ctx in List.iter (fun id -> cs_set_default ctx cs id) (ctx.ids ()); cs in
  scase "api_m_empty" ~mc:(fun () -> M.api_m_empty) ~fc:(fun () -> FM.empty_map) ~want:(fun r -> gamma_model_ref ctx r cs_empty);
  for i = 0 to random_cases do
    let cs1 = gen_cstate ctx and cs2 = gen_cstate ctx and cs3 = gen_cstate ctx in
    let e1 = exact_state ctx cs1 and e2 = exact_state ctx cs2 and e3 = exact_state ctx cs3 in
    let all_in st ws = first_some (fun cs -> gamma_model_ref ctx st cs) ws in
    scase "api_m_join" ~mc:(fun () -> M.api_m_join env e1 e2)
      ~fc:(fun () -> FM.join (to_fc_model ctx e1) (to_fc_model ctx e2)) ~want:(fun r -> all_in r [ cs1; cs2 ]);
    let s12 = try M.api_m_join env e1 e2 with _ -> e1 in
    let s13 = try M.api_m_join env e1 e3 with _ -> e1 in
    let st, ws =
      match i mod 23 with
      | 7 -> (M.MTop, [ cs1; cs2 ])
      | 11 -> (M.MBottom, [])
      | 13 -> (e1, [ cs1 ])
      | _ -> (s12, [ cs1; cs2 ])
    in
    let ws = List.filter (fun cs -> gamma_model_ref ctx st cs = None) ws in
    set_ctx (fun () -> Printf.sprintf "e1=%s e2=%s st=%s" (pp_model e1) (pp_model e2) (pp_model st));
    let fst () = to_fc_model ctx st in
    (* Lmap.widen may enlarge the validity of a weak base (lmap.ml:450-457):
       the Frama-C side runs on a fresh copy of the weak base so that the
       shared universe stays in sync with the model environment. *)
    let wctx =
      let fresh = mk_allocated "dh_hw_widen" 8 ~weak:true ~min_alloc:31 ~max_alloc:63 in
      { ctx with fcb = (fun i -> if i = 7 then fresh else ctx.fcb i);
                 idb = (fun b -> if Base.equal b fresh then 7 else ctx.idb b) }
    in
    run_case "api_m_widen" ~pf:(fun r -> pp_model (of_fc_model wctx r)) ~mc:(fun () -> M.api_m_widen env e1 s12)
      ~mc_wf:(wf_model_ref ctx) ~pm:pp_model ~mc_sound:(fun r -> all_in r [ cs1; cs2 ])
      ~fc:(Some (fun () -> FM.widen (to_fc_model wctx e1) (to_fc_model wctx s12)))
      ~fc_sound:(fun r -> all_in (of_fc_model wctx r) [ cs1; cs2 ]) ~cmp:(cmp_state wctx);
    let a, b, wa = match rng_int 3 with 0 -> (e1, s12, [ cs1 ]) | 1 -> (s12, e1, [ cs1; cs2 ]) | _ -> (e2, s13, [ cs2 ]) in
    let incl_ok r = if r then all_in b wa else None in
    run_case "api_m_is_included" ~mc:(fun () -> M.api_m_is_included env a b) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
      ~mc_sound:incl_ok ~fc:(Some (fun () -> FM.is_included (to_fc_model ctx a) (to_fc_model ctx b))) ~fc_sound:incl_ok ~cmp:cmp_must;
    (* An allocated base bound on one side only is Bottom (dead) by default on
       the other: Frama-C's narrow then collapses the whole state. *)
    let one_sided_alloc =
      match s12, s13 with
      | M.MMap l1, M.MMap l2 ->
        List.exists (fun id -> (env (z id)).M.bi_kind = M.BKAllocated
                               && (List.mem_assoc (z id) l1 <> List.mem_assoc (z id) l2)) (ctx.ids ())
      | _ -> false
    in
    run_case "api_m_narrow" ~pf:(fun r -> pp_model (of_fc_model ctx r)) ~mc:(fun () -> M.api_m_narrow env le s12 s13)
      ~mc_wf:(wf_model_ref ctx) ~pm:pp_model ~mc_sound:(fun r -> all_in r [ cs1 ])
      ~fc:(Some (fun () -> FM.narrow (to_fc_model ctx s12) (to_fc_model ctx s13)))
      ~fc_sound:(fun r ->
        match all_in (of_fc_model ctx r) [ cs1 ] with
        | Some d when one_sided_alloc && not (FM.is_reachable r) -> Some ("design: allocated base bound on one side only; " ^ d)
        | Some d when not (FM.is_reachable r) && List.exists (fun cs -> List.exists (fun id ->
            (env (z id)).M.bi_kind = M.BKAllocated && not cs.live.(id)) (ctx.ids ())) [ cs1 ] ->
          (* the witness has a dead allocated base whose two bindings disagree *)
          let culprit =
            match s12, s13 with
            | M.MMap l1, M.MMap l2 ->
              List.find_map (fun (b, o1) ->
                  match List.assoc_opt b l2 with
                  | Some o2 when (env b).M.bi_kind = M.BKAllocated && not cs1.live.(zi b) ->
                    let sz = fsize ctx (zi b) in
                    (match Om.narrow (to_fc_om ?size:sz o1) (to_fc_om ?size:sz o2) with
                     | `Bottom -> Some (Printf.sprintf "dead allocated base %s narrows to Bottom" (Z.to_string b))
                     | `Value _ -> None)
                  | _ -> None) l1
            | _ -> None
          in
          (match culprit with
           | Some c -> Some ("design: " ^ c ^ " (the base may be unallocated); " ^ d)
           | None -> Some d)
        | Some d ->
          (* locate the base whose offsetmap narrow is Bottom *)
          let culprit =
            match s12, s13 with
            | M.MMap l1, M.MMap l2 ->
              List.find_map
                (fun (b, o1) ->
                  match List.assoc_opt b l2 with
                  | None -> None
                  | Some o2 -> (
                    let sz = fsize ctx (zi b) in
                    match Om.narrow (to_fc_om ?size:sz o1) (to_fc_om ?size:sz o2) with
                    | `Bottom -> Some (Printf.sprintf "base %s: Om.narrow %s %s = Bottom" (Z.to_string b) (pp_om o1) (pp_om o2))
                    | `Value _ -> None))
                l1
            | _ -> None
          in
          Some (d ^ " ; " ^ Option.value culprit ~default:"no single-base Om.narrow is Bottom")
        | None -> None)
      ~cmp:(cmp_state ctx);
    (* merge: t binds a subset of the bases of e3 *)
    let keep = Array.init (n_universe ()) (fun _ -> rng_bool ()) in
    let t = match e3 with M.MMap l -> M.MMap (List.filter (fun (b, _) -> keep.(zi b)) l) | x -> x in
    let merged = cs_copy cs1 in
    (match t with
     | M.MMap l -> List.iter (fun (b, _) -> let id = zi b in merged.live.(id) <- cs3.live.(id); merged.mem.(id) <- Array.copy cs3.mem.(id)) l
     | _ -> ());
    scase "api_m_merge" ~mc:(fun () -> M.api_m_merge s12 t) ~fc:(fun () -> FM.merge ~into:(to_fc_model ctx s12) (to_fc_model ctx t))
      ~want:(fun r -> gamma_model_ref ctx r merged);
    (* add_base / add_base_value *)
    let ab = pick state_ids in
    let asz = zi (Option.get (msize ctx ab)) in
    let bits = Array.make asz CB_uninit in
    fill_bits bits;
    let aom = om_of_bits bits in
    let cs_ab = cs_copy cs1 in
    cs_ab.live.(ab) <- true;
    cs_ab.mem.(ab) <- bits;
    scase "api_m_add_base" ~mc:(fun () -> M.api_m_add_base (z ab) aom st)
      ~fc:(fun () -> FM.add_base (ctx.fcb ab) (to_fc_om ?size:(fsize ctx ab) aom) (fst ()))
      ~want:(fun r -> if st = M.MBottom then None else if List.memq cs1 ws then gamma_model_ref ctx r cs_ab else None);
    let size_v = if asz mod 8 <> 0 then asz else pick (Array.of_list (List.filter (fun d -> asz mod d = 0) [ 8; 16; 32 ])) in
    let wv = z (rng_int (1 lsl (min size_v 20))) in
    let vv = vou_single_r wv in
    let rep = Array.init asz (fun p -> CB_bit (z_testbit wv (p mod size_v))) in
    let cs_abv = cs_copy cs1 in
    cs_abv.live.(ab) <- true;
    cs_abv.mem.(ab) <- rep;
    scase "api_m_add_base_value" ~mc:(fun () -> M.api_m_add_base_value (z ab) (z asz) vv (z size_v) st)
      ~fc:(fun () -> FM.add_base_value (ctx.fcb ab) ~size:(Option.get (fsize ctx ab)) (to_fc_vou vv) ~size_v:(z size_v) (fst ()))
      ~want:(fun r -> if st = M.MBottom then None else if List.memq cs1 ws then gamma_model_ref ctx r cs_abv else None);
    (* remove / filter / remove_variables / replace *)
    let defaulted ids = let cs = cs_copy cs1 in List.iter (cs_set_default ctx cs) ids; cs in
    let w_ok r cs = if List.memq cs1 ws then gamma_model_ref ctx r cs else None in
    scase "api_m_remove_base" ~mc:(fun () -> M.api_m_remove_base (z ab) st) ~fc:(fun () -> FM.remove_base (ctx.fcb ab) (fst ()))
      ~want:(fun r -> w_ok r (defaulted [ ab ]));
    let dropped = List.filter (fun id -> not keep.(id)) (ctx.ids ()) in
    scase "api_m_filter_base" ~mc:(fun () -> M.api_m_filter_base (fun b -> let i = zi b in i >= 0 && i < n_universe () && keep.(i)) st)
      ~fc:(fun () -> FM.filter_base (fun fb -> let i = id_or_999 ctx fb in i < n_universe () && keep.(i)) (fst ()))
      ~want:(fun r -> w_ok r (defaulted (List.filter (fun id -> id > 0) dropped)));
    let rv = List.sort_uniq compare [ pick state_ids; pick state_ids ] in
    scase "api_m_remove_variables" ~mc:(fun () -> M.api_m_remove_variables (List.map z rv) st)
      ~fc:(fun () -> FM.remove_variables (List.map (fun id -> Base.to_varinfo (ctx.fcb id)) rv) (fst ()))
      ~want:(fun r -> w_ok r (defaulted rv));
    let rf, rt = pick [| (2, 5); (5, 2); (2, 8); (3, 6); (6, 3); (3, 10); (6, 7); (2, 3); (4, 4) |] in
    let rep_ok r =
      if not (List.memq cs1 ws) then None
      else
        let v1 = cs_copy cs1 in
        if rf <> rt then cs_set_default ctx v1 rf;
        let v2 = cs_copy v1 in
        if rf <> rt && cs1.live.(rf) && Array.length cs1.mem.(rf) = Array.length cs1.mem.(rt) then (
          v2.mem.(rt) <- Array.copy cs1.mem.(rf);
          v2.live.(rt) <- true);
        match gamma_model_ref ctx r v1 with Some d -> Some ("target kept: " ^ d) | None -> (
          if v2 == v1 then None else match gamma_model_ref ctx r v2 with Some d -> Some ("target moved: " ^ d) | None -> None)
    in
    (* Frama-C asserts on a substitution between bases whose offsetmaps have
       different sizes (precondition, see known_bugs): only same-size pairs. *)
    run_case "api_m_replace_base" ~pf:(fun r -> pp_model (of_fc_model ctx r))
      ~mc:(fun () -> M.api_m_replace_base env (z rf) (z rt) st) ~mc_wf:(wf_model_ref ctx) ~pm:pp_model ~mc_sound:rep_ok
      ~fc:(if fsize ctx rf = fsize ctx rt then Some (fun () -> FM.replace_base (Base.substitution_from_list [ (ctx.fcb rf, ctx.fcb rt) ]) (fst ())) else None)
      ~fc_sound:(fun r -> rep_ok (of_fc_model ctx r)) ~cmp:(cmp_state ctx);
    (* lookups *)
    let fb = pick state_ids in
    let lookup_ok r =
      match r with
      | M.BLBottom -> ok_if (ws = []) "bottom lookup on a reachable state"
      | M.BLTop | M.BLUnbound -> None
      | M.BLValue om -> first_some (fun cs -> if cs.live.(fb) && not (gamma_om_ref true om cs.mem.(fb)) then Some "lookup contents lost" else None) ws
    in
    let of_fc_lookup = function
      | `Bottom -> M.BLBottom
      | `Top -> M.BLTop
      | `Value om -> M.BLValue (of_fc_om ?size:(msize ctx fb) om)
    in
    let pp_lookup = function M.BLBottom -> "Bottom" | M.BLTop -> "Top" | M.BLUnbound -> "Unbound" | M.BLValue om -> pp_om om in
    run_case "api_m_find_base" ~mc:(fun () -> M.api_m_find_base (z fb) st) ~mc_wf:(fun _ -> true) ~pm:pp_lookup ~mc_sound:lookup_ok
      ~fc:(Some (fun () -> try of_fc_lookup (FM.find_base (ctx.fcb fb) (fst ())) with Not_found -> M.BLUnbound))
      ~fc_sound:lookup_ok ~cmp:(fun a b -> cmp_eq a b);
    run_case "api_m_find_base_or_default" ~mc:(fun () -> M.api_m_find_base_or_default env (z fb) st) ~mc_wf:(fun _ -> true)
      ~pm:pp_lookup ~mc_sound:lookup_ok
      ~fc:(Some (fun () -> of_fc_lookup (FM.find_base_or_default (ctx.fcb fb) (fst ()))))
      ~fc_sound:lookup_ok ~cmp:(fun a b -> cmp_eq a b);
    let reach_ok r = if r then None else ok_if (ws = []) "unreachable but has a concrete state" in
    run_case "api_m_is_reachable" ~mc:(fun () -> M.api_m_is_reachable st) ~mc_wf:(fun _ -> true) ~pm:string_of_bool
      ~mc_sound:reach_ok ~fc:(Some (fun () -> FM.is_reachable (fst ()))) ~fc_sound:reach_ok ~cmp:cmp_eq;
    let top_ok r = ok_if (r = (st = M.MTop)) "is_top" in
    run_case "api_m_is_top" ~mc:(fun () -> M.api_m_is_top st) ~mc_wf:(fun _ -> true) ~pm:string_of_bool ~mc_sound:top_ok
      ~fc:(Some (fun () -> FM.is_top (fst ()))) ~fc_sound:top_ok ~cmp:cmp_eq;
    let empty_ok r = ok_if (r = (st = M.MMap [])) "is_empty" in
    run_case "api_m_is_empty" ~mc:(fun () -> M.api_m_is_empty st) ~mc_wf:(fun _ -> true) ~pm:string_of_bool ~mc_sound:empty_ok
      ~fc:(Some (fun () -> FM.is_empty_map (fst ()))) ~fc_sound:empty_ok ~cmp:cmp_eq;
    (* reads *)
    let loc = rand_mloc () in
    set_ctx (fun () -> Printf.sprintf "st=%s loc=%s" (pp_model st) (pp_loc loc));
    let floc () = to_fc_loc ctx loc in
    let cb = rng_bool () in
    let n = match loc.M.loc_size with M.SValue n -> n | M.STop -> Z.zero in
    let read_ok ~indet r =
      first_some
        (fun cs ->
          first_some
            (fun (id, o) ->
              let cw = read_bits cs id o (zi n) in
              let fully = not (cword_has_uninit cw || cword_has_esc cw) in
              if (not indet) && not fully then None
              else
                let ok = if cb && indet then gamma_v_conflated_ref le (zi n) r cw else gamma_v_ref le (zi n) r cw in
                if ok then None else Some (Printf.sprintf "read (b%d,%d)/%s not covered" id o (Z.to_string n)))
            (targets ctx cs ~write:false loc.M.loc_addr n))
        ws
    in
    run_case "api_m_find_indeterminate" ~pf:pp_vou ~mc:(fun () -> M.api_m_find_indeterminate env le cb st loc) ~mc_wf:wf_vou_ref ~pm:pp_vou
      ~mc_sound:(read_ok ~indet:true)
      ~fc:(Some (fun () -> of_fc_vou (FM.find_indeterminate ~conflate_bottom:cb (fst ()) (floc ()))))
      ~fc_sound:(read_ok ~indet:true) ~cmp:cmp_vou;
    run_case "api_m_find" ~pf:pp_vou ~mc:(fun () -> M.api_m_find env le cb st loc) ~mc_wf:wf_vou_ref ~pm:pp_vou ~mc_sound:(read_ok ~indet:false)
      ~fc:(Some (fun () -> { M.vou_flags = vou_flags_v true false; vou_val = of_fc_scalar (FM.find ~conflate_bottom:cb (fst ()) (floc ())) }))
      ~fc_sound:(read_ok ~indet:false) ~cmp:cmp_vou;
    (* writes *)
    let exact = rng_bool () in
    let v = rand_value_vou (max 1 (zi n)) in
    let write_ok ~indet v r =
      first_some
        (fun cs ->
          first_some
            (fun (id, o) ->
              let cws =
                (match vou_sample v with Some w -> [ cword_of_z le (zi n) w ] | None -> [])
                @ if indet && not v.M.vou_flags.M.v_init then [ Array.make (zi n) CB_uninit ] else []
              in
              match first_some (fun cw -> match gamma_model_ref ctx r (write_bits cs id o cw) with
                  | None -> None | Some d -> Some (Printf.sprintf "write (b%d,%d): %s" id o d)) cws with
              | Some d -> Some d
              | None ->
                (* a weak base summarizes several blocks: the written block may
                   be another one, so the unchanged contents must stay *)
                if is_weak_validity_ref (env (z id)).M.bi_validity then
                  Option.map (fun d -> Printf.sprintf "weak write (b%d,%d), unchanged block: %s" id o d) (gamma_model_ref ctx r cs)
                else None)
            (targets ctx cs ~write:true loc.M.loc_addr n))
        ws
    in
    (* Lmap.add_binding keeps ~exact for an imprecise location (several bases
       or several offsets): same root cause as the multi-base defect *)
    let multibase_attr () =
      let single = match loc.M.loc_addr with M.ABMap [ (_, iv) ] -> ival_is_bounded iv && List.length (ival_points_in iv (z (-100000)) (z 100000)) <= 1 | _ -> false in
      if exact && not single then Some "bug_lmap_add_binding_exact_multibase" else None
    in
    scase ~attr:multibase_attr "api_m_add_binding" ~mc:(fun () -> M.api_m_add_binding env le exact st loc v)
      ~fc:(fun () -> FM.add_binding ~exact (fst ()) (floc ()) (to_fc_scalar v.M.vou_val)) ~want:(write_ok ~indet:false v);
    let vi = if rng_bool () then { v with M.vou_flags = vou_flags_v false false } else v in
    (* V_Or_Uninitialized.initialized: same value, flags cleared *)
    let vin = if rng_bool () then { vi with M.vou_flags = vou_flags_v (rng_bool ()) (rng_bool ()) } else vi in
    let init_ok r =
      match vou_sample vin with
      | None -> ok_if (r.M.vou_val = M.VBot) "value appeared"
      | Some w ->
        let cw = cword_of_z le 32 w in
        ok_if (gamma_v_ref le 32 r cw && r.M.vou_flags.M.v_init && not r.M.vou_flags.M.v_esc) "initialized value lost or flags kept"
    in
    run_case "api_vou_make_initialized" ~pf:pp_vou ~mc:(fun () -> M.api_vou_make_initialized vin) ~mc_wf:wf_vou_ref ~pm:pp_vou
      ~mc_sound:init_ok ~fc:(Some (fun () -> of_fc_vou (Vou.initialized (Vou.get_v (to_fc_vou vin)))))
      ~fc_sound:init_ok ~cmp:cmp_vou;
    scase ~attr:multibase_attr "api_m_add_indeterminate_binding" ~mc:(fun () -> M.api_m_add_indeterminate_binding env le exact st loc vi)
      ~fc:(fun () -> FM.add_indeterminate_binding ~exact (fst ()) (floc ()) (to_fc_vou vi)) ~want:(write_ok ~indet:true vi);
    (* reductions: v is the value read in cs1 at a single location, widened *)
    let rb = pick state_ids in
    let rsz = zi (Option.get (msize ctx rb)) in
    let rn = if rsz >= 8 then 8 else rsz in
    let ro = if rsz >= 8 then 8 * rng_int (rsz / 8) else 0 in
    let rloc = loc1 rb ro rn in
    let rloc = if rng_int 6 = 0 then { rloc with M.loc_addr = M.ABMap [ (z rb, M.IRange (Some Z.zero, Some (z 8), Z.zero, z 8)) ] } else rloc in
    let rv =
      let cw = read_bits cs1 rb ro rn in
      match cword_to_z_opt le cw with
      | Some u -> if rng_bool () then vou_single_r u else vou_range_r u (Z.add u (z 3))
      | None -> vou_top_r
    in
    let reduce_ok ~indet v r =
      first_some
        (fun cs ->
          let pts = targets ctx cs ~write:false rloc.M.loc_addr (z rn) in
          let consistent = List.for_all (fun (id, o) -> let cw = read_bits cs id o rn in
                                          (indet || not (cword_has_uninit cw || cword_has_esc cw)) && gamma_v_ref le rn v cw) pts in
          if consistent && pts <> [] then gamma_model_ref ctx r cs else None)
        ws
    in
    let frl () = to_fc_loc ctx rloc in
    let fc_reduce f = if Loc.cardinal_zero_or_one (frl ()) then Some f else None in
    run_case "api_m_reduce_indeterminate_binding" ~mc:(fun () -> M.api_m_reduce_indeterminate_binding env le st rloc rv)
      ~mc_wf:(wf_model_ref ctx) ~pm:pp_model ~mc_sound:(reduce_ok ~indet:true rv)
      ~fc:(fc_reduce (fun () -> FM.reduce_indeterminate_binding (fst ()) (frl ()) (to_fc_vou rv)))
      ~fc_sound:(fun r -> reduce_ok ~indet:true rv (of_fc_model ctx r)) ~cmp:(cmp_state ctx);
    let rvi = { rv with M.vou_flags = vou_flags_v true false } in
    run_case "api_m_reduce_previous_binding" ~mc:(fun () -> M.api_m_reduce_previous_binding env le st rloc rvi)
      ~mc_wf:(wf_model_ref ctx) ~pm:pp_model ~mc_sound:(reduce_ok ~indet:false rvi)
      ~fc:(fc_reduce (fun () -> FM.reduce_previous_binding (fst ()) (frl ()) (to_fc_scalar rvi.M.vou_val)))
      ~fc_sound:(fun r -> reduce_ok ~indet:false rvi (of_fc_model ctx r)) ~cmp:(cmp_state ctx);
    (* copy / paste *)
    let cn = if Z.gt n Z.zero then n else z 8 in
    let copy_ok r =
      first_some
        (fun cs ->
          first_some
            (fun (id, o) ->
              match r with
              | M.Bottom -> Some "copy is bottom on a valid source"
              | M.Value om ->
                if gamma_om_ref le om (read_bits cs id o (zi cn)) then None else Some (Printf.sprintf "copy of (b%d,%d) not covered" id o))
            (targets ctx cs ~write:false loc.M.loc_addr cn))
        ws
    in
    let pp_obom = function M.Bottom -> "Bottom" | M.Value om -> pp_om om in
    run_case "api_m_copy_offsetmap" ~mc:(fun () -> M.api_m_copy_offsetmap env le st loc.M.loc_addr cn)
      ~mc_wf:(function M.Bottom -> true | M.Value om -> wf_om_ref om && Z.equal (om_size_ref om) cn) ~pm:pp_obom ~mc_sound:copy_ok
      ~fc:(Some (fun () -> FM.copy_offsetmap (to_fc_bits ctx loc.M.loc_addr) cn (fst ())))
      ~fc_sound:(fun r -> copy_ok (match r with `Bottom -> M.Bottom | `Value om -> M.Value (of_fc_om ~size:cn om)))
      ~cmp:cmp_om;
    let src_bits = Array.make (zi cn) CB_uninit in
    fill_bits src_bits;
    let from = om_of_bits src_bits in
    let paste_ok r =
      first_some
        (fun cs ->
          first_some
            (fun (id, o) -> match gamma_model_ref ctx r (write_bits cs id o src_bits) with
               | Some d -> Some (Printf.sprintf "paste at (b%d,%d): %s" id o d)
               | None ->
                 if is_weak_validity_ref (env (z id)).M.bi_validity then
                   Option.map (fun d -> Printf.sprintf "weak paste (b%d,%d), unchanged block: %s" id o d) (gamma_model_ref ctx r cs)
                 else None)
            (targets ctx cs ~write:true loc.M.loc_addr cn))
        ws
    in
    scase ~attr:multibase_attr "api_m_paste_offsetmap" ~mc:(fun () -> M.api_m_paste_offsetmap env le exact st from loc.M.loc_addr cn)
      ~fc:(fun () -> FM.paste_offsetmap ~from:(to_fc_om from) ~dst_addr:(to_fc_bits ctx loc.M.loc_addr) ~size:cn ~exact (fst ()))
      ~want:paste_ok;
    (* ==================================================================== *)
    (* LmapParam: the Top/Bottom wrappers and the per-base steps of Lmap     *)
    (* ==================================================================== *)
    let to_lm = function M.MBottom -> M.LMBottom | M.MTop -> M.LMTop | M.MMap l -> M.LMMap l in
    let of_lm = function M.LMBottom -> M.MBottom | M.LMTop -> M.MTop | M.LMMap l -> M.MMap l in
    let is_map = function M.MMap _ -> true | _ -> false in
    let on_map f l = match f (M.MMap l) with M.MMap l' -> l' | _ -> failwith "the operation on maps left the maps" in
    let on_maps f l1 l2 = match f (M.MMap l1) (M.MMap l2) with M.MMap l' -> l' | _ -> failwith "the operation on maps left the maps" in
    let m_equal (l1 : (M.base_id0 * M.offsetmap) list) l2 = l1 = l2 in
    (* a wrapper around an operation on maps: [sound] holds for Frama-C too, [exact] for the wrapper only *)
    let wcase ?attr ?(wc = ctx) name ~mc ~fc ~sound ~exact =
      run_case ?attr name ~pf:(fun r -> pp_model (of_fc_model wc r)) ~mc ~mc_wf:(wf_model_ref ctx) ~pm:pp_model
        ~mc_sound:(fun r -> match sound r with Some d -> Some d | None -> exact r)
        ~fc ~fc_sound:(fun r -> sound (of_fc_model wc r)) ~cmp:(cmp_state wc)
    in
    (* ---- the tests of the constructor, on a map, the empty map, Top and Bottom ---- *)
    List.iter
      (fun x ->
        set_ctx (fun () -> "state=" ^ pp_model x);
        let fx () = to_fc_model ctx x in
        let pred name mc want fc =
          let chk r = ok_if (r = want) "not the test of the constructor" in
          run_case name ~mc ~mc_wf:(fun _ -> true) ~pm:string_of_bool ~mc_sound:chk ~fc:(Some fc) ~fc_sound:chk ~cmp:cmp_eq
        in
        pred "api_lm_is_top" (fun () -> M.api_lm_is_top (to_lm x)) (x = M.MTop) (fun () -> FM.is_top (fx ()));
        pred "api_lm_is_bottom" (fun () -> M.api_lm_is_bottom (to_lm x)) (x = M.MBottom) (fun () -> not (FM.is_reachable (fx ())));
        pred "api_lm_is_reachable" (fun () -> M.api_lm_is_reachable (to_lm x)) (x <> M.MBottom) (fun () -> FM.is_reachable (fx ()));
        pred "api_lm_is_empty_map"
          (fun () -> M.api_lm_is_empty_map (fun l -> M.api_m_is_empty (M.MMap l)) (to_lm x))
          (x = M.MMap [])
          (fun () -> FM.is_empty_map (fx ())))
      [ st; M.MMap []; M.MTop; M.MBottom ];
    (* ---- join and inclusion: each operand is a map, Top or Bottom, with the concrete states it holds ---- *)
    let sx, wx = match i mod 5 with 0 -> (M.MTop, [ cs1 ]) | 1 -> (M.MBottom, []) | _ -> (e1, [ cs1 ]) in
    let sy, wy = match i mod 7 with 0 -> (M.MTop, [ cs2 ]) | 1 -> (M.MBottom, []) | 2 -> (e1, [ cs1 ]) | _ -> (e2, [ cs2 ]) in
    set_ctx (fun () -> Printf.sprintf "sx=%s sy=%s" (pp_model sx) (pp_model sy));
    wcase "api_lm_join_top_bot"
      ~mc:(fun () -> of_lm (M.api_lm_join_top_bot m_equal (on_maps (M.api_m_join env)) (to_lm sx) (to_lm sy)))
      ~fc:(Some (fun () -> FM.join (to_fc_model ctx sx) (to_fc_model ctx sy)))
      ~sound:(fun r -> all_in r (wx @ wy))
      ~exact:(fun r ->
          match sx, sy with
          | M.MBottom, x | x, M.MBottom -> ok_if (r = x) "the join with Bottom is not the other operand"
          | M.MTop, _ | _, M.MTop -> ok_if (r = M.MTop) "the join with Top is not Top"
          | _ ->
            if sx = sy then ok_if (r = sx) "the join of a state with itself is not that state"
            else ok_if (r = M.api_m_join env sx sy) "on two maps, not the join of the maps");
    let incl_case sa sb wsa =
      set_ctx (fun () -> Printf.sprintf "a=%s b=%s" (pp_model sa) (pp_model sb));
      let sound r = if r then all_in sb wsa else None in
      run_case "api_lm_is_included_top_bot"
        ~mc:(fun () ->
            M.api_lm_is_included_top_bot (fun l1 l2 -> M.api_m_is_included env (M.MMap l1) (M.MMap l2)) (to_lm sa) (to_lm sb))
        ~mc_wf:(fun _ -> true) ~pm:string_of_bool
        ~mc_sound:(fun r ->
            match sound r with
            | Some d -> Some d
            | None -> (
              match sa, sb with
              | M.MBottom, _ | _, M.MTop -> ok_if r "Bottom is included in every state, and every state in Top"
              | M.MTop, _ | M.MMap _, M.MBottom -> ok_if (not r) "Top is included in Top only, and a map never in Bottom"
              | _ -> ok_if (r = M.api_m_is_included env sa sb) "on two maps, not the inclusion of the maps"))
        ~fc:(Some (fun () -> FM.is_included (to_fc_model ctx sa) (to_fc_model ctx sb)))
        ~fc_sound:sound ~cmp:cmp_must
    in
    incl_case sx sy wx;
    incl_case a b wa;
    (* ---- narrow: cs1 is in both operands unless one is Bottom; Frama-C on two maps is the case of api_m_narrow ---- *)
    let nx, ny =
      match i mod 6 with
      | 0 -> (M.MTop, s13)
      | 1 -> (s12, M.MTop)
      | 2 -> (M.MBottom, s13)
      | 3 -> (s12, M.MBottom)
      | 4 -> (s12, s12)
      | _ -> (s12, s13)
    in
    set_ctx (fun () -> Printf.sprintf "nx=%s ny=%s" (pp_model nx) (pp_model ny));
    let m_narrow l1 l2 =
      match M.api_m_narrow env le (M.MMap l1) (M.MMap l2) with
      | M.MMap l -> Some l
      | M.MBottom -> None
      | M.MTop -> failwith "the narrowing of two maps is Top"
    in
    wcase "api_lm_narrow_top_bot"
      ~mc:(fun () -> of_lm (M.api_lm_narrow_top_bot m_equal m_narrow (to_lm nx) (to_lm ny)))
      ~fc:(if is_map nx && is_map ny then None else Some (fun () -> FM.narrow (to_fc_model ctx nx) (to_fc_model ctx ny)))
      ~sound:(fun r -> if nx = M.MBottom || ny = M.MBottom then None else all_in r [ cs1 ])
      ~exact:(fun r ->
          match nx, ny with
          | M.MBottom, _ | _, M.MBottom -> ok_if (r = M.MBottom) "the narrowing with Bottom is not Bottom"
          | M.MTop, x | x, M.MTop -> ok_if (r = x) "the narrowing with Top is not the other operand"
          | _ -> if nx = ny then ok_if (r = nx) "the narrowing of a state with itself is not that state"
            else ok_if (r = M.api_m_narrow env le nx ny) "on two maps, not the narrowing of the maps");
    (* ---- widen: Frama-C requires the first operand included in the second, and may enlarge a weak base ---- *)
    let ux, uy, uw =
      match i mod 6 with
      | 0 -> (M.MBottom, s12, [ cs1; cs2 ])
      | 1 -> (M.MTop, s12, [ cs1; cs2 ])
      | 2 -> (e1, M.MTop, [ cs1 ])
      | 3 -> (e1, M.MBottom, [ cs1 ])
      | _ -> (e1, s12, [ cs1; cs2 ])
    in
    set_ctx (fun () -> Printf.sprintf "ux=%s uy=%s" (pp_model ux) (pp_model uy));
    let wctx2 =
      let fresh = mk_allocated "dh_hw_widen" 8 ~weak:true ~min_alloc:31 ~max_alloc:63 in
      { ctx with fcb = (fun k -> if k = 7 then fresh else ctx.fcb k); idb = (fun fbase -> if Base.equal fbase fresh then 7 else ctx.idb fbase) }
    in
    wcase ~wc:wctx2 "api_lm_widen_top_bot"
      ~mc:(fun () -> of_lm (M.api_lm_widen_top_bot (on_maps (M.api_m_widen env)) (to_lm ux) (to_lm uy)))
      ~fc:(if is_map uy && ux <> M.MTop then Some (fun () -> FM.widen (to_fc_model wctx2 ux) (to_fc_model wctx2 uy)) else None)
      ~sound:(fun r -> all_in r uw)
      ~exact:(fun r ->
          match ux, uy with
          | M.MTop, _ | _, M.MTop -> ok_if (r = M.MTop) "the widening with Top is not Top"
          | M.MBottom, x | x, M.MBottom -> ok_if (r = x) "the widening with Bottom is not the other operand"
          | _ -> ok_if (r = M.api_m_widen env ux uy) "on two maps, not the widening of the maps");
    (* ---- merge: Top and Bottom of either operand are kept; Frama-C returns [t] for ~into:Top (recorded defect) ---- *)
    let into, tt =
      match i mod 7 with
      | 0 -> (M.MTop, t)
      | 1 -> (M.MBottom, t)
      | 2 -> (s12, M.MTop)
      | 3 -> (s12, M.MBottom)
      | _ -> (s12, t)
    in
    set_ctx (fun () -> Printf.sprintf "into=%s t=%s" (pp_model into) (pp_model tt));
    wcase "api_lm_merge_top_bot"
      ~attr:(fun () -> if into = M.MTop && is_map tt then Some "bug_lmap_merge_into_top" else None)
      ~mc:(fun () -> of_lm (M.api_lm_merge_top_bot (on_maps M.api_m_merge) (to_lm into) (to_lm tt)))
      ~fc:(Some (fun () -> FM.merge ~into:(to_fc_model ctx into) (to_fc_model ctx tt)))
      ~sound:(fun r -> if into = M.MBottom || tt = M.MBottom then None else gamma_model_ref ctx r merged)
      ~exact:(fun r ->
          match into, tt with
          | M.MBottom, _ | _, M.MBottom -> ok_if (r = M.MBottom) "the merge with Bottom is not Bottom"
          | M.MTop, _ | _, M.MTop -> ok_if (r = M.MTop) "the merge with Top is not Top"
          | _ -> ok_if (r = M.api_m_merge into tt) "on two maps, not the merge of the maps");
    (* ---- remove and filter: the operation on the map, Top and Bottom left as they are ---- *)
    set_ctx (fun () -> Printf.sprintf "st=%s base=%d" (pp_model st) ab);
    let keeps whole r =
      if is_map st then ok_if (r = whole ()) "on a map, not the operation on the map" else ok_if (r = st) "Top and Bottom are left as they are"
    in
    let keep_pred b' = let k = zi b' in k >= 0 && k < n_universe () && keep.(k) in
    wcase "api_lm_remove_base_step"
      ~mc:(fun () -> of_lm (M.api_lm_remove_base_step (on_map (M.api_m_remove_base (z ab))) (to_lm st)))
      ~fc:(Some (fun () -> FM.remove_base (ctx.fcb ab) (fst ())))
      ~sound:(fun r -> w_ok r (defaulted [ ab ]))
      ~exact:(keeps (fun () -> M.api_m_remove_base (z ab) st));
    wcase "api_lm_filter_base_step"
      ~mc:(fun () ->
          of_lm
            (M.api_lm_filter_base_step
               (on_map (M.api_m_filter_base keep_pred))
               (to_lm st)))
      ~fc:(Some (fun () -> FM.filter_base (fun fbase -> let k = id_or_999 ctx fbase in k < n_universe () && keep.(k)) (fst ())))
      ~sound:(fun r -> w_ok r (defaulted (List.filter (fun id -> id > 0) dropped)))
      ~exact:(keeps (fun () -> M.api_m_filter_base keep_pred st));
    (* ---- lookup with a default: the step agrees with find_base_or_default on the same state ---- *)
    set_ctx (fun () -> Printf.sprintf "st=%s base=%d" (pp_model st) fb);
    let def_lookup = match M.api_m_find_base_or_default env (z fb) (M.MMap []) with M.BLValue d -> M.Value d | _ -> M.Bottom in
    let whole_lookup = try Some (M.api_m_find_base_or_default env (z fb) st) with _ -> None in
    run_case "api_lm_find_base_or_default"
      ~mc:(fun () ->
          match M.api_lm_find_base_or_default (List.assoc_opt (z fb)) def_lookup (to_lm st) with
          | M.LMLBottom -> M.BLBottom
          | M.LMLTop -> M.BLTop
          | M.LMLValue om -> M.BLValue om)
      ~mc_wf:(fun _ -> true) ~pm:pp_lookup
      ~mc_sound:(fun r ->
          match lookup_ok r with
          | Some d -> Some d
          | None -> ok_if (whole_lookup = Some r) "differs from find_base_or_default on the same state")
      ~fc:(Some (fun () -> of_fc_lookup (FM.find_base_or_default (ctx.fcb fb) (fst ()))))
      ~fc_sound:lookup_ok
      ~cmp:(fun x y -> cmp_eq x y);
    (* ==================================================================== *)
    (* The per-base steps, on Frama-C's own offsetmaps and values, as the    *)
    (* fork's lmap.ml instantiates them                                      *)
    (* ==================================================================== *)
    let ob = function `Bottom -> M.Bottom | `Value x -> M.Value x in
    let base_om s fbase = match FM.find_base_or_default fbase s with `Value om -> M.Value om | `Bottom | `Top -> M.Bottom in
    let set_base fbase s = function M.LMKeep -> s | M.LMSet om -> FM.add_base fbase om s | M.LMRemove -> FM.remove_base fbase s in
    let finalize had s = match M.api_lm_finalize_binding had s with M.LMMap s' -> s' | M.LMBottom -> FM.bottom | M.LMTop -> FM.top in
    (match st, loc.M.loc_addr with
     | M.MMap _, M.ABMap tl ->
       set_ctx (fun () -> Printf.sprintf "st=%s loc=%s exact=%b" (pp_model st) (pp_loc loc) exact);
       (* the bases of the location, each with its validity and its offsets *)
       let fold_bases f init =
         List.fold_left (fun acc (b', iv) -> let fbase = ctx.fcb (zi b') in f fbase (Base.validity fbase) (to_fc_ival iv) acc) init tl
       in
       (* read: Lmap.find folds the step over the bases *)
       let re_find () =
         let s0 = fst () in
         let r =
           fold_bases
             (fun fbase validity offsets acc ->
               let find_om om =
                 match loc.M.loc_size with
                 | M.STop -> ob (Om.find_imprecise_everywhere om)
                 | M.SValue size -> ob (Om.find ~validity ~conflate_bottom:cb ~offsets ~size om)
               in
               M.api_lm_find_step Vou.join find_om (base_om s0 fbase) acc)
             M.Bottom
         in
         match r with M.Bottom -> Vou.bottom | M.Value x -> x
       in
       run_case "api_lm_find_step" ~pf:pp_vou
         ~mc:(fun () -> of_fc_vou (re_find ()))
         ~mc_wf:(fun _ -> true) ~pm:pp_vou
         ~mc_sound:(read_ok ~indet:true)
         ~fc:(Some (fun () -> of_fc_vou (FM.find_indeterminate ~conflate_bottom:cb (fst ()) (floc ()))))
         ~fc_sound:(read_ok ~indet:true) ~cmp:cmp_vou;
       (* copy: Lmap.copy_offsetmap folds the step over the bases *)
       let re_copy () =
         let s0 = fst () in
         fold_bases
           (fun fbase validity offsets acc ->
             M.api_lm_copy_offsetmap_step Om.join (fun om -> ob (Om.copy_slice ~validity ~offsets ~size:cn om)) (base_om s0 fbase) acc)
           M.Bottom
       in
       run_case "api_lm_copy_offsetmap_step"
         ~mc:(fun () -> match re_copy () with M.Bottom -> M.Bottom | M.Value om -> M.Value (of_fc_om ~size:cn om))
         ~mc_wf:(fun _ -> true) ~pm:pp_obom ~mc_sound:copy_ok
         ~fc:(Some (fun () -> FM.copy_offsetmap (to_fc_bits ctx loc.M.loc_addr) cn (fst ())))
         ~fc_sound:(fun r -> copy_ok (match r with `Bottom -> M.Bottom | `Value om -> M.Value (of_fc_om ~size:cn om)))
         ~cmp:cmp_om;
       (* write: Lmap.add_binding folds the step over the bases, then finalizes *)
       let fv = to_fc_vou vi in
       let re_write () =
         let s0 = fst () in
         let card01 = Loc.cardinal_zero_or_one (floc ()) in
         let had, res =
           fold_bases
             (fun fbase validity offsets (had, res) ->
               let update_om ex om =
                 ob
                   (match loc.M.loc_size with
                    | M.STop -> Om.update_imprecise_everywhere ~validity (Origin.current Origin.Misalign_write) fv om
                    | M.SValue size -> Om.update ~validity ~exact:ex ~offsets ~size fv om)
               in
               let had', act = M.api_lm_add_binding_step exact card01 Om.equal update_om (base_om s0 fbase) had in
               (had', set_base fbase res act))
             (false, s0)
         in
         finalize had res
       in
       run_case "api_lm_add_binding_step" ~attr:multibase_attr ~pf:(fun r -> pp_model (of_fc_model ctx r))
         ~mc:(fun () -> of_fc_model ctx (re_write ()))
         ~mc_wf:(fun _ -> true) ~pm:pp_model
         ~mc_sound:(write_ok ~indet:true vi)
         ~fc:(Some (fun () -> FM.add_indeterminate_binding ~exact (fst ()) (floc ()) fv))
         ~fc_sound:(fun r -> write_ok ~indet:true vi (of_fc_model ctx r))
         ~cmp:(cmp_state ctx);
       (* paste: Lmap.paste_offsetmap folds the step over the bases, then finalizes *)
       let ffrom = to_fc_om from in
       let re_paste () =
         let s0 = fst () in
         let card01 = Loc.cardinal_zero_or_one (to_fc_loc ctx { M.loc_addr = loc.M.loc_addr; loc_size = M.SValue cn }) in
         let had, res =
           fold_bases
             (fun fbase validity offsets (had, res) ->
               let paste_fn ex om = ob (Om.paste_slice ~validity ~exact:ex ~from:ffrom ~size:cn ~offsets om) in
               let had', act = M.api_lm_paste_offsetmap_step exact card01 cn Om.equal paste_fn (base_om s0 fbase) had in
               (had', set_base fbase res act))
             (false, s0)
         in
         finalize had res
       in
       run_case "api_lm_paste_offsetmap_step" ~attr:multibase_attr ~pf:(fun r -> pp_model (of_fc_model ctx r))
         ~mc:(fun () -> of_fc_model ctx (re_paste ()))
         ~mc_wf:(fun _ -> true) ~pm:pp_model ~mc_sound:paste_ok
         ~fc:(Some (fun () -> FM.paste_offsetmap ~from:ffrom ~dst_addr:(to_fc_bits ctx loc.M.loc_addr) ~size:cn ~exact (fst ())))
         ~fc_sound:(fun r -> paste_ok (of_fc_model ctx r))
         ~cmp:(cmp_state ctx)
     | _ -> ());
    (* a paste of no bit keeps the base and leaves the state reachable *)
    run_case "api_lm_paste_offsetmap_step"
      ~mc:(fun () ->
          M.api_lm_paste_offsetmap_step exact (rng_bool ()) Z.zero Om.equal (fun _ _ -> M.Bottom) (base_om (FM.empty_map) (ctx.fcb ab)) false)
      ~mc_wf:(fun _ -> true)
      ~pm:(fun (h, _) -> string_of_bool h)
      ~mc_sound:(fun (h, act) -> ok_if (h && (match act with M.LMKeep -> true | _ -> false)) "a paste of no bit changed the base or made the state unreachable")
      ~fc:None ~fc_sound:(fun _ -> None) ~cmp:(fun _ _ -> Equal);
    (* the end of a write: the state the whole write returns, from whether a base took it *)
    (match st with
     | M.MMap l0 -> (
       match (try Some (M.api_m_add_indeterminate_binding env le exact st loc vi) with _ -> None) with
       | Some w when w <> M.MTop ->
         set_ctx (fun () -> Printf.sprintf "st=%s loc=%s exact=%b" (pp_model st) (pp_loc loc) exact);
         let l = match w with M.MMap l -> l | _ -> l0 in
         wcase "api_lm_finalize_binding" ~attr:multibase_attr
           ~mc:(fun () -> of_lm (M.api_lm_finalize_binding (w <> M.MBottom) l))
           ~fc:(Some (fun () -> FM.add_indeterminate_binding ~exact (fst ()) (floc ()) (to_fc_vou vi)))
           ~sound:(write_ok ~indet:true vi)
           ~exact:(fun r -> ok_if (r = w) "not the state the write returns")
       | _ -> ())
     | _ -> ());
    (* both arms of the end of a write, on their own *)
    List.iter
      (fun had ->
        run_case "api_lm_finalize_binding"
          ~mc:(fun () -> M.api_lm_finalize_binding had i)
          ~mc_wf:(fun _ -> true)
          ~pm:(function M.LMBottom -> "Bottom" | M.LMTop -> "Top" | M.LMMap n -> string_of_int n)
          ~mc_sound:(fun r -> ok_if (r = (if had then M.LMMap i else M.LMBottom)) "not Bottom exactly when no base took the write")
          ~fc:None ~fc_sound:(fun _ -> None) ~cmp:(fun _ _ -> Equal))
      [ true; false ];
    (* ---- decisions on one base, under each kind of default content ---- *)
    let fba = ctx.fcb ab in
    let fz = fsize ctx ab and mz = msize ctx ab in
    let fom mem = to_fc_om ?size:fz (om_of_bits mem) in
    let m1 = cs1.mem.(ab) and m2 = cs2.mem.(ab) and m3 = cs3.mem.(ab) in
    let dmem = Array.make asz CB_uninit in
    let fo1 = fom m1 and fo2 = fom m2 and fo3 = fom m3 in
    let fdef = to_fc_om ?size:fz (om_iso asz vou_uninit_r) in
    let ftop = to_fc_om ?size:fz (om_iso asz vou_top_r) in
    let fbot = to_fc_om ?size:fz (om_iso asz vou_bottom_r) in
    let f12 = Om.join fo1 fo2 and f13 = Om.join fo1 fo3 and fd1 = Om.join fo1 fdef in
    let tv = to_fc_vou vou_top_r and cv = to_fc_vou vou_uninit_r in
    (* kinds: 0 an absent base is Bottom and the default offsetmap is the one of the base, as the fork passes it for
       Cvalue; 1 it is Top; 2 it holds the constant; 3 it holds its default offsetmap; 4 it is Bottom and the default
       offsetmap holds nothing, which is the hypothesis of the soundness lemmas of LmapParam.v *)
    let dcs = [| M.DCBottom; M.DCTop tv; M.DCConstant cv; M.DCOther; M.DCBottom |] in
    let bot k = k = 0 || k = 4 in
    (* operands, and concrete contents each of them holds *)
    let opts = [| None; Some fo1; Some fo2; Some fdef; Some f12; Some f13; Some fd1; Some ftop |] in
    (* the default offsetmap of the base under each kind: the one an absent base reads as *)
    let def k = match k with 1 -> ftop | 4 -> fbot | _ -> fdef in
    let wits k j =
      match j with
      | 0 -> if bot k then [] else if k = 1 then [ bits ] else [ dmem ]
      | 1 -> [ m1 ]
      | 2 -> [ m2 ]
      | 3 -> [ dmem ]
      | 4 -> [ m1; m2 ]
      | 5 -> [ m1; m3 ]
      | 6 -> [ m1; dmem ]
      | _ -> [ bits; m1 ]
    in
    let in_om fo mem = gamma_om_ref le (of_fc_om ?size:mz fo) mem in
    (* the content of an operand, and of a result (an absent result is read as the default offsetmap) *)
    let in_opnd k o mem = match o with Some fo -> in_om fo mem | None -> k = 1 || ((not (bot k)) && in_om fdef mem) in
    let in_res k o mem = match o with Some fo -> in_om fo mem | None -> k = 1 || (k <> 4 && in_om fdef mem) in
    let pp_ofo = function None -> "None" | Some fo -> pp_om (of_fc_om ?size:mz fo) in
    let single o = match o with Some fo -> FM.add_base fba fo FM.empty_map | None -> FM.empty_map in
    let binding s = match FM.find_base fba s with `Value om -> Some om | `Bottom | `Top -> None | exception Not_found -> None in
    let same_binding x y = match x, y with None, None -> true | Some p, Some q -> Om.equal p q | _ -> false in
    let combine_case name step om_op pairs stock =
      Array.iteri
        (fun k dc ->
          let j1, j2 = pairs () in
          let o1 = opts.(j1) and o2 = opts.(j2) in
          set_ctx (fun () -> Printf.sprintf "default=%d base=%d o1=%s o2=%s" k ab (pp_ofo o1) (pp_ofo o2));
          let sound r = first_some (fun mem -> if in_res k r mem then None else Some "the content of an operand is lost") (wits k j1 @ wits k j2) in
          let canon r =
            match r, k with
            | Some fo, 1 -> ok_if (not (Om.is_same_value fo tv)) "a binding to Top is kept"
            | Some fo, 2 -> ok_if (not (Om.is_same_value fo cv)) "a binding to the constant is kept"
            | Some fo, 3 -> ok_if (not (Om.equal fo fdef)) "a binding to the default is kept"
            | None, (0 | 4) -> ok_if (j1 = 0 && j2 = 0) "a binding is dropped although an absent base is Bottom"
            | _ -> None
          in
          run_case name ~pf:pp_ofo
            ~mc:(fun () -> step dc om_op Om.is_same_value Om.equal (def k) o1 o2)
            ~mc_wf:(fun _ -> true) ~pm:pp_ofo
            ~mc_sound:(fun r -> match sound r with Some d -> Some d | None -> canon r)
            ~fc:(match stock with Some f when k = 0 -> Some (fun () -> binding (f (single o1) (single o2))) | _ -> None)
            ~fc_sound:sound
            ~cmp:(fun x y -> if same_binding x y then Equal else Incomp))
        dcs
    in
    combine_case "api_lm_decide_join_base" M.api_lm_decide_join_base Om.join (fun () -> (rng_int 8, rng_int 8)) (Some FM.join);
    (* Offsetmap.widen requires its first argument included in the second *)
    let widen_pairs = [| (1, 4); (1, 5); (1, 6); (3, 6); (1, 1); (4, 4); (3, 3); (0, 0); (0, 3); (0, 6); (3, 0); (1, 7); (7, 7) |] in
    combine_case "api_lm_decide_widen_base" M.api_lm_decide_widen_base
      (fun x y -> Om.widen x y)
      (fun () -> pick widen_pairs)
      (if ab = 7 then None else Some (fun x y -> FM.widen x y));
    Array.iteri
      (fun k dc ->
        let j1 = rng_int 8 and j2 = rng_int 8 in
        let o1 = opts.(j1) and o2 = opts.(j2) in
        set_ctx (fun () -> Printf.sprintf "default=%d base=%d o1=%s o2=%s" k ab (pp_ofo o1) (pp_ofo o2));
        let sound r =
          if r then first_some (fun mem -> if in_res k o2 mem then None else Some "included, but a content of the first is not in the second") (wits k j1)
          else None
        in
        let must =
          j1 = j2 || (j1 = 1 && (j2 = 4 || j2 = 5 || j2 = 6)) || (j1 = 2 && j2 = 4) || (j1 = 3 && j2 = 6) || j2 = 7 || (k = 1 && j2 = 0) || (bot k && j1 = 0)
        in
        run_case "api_lm_decide_is_included_base"
          ~mc:(fun () -> M.api_lm_decide_is_included_base dc Om.is_included (def k) o1 o2)
          ~mc_wf:(fun _ -> true) ~pm:string_of_bool
          ~mc_sound:(fun r -> match sound r with Some d -> Some d | None -> ok_if (r || not must) "an inclusion that holds is refused")
          ~fc:(if k = 0 then Some (fun () -> FM.is_included (single o1) (single o2)) else None)
          ~fc_sound:sound ~cmp:cmp_must)
      dcs;
    let om_narrow x y = match Om.narrow x y with `Bottom -> None | `Value r -> Some r in
    let narrow_pairs = [| (5, 4); (4, 4); (4, 5); (0, 6); (6, 0); (0, 0); (1, 4); (3, 6) |] in
    let pp_dec = function M.LMNBottom -> "Bottom" | M.LMNNone -> "None" | M.LMNSome fo -> pp_ofo (Some fo) in
    Array.iteri
      (fun k dc ->
        let j1, j2 = if rng_int 3 = 0 then (rng_int 8, rng_int 8) else pick narrow_pairs in
        let o1 = opts.(j1) and o2 = opts.(j2) in
        set_ctx (fun () -> Printf.sprintf "default=%d base=%d o1=%s o2=%s" k ab (pp_ofo o1) (pp_ofo o2));
        (* the contents known to be in both operands *)
        let common = List.filter (in_opnd k o2) (wits k j1) @ List.filter (in_opnd k o1) (wits k j2) in
        let in_dec d mem = match d with M.LMNBottom -> false | M.LMNNone -> in_res k None mem | M.LMNSome fo -> in_om fo mem in
        let sound d = first_some (fun mem -> if in_dec d mem then None else Some "a content of both operands is lost") common in
        run_case "api_lm_decide_narrow_base" ~pf:pp_dec
          ~mc:(fun () -> M.api_lm_decide_narrow_base dc om_narrow Om.equal (def k) o1 o2)
          ~mc_wf:(fun _ -> true) ~pm:pp_dec
          ~mc_sound:(fun d ->
              match sound d with
              | Some x -> Some x
              | None ->
                if bot k && (j1 = 0 || j2 = 0) then ok_if (d = M.LMNNone) "a base absent on one side is bound although an absent base is Bottom"
                else None)
          ~fc:(if k = 0 then
                 Some (fun () ->
                     let r = FM.narrow (single o1) (single o2) in
                     if not (FM.is_reachable r) then M.LMNBottom else match binding r with Some om -> M.LMNSome om | None -> M.LMNNone)
               else None)
          ~fc_sound:sound
          ~cmp:(fun x y ->
              match x, y with
              | M.LMNBottom, M.LMNBottom | M.LMNNone, M.LMNNone -> Equal
              | M.LMNSome p, M.LMNSome q when Om.equal p q -> Equal
              | _ -> Incomp))
      dcs;
    Array.iteri
      (fun k dc ->
        let j = 1 + rng_int 7 in
        let fo = Option.get opts.(j) in
        set_ctx (fun () -> Printf.sprintf "default=%d base=%d om=%s" k ab (pp_ofo (Some fo)));
        let must_remove = (k = 1 && j = 7 && Om.is_same_value ftop tv) || (k = 2 && j = 3 && Om.is_same_value fdef cv) || (k = 3 && j = 3) in
        run_case "api_lm_add_base_step"
          ~pf:pp_ofo
          ~mc:(fun () -> M.api_lm_add_base_step dc Om.is_same_value Om.equal (def k) fo)
          ~mc_wf:(function M.LMKeep -> false | _ -> true)
          ~pm:(function M.LMKeep -> "Keep" | M.LMRemove -> "Remove" | M.LMSet o -> pp_ofo (Some o))
          ~mc_sound:(function
              | M.LMSet o -> if not (Om.equal o fo) then Some "another offsetmap is bound" else ok_if (not must_remove) "the default content is bound"
              | M.LMRemove ->
                if bot k then Some "a binding is dropped although an absent base is Bottom"
                else first_some (fun mem -> if in_res k None mem then None else Some "a content that is not the default is dropped") (wits k j)
              | M.LMKeep -> Some "no decision")
          ~fc:(if k = 0 then Some (fun () -> binding (FM.add_base fba fo FM.empty_map)) else None)
          ~fc_sound:(fun _ -> None)
          ~cmp:(fun x y -> match x, y with M.LMSet o, Some o' when Om.equal o o' -> Equal | M.LMRemove, None -> Equal | _ -> Incomp))
      dcs
  done

(* ------------------------------------------------------------------------ *)
(* Known Frama-C 34.0~beta defects, re-checked live                         *)
(* ------------------------------------------------------------------------ *)

type bug = {
  bug_id : string;
  op : string;
  category : string;
  location : string;
  description : string;
  framac_out : string;
  framac_sound : bool;
  model_core_out : string;
  model_core_sound : bool;
  shows_defect : bool; (* the live Frama-C behaviour exhibits the defect *)
  probe_error : bool; (* the reproducer itself raised (fails the report) *)
}

let mk_bug ~id ~op ~cat ~loc ~desc ~fo ~fs ~mo ~ms ~shows =
  { bug_id = id; op; category = cat; location = loc; description = desc; framac_out = fo; framac_sound = fs;
    model_core_out = mo; model_core_sound = ms; shows_defect = shows; probe_error = false }

(* Defects already reproduced before this probe (BRIEF_DIFF): if one of them
   stops showing, the report fails instead of moving it to the rejected list. *)
let expected_bug_ids =
  [ "bug_memory_zone_of_bases_extra_bit"; "bug_lmap_add_binding_exact_multibase"; "bug_locations_overlaps_partial_prefix";
    "bug_lmap_bitwise_bottom_top_zone"; "bug_lmap_paste_all_invalid_unchanged"; "design_cvalue_missing_var_is_bottom" ]

(* Any exception escaping a reproducer (from Frama-C or from the extracted
   Model_core) is a probe error: kept in known_bugs and fails the report. *)
let crash_bug ~id ~op ~cat ~loc ~desc f =
  try f ()
  with e ->
    { (mk_bug ~id ~op ~cat ~loc ~desc ~fo:("probe exception: " ^ clean_exn e) ~fs:false ~mo:"n/a" ~ms:false ~shows:false)
      with probe_error = true }

let known_bugs ctx : bug list =
  let env = ctx.env in
  let le = true in
  let fcb = ctx.fcb in
  let bits_loc b o n = Loc.make (Bits.inject (fcb b) (Ival.inject_singleton (z o))) (`Value (z n)) in
  let one = vou_single_r Z.one and five = vou_single_r (z 5) in
  let st_b2_b3 =
    (* g32 (id 2) and l32 (id 5) both hold 1 in their first byte, 0 elsewhere *)
    M.MMap [ (z 2, canon_slices [ { M.sl_lo = Z.zero; sl_hi = z 7; sl_rem = Z.zero; sl_modu = z 8; sl_val = one }; iso_slice 8 31 vou_zero_r ]);
             (z 5, canon_slices [ { M.sl_lo = Z.zero; sl_hi = z 7; sl_rem = Z.zero; sl_modu = z 8; sl_val = one }; iso_slice 8 31 vou_zero_r ]) ]
  in
  let two_base_loc = { M.loc_addr = M.ABMap [ (z 2, ival_single Z.zero); (z 5, ival_single Z.zero) ]; loc_size = M.SValue (z 8) } in
  let read_m st b = M.api_m_find_indeterminate env le true st (loc1 b 0 8) in
  let read_f st b = of_fc_vou (FM.find_indeterminate ~conflate_bottom:true st (bits_loc b 0 8)) in
  [
    crash_bug ~id:"bug_memory_zone_of_bases_extra_bit" ~op:"api_z_of_bases" ~cat:"precision_defect" ~loc:"src/kernel/services/abstract_interp/memory_zone.ml:72"
      ~desc:"Memory_zone.of_bases binds Int_Intervals.inject_bounds 0 size (inclusive): one bit past the end of every base"
      (fun () ->
        let fz = MZ.of_bases (Base.Hptset.singleton (fcb 2)) in
        let mz = M.api_z_of_bases env [ z 2 ] in
        let f32 = gamma_zone_ref (of_fc_zone ctx fz) 2 (z 32) and m32 = gamma_zone_ref mz 2 (z 32) in
        mk_bug ~id:"bug_memory_zone_of_bases_extra_bit" ~op:"api_z_of_bases" ~cat:"precision_defect"
          ~loc:"src/kernel/services/abstract_interp/memory_zone.ml:72"
          ~desc:"Memory_zone.of_bases binds Int_Intervals.inject_bounds 0 size (inclusive): one bit past the end of every base. Witness: Memory_zone.of_bases {g32} (g32 = global char[4], 32 bits): expected bits [0..31]"
          ~fo:(pp_zone (of_fc_zone ctx fz)) ~fs:true ~mo:(pp_zone mz)
          ~ms:(List.for_all (fun p -> gamma_zone_ref mz 2 (z p)) (List.init 32 (fun p -> p)) && not m32) ~shows:f32);
    crash_bug ~id:"bug_lmap_add_binding_exact_multibase" ~op:"api_m_add_binding" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/lmap.ml:131-166 (add_binding passes ~exact to every base, Offsetmap.update at :146); contract lmap_sig.ml:107-115"
      ~desc:"" (fun () ->
        let f_after = FM.add_binding ~exact:true (to_fc_model ctx st_b2_b3) (to_fc_loc ctx two_base_loc) (Vc.inject_int (z 5)) in
        let m_after = M.api_m_add_binding env le true st_b2_b3 two_base_loc five in
        let f5 = read_f f_after 5 and m5 = read_m m_after 5 in
        (* concrete: the write went to g32; l32 still holds 1 *)
        let fs = gamma_v_ref le 8 f5 (cword_of_z le 8 Z.one) and ms = gamma_v_ref le 8 m5 (cword_of_z le 8 Z.one) in
        (* same root cause on one base with two offsets: g32 + {0, 8}, byte 1 of
           g32 holds 0 and is concretely kept when the write hits byte 0 *)
        let off_loc = { M.loc_addr = M.ABMap [ (z 2, M.IRange (Some Z.zero, Some (z 8), Z.zero, z 8)) ]; loc_size = M.SValue (z 8) } in
        let f_off = FM.add_binding ~exact:true (to_fc_model ctx st_b2_b3) (to_fc_loc ctx off_loc) (Vc.inject_int (z 5)) in
        let m_off = M.api_m_add_binding env le true st_b2_b3 off_loc five in
        let rd8 f st = if f then of_fc_vou (FM.find_indeterminate ~conflate_bottom:true (to_fc_model ctx st) (bits_loc 2 8 8)) else M.api_m_find_indeterminate env le true st (loc1 2 8 8) in
        let fo1 = of_fc_vou (FM.find_indeterminate ~conflate_bottom:true f_off (bits_loc 2 8 8)) in
        let mo1 = rd8 false m_off in
        ignore rd8;
        let fs2 = gamma_v_ref le 8 fo1 (cword_of_z le 8 Z.zero) and ms2 = gamma_v_ref le 8 mo1 (cword_of_z le 8 Z.zero) in
        mk_bug ~id:"bug_lmap_add_binding_exact_multibase" ~op:"api_m_add_binding" ~cat:"soundness"
          ~loc:"src/kernel/services/abstract_interp/lmap.ml:131-166 (add_binding passes ~exact to every base, Offsetmap.update at :146); contract lmap_sig.ml:107-115"
          ~desc:"Cvalue.Model.add_binding ~exact:true keeps the strong update for an imprecise location (lmap.ml add_binding never intersects exact with Locations.cardinal_zero_or_one, unlike paste_offsetmap): on {g32+0, l32+0} the untouched base reads {5} although it concretely still holds 1; on g32+{0,8} byte 1 reads {5} although it concretely still holds 0 when the write hits byte 0 (lmap_sig.ml: strong update only for a precise location). Witness: state {g32 = bytes 1,0,0,0; l32 = bytes 1,0,0,0}; add_binding ~exact:true value 5 at {g32+0, l32+0} size 8 bits, then read l32 bits 0..7; and add_binding ~exact:true value 5 at g32 + {0, 8} size 8, then read g32 bits 8..15"
          ~fo:(Printf.sprintf "two-base: read l32 = %s ; two-offset: read g32[1] = %s" (pp_vou f5) (pp_vou fo1)) ~fs:(fs && fs2)
          ~mo:(Printf.sprintf "two-base: read l32 = %s ; two-offset: read g32[1] = %s" (pp_vou m5) (pp_vou mo1)) ~ms:(ms && ms2)
          ~shows:(not (fs && fs2)));
    crash_bug ~id:"bug_locations_overlaps_partial_prefix" ~op:"api_loc_overlaps" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/addresses.ml:292 (partial: minimal distance 1, sizes ignored) via locations.ml:275" ~desc:""
      (fun () ->
        let l8 = loc1 2 0 8 and l16 = loc1 2 0 16 in
        let f = Loc.overlaps ~partial:true (to_fc_loc ctx l8) (to_fc_loc ctx l16) in
        let m = M.api_loc_overlaps true l8 l16 in
        mk_bug ~id:"bug_locations_overlaps_partial_prefix" ~op:"api_loc_overlaps" ~cat:"soundness"
          ~loc:"src/kernel/services/abstract_interp/addresses.ml:292 (partial: minimal distance 1, sizes ignored) via locations.ml:275"
          ~desc:"Locations.overlaps ~partial:true returns false for bits 0..7 vs bits 0..15 of the same base, which overlap without being equal (locations.mli: partial must return true when the locations may overlap without being equal). Witness: Locations.overlaps ~partial:true (g32, bit offset 0, size 8) (g32, bit offset 0, size 16)"
          ~fo:(Printf.sprintf "overlaps ~partial:true (g32,0,8) (g32,0,16) = %b" f) ~fs:f
          ~mo:(Printf.sprintf "loc_overlaps true = %b" m) ~ms:m ~shows:(not f));
    crash_bug ~id:"bug_lmap_bitwise_bottom_top_zone" ~op:"api_lmb_find" ~cat:"precision_defect" ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:289 (find) and :265 (add_binding)" ~desc:""
      (fun () ->
        let ops = M.api_bool_lat_ops true in
        let ff = LBB.find LBB.bottom MZ.top in
        let fa = LBB.add_binding ~exact:false LBB.bottom MZ.top true in
        let mf = M.api_lmb_find ops env M.LMBBottom (M.ZTop (M.BSTop, Z.zero)) in
        let ma = M.api_lmb_add_binding ops env false M.LMBBottom (M.ZTop (M.BSTop, Z.zero)) true in
        let fo = Printf.sprintf "find Bottom Top = %s ; add_binding Bottom Top = %s"
            (match ff with `Bottom -> "Bottom" | `Value v -> string_of_bool v) (if LBB.is_bottom fa then "Bottom" else if LBB.equal fa LBB.top then "Top" else "Map") in
        mk_bug ~id:"bug_lmap_bitwise_bottom_top_zone" ~op:"api_lmb_find" ~cat:"precision_defect"
          ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:289 (find) and :265 (add_binding)"
          ~desc:"Lmap_bitwise.find on the Bottom state with a Top zone returns V.top instead of Bottom, and add_binding on Bottom with a Top zone returns Top: an unreachable state becomes reachable. Witness: Make_bitwise(bool, default false, default_is_bottom true): find bottom Memory_zone.top; add_binding ~exact:false bottom Memory_zone.top true"
          ~fo ~fs:true ~mo:(Printf.sprintf "find = %s ; add_binding = %s" (pp_obool mf) (pp_lmb ma))
          ~ms:(mf = None && ma = M.LMBBottom) ~shows:(ff <> `Bottom || not (LBB.is_bottom fa)));
    crash_bug ~id:"bug_lmap_paste_all_invalid_unchanged" ~op:"api_m_paste_offsetmap" ~cat:"precision_defect" ~loc:"src/kernel/services/abstract_interp/lmap.ml:468-494 (paste_offsetmap: had_non_bottom := true at :484 before the paste result is checked)" ~desc:""
      (fun () ->
        let st = exact_state ctx (gen_cstate ctx) in
        let from = om_of_bits (cword_of_z le 8 (z 5)) in
        let dst = M.ABMap [ (z 2, ival_single (z 800)) ] in
        let fst = to_fc_model ctx st in
        let fp = FM.paste_offsetmap ~from:(to_fc_om from) ~dst_addr:(to_fc_bits ctx dst) ~size:(z 8) ~exact:true fst in
        let fa = FM.add_binding ~exact:true fst (Loc.make (to_fc_bits ctx dst) (`Value (z 8))) (Vc.inject_int (z 5)) in
        let mp = M.api_m_paste_offsetmap env le true st from dst (z 8) in
        mk_bug ~id:"bug_lmap_paste_all_invalid_unchanged" ~op:"api_m_paste_offsetmap" ~cat:"precision_defect"
          ~loc:"src/kernel/services/abstract_interp/lmap.ml:468-494 (paste_offsetmap: had_non_bottom := true at :484 before the paste result is checked)"
          ~desc:"Lmap.paste_offsetmap sets had_non_bottom before checking the paste result, so pasting only at invalid offsets (g32 + 800 bits) returns the state unchanged, while add_binding on the same location returns Bottom. Witness: a reachable state binding every valid base of the universe; paste_offsetmap ~from:(8-bit offsetmap holding 5) ~dst_addr:{g32 + 800 bits} ~size:8 ~exact:true, versus add_binding ~exact:true value 5 at the same location"
          ~fo:(Printf.sprintf "paste reachable=%b equal_input=%b ; add_binding reachable=%b" (FM.is_reachable fp) (FM.equal fp fst) (FM.is_reachable fa))
          ~fs:true ~mo:(Printf.sprintf "paste = %s" (if mp = M.MBottom then "Bottom" else pp_model mp)) ~ms:(mp = M.MBottom)
          ~shows:(FM.is_reachable fp && not (FM.is_reachable fa)));
    crash_bug ~id:"design_cvalue_missing_var_is_bottom" ~op:"api_m_join" ~cat:"design_assumption" ~loc:"src/kernel/services/abstract_interp/cvalue.ml:987 (Default_offsetmap.default_contents = Lmap.Bottom)" ~desc:""
      (fun () ->
        let st0 = M.MMap [ (z 2, canon_slices [ { M.sl_lo = Z.zero; sl_hi = z 7; sl_rem = Z.zero; sl_modu = z 8; sl_val = one }; iso_slice 8 31 vou_zero_r ]) ] in
        let fj = FM.join (to_fc_model ctx st0) FM.empty_map in
        let mj = M.api_m_join env st0 (M.MMap []) in
        let fr = read_f fj 2 and mr = read_m mj 2 in
        let fincl = FM.is_included FM.empty_map (to_fc_model ctx st0) in
        mk_bug ~id:"design_cvalue_missing_var_is_bottom" ~op:"api_m_join" ~cat:"design_assumption"
          ~loc:"src/kernel/services/abstract_interp/cvalue.ml:987 (Default_offsetmap.default_contents = Lmap.Bottom)"
          ~desc:"Cvalue.Model treats a missing Var base as Bottom in join/is_included although find_or_default reads it as UNINITIALIZED; joining {g32=1} with the empty map reads g32 as initialized {1}, and empty_map is_included {g32=1}. Documented design choice (cvalue.ml comment), not a bug under Eva's usage"
          ~fo:(Printf.sprintf "read g32 after join = %s ; is_included empty st0 = %b" (pp_vou fr) fincl)
          ~fs:((not fr.M.vou_flags.M.v_init) && not fincl) ~mo:("read g32 after join = " ^ pp_vou mr)
          ~ms:(not mr.M.vou_flags.M.v_init) ~shows:(fr.M.vou_flags.M.v_init || fincl));
    (* candidates from the provers' audits *)
    crash_bug ~id:"bug_lmap_merge_into_top" ~op:"api_m_merge" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/lmap.ml:703-705" ~desc:""
      (fun () ->
        let fm = FM.merge ~into:FM.top FM.empty_map in
        let mm = M.api_m_merge M.MTop (M.MMap []) in
        let ftop = FM.is_top fm in
        mk_bug ~id:"bug_lmap_merge_into_top" ~op:"api_m_merge" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/lmap.ml:703-705"
          ~desc:"Lmap.merge ~into:Top t returns t: merging an empty map into Top yields the empty map (every Var base uninitialized), dropping every state Top described (lmap_sig.ml: merge adds the bindings of t into into). Witness: Cvalue.Model.merge ~into:Cvalue.Model.top Cvalue.Model.empty_map"
          ~fo:(Printf.sprintf "merge ~into:Top empty_map is_top=%b is_empty_map=%b" ftop (FM.is_empty_map fm)) ~fs:ftop
          ~mo:("merge ~into:MTop (MMap []) = " ^ pp_model mm) ~ms:(mm = M.MTop) ~shows:(not ftop));
    crash_bug ~id:"bug_lmap_paste_size0_garbled_dst" ~op:"api_m_paste_offsetmap" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/lmap.ml:496-506 (paste_offsetmap, Top destination)" ~desc:""
      (fun () ->
        let st = exact_state ctx (gen_cstate ctx) in
        let dst = M.ABTop (M.BSFin [ z 2; z 3 ], Z.zero) in
        let fp = FM.paste_offsetmap ~from:Om.empty ~dst_addr:(to_fc_bits ctx dst) ~size:Z.zero ~exact:true (to_fc_model ctx st) in
        let mp = M.api_m_paste_offsetmap env le true st [] dst Z.zero in
        let freach = FM.is_reachable fp in
        mk_bug ~id:"bug_lmap_paste_size0_garbled_dst" ~op:"api_m_paste_offsetmap" ~cat:"soundness"
          ~loc:"src/kernel/services/abstract_interp/lmap.ml:496-506 (paste_offsetmap, Top destination: find_imprecise on validity_from_size 0)"
          ~desc:"Pasting a 0-bit offsetmap (memcpy of 0 bytes, a no-op in C) through a garbled destination Top({g32,g64}) makes the whole state Bottom: find_imprecise on the 0-size validity returns Bottom and the result is reported as unreachable. Witness: a reachable state binding every valid base; paste_offsetmap ~from:V_Offsetmap.empty ~dst_addr:(Addresses.Bits.inject_top_origin Origin.unknown {g32, g64}) ~size:0 ~exact:true"
          ~fo:(Printf.sprintf "reachable after paste = %b" freach) ~fs:freach
          ~mo:("unchanged = " ^ string_of_bool (mp = st)) ~ms:(mp = st) ~shows:(not freach));
    crash_bug ~id:"precond_lmap_widen_not_included" ~op:"api_m_widen" ~cat:"precondition" ~loc:"src/kernel/services/abstract_interp/lmap.ml:729" ~desc:""
      (fun () ->
        let st = exact_state ctx (gen_cstate ctx) in
        let r = try Ok (FM.widen (to_fc_model ctx st) FM.bottom) with e -> Error (clean_exn e) in
        let mw = M.api_m_widen env st M.MBottom in
        mk_bug ~id:"precond_lmap_widen_not_included" ~op:"api_m_widen" ~cat:"precondition" ~loc:"src/kernel/services/abstract_interp/lmap.ml:729"
          ~desc:"Lmap.widen asserts false when its first argument is not included in the second (Map vs Bottom): documented precondition m1 <= m2; the model's widen is total"
          ~fo:(match r with Ok _ -> "returned" | Error e -> "exception " ^ e) ~fs:(Result.is_ok r)
          ~mo:("widen st Bottom = " ^ if mw = st then "st" else pp_model mw) ~ms:(mw = st) ~shows:(Result.is_error r));
    crash_bug ~id:"precond_cvalue_reduce_imprecise_loc" ~op:"api_m_reduce_indeterminate_binding" ~cat:"precondition" ~loc:"src/kernel/services/abstract_interp/cvalue.ml:1024 and :1029" ~desc:""
      (fun () ->
        let st = exact_state ctx (gen_cstate ctx) in
        let rl = { M.loc_addr = M.ABMap [ (z 3, M.IRange (Some Z.zero, Some (z 8), Z.zero, z 8)) ]; loc_size = M.SValue (z 8) } in
        let r = try Ok (FM.reduce_indeterminate_binding (to_fc_model ctx st) (to_fc_loc ctx rl) (to_fc_vou vou_zero_r)) with e -> Error (clean_exn e) in
        let mr = M.api_m_reduce_indeterminate_binding env le st rl vou_zero_r in
        mk_bug ~id:"precond_cvalue_reduce_imprecise_loc" ~op:"api_m_reduce_indeterminate_binding" ~cat:"precondition"
          ~loc:"src/kernel/services/abstract_interp/cvalue.ml:1024 and :1029"
          ~desc:"Cvalue.Model.reduce_{indeterminate,previous}_binding assert Locations.cardinal_zero_or_one (documented: the location must be exact); the model returns the state unchanged"
          ~fo:(match r with Ok _ -> "returned" | Error e -> "exception " ^ e) ~fs:(Result.is_ok r)
          ~mo:("unchanged = " ^ string_of_bool (mr = st)) ~ms:(mr = st) ~shows:(Result.is_error r));
    crash_bug ~id:"design_lmap_narrow_allocated_bottom" ~op:"api_m_narrow" ~cat:"design_assumption" ~loc:"src/kernel/services/abstract_interp/lmap.ml:692-699 (narrow) and cvalue.ml:944-947 (NarrowReturnsBottom)" ~desc:""
      (fun () ->
        let om v = om_of_bits (cword_of_z le 64 (z v)) in
        let s1 = M.MMap [ (z 6, om 1) ] and s2 = M.MMap [ (z 6, om 2) ] in
        let fnw = FM.narrow (to_fc_model ctx s1) (to_fc_model ctx s2) in
        let mnw = M.api_m_narrow env le s1 s2 in
        mk_bug ~id:"design_lmap_narrow_allocated_bottom" ~op:"api_m_narrow" ~cat:"design_assumption"
          ~loc:"src/kernel/services/abstract_interp/lmap.ml:692-699 (narrow) and cvalue.ml:944-947 (NarrowReturnsBottom)"
          ~desc:"Narrowing two states whose allocated base heap_strong64 holds {1} vs {2} returns Bottom: an allocated base may be dead (unallocated), so the states still share concrete states; Eva relies on this to cut paths"
          ~fo:(Printf.sprintf "narrow reachable=%b" (FM.is_reachable fnw)) ~fs:(FM.is_reachable fnw)
          ~mo:("narrow = " ^ pp_model mnw) ~ms:(mnw <> M.MBottom) ~shows:(not (FM.is_reachable fnw)));
    crash_bug ~id:"bug_lmap_bitwise_is_included_fast_path" ~op:"api_lmb_is_included" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:323-331 (is_included_map, decide_fast:LBase.decide_fast_inclusion)" ~desc:""
      (fun () ->
        let ops = M.api_bool_lat_ops false in
        let m2 = M.LMBMap [ (z 2, [ ((Z.zero, z 31), false) ]) ] in
        let fm2 = SuiteT.to_fc ctx m2 in
        let fi = LBT.is_included LBT.empty fm2 in
        let mi = M.api_lmb_is_included ops env (M.LMBMap []) m2 in
        (* non-empty left map binding another base: same fast path *)
        let m1b = M.LMBMap [ (z 5, [ ((Z.zero, z 31), true) ]) ] in
        let fi2 = LBT.is_included (SuiteT.to_fc ctx m1b) fm2 in
        let mi2 = M.api_lmb_is_included ops env m1b m2 in
        mk_bug ~id:"bug_lmap_bitwise_is_included_fast_path" ~op:"api_lmb_is_included" ~cat:"soundness"
          ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:323-331 (is_included_map, decide_fast:LBase.decide_fast_inclusion)"
          ~desc:"With default_is_bottom = false (default = true) a missing base means all bits true, but the Hptmap fast path decide_fast_inclusion answers true whenever the left subtree is empty, so decide_snd (default <= right binding) is never called for bases bound only on the right: is_included empty {g32 = false} and is_included {l32 = true} {g32 = false} both return true. Witness: Make_bitwise(bool, default true, default_is_bottom false): is_included empty {g32 bits 0..31 = false}; is_included {l32 bits 0..31 = true} {g32 bits 0..31 = false}"
          ~fo:(Printf.sprintf "is_included empty m2 = %b ; is_included {l32} m2 = %b" fi fi2) ~fs:(not (fi || fi2))
          ~mo:(Printf.sprintf "lmb_is_included = %b ; %b" mi mi2) ~ms:(not (mi || mi2)) ~shows:(fi || fi2));
    crash_bug ~id:"precond_lmap_bitwise_invalid_base" ~op:"api_lmb_add_binding" ~cat:"crash" ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:101 (raise Invalid_base)" ~desc:""
      (fun () ->
        let ops = M.api_bool_lat_ops false in
        let zn = M.ZMap [ (Z.zero, M.IItvList [ (Z.zero, z 7) ]) ] in
        let steps = ref [] in
        let step name f = try steps := (name ^ " " ^ f ()) :: !steps; None with e -> let m = name ^ " -> exception " ^ clean_exn e in steps := m :: !steps; Some m in
        let errs =
          List.filter_map (fun x -> x)
            [ step "add_binding(NULL zone)" (fun () -> let r = LBT.add_binding ~exact:true LBT.empty (to_fc_zone ctx zn) false in
                                               Printf.sprintf "ok, join=%s, is_included=%b" (if LBT.is_empty (LBT.join r LBT.empty) then "empty" else "map")
                                                 (LBT.is_included r LBT.empty));
              (let rr = ref LBT.empty in
               let s1 = step "add_base(NULL)" (fun () -> rr := LBT.add_base Base.null (LBT.LOffset.create ~size:(z 8) false) LBT.empty; "ok") in
               let r = !rr in
               let s2 = step "join(m_null, empty)" (fun () -> if LBT.is_empty (LBT.join r LBT.empty) then "empty" else "map") in
               let s3 = step "is_included(empty, m_null)" (fun () -> string_of_bool (LBT.is_included LBT.empty r)) in
               let s4 = step "find(m_null, NULL zone)" (fun () -> match LBT.find r (to_fc_zone ctx zn) with `Bottom -> "Bottom" | `Value v -> string_of_bool v) in
               match List.filter_map (fun x -> x) [ s1; s2; s3; s4 ] with [] -> None | e :: _ -> Some e) ]
        in
        let res = match errs with [] -> Ok () | e :: _ -> Error e in
        let mr = M.api_lmb_add_binding ops env true (M.LMBMap []) zn false in
        let mj = M.api_lmb_join ops env mr (M.LMBMap []) in
        let mnull = M.api_lmb_add_base Z.zero [ ((Z.zero, z 7), false) ] (M.LMBMap []) in
        mk_bug ~id:"precond_lmap_bitwise_invalid_base" ~op:"api_lmb_add_base" ~cat:"precondition"
          ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:101 (raise Invalid_base)"
          ~desc:"Lmap_bitwise (default_is_bottom = false): add_binding on a zone over NULL (Invalid validity) is handled, but once NULL is bound explicitly with add_base, join / is_included raise Invalid_base. Binding an invalid base is outside the model's contract too (wf_lmb requires a valid size), so this is a precondition, not a crash on valid input"
          ~fo:(String.concat "; " (List.rev !steps))
          ~fs:(Result.is_ok res)
          ~mo:("add_binding(NULL zone) = " ^ pp_lmb mr ^ " ; join = " ^ pp_lmb mj ^ " ; add_base NULL wf=" ^ string_of_bool (SuiteT.wf_lmb_ref ctx mnull))
          ~ms:true ~shows:(Result.is_error res));
    crash_bug ~id:"cand_lmap_bitwise_exact_weak_base" ~op:"api_lmb_add_binding" ~cat:"soundness" ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:261-266 (add_binding)" ~desc:""
      (fun () ->
        let ops = M.api_bool_lat_ops true in
        let zn = M.ZMap [ (z 7, M.IItvList [ (Z.zero, z 7) ]) ] in
        let m0 = M.LMBMap [ (z 7, [ ((Z.zero, z 63), true) ]) ] in
        let fr = SuiteB.of_fc ctx (LBB.add_binding ~exact:true (SuiteB.to_fc ctx m0) (to_fc_zone ctx zn) false) in
        let mr = M.api_lmb_add_binding ops env true m0 zn false in
        mk_bug ~id:"cand_lmap_bitwise_exact_weak_base" ~op:"api_lmb_add_binding" ~cat:"soundness"
          ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:261-266 (add_binding)"
          ~desc:"Exact add_binding of a zone over the weak base heap_weak32_64: both perform a strong update of the zone bits (zone semantics: every bit of the zone is written), so this is not a defect"
          ~fo:(pp_lmb fr) ~fs:true ~mo:(pp_lmb mr) ~ms:true ~shows:(fr <> mr));
    crash_bug ~id:"design_lmap_bitwise_map_unbound" ~op:"api_lmb_map" ~cat:"design_assumption" ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:226 (map)" ~desc:""
      (fun () ->
        let ops = M.api_bool_lat_ops true in
        let zn = M.ZMap [ (z 2, M.IItvList [ (Z.zero, z 31) ]) ] in
        let fr = LBB.map (fun _ -> true) LBB.empty in
        let ffind = LBB.find fr (to_fc_zone ctx zn) in
        let mr = M.api_lmb_map (fun _ -> true) (M.LMBMap []) in
        let mfind = M.api_lmb_find ops env mr zn in
        mk_bug ~id:"design_lmap_bitwise_map_unbound" ~op:"api_lmb_map" ~cat:"design_assumption"
          ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:226 (map)"
          ~desc:"Lmap_bitwise.map g does not apply g to unbound bases (default contents): map (fun _ -> true) empty still reads false. Sound only when g default <= default (the model states this hypothesis in lmb_map_sound and behaves the same)"
          ~fo:("find after map = " ^ match ffind with `Bottom -> "Bottom" | `Value v -> string_of_bool v)
          ~fs:(ffind = `Value true) ~mo:("find after map = " ^ pp_obool mfind) ~ms:(mfind = Some true)
          ~shows:((match ffind with `Bottom -> None | `Value v -> Some v) <> mfind));
    crash_bug ~id:"bug_lmap_bitwise_add_binding_loc_exact_imprecise" ~op:"api_lmb_add_binding_loc" ~cat:"soundness"
      ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:269-277 (add_binding_loc passes ~exact unchanged)" ~desc:""
      (fun () ->
        let ops = M.api_bool_lat_ops true in
        let m0 = M.LMBMap [ (z 3, [ ((Z.zero, z 63), true) ]); (z 2, [ ((Z.zero, z 31), true) ]) ] in
        let l_range = { M.loc_addr = M.ABMap [ (z 3, M.IRange (Some Z.zero, Some (z 32), Z.zero, Z.one)) ]; loc_size = M.SValue (z 32) } in
        let l_two = { M.loc_addr = M.ABMap [ (z 2, ival_single Z.zero); (z 3, ival_single Z.zero) ]; loc_size = M.SValue (z 8) } in
        let fc_bit l b p = SuiteB.value_at ctx (SuiteB.of_fc ctx (LBB.add_binding_loc ~exact:true (SuiteB.to_fc ctx m0) (to_fc_loc ctx l) false)) b p in
        let mc_bit l b p = SuiteB.value_at ctx (M.api_lmb_add_binding_loc ops env true m0 l false) b p in
        (* concrete: offset 1..32 leaves bit 0 of g64 true; the two-base write
           hits only one base, the other keeps true *)
        (* non-overlapping imprecise case: offsets {0, 32}, 8 bits: one byte is
           written, so bit 0 or bit 32 keeps true *)
        let l_sparse = { M.loc_addr = M.ABMap [ (z 3, M.IRange (Some Z.zero, Some (z 32), Z.zero, z 32)) ]; loc_size = M.SValue (z 8) } in
        let f1 = fc_bit l_range 3 0 and f2 = fc_bit l_two 2 0 and f3 = fc_bit l_two 3 0 in
        let m1 = mc_bit l_range 3 0 and m2 = mc_bit l_two 2 0 and m3 = mc_bit l_two 3 0 in
        let f4 = fc_bit l_sparse 3 0 and f5 = fc_bit l_sparse 3 32 in
        let m4 = mc_bit l_sparse 3 0 and m5 = mc_bit l_sparse 3 32 in
        let ok x = x = Some true in
        let pp a b c d e =
          Printf.sprintf "range [0..32]/32: g64 bit0=%s ; two-base {g32+0,g64+0}/8: g32 bit0=%s g64 bit0=%s ; sparse {0,32}/8: g64 bit0=%s bit32=%s"
            (pp_obool a) (pp_obool b) (pp_obool c) (pp_obool d) (pp_obool e)
        in
        let fsound = ok f1 && ok f2 && ok f3 && (ok f4 || ok f5) in
        mk_bug ~id:"bug_lmap_bitwise_add_binding_loc_exact_imprecise" ~op:"api_lmb_add_binding_loc" ~cat:"soundness"
          ~loc:"src/kernel/services/abstract_interp/lmap_bitwise.ml:269-277 (add_binding_loc passes ~exact unchanged)"
          ~desc:"Lmap_bitwise.add_binding_loc ~exact:true writes strongly through imprecise locations: from a state where every bit of g64 and g32 is true, writing false through g64+[0..32] (32 bits), {g32+0, g64+0} (8 bits) or g64+{0,32} (8 bits) clears bits that a concrete execution leaves untouched. Witness: Make_bitwise(bool, default false, default_is_bottom true), state {g64 bits 0..63 = true; g32 bits 0..31 = true}; add_binding_loc ~exact:true value false at (a) g64 bit offsets [0..32] size 32, (b) {g32+0, g64+0} size 8, (c) g64 bit offsets {0, 32} size 8; then read g64 bit 0 (and bit 32 for c) and g32 bit 0"
          ~fo:(pp f1 f2 f3 f4 f5) ~fs:fsound ~mo:(pp m1 m2 m3 m4 m5)
          ~ms:(ok m1 && ok m2 && ok m3 && ok m4 && ok m5) ~shows:(not fsound));
    crash_bug ~id:"precond_lmap_replace_base_size_mismatch" ~op:"api_m_replace_base" ~cat:"precondition" ~loc:"src/kernel/services/abstract_interp/offsetmap.ml:936 (merge) via lmap.ml:645-650 (replace_base)" ~desc:""
      (fun () ->
        let cs = gen_cstate ctx in
        Array.iteri (fun i _ -> if (env (z i)).M.bi_kind <> M.BKAllocated then cs.live.(i) <- true) cs.live;
        let st = exact_state ctx cs in
        let run_fc f t = try Ok (FM.replace_base (Base.substitution_from_list [ (fcb f, fcb t) ]) (to_fc_model ctx st)) with e -> Error (clean_exn e) in
        let same = run_fc 2 5 and diff = run_fc 2 3 in
        let mdiff = M.api_m_replace_base env (z 2) (z 3) st in
        mk_bug ~id:"precond_lmap_replace_base_size_mismatch" ~op:"api_m_replace_base" ~cat:"precondition"
          ~loc:"src/kernel/services/abstract_interp/offsetmap.ml:936 (merge) via lmap.ml:645-650 (replace_base)"
          ~desc:"Cvalue.Model.replace_base with a substitution g32 -> g64 (offsetmaps of different sizes) joins the two offsetmaps and trips an assertion in Offsetmap.merge; the same-size substitution g32 -> l32 works. Undocumented precondition (lmap_sig.ml only says conflated offsetmaps are joined); the model returns Top"
          ~fo:(Printf.sprintf "g32->l32: %s ; g32->g64: %s" (match same with Ok _ -> "ok" | Error e -> "exception " ^ e)
                 (match diff with Ok _ -> "ok" | Error e -> "exception " ^ e))
          ~fs:(Result.is_ok diff) ~mo:("g32->g64 = " ^ pp_model mdiff) ~ms:(mdiff = M.MTop)
          ~shows:(Result.is_ok same && Result.is_error diff));
    crash_bug ~id:"bug_base_offset_for_validity_bitfield_false" ~op:"api_loc_valid_part" ~cat:"crash" ~loc:"src/kernel/services/abstract_interp/base.ml:358 (offset_for_validity ~bitfield:false) -> int_val.ml:77" ~desc:""
      (fun () ->
        let l = { M.loc_addr = M.ABMap [ (z 11, M.IRange (Some Z.zero, Some (z 8), Z.zero, Z.one)) ]; loc_size = M.SValue Z.one } in
        let r = try Ok (Loc.valid_part Loc.Read ~bitfield:false (to_fc_loc ctx l)) with e -> Error (clean_exn e) in
        let direct = try Ok (Base.valid_offset ~bitfield:false (Base.Read Z.one) (fcb 11)) with e -> Error (clean_exn e) in
        let r = match r, direct with Ok x, Error e -> ignore x; Error ("valid_part ok but Base.valid_offset: " ^ e) | Error e, Error _ -> Error (e ^ " (Base.valid_offset ~bitfield:false (Read 1) raises the same)") | x, _ -> x in
        let mr = M.api_loc_valid_part env M.AKRead false l in
        mk_bug ~id:"bug_base_offset_for_validity_bitfield_false" ~op:"api_loc_valid_part" ~cat:"crash"
          ~loc:"src/kernel/services/abstract_interp/base.ml:358 (offset_for_validity ~bitfield:false) -> int_val.ml:77"
          ~desc:"Locations.valid_part ~bitfield:false on a base of validity Known(1,6) with a 1-bit read: the byte-aligned valid offset set is empty, and reducing [1..6] to a multiple of 8 trips an assertion in Int_val. Witness: base dh_k16 = Base.register_memory_var with validity Known(1,6); Locations.valid_part Read ~bitfield:false on bit offsets [0..8] with size 1; and Base.valid_offset ~bitfield:false (Read 1) on the same base"
          ~fo:(match r with Ok fl -> "valid_part = " ^ pp_loc (of_fc_loc ctx fl) | Error e -> "exception " ^ e)
          ~fs:(Result.is_ok r) ~mo:("valid_part = " ^ pp_loc mr) ~ms:(wf_loc_ref mr) ~shows:(Result.is_error r));
    crash_bug ~id:"design_bits_to_bytes_under_unaligned" ~op:"api_ab_to_bytes_under" ~cat:"design_assumption" ~loc:"src/kernel/services/abstract_interp/addresses.ml:443-445 (Bits.to_bytes_under -> Ival.scale_div_under)" ~desc:""
      (fun () ->
        let a = M.ABMap [ (z 2, ival_single Z.one) ] in
        let fr = of_fc_bytes ctx (Bits.to_bytes_under (to_fc_bits ctx a)) in
        let mr = M.api_ab_to_bytes_under a in
        let has0 x = gamma_addr_ref x 2 Z.zero in
        mk_bug ~id:"design_bits_to_bytes_under_unaligned" ~op:"api_ab_to_bytes_under" ~cat:"design_assumption"
          ~loc:"src/kernel/services/abstract_interp/addresses.ml:443-445 (Bits.to_bytes_under -> Ival.scale_div_under)"
          ~desc:"Bits.to_bytes_under {bit 1} returns byte {0}: Frama-C under-approximates {o e_div 8} (ival.mli:236-241), which contains 0, so this meets its own contract; the model's contract is stronger (byte ob only if bit 8*ob is in the input, the byte address of an access starting at a byte boundary). Divergent contracts, not a Frama-C bug"
          ~fo:("to_bytes_under {1} = " ^ pp_addr fr) ~fs:true ~mo:("ab_to_bytes_under {1} = " ^ pp_addr mr)
          ~ms:(not (has0 mr)) ~shows:(has0 fr));
    crash_bug ~id:"bug_lmap_write_empty_base" ~op:"api_m_add_binding" ~cat:"precision_defect" ~loc:"src/kernel/services/abstract_interp/lmap.ml:131-166 (add_binding) on an Empty base" ~desc:""
      (fun () ->
        let st = exact_state ctx (gen_cstate ctx) in
        let l = loc1 9 0 8 in
        let r = try Ok (FM.add_binding ~exact:true (to_fc_model ctx st) (to_fc_loc ctx l) (Vc.inject_int (z 5))) with e -> Error (clean_exn e) in
        let mr = M.api_m_add_binding env le true st l (vou_single_r (z 5)) in
        mk_bug ~id:"bug_lmap_write_empty_base" ~op:"api_m_add_binding" ~cat:"precision_defect"
          ~loc:"src/kernel/services/abstract_interp/lmap.ml:131-166 (add_binding) on an Empty base"
          ~desc:"Writing 8 bits into a base of validity Empty (size 0) has no valid target: the result must be Bottom. Witness: base dh_empty = Base.register_memory_var with validity Empty; on a reachable state binding every valid base, add_binding ~exact:true value 5 at dh_empty bit offset 0, size 8"
          ~fo:(match r with Ok x -> Printf.sprintf "reachable=%b" (FM.is_reachable x) | Error e -> "exception " ^ e)
          ~fs:(Result.is_ok r) ~mo:("result = " ^ (if mr = M.MBottom then "Bottom" else pp_model mr)) ~ms:(mr = M.MBottom)
          ~shows:(match r with Ok x -> FM.is_reachable x | Error _ -> true));
  ]

(* ------------------------------------------------------------------------ *)
(* C99 multi-object oracle replay                                           *)
(* ------------------------------------------------------------------------ *)

type tag_stats = { mutable t_records : int; mutable t_checks : int; mutable t_mc_fail : int; mutable t_fc_fail : int }

type oracle = {
  mutable enabled : bool;
  mutable records : int;
  mutable checks : int;
  mutable mc_failures : int;
  mutable fc_failures : int;
  mutable o_elapsed : float;
  by_tag : (string, tag_stats) Hashtbl.t;
  mutable o_samples : sample list;
  mutable fc_p_same_offset : int; (* Frama-C P failures with equal base and offset *)
  mutable fc_p_other : int;
}

let run_c99_oracle () =
  let st = { enabled = false; records = 0; checks = 0; mc_failures = 0; fc_failures = 0; o_elapsed = 0.0;
             by_tag = Hashtbl.create 16; o_samples = []; fc_p_same_offset = 0; fc_p_other = 0 } in
  match c99_oracle_path with
  | None -> st
  | Some path ->
    let t0 = Unix.gettimeofday () in
    st.enabled <- true;
    let le = true in
    (* Frama-C base pools: (kind, size_bytes) -> bases, reused across scenarios *)
    let pool : (char * int, Base.t array ref) Hashtbl.t = Hashtbl.create 64 in
    let pool_get kind size slot =
      let arr = match Hashtbl.find_opt pool (kind, size) with Some a -> a | None -> let a = ref [||] in Hashtbl.add pool (kind, size) a; a in
      while Array.length !arr <= slot do
        let b =
          match kind with
          | 'H' -> mk_allocated "dh_or_h" size ~weak:false ~min_alloc:((8 * size) - 1) ~max_alloc:((8 * size) - 1)
          | _ -> mk_global (if kind = 'G' then "dh_or_g" else "dh_or_l") size
        in
        arr := Array.append !arr [| b |]
      done;
      !arr.(slot)
    in
    let tbl_bi : (int, M.base_info) Hashtbl.t = Hashtbl.create 32 in
    let tbl_fc : (int, Base.t) Hashtbl.t = Hashtbl.create 32 in
    let tbl_id : (int, int) Hashtbl.t = Hashtbl.create 32 in
    let used : (char * int, int) Hashtbl.t = Hashtbl.create 32 in
    let ctx =
      { env = (fun b -> match Hashtbl.find_opt tbl_bi (zi b) with Some bi -> bi | None -> if Z.equal b Z.zero then !u_bi.(0) else default_bi);
        fcb = (fun i -> if i = 0 then Base.null else Hashtbl.find tbl_fc i);
        idb = (fun b -> if Base.is_null b then 0 else Hashtbl.find tbl_id (Base.id b));
        ids = (fun () -> Hashtbl.fold (fun k _ acc -> k :: acc) tbl_fc [] |> List.sort compare) }
    in
    let env = ctx.env in
    let tag = ref "?" and scen = ref "?" in
    let sm = ref M.MBottom and jm = ref M.MBottom and sf = ref FM.bottom and jf = ref FM.bottom in
    let tstats () =
      match Hashtbl.find_opt st.by_tag !tag with
      | Some t -> t
      | None -> let t = { t_records = 0; t_checks = 0; t_mc_fail = 0; t_fc_fail = 0 } in Hashtbl.add st.by_tag !tag t; t
    in
    let sample track detail =
      if List.length st.o_samples < 30 then
        st.o_samples <- { s_track = track; s_op = "c99:" ^ !tag ^ "#" ^ !scen; s_kind = "containment"; s_detail = detail } :: st.o_samples
    in
    let check track ok detail =
      st.checks <- st.checks + 1;
      let t = tstats () in
      t.t_checks <- t.t_checks + 1;
      if not ok then (
        if track = "model_core" then (st.mc_failures <- st.mc_failures + 1; t.t_mc_fail <- t.t_mc_fail + 1)
        else (st.fc_failures <- st.fc_failures + 1; t.t_fc_fail <- t.t_fc_fail + 1);
        sample track (detail ()))
    in
    let mloc b o n = loc1 b (8 * o) (8 * n) in
    let floc b o n = Loc.make (Bits.inject (ctx.fcb b) (Ival.inject_singleton (z (8 * o)))) (`Value (z (8 * n))) in
    let safe f default = try f () with _ -> default in
    let fc_guard track f = try Some (f ()) with e -> check track false (fun () -> "exception " ^ clean_exn e); None in
    let ic = open_in path in
    (try
       while true do
         let line = input_line ic in
         match String.split_on_char ' ' (String.trim line) with
         | [ "S"; id; t ] ->
           scen := id; tag := t;
           Hashtbl.reset tbl_bi; Hashtbl.reset tbl_fc; Hashtbl.reset tbl_id; Hashtbl.reset used;
           Hashtbl.replace tbl_fc 0 Base.null;
           sm := M.api_m_empty; jm := M.api_m_empty; sf := FM.empty_map; jf := FM.empty_map
         | [ "B"; id; size; kind ] ->
           let id = int_of_string id and size = int_of_string size and kind = kind.[0] in
           let slot = match Hashtbl.find_opt used (kind, size) with Some n -> n | None -> 0 in
           Hashtbl.replace used (kind, size) (slot + 1);
           let fb = pool_get kind size slot in
           let bits = 8 * size in
           let bi =
             { M.bi_kind = (match kind with 'G' -> M.BKGlobal | 'L' -> M.BKLocal | _ -> M.BKAllocated);
               bi_validity = (if kind = 'H' then M.VVariable (false, z (bits - 1), z (bits - 1)) else M.VKnown (Z.zero, z (bits - 1)));
               bi_read_only = false }
           in
           Hashtbl.replace tbl_bi id bi; Hashtbl.replace tbl_fc id fb; Hashtbl.replace tbl_id (Base.id fb) id;
           let om = om_iso bits vou_uninit_r in
           sm := safe (fun () -> M.api_m_add_base (z id) om !sm) M.MBottom;
           jm := safe (fun () -> M.api_m_add_base (z id) om !jm) M.MBottom;
           let fom = Om.create_isotropic ~size:(Option.get (fsize ctx id)) Vou.uninitialized in
           sf := FM.add_base fb fom !sf; jf := FM.add_base fb fom !jf
         | [ "W"; b; off; n; v ] ->
           let b = int_of_string b and off = int_of_string off and n = int_of_string n and v = Z.of_string v in
           let vou = vou_single_r v in
           sm := safe (fun () -> M.api_m_add_binding env le true !sm (mloc b off n) vou) M.MBottom;
           jm := safe (fun () -> M.api_m_join env (M.api_m_add_binding env le false !jm (mloc b off n) vou) !sm) M.MBottom;
           (match fc_guard "framac" (fun () -> FM.add_binding ~exact:true !sf (floc b off n) (Vc.inject_int v)) with Some x -> sf := x | None -> ());
           (match fc_guard "framac" (fun () -> FM.join (FM.add_binding ~exact:false !jf (floc b off n) (Vc.inject_int v)) !sf) with Some x -> jf := x | None -> ())
         | [ ("C" | "M"); d; doff; s; soff; n ] ->
           let d = int_of_string d and doff = int_of_string doff and s = int_of_string s and soff = int_of_string soff and n = int_of_string n in
           if n > 0 then (
             let copy_paste_m exact stt =
               match M.api_m_copy_offsetmap env le stt (M.ABMap [ (z s, ival_single (z (8 * soff))) ]) (z (8 * n)) with
               | M.Bottom -> M.MBottom
               | M.Value om -> M.api_m_paste_offsetmap env le exact stt om (M.ABMap [ (z d, ival_single (z (8 * doff))) ]) (z (8 * n))
             in
             sm := safe (fun () -> copy_paste_m true !sm) M.MBottom;
             jm := safe (fun () -> M.api_m_join env (copy_paste_m false !jm) !sm) M.MBottom;
             let copy_paste_f exact stt =
               match FM.copy_offsetmap (Bits.inject (ctx.fcb s) (Ival.inject_singleton (z (8 * soff)))) (z (8 * n)) stt with
               | `Bottom -> FM.bottom
               | `Value om -> FM.paste_offsetmap ~from:om ~dst_addr:(Bits.inject (ctx.fcb d) (Ival.inject_singleton (z (8 * doff)))) ~size:(z (8 * n)) ~exact stt
             in
             (match fc_guard "framac" (fun () -> copy_paste_f true !sf) with Some x -> sf := x | None -> ());
             match fc_guard "framac" (fun () -> FM.join (copy_paste_f false !jf) !sf) with Some x -> jf := x | None -> ())
         | [ "F"; b ] ->
           let b = int_of_string b in
           sm := safe (fun () -> M.api_m_remove_base (z b) !sm) M.MBottom;
           jm := safe (fun () -> M.api_m_join env (M.api_m_remove_base (z b) !jm) !sm) M.MBottom;
           (match fc_guard "framac" (fun () -> FM.remove_base (ctx.fcb b) !sf) with Some x -> sf := x | None -> ());
           (match fc_guard "framac" (fun () -> FM.join (FM.remove_base (ctx.fcb b) !jf) !sf) with Some x -> jf := x | None -> ())
         | [ "R"; b; off; n; v ] ->
           st.records <- st.records + 1;
           (tstats ()).t_records <- (tstats ()).t_records + 1;
           let b = int_of_string b and off = int_of_string off and n = int_of_string n in
           let w = 8 * n in
           let contains r =
             if v = "U" then not r.M.vou_flags.M.v_init else gamma_v_ref le w r (cword_of_z le w (Z.of_string v))
           in
           List.iter
             (fun (track, name, read) ->
               match (try Ok (read ()) with e -> Error (clean_exn e)) with
               | Ok r -> check track (contains r) (fun () -> Printf.sprintf "%s R %d %d %d %s -> %s" name b off n v (pp_vou r))
               | Error e -> check track false (fun () -> Printf.sprintf "%s R %d %d %d: exception %s" name b off n e))
             [ ("model_core", "exact", fun () -> M.api_m_find_indeterminate env le true !sm (mloc b off n));
               ("model_core", "joined", fun () -> M.api_m_find_indeterminate env le true !jm (mloc b off n));
               ("framac", "exact", fun () -> of_fc_vou (FM.find_indeterminate ~conflate_bottom:true !sf (floc b off n)));
               ("framac", "joined", fun () -> of_fc_vou (FM.find_indeterminate ~conflate_bottom:true !jf (floc b off n))) ]
         | [ "P"; a; oa; la; b; ob; lb; r ] ->
           st.records <- st.records + 1;
           (tstats ()).t_records <- (tstats ()).t_records + 1;
           let a = int_of_string a and oa = int_of_string oa and la = int_of_string la in
           let b = int_of_string b and ob = int_of_string ob and lb = int_of_string lb and r = int_of_string r in
           List.iter
             (fun partial ->
               let required = if partial then r = 1 else r >= 1 in
               let mres = try Ok (M.api_loc_overlaps partial (mloc a oa la) (mloc b ob lb)) with e -> Error (clean_exn e) in
               let fres = try Ok (Loc.overlaps ~partial (floc a oa la) (floc b ob lb)) with e -> Error (clean_exn e) in
               List.iter
                 (fun (track, res) ->
                   let ok = match res with Ok x -> x || not required | Error _ -> false in
                   if (not ok) && track = "framac" then
                     (if a = b && oa = ob then st.fc_p_same_offset <- st.fc_p_same_offset + 1 else st.fc_p_other <- st.fc_p_other + 1);
                   check track ok (fun () ->
                       Printf.sprintf "P %d %d %d %d %d %d %d partial=%b -> %s" a oa la b ob lb r partial
                         (match res with Ok x -> string_of_bool x | Error e -> "exception " ^ e)))
                 [ ("model_core", mres); ("framac", fres) ])
             [ false; true ]
         | [ "E" ] -> ()
         | _ -> ()
       done
     with End_of_file -> ());
    close_in ic;
    st.o_elapsed <- Unix.gettimeofday () -. t0;
    st

(* ------------------------------------------------------------------------ *)
(* Report                                                                   *)
(* ------------------------------------------------------------------------ *)

let json_track t =
  J.obj [ ("total", J.int t.total); ("wf_failures", J.int t.wf_failures);
          ("soundness_failures", J.int t.soundness_failures); ("crashes", J.int t.crashes); ("design_assumption_divergences", J.int t.design) ]

let json_prec p =
  J.obj [ ("equal", J.int p.equal); ("model_core_tighter", J.int p.mc_tighter); ("framac_tighter", J.int p.fc_tighter);
          ("incomparable", J.int p.incomparable); ("skipped_unsound", J.int p.skipped_unsound) ]

let json_sample s = J.obj [ ("track", J.str s.s_track); ("op", J.str s.s_op); ("kind", J.str s.s_kind); ("detail", J.str s.s_detail) ]

let reproduced b = b.shows_defect && b.model_core_sound

let json_bug b =
  J.obj
    [ ("bug_id", J.str b.bug_id); ("op", J.str b.op); ("category", J.str b.category); ("location", J.str b.location);
      ("description", J.str b.description); ("framac_out", J.str b.framac_out); ("framac_sound", J.bool b.framac_sound);
      ("model_core_out", J.str b.model_core_out); ("model_core_sound", J.bool b.model_core_sound);
      ("reproduced_and_fixed", J.bool (reproduced b)); ("probe_error", J.bool b.probe_error) ]

let read_lines path =
  try
    let ic = open_in path in
    let rec go acc = match input_line ic with l -> go (String.trim l :: acc) | exception End_of_file -> close_in ic; List.rev acc in
    List.filter (fun s -> s <> "") (go [])
  with _ -> []

let sum_tracks f =
  let acc = mk_track () in
  Hashtbl.iter (fun _ o -> let t = f o in
                 acc.total <- acc.total + t.total; acc.wf_failures <- acc.wf_failures + t.wf_failures;
                 acc.soundness_failures <- acc.soundness_failures + t.soundness_failures; acc.crashes <- acc.crashes + t.crashes; acc.design <- acc.design + t.design) op_table;
  acc

let sum_prec () =
  let acc = mk_prec () in
  Hashtbl.iter (fun _ o -> let p = o.pr in
                 acc.equal <- acc.equal + p.equal; acc.mc_tighter <- acc.mc_tighter + p.mc_tighter;
                 acc.fc_tighter <- acc.fc_tighter + p.fc_tighter; acc.incomparable <- acc.incomparable + p.incomparable;
                 acc.skipped_unsound <- acc.skipped_unsound + p.skipped_unsound) op_table;
  acc

let run () =
  let t0 = Unix.gettimeofday () in
  K.Ast.compute ();
  build_universe ();
  let ctx = uctx () in
  let all_bugs = known_bugs ctx in
  zone_suite ctx;
  loc_suite ctx;
  loc_ext_suite ctx;
  SuiteB.run ctx;
  SuiteT.run ctx;
  model_suite ctx;
  let c99 = run_c99_oracle () in
  let elapsed = Unix.gettimeofday () -. t0 in
  let tot_m = sum_tracks (fun o -> o.mc) and tot_f = sum_tracks (fun o -> o.fc) in
  let prec = sum_prec () in
  let tested = List.rev !op_order in
  let api_ops = match api_ops_path with Some p -> read_lines p | None -> [] in
  let missing = List.filter (fun o -> not (List.mem o tested)) api_ops in
  let extra = List.filter (fun o -> not (List.mem o api_ops)) tested in
  let exported = Z.to_int M.api_exported_ops in
  let coverage_ok = api_ops <> [] && missing = [] && extra = [] && List.length api_ops = exported in
  let gating b = List.mem b.category [ "soundness"; "crash"; "precision_defect" ] in
  let keep b = b.shows_defect || b.probe_error || List.mem b.bug_id expected_bug_ids in
  let bugs = List.filter keep all_bugs in
  let rejected = List.filter (fun b -> not (keep b)) all_bugs in
  let bugs_ok =
    List.for_all (fun b -> (not b.probe_error) && ((not (gating b)) || reproduced b)
                           && ((not (List.mem b.bug_id expected_bug_ids)) || b.shows_defect)) bugs
  in
  (* harness integrity: Frama-C must not have changed a universe validity
     (Lmap.widen may enlarge weak validities) *)
  let validity_changes =
    List.filter_map (fun i ->
        let now = of_fc_validity (Base.validity !u_fc.(i)) in
        if now = !u_bi.(i).M.bi_validity then None else Some (Printf.sprintf "base %d (%s) validity changed" i u_names.(i)))
      (List.init (n_universe ()) (fun i -> i))
  in
  (* precision observation: join of two singleton bytes *)
  let join_obs =
    try
      let st v = M.MMap [ (z 2, canon_slices [ { M.sl_lo = Z.zero; sl_hi = z 7; sl_rem = Z.zero; sl_modu = z 8; sl_val = vou_single_r (z v) };
                                                iso_slice 8 31 vou_zero_r ]) ] in
      let mj = M.api_m_join ctx.env (st 29) (st 247) in
      let fj = FM.join (to_fc_model ctx (st 29)) (to_fc_model ctx (st 247)) in
      let l = loc1 2 0 8 in
      Printf.sprintf "join {g32[0]=29} {g32[0]=247}, read g32[0]: model_core=%s framac=%s"
        (pp_vou (M.api_m_find_indeterminate ctx.env true true mj l))
        (fmt_fc Vou.pretty (FM.find_indeterminate ~conflate_bottom:true fj (to_fc_loc ctx l)))
    with e -> "exception " ^ clean_exn e
  in
  let mc_ok = tot_m.wf_failures = 0 && tot_m.soundness_failures = 0 && tot_m.crashes = 0 in
  let passed = mc_ok && c99.enabled && c99.records > 0 && c99.mc_failures = 0 && coverage_ok && bugs_ok in
  let per_op =
    List.map (fun name -> let o = Hashtbl.find op_table name in
               J.obj [ ("op", J.str name); ("cases", J.int o.cases); ("model_core", json_track o.mc); ("framac", json_track o.fc);
                       ("model_core_vs_framac", json_prec o.pr) ]) tested
  in
  let by_tag =
    Hashtbl.fold (fun k t acc -> (k, J.obj [ ("records", J.int t.t_records); ("checks", J.int t.t_checks);
                                              ("model_core_failures", J.int t.t_mc_fail); ("framac_failures", J.int t.t_fc_fail) ]) :: acc)
      c99.by_tag []
    |> List.sort compare
  in
  let fc_findings =
    Hashtbl.fold (fun k (n, d) acc -> J.obj [ ("op_kind", J.str k); ("count", J.int n); ("first_detail", J.str d) ] :: acc) fc_failure_kinds []
    |> List.sort compare
  in
  let report =
    J.obj
      [ ("schema_version", J.int 1);
        ("frama_c_version", J.str K.System_config.Version.id);
        ("ocaml_version", J.str Sys.ocaml_version);
        ("seed", J.int seed);
        ("random_cases", J.int random_cases);
        ("elapsed_seconds", J.float elapsed);
        ("passed", J.bool passed);
        ("ops_tested", J.int (List.length (List.filter (fun o -> List.mem o api_ops) tested)));
        ("api_exported_ops", J.int exported);
        ("api_ops_missing", J.list (List.map J.str missing));
        ("api_ops_unexpected", J.list (List.map J.str extra));
        ("total_cases", J.int tot_m.total);
        ("model_core", json_track tot_m);
        ("framac", json_track tot_f);
        ("model_core_vs_framac", json_prec prec);
        ("known_bugs", J.list (List.map json_bug bugs));
        ("rejected_candidates", J.list (List.map json_bug rejected));
        ("framac_failure_kinds", J.list fc_findings);
        ("framac_failure_attribution",
         J.obj (List.sort compare (Hashtbl.fold (fun k n acc -> (k, J.int n) :: acc) fc_attr [])));
        ("framac_unexplained_samples", J.list (List.map json_sample (List.rev !unexplained_samples)));
        ("universe_validity_changes", J.list (List.map J.str validity_changes));
        ("precision_observations", J.list [ J.str join_obs ]);
        ("c99_oracle",
         J.obj [ ("enabled", J.bool c99.enabled); ("records", J.int c99.records); ("checks", J.int c99.checks);
                 ("model_core_failures", J.int c99.mc_failures); ("framac_failures", J.int c99.fc_failures);
                 ("elapsed_seconds", J.float c99.o_elapsed); ("by_tag", J.obj by_tag);
                 ("framac_overlap_failures_same_base_offset", J.int c99.fc_p_same_offset);
                 ("framac_overlap_failures_other", J.int c99.fc_p_other);
                 ("failure_samples", J.list (List.map json_sample (List.rev c99.o_samples))) ]);
        ("precision_samples", J.list (List.map json_sample (List.rev !prec_samples)));
        ("per_op", J.list per_op);
        ("failure_samples", J.list (List.map json_sample (List.rev !failure_samples))) ]
  in
  (match out_path with
   | Some p when String.trim p <> "" ->
     let ch = open_out_bin (String.trim p) in
     output_string ch report; output_char ch '\n'; close_out ch
   | _ -> print_endline report);
  Printf.printf
    "DIFF SUMMARY: ops=%d/%d cases=%d | ModelCore(wf=%d,sound=%d,crash=%d) | FramaC(total=%d,sound=%d,crash=%d,design=%d) | prec(eq=%d,mc=%d,fc=%d,inc=%d,skip=%d) | c99(records=%d,checks=%d,mc_fail=%d,fc_fail=%d) | known_bugs=%d rejected=%d | elapsed=%.1fs | PASSED=%b\n%!"
    (List.length tested) exported tot_m.total tot_m.wf_failures tot_m.soundness_failures tot_m.crashes tot_f.total
    tot_f.soundness_failures tot_f.crashes tot_f.design prec.equal prec.mc_tighter prec.fc_tighter prec.incomparable prec.skipped_unsound
    c99.records c99.checks c99.mc_failures c99.fc_failures (List.length bugs) (List.length rejected) elapsed passed;
  if missing <> [] then Printf.printf "MISSING OPS: %s\n%!" (String.concat " " missing);
  if not passed then exit 1

let () = K.Boot.Main.extend run
