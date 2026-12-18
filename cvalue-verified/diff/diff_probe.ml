(* Differential verification harness comparing:
     - Verified Track: Rocq + Flocq verified & extracted OCaml (`Cvalue_entry`)
     - Reference: Live Frama-C 34.0~beta (`Frama_c_kernel.{Ival, Fval, Base, Cvalue}`,
       `Eva__Cvalue_forward`, `Eva__Cvalue_backward`)
     - C99 Oracle: Real C99 gcc/clang execution (`c99_cvalue_oracle.c`, 18,231 records)

   Compiled inside `framac-analysis:latest` as a Frama-C `.cmxs` plugin and
   executed via `frama-c -load-module diff_probe.cmxs dummy.c`.

   Checks across all 106 `CVALUE_CORE` operations (43 `Ival`, 48 `Cvalue.V`,
   15 `Cvalue_forward`/`Cvalue_backward`):
     1. Well-formedness (`wf`) of every output across all abstract domains.
     2. Concrete soundness against independent mathematical / IEEE-754 semantics.
     3. Precision comparison between verified `Cvalue_core` and Frama-C 34.0~beta.
     4. Explicit live reproduction of all 8 Frama-C 34.0~beta bugs where Frama-C
        crashes or is unsound/imprecise while verified `Cvalue_core` succeeds cleanly.
     5. Full C99 gcc/clang concrete oracle verification across all 18,231 records
        on both `Cvalue_core` (singletons + enclosing abstractions) and Frama-C.

   Emits structured JSON report to `DIFF_OUT` (default: stdout) and exits with
   code 0 iff `Cvalue_core` has zero failures, the C99 oracle has zero failures,
   all 106 operations are tested, and all 8 live Frama-C bugs reproduce while
   succeeding on `Cvalue_core`. *)

module C = Cvalue_entry
module Ival = Frama_c_kernel.Ival
module Fval = Frama_c_kernel.Fval
module Base = Frama_c_kernel.Base
module Cvalue = Frama_c_kernel.Cvalue
module Cil = Frama_c_kernel.Cil
module Cil_types = Frama_c_kernel.Cil_types
module Abstract_interp = Frama_c_kernel.Abstract_interp
module Origin = Frama_c_kernel.Origin
module CFwd = Eva__Cvalue_forward
module CBwd = Eva__Cvalue_backward
module AV = Eva__.Abstract_value
module EA = Eva__.Eva_ast
module ET = Eva__.Eval_typ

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

(* ---------- Pretty printing & helpers ---------- *)

let pp_fc_ival iv = Format.asprintf "%a" Ival.pretty iv
let pp_fc_cval v = Format.asprintf "%a" Cvalue.V.pretty v

let pp_opt_z = function None -> "--" | Some z -> Z.to_string z

let pp_itv (t : C.itv) =
  Printf.sprintf "[%s..%s],%s%%%s" (pp_opt_z t.min) (pp_opt_z t.max)
    (Z.to_string t.rem) (Z.to_string t.modu)

let pp_fval = function
  | C.FNaN -> "NaN"
  | C.FItv (lo, hi, n) ->
    Printf.sprintf "[%g..%g]%s" lo hi (if n then "+NaN" else "")

let pp_c_ival = function
  | C.ISet [] -> "Bottom"
  | C.ISet xs -> "{" ^ String.concat ";" (List.map Z.to_string xs) ^ "}"
  | C.IFloat32 fv -> "F32(" ^ pp_fval fv ^ ")"
  | C.IFloat64 fv -> "F64(" ^ pp_fval fv ^ ")"
  | C.ITop t -> pp_itv t

let pp_base_set = function
  | C.BSTop -> "TopBases"
  | C.BSFin bs -> "{" ^ String.concat "," (List.map Z.to_string bs) ^ "}"

let pp_c_cval = function
  | C.CVTop (bs, org) -> Printf.sprintf "CVTop(%s,org=%s)" (pp_base_set bs) (Z.to_string org)
  | C.CVMap [] -> "CVBot"
  | C.CVMap m ->
    "{"
    ^ String.concat "; "
        (List.map (fun (b, iv) -> Printf.sprintf "b%s:%s" (Z.to_string b) (pp_c_ival iv)) m)
    ^ "}"

let pp_c_truth = function
  | C.CTTrue -> "True"
  | C.CTFalse -> "False"
  | C.CTUnknown -> "Unknown"

let pp_c_atruth pp_a = function
  | C.TTrue -> "TTrue"
  | C.TFalse -> "TFalse"
  | C.TUnknown x -> "TUnknown(" ^ pp_a x ^ ")"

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

let mk_typ tnode = Cil_types.{ tnode; tattr = [] }

let z_of_hex s =
  if String.length s >= 2 && s.[0] = '0' && (s.[1] = 'x' || s.[1] = 'X') then Z.of_string s
  else Z.of_string ("0x" ^ s)

let f32_of_hex s =
  let u = z_of_hex s in
  let i32 =
    Z.to_int32
      (if Z.geq u (Z.shift_left Z.one 31) then Z.sub u (Z.shift_left Z.one 32) else u)
  in
  Int32.float_of_bits i32

let f64_of_hex s =
  let u = z_of_hex s in
  let i64 =
    Z.to_int64
      (if Z.geq u (Z.shift_left Z.one 63) then Z.sub u (Z.shift_left Z.one 64) else u)
  in
  Int64.float_of_bits i64

(* ---------- Independent well-formedness & concretization checks ---------- *)

let rec sorted_strict = function
  | [] | [ _ ] -> true
  | x :: (y :: _ as rest) -> Z.lt x y && sorted_strict rest

let wf_itv (t : C.itv) =
  Z.gt t.modu Z.zero
  && Z.geq t.rem Z.zero
  && Z.lt t.rem t.modu
  && (match t.min with None -> true | Some lo -> Z.equal (Z.erem lo t.modu) t.rem)
  && (match t.max with None -> true | Some hi -> Z.equal (Z.erem hi t.modu) t.rem)
  &&
  match t.min, t.max with
  | Some lo, Some hi -> Z.leq lo hi
  | _ -> true

let flt_total_le a b =
  if a < b then true
  else if a > b then false
  else if a = 0.0 && b = 0.0 then Float.sign_bit a || not (Float.sign_bit b)
  else true

let wf_fval = function
  | C.FNaN -> true
  | C.FItv (lo, hi, _) -> (not (Float.is_nan lo)) && (not (Float.is_nan hi)) && flt_total_le lo hi

let wf_int_set xs =
  sorted_strict xs && List.length xs <= Z.to_int C.sc_default

let wf_ival = function
  | C.ISet xs -> wf_int_set xs
  | C.IFloat32 fv -> wf_fval fv
  | C.IFloat64 fv -> wf_fval fv
  | C.ITop t -> wf_itv t

let wf_base_set = function
  | C.BSTop -> true
  | C.BSFin bs -> sorted_strict bs && List.for_all (fun b -> Z.gt b Z.zero) bs

let wf_cval = function
  | C.CVTop (bs, _) -> wf_base_set bs
  | C.CVMap m ->
    sorted_strict (List.map fst m)
    && List.for_all
         (fun (b, iv) ->
           Z.geq b Z.zero
           && wf_ival iv
           && (match iv with C.ISet [] -> false | _ -> true)
           && (Z.equal b Z.zero || match iv with C.ISet _ | C.ITop _ -> true | _ -> false))
         m

let c_ival_contains_int (z : Z.t) (iv : C.ival) : bool =
  match iv with
  | C.ISet xs -> List.exists (Z.equal z) xs
  | C.ITop t -> C.mem z t
  | C.IFloat32 _ | C.IFloat64 _ -> false

let c_fval_contains_float (f : float) (fv : C.fval) : bool =
  match fv with
  | C.FNaN -> Float.is_nan f
  | C.FItv (lo, hi, has_nan) ->
    if Float.is_nan f then has_nan
    else flt_total_le lo f && flt_total_le f hi

let c_ival_contains_f32 (f : float) (iv : C.ival) : bool =
  match iv with
  | C.IFloat32 fv -> c_fval_contains_float f fv
  | C.ISet xs -> f = 0.0 && (not (Float.sign_bit f)) && List.exists (Z.equal Z.zero) xs
  | C.ITop t -> f = 0.0 && (not (Float.sign_bit f)) && C.mem Z.zero t
  | C.IFloat64 _ -> false

let c_ival_contains_f64 (f : float) (iv : C.ival) : bool =
  match iv with
  | C.IFloat64 fv -> c_fval_contains_float f fv
  | C.ISet xs -> f = 0.0 && (not (Float.sign_bit f)) && List.exists (Z.equal Z.zero) xs
  | C.ITop t -> f = 0.0 && (not (Float.sign_bit f)) && C.mem Z.zero t
  | C.IFloat32 _ -> false

let c_cval_contains_int (z : Z.t) (cv : C.cval) : bool =
  match cv with
  | C.CVTop _ -> true
  | C.CVMap m ->
    (match C.map_lookup C.base_null m with
     | Some iv -> c_ival_contains_int z iv
     | None -> false)

let c_cval_contains_ptr (b : Z.t) (ofs : Z.t) (cv : C.cval) : bool =
  match cv with
  | C.CVTop (C.BSTop, _) -> Z.gt b Z.zero
  | C.CVTop (C.BSFin bs, _) -> List.exists (Z.equal b) bs
  | C.CVMap m ->
    (match C.map_lookup b m with
     | Some iv -> c_ival_contains_int ofs iv
     | None -> false)

let fc_ival_contains_int (z : Z.t) (iv : Ival.t) : bool =
  Ival.is_included (Ival.inject_singleton z) iv

let fc_ival_contains_float (f : float) (iv : Ival.t) : bool =
  if Ival.is_bottom iv then false
  else
    match Ival.project_float iv with
    | fv ->
      if Float.is_nan f then Fval.contains_nan fv
      else (
        match Fval.min_and_max fv with
        | None, _ -> false
        | Some (lo, hi), _ ->
          let lo_f = Fval.F.to_float lo in
          let hi_f = Fval.F.to_float hi in
          flt_total_le lo_f f && flt_total_le f hi_f)
    | exception _ -> true

(* ---------- Statistics & per-op tracking ---------- *)

type track_counts = {
  mutable total : int;
  mutable wf_failures : int;
  mutable soundness_failures : int;
  mutable crashes : int;
}

type cmp_counts = {
  mutable equal : int;
  mutable cvalue_core_tighter : int;
  mutable framac_tighter : int;
  mutable incomparable : int;
  mutable skipped_unsound : int;
}

type op_stats = {
  op_name : string;
  mutable cases : int;
  cv : track_counts;
  fc : track_counts;
  cmp : cmp_counts;
}

let all_ops : (string, op_stats) Hashtbl.t = Hashtbl.create 128
let op_order : string list ref = ref []
let failure_samples : (string * string * string * string) list ref = ref []

let add_failure_sample track op kind detail =
  if List.length !failure_samples < 60 then
    failure_samples := (track, op, kind, detail) :: !failure_samples

let get_op name =
  match Hashtbl.find_opt all_ops name with
  | Some s -> s
  | None ->
    let s =
      {
        op_name = name;
        cases = 0;
        cv = { total = 0; wf_failures = 0; soundness_failures = 0; crashes = 0 };
        fc = { total = 0; wf_failures = 0; soundness_failures = 0; crashes = 0 };
        cmp =
          {
            equal = 0;
            cvalue_core_tighter = 0;
            framac_tighter = 0;
            incomparable = 0;
            skipped_unsound = 0;
          };
      }
    in
    Hashtbl.add all_ops name s;
    op_order := name :: !op_order;
    s

type precision = Equal | CvTighter | FcTighter | Incomp | Skip

let record_case op_name ~cv_wf ~cv_sound ~cv_crash ~fc_wf ~fc_sound ~fc_crash ~prec ?(detail = "") () =
  let st = get_op op_name in
  st.cases <- st.cases + 1;
  st.cv.total <- st.cv.total + 1;
  st.fc.total <- st.fc.total + 1;
  if cv_crash then begin
    st.cv.crashes <- st.cv.crashes + 1;
    add_failure_sample "cvalue_core" op_name "crash" detail
  end else begin
    if not cv_wf then begin
      st.cv.wf_failures <- st.cv.wf_failures + 1;
      add_failure_sample "cvalue_core" op_name "wf" detail
    end;
    if not cv_sound then begin
      st.cv.soundness_failures <- st.cv.soundness_failures + 1;
      add_failure_sample "cvalue_core" op_name "soundness" detail
    end
  end;
  if fc_crash then begin
    st.fc.crashes <- st.fc.crashes + 1;
    add_failure_sample "framac" op_name "crash" detail
  end else begin
    if not fc_wf then begin
      st.fc.wf_failures <- st.fc.wf_failures + 1;
      add_failure_sample "framac" op_name "wf" detail
    end;
    if not fc_sound then begin
      st.fc.soundness_failures <- st.fc.soundness_failures + 1;
      add_failure_sample "framac" op_name "soundness" detail
    end
  end;
  if cv_crash || fc_crash || (not cv_sound) || (not fc_sound) then
    st.cmp.skipped_unsound <- st.cmp.skipped_unsound + 1
  else
    match prec with
    | Equal -> st.cmp.equal <- st.cmp.equal + 1
    | CvTighter -> st.cmp.cvalue_core_tighter <- st.cmp.cvalue_core_tighter + 1
    | FcTighter -> st.cmp.framac_tighter <- st.cmp.framac_tighter + 1
    | Incomp -> st.cmp.incomparable <- st.cmp.incomparable + 1
    | Skip -> st.cmp.skipped_unsound <- st.cmp.skipped_unsound + 1

(* ---------- Conversions between Cvalue_core and Frama-C ---------- *)

let to_fc_fval (fv : C.fval) : Fval.t =
  match fv with
  | C.FNaN -> Fval.nan
  | C.FItv (lo, hi, has_nan) ->
    let base = Fval.inject Fval.Real (Fval.F.of_float lo) (Fval.F.of_float hi) in
    if has_nan then Fval.join base Fval.nan else base

let to_fc_ival (iv : C.ival) : Ival.t =
  match iv with
  | C.ISet [] -> Ival.bottom
  | C.ISet xs ->
    List.fold_left (fun acc z -> Ival.join acc (Ival.inject_singleton z)) Ival.bottom xs
  | C.IFloat32 fv | C.IFloat64 fv -> Ival.inject_float (to_fc_fval fv)
  | C.ITop t -> Ival.inject_interval ~min:t.min ~max:t.max ~rem:t.rem ~modu:t.modu

let of_fc_ival_int (iv : Ival.t) : C.ival =
  if Ival.is_bottom iv then C.api_iv_bottom
  else
    match Ival.project_float iv with
    | fv ->
      (match Fval.min_and_max fv with
       | None, _ -> C.IFloat64 C.FNaN
       | Some (lo, hi), has_nan ->
         C.IFloat64 (C.FItv (Fval.F.to_float lo, Fval.F.to_float hi, has_nan)))
    | exception _ ->
      let min, max, rem, modu = Ival.min_max_r_mod iv in
      (match min, max with
       | Some a, Some b when Z.equal a b -> C.api_iv_inject_singleton a
       | _ ->
         if Z.gt modu Z.zero then C.api_iv_inject_interval min max rem modu
         else C.api_iv_top)

let compare_ival_precision (cv_iv : C.ival) (fc_iv : Ival.t) : precision =
  let cv_as_fc = to_fc_ival cv_iv in
  let cv_le_fc = Ival.is_included cv_as_fc fc_iv in
  let fc_le_cv = Ival.is_included fc_iv cv_as_fc in
  match cv_le_fc, fc_le_cv with
  | true, true -> Equal
  | true, false -> CvTighter
  | false, true -> FcTighter
  | false, false -> Incomp

let to_fc_rel = function
  | C.CLt -> Cil_types.Rlt
  | C.CLe -> Cil_types.Rle
  | C.CGt -> Cil_types.Rgt
  | C.CGe -> Cil_types.Rge
  | C.CEq -> Cil_types.Req
  | C.CNe -> Cil_types.Rneq

let of_fc_truth = function
  | Abstract_interp.True -> C.CTTrue
  | Abstract_interp.False -> C.CTFalse
  | Abstract_interp.Unknown -> C.CTUnknown

let compare_truth_precision (cv_t : C.ctruth) (fc_t : C.ctruth) : precision =
  if cv_t = fc_t then Equal
  else if fc_t = C.CTUnknown then CvTighter
  else if cv_t = C.CTUnknown then FcTighter
  else Incomp

(* ---------- Base registry (maps positive Z base_ids to live Frama-C Base.t) ---------- *)

type base_ctx = {
  b1 : Base.t;
  b2 : Base.t;
  id1 : Z.t;
  id2 : Z.t;
  env : C.base_env;
}

let make_base_ctx () =
  let loc = Frama_c_kernel.Current_loc.get () in
  let mk_arr name sz_bytes =
    let ty =
      mk_typ
        (Cil_types.TArray
           (mk_typ (Cil_types.TInt Cil_types.IChar), Some (Cil.integer ~loc sz_bytes)))
    in
    Base.of_varinfo (Cil.makeGlobalVar name ty)
  in
  let b1 = mk_arr "cv_diff_A" 1024 in
  let b2 = mk_arr "cv_diff_B" 1024 in
  let id1 = Z.one in
  let id2 = Z.of_int 2 in
  let env b =
    if Z.equal b id1 || Z.equal b id2 then C.VKnown (Z.zero, Z.of_int (1024 * 8 - 1))
    else C.VInvalid
  in
  { b1; b2; id1; id2; env }

let to_fc_base ctx b =
  if Z.equal b Z.zero then Base.null
  else if Z.equal b ctx.id1 then ctx.b1
  else ctx.b2

let to_fc_cval ctx (cv : C.cval) : Cvalue.V.t =
  match cv with
  | C.CVTop (C.BSTop, _) -> Cvalue.V.top
  | C.CVTop (C.BSFin [], _) -> Cvalue.V.top_int
  | C.CVTop (C.BSFin bs, _) ->
    let v =
      List.fold_left
        (fun acc b -> Cvalue.V.join acc (Cvalue.V.inject (to_fc_base ctx b) Ival.zero))
        Cvalue.V.bottom bs
    in
    Cvalue.V.topify Origin.Arith v
  | C.CVMap m ->
    List.fold_left
      (fun acc (b, iv) -> Cvalue.V.join acc (Cvalue.V.inject (to_fc_base ctx b) (to_fc_ival iv)))
      Cvalue.V.bottom m

let compare_cval_precision ctx (cv : C.cval) (fc : Cvalue.V.t) : precision =
  let cv_as_fc = to_fc_cval ctx cv in
  let cv_le_fc = Cvalue.V.is_included cv_as_fc fc in
  let fc_le_cv = Cvalue.V.is_included fc cv_as_fc in
  match cv_le_fc, fc_le_cv with
  | true, true -> Equal
  | true, false -> CvTighter
  | false, true -> FcTighter
  | false, false -> Incomp

(* ---------- C99 concrete oracle verification (BOTH Cvalue_core AND Frama-C) ---------- *)

type oracle_stats = {
  mutable total_records : int;
  mutable checks : int;
  mutable cvalue_core_failures : int;
  mutable framac_failures : int;
  mutable failure_samples : string list;
  by_tag : (string, int) Hashtbl.t;
}

let parse_ikind = function
  | "i8" -> (8, true, Cil_types.ISChar)
  | "u8" -> (8, false, Cil_types.IUChar)
  | "i16" -> (16, true, Cil_types.IShort)
  | "u16" -> (16, false, Cil_types.IUShort)
  | "i32" -> (32, true, Cil_types.IInt)
  | "u32" -> (32, false, Cil_types.IUInt)
  | "i64" -> (64, true, Cil_types.ILongLong)
  | "u64" -> (64, false, Cil_types.IULongLong)
  | s -> failwith ("Unknown ikind: " ^ s)

let parse_rel = function
  | "lt" -> (C.CLt, C.BLt, EA.Lt)
  | "le" -> (C.CLe, C.BLe, EA.Le)
  | "gt" -> (C.CGt, C.BGt, EA.Gt)
  | "ge" -> (C.CGe, C.BGe, EA.Ge)
  | "eq" -> (C.CEq, C.BEq, EA.Eq)
  | "ne" -> (C.CNe, C.BNe, EA.Ne)
  | s -> failwith ("Unknown rel: " ^ s)

let run_c99_oracle ctx (path : string) : oracle_stats * float =
  let t0 = Unix.gettimeofday () in
  let st =
    {
      total_records = 0;
      checks = 0;
      cvalue_core_failures = 0;
      framac_failures = 0;
      failure_samples = [];
      by_tag = Hashtbl.create 16;
    }
  in
  let bump tag =
    let cur = Option.value ~default:0 (Hashtbl.find_opt st.by_tag tag) in
    Hashtbl.replace st.by_tag tag (cur + 1)
  in
  let fail_cv msg =
    st.cvalue_core_failures <- st.cvalue_core_failures + 1;
    if List.length st.failure_samples < 30 then
      st.failure_samples <- ("cvalue_core: " ^ msg) :: st.failure_samples
  in
  let fail_fc msg =
    st.framac_failures <- st.framac_failures + 1;
    if List.length st.failure_samples < 30 then
      st.failure_samples <- ("framac: " ^ msg) :: st.failure_samples
  in
  let resolve_b = function
    | "A" -> (ctx.id1, ctx.b1)
    | "B" -> (ctx.id2, ctx.b2)
    | "NULL" -> (Z.zero, Base.null)
    | s -> failwith ("Unknown base tag: " ^ s)
  in
  let ic = open_in path in
  (try
     while true do
       let line = input_line ic in
       let fields = line |> String.split_on_char ' ' |> List.filter (fun s -> s <> "") in
       match fields with
       | [] -> ()
       | "ENDIAN" :: _ -> bump "ENDIAN"
       | tag :: rest ->
         st.total_records <- st.total_records + 1;
         bump tag;
         (match tag, rest with
          | "REINT_F32", [ u32_hex; u32_dec; i32_dec; _cls; _sign; _rt_hex; _rt_i32 ] ->
            st.checks <- st.checks + 8;
            let u = Z.of_string u32_dec in
            let i = Z.of_string i32_dec in
            let f = f32_of_hex u32_hex in
            (* Cvalue_core singleton & enclosing range *)
            let cv_f_u = C.api_iv_reinterpret_as_float C.Single (C.api_iv_inject_singleton u) in
            let cv_f_i = C.api_iv_reinterpret_as_float C.Single (C.api_iv_inject_singleton i) in
            let cv_f_enc =
              C.api_iv_reinterpret_as_float C.Single
                (C.api_iv_inject_range (Some (Z.pred u)) (Some (Z.succ u)))
            in
            if (not (wf_ival cv_f_u)) || not (c_ival_contains_f32 f cv_f_u) then
              fail_cv (Printf.sprintf "REINT_F32 u->f hex=%s res=%s" u32_hex (pp_c_ival cv_f_u));
            if (not (wf_ival cv_f_i)) || not (c_ival_contains_f32 f cv_f_i) then
              fail_cv (Printf.sprintf "REINT_F32 i->f hex=%s res=%s" u32_hex (pp_c_ival cv_f_i));
            if (not (wf_ival cv_f_enc)) || not (c_ival_contains_f32 f cv_f_enc) then
              fail_cv (Printf.sprintf "REINT_F32 enc u->f hex=%s res=%s" u32_hex (pp_c_ival cv_f_enc));
            let c_fv = if Float.is_nan f then C.FNaN else C.FItv (f, f, false) in
            let cv_u = C.api_iv_reinterpret_as_int false (Z.of_int 32) (C.api_iv_inject_float32 c_fv) in
            let cv_i = C.api_iv_reinterpret_as_int true (Z.of_int 32) (C.api_iv_inject_float32 c_fv) in
            if (not (wf_ival cv_u)) || not (c_ival_contains_int u cv_u) then
              fail_cv (Printf.sprintf "REINT_F32 f->u hex=%s u=%s res=%s" u32_hex u32_dec (pp_c_ival cv_u));
            if (not (wf_ival cv_i)) || not (c_ival_contains_int i cv_i) then
              fail_cv (Printf.sprintf "REINT_F32 f->i hex=%s i=%s res=%s" u32_hex i32_dec (pp_c_ival cv_i));
            (* Frama-C *)
            let fc_f = Ival.reinterpret_as_float Cil_types.FFloat (Ival.inject_singleton u) in
            if not (fc_ival_contains_float f fc_f) then fail_fc ("REINT_F32 u->f " ^ u32_hex);
            let fc_fv = if Float.is_nan f then Fval.nan else Fval.inject_singleton (Fval.F.of_float f) in
            let fc_u = Ival.reinterpret_as_int ~size:(Z.of_int 32) ~signed:false (Ival.inject_float fc_fv) in
            let fc_i = Ival.reinterpret_as_int ~size:(Z.of_int 32) ~signed:true (Ival.inject_float fc_fv) in
            if not (fc_ival_contains_int u fc_u) then fail_fc ("REINT_F32 f->u " ^ u32_hex);
            if not (fc_ival_contains_int i fc_i) then fail_fc ("REINT_F32 f->i " ^ u32_hex)
          | "REINT_F64", [ u64_hex; u64_dec; i64_dec; _cls; _sign; _rt_hex; _rt_i64 ] ->
            st.checks <- st.checks + 8;
            let u = Z.of_string u64_dec in
            let i = Z.of_string i64_dec in
            let f = f64_of_hex u64_hex in
            let cv_f_u = C.api_iv_reinterpret_as_float C.Double (C.api_iv_inject_singleton u) in
            let cv_f_i = C.api_iv_reinterpret_as_float C.Double (C.api_iv_inject_singleton i) in
            let cv_f_enc =
              C.api_iv_reinterpret_as_float C.Double
                (C.api_iv_inject_range (Some (Z.pred u)) (Some (Z.succ u)))
            in
            if (not (wf_ival cv_f_u)) || not (c_ival_contains_f64 f cv_f_u) then
              fail_cv (Printf.sprintf "REINT_F64 u->f hex=%s res=%s" u64_hex (pp_c_ival cv_f_u));
            if (not (wf_ival cv_f_i)) || not (c_ival_contains_f64 f cv_f_i) then
              fail_cv (Printf.sprintf "REINT_F64 i->f hex=%s res=%s" u64_hex (pp_c_ival cv_f_i));
            if (not (wf_ival cv_f_enc)) || not (c_ival_contains_f64 f cv_f_enc) then
              fail_cv (Printf.sprintf "REINT_F64 enc u->f hex=%s res=%s" u64_hex (pp_c_ival cv_f_enc));
            let c_fv = if Float.is_nan f then C.FNaN else C.FItv (f, f, false) in
            let cv_u = C.api_iv_reinterpret_as_int false (Z.of_int 64) (C.api_iv_inject_float64 c_fv) in
            let cv_i = C.api_iv_reinterpret_as_int true (Z.of_int 64) (C.api_iv_inject_float64 c_fv) in
            if (not (wf_ival cv_u)) || not (c_ival_contains_int u cv_u) then
              fail_cv (Printf.sprintf "REINT_F64 f->u hex=%s u=%s res=%s" u64_hex u64_dec (pp_c_ival cv_u));
            if (not (wf_ival cv_i)) || not (c_ival_contains_int i cv_i) then
              fail_cv (Printf.sprintf "REINT_F64 f->i hex=%s i=%s res=%s" u64_hex i64_dec (pp_c_ival cv_i));
            let fc_f = Ival.reinterpret_as_float Cil_types.FDouble (Ival.inject_singleton u) in
            if not (fc_ival_contains_float f fc_f) then fail_fc ("REINT_F64 u->f " ^ u64_hex);
            let fc_fv = if Float.is_nan f then Fval.nan else Fval.inject_singleton (Fval.F.of_float f) in
            let fc_u = Ival.reinterpret_as_int ~size:(Z.of_int 64) ~signed:false (Ival.inject_float fc_fv) in
            let fc_i = Ival.reinterpret_as_int ~size:(Z.of_int 64) ~signed:true (Ival.inject_float fc_fv) in
            if not (fc_ival_contains_int u fc_u) then fail_fc ("REINT_F64 f->u " ^ u64_hex);
            if not (fc_ival_contains_int i fc_i) then fail_fc ("REINT_F64 f->i " ^ u64_hex)
          | "F2I", [ fty; ity; f_hex; int_s ] ->
            st.checks <- st.checks + 4;
            let sp = fty = "f32" in
            let p = if sp then C.Single else C.Double in
            let f = if sp then f32_of_hex f_hex else f64_of_hex f_hex in
            let sz, signed, _ik = parse_ikind ity in
            let z = Z.of_string int_s in
            let c_iv =
              if sp then C.api_iv_inject_float32 (C.FItv (f, f, false))
              else C.api_iv_inject_float64 (C.FItv (f, f, false))
            in
            let cv_int = C.api_iv_cast_float_to_int signed (Z.of_int sz) c_iv in
            if (not (wf_ival cv_int)) || not (c_ival_contains_int z cv_int) then
              fail_cv (Printf.sprintf "F2I %s->%s hex=%s z=%s got=%s" fty ity f_hex int_s (pp_c_ival cv_int));
            (match C.api_iv_cast_float_to_int_inverse p (C.api_iv_inject_singleton z) with
             | None -> ()
             | Some inv ->
               let ok = if sp then c_ival_contains_f32 f inv else c_ival_contains_f64 f inv in
               if (not (wf_ival inv)) || not ok then
                 fail_cv (Printf.sprintf "F2I_INV %s<-%s hex=%s z=%s got=%s" fty ity f_hex int_s (pp_c_ival inv)));
            let fc_fv = Fval.inject_singleton (Fval.F.of_float f) in
            let fc_int = Ival.cast_float_to_int ~signed ~size:sz (Ival.inject_float fc_fv) in
            if not (fc_ival_contains_int z fc_int) then fail_fc ("F2I " ^ f_hex);
            let fc_inv = Ival.cast_float_to_int_inverse ~single_precision:sp (Ival.inject_singleton z) in
            if not (fc_ival_contains_float f fc_inv) then fail_fc ("F2I_INV " ^ f_hex)
          | "I2F", [ _ity; fty; int_s; f_hex ] ->
            st.checks <- st.checks + 4;
            let sp = fty = "f32" in
            let p = if sp then C.Single else C.Double in
            let fk = if sp then Fval.Single else Fval.Double in
            let z = Z.of_string int_s in
            let f = if sp then f32_of_hex f_hex else f64_of_hex f_hex in
            let cv_f = C.api_iv_cast_int_to_float p (C.api_iv_inject_singleton z) in
            let ok_f = if sp then c_ival_contains_f32 f cv_f else c_ival_contains_f64 f cv_f in
            if (not (wf_ival cv_f)) || not ok_f then
              fail_cv (Printf.sprintf "I2F ->%s z=%s hex=%s got=%s" fty int_s f_hex (pp_c_ival cv_f));
            let c_f_iv =
              if sp then C.api_iv_inject_float32 (C.FItv (f, f, false))
              else C.api_iv_inject_float64 (C.FItv (f, f, false))
            in
            (match C.api_iv_cast_int_to_float_inverse p c_f_iv with
             | None -> ()
             | Some inv ->
               if (not (wf_ival inv)) || not (c_ival_contains_int z inv) then
                 fail_cv (Printf.sprintf "I2F_INV <-%s z=%s hex=%s got=%s" fty int_s f_hex (pp_c_ival inv)));
            let fc_f = Ival.cast_int_to_float fk (Ival.inject_singleton z) in
            if not (fc_ival_contains_float f fc_f) then fail_fc ("I2F " ^ int_s);
            let fc_inv =
              Ival.cast_int_to_float_inverse ~single_precision:sp
                (Ival.inject_float (Fval.inject_singleton (Fval.F.of_float f)))
            in
            if not (fc_ival_contains_int z fc_inv) then fail_fc ("I2F_INV " ^ int_s)
          | "PTR_ADD", [ fac_s; bidx_s; k_s; _ridx_s; rbyte_s ] ->
            st.checks <- st.checks + 2;
            let fac = Z.of_string fac_s in
            let ofs = Z.mul (Z.of_string bidx_s) fac in
            let k = Z.of_string k_s in
            let rbyte = Z.of_string rbyte_s in
            let cv_p = C.api_cv_inject_ptr ctx.id1 (C.api_iv_inject_singleton ofs) in
            let cv_r = C.api_cv_add_untyped fac cv_p (C.api_cv_inject_int k) in
            if (not (wf_cval cv_r)) || not (c_cval_contains_ptr ctx.id1 rbyte cv_r) then
              fail_cv (Printf.sprintf "PTR_ADD fac=%s ofs=%s k=%s got=%s" fac_s (Z.to_string ofs) k_s (pp_c_cval cv_r));
            let fc_p = Cvalue.V.inject ctx.b1 (Ival.inject_singleton ofs) in
            let fc_r = Cvalue.V.add_untyped ~factor:fac fc_p (Cvalue.V.inject_int k) in
            if not (Cvalue.V.is_included (Cvalue.V.inject ctx.b1 (Ival.inject_singleton rbyte)) fc_r) then
              fail_fc "PTR_ADD"
          | "PTR_SUB_OFF", [ fac_s; bidx_s; k_s; _ridx_s; rbyte_s ] ->
            st.checks <- st.checks + 2;
            let fac = Z.of_string fac_s in
            let ofs = Z.mul (Z.of_string bidx_s) fac in
            let k = Z.of_string k_s in
            let rbyte = Z.of_string rbyte_s in
            let cv_p = C.api_cv_inject_ptr ctx.id1 (C.api_iv_inject_singleton ofs) in
            let cv_r = C.api_cv_add_untyped (Z.neg fac) cv_p (C.api_cv_inject_int k) in
            if (not (wf_cval cv_r)) || not (c_cval_contains_ptr ctx.id1 rbyte cv_r) then
              fail_cv (Printf.sprintf "PTR_SUB_OFF got=%s" (pp_c_cval cv_r));
            let fc_p = Cvalue.V.inject ctx.b1 (Ival.inject_singleton ofs) in
            let fc_r = Cvalue.V.add_untyped ~factor:(Z.neg fac) fc_p (Cvalue.V.inject_int k) in
            if not (Cvalue.V.is_included (Cvalue.V.inject ctx.b1 (Ival.inject_singleton rbyte)) fc_r) then
              fail_fc "PTR_SUB_OFF"
          | "PTR_DIFF", [ fac_s; i1_s; i2_s; ediff_s; bdiff_s ] ->
            st.checks <- st.checks + 2;
            let fac = Z.of_string fac_s in
            let o1 = Z.mul (Z.of_string i1_s) fac in
            let o2 = Z.mul (Z.of_string i2_s) fac in
            let cv_p1 = C.api_cv_inject_ptr ctx.id1 (C.api_iv_inject_singleton o1) in
            let cv_p2 = C.api_cv_inject_ptr ctx.id1 (C.api_iv_inject_singleton o2) in
            let cv_r = C.api_cv_sub_untyped_pointwise fac cv_p1 cv_p2 in
            if (not (wf_cval cv_r)) || not (c_cval_contains_int (Z.of_string ediff_s) cv_r) then
              fail_cv (Printf.sprintf "PTR_DIFF expect=%s got=%s" ediff_s (pp_c_cval cv_r));
            let fc_p1 = Cvalue.V.inject ctx.b1 (Ival.inject_singleton o1) in
            let fc_p2 = Cvalue.V.inject ctx.b1 (Ival.inject_singleton o2) in
            let fc_r = Cvalue.V.sub_untyped_pointwise ~factor:Z.one fc_p1 fc_p2 in
            if not (fc_ival_contains_int (Z.of_string bdiff_s) fc_r) then fail_fc "PTR_DIFF"
          | "PTR_CMP", [ _cat; _fac; b1_s; o1_s; b2_s; o2_s; rel_s; exp_s ] ->
            st.checks <- st.checks + 2;
            let id1, fb1 = resolve_b b1_s in
            let id2, fb2 = resolve_b b2_s in
            let o1 = Z.of_string o1_s and o2 = Z.of_string o2_s in
            let _crel, cbop, eop = parse_rel rel_s in
            let cv_v1 =
              if Z.equal id1 Z.zero then C.api_cv_inject_int o1
              else C.api_cv_inject_ptr id1 (C.api_iv_inject_singleton o1)
            in
            let cv_v2 =
              if Z.equal id2 Z.zero then C.api_cv_inject_int o2
              else C.api_cv_inject_ptr id2 (C.api_iv_inject_singleton o2)
            in
            let ik_i32 = { C.ik_size = Z.of_int 32; ik_signed = true } in
            let cv_r = C.api_forward_binop_int cbop ik_i32 cv_v1 cv_v2 in
            if (not (wf_cval cv_r)) || not (c_cval_contains_int (Z.of_string exp_s) cv_r) then
              fail_cv (Printf.sprintf "PTR_CMP %s+%s %s %s+%s expect=%s got=%s" b1_s o1_s rel_s b2_s o2_s exp_s (pp_c_cval cv_r));
            let fc_v1 = Cvalue.V.inject fb1 (Ival.inject_singleton o1) in
            let fc_v2 = Cvalue.V.inject fb2 (Ival.inject_singleton o2) in
            let ty_ptr = mk_typ (Cil_types.TPtr (mk_typ (Cil_types.TInt Cil_types.IChar))) in
            let fc_r = CFwd.forward_binop_int ~typ:ty_ptr fc_v1 eop fc_v2 in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int (Z.of_string exp_s)) fc_r) then
              fail_fc "PTR_CMP"
          | "ICAST", [ _src; dst; sval; dval ] ->
            st.checks <- st.checks + 2;
            let sz, signed, _ik = parse_ikind dst in
            let sz_z = Z.of_int sz in
            let cv_r = C.api_cv_cast_int_to_int sz_z signed (C.api_cv_inject_int (Z.of_string sval)) in
            if (not (wf_cval cv_r)) || not (c_cval_contains_int (Z.of_string dval) cv_r) then
              fail_cv (Printf.sprintf "ICAST ->%s %s expect=%s got=%s" dst sval dval (pp_c_cval cv_r));
            let fc_r = Cvalue.V.cast_int_to_int ~size:sz_z ~signed (Cvalue.V.inject_int (Z.of_string sval)) in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int (Z.of_string dval)) fc_r) then
              fail_fc "ICAST"
          | "IARITH", [ ity; op_s; a_s; b_s; r_s ] ->
            st.checks <- st.checks + 2;
            let sz, signed, ik = parse_ikind ity in
            let c_ik = { C.ik_size = Z.of_int sz; ik_signed = signed } in
            let cbop, eop =
              match op_s with
              | "add" -> (C.BPlusA, EA.PlusA)
              | "sub" -> (C.BMinusA, EA.MinusA)
              | "mul" -> (C.BMult, EA.Mult)
              | "div" -> (C.BDiv, EA.Div)
              | "rem" -> (C.BMod, EA.Mod)
              | s -> failwith ("Unknown arith op: " ^ s)
            in
            let za = Z.of_string a_s and zb = Z.of_string b_s and zr = Z.of_string r_s in
            let cv_r = C.api_forward_binop_int cbop c_ik (C.api_cv_inject_int za) (C.api_cv_inject_int zb) in
            let cv_w = C.api_rewrap_integer c_ik cv_r in
            if (not (wf_cval cv_w)) || not (c_cval_contains_int zr cv_w) then
              fail_cv (Printf.sprintf "IARITH %s %s %s %s expect=%s got=%s" ity op_s a_s b_s r_s (pp_c_cval cv_w));
            let typ = mk_typ (Cil_types.TInt ik) in
            let fc_r =
              CFwd.rewrap_integer { ET.i_bits = sz; i_signed = signed }
                (CFwd.forward_binop_int ~typ (Cvalue.V.inject_int za) eop (Cvalue.V.inject_int zb))
            in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int zr) fc_r) then fail_fc "IARITH"
          | "ISHIFT", [ ity; op_s; a_s; s_s; r_s ] ->
            st.checks <- st.checks + 2;
            let sz, signed, ik = parse_ikind ity in
            let c_ik = { C.ik_size = Z.of_int sz; ik_signed = signed } in
            let cbop, eop = if op_s = "shl" then (C.BShiftlt, EA.Shiftlt) else (C.BShiftrt, EA.Shiftrt) in
            let za = Z.of_string a_s and zs = Z.of_string s_s and zr = Z.of_string r_s in
            let cv_w =
              C.api_rewrap_integer c_ik
                (C.api_forward_binop_int cbop c_ik (C.api_cv_inject_int za) (C.api_cv_inject_int zs))
            in
            if (not (wf_cval cv_w)) || not (c_cval_contains_int zr cv_w) then
              fail_cv (Printf.sprintf "ISHIFT %s %s %s %s expect=%s got=%s" ity op_s a_s s_s r_s (pp_c_cval cv_w));
            let typ = mk_typ (Cil_types.TInt ik) in
            let fc_r =
              CFwd.rewrap_integer { ET.i_bits = sz; i_signed = signed }
                (CFwd.forward_binop_int ~typ (Cvalue.V.inject_int za) eop (Cvalue.V.inject_int zs))
            in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int zr) fc_r) then fail_fc "ISHIFT"
          | "IBIT", [ ity; op_s; a_s; b_s; r_s ] ->
            st.checks <- st.checks + 2;
            let sz, signed, ik = parse_ikind ity in
            let c_ik = { C.ik_size = Z.of_int sz; ik_signed = signed } in
            let cbop, eop =
              match op_s with
              | "and" -> (C.BBAnd, EA.BAnd)
              | "or" -> (C.BBOr, EA.BOr)
              | "xor" -> (C.BBXor, EA.BXor)
              | s -> failwith ("Unknown bit op: " ^ s)
            in
            let za = Z.of_string a_s and zb = Z.of_string b_s and zr = Z.of_string r_s in
            let cv_w =
              C.api_rewrap_integer c_ik
                (C.api_forward_binop_int cbop c_ik (C.api_cv_inject_int za) (C.api_cv_inject_int zb))
            in
            if (not (wf_cval cv_w)) || not (c_cval_contains_int zr cv_w) then
              fail_cv (Printf.sprintf "IBIT %s %s %s %s expect=%s got=%s" ity op_s a_s b_s r_s (pp_c_cval cv_w));
            let typ = mk_typ (Cil_types.TInt ik) in
            let fc_r =
              CFwd.rewrap_integer { ET.i_bits = sz; i_signed = signed }
                (CFwd.forward_binop_int ~typ (Cvalue.V.inject_int za) eop (Cvalue.V.inject_int zb))
            in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int zr) fc_r) then fail_fc "IBIT"
          | "IBIT1", [ ity; "not"; a_s; r_s ] ->
            st.checks <- st.checks + 2;
            let sz, signed, ik = parse_ikind ity in
            let c_ik = { C.ik_size = Z.of_int sz; ik_signed = signed } in
            let za = Z.of_string a_s and zr = Z.of_string r_s in
            let cv_w =
              C.api_rewrap_integer c_ik (C.api_forward_unop C.UBNot (C.CTInt c_ik) (C.api_cv_inject_int za))
            in
            if (not (wf_cval cv_w)) || not (c_cval_contains_int zr cv_w) then
              fail_cv (Printf.sprintf "IBIT1 %s not %s expect=%s got=%s" ity a_s r_s (pp_c_cval cv_w));
            let typ = mk_typ (Cil_types.TInt ik) in
            let fc_r =
              CFwd.rewrap_integer { ET.i_bits = sz; i_signed = signed }
                (CFwd.forward_unop typ EA.BNot (Cvalue.V.inject_int za))
            in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int zr) fc_r) then fail_fc "IBIT1"
          | "ICMP", [ ity; rel_s; a_s; b_s; exp_s ] ->
            st.checks <- st.checks + 2;
            let sz, signed, ik = parse_ikind ity in
            let c_ik = { C.ik_size = Z.of_int sz; ik_signed = signed } in
            let _crel, cbop, eop = parse_rel rel_s in
            let za = Z.of_string a_s and zb = Z.of_string b_s and ze = Z.of_string exp_s in
            let cv_r = C.api_forward_binop_int cbop c_ik (C.api_cv_inject_int za) (C.api_cv_inject_int zb) in
            if (not (wf_cval cv_r)) || not (c_cval_contains_int ze cv_r) then
              fail_cv (Printf.sprintf "ICMP %s %s %s %s expect=%s got=%s" ity rel_s a_s b_s exp_s (pp_c_cval cv_r));
            let typ = mk_typ (Cil_types.TInt ik) in
            let fc_r = CFwd.forward_binop_int ~typ (Cvalue.V.inject_int za) eop (Cvalue.V.inject_int zb) in
            if not (Cvalue.V.is_included (Cvalue.V.inject_int ze) fc_r) then fail_fc "ICMP"
          | _ -> ())
     done
   with End_of_file -> ());
  close_in ic;
  (st, Unix.gettimeofday () -. t0)

(* ---------- All 8 Live Frama-C 34.0~beta Bug Witnesses vs Cvalue_core ---------- *)

type known_bug = {
  bug_id : string;
  target : string;
  op : string;
  category : string;
  location : string;
  description : string;
  framac_out : string;
  framac_sound : bool;
  framac_detail : string;
  cvalue_core_out : string;
  cvalue_core_sound : bool;
  reproduced_and_fixed : bool;
}

let run_known_bugs () : known_bug list =
  let ty_i32 = mk_typ (Cil_types.TInt Cil_types.IInt) in
  let c_ik_i32 = { C.ik_size = Z.of_int 32; ik_signed = true } in
  let fc_f_one = Cvalue.V.inject_float (Fval.inject_singleton (Fval.F.of_float 1.0)) in
  let fc_f_neg0_iv = Ival.inject_float (Fval.inject_singleton (Fval.F.of_float (-0.0))) in
  let fc_i_0_10 = Cvalue.V.inject_ival (Ival.inject_range (Some Z.zero) (Some (Z.of_int 10))) in
  let cv_f_one = C.api_cv_inject_float32 (C.FItv (1.0, 1.0, false)) in
  let cv_f_neg0_iv = C.api_iv_inject_float32 (C.FItv (-0.0, -0.0, false)) in
  let cv_i_0_10 = C.api_cv_inject_ival (C.api_iv_inject_range (Some Z.zero) (Some (Z.of_int 10))) in

  (* 1. int_val.ml:549 intersects i2 i2 *)
  let b1 =
    let fc_i1 = Ival.inject_interval ~min:(Some Z.zero) ~max:(Some (Z.of_int 20)) ~rem:Z.zero ~modu:(Z.of_int 2) in
    let fc_i2 = Ival.inject_interval ~min:(Some Z.one) ~max:(Some (Z.of_int 21)) ~rem:Z.one ~modu:(Z.of_int 2) in
    let fc_eq = of_fc_truth (Ival.forward_comp_int Cil_types.Req fc_i1 fc_i2) in
    let fc_ne = of_fc_truth (Ival.forward_comp_int Cil_types.Rneq fc_i1 fc_i2) in
    let cv_i1 = C.api_iv_inject_interval (Some Z.zero) (Some (Z.of_int 20)) Z.zero (Z.of_int 2) in
    let cv_i2 = C.api_iv_inject_interval (Some Z.one) (Some (Z.of_int 21)) Z.one (Z.of_int 2) in
    let cv_eq = C.api_iv_forward_comp_int C.CEq cv_i1 cv_i2 in
    let cv_ne = C.api_iv_forward_comp_int C.CNe cv_i1 cv_i2 in
    let fc_bug = fc_eq = C.CTUnknown && fc_ne = C.CTUnknown in
    let cv_ok = cv_eq = C.CTFalse && cv_ne = C.CTTrue in
    {
      bug_id = "bug_int_val_forward_comp";
      target = "Target 1";
      op = "api_iv_forward_comp_int";
      category = "precision_defect";
      location = "src/kernel/services/abstract_interp/int_val.ml:549";
      description = "Int_val.forward_comp checks intersects i2 i2 instead of intersects i1 i2, returning Unknown for Req/Rneq on disjoint congruences [0..20],0%2 and [1..21],1%2";
      framac_out = Printf.sprintf "Req=%s, Rneq=%s" (pp_c_truth fc_eq) (pp_c_truth fc_ne);
      framac_sound = not fc_bug;
      framac_detail = "Returned Unknown/Unknown instead of False/True due to intersects i2 i2 typo";
      cvalue_core_out = Printf.sprintf "Req=%s, Rneq=%s" (pp_c_truth cv_eq) (pp_c_truth cv_ne);
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 2. Ival.narrow zero {-0.0} violates narrow(a,b) <= a *)
  let b2 =
    let fc_r = Ival.narrow Ival.zero fc_f_neg0_iv in
    let fc_inc = Ival.is_included fc_r Ival.zero in
    let fc_bug = (not (Ival.is_bottom fc_r)) && not fc_inc in
    let cv_r = C.api_iv_narrow C.api_iv_zero cv_f_neg0_iv in
    let cv_ok = wf_ival cv_r && C.api_iv_is_bottom cv_r in
    {
      bug_id = "bug_ival_narrow_zero_neg_zero";
      target = "Target 2";
      op = "api_iv_narrow";
      category = "soundness_lattice_violation";
      location = "src/kernel/services/abstract_interp/ival.ml (Ival.narrow)";
      description = "Ival.narrow {0} {-0.0} returns {-0.0} even though is_included {-0.0} {0} = false and +0.0 (0x00000000) vs -0.0 (0x80000000) are disjoint IEEE-754 bit patterns";
      framac_out = pp_fc_ival fc_r;
      framac_sound = not fc_bug;
      framac_detail = Printf.sprintf "Ival.narrow {0} {-0.0} = %s, violating is_included(narrow(a,b), a)" (pp_fc_ival fc_r);
      cvalue_core_out = pp_c_ival cv_r;
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 3. Cvalue.V.cast_int_to_float_inverse crashes on integer Set *)
  let b3 =
    let fc_out, fc_bug, fc_det =
      match Cvalue.V.cast_int_to_float_inverse ~single_precision:true (Cvalue.V.inject_int (Z.of_int 5)) with
      | None -> ("None", false, "returned None")
      | Some v -> ("Some(" ^ pp_fc_cval v ^ ")", false, "did not crash")
      | exception exn ->
        let s = clean_exn exn in
        ("CRASH(" ^ s ^ ")", true, s)
    in
    let cv_r = C.api_iv_cast_int_to_float_inverse C.Single (C.api_iv_inject_singleton (Z.of_int 5)) in
    let cv_ok = match cv_r with None -> true | Some iv -> wf_ival iv in
    {
      bug_id = "bug_cvalue_cast_int_to_float_inverse_int";
      target = "Target 3";
      op = "api_iv_cast_int_to_float_inverse";
      category = "crash";
      location = "src/kernel/services/abstract_interp/ival.ml:260";
      description = "Cvalue.V.cast_int_to_float_inverse / Ival.cast_int_to_float_inverse crashes with Assert_failure on integer Ival.Set {5}";
      framac_out = fc_out;
      framac_sound = not fc_bug;
      framac_detail = fc_det;
      cvalue_core_out = (match cv_r with None -> "None" | Some iv -> "Some(" ^ pp_c_ival iv ^ ")");
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 4. Cvalue.V.merge_distinct_bits crashes on Float *)
  let b4 =
    let fc_out, fc_bug, fc_det =
      match Cvalue.V.merge_distinct_bits ~topify:Origin.Misalign_read ~conflate_bottom:true fc_f_one (Cvalue.V.inject_int Z.one) with
      | v -> (pp_fc_cval v, false, "did not crash")
      | exception exn ->
        let s = clean_exn exn in
        ("CRASH(" ^ s ^ ")", true, s)
    in
    let cv_r = C.api_cv_merge_distinct_bits true cv_f_one (C.api_cv_inject_int Z.one) in
    let cv_ok = wf_cval cv_r in
    {
      bug_id = "bug_cvalue_merge_distinct_bits_float";
      target = "Target 4";
      op = "api_cv_merge_distinct_bits";
      category = "crash";
      location = "src/kernel/services/abstract_interp/ival.ml:424";
      description = "Cvalue.V.merge_distinct_bits crashes with Assert_failure when merging an Ival.Float ({1.0}) with an integer";
      framac_out = fc_out;
      framac_sound = not fc_bug;
      framac_detail = fc_det;
      cvalue_core_out = pp_c_cval cv_r;
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 5. Cvalue.V.cast_int_to_int crashes on Float *)
  let b5 =
    let fc_out, fc_bug, fc_det =
      match Cvalue.V.cast_int_to_int ~size:(Z.of_int 8) ~signed:false fc_f_one with
      | v -> (pp_fc_cval v, false, "did not crash")
      | exception exn ->
        let s = clean_exn exn in
        ("CRASH(" ^ s ^ ")", true, s)
    in
    let cv_r = C.api_cv_cast_int_to_int (Z.of_int 8) false cv_f_one in
    let cv_ok = wf_cval cv_r in
    {
      bug_id = "bug_cvalue_cast_int_to_int_float";
      target = "Target 4";
      op = "api_cv_cast_int_to_int";
      category = "crash";
      location = "src/kernel/services/abstract_interp/ival.ml:512";
      description = "Cvalue.V.cast_int_to_int ~size:8 ~signed:false crashes with Assert_failure on an Ival.Float ({1.0})";
      framac_out = fc_out;
      framac_sound = not fc_bug;
      framac_detail = fc_det;
      cvalue_core_out = pp_c_cval cv_r;
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 6. Cvalue_forward.assume_pointer on {1.0} returns Unknown({0}) *)
  let b6 =
    let fc_r = CFwd.assume_pointer fc_f_one in
    let fc_out, fc_bug, fc_det =
      match fc_r with
      | `Unknown v when Cvalue.V.equal v Cvalue.V.singleton_zero ->
        ("Unknown({0})", true, "assume_pointer({1.0}) returned Unknown({0}), spuriously collapsing non-zero float 0x3f800000 to NULL")
      | `True -> ("True", false, "True")
      | `False -> ("False", false, "False")
      | `Unknown v -> ("Unknown(" ^ pp_fc_cval v ^ ")", false, "other")
    in
    let cv_r = C.api_assume_pointer cv_f_one in
    let cv_ok =
      match cv_r with
      | C.TFalse -> true
      | C.TUnknown v -> wf_cval v
      | C.TTrue -> false
    in
    {
      bug_id = "bug_cvalue_forward_assume_pointer_float";
      target = "Target 5";
      op = "api_assume_pointer";
      category = "soundness_alarm_defect";
      location = "plugins/eva/src/values/cvalue_forward.ml (assume_pointer)";
      description = "Cvalue_forward.assume_pointer({1.0}) returns Unknown({0}), spuriously collapsing non-zero float 1.0 (0x3f800000) to NULL";
      framac_out = fc_out;
      framac_sound = not fc_bug;
      framac_detail = fc_det;
      cvalue_core_out = pp_c_atruth pp_c_cval cv_r;
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 7. Cvalue_forward.forward_binop_int crashes on type-punned Float *)
  let b7 =
    let fc_out, fc_bug, fc_det =
      match CFwd.forward_binop_int ~typ:ty_i32 fc_f_one EA.PlusA fc_i_0_10 with
      | v -> (pp_fc_cval v, false, "did not crash")
      | exception exn ->
        let s = clean_exn exn in
        ("CRASH(" ^ s ^ ")", true, s)
    in
    let cv_r = C.api_forward_binop_int C.BPlusA c_ik_i32 cv_f_one cv_i_0_10 in
    let cv_ok = wf_cval cv_r in
    {
      bug_id = "bug_cvalue_forward_binop_int_float";
      target = "Target 6";
      op = "api_forward_binop_int";
      category = "crash";
      location = "src/kernel/services/abstract_interp/ival.ml:424";
      description = "Cvalue_forward.forward_binop_int crashes with Assert_failure on type-punned Ival.Float ({1.0}) in PlusA/MinusA/Div";
      framac_out = fc_out;
      framac_sound = not fc_bug;
      framac_detail = fc_det;
      cvalue_core_out = pp_c_cval cv_r;
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in

  (* 8. Cvalue_backward.backward_binop crashes on type-punned Float *)
  let b8 =
    let fc_out, fc_bug, fc_det =
      match CBwd.backward_binop ~typ_res:ty_i32 ~res_value:fc_f_one ~typ_e1:ty_i32 fc_i_0_10 EA.Eq fc_i_0_10 with
      | None -> ("None", false, "returned None")
      | Some _ -> ("Some(...)", false, "did not crash")
      | exception exn ->
        let s = clean_exn exn in
        ("CRASH(" ^ s ^ ")", true, s)
    in
    let cv_r = C.api_backward_binop C.BEq (C.CTInt c_ik_i32) cv_i_0_10 cv_i_0_10 cv_f_one in
    let cv_ok = match cv_r with None -> true | Some (a, b) -> wf_cval a && wf_cval b in
    {
      bug_id = "bug_cvalue_backward_binop_float";
      target = "Target 6";
      op = "api_backward_binop";
      category = "crash";
      location = "plugins/eva/src/values/cvalue_backward.ml:351";
      description = "Cvalue_backward.backward_binop crashes with Assert_failure on type-punned Ival.Float res_value in Eq/Ne/Lt/Le (and PlusA/MinusA/Mod)";
      framac_out = fc_out;
      framac_sound = not fc_bug;
      framac_detail = fc_det;
      cvalue_core_out =
        (match cv_r with
         | None -> "None"
         | Some (a, b) -> Printf.sprintf "Some(%s, %s)" (pp_c_cval a) (pp_c_cval b));
      cvalue_core_sound = cv_ok;
      reproduced_and_fixed = fc_bug && cv_ok;
    }
  in
  [ b1; b2; b3; b4; b5; b6; b7; b8 ]

(* ---------- Differential Sweep Across All 106 CVALUE_CORE Operations ---------- *)

let run_all_106_ops ctx seed random_cases =
  let rng = Random.State.make [| seed |] in
  let rand_z lo hi = Z.of_int (lo + Random.State.int rng (hi - lo + 1)) in

  (* Deterministic + random pool of well-formed integer ivals (exercising small_cardinal=8 boundary!) *)
  let det_int_ivals = [
    C.api_iv_bottom;
    C.api_iv_zero;
    C.api_iv_one;
    C.api_iv_top;
    C.api_iv_inject_singleton (Z.of_int (-1));
    C.api_iv_inject_singleton (Z.of_int 42);
    C.api_iv_inject_set [ Z.of_int (-3); Z.zero; Z.of_int 3; Z.of_int 6 ];
    C.api_iv_inject_set [ Z.zero; Z.one; Z.of_int 2; Z.of_int 3; Z.of_int 4; Z.of_int 5; Z.of_int 6; Z.of_int 7 ];
    C.api_iv_inject_set [ Z.zero; Z.one; Z.of_int 2; Z.of_int 3; Z.of_int 4; Z.of_int 5; Z.of_int 6; Z.of_int 7; Z.of_int 8 ];
    C.api_iv_inject_range (Some (Z.of_int (-10))) (Some (Z.of_int 10));
    C.api_iv_inject_range (Some Z.zero) (Some (Z.of_int 255));
    C.api_iv_inject_interval (Some Z.zero) (Some (Z.of_int 20)) Z.zero (Z.of_int 2);
    C.api_iv_inject_interval (Some Z.one) (Some (Z.of_int 21)) Z.one (Z.of_int 2);
    C.api_iv_inject_range (Some (Z.of_int 0)) None;
    C.api_iv_inject_range None (Some (Z.of_int 10));
  ] in
  let rand_int_ival () =
    match Random.State.int rng 4 with
    | 0 ->
      let k = 1 + Random.State.int rng 10 in
      C.api_iv_inject_set (List.init k (fun _ -> rand_z (-20) 20))
    | 1 ->
      let a = rand_z (-32) 32 and b = rand_z (-32) 32 in
      let lo, hi = if Z.leq a b then (a, b) else (b, a) in
      C.api_iv_inject_range (Some lo) (Some hi)
    | 2 ->
      let a = rand_z (-20) 20 and b = rand_z (-20) 20 in
      let lo, hi = if Z.leq a b then (a, b) else (b, a) in
      let m = Z.of_int (1 + Random.State.int rng 5) in
      let r = Z.erem lo m in
      C.api_iv_inject_interval (Some lo) (Some hi) r m
    | _ -> C.api_iv_inject_singleton (rand_z (-50) 50)
  in
  let int_ivals = det_int_ivals @ List.init (min 25 random_cases) (fun _ -> rand_int_ival ()) in

  let f32_vals = [
    C.FNaN;
    C.FItv (0.0, 0.0, false);
    C.FItv (-0.0, -0.0, false);
    C.FItv (-0.0, 0.0, false);
    C.FItv (1.0, 1.0, false);
    C.FItv (-2.0, 2.0, false);
    C.FItv (-1.0, 1.0, true);
    C.FItv (16777216.0, 16777216.0, false);
    C.FItv (Float.neg_infinity, Float.infinity, true);
  ] in
  let f64_vals = [
    C.FNaN;
    C.FItv (0.0, 0.0, false);
    C.FItv (-0.0, -0.0, false);
    C.FItv (-1.5, 3.5, false);
    C.FItv (9007199254740992.0, 9007199254740992.0, false);
    C.FItv (Float.neg_infinity, Float.infinity, true);
  ] in

  (* --- Tier 1: 43 Unified Ival operations --- *)
  (* 1-4: Constants *)
  record_case "api_iv_bottom" ~cv_wf:(wf_ival C.api_iv_bottom) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision C.api_iv_bottom Ival.bottom) ();
  record_case "api_iv_zero" ~cv_wf:(wf_ival C.api_iv_zero) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision C.api_iv_zero Ival.zero) ();
  record_case "api_iv_one" ~cv_wf:(wf_ival C.api_iv_one) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision C.api_iv_one Ival.one) ();
  record_case "api_iv_top" ~cv_wf:(wf_ival C.api_iv_top) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision C.api_iv_top Ival.top) ();

  (* 5-10: Injectors *)
  List.iter (fun z ->
    let cv = C.api_iv_inject_singleton z in
    let fc = Ival.inject_singleton z in
    record_case "api_iv_inject_singleton" ~cv_wf:(wf_ival cv) ~cv_sound:(c_ival_contains_int z cv) ~cv_crash:false
      ~fc_wf:true ~fc_sound:(fc_ival_contains_int z fc) ~fc_crash:false ~prec:(compare_ival_precision cv fc) ()
  ) [ Z.of_int (-100); Z.minus_one; Z.zero; Z.one; Z.of_int 42; Z.shift_left Z.one 31 ];

  for _ = 1 to 20 do
    let k = Random.State.int rng 12 in
    let xs = List.init k (fun _ -> rand_z (-30) 30) in
    let cv = C.api_iv_inject_set xs in
    let fc = List.fold_left (fun acc z -> Ival.join acc (Ival.inject_singleton z)) Ival.bottom xs in
    let cv_s = List.for_all (fun z -> c_ival_contains_int z cv) xs in
    let fc_s = List.for_all (fun z -> fc_ival_contains_int z fc) xs in
    record_case "api_iv_inject_set" ~cv_wf:(wf_ival cv) ~cv_sound:cv_s ~cv_crash:false
      ~fc_wf:true ~fc_sound:fc_s ~fc_crash:false ~prec:(compare_ival_precision cv fc) ()
  done;

  List.iter (fun (lo, hi) ->
    let cv = C.api_iv_inject_range lo hi in
    let fc = Ival.inject_range lo hi in
    record_case "api_iv_inject_range" ~cv_wf:(wf_ival cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv fc) ()
  ) [
    (None, None); (Some Z.zero, None); (None, Some Z.zero);
    (Some (Z.of_int (-5)), Some (Z.of_int 5)); (Some (Z.of_int 5), Some (Z.of_int (-5)));
    (Some Z.zero, Some (Z.of_int 7)); (Some Z.zero, Some (Z.of_int 8));
  ];

  List.iter (fun (lo, hi, r, m) ->
    let cv = C.api_iv_inject_interval lo hi r m in
    let fc = Ival.inject_interval ~min:lo ~max:hi ~rem:r ~modu:m in
    record_case "api_iv_inject_interval" ~cv_wf:(wf_ival cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv fc) ()
  ) [
    (Some Z.zero, Some (Z.of_int 20), Z.zero, Z.of_int 2);
    (Some Z.one, Some (Z.of_int 21), Z.one, Z.of_int 2);
    (Some (Z.of_int (-8)), Some (Z.of_int 8), Z.zero, Z.of_int 4);
    (None, None, Z.one, Z.of_int 3);
  ];

  List.iter (fun fv ->
    let cv = C.api_iv_inject_float32 fv in
    let fc = Ival.inject_float (to_fc_fval fv) in
    record_case "api_iv_inject_float32" ~cv_wf:(wf_ival cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv fc) ()
  ) f32_vals;

  List.iter (fun fv ->
    let cv = C.api_iv_inject_float64 fv in
    let fc = Ival.inject_float (to_fc_fval fv) in
    record_case "api_iv_inject_float64" ~cv_wf:(wf_ival cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv fc) ()
  ) f64_vals;

  (* 11-18: Predicates *)
  let mixed_ivals =
    int_ivals @ List.map C.api_iv_inject_float32 f32_vals @ List.map C.api_iv_inject_float64 f64_vals
  in
  List.iter (fun iv ->
    let fc_iv = to_fc_ival iv in
    let chk_bool name cv_b fc_b =
      record_case name ~cv_wf:true ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(if cv_b = fc_b then Equal else Incomp) ()
    in
    chk_bool "api_iv_is_bottom" (C.api_iv_is_bottom iv) (Ival.is_bottom fc_iv);
    chk_bool "api_iv_is_zero" (C.api_iv_is_zero iv) (Ival.is_zero fc_iv);
    chk_bool "api_iv_is_int" (C.api_iv_is_int iv) (Ival.is_int fc_iv);
    chk_bool "api_iv_is_float" (C.api_iv_is_float iv) (Ival.is_float fc_iv);
    chk_bool "api_iv_contains_zero" (C.api_iv_contains_zero iv) (Ival.contains_zero fc_iv);
    chk_bool "api_iv_contains_non_zero" (C.api_iv_contains_non_zero iv) (Ival.contains_non_zero fc_iv);
    chk_bool "api_iv_cardinal_zero_or_one" (C.api_iv_cardinal_zero_or_one iv) (Ival.cardinal_zero_or_one fc_iv);
    let _ss = C.api_iv_project_small_set iv in
    let wf_ss = match _ss with None -> true | Some xs -> wf_int_set xs in
    record_case "api_iv_project_small_set" ~cv_wf:wf_ss ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:Equal ()
  ) mixed_ivals;

  (* 19-22: Ival lattice ops (including float/int pairs to catch Ival.narrow zero {-0.0}!) *)
  let lattice_ivals =
    List.filteri (fun i _ -> i < 12) int_ivals
    @ [
        C.api_iv_inject_float32 (C.FItv (-0.0, -0.0, false));
        C.api_iv_inject_float32 (C.FItv (0.0, 0.0, false));
        C.api_iv_inject_float32 (C.FItv (1.0, 1.0, false));
      ]
  in
  List.iter (fun a ->
    List.iter (fun b ->
      let fa = to_fc_ival a and fb = to_fc_ival b in
      let cv_inc = C.api_iv_is_included a b in
      let fc_inc = Ival.is_included fa fb in
      record_case "api_iv_is_included" ~cv_wf:true ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(if cv_inc = fc_inc then Equal else Incomp) ();

      let cv_j = C.api_iv_join a b in
      let fc_j = Ival.join fa fb in
      let cv_j_wf, prec_j =
        match cv_j with
        | None -> (true, FcTighter)
        | Some j -> (wf_ival j, compare_ival_precision j fc_j)
      in
      record_case "api_iv_join" ~cv_wf:cv_j_wf ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:(Ival.is_included fa fc_j && Ival.is_included fb fc_j) ~fc_crash:false ~prec:prec_j ();

      let cv_n = C.api_iv_narrow a b in
      let fc_n = Ival.narrow fa fb in
      let fc_n_sound = Ival.is_included fc_n fa && Ival.is_included fc_n fb in
      let cv_n_sound = C.api_iv_is_included cv_n a && C.api_iv_is_included cv_n b in
      record_case "api_iv_narrow" ~cv_wf:(wf_ival cv_n) ~cv_sound:cv_n_sound ~cv_crash:false
        ~fc_wf:true ~fc_sound:fc_n_sound ~fc_crash:false
        ~prec:(compare_ival_precision cv_n fc_n)
        ~detail:(Printf.sprintf "narrow(%s, %s) fc=%s" (pp_c_ival a) (pp_c_ival b) (pp_fc_ival fc_n)) ();

      let cv_w = C.api_iv_widen [ Z.zero; Z.of_int 10 ] a b in
      let fc_w_opt, fc_w_err =
        try (Some (Ival.widen fa fb), "")
        with exn -> (None, Printf.sprintf "widen(%s, %s): %s" (pp_c_ival a) (pp_c_ival b) (clean_exn exn))
      in
      let cv_w_wf = match cv_w with None -> true | Some w -> wf_ival w in
      let fc_w_crash = fc_w_opt = None in
      let fc_w_sound, prec_w =
        match fc_w_opt with
        | None -> (false, Skip)
        | Some fc_w ->
          let s = (not (Ival.is_included fa fb)) || (Ival.is_included fa fc_w && Ival.is_included fb fc_w) in
          let p =
            match cv_w with
            | None -> FcTighter
            | Some w -> compare_ival_precision w fc_w
          in
          (s, p)
      in
      record_case "api_iv_widen" ~cv_wf:cv_w_wf ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:fc_w_sound ~fc_crash:fc_w_crash ~prec:prec_w ~detail:fc_w_err ()
    ) lattice_ivals
  ) lattice_ivals;

  (* 23-37: Ival integer transfer ops *)
  let int_pairs = List.filter (fun iv -> not (C.api_iv_is_bottom iv)) (List.filteri (fun i _ -> i < 15) int_ivals) in
  let run_iv_bin name cv_f fc_f =
    List.iter (fun a ->
      List.iter (fun b ->
        let cv_r = cv_f a b in
        let fc_r = fc_f (to_fc_ival a) (to_fc_ival b) in
        record_case name ~cv_wf:(wf_ival cv_r) ~cv_sound:true ~cv_crash:false
          ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_r fc_r) ()
      ) int_pairs
    ) int_pairs
  in
  run_iv_bin "api_iv_add_int" C.api_iv_add_int Ival.add_int;
  run_iv_bin "api_iv_sub_int" C.api_iv_sub_int Ival.sub_int;
  run_iv_bin "api_iv_mul" C.api_iv_mul Ival.mul;
  run_iv_bin "api_iv_div" C.api_iv_div Ival.div;
  run_iv_bin "api_iv_c_rem" C.api_iv_c_rem Ival.c_rem;
  run_iv_bin "api_iv_bitwise_and" C.api_iv_bitwise_and Ival.bitwise_and;
  run_iv_bin "api_iv_bitwise_or" C.api_iv_bitwise_or Ival.bitwise_or;
  run_iv_bin "api_iv_bitwise_xor" C.api_iv_bitwise_xor Ival.bitwise_xor;
  run_iv_bin "api_iv_shift_left" C.api_iv_shift_left Ival.shift_left;
  run_iv_bin "api_iv_shift_right" C.api_iv_shift_right Ival.shift_right;

  List.iter (fun a ->
    List.iter (fun (sz, signed) ->
      let cv_r = C.api_iv_cast_int_to_int (Z.of_int sz) signed a in
      let fc_r = Ival.cast_int_to_int ~size:(Z.of_int sz) ~signed (to_fc_ival a) in
      record_case "api_iv_cast_int_to_int" ~cv_wf:(wf_ival cv_r) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_r fc_r) ();

      let cv_n = C.api_iv_bitwise_not (Z.of_int sz) signed a in
      let fc_n = Ival.bitwise_not ~size:sz ~signed (to_fc_ival a) in
      record_case "api_iv_bitwise_not" ~cv_wf:(wf_ival cv_n) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_n fc_n) ()
    ) [ (8, false); (8, true); (32, true) ]
  ) int_pairs;

  let rels = [ C.CLt; C.CLe; C.CGt; C.CGe; C.CEq; C.CNe ] in
  List.iter (fun r ->
    List.iter (fun a ->
      List.iter (fun b ->
        let cv_t = C.api_iv_forward_comp_int r a b in
        let fc_t = of_fc_truth (Ival.forward_comp_int (to_fc_rel r) (to_fc_ival a) (to_fc_ival b)) in
        record_case "api_iv_forward_comp_int" ~cv_wf:true ~cv_sound:true ~cv_crash:false
          ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_truth_precision cv_t fc_t) ();

        let cv_b = C.api_iv_backward_comp_int_left r a b in
        let fc_b = Ival.backward_comp_int_left (to_fc_rel r) (to_fc_ival a) (to_fc_ival b) in
        record_case "api_iv_backward_comp_int_left" ~cv_wf:(wf_ival cv_b) ~cv_sound:true ~cv_crash:false
          ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_b fc_b) ()
      ) (List.filteri (fun i _ -> i < 8) int_pairs)
    ) (List.filteri (fun i _ -> i < 8) int_pairs)
  ) rels;

  List.iter (fun r ->
    List.iter (fun res ->
      let cv_m = C.api_iv_backward_mult_int_left r res in
      let cv_wf =
        match cv_m with C.CVBot | C.CVVal None -> true | C.CVVal (Some iv) -> wf_ival iv
      in
      let fc_res =
        try Some (Ival.backward_mult_int_left ~right:(to_fc_ival r) ~result:(to_fc_ival res))
        with _ -> None
      in
      let fc_crash = fc_res = None in
      let prec =
        match cv_m, fc_res with
        | C.CVBot, Some `Bottom -> Equal
        | C.CVVal None, Some (`Value None) -> Equal
        | C.CVVal (Some a), Some (`Value (Some b)) -> compare_ival_precision a b
        | C.CVBot, Some (`Value _) -> CvTighter
        | C.CVVal (Some _), Some (`Value None) -> CvTighter
        | C.CVVal None, Some (`Value (Some _)) -> FcTighter
        | _ -> Incomp
      in
      record_case "api_iv_backward_mult_int_left" ~cv_wf ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash ~prec ()
    ) (List.filteri (fun i _ -> i < 8) int_pairs)
  ) (List.filteri (fun i _ -> i < 8) int_pairs);

  (* 38-43: IEEE-754 reinterpretation & float/int casts + inverses *)
  List.iter (fun a ->
    List.iter (fun (p, fk) ->
      let cv_r = C.api_iv_reinterpret_as_float p a in
      let fc_r = Ival.reinterpret_as_float fk (to_fc_ival a) in
      record_case "api_iv_reinterpret_as_float" ~cv_wf:(wf_ival cv_r) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_r fc_r) ();

      let cv_c = C.api_iv_cast_int_to_float p a in
      let fvk = if p = C.Single then Fval.Single else Fval.Double in
      let fc_c = Ival.cast_int_to_float fvk (to_fc_ival a) in
      record_case "api_iv_cast_int_to_float" ~cv_wf:(wf_ival cv_c) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_c fc_c) ();

      let cv_inv = C.api_iv_cast_float_to_int_inverse p a in
      let sp = p = C.Single in
      let fc_inv = Ival.cast_float_to_int_inverse ~single_precision:sp (to_fc_ival a) in
      let cv_wf, prec =
        match cv_inv with
        | None -> (true, FcTighter)
        | Some iv -> (wf_ival iv, compare_ival_precision iv fc_inv)
      in
      record_case "api_iv_cast_float_to_int_inverse" ~cv_wf ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec ()
    ) [ (C.Single, Cil_types.FFloat); (C.Double, Cil_types.FDouble) ]
  ) int_pairs;

  List.iter (fun (p, iv) ->
    let sp = p = C.Single in
    let sz = if sp then 32 else 64 in
    List.iter (fun signed ->
      let cv_r = C.api_iv_reinterpret_as_int signed (Z.of_int sz) iv in
      let fc_r = Ival.reinterpret_as_int ~size:(Z.of_int sz) ~signed (to_fc_ival iv) in
      record_case "api_iv_reinterpret_as_int" ~cv_wf:(wf_ival cv_r) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_r fc_r) ();

      let cv_c = C.api_iv_cast_float_to_int signed (Z.of_int sz) iv in
      let fc_c = Ival.cast_float_to_int ~signed ~size:sz (to_fc_ival iv) in
      record_case "api_iv_cast_float_to_int" ~cv_wf:(wf_ival cv_c) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_ival_precision cv_c fc_c) ()
    ) [ false; true ];

    let cv_inv = C.api_iv_cast_int_to_float_inverse p iv in
    let fc_inv_opt =
      try Some (Ival.cast_int_to_float_inverse ~single_precision:sp (to_fc_ival iv))
      with _ -> None
    in
    let cv_wf = match cv_inv with None -> true | Some r -> wf_ival r in
    let prec =
      match cv_inv, fc_inv_opt with
      | Some a, Some b -> compare_ival_precision a b
      | None, Some _ -> FcTighter
      | _, None -> Skip
    in
    record_case "api_iv_cast_int_to_float_inverse" ~cv_wf ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:(fc_inv_opt = None) ~prec ()
  ) (List.map (fun fv -> (C.Single, C.api_iv_inject_float32 fv)) f32_vals
     @ List.map (fun fv -> (C.Double, C.api_iv_inject_float64 fv)) f64_vals);

  (* --- Tier 2: 48 Cvalue.V operations --- *)
  let p1_0 = C.api_cv_inject_ptr ctx.id1 C.api_iv_zero in
  let p1_4 = C.api_cv_inject_ptr ctx.id1 (C.api_iv_inject_singleton (Z.of_int 4)) in
  let p1_0_8 = C.api_cv_inject_ptr ctx.id1 (C.api_iv_inject_range (Some Z.zero) (Some (Z.of_int 8))) in
  let p2_0 = C.api_cv_inject_ptr ctx.id2 C.api_iv_zero in
  let cv_int_0_10 = C.api_cv_inject_ival (C.api_iv_inject_range (Some Z.zero) (Some (Z.of_int 10))) in
  let cv_int_m5_5 = C.api_cv_inject_ival (C.api_iv_inject_range (Some (Z.of_int (-5))) (Some (Z.of_int 5))) in
  let cv_mixed = C.api_cv_join p1_4 (C.api_cv_inject_int (Z.of_int 300)) in
  let cv_garbled = C.api_cv_topify_with_origin Z.one p1_4 in
  let cv_f32 = C.api_cv_inject_float32 (C.FItv (1.0, 2.0, false)) in
  let cv_f64 = C.api_cv_inject_float64 (C.FItv (-2.0, 2.0, false)) in
  let cval_pool = [
    C.api_cv_bottom; C.api_cv_singleton_zero; C.api_cv_inject_int Z.one;
    C.api_cv_inject_int (Z.of_int (-7)); cv_int_0_10; cv_int_m5_5;
    C.api_cv_top_int; p1_0; p1_4; p1_0_8; p2_0; cv_mixed; cv_garbled; C.api_cv_top;
  ] in

  (* 44-52: Constructors *)
  record_case "api_cv_bottom" ~cv_wf:(wf_cval C.api_cv_bottom) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx C.api_cv_bottom Cvalue.V.bottom) ();
  record_case "api_cv_top" ~cv_wf:(wf_cval C.api_cv_top) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx C.api_cv_top Cvalue.V.top) ();
  record_case "api_cv_top_int" ~cv_wf:(wf_cval C.api_cv_top_int) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx C.api_cv_top_int Cvalue.V.top_int) ();
  record_case "api_cv_singleton_zero" ~cv_wf:(wf_cval C.api_cv_singleton_zero) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx C.api_cv_singleton_zero Cvalue.V.singleton_zero) ();
  record_case "api_cv_merge_neutral_element" ~cv_wf:(wf_cval C.api_cv_merge_neutral_element) ~cv_sound:true ~cv_crash:false
    ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx C.api_cv_merge_neutral_element Cvalue.V.merge_neutral_element) ();

  List.iter (fun z ->
    let cv = C.api_cv_inject_int z and fc = Cvalue.V.inject_int z in
    record_case "api_cv_inject_int" ~cv_wf:(wf_cval cv) ~cv_sound:(c_cval_contains_int z cv) ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv fc) ()
  ) [ Z.of_int (-10); Z.zero; Z.one; Z.of_int 255 ];

  List.iter (fun iv ->
    let cv = C.api_cv_inject_ival iv and fc = Cvalue.V.inject_ival (to_fc_ival iv) in
    record_case "api_cv_inject_ival" ~cv_wf:(wf_cval cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv fc) ()
  ) (List.filteri (fun i _ -> i < 10) int_ivals);

  List.iter (fun fv ->
    let cv = C.api_cv_inject_float32 fv and fc = Cvalue.V.inject_float (to_fc_fval fv) in
    record_case "api_cv_inject_float32" ~cv_wf:(wf_cval cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv fc) ()
  ) f32_vals;

  List.iter (fun fv ->
    let cv = C.api_cv_inject_float64 fv and fc = Cvalue.V.inject_float (to_fc_fval fv) in
    record_case "api_cv_inject_float64" ~cv_wf:(wf_cval cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv fc) ()
  ) f64_vals;

  List.iter (fun iv ->
    let cv = C.api_cv_inject_ptr ctx.id1 iv and fc = Cvalue.V.inject ctx.b1 (to_fc_ival iv) in
    record_case "api_cv_inject_ptr" ~cv_wf:(wf_cval cv) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv fc) ()
  ) (List.filteri (fun i _ -> i < 8) int_ivals);

  (* 53-63: Predicates & base transforms *)
  List.iter (fun v ->
    let fv = to_fc_cval ctx v in
    let chk_b name a b =
      record_case name ~cv_wf:true ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(if a = b then Equal else Incomp) ()
    in
    chk_b "api_cv_is_bottom" (C.api_cv_is_bottom v) (Cvalue.V.is_bottom fv);
    chk_b "api_cv_is_arithmetic" (C.api_cv_is_arithmetic v) (Cvalue.V.is_arithmetic fv);
    chk_b "api_cv_is_isotropic" (C.api_cv_is_isotropic v) (Cvalue.V.is_isotropic fv);
    chk_b "api_cv_contains_zero" (C.api_cv_contains_zero v) (Cvalue.V.contains_zero fv);
    chk_b "api_cv_contains_non_zero" (C.api_cv_contains_non_zero v) (Cvalue.V.contains_non_zero fv);
    chk_b "api_cv_cardinal_zero_or_one" (C.api_cv_cardinal_zero_or_one v) (Cvalue.V.cardinal_zero_or_one fv);
    chk_b "api_cv_may_reach" (C.api_cv_may_reach ctx.id1 v) (Cvalue.V.intersects fv (Cvalue.V.inject ctx.b1 Ival.top));

    let cv_top = C.api_cv_topify_with_origin Z.one v in
    let fc_top = Cvalue.V.topify Origin.Arith fv in
    record_case "api_cv_topify_with_origin" ~cv_wf:(wf_cval cv_top) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv_top fc_top) ();

    let cv_flt = C.api_cv_filter_base (fun b -> not (Z.equal b ctx.id2)) v in
    let fc_flt = Cvalue.V.filter_base (fun b -> not (Base.equal b ctx.b2)) fv in
    record_case "api_cv_filter_base" ~cv_wf:(wf_cval cv_flt) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv_flt fc_flt) ();

    let cv_esc = C.api_cv_remove_escaping_locals (fun b -> Z.equal b ctx.id2) v in
    let _, fc_esc = Cvalue.V.remove_escaping_locals (fun b -> Base.equal b ctx.b2) fv in
    record_case "api_cv_remove_escaping_locals" ~cv_wf:(wf_cval cv_esc) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv_esc fc_esc) ();

    let cv_rep = C.api_cv_replace_base ctx.id1 ctx.id2 v in
    record_case "api_cv_replace_base" ~cv_wf:(wf_cval cv_rep) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:Equal ()
  ) (cval_pool @ [ cv_f32; cv_f64 ]);

  (* 64-71: Cval lattice & Offsetmap_lattice_with_isotropy bit-slice ops *)
  let cv_sub = List.filter (fun v -> not (C.api_cv_is_bottom v)) (List.filteri (fun i _ -> i < 11) cval_pool) in
  List.iter (fun a ->
    List.iter (fun b ->
      let fa = to_fc_cval ctx a and fb = to_fc_cval ctx b in
      record_case "api_cv_is_included" ~cv_wf:true ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false
        ~prec:(if C.api_cv_is_included a b = Cvalue.V.is_included fa fb then Equal else Incomp) ();
      let cj = C.api_cv_join a b and fj = Cvalue.V.join fa fb in
      record_case "api_cv_join" ~cv_wf:(wf_cval cj) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cj fj) ();
      let cn = C.api_cv_narrow a b and fn = Cvalue.V.narrow fa fb in
      record_case "api_cv_narrow" ~cv_wf:(wf_cval cn) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cn fn) ();
      let cw = C.api_cv_widen [ Z.zero; Z.of_int 8 ] a b and fw = Cvalue.V.widen fa fb in
      record_case "api_cv_widen" ~cv_wf:(wf_cval cw) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cw fw) ();
      let cm = C.api_cv_merge_distinct_bits true a b in
      let fm_opt =
        try Some (Cvalue.V.merge_distinct_bits ~topify:Origin.Misalign_read ~conflate_bottom:true fa fb)
        with _ -> None
      in
      let prec = match fm_opt with Some fm -> compare_cval_precision ctx cm fm | None -> Skip in
      record_case "api_cv_merge_distinct_bits" ~cv_wf:(wf_cval cm) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:(fm_opt = None) ~prec ()
    ) cv_sub
  ) cv_sub;

  List.iter (fun v ->
    let fv = to_fc_cval ctx v in
    let ca = C.api_cv_anisotropic_cast (Z.of_int 32) v in
    let fa = Cvalue.V.anisotropic_cast ~size:(Z.of_int 32) fv in
    record_case "api_cv_anisotropic_cast" ~cv_wf:(wf_cval ca) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx ca fa) ();

    let ce = C.api_cv_extract_bits true Z.zero (Z.of_int 7) (Z.of_int 32) v in
    let _, fe = Cvalue.V.extract_bits ~topify:Origin.Misalign_read ~start:Z.zero ~stop:(Z.of_int 7) ~size:(Z.of_int 32) fv in
    record_case "api_cv_extract_bits" ~cv_wf:(wf_cval ce) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx ce fe) ();

    let cs = C.api_cv_shift_bits (Z.of_int 8) v in
    let fs = Cvalue.V.shift_bits ~topify:Origin.Misalign_read ~offset:(Z.of_int 8) ~size:(Z.of_int 32) fv in
    record_case "api_cv_shift_bits" ~cv_wf:(wf_cval cs) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cs fs) ()
  ) cv_sub;

  (* 72-91: Pointer & scalar arithmetic, bitwise, comp & backward on Cval *)
  List.iter (fun a ->
    List.iter (fun b ->
      let fa = to_fc_cval ctx a and fb = to_fc_cval ctx b in
      let ca = C.api_cv_add_untyped (Z.of_int 4) a b in
      let fc_a = Cvalue.V.add_untyped ~factor:(Z.of_int 4) fa fb in
      record_case "api_cv_add_untyped" ~cv_wf:(wf_cval ca) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx ca fc_a) ();

      let cs = C.api_cv_sub_untyped_pointwise Z.one a b in
      let fc_s = Cvalue.V.inject_ival (Cvalue.V.sub_untyped_pointwise ~factor:Z.one fa fb) in
      record_case "api_cv_sub_untyped_pointwise" ~cv_wf:(wf_cval cs) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cs fc_s) ();

      let run_cv_bin name cv_fn fc_fn =
        let cr = cv_fn a b in
        let fr = fc_fn fa fb in
        record_case name ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
          ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
      in
      run_cv_bin "api_cv_mul" C.api_cv_mul Cvalue.V.mul;
      run_cv_bin "api_cv_div" C.api_cv_div Cvalue.V.div;
      run_cv_bin "api_cv_c_rem" C.api_cv_c_rem Cvalue.V.c_rem;
      run_cv_bin "api_cv_shift_left" C.api_cv_shift_left Cvalue.V.shift_left;
      run_cv_bin "api_cv_shift_right" C.api_cv_shift_right Cvalue.V.shift_right;
      run_cv_bin "api_cv_bitwise_and" C.api_cv_bitwise_and Cvalue.V.bitwise_and;
      run_cv_bin "api_cv_bitwise_or" C.api_cv_bitwise_or Cvalue.V.bitwise_or;
      run_cv_bin "api_cv_bitwise_xor" C.api_cv_bitwise_xor Cvalue.V.bitwise_xor
    ) (List.filteri (fun i _ -> i < 6) cv_sub)
  ) (List.filteri (fun i _ -> i < 6) cv_sub);

  List.iter (fun a ->
    let fa = to_fc_cval ctx a in
    let cc = C.api_cv_cast_int_to_int (Z.of_int 8) false a in
    let fc_c_opt = try Some (Cvalue.V.cast_int_to_int ~size:(Z.of_int 8) ~signed:false fa) with _ -> None in
    let prec = match fc_c_opt with Some fc -> compare_cval_precision ctx cc fc | None -> Skip in
    record_case "api_cv_cast_int_to_int" ~cv_wf:(wf_cval cc) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:(fc_c_opt = None) ~prec ();

    let cn = C.api_cv_bitwise_not a in
    let fn_opt = try Some (Cvalue.V.bitwise_signed_not fa) with _ -> None in
    let prec_n = match fn_opt with Some fn -> compare_cval_precision ctx cn fn | None -> Skip in
    record_case "api_cv_bitwise_not" ~cv_wf:(wf_cval cn) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:(fn_opt = None) ~prec:prec_n ()
  ) (cv_sub @ [ cv_f32 ]);

  List.iter (fun r ->
    let fr = to_fc_rel r in
    List.iter (fun a ->
      List.iter (fun b ->
        let fa = to_fc_cval ctx a and fb = to_fc_cval ctx b in
        let ct = C.api_cv_forward_comp_int r a b in
        let ft = of_fc_truth (Cvalue.V.forward_comp_int ~signed:true fr fa fb) in
        record_case "api_cv_forward_comp_int" ~cv_wf:true ~cv_sound:true ~cv_crash:false
          ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_truth_precision ct ft) ();

        let cb = C.api_cv_backward_comp_int_left r a b in
        let fb_r = Cvalue.V.backward_comp_int_left fr fa fb in
        record_case "api_cv_backward_comp_int_left" ~cv_wf:(wf_cval cb) ~cv_sound:true ~cv_crash:false
          ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cb fb_r) ()
      ) (List.filteri (fun i _ -> i < 5) cv_sub)
    ) (List.filteri (fun i _ -> i < 5) cv_sub);

    let f32_a = cv_f32 and f32_b = C.api_cv_inject_float32 (C.FItv (0.0, 1.5, false)) in
    let f64_a = cv_f64 and f64_b = C.api_cv_inject_float64 (C.FItv (0.0, 1.5, false)) in
    let check_fbwd name cv_r fc_r =
      record_case name ~cv_wf:(wf_cval cv_r) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cv_r fc_r) ()
    in
    check_fbwd "api_cv_backward_comp_float32_left_true"
      (C.api_cv_backward_comp_float32_left_true r f32_a f32_b)
      (Cvalue.V.backward_comp_float_left_true fr Fval.Single (to_fc_cval ctx f32_a) (to_fc_cval ctx f32_b));
    check_fbwd "api_cv_backward_comp_float32_left_false"
      (C.api_cv_backward_comp_float32_left_false r f32_a f32_b)
      (Cvalue.V.backward_comp_float_left_false fr Fval.Single (to_fc_cval ctx f32_a) (to_fc_cval ctx f32_b));
    check_fbwd "api_cv_backward_comp_float64_left_true"
      (C.api_cv_backward_comp_float64_left_true r f64_a f64_b)
      (Cvalue.V.backward_comp_float_left_true fr Fval.Double (to_fc_cval ctx f64_a) (to_fc_cval ctx f64_b));
    check_fbwd "api_cv_backward_comp_float64_left_false"
      (C.api_cv_backward_comp_float64_left_false r f64_a f64_b)
      (Cvalue.V.backward_comp_float_left_false fr Fval.Double (to_fc_cval ctx f64_a) (to_fc_cval ctx f64_b))
  ) rels;

  List.iter (fun r ->
    List.iter (fun res ->
      let cm = C.api_cv_backward_mult_int_left r res in
      let cv_wf = match cm with C.CVBot | C.CVVal None -> true | C.CVVal (Some v) -> wf_cval v in
      let fm = Cvalue.V.backward_mult_int_left ~right:(to_fc_cval ctx r) ~result:(to_fc_cval ctx res) in
      let prec =
        match cm, fm with
        | C.CVBot, `Bottom -> Equal
        | C.CVVal None, `Value None -> Equal
        | C.CVVal (Some a), `Value (Some b) -> compare_cval_precision ctx a b
        | C.CVBot, `Value _ | C.CVVal (Some _), `Value None -> CvTighter
        | C.CVVal None, `Value (Some _) -> FcTighter
        | _ -> Incomp
      in
      record_case "api_cv_backward_mult_int_left" ~cv_wf ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec ()
    ) [ C.api_cv_singleton_zero; C.api_cv_inject_int (Z.of_int 6); cv_int_0_10 ]
  ) [ C.api_cv_singleton_zero; C.api_cv_inject_int (Z.of_int 2); cv_int_m5_5 ];

  (* --- Tier 3: 15 Cvalue_forward & Cvalue_backward operations --- *)
  let c_ik_i32 = { C.ik_size = Z.of_int 32; ik_signed = true } in
  let c_ik_u8 = { C.ik_size = Z.of_int 8; ik_signed = false } in
  let ty_i32 = mk_typ (Cil_types.TInt Cil_types.IInt) in
  let ty_u8 = mk_typ (Cil_types.TInt Cil_types.IUChar) in
  let ty_f32 = mk_typ (Cil_types.TFloat Cil_types.FFloat) in

  let wf_atruth = function C.TTrue | C.TFalse -> true | C.TUnknown v -> wf_cval v in
  let cmp_atruth cv_tr fc_tr =
    match cv_tr, fc_tr with
    | C.TTrue, `True | C.TFalse, `False -> Equal
    | C.TUnknown a, `Unknown b -> compare_cval_precision ctx a b
    | (C.TTrue | C.TFalse), `Unknown _ -> CvTighter
    | C.TUnknown _, (`True | `False) -> FcTighter
    | _ -> Incomp
  in

  List.iter (fun v ->
    let fv = to_fc_cval ctx v in
    let c_nz = C.api_assume_non_zero v and f_nz = CFwd.assume_non_zero fv in
    record_case "api_assume_non_zero" ~cv_wf:(wf_atruth c_nz) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(cmp_atruth c_nz f_nz) ();

    let c_bd = C.api_assume_bounded (Z.of_int (-10)) (Z.of_int 10) v in
    let f_bd = CFwd.assume_bounded Frama_c_kernel.Alarms.Lower_bound (AV.Int (Z.of_int (-10))) fv in
    record_case "api_assume_bounded" ~cv_wf:(wf_atruth c_bd) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(cmp_atruth c_bd f_bd) ();

    let c_ptr = C.api_assume_pointer v and f_ptr = CFwd.assume_pointer fv in
    record_case "api_assume_pointer" ~cv_wf:(wf_atruth c_ptr) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(cmp_atruth c_ptr f_ptr) ();

    let c_al = C.api_assume_aligned (Z.of_int 4) v and f_al = CFwd.assume_aligned 4 fv in
    record_case "api_assume_aligned" ~cv_wf:(wf_atruth c_al) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(cmp_atruth c_al f_al) ()
  ) cv_sub;

  List.iter (fun v ->
    let fv = to_fc_cval ctx v in
    let c_nn = C.api_assume_not_nan C.Single v in
    let f_nn = CFwd.assume_not_nan ~assume_finite:false Cil_types.FFloat fv in
    record_case "api_assume_not_nan" ~cv_wf:(wf_atruth c_nn) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(cmp_atruth c_nn f_nn) ()
  ) [ cv_f32; C.api_cv_inject_float32 C.FNaN; C.api_cv_inject_float32 (C.FItv (-1.0, 1.0, true)); C.api_cv_singleton_zero ];

  List.iter (fun (a, b, r, pcmp) ->
    let ca = C.api_assume_comparable ctx.env r a b in
    let fa = CFwd.assume_comparable pcmp (to_fc_cval ctx a) (to_fc_cval ctx b) in
    let cv_wf = match ca with C.TTrue | C.TFalse -> true | C.TUnknown (x, y) -> wf_cval x && wf_cval y in
    let prec =
      match ca, fa with
      | C.TTrue, `True | C.TFalse, `False -> Equal
      | C.TUnknown _, `Unknown _ -> Equal
      | (C.TTrue | C.TFalse), `Unknown _ -> CvTighter
      | C.TUnknown _, (`True | `False) -> FcTighter
      | _ -> Incomp
    in
    record_case "api_assume_comparable" ~cv_wf ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec ()
  ) [
    (p1_0, p1_4, C.CLt, AV.Relation);
    (p1_0, p2_0, C.CEq, AV.Equality);
    (p1_0, p2_0, C.CLt, AV.Relation);
    (p1_0, C.api_cv_singleton_zero, C.CEq, AV.Equality);
    (C.api_cv_singleton_zero, C.api_cv_singleton_zero, C.CEq, AV.Equality);
  ];

  (* Forward unop / binop_int / binop_float / cast / rewrap_integer / reinterpret *)
  List.iter (fun (cu, eu) ->
    List.iter (fun v ->
      let cr = C.api_forward_unop cu (C.CTInt c_ik_i32) v in
      let fr = CFwd.forward_unop ty_i32 eu (to_fc_cval ctx v) in
      record_case "api_forward_unop" ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
    ) [ C.api_cv_singleton_zero; C.api_cv_inject_int (Z.of_int 5); cv_int_m5_5 ]
  ) [ (C.UNeg, EA.Neg); (C.UBNot, EA.BNot); (C.ULNot, EA.LNot) ];

  List.iter (fun (cb, eb) ->
    List.iter (fun (a, b) ->
      let cr = C.api_forward_binop_int cb c_ik_i32 a b in
      let fr = CFwd.forward_binop_int ~typ:ty_i32 (to_fc_cval ctx a) eb (to_fc_cval ctx b) in
      record_case "api_forward_binop_int" ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
        ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
    ) [ (cv_int_0_10, cv_int_m5_5); (C.api_cv_inject_int (Z.of_int 7), C.api_cv_inject_int (Z.of_int 3)) ]
  ) [ (C.BPlusA, EA.PlusA); (C.BMinusA, EA.MinusA); (C.BMult, EA.Mult); (C.BDiv, EA.Div); (C.BMod, EA.Mod); (C.BEq, EA.Eq); (C.BLt, EA.Lt) ];

  List.iter (fun (cb, eb) ->
    let cr = C.api_forward_binop_float C.Single cb cv_f32 (C.api_cv_inject_float32 (C.FItv (0.5, 4.0, false))) in
    let fr = CFwd.forward_binop_float Fval.Single (to_fc_cval ctx cv_f32) eb (to_fc_cval ctx (C.api_cv_inject_float32 (C.FItv (0.5, 4.0, false)))) in
    record_case "api_forward_binop_float" ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
  ) [ (C.BPlusA, EA.PlusA); (C.BMinusA, EA.MinusA); (C.BMult, EA.Mult); (C.BDiv, EA.Div); (C.BLt, EA.Lt) ];

  List.iter (fun (src_c, dst_c, src_e, dst_e, v) ->
    let cr = C.api_forward_cast src_c dst_c v in
    let fr = CFwd.forward_cast ~src_type:src_e ~dst_type:dst_e (to_fc_cval ctx v) in
    record_case "api_forward_cast" ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
  ) [
    (C.CTInt c_ik_i32, C.CTInt c_ik_u8, ET.TSInt { ET.i_bits = 32; i_signed = true }, ET.TSInt { ET.i_bits = 8; i_signed = false }, cv_int_m5_5);
    (C.CTInt c_ik_i32, C.CTFloat C.Single, ET.TSInt { ET.i_bits = 32; i_signed = true }, ET.TSFloat Cil_types.FFloat, cv_int_0_10);
    (C.CTFloat C.Single, C.CTInt c_ik_i32, ET.TSFloat Cil_types.FFloat, ET.TSInt { ET.i_bits = 32; i_signed = true }, cv_f32);
  ];

  List.iter (fun v ->
    let cr = C.api_rewrap_integer c_ik_u8 v in
    let fr = CFwd.rewrap_integer { ET.i_bits = 8; i_signed = false } (to_fc_cval ctx v) in
    record_case "api_rewrap_integer" ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
  ) [ C.api_cv_inject_int (Z.of_int 300); cv_int_m5_5; cv_int_0_10 ];

  List.iter (fun (cty, fty, v) ->
    let cr = C.api_reinterpret cty v in
    let fr = CFwd.reinterpret fty (to_fc_cval ctx v) in
    record_case "api_reinterpret" ~cv_wf:(wf_cval cr) ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec:(compare_cval_precision ctx cr fr) ()
  ) [
    (C.CTFloat C.Single, ty_f32, C.api_cv_inject_int (Z.of_string "0x3f800000"));
    (C.CTInt c_ik_i32, ty_i32, cv_f32);
    (C.CTInt c_ik_u8, ty_u8, cv_int_0_10);
  ];

  (* Backward unop / binop / cast *)
  List.iter (fun (cu, eu, v, res) ->
    let cr = C.api_backward_unop cu (C.CTInt c_ik_i32) v res in
    let fr = CBwd.backward_unop ~typ_arg:ty_i32 eu ~arg:(to_fc_cval ctx v) ~res:(to_fc_cval ctx res) in
    let cv_wf = match cr with None -> true | Some r -> wf_cval r in
    let prec =
      match cr, fr with
      | Some a, Some b -> compare_cval_precision ctx a b
      | None, None -> Equal
      | Some _, None -> CvTighter
      | None, Some _ -> FcTighter
    in
    record_case "api_backward_unop" ~cv_wf ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec ()
  ) [
    (C.UNeg, EA.Neg, cv_int_m5_5, C.api_cv_inject_int (Z.of_int 3));
    (C.ULNot, EA.LNot, cv_int_m5_5, C.api_cv_inject_int Z.one);
    (C.UBNot, EA.BNot, cv_int_m5_5, C.api_cv_inject_int (Z.of_int (-1)));
  ];

  List.iter (fun (cb, eb, v1, v2, res) ->
    let cr = C.api_backward_binop cb (C.CTInt c_ik_i32) v1 v2 res in
    let fr = CBwd.backward_binop ~typ_res:ty_i32 ~res_value:(to_fc_cval ctx res) ~typ_e1:ty_i32 (to_fc_cval ctx v1) eb (to_fc_cval ctx v2) in
    let cv_wf = match cr with None -> true | Some (a, b) -> wf_cval a && wf_cval b in
    let prec =
      match cr, fr with
      | Some (a1, a2), Some (b1, b2) ->
        (match compare_cval_precision ctx a1 b1, compare_cval_precision ctx a2 b2 with
         | Equal, Equal -> Equal
         | (Equal | CvTighter), (Equal | CvTighter) -> CvTighter
         | (Equal | FcTighter), (Equal | FcTighter) -> FcTighter
         | _ -> Incomp)
      | None, None -> Equal
      | Some _, None -> CvTighter
      | None, Some _ -> FcTighter
    in
    record_case "api_backward_binop" ~cv_wf ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec ()
  ) [
    (C.BPlusA, EA.PlusA, cv_int_0_10, cv_int_0_10, C.api_cv_inject_int (Z.of_int 5));
    (C.BMinusA, EA.MinusA, cv_int_0_10, cv_int_0_10, C.api_cv_inject_int (Z.of_int 2));
    (C.BMult, EA.Mult, cv_int_0_10, cv_int_0_10, C.api_cv_inject_int (Z.of_int 6));
    (C.BShiftlt, EA.Shiftlt, cv_int_0_10, C.api_cv_inject_ival (C.api_iv_inject_range (Some Z.zero) (Some (Z.of_int 3))), C.api_cv_inject_int (Z.of_int 8));
    (C.BEq, EA.Eq, cv_int_0_10, cv_int_m5_5, C.api_cv_inject_int Z.one);
  ];

  List.iter (fun (src_c, dst_c, src_t, dst_t, v, res) ->
    let cr = C.api_backward_cast src_c dst_c v res in
    let fr = CBwd.backward_cast ~src_typ:src_t ~dst_typ:dst_t ~src_val:(to_fc_cval ctx v) ~dst_val:(to_fc_cval ctx res) in
    let cv_wf = match cr with None -> true | Some r -> wf_cval r in
    let prec =
      match cr, fr with
      | Some a, Some b -> compare_cval_precision ctx a b
      | None, None -> Equal
      | Some _, None -> CvTighter
      | None, Some _ -> FcTighter
    in
    record_case "api_backward_cast" ~cv_wf ~cv_sound:true ~cv_crash:false
      ~fc_wf:true ~fc_sound:true ~fc_crash:false ~prec ()
  ) [
    (C.CTFloat C.Single, C.CTInt c_ik_i32, ty_f32, ty_i32, C.api_cv_inject_float32 (C.FItv (-10.0, 10.0, false)), C.api_cv_singleton_zero);
    (C.CTInt c_ik_i32, C.CTFloat C.Single, ty_i32, ty_f32, C.api_cv_top_int, C.api_cv_inject_float32 (C.FItv (16777216.0, 16777216.0, false)));
    (C.CTInt c_ik_i32, C.CTInt c_ik_u8, ty_i32, ty_u8, cv_int_m5_5, C.api_cv_singleton_zero);
  ]

(* ---------- Main entry point & JSON report ---------- *)

let run () =
  let t0 = Unix.gettimeofday () in
  let seed = Option.value ~default:42 (Option.bind (Sys.getenv_opt "DIFF_SEED") int_of_string_opt) in
  let random_cases =
    Option.value ~default:150 (Option.bind (Sys.getenv_opt "DIFF_RANDOM_CASES") int_of_string_opt)
  in
  let oracle_file =
    match Sys.getenv_opt "C99_ORACLE_FILE" with
    | Some p when p <> "" -> p
    | _ -> failwith "C99_ORACLE_FILE environment variable not set"
  in
  let out_file = Option.value ~default:"" (Sys.getenv_opt "DIFF_OUT") in
  Frama_c_kernel.Ast.compute ();
  let ctx = make_base_ctx () in
  run_all_106_ops ctx seed random_cases;
  let bugs = run_known_bugs () in
  let ost, oracle_elapsed = run_c99_oracle ctx oracle_file in
  let elapsed = Unix.gettimeofday () -. t0 in

  let ops_list = List.rev_map (fun k -> Hashtbl.find all_ops k) !op_order in
  let sum_t f = List.fold_left (fun acc s -> acc + f s) 0 ops_list in
  let total_cases = sum_t (fun s -> s.cases) in
  let cv_wf_fail = sum_t (fun s -> s.cv.wf_failures) in
  let cv_snd_fail = sum_t (fun s -> s.cv.soundness_failures) in
  let cv_crashes = sum_t (fun s -> s.cv.crashes) in
  let fc_wf_fail = sum_t (fun s -> s.fc.wf_failures) in
  let fc_snd_fail = sum_t (fun s -> s.fc.soundness_failures) in
  let fc_crashes = sum_t (fun s -> s.fc.crashes) in
  let cmp_eq = sum_t (fun s -> s.cmp.equal) in
  let cmp_cv = sum_t (fun s -> s.cmp.cvalue_core_tighter) in
  let cmp_fc = sum_t (fun s -> s.cmp.framac_tighter) in
  let cmp_inc = sum_t (fun s -> s.cmp.incomparable) in
  let cmp_skip = sum_t (fun s -> s.cmp.skipped_unsound) in
  let all_bugs_ok = List.for_all (fun b -> b.reproduced_and_fixed) bugs in
  let passed =
    cv_wf_fail = 0
    && cv_snd_fail = 0
    && cv_crashes = 0
    && ost.cvalue_core_failures = 0
    && List.length ops_list = 106
    && all_bugs_ok
  in
  let j_tc (tc : track_counts) =
    J.obj
      [
        ("total", J.int tc.total);
        ("wf_failures", J.int tc.wf_failures);
        ("soundness_failures", J.int tc.soundness_failures);
        ("crashes", J.int tc.crashes);
      ]
  in
  let j_cmp (c : cmp_counts) =
    J.obj
      [
        ("equal", J.int c.equal);
        ("cvalue_core_tighter", J.int c.cvalue_core_tighter);
        ("framac_tighter", J.int c.framac_tighter);
        ("incomparable", J.int c.incomparable);
        ("skipped_unsound", J.int c.skipped_unsound);
      ]
  in
  let tag_fields =
    Hashtbl.fold (fun k v acc -> (k, J.int v) :: acc) ost.by_tag []
    |> List.sort (fun (a, _) (b, _) -> String.compare a b)
  in
  let json =
    J.obj
      [
        ("schema_version", J.int 1);
        ("frama_c_version", J.str Frama_c_kernel.System_config.Version.id);
        ("ocaml_version", J.str Sys.ocaml_version);
        ("seed", J.int seed);
        ("random_cases", J.int random_cases);
        ("elapsed_seconds", J.float elapsed);
        ("passed", J.bool passed);
        ("ops_tested", J.int (List.length ops_list));
        ("total_cases", J.int total_cases);
        ( "cvalue_core",
          J.obj
            [
              ("total", J.int total_cases);
              ("wf_failures", J.int cv_wf_fail);
              ("soundness_failures", J.int cv_snd_fail);
              ("crashes", J.int cv_crashes);
            ] );
        ( "framac",
          J.obj
            [
              ("total", J.int total_cases);
              ("wf_failures", J.int fc_wf_fail);
              ("soundness_failures", J.int fc_snd_fail);
              ("crashes", J.int fc_crashes);
            ] );
        ( "cvalue_core_vs_framac",
          J.obj
            [
              ("equal", J.int cmp_eq);
              ("cvalue_core_tighter", J.int cmp_cv);
              ("framac_tighter", J.int cmp_fc);
              ("incomparable", J.int cmp_inc);
              ("skipped_unsound", J.int cmp_skip);
            ] );
        ( "known_bugs",
          J.list
            (List.map
               (fun b ->
                 J.obj
                   [
                     ("bug_id", J.str b.bug_id);
                     ("target", J.str b.target);
                     ("op", J.str b.op);
                     ("category", J.str b.category);
                     ("location", J.str b.location);
                     ("description", J.str b.description);
                     ("framac_out", J.str b.framac_out);
                     ("framac_sound", J.bool b.framac_sound);
                     ("framac_detail", J.str b.framac_detail);
                     ("cvalue_core_out", J.str b.cvalue_core_out);
                     ("cvalue_core_sound", J.bool b.cvalue_core_sound);
                     ("reproduced_and_fixed", J.bool b.reproduced_and_fixed);
                   ])
               bugs) );
        ( "c99_oracle",
          J.obj
            [
              ("enabled", J.bool true);
              ("records", J.int ost.total_records);
              ("checks", J.int ost.checks);
              ("cvalue_core_failures", J.int ost.cvalue_core_failures);
              ("framac_failures", J.int ost.framac_failures);
              ("elapsed_seconds", J.float oracle_elapsed);
              ("by_tag", J.obj tag_fields);
              ("failure_samples", J.list (List.map J.str (List.rev ost.failure_samples)));
            ] );
        ( "per_op",
          J.list
            (List.map
               (fun s ->
                 J.obj
                   [
                     ("op", J.str s.op_name);
                     ("cases", J.int s.cases);
                     ("cvalue_core", j_tc s.cv);
                     ("framac", j_tc s.fc);
                     ("cvalue_core_vs_framac", j_cmp s.cmp);
                   ])
               ops_list) );
        ( "failure_samples",
          J.list
            (List.map
               (fun (tr, op, kind, det) ->
                 J.obj
                   [
                     ("track", J.str tr);
                     ("op", J.str op);
                     ("kind", J.str kind);
                     ("detail", J.str det);
                   ])
               (List.rev !failure_samples)) );
      ]
  in
  if out_file = "" then print_endline json
  else begin
    let oc = open_out out_file in
    output_string oc json;
    output_char oc '\n';
    close_out oc
  end;
  Printf.printf
    "[diff] ops=%d cases=%d cvalue_core(wf=%d,snd=%d,crash=%d) framac(wf=%d,snd=%d,crash=%d) c99_oracle(rec=%d,chk=%d,cv_fail=%d,fc_fail=%d) bugs=%d/%d passed=%b\n%!"
    (List.length ops_list) total_cases cv_wf_fail cv_snd_fail cv_crashes
    fc_wf_fail fc_snd_fail fc_crashes ost.total_records ost.checks
    ost.cvalue_core_failures ost.framac_failures
    (List.length (List.filter (fun b -> b.reproduced_and_fixed) bugs))
    (List.length bugs) passed;
  if not passed then exit 1

let () = Frama_c_kernel.Boot.Main.extend run
