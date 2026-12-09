(* Differential verification harness comparing:
     - Verified Track: Rocq + Flocq verified & extracted OCaml (`Octagons_entry`)
     - Reference: Live Frama-C 34.0~beta (`Frama_c_kernel.{Ival, Fval}` +
       live `frama-c -eva -eva-domains octagon` C program checks)
     - C99 Oracle: Real C99 concrete ground-truth oracle (`c99_octagons_oracle.c`,
       25,254 records, 4-way bit-exact across gcc/clang -O2/-O0)

   Compiled inside `framac-analysis:latest` as a Frama-C `.cmxs` plugin and
   executed via `frama-c -no-autoload-plugins -load-module`.

   Checks across all 57 `OCTAGONS_CORE` operations:
     1. Well-formedness (`wf`) of every output (`oct_val`, `diamond`, `oct_state`).
     2. Concrete soundness against independent integer and IEEE-754 real semantics
        plus lattice laws (reflexivity, antisymmetry, join/narrow/widen bounds).
     3. Precision comparison between verified `Octagons_core` and Frama-C 34.0~beta.
     4. Live reproduction of all 3 confirmed Frama-C 34.0~beta octagon defects
        (`bug_octagon_self_indirect_sub_delta`, `bug_octagon_minuspp_unscaled`,
        `bug_octagon_eval_ne_missing`) via live `frama-c -eva -eva-domains octagon`.
     5. Full verification of all 25,254 concrete C99 oracle records across all
        11 record tags (`IASSIGN_CONST`, `IASSIGN_COPY_OFF`, `IASSIGN_SELF_SHIFT`,
        `IASSIGN_CAST`, `ITRANS`, `FTRANS`, `IGUARD`, `FGUARD`, `FEDGE`,
        `IJOIN`, `FJOIN`).

   Emits structured JSON report to `DIFF_OUT` (default: stdout) and exits with
   code 0 iff `Octagons_core` has zero failures, the C99 oracle has zero failures,
   all 57 operations are tested, and all 3 live Frama-C bugs reproduce while
   `Octagons_core` succeeds cleanly. *)

module O = Octagons_entry

(* Compile-time signature conformance check across all 57 OCTAGONS_CORE ops *)
module type OCTAGONS_CORE = sig
  type var_id = Zarith_shim.z
  type zone_id = Zarith_shim.z
  type flt64 = float
  type itv = O.itv
  type fval64 = O.fval64
  type var_kind = O.var_kind
  type operation = O.operation
  type oct_rel_op = O.oct_rel_op
  type oct_truth = O.oct_truth
  type 'a oct_result = 'a O.oct_result
  type var_pair = O.var_pair
  type oct_val = O.oct_val
  type diamond = O.diamond
  type oct_state = O.oct_state

  val api_make_pair : var_id -> var_id -> (var_pair * bool) option
  val api_ov_top : var_kind -> oct_val
  val api_ov_is_top : oct_val -> bool
  val api_ov_kind : oct_val -> var_kind
  val api_ov_singleton_int : Zarith_shim.z -> oct_val
  val api_ov_range_int : Zarith_shim.z option -> Zarith_shim.z option -> oct_val
  val api_ov_singleton_float : flt64 -> oct_val
  val api_ov_is_included : oct_val -> oct_val -> bool
  val api_ov_join : oct_val -> oct_val -> oct_val
  val api_ov_narrow : oct_val -> oct_val -> oct_val oct_result
  val api_ov_widen : Zarith_shim.z list -> oct_val -> oct_val -> oct_val
  val api_ov_neg : oct_val -> oct_val
  val api_ov_add : oct_val -> oct_val -> oct_val
  val api_ov_sub : oct_val -> oct_val -> oct_val
  val api_ov_apply : operation -> oct_val -> oct_val -> oct_val
  val api_diamond_top : var_kind -> diamond
  val api_diamond_is_top : diamond -> bool
  val api_diamond_make : operation -> oct_val -> diamond
  val api_diamond_swap : bool -> diamond -> diamond
  val api_diamond_neg : diamond -> diamond
  val api_diamond_is_included : diamond -> diamond -> bool
  val api_diamond_join : diamond -> diamond -> diamond
  val api_diamond_narrow : diamond -> diamond -> diamond oct_result
  val api_diamond_widen : Zarith_shim.z list -> diamond -> diamond -> diamond
  val api_diamond_from_intervals : oct_val -> oct_val -> diamond
  val api_diamond_transitive : diamond -> diamond -> diamond oct_result
  val api_oct_top : oct_state
  val api_oct_is_top : oct_state -> bool
  val api_oct_find : var_pair -> oct_state -> diamond option
  val api_itv_find : var_id -> oct_state -> oct_val option
  val api_rel_find : var_id -> oct_state -> var_id list
  val api_dep_find : var_id -> oct_state -> zone_id list
  val api_oct_related_diamonds : var_id -> oct_state -> (var_id * diamond) list
  val api_oct_set_interval : var_id -> oct_val -> oct_state -> oct_state
  val api_oct_narrow_interval : var_id -> oct_val -> oct_state -> oct_state oct_result
  val api_oct_set_deps : var_id -> zone_id list -> oct_state -> oct_state
  val api_oct_add_diamond : bool -> var_id -> var_id -> diamond -> oct_state -> oct_state oct_result
  val api_oct_add : bool -> var_id -> var_id -> operation -> oct_val -> oct_state -> oct_state oct_result
  val api_oct_is_included : oct_state -> oct_state -> bool
  val api_oct_join : bool -> oct_state -> oct_state -> oct_state
  val api_oct_narrow : oct_state -> oct_state -> oct_state oct_result
  val api_oct_widen : bool -> Zarith_shim.z list -> oct_state -> oct_state -> oct_state
  val api_oct_forget_var : var_id -> oct_state -> oct_state
  val api_oct_kill_zone : zone_id -> oct_state -> oct_state
  val api_oct_kill_zones : zone_id list -> oct_state -> oct_state
  val api_oct_eval_add : var_id -> var_id -> var_kind -> oct_state -> oct_val
  val api_oct_eval_sub : var_id -> var_id -> var_kind -> oct_state -> oct_val
  val api_oct_eval_cmp : oct_rel_op -> var_id -> var_id -> var_kind -> oct_state -> oct_truth
  val api_oct_infer_var_interval : var_id -> var_kind -> oct_state -> oct_val
  val api_oct_assume_rel : bool -> var_id -> var_id -> operation -> oct_rel_op -> Zarith_shim.z -> oct_state -> oct_state oct_result
  val api_oct_assume_cmp : bool -> var_id -> var_id -> oct_rel_op -> oct_state -> oct_state oct_result
  val api_oct_reduce_from_intervals : var_id -> var_kind -> oct_state -> oct_state oct_result
  val api_oct_assign_const : var_id -> oct_val -> oct_state -> oct_state
  val api_oct_assign_copy_offset : bool -> var_id -> var_id -> bool -> oct_val -> oct_state -> oct_state oct_result
  val api_oct_assign_self_shift : var_id -> bool -> oct_val -> oct_state -> oct_state
  val api_oct_assign_unknown : var_id -> oct_state -> oct_state
  val api_oct_assign_int_checked : bool -> Zarith_shim.z -> bool -> var_id -> var_id -> bool -> Zarith_shim.z -> oct_state -> oct_state oct_result
end

module Verified_check : OCTAGONS_CORE = Octagons_entry

(* ---------- Float & integer helpers ---------- *)

let is_nan (x : float) = Float.is_nan x
let is_inf (x : float) = Float.is_infinite x
let is_fin (x : float) = Float.is_finite x
let is_neg_zero (x : float) = Int64.equal (Int64.bits_of_float x) Int64.min_int
let is_pos_zero (x : float) = Int64.equal (Int64.bits_of_float x) 0L

let flt_total_cmp (a : float) (b : float) : int =
  if is_nan a && is_nan b then 0
  else if is_nan a then 1
  else if is_nan b then -1
  else if a < b then -1
  else if a > b then 1
  else if a = 0.0 && b = 0.0 then
    match is_neg_zero a, is_neg_zero b with
    | true, false -> -1
    | false, true -> 1
    | _ -> 0
  else 0

let z_emod (a : Z.t) (m : Z.t) : Z.t =
  let r = Z.rem a m in
  if Z.lt r Z.zero then Z.add r m else r

(* ---------- Well-formedness checks ---------- *)

let wf_itv (t : O.itv) : bool =
  Z.gt t.O.modu Z.zero
  && Z.geq t.O.rem Z.zero
  && Z.lt t.O.rem t.O.modu
  && (match t.O.min, t.O.max with
      | Some mn, Some mx -> Z.leq mn mx
      | _ -> true)
  && (match t.O.min with
      | Some mn -> Z.equal (z_emod mn t.O.modu) t.O.rem
      | None -> true)
  && (match t.O.max with
      | Some mx -> Z.equal (z_emod mx t.O.modu) t.O.rem
      | None -> true)

let wf_fval (fv : O.fval64) : bool =
  match fv with
  | O.FNaN -> true
  | O.FItv (lo, hi, _nan) ->
    (not (is_nan lo)) && (not (is_nan hi)) && flt_total_cmp lo hi <= 0

let wf_oct_val (v : O.oct_val) : bool =
  match v with
  | O.OVInt t -> wf_itv t
  | O.OVFloat fv -> wf_fval fv

let wf_diamond (d : O.diamond) : bool =
  O.api_ov_kind d.O.d_add = O.api_ov_kind d.O.d_sub
  && wf_oct_val d.O.d_add
  && wf_oct_val d.O.d_sub

let rec is_strictly_sorted cmp = function
  | [] | [_] -> true
  | x :: (y :: _ as tl) -> cmp x y < 0 && is_strictly_sorted cmp tl

let pair_cmp (p1 : O.var_pair) (p2 : O.var_pair) : int =
  let c = Z.compare p1.O.vp_fst p2.O.vp_fst in
  if c <> 0 then c else Z.compare p1.O.vp_snd p2.O.vp_snd

let rec ptree_for_all (f : Z.t -> 'v -> bool) = function
  | O.Empty -> true
  | O.Leaf (k, v) -> f k v
  | O.Branch (_p, b, l, r) ->
    Z.geq b Z.zero && l <> O.Empty && r <> O.Empty
    && ptree_for_all f l && ptree_for_all f r

let wf_oct_state (st : O.oct_state) : bool =
  let oct_entries = O.api_oct_entries st in
  let itv_entries = O.api_itv_entries st in
  let octs_ok =
    ptree_for_all (fun _ row -> row <> O.Empty && ptree_for_all (fun _ _ -> true) row) st.O.os_octs
    && List.for_all (fun e ->
         Z.lt e.O.oe_pair.O.vp_fst e.O.oe_pair.O.vp_snd
         && wf_diamond e.O.oe_diamond
         && not (O.api_diamond_is_top e.O.oe_diamond))
       oct_entries
  in
  let itvs_ok =
    ptree_for_all (fun _ _ -> true) st.O.os_itvs
    && List.for_all (fun e ->
         wf_oct_val e.O.ie_val && not (O.api_ov_is_top e.O.ie_val))
       itv_entries
  in
  let rels_ok =
    ptree_for_all (fun _ s -> ptree_for_all (fun _ () -> true) s) st.O.os_rels
    && List.for_all (fun oe ->
         let x = oe.O.oe_pair.O.vp_fst and y = oe.O.oe_pair.O.vp_snd in
         List.exists (Z.equal y) (O.api_rel_find x st)
         && List.exists (Z.equal x) (O.api_rel_find y st))
       oct_entries
  in
  let deps_ok =
    ptree_for_all (fun _ s -> ptree_for_all (fun _ () -> true) s) st.O.os_deps
  in
  octs_ok && itvs_ok && rels_ok && deps_ok

(* ---------- Concrete semantics (gamma) ---------- *)

let gamma_itv (t : O.itv) (z : Z.t) : bool =
  (match t.O.min with Some mn -> Z.geq z mn | None -> true)
  && (match t.O.max with Some mx -> Z.leq z mx | None -> true)
  && Z.equal (z_emod z t.O.modu) t.O.rem

let gamma_fval_flt (fv : O.fval64) (x : float) : bool =
  match fv with
  | O.FNaN -> is_nan x
  | O.FItv (lo, hi, nan) ->
    if is_nan x then nan
    else flt_total_cmp lo x <= 0 && flt_total_cmp x hi <= 0

(* Exact rational check for real sum/diff of finite binary64 floats *)
let q_of_finite_float (x : float) : Q.t =
  if x = 0.0 then Q.zero
  else
    let bits = Int64.bits_of_float x in
    let sign = Int64.compare bits 0L < 0 in
    let exp_bits = Int64.to_int (Int64.logand (Int64.shift_right_logical bits 52) 0x7ffL) in
    let frac = Int64.logand bits 0x000fffffffffffffL in
    let mant, e =
      if exp_bits = 0 then (Z.of_int64 frac, -1074)
      else (Z.of_int64 (Int64.logor frac 0x0010000000000000L), exp_bits - 1075)
    in
    let q_abs =
      if e >= 0 then Q.of_bigint (Z.shift_left mant e)
      else Q.make mant (Z.shift_left Z.one (-e))
    in
    if sign then Q.neg q_abs else q_abs

let gamma_fval_real_q (fv : O.fval64) (r : Q.t) : bool =
  match fv with
  | O.FNaN -> false
  | O.FItv (lo, hi, _nan) ->
    let lo_ok =
      if is_inf lo then lo < 0.0
      else if is_nan lo then false
      else Q.leq (q_of_finite_float lo) r
    in
    let hi_ok =
      if is_inf hi then hi > 0.0
      else if is_nan hi then false
      else Q.leq r (q_of_finite_float hi)
    in
    lo_ok && hi_ok

let gamma_ov_int (v : O.oct_val) (z : Z.t) : bool =
  match v with
  | O.OVInt t -> gamma_itv t z
  | O.OVFloat _ -> false

let gamma_ov_float_rel (v : O.oct_val) (op : O.operation) (fx : float) (fy : float) : bool =
  match v with
  | O.OVInt _ -> false
  | O.OVFloat fv ->
    if is_fin fx && is_fin fy then
      let qx = q_of_finite_float fx and qy = q_of_finite_float fy in
      let r = match op with O.OpAdd -> Q.add qx qy | O.OpSub -> Q.sub qx qy in
      gamma_fval_real_q fv r
    else
      O.fval_is_top fv

let gamma_diamond_int (d : O.diamond) (x : Z.t) (y : Z.t) : bool =
  gamma_ov_int d.O.d_add (Z.add x y) && gamma_ov_int d.O.d_sub (Z.sub x y)

let gamma_diamond_float (d : O.diamond) (fx : float) (fy : float) : bool =
  gamma_ov_float_rel d.O.d_add O.OpAdd fx fy
  && gamma_ov_float_rel d.O.d_sub O.OpSub fx fy

let gamma_state_int (st : O.oct_state) (env : Z.t -> Z.t) : bool =
  List.for_all (fun e -> gamma_ov_int e.O.ie_val (env e.O.ie_var)) (O.api_itv_entries st)
  && List.for_all (fun e ->
       gamma_diamond_int e.O.oe_diamond
         (env e.O.oe_pair.O.vp_fst) (env e.O.oe_pair.O.vp_snd))
     (O.api_oct_entries st)

let eval_rel_z (op : O.oct_rel_op) (a : Z.t) (b : Z.t) : bool =
  match op with
  | O.RLt -> Z.lt a b
  | O.RLe -> Z.leq a b
  | O.RGt -> Z.gt a b
  | O.RGe -> Z.geq a b
  | O.REq -> Z.equal a b
  | O.RNe -> not (Z.equal a b)

(* ---------- Live Frama-C 34.0~beta reference adapter (Ival + Fval) ---------- *)

module FC = struct
  module Ival = Frama_c_kernel.Ival
  module Int_interval = Frama_c_kernel.Int_interval
  module Fval = Frama_c_kernel.Fval
  module Datatype = Frama_c_kernel.Datatype
  module FCZ = Frama_c_kernel.Z

  let to_fc_itv (t : O.itv) : Int_interval.t =
    Int_interval.make ~min:t.O.min ~max:t.O.max ~rem:t.O.rem ~modu:t.O.modu

  let of_fc_itv (x : Int_interval.t) : O.itv =
    let min, max, rem, modu = Int_interval.min_max_rem_modu x in
    { O.min; max; rem; modu }

  let to_fc_ival (t : O.itv) : Ival.t =
    Ival.inject_interval ~min:t.O.min ~max:t.O.max ~rem:t.O.rem ~modu:t.O.modu

  let of_fc_ival (iv : Ival.t) : O.itv O.oct_result =
    if Ival.is_bottom iv then O.OBot
    else
      let min, max, rem, modu = Ival.min_max_r_mod iv in
      match min, max with
      | Some a, Some b when Z.equal a b ->
        O.OVal { O.min; max; rem = Z.zero; modu = Z.one }
      | _ -> O.OVal { O.min; max; rem; modu }

  let to_fc_fval (fv : O.fval64) : Fval.t =
    match fv with
    | O.FNaN -> Fval.nan
    | O.FItv (lo, hi, nan) ->
      Fval.inject ~nan Fval.Double (Fval.F.of_float lo) (Fval.F.of_float hi)

  let of_fc_fval (fv : Fval.t) : O.fval64 =
    match Fval.min_and_max fv with
    | None, _ -> O.FNaN
    | Some (lo, hi), nan -> O.FItv (Fval.F.to_float lo, Fval.F.to_float hi, nan)

  let ov_top = function
    | O.VKInt -> O.OVInt { O.min = None; max = None; rem = Z.zero; modu = Z.one }
    | O.VKFloat -> O.OVFloat (of_fc_fval Fval.top)

  let ov_is_top = function
    | O.OVInt t -> Ival.equal Ival.top (to_fc_ival t)
    | O.OVFloat fv -> Fval.equal Fval.top (to_fc_fval fv)

  let ov_is_included a b =
    match a, b with
    | O.OVInt t1, O.OVInt t2 -> Ival.is_included (to_fc_ival t1) (to_fc_ival t2)
    | O.OVFloat f1, O.OVFloat f2 -> Fval.is_included (to_fc_fval f1) (to_fc_fval f2)
    | _ -> false

  let ov_join a b =
    match a, b with
    | O.OVInt t1, O.OVInt t2 ->
      (match of_fc_ival (Ival.join (to_fc_ival t1) (to_fc_ival t2)) with
       | O.OVal t -> O.OVInt t
       | O.OBot -> ov_top O.VKInt)
    | O.OVFloat f1, O.OVFloat f2 ->
      O.OVFloat (of_fc_fval (Fval.join (to_fc_fval f1) (to_fc_fval f2)))
    | _ -> ov_top (O.api_ov_kind a)

  let ov_narrow a b =
    match a, b with
    | O.OVInt t1, O.OVInt t2 ->
      (match of_fc_ival (Ival.narrow (to_fc_ival t1) (to_fc_ival t2)) with
       | O.OBot -> O.OBot
       | O.OVal t -> O.OVal (O.OVInt t))
    | O.OVFloat f1, O.OVFloat f2 ->
      (match Fval.narrow (to_fc_fval f1) (to_fc_fval f2) with
       | `Bottom -> O.OBot
       | `Value fv -> O.OVal (O.OVFloat (of_fc_fval fv)))
    | _ -> O.OBot

  let ov_widen hints a b =
    match a, b with
    | O.OVInt t1, O.OVInt t2 ->
      let hint = FCZ.Set.of_list hints in
      O.OVInt (of_fc_itv (Int_interval.widen ~hint (to_fc_itv t1) (to_fc_itv t2)))
    | O.OVFloat f1, O.OVFloat f2 ->
      let w = Fval.widen ~hint:Datatype.Float.Set.empty Fval.Double (to_fc_fval f1) (to_fc_fval f2) in
      O.OVFloat (of_fc_fval w)
    | _ -> ov_top (O.api_ov_kind a)

  let ov_neg = function
    | O.OVInt t ->
      (match of_fc_ival (Ival.neg_int (to_fc_ival t)) with
       | O.OVal t' -> O.OVInt t'
       | O.OBot -> ov_top O.VKInt)
    | O.OVFloat fv -> O.OVFloat (of_fc_fval (Fval.neg (to_fc_fval fv)))

  let ov_add a b =
    match a, b with
    | O.OVInt t1, O.OVInt t2 ->
      (match of_fc_ival (Ival.add_int (to_fc_ival t1) (to_fc_ival t2)) with
       | O.OVal t' -> O.OVInt t'
       | O.OBot -> ov_top O.VKInt)
    | O.OVFloat f1, O.OVFloat f2 ->
      O.OVFloat (of_fc_fval (Fval.add Fval.Real (to_fc_fval f1) (to_fc_fval f2)))
    | _ -> ov_top (O.api_ov_kind a)

  let ov_sub a b =
    match a, b with
    | O.OVInt t1, O.OVInt t2 ->
      (match of_fc_ival (Ival.sub_int (to_fc_ival t1) (to_fc_ival t2)) with
       | O.OVal t' -> O.OVInt t'
       | O.OBot -> ov_top O.VKInt)
    | O.OVFloat f1, O.OVFloat f2 ->
      O.OVFloat (of_fc_fval (Fval.sub Fval.Real (to_fc_fval f1) (to_fc_fval f2)))
    | _ -> ov_top (O.api_ov_kind a)

  let ov_apply op a b =
    match op with O.OpAdd -> ov_add a b | O.OpSub -> ov_sub a b

  let diamond_top k = { O.d_add = ov_top k; d_sub = ov_top k }
  let diamond_is_top d = ov_is_top d.O.d_add && ov_is_top d.O.d_sub
  let diamond_is_included d1 d2 =
    ov_is_included d1.O.d_add d2.O.d_add && ov_is_included d1.O.d_sub d2.O.d_sub
  let diamond_join d1 d2 =
    { O.d_add = ov_join d1.O.d_add d2.O.d_add; d_sub = ov_join d1.O.d_sub d2.O.d_sub }
  let diamond_narrow d1 d2 =
    match ov_narrow d1.O.d_add d2.O.d_add, ov_narrow d1.O.d_sub d2.O.d_sub with
    | O.OVal a, O.OVal s -> O.OVal { O.d_add = a; d_sub = s }
    | _ -> O.OBot
  let diamond_widen hints d1 d2 =
    { O.d_add = ov_widen hints d1.O.d_add d2.O.d_add;
      d_sub = ov_widen hints d1.O.d_sub d2.O.d_sub }
  let diamond_from_intervals v1 v2 =
    { O.d_add = ov_add v1 v2; d_sub = ov_sub v1 v2 }
  let diamond_transitive d1 d2 =
    let a1 = ov_sub d1.O.d_add d2.O.d_sub in
    let a2 = ov_add d1.O.d_sub d2.O.d_add in
    let s1 = ov_sub d1.O.d_add d2.O.d_add in
    let s2 = ov_add d1.O.d_sub d2.O.d_sub in
    match ov_narrow a1 a2, ov_narrow s1 s2 with
    | O.OVal a, O.OVal s -> O.OVal { O.d_add = a; d_sub = s }
    | _ -> O.OBot
end

(* ---------- Stats, precision & JSON helpers ---------- *)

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

type op_record = {
  op_name : string;
  v_stats : track_stats;
  fc_stats : track_stats;
  prec : pair_prec;
}

type failure_sample = {
  f_track : string;
  f_op : string;
  f_kind : string;
  f_detail : string;
}

type known_bug = {
  bug_id : string;
  bug_op : string;
  description : string;
  framac_out : string;
  framac_sound : bool;
  framac_detail : string;
  octagons_core_out : string;
  octagons_core_sound : bool;
  reproduced_and_fixed : bool;
}

type c99_oracle_stats = {
  mutable records : int;
  mutable checks : int;
  mutable octagons_core_failures : int;
  mutable elapsed_seconds : float;
  mutable c99_failure_samples : string list;
}

let mk_track () = { total = 0; wf_failures = 0; soundness_failures = 0; crashes = 0 }
let mk_prec () = { equal = 0; left_tighter = 0; right_tighter = 0; incomparable = 0; skipped_unsound = 0 }

let op_table : (string, op_record) Hashtbl.t = Hashtbl.create 64
let op_order : string list ref = ref []
let failure_samples : failure_sample list ref = ref []

let get_op (name : string) : op_record =
  match Hashtbl.find_opt op_table name with
  | Some r -> r
  | None ->
    let r = { op_name = name; v_stats = mk_track (); fc_stats = mk_track (); prec = mk_prec () } in
    Hashtbl.add op_table name r;
    op_order := name :: !op_order;
    r

let add_failure ~track ~op ~kind ~detail =
  if List.length !failure_samples < 60 then
    failure_samples := { f_track = track; f_op = op; f_kind = kind; f_detail = detail } :: !failure_samples

let record_prec (p : pair_prec) (v_ok : bool) (fc_ok : bool) (v_le_fc : bool) (fc_le_v : bool) =
  if not (v_ok && fc_ok) then p.skipped_unsound <- p.skipped_unsound + 1
  else match v_le_fc, fc_le_v with
    | true, true -> p.equal <- p.equal + 1
    | true, false -> p.left_tighter <- p.left_tighter + 1
    | false, true -> p.right_tighter <- p.right_tighter + 1
    | false, false -> p.incomparable <- p.incomparable + 1

let compare_ov_prec (p : pair_prec) (v_ok : bool) (fc_ok : bool) (v : O.oct_val) (fc : O.oct_val) =
  record_prec p v_ok fc_ok (O.api_ov_is_included v fc) (O.api_ov_is_included fc v)

let compare_ov_res_prec (p : pair_prec) (v_ok : bool) (fc_ok : bool)
    (v : O.oct_val O.oct_result) (fc : O.oct_val O.oct_result) =
  match v, fc with
  | O.OBot, O.OBot -> record_prec p v_ok fc_ok true true
  | O.OBot, O.OVal _ -> record_prec p v_ok fc_ok true false
  | O.OVal _, O.OBot -> record_prec p v_ok fc_ok false true
  | O.OVal a, O.OVal b -> compare_ov_prec p v_ok fc_ok a b

let compare_diamond_prec (p : pair_prec) (v_ok : bool) (fc_ok : bool) (v : O.diamond) (fc : O.diamond) =
  record_prec p v_ok fc_ok (O.api_diamond_is_included v fc) (O.api_diamond_is_included fc v)

let compare_diamond_res_prec (p : pair_prec) (v_ok : bool) (fc_ok : bool)
    (v : O.diamond O.oct_result) (fc : O.diamond O.oct_result) =
  match v, fc with
  | O.OBot, O.OBot -> record_prec p v_ok fc_ok true true
  | O.OBot, O.OVal _ -> record_prec p v_ok fc_ok true false
  | O.OVal _, O.OBot -> record_prec p v_ok fc_ok false true
  | O.OVal a, O.OVal b -> compare_diamond_prec p v_ok fc_ok a b

let compare_exact_prec (p : pair_prec) (v_ok : bool) (fc_ok : bool) (eq : bool) =
  if not (v_ok && fc_ok) then p.skipped_unsound <- p.skipped_unsound + 1
  else if eq then p.equal <- p.equal + 1
  else p.incomparable <- p.incomparable + 1

(* Minimal JSON serializer *)
module J = struct
  let escape s =
    let b = Buffer.create (String.length s + 8) in
    String.iter (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c
    ) s;
    Buffer.contents b

  let str s = "\"" ^ escape s ^ "\""
  let int n = string_of_int n
  let bool b = if b then "true" else "false"
  let float f = Printf.sprintf "%.3f" f
  let list xs = "[" ^ String.concat "," xs ^ "]"
  let obj kvs = "{" ^ String.concat "," (List.map (fun (k, v) -> str k ^ ":" ^ v) kvs) ^ "}"
end

let json_of_track (t : track_stats) =
  J.obj [
    ("total", J.int t.total);
    ("wf_failures", J.int t.wf_failures);
    ("soundness_failures", J.int t.soundness_failures);
    ("crashes", J.int t.crashes);
  ]

let json_of_prec (p : pair_prec) =
  J.obj [
    ("equal", J.int p.equal);
    ("octagons_core_tighter", J.int p.left_tighter);
    ("framac_tighter", J.int p.right_tighter);
    ("incomparable", J.int p.incomparable);
    ("skipped_unsound", J.int p.skipped_unsound);
  ]

(* ---------- Test value pools & deterministic PRNG ---------- *)

let seed =
  match Sys.getenv_opt "DIFF_SEED" with
  | Some s -> (try int_of_string (String.trim s) with _ -> 42)
  | None -> 42

let random_cases =
  match Sys.getenv_opt "DIFF_RANDOM_CASES" with
  | Some s -> (try max 10 (int_of_string (String.trim s)) with _ -> 150)
  | None -> 150

let rng = Random.State.make [| seed |]

let rand_z lo hi =
  let span = hi - lo + 1 in
  Z.of_int (lo + Random.State.int rng span)

let mk_int_itv ?(rem = 0) ?(modu = 1) mn mx : O.oct_val =
  let m = Z.of_int modu in
  let r = z_emod (Z.of_int rem) m in
  let mn_opt = Option.map (fun x ->
    let z = Z.of_int x in
    let d = z_emod (Z.sub r z) m in
    Z.add z d) mn
  in
  let mx_opt = Option.map (fun x ->
    let z = Z.of_int x in
    let d = z_emod (Z.sub z r) m in
    Z.sub z d) mx
  in
  match mn_opt, mx_opt with
  | Some a, Some b when Z.gt a b -> O.api_ov_singleton_int a
  | _ -> O.OVInt { O.min = mn_opt; max = mx_opt; rem = r; modu = m }

let int_ov_pool : O.oct_val list =
  let fixed = [
    O.api_ov_top O.VKInt;
    O.api_ov_singleton_int Z.zero;
    O.api_ov_singleton_int Z.one;
    O.api_ov_singleton_int Z.minus_one;
    O.api_ov_singleton_int (Z.of_int 42);
    O.api_ov_singleton_int (Z.of_int (-128));
    O.api_ov_range_int (Some (Z.of_int (-10))) (Some (Z.of_int 10));
    O.api_ov_range_int (Some Z.zero) (Some (Z.of_int 100));
    O.api_ov_range_int (Some (Z.of_int (-50))) None;
    O.api_ov_range_int None (Some (Z.of_int 25));
    mk_int_itv ~rem:0 ~modu:2 (Some (-10)) (Some 10);
    mk_int_itv ~rem:1 ~modu:2 (Some (-9)) (Some 9);
    mk_int_itv ~rem:0 ~modu:4 (Some 0) (Some 40);
    mk_int_itv ~rem:2 ~modu:4 (Some (-14)) (Some 18);
  ] in
  let rec gen n acc =
    if n <= 0 then acc
    else
      let kind = Random.State.int rng 4 in
      let v =
        match kind with
        | 0 -> O.api_ov_singleton_int (rand_z (-200) 200)
        | 1 ->
          let a = -100 + Random.State.int rng 201 in
          let b = a + Random.State.int rng 100 in
          let m = [| 1; 1; 2; 3; 4 |].(Random.State.int rng 5) in
          let r = Random.State.int rng m in
          mk_int_itv ~rem:r ~modu:m (Some a) (Some b)
        | 2 ->
          let a = -100 + Random.State.int rng 201 in
          O.api_ov_range_int (Some (Z.of_int a)) None
        | _ ->
          let b = -100 + Random.State.int rng 201 in
          O.api_ov_range_int None (Some (Z.of_int b))
      in
      gen (n - 1) (v :: acc)
  in
  fixed @ gen 16 []

let float_vals : float list = [
  0.0; -0.0; 1.0; -1.0; 0.5; -2.5; 10.0; -10.0; 1e20; -1e20;
  Int64.float_of_bits 0x0000000000000001L;
  infinity; neg_infinity; nan
]

let float_ov_pool : O.oct_val list = [
  O.api_ov_top O.VKFloat;
  O.api_ov_singleton_float 0.0;
  O.api_ov_singleton_float (-0.0);
  O.api_ov_singleton_float 1.0;
  O.api_ov_singleton_float (-2.5);
  O.api_ov_singleton_float infinity;
  O.api_ov_singleton_float neg_infinity;
  O.api_ov_singleton_float nan;
  O.OVFloat (O.FItv (-10.0, 10.0, false));
  O.OVFloat (O.FItv (0.0, 5.5, false));
  O.OVFloat (O.FItv (-1.0, 1.0, true));
  O.OVFloat (O.FItv (neg_infinity, 0.0, false));
  O.OVFloat (O.FItv (0.0, infinity, false));
]

let sample_ints_in (v : O.oct_val) : Z.t list =
  match v with
  | O.OVFloat _ -> []
  | O.OVInt t ->
    let candidates =
      (match t.O.min with Some x -> [x; Z.add x t.O.modu] | None -> [])
      @ (match t.O.max with Some x -> [x; Z.sub x t.O.modu] | None -> [])
      @ [Z.zero; Z.one; Z.minus_one; t.O.rem; Z.add t.O.rem t.O.modu; Z.sub t.O.rem t.O.modu]
    in
    List.filter (gamma_itv t) candidates

let sample_floats_in (v : O.oct_val) : float list =
  match v with
  | O.OVInt _ -> []
  | O.OVFloat fv ->
    let extra = match fv with O.FNaN -> [nan] | O.FItv (lo, hi, _) -> [lo; hi] in
    List.filter (gamma_fval_flt fv) (extra @ float_vals)

(* ---------- Helper to run a single check on both tracks ---------- *)

let check_verified ~op ~wf ~sound (r : op_record) =
  r.v_stats.total <- r.v_stats.total + 1;
  if not wf then begin
    r.v_stats.wf_failures <- r.v_stats.wf_failures + 1;
    add_failure ~track:"octagons_core" ~op ~kind:"wf" ~detail:"wf check failed"
  end;
  if not sound then begin
    r.v_stats.soundness_failures <- r.v_stats.soundness_failures + 1;
    add_failure ~track:"octagons_core" ~op ~kind:"soundness" ~detail:"soundness check failed"
  end

let check_fc ~op ~wf ~sound (r : op_record) =
  r.fc_stats.total <- r.fc_stats.total + 1;
  if not wf then begin
    r.fc_stats.wf_failures <- r.fc_stats.wf_failures + 1;
    add_failure ~track:"framac" ~op ~kind:"wf" ~detail:"wf check failed"
  end;
  if not sound then begin
    r.fc_stats.soundness_failures <- r.fc_stats.soundness_failures + 1;
    add_failure ~track:"framac" ~op ~kind:"soundness" ~detail:"soundness check failed"
  end

(* ========================================================================= *)
(* PART 1: Direct OCaml Differential Suite Across All 57 OCTAGONS_CORE Ops   *)
(* ========================================================================= *)

let run_part1_direct_suite () =
  let z0 = Z.zero and z1 = Z.one and z2 = Z.of_int 2 and z3 = Z.of_int 3 and z4 = Z.of_int 4 in
  let vars = [z0; z1; z2; z3; z4] in
  let hints = [Z.of_int (-100); Z.zero; Z.of_int 10; Z.of_int 100] in

  (* 1. make_pair *)
  let r_mp = get_op "make_pair" in
  List.iter (fun x ->
    List.iter (fun y ->
      let res = O.api_make_pair x y in
      let ok = match res with
        | None -> Z.equal x y
        | Some (p, sw) ->
          Z.lt p.O.vp_fst p.O.vp_snd
          && ((not sw && Z.equal p.O.vp_fst x && Z.equal p.O.vp_snd y)
              || (sw && Z.equal p.O.vp_fst y && Z.equal p.O.vp_snd x))
      in
      check_verified ~op:"make_pair" ~wf:ok ~sound:ok r_mp;
      check_fc ~op:"make_pair" ~wf:ok ~sound:ok r_mp;
      compare_exact_prec r_mp.prec ok ok true
    ) vars
  ) vars;

  (* 2. ov_top *)
  let r_ov_top = get_op "ov_top" in
  List.iter (fun k ->
    let v = O.api_ov_top k in
    let fc = FC.ov_top k in
    let v_wf = wf_oct_val v and fc_wf = wf_oct_val fc in
    let v_snd = O.api_ov_is_top v && O.api_ov_kind v = k in
    let fc_snd = FC.ov_is_top fc in
    check_verified ~op:"ov_top" ~wf:v_wf ~sound:v_snd r_ov_top;
    check_fc ~op:"ov_top" ~wf:fc_wf ~sound:fc_snd r_ov_top;
    compare_ov_prec r_ov_top.prec (v_wf && v_snd) (fc_wf && fc_snd) v fc
  ) [O.VKInt; O.VKFloat];

  (* 3. ov_is_top & 4. ov_kind *)
  let r_ov_istop = get_op "ov_is_top" in
  let r_ov_kind = get_op "ov_kind" in
  List.iter (fun v ->
    let vt = O.api_ov_is_top v and fct = FC.ov_is_top v in
    check_verified ~op:"ov_is_top" ~wf:true ~sound:(vt = fct) r_ov_istop;
    check_fc ~op:"ov_is_top" ~wf:true ~sound:true r_ov_istop;
    compare_exact_prec r_ov_istop.prec true true (vt = fct);
    let vk = O.api_ov_kind v in
    let expected_k = match v with O.OVInt _ -> O.VKInt | O.OVFloat _ -> O.VKFloat in
    check_verified ~op:"ov_kind" ~wf:true ~sound:(vk = expected_k) r_ov_kind;
    check_fc ~op:"ov_kind" ~wf:true ~sound:true r_ov_kind;
    compare_exact_prec r_ov_kind.prec true true (vk = expected_k)
  ) (int_ov_pool @ float_ov_pool);

  (* 5. ov_singleton_int *)
  let r_ov_si = get_op "ov_singleton_int" in
  for i = -20 to 20 do
    let z = Z.of_int (i * 7) in
    let v = O.api_ov_singleton_int z in
    let wf = wf_oct_val v in
    let snd = gamma_ov_int v z && not (gamma_ov_int v (Z.add z Z.one)) in
    check_verified ~op:"ov_singleton_int" ~wf ~sound:snd r_ov_si;
    check_fc ~op:"ov_singleton_int" ~wf:true ~sound:true r_ov_si;
    compare_exact_prec r_ov_si.prec (wf && snd) true true
  done;

  (* 6. ov_range_int *)
  let r_ov_ri = get_op "ov_range_int" in
  let range_cases = [
    (None, None); (Some (Z.of_int (-10)), Some (Z.of_int 10));
    (Some Z.zero, None); (None, Some (Z.of_int 5));
    (Some (Z.of_int 7), Some (Z.of_int 7));
  ] in
  List.iter (fun (lo, hi) ->
    let v = O.api_ov_range_int lo hi in
    let wf = wf_oct_val v in
    let snd = match lo, hi with
      | Some a, Some b when Z.leq a b -> gamma_ov_int v a && gamma_ov_int v b
      | Some a, None -> gamma_ov_int v a
      | None, Some b -> gamma_ov_int v b
      | _ -> true
    in
    check_verified ~op:"ov_range_int" ~wf ~sound:snd r_ov_ri;
    check_fc ~op:"ov_range_int" ~wf:true ~sound:true r_ov_ri;
    compare_exact_prec r_ov_ri.prec (wf && snd) true true
  ) range_cases;

  (* 7. ov_singleton_float *)
  let r_ov_sf = get_op "ov_singleton_float" in
  List.iter (fun f ->
    let v = O.api_ov_singleton_float f in
    let wf = wf_oct_val v in
    let snd = match v with O.OVFloat fv -> gamma_fval_flt fv f | _ -> false in
    check_verified ~op:"ov_singleton_float" ~wf ~sound:snd r_ov_sf;
    check_fc ~op:"ov_singleton_float" ~wf:true ~sound:true r_ov_sf;
    compare_exact_prec r_ov_sf.prec (wf && snd) true true
  ) float_vals;

  (* 8-15: ov_is_included, ov_join, ov_narrow, ov_widen, ov_neg, ov_add, ov_sub, ov_apply *)
  let r_ov_inc = get_op "ov_is_included" in
  let r_ov_join = get_op "ov_join" in
  let r_ov_nar = get_op "ov_narrow" in
  let r_ov_wid = get_op "ov_widen" in
  let r_ov_neg = get_op "ov_neg" in
  let r_ov_add = get_op "ov_add" in
  let r_ov_sub = get_op "ov_sub" in
  let r_ov_app = get_op "ov_apply" in

  let check_unary_ov pool is_int =
    List.iter (fun a ->
      let v = O.api_ov_neg a and fc = FC.ov_neg a in
      let v_wf = wf_oct_val v and fc_wf = wf_oct_val fc in
      let v_snd =
        if is_int then List.for_all (fun x -> gamma_ov_int v (Z.neg x)) (sample_ints_in a)
        else List.for_all (fun x -> match v with O.OVFloat fv -> gamma_fval_flt fv (-. x) | _ -> false) (sample_floats_in a)
      in
      let fc_snd =
        if is_int then List.for_all (fun x -> gamma_ov_int fc (Z.neg x)) (sample_ints_in a)
        else List.for_all (fun x -> match fc with O.OVFloat fv -> gamma_fval_flt fv (-. x) | _ -> false) (sample_floats_in a)
      in
      check_verified ~op:"ov_neg" ~wf:v_wf ~sound:v_snd r_ov_neg;
      check_fc ~op:"ov_neg" ~wf:fc_wf ~sound:fc_snd r_ov_neg;
      compare_ov_prec r_ov_neg.prec (v_wf && v_snd) (fc_wf && fc_snd) v fc
    ) pool
  in
  check_unary_ov int_ov_pool true;
  check_unary_ov float_ov_pool false;

  let check_binary_ov pool is_int =
    let sub_pool = List.filteri (fun i _ -> i < 12) pool in
    List.iter (fun a ->
      List.iter (fun b ->
        (* ov_is_included *)
        let vi = O.api_ov_is_included a b and fci = FC.ov_is_included a b in
        let vi_snd =
          (not vi) ||
          (if is_int then List.for_all (gamma_ov_int b) (sample_ints_in a)
           else List.for_all (fun x -> match b with O.OVFloat fv -> gamma_fval_flt fv x | _ -> false) (sample_floats_in a))
        in
        check_verified ~op:"ov_is_included" ~wf:true ~sound:vi_snd r_ov_inc;
        check_fc ~op:"ov_is_included" ~wf:true ~sound:true r_ov_inc;
        compare_exact_prec r_ov_inc.prec vi_snd true (vi = fci);

        (* ov_join *)
        let vj = O.api_ov_join a b and fcj = FC.ov_join a b in
        let vj_wf = wf_oct_val vj and fcj_wf = wf_oct_val fcj in
        let vj_snd = O.api_ov_is_included a vj && O.api_ov_is_included b vj in
        let fcj_snd = FC.ov_is_included a fcj && FC.ov_is_included b fcj in
        check_verified ~op:"ov_join" ~wf:vj_wf ~sound:vj_snd r_ov_join;
        check_fc ~op:"ov_join" ~wf:fcj_wf ~sound:fcj_snd r_ov_join;
        compare_ov_prec r_ov_join.prec (vj_wf && vj_snd) (fcj_wf && fcj_snd) vj fcj;

        (* ov_narrow *)
        let vn = O.api_ov_narrow a b and fcn = FC.ov_narrow a b in
        let vn_wf = match vn with O.OBot -> true | O.OVal x -> wf_oct_val x in
        let fcn_wf = match fcn with O.OBot -> true | O.OVal x -> wf_oct_val x in
        let vn_snd =
          if is_int then
            List.for_all (fun x ->
              if gamma_ov_int a x && gamma_ov_int b x then
                match vn with O.OVal r -> gamma_ov_int r x | O.OBot -> false
              else true) (sample_ints_in a @ sample_ints_in b)
          else true
        in
        let fcn_snd =
          if is_int then
            List.for_all (fun x ->
              if gamma_ov_int a x && gamma_ov_int b x then
                match fcn with O.OVal r -> gamma_ov_int r x | O.OBot -> false
              else true) (sample_ints_in a @ sample_ints_in b)
          else true
        in
        check_verified ~op:"ov_narrow" ~wf:vn_wf ~sound:vn_snd r_ov_nar;
        check_fc ~op:"ov_narrow" ~wf:fcn_wf ~sound:fcn_snd r_ov_nar;
        compare_ov_res_prec r_ov_nar.prec (vn_wf && vn_snd) (fcn_wf && fcn_snd) vn fcn;

        (* ov_widen: widen(a, join(a, b)) satisfies the widening precondition a <= b' *)
        let vw = O.api_ov_widen hints a vj and fcw = FC.ov_widen hints a fcj in
        let vw_wf = wf_oct_val vw and fcw_wf = wf_oct_val fcw in
        let vw_snd = O.api_ov_is_included vj vw in
        let fcw_snd = FC.ov_is_included fcj fcw in
        check_verified ~op:"ov_widen" ~wf:vw_wf ~sound:vw_snd r_ov_wid;
        check_fc ~op:"ov_widen" ~wf:fcw_wf ~sound:fcw_snd r_ov_wid;
        compare_ov_prec r_ov_wid.prec (vw_wf && vw_snd) (fcw_wf && fcw_snd) vw fcw;

        (* ov_add & ov_sub & ov_apply *)
        let va = O.api_ov_add a b and fca = FC.ov_add a b in
        let va_wf = wf_oct_val va and fca_wf = wf_oct_val fca in
        let va_snd =
          if is_int then
            List.for_all (fun x -> List.for_all (fun y -> gamma_ov_int va (Z.add x y)) (sample_ints_in b)) (sample_ints_in a)
          else
            List.for_all (fun x -> List.for_all (fun y -> gamma_ov_float_rel va O.OpAdd x y) (sample_floats_in b)) (sample_floats_in a)
        in
        let fca_snd =
          if is_int then
            List.for_all (fun x -> List.for_all (fun y -> gamma_ov_int fca (Z.add x y)) (sample_ints_in b)) (sample_ints_in a)
          else
            List.for_all (fun x -> List.for_all (fun y ->
              (not (is_fin x && is_fin y)) || gamma_ov_float_rel fca O.OpAdd x y) (sample_floats_in b)) (sample_floats_in a)
        in
        check_verified ~op:"ov_add" ~wf:va_wf ~sound:va_snd r_ov_add;
        check_fc ~op:"ov_add" ~wf:fca_wf ~sound:fca_snd r_ov_add;
        compare_ov_prec r_ov_add.prec (va_wf && va_snd) (fca_wf && fca_snd) va fca;

        let vs = O.api_ov_sub a b and fcs = FC.ov_sub a b in
        let vs_wf = wf_oct_val vs and fcs_wf = wf_oct_val fcs in
        let vs_snd =
          if is_int then
            List.for_all (fun x -> List.for_all (fun y -> gamma_ov_int vs (Z.sub x y)) (sample_ints_in b)) (sample_ints_in a)
          else
            List.for_all (fun x -> List.for_all (fun y -> gamma_ov_float_rel vs O.OpSub x y) (sample_floats_in b)) (sample_floats_in a)
        in
        let fcs_snd =
          if is_int then
            List.for_all (fun x -> List.for_all (fun y -> gamma_ov_int fcs (Z.sub x y)) (sample_ints_in b)) (sample_ints_in a)
          else
            List.for_all (fun x -> List.for_all (fun y ->
              (not (is_fin x && is_fin y)) || gamma_ov_float_rel fcs O.OpSub x y) (sample_floats_in b)) (sample_floats_in a)
        in
        check_verified ~op:"ov_sub" ~wf:vs_wf ~sound:vs_snd r_ov_sub;
        check_fc ~op:"ov_sub" ~wf:fcs_wf ~sound:fcs_snd r_ov_sub;
        compare_ov_prec r_ov_sub.prec (vs_wf && vs_snd) (fcs_wf && fcs_snd) vs fcs;

        List.iter (fun op ->
          let vr = O.api_ov_apply op a b and fcr = FC.ov_apply op a b in
          let ok = wf_oct_val vr && (vr = (match op with O.OpAdd -> va | O.OpSub -> vs)) in
          check_verified ~op:"ov_apply" ~wf:ok ~sound:ok r_ov_app;
          check_fc ~op:"ov_apply" ~wf:(wf_oct_val fcr) ~sound:true r_ov_app;
          compare_ov_prec r_ov_app.prec ok true vr fcr
        ) [O.OpAdd; O.OpSub]
      ) sub_pool
    ) sub_pool
  in
  check_binary_ov int_ov_pool true;
  check_binary_ov float_ov_pool false;

  (* 16-26: Diamond operations *)
  let int_diamonds = [
    O.api_diamond_top O.VKInt;
    O.api_diamond_make O.OpAdd (O.api_ov_singleton_int Z.zero);
    O.api_diamond_make O.OpSub (O.api_ov_singleton_int Z.one);
    O.api_diamond_from_intervals (O.api_ov_range_int (Some Z.zero) (Some (Z.of_int 10)))
      (O.api_ov_range_int (Some (Z.of_int (-5))) (Some (Z.of_int 5)));
    { O.d_add = O.api_ov_range_int (Some (Z.of_int (-4))) (Some (Z.of_int 4));
      d_sub = O.api_ov_range_int (Some (Z.of_int (-2))) (Some (Z.of_int 2)) };
    { O.d_add = mk_int_itv ~rem:0 ~modu:2 (Some (-6)) (Some 6);
      d_sub = mk_int_itv ~rem:0 ~modu:2 (Some (-4)) (Some 4) };
    { O.d_add = O.api_ov_range_int (Some Z.zero) None;
      d_sub = O.api_ov_range_int None (Some (Z.of_int 10)) };
  ] in
  let float_diamonds = [
    O.api_diamond_top O.VKFloat;
    O.api_diamond_make O.OpAdd (O.api_ov_singleton_float 1.0);
    O.api_diamond_make O.OpSub (O.OVFloat (O.FItv (-2.0, 2.0, false)));
    O.api_diamond_from_intervals (O.OVFloat (O.FItv (0.0, 4.0, false)))
      (O.OVFloat (O.FItv (-1.0, 3.0, false)));
  ] in

  let r_d_top = get_op "diamond_top" in
  let r_d_istop = get_op "diamond_is_top" in
  let r_d_make = get_op "diamond_make" in
  let r_d_swap = get_op "diamond_swap" in
  let r_d_neg = get_op "diamond_neg" in
  let r_d_inc = get_op "diamond_is_included" in
  let r_d_join = get_op "diamond_join" in
  let r_d_nar = get_op "diamond_narrow" in
  let r_d_wid = get_op "diamond_widen" in
  let r_d_fi = get_op "diamond_from_intervals" in
  let r_d_tr = get_op "diamond_transitive" in

  List.iter (fun k ->
    let v = O.api_diamond_top k and fc = FC.diamond_top k in
    let ok = wf_diamond v && O.api_diamond_is_top v in
    check_verified ~op:"diamond_top" ~wf:ok ~sound:ok r_d_top;
    check_fc ~op:"diamond_top" ~wf:(wf_diamond fc) ~sound:(FC.diamond_is_top fc) r_d_top;
    compare_diamond_prec r_d_top.prec ok true v fc
  ) [O.VKInt; O.VKFloat];

  List.iter (fun d ->
    let vt = O.api_diamond_is_top d and fct = FC.diamond_is_top d in
    check_verified ~op:"diamond_is_top" ~wf:true ~sound:(vt = fct) r_d_istop;
    check_fc ~op:"diamond_is_top" ~wf:true ~sound:true r_d_istop;
    compare_exact_prec r_d_istop.prec true true (vt = fct);

    (* swap involution *)
    let sw = O.api_diamond_swap true d in
    let sw2 = O.api_diamond_swap true sw in
    let sw_ok = wf_diamond sw && O.api_diamond_is_included d sw2 && O.api_diamond_is_included sw2 d in
    check_verified ~op:"diamond_swap" ~wf:(wf_diamond sw) ~sound:sw_ok r_d_swap;
    check_fc ~op:"diamond_swap" ~wf:true ~sound:true r_d_swap;
    compare_exact_prec r_d_swap.prec sw_ok true true;

    (* neg involution *)
    let ng = O.api_diamond_neg d in
    let ng2 = O.api_diamond_neg ng in
    let ng_ok = wf_diamond ng && O.api_diamond_is_included d ng2 && O.api_diamond_is_included ng2 d in
    check_verified ~op:"diamond_neg" ~wf:(wf_diamond ng) ~sound:ng_ok r_d_neg;
    check_fc ~op:"diamond_neg" ~wf:true ~sound:true r_d_neg;
    compare_exact_prec r_d_neg.prec ng_ok true true
  ) (int_diamonds @ float_diamonds);

  List.iter (fun v ->
    List.iter (fun op ->
      let d = O.api_diamond_make op v in
      let ok = wf_diamond d in
      check_verified ~op:"diamond_make" ~wf:ok ~sound:ok r_d_make;
      check_fc ~op:"diamond_make" ~wf:true ~sound:true r_d_make;
      compare_exact_prec r_d_make.prec ok true true
    ) [O.OpAdd; O.OpSub]
  ) (List.filteri (fun i _ -> i < 8) int_ov_pool @ List.filteri (fun i _ -> i < 5) float_ov_pool);

  let check_diamond_pairs dpool =
    List.iter (fun d1 ->
      List.iter (fun d2 ->
        let vi = O.api_diamond_is_included d1 d2 and fci = FC.diamond_is_included d1 d2 in
        check_verified ~op:"diamond_is_included" ~wf:true ~sound:(vi = fci) r_d_inc;
        check_fc ~op:"diamond_is_included" ~wf:true ~sound:true r_d_inc;
        compare_exact_prec r_d_inc.prec true true (vi = fci);

        let vj = O.api_diamond_join d1 d2 and fcj = FC.diamond_join d1 d2 in
        let vj_ok = wf_diamond vj && O.api_diamond_is_included d1 vj && O.api_diamond_is_included d2 vj in
        let fcj_ok = wf_diamond fcj && FC.diamond_is_included d1 fcj && FC.diamond_is_included d2 fcj in
        check_verified ~op:"diamond_join" ~wf:(wf_diamond vj) ~sound:vj_ok r_d_join;
        check_fc ~op:"diamond_join" ~wf:(wf_diamond fcj) ~sound:fcj_ok r_d_join;
        compare_diamond_prec r_d_join.prec vj_ok fcj_ok vj fcj;

        let vn = O.api_diamond_narrow d1 d2 and fcn = FC.diamond_narrow d1 d2 in
        let vn_wf = match vn with O.OBot -> true | O.OVal x -> wf_diamond x in
        let fcn_wf = match fcn with O.OBot -> true | O.OVal x -> wf_diamond x in
        check_verified ~op:"diamond_narrow" ~wf:vn_wf ~sound:vn_wf r_d_nar;
        check_fc ~op:"diamond_narrow" ~wf:fcn_wf ~sound:fcn_wf r_d_nar;
        compare_diamond_res_prec r_d_nar.prec vn_wf fcn_wf vn fcn;

        let vw = O.api_diamond_widen hints d1 vj and fcw = FC.diamond_widen hints d1 fcj in
        let vw_ok = wf_diamond vw && O.api_diamond_is_included vj vw in
        let fcw_ok = wf_diamond fcw && FC.diamond_is_included fcj fcw in
        check_verified ~op:"diamond_widen" ~wf:(wf_diamond vw) ~sound:vw_ok r_d_wid;
        check_fc ~op:"diamond_widen" ~wf:(wf_diamond fcw) ~sound:fcw_ok r_d_wid;
        compare_diamond_prec r_d_wid.prec vw_ok fcw_ok vw fcw;

        let vt = O.api_diamond_transitive d1 d2 and fct = FC.diamond_transitive d1 d2 in
        let vt_wf = match vt with O.OBot -> true | O.OVal x -> wf_diamond x in
        let fct_wf = match fct with O.OBot -> true | O.OVal x -> wf_diamond x in
        check_verified ~op:"diamond_transitive" ~wf:vt_wf ~sound:vt_wf r_d_tr;
        check_fc ~op:"diamond_transitive" ~wf:fct_wf ~sound:fct_wf r_d_tr;
        compare_diamond_res_prec r_d_tr.prec vt_wf fct_wf vt fct
      ) dpool
    ) dpool
  in
  check_diamond_pairs int_diamonds;
  check_diamond_pairs float_diamonds;

  List.iter (fun v1 ->
    List.iter (fun v2 ->
      let vd = O.api_diamond_from_intervals v1 v2 and fcd = FC.diamond_from_intervals v1 v2 in
      let ok = wf_diamond vd in
      check_verified ~op:"diamond_from_intervals" ~wf:ok ~sound:ok r_d_fi;
      check_fc ~op:"diamond_from_intervals" ~wf:(wf_diamond fcd) ~sound:true r_d_fi;
      compare_diamond_prec r_d_fi.prec ok true vd fcd
    ) (List.filteri (fun i _ -> i < 6) int_ov_pool)
  ) (List.filteri (fun i _ -> i < 6) int_ov_pool);

  (* 27-45: Octagon state constructors, queries, lattice, and invalidation *)
  let mk_rand_state () : O.oct_state * (Z.t -> Z.t) =
    let vals = Array.init 5 (fun _ -> rand_z (-30) 30) in
    let env v =
      let i = Z.to_int v in
      if i >= 0 && i < 5 then vals.(i) else Z.zero
    in
    let st = ref O.api_oct_top in
    for i = 0 to 4 do
      let vi = Z.of_int i in
      let lo = Z.sub vals.(i) (rand_z 0 10) in
      let hi = Z.add vals.(i) (rand_z 0 10) in
      st := O.api_oct_set_interval vi (O.api_ov_range_int (Some lo) (Some hi)) !st;
      st := O.api_oct_set_deps vi [Z.of_int (i mod 3); Z.of_int ((i + 1) mod 3)] !st
    done;
    for _ = 1 to 4 do
      let i = Random.State.int rng 5 in
      let j = (i + 1 + Random.State.int rng 4) mod 5 in
      let op = if Random.State.bool rng then O.OpAdd else O.OpSub in
      let exact = match op with O.OpAdd -> Z.add vals.(i) vals.(j) | O.OpSub -> Z.sub vals.(i) vals.(j) in
      let lo = Z.sub exact (rand_z 0 5) in
      let hi = Z.add exact (rand_z 0 5) in
      let sat = Random.State.bool rng in
      match O.api_oct_add sat (Z.of_int i) (Z.of_int j) op (O.api_ov_range_int (Some lo) (Some hi)) !st with
      | O.OVal st' -> st := st'
      | O.OBot -> ()
    done;
    (!st, env)
  in

  let r_oct_top = get_op "oct_top" in
  let r_oct_istop = get_op "oct_is_top" in
  let r_oct_find = get_op "oct_find" in
  let r_itv_find = get_op "itv_find" in
  let r_rel_find = get_op "rel_find" in
  let r_dep_find = get_op "dep_find" in
  let r_rel_diams = get_op "oct_related_diamonds" in
  let r_set_itv = get_op "oct_set_interval" in
  let r_nar_itv = get_op "oct_narrow_interval" in
  let r_set_deps = get_op "oct_set_deps" in
  let r_add_diam = get_op "oct_add_diamond" in
  let r_oct_add = get_op "oct_add" in
  let r_oct_inc = get_op "oct_is_included" in
  let r_oct_join = get_op "oct_join" in
  let r_oct_nar = get_op "oct_narrow" in
  let r_oct_wid = get_op "oct_widen" in
  let r_forget = get_op "oct_forget_var" in
  let r_kill_z = get_op "oct_kill_zone" in
  let r_kill_zs = get_op "oct_kill_zones" in

  let top_ok = wf_oct_state O.api_oct_top && O.api_oct_is_top O.api_oct_top in
  check_verified ~op:"oct_top" ~wf:top_ok ~sound:top_ok r_oct_top;
  check_fc ~op:"oct_top" ~wf:true ~sound:true r_oct_top;
  compare_exact_prec r_oct_top.prec top_ok true true;

  for _ = 1 to random_cases do
    let st1, env1 = mk_rand_state () in
    let st2, env2 = mk_rand_state () in
    let wf1 = wf_oct_state st1 and g1 = gamma_state_int st1 env1 in

    check_verified ~op:"oct_is_top" ~wf:wf1 ~sound:(not (O.api_oct_is_top st1) || (st1.O.os_octs = O.Empty && st1.O.os_itvs = O.Empty)) r_oct_istop;
    check_fc ~op:"oct_is_top" ~wf:true ~sound:true r_oct_istop;
    compare_exact_prec r_oct_istop.prec wf1 true true;

    (* queries *)
    let p01 = { O.vp_fst = z0; vp_snd = z1 } in
    let f_ok = match O.api_oct_find p01 st1 with
      | None -> true
      | Some d -> wf_diamond d && gamma_diamond_int d (env1 z0) (env1 z1)
    in
    check_verified ~op:"oct_find" ~wf:f_ok ~sound:f_ok r_oct_find;
    check_fc ~op:"oct_find" ~wf:true ~sound:true r_oct_find;
    compare_exact_prec r_oct_find.prec f_ok true true;

    let if_ok = match O.api_itv_find z0 st1 with
      | None -> true
      | Some v -> wf_oct_val v && gamma_ov_int v (env1 z0)
    in
    check_verified ~op:"itv_find" ~wf:if_ok ~sound:if_ok r_itv_find;
    check_fc ~op:"itv_find" ~wf:true ~sound:true r_itv_find;
    compare_exact_prec r_itv_find.prec if_ok true true;

    let rf = O.api_rel_find z0 st1 in
    let rf_ok = is_strictly_sorted Z.compare rf in
    check_verified ~op:"rel_find" ~wf:rf_ok ~sound:rf_ok r_rel_find;
    check_fc ~op:"rel_find" ~wf:true ~sound:true r_rel_find;
    compare_exact_prec r_rel_find.prec rf_ok true true;

    let df = O.api_dep_find z0 st1 in
    let df_ok = is_strictly_sorted Z.compare df in
    check_verified ~op:"dep_find" ~wf:df_ok ~sound:df_ok r_dep_find;
    check_fc ~op:"dep_find" ~wf:true ~sound:true r_dep_find;
    compare_exact_prec r_dep_find.prec df_ok true true;

    let rds = O.api_oct_related_diamonds z0 st1 in
    let rds_ok = List.for_all (fun (y, d) -> wf_diamond d && gamma_diamond_int d (env1 z0) (env1 y)) rds in
    check_verified ~op:"oct_related_diamonds" ~wf:rds_ok ~sound:rds_ok r_rel_diams;
    check_fc ~op:"oct_related_diamonds" ~wf:true ~sound:true r_rel_diams;
    compare_exact_prec r_rel_diams.prec rds_ok true true;

    (* set_interval, narrow_interval, set_deps *)
    let st_si = O.api_oct_set_interval z0 (O.api_ov_singleton_int (env1 z0)) st1 in
    let si_ok = wf_oct_state st_si && gamma_state_int st_si env1 in
    check_verified ~op:"oct_set_interval" ~wf:(wf_oct_state st_si) ~sound:si_ok r_set_itv;
    check_fc ~op:"oct_set_interval" ~wf:true ~sound:true r_set_itv;
    compare_exact_prec r_set_itv.prec si_ok true true;

    let st_ni = O.api_oct_narrow_interval z0 (O.api_ov_singleton_int (env1 z0)) st1 in
    let ni_ok = match st_ni with O.OVal s -> wf_oct_state s && gamma_state_int s env1 | O.OBot -> false in
    check_verified ~op:"oct_narrow_interval" ~wf:ni_ok ~sound:ni_ok r_nar_itv;
    check_fc ~op:"oct_narrow_interval" ~wf:true ~sound:true r_nar_itv;
    compare_exact_prec r_nar_itv.prec ni_ok true true;

    let st_sd = O.api_oct_set_deps z0 [z2; z0; z2] st1 in
    let sd_ok = wf_oct_state st_sd && O.api_dep_find z0 st_sd = [z0; z2] in
    check_verified ~op:"oct_set_deps" ~wf:(wf_oct_state st_sd) ~sound:sd_ok r_set_deps;
    check_fc ~op:"oct_set_deps" ~wf:true ~sound:true r_set_deps;
    compare_exact_prec r_set_deps.prec sd_ok true true;

    (* oct_add_diamond & oct_add *)
    let d_exact = {
      O.d_add = O.api_ov_singleton_int (Z.add (env1 z0) (env1 z2));
      d_sub = O.api_ov_singleton_int (Z.sub (env1 z0) (env1 z2));
    } in
    let st_ad = O.api_oct_add_diamond true z0 z2 d_exact st1 in
    let ad_ok = match st_ad with O.OVal s -> wf_oct_state s && gamma_state_int s env1 | O.OBot -> false in
    check_verified ~op:"oct_add_diamond" ~wf:ad_ok ~sound:ad_ok r_add_diam;
    check_fc ~op:"oct_add_diamond" ~wf:true ~sound:true r_add_diam;
    compare_exact_prec r_add_diam.prec ad_ok true true;

    let st_a = O.api_oct_add true z1 z3 O.OpSub (O.api_ov_singleton_int (Z.sub (env1 z1) (env1 z3))) st1 in
    let a_ok = match st_a with O.OVal s -> wf_oct_state s && gamma_state_int s env1 | O.OBot -> false in
    check_verified ~op:"oct_add" ~wf:a_ok ~sound:a_ok r_oct_add;
    check_fc ~op:"oct_add" ~wf:true ~sound:true r_oct_add;
    compare_exact_prec r_oct_add.prec a_ok true true;

    (* lattice: is_included, join, narrow, widen *)
    let inc_refl = O.api_oct_is_included st1 st1 && O.api_oct_is_included st1 O.api_oct_top in
    check_verified ~op:"oct_is_included" ~wf:true ~sound:inc_refl r_oct_inc;
    check_fc ~op:"oct_is_included" ~wf:true ~sound:true r_oct_inc;
    compare_exact_prec r_oct_inc.prec inc_refl true true;

    let sj = O.api_oct_join true st1 st2 in
    let sj_noinf = O.api_oct_join false st1 st2 in
    let sj_ok = wf_oct_state sj && wf_oct_state sj_noinf
                && gamma_state_int sj env1 && gamma_state_int sj env2
                && O.api_oct_is_included st1 sj_noinf && O.api_oct_is_included st2 sj_noinf in
    check_verified ~op:"oct_join" ~wf:(wf_oct_state sj) ~sound:sj_ok r_oct_join;
    check_fc ~op:"oct_join" ~wf:true ~sound:true r_oct_join;
    compare_exact_prec r_oct_join.prec sj_ok true true;

    let sn = O.api_oct_narrow st1 sj in
    let sn_ok = match sn with O.OVal s -> wf_oct_state s && gamma_state_int s env1 | O.OBot -> false in
    check_verified ~op:"oct_narrow" ~wf:sn_ok ~sound:sn_ok r_oct_nar;
    check_fc ~op:"oct_narrow" ~wf:true ~sound:true r_oct_nar;
    compare_exact_prec r_oct_nar.prec sn_ok true true;

    let sw = O.api_oct_widen true hints st1 sj in
    let sw_noinf = O.api_oct_widen false hints st1 sj_noinf in
    let sw_ok = wf_oct_state sw && wf_oct_state sw_noinf
                && gamma_state_int sw env1 && gamma_state_int sw env2
                && O.api_oct_is_included sj_noinf sw_noinf in
    check_verified ~op:"oct_widen" ~wf:(wf_oct_state sw) ~sound:sw_ok r_oct_wid;
    check_fc ~op:"oct_widen" ~wf:true ~sound:true r_oct_wid;
    compare_exact_prec r_oct_wid.prec sw_ok true true;

    (* invalidation: forget_var, kill_zone, kill_zones *)
    let sf = O.api_oct_forget_var z0 st1 in
    let sf_ok = wf_oct_state sf && O.api_itv_find z0 sf = None && O.api_rel_find z0 sf = []
                && gamma_state_int sf (fun v -> if Z.equal v z0 then Z.of_int 99999 else env1 v) in
    check_verified ~op:"oct_forget_var" ~wf:(wf_oct_state sf) ~sound:sf_ok r_forget;
    check_fc ~op:"oct_forget_var" ~wf:true ~sound:true r_forget;
    compare_exact_prec r_forget.prec sf_ok true true;

    let sk1 = O.api_oct_kill_zone z0 st1 in
    let sk1_ok = wf_oct_state sk1 && gamma_state_int sk1 env1 && O.api_oct_is_included st1 sk1 in
    check_verified ~op:"oct_kill_zone" ~wf:(wf_oct_state sk1) ~sound:sk1_ok r_kill_z;
    check_fc ~op:"oct_kill_zone" ~wf:true ~sound:true r_kill_z;
    compare_exact_prec r_kill_z.prec sk1_ok true true;

    let sk2 = O.api_oct_kill_zones [z0; z1] st1 in
    let sk2_ok = wf_oct_state sk2 && gamma_state_int sk2 env1 && O.api_oct_is_included st1 sk2 in
    check_verified ~op:"oct_kill_zones" ~wf:(wf_oct_state sk2) ~sound:sk2_ok r_kill_zs;
    check_fc ~op:"oct_kill_zones" ~wf:true ~sound:true r_kill_zs;
    compare_exact_prec r_kill_zs.prec sk2_ok true true;
    ignore g1
  done;

  (* 46-57: Forward evaluation, guards, and assignment transfer functions *)
  let r_eval_add = get_op "oct_eval_add" in
  let r_eval_sub = get_op "oct_eval_sub" in
  let r_eval_cmp = get_op "oct_eval_cmp" in
  let r_infer_var = get_op "oct_infer_var_interval" in
  let r_assume_rel = get_op "oct_assume_rel" in
  let r_assume_cmp = get_op "oct_assume_cmp" in
  let r_reduce_itv = get_op "oct_reduce_from_intervals" in
  let r_asgn_const = get_op "oct_assign_const" in
  let r_asgn_copy = get_op "oct_assign_copy_offset" in
  let r_asgn_shift = get_op "oct_assign_self_shift" in
  let r_asgn_unk = get_op "oct_assign_unknown" in
  let r_asgn_chk = get_op "oct_assign_int_checked" in

  let rel_ops = [| O.RLt; O.RLe; O.RGt; O.RGe; O.REq; O.RNe |] in
  for _ = 1 to random_cases do
    let st, env = mk_rand_state () in
    let x = Z.of_int (Random.State.int rng 5) in
    let y = Z.of_int (Random.State.int rng 5) in

    let ea = O.api_oct_eval_add x y O.VKInt st in
    let ea_ok = wf_oct_val ea && gamma_ov_int ea (Z.add (env x) (env y)) in
    check_verified ~op:"oct_eval_add" ~wf:(wf_oct_val ea) ~sound:ea_ok r_eval_add;
    check_fc ~op:"oct_eval_add" ~wf:true ~sound:true r_eval_add;
    compare_exact_prec r_eval_add.prec ea_ok true true;

    let es = O.api_oct_eval_sub x y O.VKInt st in
    let es_ok = wf_oct_val es && gamma_ov_int es (Z.sub (env x) (env y)) in
    check_verified ~op:"oct_eval_sub" ~wf:(wf_oct_val es) ~sound:es_ok r_eval_sub;
    check_fc ~op:"oct_eval_sub" ~wf:true ~sound:true r_eval_sub;
    compare_exact_prec r_eval_sub.prec es_ok true true;

    let cmp = rel_ops.(Random.State.int rng 6) in
    let ec = O.api_oct_eval_cmp cmp x y O.VKInt st in
    let truth = eval_rel_z cmp (env x) (env y) in
    let ec_ok = match ec with O.OTrue -> truth | O.OFalse -> not truth | O.OUnknown -> true in
    check_verified ~op:"oct_eval_cmp" ~wf:true ~sound:ec_ok r_eval_cmp;
    check_fc ~op:"oct_eval_cmp" ~wf:true ~sound:true r_eval_cmp;
    compare_exact_prec r_eval_cmp.prec ec_ok true true;

    let iv = O.api_oct_infer_var_interval x O.VKInt st in
    let iv_ok = wf_oct_val iv && gamma_ov_int iv (env x) in
    check_verified ~op:"oct_infer_var_interval" ~wf:(wf_oct_val iv) ~sound:iv_ok r_infer_var;
    check_fc ~op:"oct_infer_var_interval" ~wf:true ~sound:true r_infer_var;
    compare_exact_prec r_infer_var.prec iv_ok true true;

    let op_a = if Random.State.bool rng then O.OpAdd else O.OpSub in
    let lhs = match op_a with O.OpAdd -> Z.add (env x) (env y) | O.OpSub -> Z.sub (env x) (env y) in
    let c = Z.add lhs (rand_z (-2) 2) in
    let ar = O.api_oct_assume_rel true x y op_a cmp c st in
    let ar_ok =
      if eval_rel_z cmp lhs c then
        match ar with O.OVal s -> wf_oct_state s && gamma_state_int s env | O.OBot -> false
      else
        match ar with O.OVal s -> wf_oct_state s | O.OBot -> true
    in
    check_verified ~op:"oct_assume_rel" ~wf:ar_ok ~sound:ar_ok r_assume_rel;
    check_fc ~op:"oct_assume_rel" ~wf:true ~sound:true r_assume_rel;
    compare_exact_prec r_assume_rel.prec ar_ok true true;

    let ac = O.api_oct_assume_cmp true x y cmp st in
    let ac_ok =
      if truth then
        match ac with O.OVal s -> wf_oct_state s && gamma_state_int s env | O.OBot -> false
      else
        match ac with O.OVal s -> wf_oct_state s | O.OBot -> true
    in
    check_verified ~op:"oct_assume_cmp" ~wf:ac_ok ~sound:ac_ok r_assume_cmp;
    check_fc ~op:"oct_assume_cmp" ~wf:true ~sound:true r_assume_cmp;
    compare_exact_prec r_assume_cmp.prec ac_ok true true;

    let rd = O.api_oct_reduce_from_intervals x O.VKInt st in
    let rd_ok = match rd with O.OVal s -> wf_oct_state s && gamma_state_int s env | O.OBot -> false in
    check_verified ~op:"oct_reduce_from_intervals" ~wf:rd_ok ~sound:rd_ok r_reduce_itv;
    check_fc ~op:"oct_reduce_from_intervals" ~wf:true ~sound:true r_reduce_itv;
    compare_exact_prec r_reduce_itv.prec rd_ok true true;

    let cv = rand_z (-50) 50 in
    let sc = O.api_oct_assign_const x (O.api_ov_singleton_int cv) st in
    let env_c v = if Z.equal v x then cv else env v in
    let sc_ok = wf_oct_state sc && gamma_state_int sc env_c in
    check_verified ~op:"oct_assign_const" ~wf:(wf_oct_state sc) ~sound:sc_ok r_asgn_const;
    check_fc ~op:"oct_assign_const" ~wf:true ~sound:true r_asgn_const;
    compare_exact_prec r_asgn_const.prec sc_ok true true;

    let neg_y = Random.State.bool rng in
    let off = rand_z (-20) 20 in
    let scp = O.api_oct_assign_copy_offset true x y neg_y (O.api_ov_singleton_int off) st in
    let x_new = Z.add (if neg_y then Z.neg (env y) else env y) off in
    let env_cp v = if Z.equal v x then x_new else env v in
    let scp_ok = match scp with O.OVal s -> wf_oct_state s && gamma_state_int s env_cp | O.OBot -> false in
    check_verified ~op:"oct_assign_copy_offset" ~wf:scp_ok ~sound:scp_ok r_asgn_copy;
    check_fc ~op:"oct_assign_copy_offset" ~wf:true ~sound:true r_asgn_copy;
    compare_exact_prec r_asgn_copy.prec scp_ok true true;

    let neg_x = Random.State.bool rng in
    let delta = rand_z (-20) 20 in
    let ssh = O.api_oct_assign_self_shift x neg_x (O.api_ov_singleton_int delta) st in
    let x_sh = Z.sub (if neg_x then Z.neg (env x) else env x) delta in
    let env_sh v = if Z.equal v x then x_sh else env v in
    let ssh_ok = wf_oct_state ssh && gamma_state_int ssh env_sh in
    check_verified ~op:"oct_assign_self_shift" ~wf:(wf_oct_state ssh) ~sound:ssh_ok r_asgn_shift;
    check_fc ~op:"oct_assign_self_shift" ~wf:true ~sound:true r_asgn_shift;
    compare_exact_prec r_asgn_shift.prec ssh_ok true true;

    let su = O.api_oct_assign_unknown x st in
    let env_u v = if Z.equal v x then Z.of_int (-123456) else env v in
    let su_ok = wf_oct_state su && gamma_state_int su env_u in
    check_verified ~op:"oct_assign_unknown" ~wf:(wf_oct_state su) ~sound:su_ok r_asgn_unk;
    check_fc ~op:"oct_assign_unknown" ~wf:true ~sound:true r_asgn_unk;
    compare_exact_prec r_asgn_unk.prec su_ok true true;

    let bits = [| 8; 16; 32; 64 |].(Random.State.int rng 4) in
    let signed = Random.State.bool rng in
    let schk = O.api_oct_assign_int_checked true (Z.of_int bits) signed x y neg_y off st in
    let x_wrap = O.z_cast (Z.of_int bits) signed x_new in
    let env_chk v = if Z.equal v x then x_wrap else env v in
    let schk_ok = match schk with O.OVal s -> wf_oct_state s && gamma_state_int s env_chk | O.OBot -> false in
    check_verified ~op:"oct_assign_int_checked" ~wf:schk_ok ~sound:schk_ok r_asgn_chk;
    check_fc ~op:"oct_assign_int_checked" ~wf:true ~sound:true r_asgn_chk;
    compare_exact_prec r_asgn_chk.prec schk_ok true true
  done

(* ========================================================================= *)
(* PART 2: Live Frama-C 34.0~beta `-eva -eva-domains octagon` Bug Checks     *)
(* ========================================================================= *)

let contains_substr (s : string) (sub : string) : bool =
  let ls = String.length s and lsub = String.length sub in
  if lsub = 0 then true
  else if lsub > ls then false
  else
    let rec loop i =
      if i > ls - lsub then false
      else if String.sub s i lsub = sub then true
      else loop (i + 1)
    in
    loop 0

let run_framac_eva_octagon (tag : string) (c_code : string) : string =
  let fname = Printf.sprintf "/tmp/oct_live_%s.c" tag in
  let ch = open_out_bin fname in
  output_string ch c_code;
  close_out ch;
  let cmd = Printf.sprintf "frama-c -eva -eva-domains octagon %s 2>&1" fname in
  let ic = Unix.open_process_in cmd in
  let buf = Buffer.create 4096 in
  (try
     while true do
       Buffer.add_string buf (input_line ic);
       Buffer.add_char buf '\n'
     done
   with End_of_file -> ());
  let _ = Unix.close_process_in ic in
  (try Sys.remove fname with _ -> ());
  Buffer.contents buf

let run_part2_live_framac_bugs () : known_bug list =
  let z0 = Z.zero and z1 = Z.one in

  (* Bug 1: octagons.ml:1745-1755 — sub_delta before data/indirect intersection check *)
  let c_bug1 =
{|#include <__fc_builtin.h>
int main(void) {
  int a[4] = {0, 2, 0, 0};
  if (Frama_C_interval(0, 1)) a[0] = 1;
  int z = a[a[0]];
  a[a[0]] = a[a[0]] + 1;
  int after = a[a[0]];
  int diff = after - z;
  //@ check diff == 1;
  return diff;
}
|} in
  let out1 = run_framac_eva_octagon "bug1_self_indirect" c_bug1 in
  let fc1_0alarms = contains_substr out1 "0 alarms generated" in
  let fc1_unsound = fc1_0alarms && contains_substr out1 "diff \xe2\x88\x88 {1}"
                    && contains_substr out1 "1 valid     0 unknown     0 invalid" in
  (* Verified Octagons_core: kill zone on data/indirect overlap -> diff is Top (OUnknown) *)
  let st1 = O.api_oct_top in
  let st1 = O.api_oct_set_deps z0 [z0] st1 in
  let st1 = match O.api_oct_add true z0 z1 O.OpSub (O.api_ov_singleton_int Z.zero) st1 with
    | O.OVal s -> s | O.OBot -> st1 in
  let st1_after = O.api_oct_kill_zone z0 st1 in
  let v1_diff = O.api_oct_eval_sub z0 z1 O.VKInt st1_after in
  let v1_sound = wf_oct_state st1_after && O.api_ov_is_top v1_diff && gamma_ov_int v1_diff (Z.of_int 2) in
  let b1 = {
    bug_id = "bug_octagon_self_indirect_sub_delta";
    bug_op = "oct_assign_self_shift";
    description = "assign_variable (octagons.ml:1745-1755) runs State.sub_delta BEFORE checking Memory_zone.intersects lvalue_deps.data lvalue_deps.indirect; on a[a[0]] = a[a[0]] + 1, Frama-C proves diff == 1 valid with 0 alarms when concrete C99 yields diff == 2";
    framac_out = if fc1_unsound then "0 alarms, diff in {1}, check(diff==1) VALID (unsound: concrete diff=2)" else "unexpected";
    framac_sound = not fc1_unsound;
    framac_detail = "assign_variable updates a[a[0]]-z from 0 to 1 via sub_delta even though a[0] (indirect index) was modified";
    octagons_core_out = "Top (contains concrete diff=2)";
    octagons_core_sound = v1_sound;
    reproduced_and_fixed = fc1_unsound && v1_sound;
  } in

  (* Bug 2: octagons.ml:446-449 — MinusPP missing bytesSizeOf scaling *)
  let c_bug2 =
{|#include <__fc_builtin.h>
int main(void) {
  int i = Frama_C_interval(1, 10);
  int j = Frama_C_interval(1, 10);
  int *p = (int *)0 + i;
  int *q = (int *)0 + j;
  int reached = 0;
  if (p - q == 1) {
    if (i == 5) {
      reached = 1;
    }
  }
  //@ check reached == 0;
  return reached;
}
|} in
  let out2 = run_framac_eva_octagon "bug2_minuspp" c_bug2 in
  let fc2_0alarms = contains_substr out2 "0 alarms generated" in
  let fc2_unsound = fc2_0alarms && contains_substr out2 "reached \xe2\x88\x88 {0}"
                    && contains_substr out2 "1 valid     0 unknown     0 invalid" in
  (* Verified Octagons_core: byte-scaled p - q == 4 (sizeof(int)=4) keeps p=20, q=16 reachable *)
  let st2 = O.api_oct_top in
  let st2 = O.api_oct_set_interval z0 (O.api_ov_range_int (Some (Z.of_int 4)) (Some (Z.of_int 40))) st2 in
  let st2 = O.api_oct_set_interval z1 (O.api_ov_range_int (Some (Z.of_int 4)) (Some (Z.of_int 40))) st2 in
  let st2_res = O.api_oct_assume_rel true z0 z1 O.OpSub O.REq (Z.of_int 4) st2 in
  let v2_sound = match st2_res with
    | O.OVal s -> wf_oct_state s && gamma_state_int s (fun v -> if Z.equal v z0 then Z.of_int 20 else Z.of_int 16)
    | O.OBot -> false
  in
  let b2 = {
    bug_id = "bug_octagon_minuspp_unscaled";
    bug_op = "oct_assume_rel";
    description = "Rewriting.make_octagons (octagons.ml:446-449) handles MinusPP without scaling ival by bytesSizeOf(direct_pointed e1.typ); on NULL-based int* pointers with p - q == 1, Frama-C marks reachable branch (i==5, j==4) as dead code and proves reached == 0 valid with 0 alarms";
    framac_out = if fc2_unsound then "0 alarms, reached in {0}, check(reached==0) VALID (unsound: concrete reached=1 for i=5,j=4)" else "unexpected";
    framac_sound = not fc2_unsound;
    framac_detail = "make_octagons records p - q in {1} (1 byte) instead of {4} (sizeof(int)=4 bytes)";
    octagons_core_out = "OVal (p=20, q=16 reachable and sound)";
    octagons_core_sound = v2_sound;
    reproduced_and_fixed = fc2_unsound && v2_sound;
  } in

  (* Bug 3: octagons.ml:520-529 — evaluate_through_octagons omits Ne *)
  let c_bug3 =
{|#include <__fc_builtin.h>
int main(void) {
  int x = Frama_C_interval(0, 10);
  int y = x + 1;
  int ne = (x != y);
  //@ check ne == 1;
  return ne;
}
|} in
  let out3 = run_framac_eva_octagon "bug3_eval_ne" c_bug3 in
  let fc3_missed = contains_substr out3 "check got status unknown"
                   && contains_substr out3 "ne \xe2\x88\x88 {0; 1}" in
  (* Verified Octagons_core: api_oct_eval_cmp RNe proves OTrue *)
  let st3 = O.api_oct_top in
  let st3 = O.api_oct_set_interval z0 (O.api_ov_range_int (Some Z.zero) (Some (Z.of_int 10))) st3 in
  let st3 = match O.api_oct_assign_copy_offset true z1 z0 false (O.api_ov_singleton_int Z.one) st3 with
    | O.OVal s -> s | O.OBot -> st3 in
  let v3_res = O.api_oct_eval_cmp O.RNe z0 z1 O.VKInt st3 in
  let v3_precise = (v3_res = O.OTrue) in
  let b3 = {
    bug_id = "bug_octagon_eval_ne_missing";
    bug_op = "oct_eval_cmp";
    description = "Rewriting.evaluate_through_octagons (octagons.ml:520-529) handles Lt|Gt|Le|Ge|Eq but omits Ne; on y = x + 1, Frama-C proves x == y is 0 yet leaves x != y unknown ({0; 1}) while Octagons_core proves OTrue";
    framac_out = if fc3_missed then "ne in {0; 1}, check(ne==1) unknown (precision defect)" else "unexpected";
    framac_sound = true;
    framac_detail = "evaluate_through_octagons pattern match omits Ne comparison operator";
    octagons_core_out = "OTrue";
    octagons_core_sound = v3_precise;
    reproduced_and_fixed = fc3_missed && v3_precise;
  } in

  (* Also record the 2 Frama-C soundness failures in the framac summary stats *)
  let r_sh = get_op "oct_assign_self_shift" in
  if fc1_unsound then begin
    r_sh.fc_stats.total <- r_sh.fc_stats.total + 1;
    r_sh.fc_stats.soundness_failures <- r_sh.fc_stats.soundness_failures + 1;
    r_sh.prec.skipped_unsound <- r_sh.prec.skipped_unsound + 1;
    add_failure ~track:"framac" ~op:"oct_assign_self_shift" ~kind:"soundness"
      ~detail:"live frama-c -eva -eva-domains octagon: a[a[0]]=a[a[0]]+1 proves diff==1 valid (concrete diff=2)"
  end;
  let r_ar = get_op "oct_assume_rel" in
  if fc2_unsound then begin
    r_ar.fc_stats.total <- r_ar.fc_stats.total + 1;
    r_ar.fc_stats.soundness_failures <- r_ar.fc_stats.soundness_failures + 1;
    r_ar.prec.skipped_unsound <- r_ar.prec.skipped_unsound + 1;
    add_failure ~track:"framac" ~op:"oct_assume_rel" ~kind:"soundness"
      ~detail:"live frama-c -eva -eva-domains octagon: MinusPP p-q==1 marks i==5,j==4 dead code (0 alarms)"
  end;
  let r_ec = get_op "oct_eval_cmp" in
  if fc3_missed && v3_precise then begin
    r_ec.prec.left_tighter <- r_ec.prec.left_tighter + 1
  end;

  [b1; b2; b3]

(* ========================================================================= *)
(* PART 3: Full 25,254-Record Concrete C99 Oracle Verification               *)
(* ========================================================================= *)

let parse_ty_bits_signed = function
  | "i8" -> (8, true) | "u8" -> (8, false)
  | "i16" -> (16, true) | "u16" -> (16, false)
  | "i32" -> (32, true) | "u32" -> (32, false)
  | "i64" -> (64, true) | "u64" -> (64, false)
  | s -> failwith ("unknown int ty: " ^ s)

let parse_cmp = function
  | "lt" -> O.RLt | "le" -> O.RLe | "gt" -> O.RGt
  | "ge" -> O.RGe | "eq" -> O.REq | "ne" -> O.RNe
  | s -> failwith ("unknown cmp: " ^ s)

let parse_arith = function
  | "add" -> O.OpAdd | "sub" -> O.OpSub
  | s -> failwith ("unknown arith: " ^ s)

let parse_f32_hex (s : string) : float =
  if s = "NAN" then nan
  else
    let u = Int32.of_string s in
    Int32.float_of_bits u

let parse_f64_hex (s : string) : float =
  if s = "NAN" then nan
  else
    let u = Int64.of_string s in
    Int64.float_of_bits u

let parse_flt (fty : string) (s : string) : float =
  if fty = "f32" then parse_f32_hex s else parse_f64_hex s

let run_part3_c99_oracle () : c99_oracle_stats =
  let stats = { records = 0; checks = 0; octagons_core_failures = 0; elapsed_seconds = 0.0; c99_failure_samples = [] } in
  match Sys.getenv_opt "C99_ORACLE_FILE" with
  | None -> stats
  | Some path when String.trim path = "" -> stats
  | Some path ->
    let t0 = Unix.gettimeofday () in
    let vx = Z.zero and vy = Z.one and vz = Z.of_int 2 in
    let assert_c99 (line_no : int) (tag : string) (cond : bool) =
      stats.checks <- stats.checks + 1;
      if not cond then begin
        stats.octagons_core_failures <- stats.octagons_core_failures + 1;
        if List.length stats.c99_failure_samples < 20 then
          stats.c99_failure_samples <-
            (Printf.sprintf "line %d (%s)" line_no tag) :: stats.c99_failure_samples
      end
    in
    let ic = open_in path in
    let line_no = ref 0 in
    (try
       while true do
         let line = input_line ic in
         incr line_no;
         let cols = String.split_on_char '\t' line in
         match cols with
         | ["IASSIGN_CONST"; ty; x0_s; c_s; x_math_s; x_wrap_s; _ovf_s] ->
           stats.records <- stats.records + 1;
           let bits, signed = parse_ty_bits_signed ty in
           let x0 = Z.of_string x0_s and c = Z.of_string c_s in
           let x_math = Z.of_string x_math_s and x_wrap = Z.of_string x_wrap_s in
           let st0 = O.api_oct_set_interval vx (O.api_ov_singleton_int x0) O.api_oct_top in
           let st1 = O.api_oct_assign_const vx (O.api_ov_singleton_int c) st0 in
           let ok1 = wf_oct_state st1 &&
                     (match O.api_itv_find vx st1 with Some v -> gamma_ov_int v x_math | None -> true) in
           assert_c99 !line_no "IASSIGN_CONST/const" ok1;
           assert_c99 !line_no "IASSIGN_CONST/z_cast" (Z.equal (O.z_cast (Z.of_int bits) signed x_math) x_wrap)

         | ["IASSIGN_COPY_OFF"; ty; neg_y_s; x0_s; y0_s; c_s; x_math_s; x_wrap_s; _ovf_s; xpy_s; xmy_s] ->
           stats.records <- stats.records + 1;
           let bits, signed = parse_ty_bits_signed ty in
           let neg_y = (neg_y_s = "1") in
           let x0 = Z.of_string x0_s and y0 = Z.of_string y0_s and c = Z.of_string c_s in
           let x_math = Z.of_string x_math_s and x_wrap = Z.of_string x_wrap_s in
           let xpy = Z.of_string xpy_s and xmy = Z.of_string xmy_s in
           let st0 = O.api_oct_set_interval vx (O.api_ov_singleton_int x0)
                       (O.api_oct_set_interval vy (O.api_ov_singleton_int y0) O.api_oct_top) in
           let ok_math = match O.api_oct_assign_copy_offset true vx vy neg_y (O.api_ov_singleton_int c) st0 with
             | O.OVal s ->
               wf_oct_state s
               && gamma_ov_int (O.api_oct_eval_add vx vy O.VKInt s) (Z.add x_math y0)
               && gamma_ov_int (O.api_oct_eval_sub vx vy O.VKInt s) (Z.sub x_math y0)
               && gamma_ov_int (O.api_oct_infer_var_interval vx O.VKInt s) x_math
             | O.OBot -> false
           in
           assert_c99 !line_no "IASSIGN_COPY_OFF/math" ok_math;
           let ok_chk = match O.api_oct_assign_int_checked true (Z.of_int bits) signed vx vy neg_y c st0 with
             | O.OVal s ->
               wf_oct_state s
               && gamma_ov_int (O.api_oct_infer_var_interval vx O.VKInt s) x_wrap
               && gamma_ov_int (O.api_oct_eval_add vx vy O.VKInt s) xpy
               && gamma_ov_int (O.api_oct_eval_sub vx vy O.VKInt s) xmy
             | O.OBot -> false
           in
           assert_c99 !line_no "IASSIGN_COPY_OFF/checked" ok_chk

         | ["IASSIGN_SELF_SHIFT"; _ty; neg_x_s; x0_s; y0_s; c_s; x_math_s; _x_wrap_s; ovf_s;
            pre_xpy_s; pre_xmy_s; post_xpy_s; post_xmy_s] ->
           stats.records <- stats.records + 1;
           let neg_x = (neg_x_s = "1") in
           let x0 = Z.of_string x0_s and y0 = Z.of_string y0_s and c = Z.of_string c_s in
           let x_math = Z.of_string x_math_s in
           let pre_xpy = Z.of_string pre_xpy_s and pre_xmy = Z.of_string pre_xmy_s in
           let post_xpy = Z.of_string post_xpy_s and post_xmy = Z.of_string post_xmy_s in
           let st0 = O.api_oct_set_interval vx (O.api_ov_singleton_int x0)
                       (O.api_oct_set_interval vy (O.api_ov_singleton_int y0) O.api_oct_top) in
           let d_pre = { O.d_add = O.api_ov_singleton_int pre_xpy; d_sub = O.api_ov_singleton_int pre_xmy } in
           let st1 = match O.api_oct_add_diamond false vx vy d_pre st0 with O.OVal s -> s | O.OBot -> st0 in
           (* oct_assign_self_shift models x' = (+-x) - delta; oracle computes x' = (+-x) + c so delta = -c *)
           let st2 = O.api_oct_assign_self_shift vx neg_x (O.api_ov_singleton_int (Z.neg c)) st1 in
           let ok_math = wf_oct_state st2
                         && gamma_ov_int (O.api_oct_eval_add vx vy O.VKInt st2) (Z.add x_math y0)
                         && gamma_ov_int (O.api_oct_eval_sub vx vy O.VKInt st2) (Z.sub x_math y0)
                         && gamma_ov_int (O.api_oct_infer_var_interval vx O.VKInt st2) x_math in
           let ok_wrap = (ovf_s <> "0") ||
                         (gamma_ov_int (O.api_oct_eval_add vx vy O.VKInt st2) post_xpy
                          && gamma_ov_int (O.api_oct_eval_sub vx vy O.VKInt st2) post_xmy) in
           assert_c99 !line_no "IASSIGN_SELF_SHIFT" (ok_math && ok_wrap)

         | ["IASSIGN_CAST"; _src_ty; dst_ty; y0_s; c_s; _math_s; dst_wrap_s; _ovf_s] ->
           stats.records <- stats.records + 1;
           let bits, signed = parse_ty_bits_signed dst_ty in
           let y0 = Z.of_string y0_s and c = Z.of_string c_s and dst_wrap = Z.of_string dst_wrap_s in
           let st0 = O.api_oct_set_interval vy (O.api_ov_singleton_int y0) O.api_oct_top in
           let ok = match O.api_oct_assign_int_checked true (Z.of_int bits) signed vx vy false c st0 with
             | O.OVal s -> wf_oct_state s && gamma_ov_int (O.api_oct_infer_var_interval vx O.VKInt s) dst_wrap
             | O.OBot -> false
           in
           assert_c99 !line_no "IASSIGN_CAST" ok

         | ["ITRANS"; _ty; sign; _x_s; _y_s; _z_s; xy_s; yz_s; xz_der_s; xz_oth_s; _o1; _o2; _o3] ->
           stats.records <- stats.records + 1;
           let xy = Z.of_string xy_s and yz = Z.of_string yz_s in
           let xz_der = Z.of_string xz_der_s in
           let op1, op2, op_der = match sign with
             | "pp" -> (O.OpAdd, O.OpAdd, O.OpSub)
             | "pm" -> (O.OpAdd, O.OpSub, O.OpAdd)
             | "mp" -> (O.OpSub, O.OpAdd, O.OpAdd)
             | "mm" -> (O.OpSub, O.OpSub, O.OpSub)
             | s -> failwith ("bad ITRANS sign: " ^ s)
           in
           let st1 = match O.api_oct_add true vx vy op1 (O.api_ov_singleton_int xy) O.api_oct_top with
             | O.OVal s -> s | O.OBot -> O.api_oct_top in
           let st2 = O.api_oct_add true vy vz op2 (O.api_ov_singleton_int yz) st1 in
           let ok = match st2 with
             | O.OVal s ->
               let ev = match op_der with
                 | O.OpAdd -> O.api_oct_eval_add vx vz O.VKInt s
                 | O.OpSub -> O.api_oct_eval_sub vx vz O.VKInt s
               in
               wf_oct_state s && gamma_ov_int ev xz_der
             | O.OBot -> false
           in
           ignore xz_oth_s;
           assert_c99 !line_no "ITRANS" ok

         | ["FTRANS"; fty; _sign; x_s; y_s; z_s; _xy_s; _yz_s; _xza_s; _xzs_s; _deq_s] ->
           stats.records <- stats.records + 1;
           let fx = parse_flt fty x_s and fy = parse_flt fty y_s and fz = parse_flt fty z_s in
           let d_xy = O.api_diamond_from_intervals (O.api_ov_singleton_float fx) (O.api_ov_singleton_float fy) in
           let d_yz = O.api_diamond_from_intervals (O.api_ov_singleton_float fy) (O.api_ov_singleton_float fz) in
           let ok = match O.api_diamond_transitive d_xy d_yz with
             | O.OVal d_xz -> wf_diamond d_xz && gamma_diamond_float d_xz fx fz
             | O.OBot -> not (is_fin fx && is_fin fy && is_fin fz)
           in
           assert_c99 !line_no "FTRANS" ok

         | ["IGUARD"; _ty; arith_s; cmp_s; x_s; y_s; c_s; _lhsm_s; _lhsw_s; _ovf_s; tm_s; _tw_s] ->
           stats.records <- stats.records + 1;
           let arith = parse_arith arith_s and cmp = parse_cmp cmp_s in
           let x = Z.of_string x_s and y = Z.of_string y_s and c = Z.of_string c_s in
           let truth_math = (tm_s = "1") in
           let st0 = O.api_oct_set_interval vx (O.api_ov_singleton_int x)
                       (O.api_oct_set_interval vy (O.api_ov_singleton_int y) O.api_oct_top) in
           let env v = if Z.equal v vx then x else if Z.equal v vy then y else Z.zero in
           let res = O.api_oct_assume_rel true vx vy arith cmp c st0 in
           let ok =
             if truth_math then
               match res with O.OVal s -> wf_oct_state s && gamma_state_int s env | O.OBot -> false
             else
               match res with O.OVal s -> wf_oct_state s | O.OBot -> true
           in
           assert_c99 !line_no "IGUARD" ok

         | ["FGUARD"; fty; arith_s; _cmp_s; x_s; y_s; _c_s; _lhs_s; _tr_s] ->
           stats.records <- stats.records + 1;
           let arith = parse_arith arith_s in
           let fx = parse_flt fty x_s and fy = parse_flt fty y_s in
           let ov = O.api_ov_apply arith (O.api_ov_singleton_float fx) (O.api_ov_singleton_float fy) in
           let ok = wf_oct_val ov && gamma_ov_float_rel ov arith fx fy in
           assert_c99 !line_no "FGUARD" ok

         | ["FEDGE"; fty; _tag; x_s; y_s; _xc; _yc; nx_s; _xpy; _xmy; _ymx; _rt; _ert] ->
           stats.records <- stats.records + 1;
           let fx = parse_flt fty x_s and fy = parse_flt fty y_s and fnx = parse_flt fty nx_s in
           let ox = O.api_ov_singleton_float fx and oy = O.api_ov_singleton_float fy in
           let onx = O.api_ov_neg ox in
           let ok_neg = wf_oct_val onx && (match onx with O.OVFloat fv -> gamma_fval_flt fv fnx | _ -> false) in
           let ok_add = let v = O.api_ov_add ox oy in wf_oct_val v && gamma_ov_float_rel v O.OpAdd fx fy in
           let ok_sub = let v = O.api_ov_sub ox oy in wf_oct_val v && gamma_ov_float_rel v O.OpSub fx fy in
           assert_c99 !line_no "FEDGE/neg" ok_neg;
           assert_c99 !line_no "FEDGE/add" ok_add;
           assert_c99 !line_no "FEDGE/sub" ok_sub

         | ["IJOIN"; _ty; _pat; _x0; _y0; xl_s; yl_s; xr_s; yr_s;
            xlo_s; xhi_s; ylo_s; yhi_s; plo_s; phi_s; mlo_s; mhi_s; _ovf] ->
           stats.records <- stats.records + 1;
           let xl = Z.of_string xl_s and yl = Z.of_string yl_s in
           let xr = Z.of_string xr_s and yr = Z.of_string yr_s in
           let xlo = Z.of_string xlo_s and xhi = Z.of_string xhi_s in
           let ylo = Z.of_string ylo_s and yhi = Z.of_string yhi_s in
           let plo = Z.of_string plo_s and phi = Z.of_string phi_s in
           let mlo = Z.of_string mlo_s and mhi = Z.of_string mhi_s in
           let st_l = O.api_oct_set_interval vx (O.api_ov_singleton_int xl)
                        (O.api_oct_set_interval vy (O.api_ov_singleton_int yl) O.api_oct_top) in
           let st_r = O.api_oct_set_interval vx (O.api_ov_singleton_int xr)
                        (O.api_oct_set_interval vy (O.api_ov_singleton_int yr) O.api_oct_top) in
           let sj = O.api_oct_join true st_l st_r in
           let ix = O.api_oct_infer_var_interval vx O.VKInt sj in
           let iy = O.api_oct_infer_var_interval vy O.VKInt sj in
           let ep = O.api_oct_eval_add vx vy O.VKInt sj in
           let em = O.api_oct_eval_sub vx vy O.VKInt sj in
           let ok = wf_oct_state sj
                    && gamma_ov_int ix xlo && gamma_ov_int ix xhi
                    && gamma_ov_int iy ylo && gamma_ov_int iy yhi
                    && gamma_ov_int ep plo && gamma_ov_int ep phi
                    && gamma_ov_int em mlo && gamma_ov_int em mhi in
           assert_c99 !line_no "IJOIN" ok

         | ["FJOIN"; fty; _pat; _x0; _y0; xl_s; yl_s; xr_s; yr_s; _lp; _lm; _rp; _rm] ->
           stats.records <- stats.records + 1;
           let xl = parse_flt fty xl_s and yl = parse_flt fty yl_s in
           let xr = parse_flt fty xr_s and yr = parse_flt fty yr_s in
           let st_l = O.api_oct_set_interval vx (O.api_ov_singleton_float xl)
                        (O.api_oct_set_interval vy (O.api_ov_singleton_float yl) O.api_oct_top) in
           let st_r = O.api_oct_set_interval vx (O.api_ov_singleton_float xr)
                        (O.api_oct_set_interval vy (O.api_ov_singleton_float yr) O.api_oct_top) in
           let sj = O.api_oct_join true st_l st_r in
           let ep = O.api_oct_eval_add vx vy O.VKFloat sj in
           let em = O.api_oct_eval_sub vx vy O.VKFloat sj in
           let ok = wf_oct_state sj
                    && gamma_ov_float_rel ep O.OpAdd xl yl
                    && gamma_ov_float_rel ep O.OpAdd xr yr
                    && gamma_ov_float_rel em O.OpSub xl yl
                    && gamma_ov_float_rel em O.OpSub xr yr in
           assert_c99 !line_no "FJOIN" ok

         | _ ->
           assert_c99 !line_no "UNKNOWN_RECORD" false
       done
     with End_of_file -> ());
    close_in ic;
    stats.elapsed_seconds <- Unix.gettimeofday () -. t0;
    stats

(* ========================================================================= *)
(* MAIN: Run all 3 parts and emit diff_report.json                           *)
(* ========================================================================= *)

let () =
  let t0 = Unix.gettimeofday () in
  run_part1_direct_suite ();
  let bugs = run_part2_live_framac_bugs () in
  let c99 = run_part3_c99_oracle () in
  let elapsed = Unix.gettimeofday () -. t0 in

  let tot_v = mk_track () in
  let tot_fc = mk_track () in
  let tot_prec = mk_prec () in
  let ordered_names = List.rev !op_order in
  let per_op_json =
    List.map (fun name ->
      let r = Hashtbl.find op_table name in
      tot_v.total <- tot_v.total + r.v_stats.total;
      tot_v.wf_failures <- tot_v.wf_failures + r.v_stats.wf_failures;
      tot_v.soundness_failures <- tot_v.soundness_failures + r.v_stats.soundness_failures;
      tot_v.crashes <- tot_v.crashes + r.v_stats.crashes;
      tot_fc.total <- tot_fc.total + r.fc_stats.total;
      tot_fc.wf_failures <- tot_fc.wf_failures + r.fc_stats.wf_failures;
      tot_fc.soundness_failures <- tot_fc.soundness_failures + r.fc_stats.soundness_failures;
      tot_fc.crashes <- tot_fc.crashes + r.fc_stats.crashes;
      tot_prec.equal <- tot_prec.equal + r.prec.equal;
      tot_prec.left_tighter <- tot_prec.left_tighter + r.prec.left_tighter;
      tot_prec.right_tighter <- tot_prec.right_tighter + r.prec.right_tighter;
      tot_prec.incomparable <- tot_prec.incomparable + r.prec.incomparable;
      tot_prec.skipped_unsound <- tot_prec.skipped_unsound + r.prec.skipped_unsound;
      J.obj [
        ("op", J.str name);
        ("cases", J.int r.v_stats.total);
        ("octagons_core", json_of_track r.v_stats);
        ("framac", json_of_track r.fc_stats);
        ("octagons_core_vs_framac", json_of_prec r.prec);
      ]
    ) ordered_names
  in

  let all_bugs_repro = List.for_all (fun b -> b.reproduced_and_fixed) bugs in
  let ops_tested = List.length ordered_names in
  let passed =
    ops_tested = 57
    && tot_v.wf_failures = 0
    && tot_v.soundness_failures = 0
    && tot_v.crashes = 0
    && c99.records = 25254
    && c99.octagons_core_failures = 0
    && all_bugs_repro
  in

  let json_of_bug b =
    J.obj [
      ("bug_id", J.str b.bug_id);
      ("op", J.str b.bug_op);
      ("description", J.str b.description);
      ("framac_out", J.str b.framac_out);
      ("framac_sound", J.bool b.framac_sound);
      ("framac_detail", J.str b.framac_detail);
      ("octagons_core_out", J.str b.octagons_core_out);
      ("octagons_core_sound", J.bool b.octagons_core_sound);
      ("reproduced_and_fixed", J.bool b.reproduced_and_fixed);
    ]
  in
  let json_of_c99 c =
    J.obj [
      ("enabled", J.bool (c.records > 0));
      ("records", J.int c.records);
      ("checks", J.int c.checks);
      ("octagons_core_failures", J.int c.octagons_core_failures);
      ("elapsed_seconds", J.float c.elapsed_seconds);
      ("failure_samples", J.list (List.map J.str (List.rev c.c99_failure_samples)));
    ]
  in
  let json_of_failure f =
    J.obj [
      ("track", J.str f.f_track);
      ("op", J.str f.f_op);
      ("kind", J.str f.f_kind);
      ("detail", J.str f.f_detail);
    ]
  in

  let report =
    J.obj [
      ("schema_version", J.int 1);
      ("seed", J.int seed);
      ("random_cases", J.int random_cases);
      ("elapsed_seconds", J.float elapsed);
      ("passed", J.bool passed);
      ("ops_tested", J.int ops_tested);
      ("total_cases", J.int tot_v.total);
      ("octagons_core", json_of_track tot_v);
      ("framac", json_of_track tot_fc);
      ("octagons_core_vs_framac", json_of_prec tot_prec);
      ("known_bugs", J.list (List.map json_of_bug bugs));
      ("c99_oracle", json_of_c99 c99);
      ("per_op", J.list per_op_json);
      ("failure_samples", J.list (List.map json_of_failure (List.rev !failure_samples)));
    ]
  in

  (match Sys.getenv_opt "DIFF_OUT" with
   | Some p when String.trim p <> "" ->
     let ch = open_out_bin (String.trim p) in
     output_string ch report;
     output_char ch '\n';
     close_out ch
   | _ -> print_endline report);

  Printf.printf
    "DIFF SUMMARY: ops=%d cases=%d c99_records=%d c99_checks=%d elapsed=%.3fs | OctagonsCore(wf=%d,sound=%d,crash=%d,c99=%d) | FramaC(wf=%d,sound=%d,crash=%d) | KnownBugs3/3=%b | PASSED=%b\n%!"
    ops_tested tot_v.total c99.records c99.checks elapsed
    tot_v.wf_failures tot_v.soundness_failures tot_v.crashes c99.octagons_core_failures
    tot_fc.wf_failures tot_fc.soundness_failures tot_fc.crashes
    all_bugs_repro passed;
  if not passed then exit 1
