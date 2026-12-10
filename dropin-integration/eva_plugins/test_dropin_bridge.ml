(* Offline boundary property-test executable for Dropin_bridge against
   Frama-C 35.0~~dev's real Ival, Fval, Cvalue.V, and Locations.Zone
   (Memory_zone). Runs inside framac-dropin-src:local with --network=none.

   Verifies 1,000+ deterministic and edge-case inputs:
     - 100% round-trip soundness: is_included orig (of_core (to_core orig))
     - 0 unexpected exceptions
     - Pure-float guard correctness (Ival.is_float Ival.zero trap)
     - Exact bit distinction between +0.0 and -0.0
     - Normalization of singleton modu=0 to modu>0 *)

open Frama_c_kernel
module B = Dropin_bridge

let total = ref 0
let failures = ref 0

let check name cond =
  incr total;
  if not cond then (
    incr failures;
    Printf.eprintf "[FAIL] %s\n%!" name
  )

let check_no_exn name f =
  try check name (f ())
  with exn ->
    incr total;
    incr failures;
    Printf.eprintf "[FAIL/EXN] %s: %s\n%!" name (Printexc.to_string exn)

(* Deterministic LCG PRNG *)
let seed = ref 0x5EED1234L
let next_u63 () =
  seed := Int64.add (Int64.mul !seed 6364136223846793005L) 1442695040888963407L;
  Int64.logand (Int64.shift_right_logical !seed 1) 0x7fffffffffffffffL

let next_int n = Int64.to_int (Int64.rem (next_u63 ()) (Int64.of_int n))
let next_bool () = next_int 2 = 0

let next_z () =
  match next_int 8 with
  | 0 -> Z.zero
  | 1 -> Z.one
  | 2 -> Z.minus_one
  | 3 -> Z.of_int (next_int 1024 - 512)
  | 4 -> Z.of_int64 (Int64.sub (next_u63 ()) 0x3fffffffffffffffL)
  | 5 -> Z.shift_left Z.one (next_int 70)
  | 6 -> Z.neg (Z.shift_left Z.one (next_int 70))
  | _ -> Z.of_int (next_int 65536 - 32768)

let next_float () =
  let samples = [|
    0.0; -0.0; 1.0; -1.0; 0.5; -0.5; 3.141592653589793; -1e100; 1e100;
    Float.min_float; -. Float.min_float; Float.max_float; -. Float.max_float;
    Int64.float_of_bits 1L; (* smallest positive binary64 subnormal *)
    Int64.float_of_bits (Int64.logor Int64.min_int 1L); (* smallest negative subnormal *)
    Int64.float_of_bits 0x000fffffffffffffL; (* largest subnormal *)
    neg_infinity; infinity
  |] in
  if next_int 3 < 2 then samples.(next_int (Array.length samples))
  else
    let bits = Int64.logand (next_u63 ()) 0x7fefffffffffffffL in
    let signed = if next_bool () then Int64.logor bits Int64.min_int else bits in
    Int64.float_of_bits signed

let make_dummy_bases n =
  Array.init n (fun i ->
    let vi = Cil.makeGlobalVar ~source:false (Printf.sprintf "bridge_var_%d" i) Cil_const.intType in
    Base.register_memory_var vi (Base.Known (Z.zero, Z.of_int 255)))

let check_ival_int name iv =
  check_no_exn name (fun () ->
    match B.ival_to_bounds iv with
    | None -> Ival.is_bottom iv || B.is_pure_float_ival iv
    | Some b ->
      Z.sign b.B.ib_modu > 0
      && Z.sign b.B.ib_rem >= 0
      && Z.compare b.B.ib_rem b.B.ib_modu < 0
      && Ival.is_included iv (B.bounds_to_ival b))

let check_fval name fv =
  check_no_exn name (fun () ->
    let fb = B.fval_to_bits fv in
    let rt = B.bits_to_fval fb in
    Fval.is_included fv rt)

let check_cval name cv =
  check_no_exn name (fun () ->
    let core = B.cval_to_core_checked cv in
    let rt = B.cval_of_core core in
    Cvalue.V.is_included cv rt)

let check_zone name z =
  check_no_exn name (fun () ->
    let core = B.zone_to_core z in
    let rt = B.zone_of_core core in
    Memory_zone.is_included z rt)

let run_all () =
  Ast.compute ();
  (* 1. Mandatory Ival & pure-float edge cases *)
  check "pure_float_guard: Ival.zero is NOT pure float" (not (B.is_pure_float_ival Ival.zero));
  check "pure_float_guard: Ival.bottom is NOT pure float" (not (B.is_pure_float_ival Ival.bottom));
  check "pure_float_guard: Ival.top is NOT pure float" (not (B.is_pure_float_ival Ival.top));
  check "pure_float_guard: Fval.minus_zero IS pure float"
    (B.is_pure_float_ival (Ival.inject_float Fval.minus_zero));
  check "pure_float_guard: Fval.nan IS pure float"
    (B.is_pure_float_ival (Ival.inject_float Fval.nan));
  check "pure_float_guard: Fval.plus_zero normalizes to Ival.zero (not pure float)"
    (not (B.is_pure_float_ival (Ival.inject_float Fval.plus_zero)));
  check "float_to_bits: +0.0 <> -0.0"
    (not (Z.equal (B.float_to_bits 0.0) (B.float_to_bits (-0.0))));

  let int_min32 = Z.neg (Z.shift_left Z.one 31) in
  let int_max32 = Z.pred (Z.shift_left Z.one 31) in
  let int_min64 = Z.neg (Z.shift_left Z.one 63) in
  let int_max64 = Z.pred (Z.shift_left Z.one 63) in
  let uint64_max = Z.pred (Z.shift_left Z.one 64) in
  let int_edges = [
    ("Ival.zero", Ival.zero);
    ("Ival.bottom", Ival.bottom);
    ("Ival.top", Ival.top);
    ("Ival.singleton(-1)", Ival.inject_singleton Z.minus_one);
    ("Ival.INT_MIN", Ival.inject_singleton int_min32);
    ("Ival.INT_MAX", Ival.inject_singleton int_max32);
    ("Ival.INT64_MIN", Ival.inject_singleton int_min64);
    ("Ival.INT64_MAX", Ival.inject_singleton int_max64);
    ("Ival.UINT64_MAX", Ival.inject_singleton uint64_max);
    ("Ival.[INT_MIN..INT_MAX]", Ival.inject_range (Some int_min32) (Some int_max32));
    ("Ival.[0..UINT64_MAX]", Ival.inject_range (Some Z.zero) (Some uint64_max));
    ("Ival.(-inf..0]", Ival.inject_range None (Some Z.zero));
    ("Ival.[0..+inf)", Ival.inject_range (Some Z.zero) None);
    ("Ival.mod_stride_even", Ival.inject_interval ~min:(Some (Z.of_int (-10))) ~max:(Some (Z.of_int 10)) ~rem:Z.zero ~modu:(Z.of_int 2));
    ("Ival.mod_stride_odd", Ival.inject_interval ~min:(Some (Z.of_int (-9))) ~max:(Some (Z.of_int 11)) ~rem:Z.one ~modu:(Z.of_int 2));
    ("Ival.small_set", Ival.join (Ival.inject_singleton (Z.of_int (-7))) (Ival.inject_singleton (Z.of_int 13)));
  ] in
  List.iter (fun (n, iv) ->
    check_ival_int ("edge_" ^ n) iv;
    check_cval ("edge_cval_" ^ n) (Cvalue.V.inject_ival iv)) int_edges;

  (* Verify Ival.zero gives exact singleton bounds [0..0] with modu=1 *)
  check "edge_Ival.zero_exact_bounds" (
    match B.ival_to_bounds Ival.zero with
    | Some { B.ib_min = Some a; ib_max = Some b; ib_rem; ib_modu } ->
      Z.equal a Z.zero && Z.equal b Z.zero && Z.equal ib_rem Z.zero && Z.equal ib_modu Z.one
    | _ -> false);

  (* 2. Mandatory Fval edge cases *)
  let sub_pos = Fval.F.of_float (Int64.float_of_bits 1L) in
  let sub_neg = Fval.F.of_float (Int64.float_of_bits (Int64.logor Int64.min_int 1L)) in
  let fval_edges = [
    ("Fval.plus_zero", Fval.plus_zero);
    ("Fval.minus_zero", Fval.minus_zero);
    ("Fval.zeros", Fval.zeros);
    ("Fval.nan", Fval.nan);
    ("Fval.top", Fval.top);
    ("Fval.neg_inf_to_pos_inf_no_nan",
      Fval.inject ~nan:false Fval.Double (Fval.F.of_float neg_infinity) (Fval.F.of_float infinity));
    ("Fval.neg_inf_to_pos_inf_nan",
      Fval.inject ~nan:true Fval.Double (Fval.F.of_float neg_infinity) (Fval.F.of_float infinity));
    ("Fval.subnormal_pos", Fval.inject_singleton sub_pos);
    ("Fval.subnormal_neg", Fval.inject_singleton sub_neg);
    ("Fval.subnormal_span", Fval.inject ~nan:false Fval.Double sub_neg sub_pos);
    ("Fval.single_span",
      Fval.inject ~nan:true Fval.Single (Fval.F.of_float (-1.5)) (Fval.F.of_float 2.25));
  ] in
  List.iter (fun (n, fv) ->
    check_fval ("edge_" ^ n) fv;
    check_cval ("edge_cval_" ^ n) (Cvalue.V.inject_float fv)) fval_edges;

  (* 3. Mandatory Cvalue.V & Zone edge cases (multi-base, garbled mix, bitfields) *)
  let bases = make_dummy_bases 8 in
  let bset_all = Array.fold_left (fun s b -> Base.Hptset.add b s) Base.Hptset.empty bases in
  let bset_sub = Base.Hptset.add bases.(0) (Base.Hptset.singleton bases.(3)) in
  check_cval "edge_Cvalue.V.top" Cvalue.V.top;
  check_cval "edge_Cvalue.V.bottom" Cvalue.V.bottom;
  check_cval "edge_Cvalue.V.garbled_mix_sub" (Cvalue.V.inject_top_origin Origin.unknown bset_sub);
  check_cval "edge_Cvalue.V.garbled_mix_all" (Cvalue.V.inject_top_origin Origin.unknown bset_all);
  let multi_cv =
    Cvalue.V.join
      (Cvalue.V.join (Cvalue.V.inject_ival (Ival.inject_range (Some int_min32) (Some int_max32)))
         (Cvalue.V.inject bases.(0) (Ival.inject_singleton (Z.of_int 4))))
      (Cvalue.V.join (Cvalue.V.inject bases.(2) Ival.top)
         (Cvalue.V.inject bases.(5) (Ival.inject_interval ~min:(Some Z.zero) ~max:(Some (Z.of_int 64)) ~rem:Z.zero ~modu:(Z.of_int 4))))
  in
  check_cval "edge_Cvalue.V.multi_base_map" multi_cv;

  (* Bijective base interning check *)
  check "bijective_bid: Base.null -> 0" (Z.equal (B.bijective_bid Base.null) Z.zero);
  check "bijective_bid: non-null >= 1 & roundtrip"
    (Array.for_all (fun b ->
       let id = B.bijective_bid b in
       Z.sign id > 0 && B.base_of_bijective_bid id = Some b) bases);
  check "varinfo_of_bijective_bid: roundtrip on registered var base"
    (match bases.(0) with
     | Base.Var (vi, _) ->
       let id = B.bijective_bid_vi vi in
       B.varinfo_of_bijective_bid id = Some vi
       && B.classify_base_kind bases.(0) = B.BKGlobal
       && B.classify_base_validity (Base.validity bases.(0)) = B.BVKnown (Z.zero, Z.of_int 255)
     | _ -> false);
  check "classify_base_kind: Base.null -> BKNull"
    (B.classify_base_kind Base.null = B.BKNull);

  (* IEEE-754 unsigned f32/f64 bit roundtrip & single_exact *)
  let check_f32_rt name f =
    let bits = B.f32_bits_of_float f in
    let rt = B.float_of_f32_bits bits in
    check name
      (Z.sign bits >= 0
       && Int32.equal (Int32.bits_of_float f) (Int32.bits_of_float rt))
  in
  check_f32_rt "f32_bits_rt: +0.0" 0.0;
  check_f32_rt "f32_bits_rt: -0.0" (-0.0);
  check_f32_rt "f32_bits_rt: -1.5" (-1.5);
  check_f32_rt "f32_bits_rt: +inf" infinity;
  check_f32_rt "f32_bits_rt: -inf" neg_infinity;
  let check_f64_rt name f =
    let bits = B.f64_bits_of_float_u f in
    let rt = B.float_of_f64_bits_u bits in
    check name
      (Z.sign bits >= 0
       && Int64.equal (Int64.bits_of_float f) (Int64.bits_of_float rt))
  in
  check_f64_rt "f64_bits_rt: +0.0" 0.0;
  check_f64_rt "f64_bits_rt: -0.0" (-0.0);
  check_f64_rt "f64_bits_rt: pi" 3.141592653589793;
  check_f64_rt "f64_bits_rt: -inf" neg_infinity;
  check "single_exact: 1.5 is exact" (B.single_exact 1.5);
  check "single_exact: -0.0 is exact" (B.single_exact (-0.0));
  check "single_exact: pi is not single-exact" (not (B.single_exact 3.141592653589793));

  (* Generic Make_ptree_hc canonical sharing and tagging *)
  let module Toy = struct
    type t = E | L of Z.t * int | Br of Z.t * Z.t * t * t
    module Hc = B.Make_ptree_hc (struct
      type node = t
      type value = int
      let empty = E
      let destr = function
        | E -> `Empty
        | L (k, v) -> `Leaf (k, v)
        | Br (p, b, l, r) -> `Branch (p, b, l, r)
      let mk_leaf k v = L (k, v)
      let mk_branch p b l r = Br (p, b, l, r)
      let intern_val v = v
      let hash_val v = v
      let val_phys_eq = Int.equal
      let initial_size = 32
    end)
  end in
  let l1a = Toy.Hc.intern (Toy.L (Z.of_int 1, 42)) in
  let l1b = Toy.Hc.intern (Toy.L (Z.of_int 1, 42)) in
  let l2 = Toy.Hc.intern (Toy.L (Z.of_int 2, 99)) in
  let b1 = Toy.Hc.intern (Toy.Br (Z.zero, Z.one, l1a, l2)) in
  let b2 = Toy.Hc.intern (Toy.Br (Z.zero, Z.one, l1b, l2)) in
  let b1_fresh = Toy.Br (Z.zero, Z.one, Toy.L (Z.of_int 1, 42), Toy.L (Z.of_int 2, 99)) in
  let b1_rehashed = Toy.Hc.intern_rec b1_fresh in
  check "Make_ptree_hc: equal leaves share physical identity" (Toy.Hc.phys_eq l1a l1b);
  check "Make_ptree_hc: equal branches share physical identity" (Toy.Hc.phys_eq b1 b2);
  check "Make_ptree_hc: intern_rec re-interns unshared tree to canonical node"
    (not (Toy.Hc.phys_eq b1 b1_fresh) && Toy.Hc.phys_eq b1 b1_rehashed);
  check "Make_ptree_hc: Empty tag = 0, non-empty tag > 0 and equal"
    (Toy.Hc.tag_of Toy.E = 0 && Toy.Hc.tag_of b1 > 0 && Toy.Hc.tag_of b1 = Toy.Hc.tag_of b2);
  check "opt_to_bottom / bottom_to_opt roundtrip"
    (B.bottom_to_opt (B.opt_to_bottom (Some 7)) = Some 7
     && B.bottom_to_opt (B.opt_to_bottom None) = None);

  (* Zone edge cases including bitfield/non-byte-aligned zones *)
  let bf_itvs =
    Int_Intervals.join
      (Int_Intervals.inject_bounds (Z.of_int 3) (Z.of_int 11))
      (Int_Intervals.inject_bounds (Z.of_int 17) (Z.of_int 29))
  in
  let zone_edges = [
    ("Zone.bottom", Memory_zone.bottom);
    ("Zone.top", Memory_zone.top);
    ("Zone.of_bases", Memory_zone.of_bases bset_sub);
    ("Zone.bitfield_single_base", Memory_zone.inject bases.(0) bf_itvs);
    ("Zone.bitfield_multi_base",
      Memory_zone.join (Memory_zone.inject bases.(1) bf_itvs)
        (Memory_zone.inject bases.(4) Int_Intervals.top));
    ("Zone.single_bit_offset_1",
      Memory_zone.inject bases.(2) (Int_Intervals.inject_bounds Z.one Z.one));
  ] in
  List.iter (fun (n, z) -> check_zone ("edge_" ^ n) z) zone_edges;

  (* 4. 1,100 deterministic generated property tests *)
  (* 4a. 300 integer Ivals *)
  for i = 0 to 299 do
    let iv =
      match next_int 5 with
      | 0 -> Ival.inject_singleton (next_z ())
      | 1 ->
        let a = next_z () and b = next_z () in
        let lo, hi = if Z.leq a b then a, b else b, a in
        Ival.inject_range (Some lo) (Some hi)
      | 2 ->
        let m = Z.of_int (1 + next_int 32) in
        let r = Z.of_int (next_int (Z.to_int m)) in
        let k1 = Z.of_int (next_int 100 - 50) and k2 = Z.of_int (next_int 100 - 50) in
        let lo = Z.add (Z.mul (Z.min k1 k2) m) r in
        let hi = Z.add (Z.mul (Z.max k1 k2) m) r in
        Ival.inject_interval ~min:(Some lo) ~max:(Some hi) ~rem:r ~modu:m
      | 3 ->
        if next_bool () then Ival.inject_range None (Some (next_z ()))
        else Ival.inject_range (Some (next_z ())) None
      | _ ->
        let iv1 = Ival.inject_singleton (next_z ()) in
        let iv2 = Ival.inject_singleton (next_z ()) in
        let iv3 = Ival.inject_singleton (next_z ()) in
        Ival.join iv1 (Ival.join iv2 iv3)
    in
    check_ival_int (Printf.sprintf "gen_ival_%d" i) iv
  done;

  (* 4b. 250 Fvals *)
  let f32_samples = [|
    neg_infinity; -65536.0; -1024.0; -1.5; -0.5; -0.0; 0.0; 0.5; 1.5; 2.25; 1024.0; 65536.0; infinity
  |] in
  let order_f a b =
    let fa = Fval.F.of_float a and fb = Fval.F.of_float b in
    if Fval.F.compare fa fb <= 0 then fa, fb else fb, fa
  in
  for i = 0 to 249 do
    let fv =
      match next_int 6 with
      | 0 -> Fval.nan
      | 1 -> Fval.top
      | 2 -> Fval.zeros
      | 3 ->
        let a = f32_samples.(next_int (Array.length f32_samples)) in
        let b = f32_samples.(next_int (Array.length f32_samples)) in
        let lo, hi = order_f a b in
        Fval.inject ~nan:(next_bool ()) Fval.Single lo hi
      | _ ->
        let lo, hi = order_f (next_float ()) (next_float ()) in
        Fval.inject ~nan:(next_bool ()) Fval.Double lo hi
    in
    check_fval (Printf.sprintf "gen_fval_%d" i) fv
  done;

  (* 4c. 300 Cvalue.V maps & garbled mixes *)
  for i = 0 to 299 do
    let cv =
      match next_int 6 with
      | 0 -> Cvalue.V.top
      | 1 ->
        let s = ref Base.Hptset.empty in
        for _ = 0 to next_int 4 do
          s := Base.Hptset.add bases.(next_int (Array.length bases)) !s
        done;
        Cvalue.V.inject_top_origin Origin.unknown !s
      | 2 ->
        let lo, hi = order_f (next_float ()) (next_float ()) in
        let fv = Fval.inject ~nan:(next_bool ()) Fval.Double lo hi in
        Cvalue.V.inject_float fv
      | _ ->
        let acc = ref Cvalue.V.bottom in
        let n_entries = 1 + next_int 4 in
        for _ = 1 to n_entries do
          let b = if next_int 4 = 0 then Base.null else bases.(next_int (Array.length bases)) in
          let a = next_z () and c = next_z () in
          let lo, hi = if Z.leq a c then a, c else c, a in
          let iv = if next_int 5 = 0 then Ival.top else Ival.inject_range (Some lo) (Some hi) in
          acc := Cvalue.V.join !acc (Cvalue.V.inject b iv)
        done;
        !acc
    in
    check_cval (Printf.sprintf "gen_cval_%d" i) cv
  done;

  (* 4d. 250 Memory_zones (including bitfields & multi-interval sets) *)
  for i = 0 to 249 do
    let z =
      match next_int 6 with
      | 0 -> Memory_zone.top
      | 1 -> Memory_zone.bottom
      | 2 ->
        let s = ref Base.Hptset.empty in
        for _ = 0 to next_int 4 do
          s := Base.Hptset.add bases.(next_int (Array.length bases)) !s
        done;
        Memory_zone.of_bases !s
      | _ ->
        let acc = ref Memory_zone.bottom in
        let nb = 1 + next_int 4 in
        for _ = 1 to nb do
          let b = bases.(next_int (Array.length bases)) in
          let itvs =
            if next_int 5 = 0 then Int_Intervals.top
            else
              let ia = ref Int_Intervals.bottom in
              for _ = 0 to next_int 3 do
                let a = Z.of_int (next_int 256) in
                let len = Z.of_int (next_int 64) in
                ia := Int_Intervals.join !ia (Int_Intervals.inject_bounds a (Z.add a len))
              done;
              !ia
          in
          acc := Memory_zone.join !acc (Memory_zone.inject b itvs)
        done;
        !acc
    in
    check_zone (Printf.sprintf "gen_zone_%d" i) z
  done;

  (* 5. Multi-project isolation, Project.copy, Project.clear, and Project.save/load *)
  let module TestCache = B.Make_project_ephemeron_cache (struct
    type key = Base.Hptset.t
    type value = string
    let name = "Test_dropin_bridge.TestCache"
    let equal = Base.Hptset.equal
    let hash = Base.Hptset.hash
    let initial_size = 16
  end) in
  let proj_orig = Project.current () in
  let proj_a = Project.create "bridge_proj_a" in
  let proj_b = Project.create "bridge_proj_b" in
  let base_a0 = ref Base.null and base_a1 = ref Base.null in
  let s0_a = ref Base.Hptset.empty in
  let bid_a0 = ref Z.zero and bid_a1 = ref Z.zero in
  let zid_a0 = ref Z.zero and tid_a_int = ref Z.zero and tid_a_dbl = ref Z.zero in
  Project.on proj_a (fun () ->
    Ast.compute ();
    let bs = make_dummy_bases 2 in
    base_a0 := bs.(0); base_a1 := bs.(1);
    bid_a0 := B.bijective_bid bs.(0);
    bid_a1 := B.bijective_bid bs.(1);
    zid_a0 := Dropin_glue.zid bs.(0);
    tid_a_int := Dropin_glue.typ_id Cil_const.intType;
    tid_a_dbl := Dropin_glue.typ_id Cil_const.doubleType;
    s0_a := Base.Hptset.singleton bs.(0);
    TestCache.replace !s0_a "from_proj_a") ();
  check "multiproject: proj_a interned ids start at 1"
    (Z.equal !bid_a0 Z.one && Z.equal !bid_a1 (Z.of_int 2)
     && Z.equal !tid_a_int Z.one && Z.equal !tid_a_dbl (Z.of_int 2));

  let base_opt_eq = Option.equal Base.equal in
  Project.on proj_b (fun () ->
    Ast.compute ();
    let bs = make_dummy_bases 2 in
    (* Project B must not see Project A's bases or types *)
    check "multiproject: proj_b has empty base_of_bijective_bid before interning"
      (B.base_of_bijective_bid !bid_a0 = None);
    check "multiproject: proj_b has empty base_of_zid before interning"
      (Dropin_glue.base_of_zid !zid_a0 = None);
    let bid_b0 = B.bijective_bid bs.(0) in
    let tid_b_dbl = Dropin_glue.typ_id Cil_const.doubleType in
    check "multiproject: proj_b bijective_bid starts fresh at 1"
      (Z.equal bid_b0 Z.one && base_opt_eq (B.base_of_bijective_bid Z.one) (Some bs.(0)));
    check "multiproject: proj_b typ_id starts fresh at 1 (double -> 1, not 2)"
      (Z.equal tid_b_dbl Z.one);
    let sb0 = Base.Hptset.singleton bs.(0) in
    check "multiproject: proj_b ephemeron cache does not leak proj_a"
      (TestCache.find_opt sb0 = None)) ();

  (* Switching back to proj_a must preserve proj_a's exact mappings *)
  Project.on proj_a (fun () ->
    check "multiproject: proj_a bijective_bid intact after proj_b"
      (base_opt_eq (B.base_of_bijective_bid !bid_a0) (Some !base_a0)
       && base_opt_eq (B.base_of_bijective_bid !bid_a1) (Some !base_a1));
    check "multiproject: proj_a base_of_zid intact after proj_b"
      (base_opt_eq (Dropin_glue.base_of_zid !zid_a0) (Some !base_a0));
    check "multiproject: proj_a typ_id intact after proj_b"
      (Z.equal (Dropin_glue.typ_id Cil_const.doubleType) (Z.of_int 2));
    check "multiproject: proj_a ephemeron cache intact after proj_b"
      (TestCache.find_opt !s0_a = Some "from_proj_a")) ();

  (* Project.copy of all Dropin_glue/Dropin_bridge interning states *)
  let proj_c = Project.create "bridge_proj_c" in
  let sel = State_selection.of_list [
    Dropin_glue.Base_table.self; Dropin_glue.Typ_table.self; Dropin_glue.Typ_counter.self;
    B.Bij_tbl.self; B.Bij_rev.self; B.Bij_counter.self; TestCache.State.self;
  ] in
  check_no_exn "multiproject: Project.copy succeeds on interning + cache states" (fun () ->
    Project.copy ~selection:sel ~src:proj_a proj_c; true);
  Project.on proj_c (fun () ->
    check "multiproject: proj_c received proj_a interned ids"
      (base_opt_eq (B.base_of_bijective_bid !bid_a0) (Some !base_a0)
       && base_opt_eq (Dropin_glue.base_of_zid !zid_a0) (Some !base_a0)
       && Z.equal (Dropin_glue.typ_id Cil_const.doubleType) (Z.of_int 2));
    check "multiproject: proj_c starts with fresh empty ephemeron cache"
      (TestCache.find_opt (Base.Hptset.singleton !base_a0) = None)) ();

  (* Project.clear on proj_c resets proj_c without touching proj_a *)
  Project.clear ~project:proj_c ();
  Project.on proj_c (fun () ->
    check "multiproject: Project.clear resets proj_c interning tables"
      (B.base_of_bijective_bid !bid_a0 = None
       && Dropin_glue.base_of_zid !zid_a0 = None
       && Z.equal (Dropin_glue.typ_id Cil_const.doubleType) Z.one)) ();
  Project.on proj_a (fun () ->
    check "multiproject: clearing proj_c did not affect proj_a"
      (base_opt_eq (B.base_of_bijective_bid !bid_a0) (Some !base_a0)
       && Z.equal (Dropin_glue.typ_id Cil_const.doubleType) (Z.of_int 2))) ();

  (* Project.create_by_copy and Project.save / Project.load round-trip *)
  let proj_d = Project.create_by_copy ~last:false ~src:proj_a "bridge_proj_d" in
  Project.on proj_d (fun () ->
    check "multiproject: Project.create_by_copy preserves interned ids"
      (base_opt_eq (B.base_of_bijective_bid !bid_a0) (Some !base_a0)
       && base_opt_eq (Dropin_glue.base_of_zid !zid_a0) (Some !base_a0)
       && Z.equal (Dropin_glue.typ_id Cil_const.doubleType) (Z.of_int 2))) ();

  let sav_path = Filename.temp_file "test_dropin_bridge_" ".sav" in
  check_no_exn "multiproject: Project.save + Project.load roundtrip" (fun () ->
    Project.save ~project:proj_a (Filepath.of_string sav_path);
    let proj_loaded = Project.load ~name:"bridge_proj_loaded" (Filepath.of_string sav_path) in
    let ok = Project.on proj_loaded (fun () ->
      let b0_ok = base_opt_eq (B.base_of_bijective_bid !bid_a0) (Some !base_a0) in
      let z0_ok = base_opt_eq (Dropin_glue.base_of_zid !zid_a0) (Some !base_a0) in
      let t_ok = Z.equal (Dropin_glue.typ_id Cil_const.doubleType) (Z.of_int 2) in
      let next_t = Dropin_glue.typ_id Cil_const.floatType in
      b0_ok && z0_ok && t_ok && Z.equal next_t (Z.of_int 3)) () in
    Project.remove ~project:proj_loaded ();
    (try Sys.remove sav_path with Sys_error _ -> ());
    ok);

  Project.set_current proj_orig;
  List.iter (fun p -> Project.remove ~project:p ()) [ proj_a; proj_b; proj_c; proj_d ];

  Printf.printf "[test_dropin_bridge] total=%d passed=%d failed=%d\n%!"
    !total (!total - !failures) !failures;
  if !failures > 0 then exit 1

let () = Boot.Main.extend run_all
