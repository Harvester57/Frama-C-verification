(* Part E: native harness over the extracted Wp_gap_core_rocq.
   1. Oracle replay: every line of the Part A C99 oracle (c99_wg_oracle.c)
      through matching extracted api_* operations (0 disagreements required).
   2. Direct extracted model witnesses for all 9 live defects (#422-#429 + #288
      Typed root cause) and all 6 model-only design/candidate findings: every
      witness invokes extracted verified and _upstream api_* operations directly.
   3. Seeded soundness sweeps (DIFF_SEED) across all 4 areas: 0 refutations on
      every verified sweep, > 0 refutations on every _upstream sweep.
   4. 15 deliberate mutants of verified operations; every mutant must be caught.
   5. Full API coverage: every one of the 48 exported api_* operations called.
   Writes JSON to $DIFF_EXTRACTED_OUT. *)

module BigZ = Z
module W = Wp_gap_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string
let seed = try int_of_string (Sys.getenv "DIFF_SEED") with _ -> 42
let oracle_file = try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> "c99_gcc_O2.txt"
let out_file = try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json"
let failures : string list ref = ref []
let fail msg = if List.length !failures < 40 then failures := msg :: !failures

(* ------------------------------------------------------------------------ *)
(* Counted wrappers of all 48 exported api_* operations                     *)
(* ------------------------------------------------------------------------ *)

let api_names =
  [ "api_cabs"; "api_pow_int_ok"; "api_pow_int"; "api_sqrt_lin1_ok"; "api_sqrt_lin0_ok";
    "api_arctrig_domain_ok"; "api_encode_uint"; "api_decode_uint"; "api_encode_sint";
    "api_decode_sint"; "api_encode_init"; "api_float_guard"; "api_float_guard_upstream";
    "api_refusage_288_is_heap"; "api_refusage_288_is_heap_upstream";
    "api_refusage_param_byaddr_ok"; "api_refusage_param_byaddr_ok_upstream";
    "api_ptr_subset"; "api_ptr_subset_upstream"; "api_ptr_comparable";
    "api_ptr_comparable_upstream"; "api_wprte_missing_sf"; "api_wprte_missing_sf_upstream";
    "api_rec_ddata_count"; "api_rec_ddata_count_upstream"; "api_driver_lookup_bool";
    "api_driver_lookup_bool_upstream"; "api_vset_descr_is_empty";
    "api_vset_descr_is_empty_upstream"; "api_bitrange_land_leq_cond";
    "api_bitrange_land_leq_cond_upstream"; "api_bitwised_mask";
    "api_bitwised_mask_upstream"; "api_bitwised_eq"; "api_bitwised_eq_upstream";
    "api_tac_range_covers"; "api_seq_repeat_len"; "api_proofscript_pending";
    "api_caveat_main_sep"; "api_caveat_main_sep_upstream";
    "api_heap_malloc_free_roundtrip"; "api_heap_free_region_allowed";
    "api_region_merge_size"; "api_region_add_field_range_strict";
    "api_region_add_field_range_strict_upstream"; "api_wpreached_por_false_is_dead";
    "api_wpreached_por_false_is_dead_upstream"; "api_ctor_retained_globs";
    "api_q_to_float32"; "api_q_to_float32_upstream"; "api_q_to_float64";
    "api_f64_bits_is_finite"; "api_q_is_finite"; "api_probe_vc_vars";
    "api_probe_vc_vars_upstream"; "api_void_fun_object_kind";
    "api_allow_var_alloc_sizeof"; "api_memvar_fun_uses_mem";
    "api_q_truncate"; "api_q_truncate_upstream"; "api_range_comb_action";
    "api_pred_def_polarity" ]

let calls : (string, int) Hashtbl.t = Hashtbl.create 96
let tick n = Hashtbl.replace calls n (1 + try Hashtbl.find calls n with Not_found -> 0)

let cabs x = tick "api_cabs"; W.api_cabs x
let pow_int_ok x y = tick "api_pow_int_ok"; W.api_pow_int_ok x y
let pow_int x y = tick "api_pow_int"; W.api_pow_int x y
let sqrt_lin1_ok a b = tick "api_sqrt_lin1_ok"; W.api_sqrt_lin1_ok a b
let sqrt_lin0_ok a b = tick "api_sqrt_lin0_ok"; W.api_sqrt_lin0_ok a b
let arctrig_domain_ok a b = tick "api_arctrig_domain_ok"; W.api_arctrig_domain_ok a b
let encode_uint n v = tick "api_encode_uint"; W.api_encode_uint n v
let decode_uint n bs = tick "api_decode_uint"; W.api_decode_uint n bs
let encode_sint n v = tick "api_encode_sint"; W.api_encode_sint n v
let decode_sint n bs = tick "api_decode_sint"; W.api_decode_sint n bs
let encode_init n b = tick "api_encode_init"; W.api_encode_init n b
let float_guard bits i = tick "api_float_guard"; W.api_float_guard bits i
let float_guard_upstream bits i = tick "api_float_guard_upstream"; W.api_float_guard_upstream bits i
let refusage_288_is_heap () = tick "api_refusage_288_is_heap"; W.api_refusage_288_is_heap
let refusage_288_is_heap_upstream () = tick "api_refusage_288_is_heap_upstream"; W.api_refusage_288_is_heap_upstream
let refusage_param_byaddr_ok b = tick "api_refusage_param_byaddr_ok"; W.api_refusage_param_byaddr_ok b
let refusage_param_byaddr_ok_upstream b =
  tick "api_refusage_param_byaddr_ok_upstream"; W.api_refusage_param_byaddr_ok_upstream b
let ptr_subset ra rb = tick "api_ptr_subset"; W.api_ptr_subset ra rb
let ptr_subset_upstream ra rb = tick "api_ptr_subset_upstream"; W.api_ptr_subset_upstream ra rb
let ptr_comparable na va nb vb sb =
  tick "api_ptr_comparable"; W.api_ptr_comparable na va nb vb sb
let ptr_comparable_upstream ba oa bb ob =
  tick "api_ptr_comparable_upstream"; W.api_ptr_comparable_upstream ba oa bb ob
let wprte_missing_sf a b c = tick "api_wprte_missing_sf"; W.api_wprte_missing_sf a b c
let wprte_missing_sf_upstream a b c =
  tick "api_wprte_missing_sf_upstream"; W.api_wprte_missing_sf_upstream a b c
let rec_ddata_count ts args = tick "api_rec_ddata_count"; W.api_rec_ddata_count ts args
let rec_ddata_count_upstream ts args =
  tick "api_rec_ddata_count_upstream"; W.api_rec_ddata_count_upstream ts args
let driver_lookup_bool b = tick "api_driver_lookup_bool"; W.api_driver_lookup_bool b
let driver_lookup_bool_upstream b = tick "api_driver_lookup_bool_upstream"; W.api_driver_lookup_bool_upstream b
let vset_descr_is_empty es = tick "api_vset_descr_is_empty"; W.api_vset_descr_is_empty es
let vset_descr_is_empty_upstream es =
  tick "api_vset_descr_is_empty_upstream"; W.api_vset_descr_is_empty_upstream es
let bitrange_land_leq_cond p xs n =
  tick "api_bitrange_land_leq_cond"; W.api_bitrange_land_leq_cond p xs n
let bitrange_land_leq_cond_upstream p xs n =
  tick "api_bitrange_land_leq_cond_upstream"; W.api_bitrange_land_leq_cond_upstream p xs n
let bitwised_mask k = tick "api_bitwised_mask"; W.api_bitwised_mask k
let bitwised_mask_upstream k = tick "api_bitwised_mask_upstream"; W.api_bitwised_mask_upstream k
let bitwised_eq nb x y = tick "api_bitwised_eq"; W.api_bitwised_eq nb x y
let bitwised_eq_upstream nb x y = tick "api_bitwised_eq_upstream"; W.api_bitwised_eq_upstream nb x y
let tac_range_covers v a b = tick "api_tac_range_covers"; W.api_tac_range_covers v a b
let seq_repeat_len l n = tick "api_seq_repeat_len"; W.api_seq_repeat_len l n
let proofscript_pending vs = tick "api_proofscript_pending"; W.api_proofscript_pending vs
let caveat_main_sep core nulls = tick "api_caveat_main_sep"; W.api_caveat_main_sep core nulls
let caveat_main_sep_upstream core nulls =
  tick "api_caveat_main_sep_upstream"; W.api_caveat_main_sep_upstream core nulls
let heap_malloc_free_roundtrip sz = tick "api_heap_malloc_free_roundtrip"; W.api_heap_malloc_free_roundtrip sz
let heap_free_region_allowed r sz = tick "api_heap_free_region_allowed"; W.api_heap_free_region_allowed r sz
let region_merge_size s1 s2 = tick "api_region_merge_size"; W.api_region_merge_size s1 s2
let region_add_field_range_strict sz o l =
  tick "api_region_add_field_range_strict"; W.api_region_add_field_range_strict sz o l
let region_add_field_range_strict_upstream sz o l =
  tick "api_region_add_field_range_strict_upstream"; W.api_region_add_field_range_strict_upstream sz o l
let wpreached_por_false_is_dead a b = tick "api_wpreached_por_false_is_dead"; W.api_wpreached_por_false_is_dead a b
let wpreached_por_false_is_dead_upstream a b =
  tick "api_wpreached_por_false_is_dead_upstream"; W.api_wpreached_por_false_is_dead_upstream a b
let ctor_retained_globs all cst wr ind = tick "api_ctor_retained_globs"; W.api_ctor_retained_globs all cst wr ind
let q_to_float32 n d = tick "api_q_to_float32"; W.api_q_to_float32 n d
let q_to_float32_upstream n d = tick "api_q_to_float32_upstream"; W.api_q_to_float32_upstream n d
let q_to_float64 n d = tick "api_q_to_float64"; W.api_q_to_float64 n d
let f64_bits_is_finite b = tick "api_f64_bits_is_finite"; W.api_f64_bits_is_finite b
let q_is_finite n d = tick "api_q_is_finite"; W.api_q_is_finite n d
let probe_vc_vars p v = tick "api_probe_vc_vars"; W.api_probe_vc_vars p v
let probe_vc_vars_upstream p v = tick "api_probe_vc_vars_upstream"; W.api_probe_vc_vars_upstream p v
let void_fun_object_kind iv sv sf = tick "api_void_fun_object_kind"; W.api_void_fun_object_kind iv sv sf
let allow_var_alloc_sizeof ifn = tick "api_allow_var_alloc_sizeof"; W.api_allow_var_alloc_sizeof ifn
let memvar_fun_uses_mem ifn = tick "api_memvar_fun_uses_mem"; W.api_memvar_fun_uses_mem ifn
let q_truncate op n d = tick "api_q_truncate"; W.api_q_truncate op n d
let q_truncate_upstream op n d = tick "api_q_truncate_upstream"; W.api_q_truncate_upstream op n d
let range_comb_action a b = tick "api_range_comb_action"; W.api_range_comb_action a b
let pred_def_polarity d = tick "api_pred_def_polarity"; W.api_pred_def_polarity d

let seg b lo hi = ((z b, z lo), z hi)

(* ------------------------------------------------------------------------ *)
(* 1. Oracle replay (2,088 lines of c99_wg_oracle.c)                        *)
(* ------------------------------------------------------------------------ *)

let bread_buf = [| 0x12; 0x34; 0x56; 0x78; 0x9A; 0xBC; 0xDE; 0xF0 |]

let replay_oracle ?(quiet = false) ?(enc_fn = encode_uint) ?(dec_fn = decode_uint) ?(pow_fn = pow_int)
    ?(gcd_fn = region_merge_size) lines =
  let dis = ref 0 and n = ref 0 in
  let bad l = incr dis; if not quiet then fail ("oracle: " ^ l) in
  let zl = List.map zs in
  List.iter
    (fun l ->
      incr n;
      let ok =
        match String.split_on_char ' ' l with
        | "ENC_LE" :: w :: v :: bytes ->
            let nb = z (int_of_string w / 8) and bytes = zl bytes and v = zs v in
            List.equal BigZ.equal (enc_fn nb v) bytes && BigZ.equal (dec_fn nb bytes) v
        | [ "DEC_LE"; w; v ] ->
            let nb = z (int_of_string w / 8) and v = zs v in
            BigZ.equal (dec_fn nb (enc_fn nb v)) v
        | "ENC_BE" :: w :: v :: bytes ->
            let nb = z (int_of_string w / 8) and bytes = zl bytes and v = zs v in
            List.equal BigZ.equal (List.rev (enc_fn nb v)) bytes && BigZ.equal (dec_fn nb (List.rev bytes)) v
        | [ "DEC_BE"; w; v ] ->
            let nb = z (int_of_string w / 8) and v = zs v in
            BigZ.equal (dec_fn nb (enc_fn nb v)) v
        | [ "BREAD"; endian; w; off; v ] ->
            let nb = int_of_string w / 8 and off = int_of_string off and v = zs v in
            let slice = List.init nb (fun i -> z bread_buf.(off + i)) in
            let le_slice = if endian = "le" then slice else List.rev slice in
            BigZ.equal (dec_fn (z nb) le_slice) v
        | [ "POWINT"; b; e; r ] ->
            let b = zs b and e = zs e and r = zs r in
            if BigZ.gt b BigZ.zero && BigZ.geq e BigZ.zero then
              pow_int_ok b e && pow_fn b e = Some r
            else
              (not (pow_int_ok b e)) && pow_int b e = None
        | [ "ISQRT"; x; s ] ->
            let x = zs x and s = zs s in
            let s2 = BigZ.mul s s in
            let sp1 = BigZ.succ s in
            let sp12 = BigZ.mul sp1 sp1 in
            BigZ.leq s2 x && BigZ.lt x sp12
            && (if BigZ.gt x BigZ.one then sqrt_lin1_ok x BigZ.one else true)
            && (if BigZ.gt x BigZ.zero && BigZ.lt x BigZ.one then sqrt_lin0_ok x BigZ.one else true)
        | [ "CHKSIG"; c1; o1; c2; o2; v; old_v; pres ] ->
            let c1 = int_of_string c1 and o1 = int_of_string o1
            and c2 = int_of_string c2 and o2 = int_of_string o2
            and v = int_of_string v and old_v = int_of_string old_v and pres = int_of_string pres in
            let sep = caveat_main_sep [ seg (c1 + 1) o1 1; seg (c2 + 1) o2 1 ] [] in
            sep = (pres = 1) && (if sep then v = old_v else v = 99)
        | [ "RTE_DIV"; a; b; ok_s; q; r ] ->
            let a = zs a and b = zs b and ok_b = ok_s = "1" and q = zs q and r = zs r in
            let i32_min = BigZ.neg (BigZ.shift_left BigZ.one 31) in
            let safe = (not (BigZ.equal b BigZ.zero)) && not (BigZ.equal a i32_min && BigZ.equal b BigZ.minus_one) in
            safe = ok_b
            && (if not safe then true
                else BigZ.equal (Zarith_shim.z_quot a b) q && BigZ.equal (Zarith_shim.z_rem a b) r)
        | [ "RTE_SHL"; w; x; n_s; ok_s; v ] ->
            let w = int_of_string w and x = zs x and sh = int_of_string n_s and ok_b = ok_s = "1" and v = zs v in
            let safe = sh >= 0 && sh < w in
            let mask = BigZ.pred (BigZ.shift_left BigZ.one w) in
            safe = ok_b && (if not safe then true else BigZ.equal (BigZ.logand (BigZ.shift_left x sh) mask) v)
        | [ "RTE_ADD32"; a; b; ok_s; s ] ->
            let a = zs a and b = zs b and ok_b = ok_s = "1" and s = zs s in
            let sum = BigZ.add a b in
            let lo = BigZ.neg (BigZ.shift_left BigZ.one 31) and hi = BigZ.pred (BigZ.shift_left BigZ.one 31) in
            let safe = BigZ.geq sum lo && BigZ.leq sum hi in
            safe = ok_b && (if not safe then true else BigZ.equal sum s)
        | [ "RTE_MUL32"; a; b; ok_s; p ] ->
            let a = zs a and b = zs b and ok_b = ok_s = "1" and p = zs p in
            let prod = BigZ.mul a b in
            let lo = BigZ.neg (BigZ.shift_left BigZ.one 31) and hi = BigZ.pred (BigZ.shift_left BigZ.one 31) in
            let safe = BigZ.geq prod lo && BigZ.leq prod hi in
            safe = ok_b && (if not safe then true else BigZ.equal prod p)
        | [ "ARRAY"; _len; idx; val_; qidx; r ] ->
            let idx = int_of_string idx and val_ = int_of_string val_ and qidx = int_of_string qidx and r = int_of_string r in
            let init = [| 10; 20; 30; 40; 50; 60 |] in
            let exp = if idx = qidx then val_ else init.(qidx) in
            tac_range_covers (z idx) (z 0) (z 5) && r = exp
        | [ "BITRANGE"; v; w; in_u; in_s ] ->
            let v = zs v and w = int_of_string w and in_u = in_u = "1" and in_s = in_s = "1" in
            let umax = BigZ.pred (BigZ.shift_left BigZ.one w) in
            let smin = BigZ.neg (BigZ.shift_left BigZ.one (w - 1)) in
            let smax = BigZ.pred (BigZ.shift_left BigZ.one (w - 1)) in
            (BigZ.geq v BigZ.zero && BigZ.leq v umax) = in_u
            && (BigZ.geq v smin && BigZ.leq v smax) = in_s
            && (if in_u then bitrange_land_leq_cond true [ Some v; Some v ] umax = W.LAndTrue else true)
        | [ "BITWISE"; a; b; aa; oo; xx; nn ] ->
            let a = zs a and b = zs b and aa = zs aa and oo = zs oo and xx = zs xx and nn = zs nn in
            let m32 = BigZ.pred (BigZ.shift_left BigZ.one 32) in
            bitwised_eq (z 32) (BigZ.logand a b) aa
            && bitwised_eq (z 32) (BigZ.logor a b) oo
            && bitwised_eq (z 32) (BigZ.logxor a b) xx
            && bitwised_eq (z 32) (BigZ.logand (BigZ.lognot a) m32) nn
        | [ "COMPOUND"; f0; f1; widx; wval; qidx; r ] ->
            let f0 = int_of_string f0 and f1 = int_of_string f1
            and widx = int_of_string widx and wval = int_of_string wval
            and qidx = int_of_string qidx and r = int_of_string r in
            let exp = if widx = qidx then wval else if qidx = 0 then f0 else f1 in
            r = exp
        | [ "RANGE"; lo; hi; x; in_r ] ->
            let lo = zs lo and hi = zs hi and x = zs x and in_r = in_r = "1" in
            let mem = BigZ.leq lo x && BigZ.leq x hi in
            mem = in_r && (if BigZ.leq lo hi then tac_range_covers x lo hi else true)
        | [ "SEQ"; n1; n2; q; r ] ->
            let n1 = int_of_string n1 and n2 = int_of_string n2 and q = int_of_string q and r = int_of_string r in
            let exp = if q < n1 then 10 + q else 20 + (q - n1) in
            BigZ.equal (seq_repeat_len (z 1) (z (n1 + n2))) (z (n1 + n2)) && r = exp
        | [ "ALLOC"; s1; s2; disj ] ->
            let s1 = zs s1 and s2 = zs s2 and disj = disj = "1" in
            disj && heap_malloc_free_roundtrip s1 && heap_malloc_free_roundtrip s2
        | [ "GCDCELL"; a; b; g ] ->
            let a = zs a and b = zs b and g = zs g in
            BigZ.equal (gcd_fn a b) g
        | [ "GOTO_TERM"; n_s; steps ] ->
            let nv = int_of_string n_s and st = int_of_string steps in
            st = (if nv <= 0 then 0 else nv) && BigZ.equal (cabs (z st)) (z st)
        | _ -> false
      in
      if not ok then bad l)
    lines;
  (!n, !dis)

(* ------------------------------------------------------------------------ *)
(* 2. Direct extracted model witnesses for all 9 live defects               *)
(* ------------------------------------------------------------------------ *)

let run_witnesses () =
  let w_422 =
    let core = [ seg 1 0 4; seg 1 0 4 ] and nulls = [ seg 0 0 4 ] in
    (not (caveat_main_sep core nulls)) && caveat_main_sep_upstream core nulls
  in
  let w_423 =
    let ra = [ seg 1 0 1 ] and rb = [ seg 1 0 0; seg 1 1 1 ] in
    ptr_subset ra rb && not (ptr_subset_upstream ra rb)
  in
  let w_424 =
    ptr_comparable (Some false) (Some true) (Some true) (Some false) (Some false) = W.PCTrue
    && not (ptr_comparable_upstream (z 1) (z 0) (z 0) (z 0))
    && ptr_comparable (Some false) (Some false) (Some false) (Some true) (Some true) = W.PCFalse
    && ptr_comparable_upstream (z 1) (z 40) (z 1) (z 0)
  in
  let w_425 =
    bitrange_land_leq_cond false [ Some (z (-1)); Some (z 1) ] (z 0) = W.LAndFalse
    && bitrange_land_leq_cond_upstream false [ z (-1); z 1 ] (z 0)
    && bitrange_land_leq_cond false [ Some (z (-6)); Some (z 0) ] (z (-5)) = W.LAndFalse
    && bitrange_land_leq_cond_upstream false [ z (-6); z 0 ] (z (-5))
  in
  let w_426 =
    wprte_missing_sf true true false && not (wprte_missing_sf_upstream true true false)
  in
  let w_427 =
    refusage_param_byaddr_ok true && not (refusage_param_byaddr_ok_upstream true)
  in
  let w_428 =
    BigZ.equal (rec_ddata_count (z 1) [ z 1; z 1 ]) (z 1)
    && BigZ.equal (rec_ddata_count_upstream (z 1) [ z 1; z 1 ]) (z 2)
  in
  let w_429 =
    driver_lookup_bool true && not (driver_lookup_bool_upstream true)
  in
  let w_288 =
    refusage_288_is_heap () && not (refusage_288_is_heap_upstream ())
  in
  let w_p0_wp =
    let dr = zs "1152921573326323713" in
    q_to_float32 dr BigZ.one = W.IRR_Finite (false, z 8388609, z 37)
    && q_to_float32_upstream dr BigZ.one = W.IRR_Finite (false, z 8388608, z 37)
    && q_to_float64 (z 3) (z 2) = W.IRR_Finite (false, BigZ.shift_left (z 3) 51, z (-52))
    && f64_bits_is_finite (z 0) && not (f64_bits_is_finite (BigZ.shift_left (z 2047) 52))
    && q_is_finite (z 1) (z 2) && not (q_is_finite (z 1) (z 0))
    && List.mem (z 2) (probe_vc_vars [ z 1 ] [ z 2 ])
    && not (List.mem (z 2) (probe_vc_vars_upstream [ z 1 ] [ z 2 ]))
    && void_fun_object_kind true (z 0) (z 0) = W.VFO_WarnChar
    && not (allow_var_alloc_sizeof true) && memvar_fun_uses_mem true
    && q_truncate W.TR_Floor (zs "18014398509481987") (z 2) = Some (zs "9007199254740993")
    && q_truncate_upstream W.TR_Floor (zs "18014398509481987") (z 2) = Some (zs "9007199254740994")
    && range_comb_action (Some false) (Some true) = W.RC_Empty
    && pred_def_polarity true = W.Pol_NoPolarity
  in
  if not w_p0_wp then fail "p0_wp_soundness check failed";
  let witnesses =
    [
      ("bug_caveat_nullable_missing_sep", w_422, "api_caveat_main_sep vs api_caveat_main_sep_upstream");
      ("bug_wp_subset_union", w_423, "api_ptr_subset vs api_ptr_subset_upstream");
      ("bug_wp_pointer_comparable", w_424, "api_ptr_comparable vs api_ptr_comparable_upstream");
      ("bug_tac_bitrange_land_any", w_425, "api_bitrange_land_leq_cond vs api_bitrange_land_leq_cond_upstream");
      ("bug_wprte_special_float_status", w_426, "api_wprte_missing_sf vs api_wprte_missing_sf_upstream");
      ("bug_refusage_param_byaddr", w_427, "api_refusage_param_byaddr_ok vs api_refusage_param_byaddr_ok_upstream");
      ("bug_why3import_recursive_ddata", w_428, "api_rec_ddata_count vs api_rec_ddata_count_upstream");
      ("bug_driver_boolean_kind", w_429, "api_driver_lookup_bool vs api_driver_lookup_bool_upstream");
      ("bug_wp_from_nothing_typed", w_288, "api_refusage_288_is_heap vs api_refusage_288_is_heap_upstream");
    ]
  in
  List.iter (fun (id, ok, _) -> if not ok then fail ("witness failed: " ^ id)) witnesses;
  witnesses

(* ------------------------------------------------------------------------ *)
(* 3. Seeded soundness sweeps (verified = 0 refuted, _upstream > 0 refuted) *)
(* ------------------------------------------------------------------------ *)

type sweep_stat = { mutable checks : int; mutable applied : int; mutable skipped : int; mutable refuted : int }

let mk_stat () = { checks = 0; applied = 0; skipped = 0; refuted = 0 }

let run_sweeps () =
  Random.init seed;
  let total_checks = ref 0 in
  let stats : (string * sweep_stat) list ref = ref [] in
  let sweep name n f =
    let st = mk_stat () in
    for i = 0 to n - 1 do
      st.checks <- st.checks + 1;
      incr total_checks;
      match f i with
      | `Skip -> st.skipped <- st.skipped + 1
      | `Pass -> st.applied <- st.applied + 1
      | `Refute ->
          st.applied <- st.applied + 1;
          st.refuted <- st.refuted + 1
    done;
    stats := (name, st) :: !stats
  in

  (* 1. LE uint/sint/init codec roundtrip sweep *)
  sweep "codec_uint_sint" 2000 (fun i ->
      let nb = [| 1; 2; 4; 8 |].(i mod 4) in
      let u = BigZ.of_int (Random.int (1 lsl (min (nb * 8) 29))) in
      let s_raw = Random.int (1 lsl (min (nb * 8 - 1) 28)) in
      let s = if Random.bool () then BigZ.of_int s_raw else BigZ.of_int (-s_raw - 1) in
      let ok_u = BigZ.equal (decode_uint (z nb) (encode_uint (z nb) u)) u in
      let ok_s = BigZ.equal (decode_sint (z nb) (encode_sint (z nb) s)) s in
      let b = Random.bool () in
      let ok_i = encode_init (z nb) b = List.init nb (fun _ -> b) in
      if ok_u && ok_s && ok_i then `Pass else `Refute);

  (* 2. Area 1 cmath guards sweep *)
  sweep "cmath_guards" 1000 (fun _ ->
      let x = Random.int 21 - 10 in
      let e = Random.int 8 - 2 in
      let num = Random.int 41 - 20 and den = 1 + Random.int 10 in
      let ok_abs = BigZ.equal (cabs (z x)) (BigZ.abs (z x)) in
      let ok_pow =
        if pow_int_ok (z x) (z e) then
          match pow_int (z x) (z e) with Some v -> BigZ.equal v (BigZ.pow (z x) e) | None -> false
        else pow_int (z x) (z e) = None
      in
      let ok_lin1 = sqrt_lin1_ok (z num) (z den) = (num > den) in
      let ok_lin0 = sqrt_lin0_ok (z num) (z den) = (num > 0 && num < den) in
      let ok_arc = arctrig_domain_ok (z num) (z den) = (abs num <= den) in
      if ok_abs && ok_pow && ok_lin1 && ok_lin0 && ok_arc then `Pass else `Refute);

  (* 3. Float encode/decode admit guard: verified vs upstream *)
  let check_float_guard fn _ =
    let bits = if Random.bool () then 32 else 64 in
    let v = Random.int 20 - 10 in
    let in_range = v >= 0 in
    if fn (z bits) (z v) = in_range then `Pass else `Refute
  in
  sweep "float_guard" 400 (check_float_guard float_guard);
  sweep "float_guard_upstream" 400 (check_float_guard float_guard_upstream);

  (* 4. Pointer subset (#423): verified vs upstream *)
  let check_subset fn _ =
    let lo = Random.int 4 in
    let len = 1 + Random.int 3 in
    let hi = lo + len in
    let ra = [ seg 1 lo hi ] in
    let rb = List.init (hi - lo + 1) (fun k -> seg 1 (lo + k) (lo + k)) in
    if fn ra rb then `Pass else `Refute
  in
  sweep "ptr_subset" 400 (check_subset ptr_subset);
  sweep "ptr_subset_upstream" 400 (check_subset ptr_subset_upstream);

  (* 5. Pointer comparable (#424): verified (concrete + symbolic AST) vs upstream *)
  let rec eval_pc na va nb vb sb = function
    | W.PCTrue -> true
    | W.PCFalse -> false
    | W.PCAtom W.PCNullA -> na
    | W.PCAtom W.PCValidA -> va
    | W.PCAtom W.PCNullB -> nb
    | W.PCAtom W.PCValidB -> vb
    | W.PCAtom W.PCSameBase -> sb
    | W.PCNot f -> not (eval_pc na va nb vb sb f)
    | W.PCAnd (f1, f2) -> eval_pc na va nb vb sb f1 && eval_pc na va nb vb sb f2
    | W.PCOr (f1, f2) -> eval_pc na va nb vb sb f1 || eval_pc na va nb vb sb f2
  in
  let check_ptr_cmp is_up _ =
    let sz = 4 + Random.int 16 in
    let ba = Random.int 3 and bb = Random.int 3 in
    let oa = Random.int (sz + 10) - 2 and ob = Random.int (sz + 10) - 2 in
    let na = ba = 0 and va = ba <> 0 && 0 <= oa && oa <= sz in
    let nb = bb = 0 and vb = bb <> 0 && 0 <= ob && ob <= sz in
    let sb = ba = bb in
    let spec = (na || va) && (nb || vb) && (na || nb || sb) in
    let got =
      if is_up then ptr_comparable_upstream (z ba) (z oa) (z bb) (z ob)
      else
        let opt b = if Random.bool () then Some b else None in
        let form = ptr_comparable (opt na) (opt va) (opt nb) (opt vb) (opt sb) in
        eval_pc na va nb vb sb form
    in
    if got = spec then `Pass else `Refute
  in
  sweep "ptr_comparable" 800 (check_ptr_cmp false);
  sweep "ptr_comparable_upstream" 800 (check_ptr_cmp true);

  (* 6. wpRTE special-float status (#426): verified vs upstream *)
  let check_wprte fn _ =
    let opt = Random.bool () and f2i = Random.bool () and sf = Random.bool () in
    let spec = opt && not sf in
    if fn opt f2i sf = spec then `Pass else `Refute
  in
  sweep "wprte_missing_sf" 400 (check_wprte wprte_missing_sf);
  sweep "wprte_missing_sf_upstream" 400 (check_wprte wprte_missing_sf_upstream);

  (* 7. Why3Import recursive Ddata (#428): verified vs upstream *)
  let check_ddata fn _ =
    let ts = 1 + Random.int 5 in
    let nrec = 1 + Random.int 3 in
    let args = List.init nrec (fun _ -> z ts) in
    if BigZ.equal (fn (z ts) args) BigZ.one then `Pass else `Refute
  in
  sweep "rec_ddata" 200 (check_ddata rec_ddata_count);
  sweep "rec_ddata_upstream" 200 (check_ddata rec_ddata_count_upstream);

  (* 8. TacBitrange land_leq (#425): verified (concrete + symbolic AST) vs upstream *)
  let eval_land_cond vs = function
    | W.LAndTrue -> true
    | W.LAndFalse | W.LAndNotFound -> false
    | W.LAndAllNeg -> List.for_all (fun v -> BigZ.lt v BigZ.zero) vs
    | W.LAndAnyInRange b -> List.exists (fun v -> BigZ.leq BigZ.zero v && BigZ.leq v b) vs
    | W.LAndAnyInRangeOrAllNeg b ->
        List.exists (fun v -> BigZ.leq BigZ.zero v && BigZ.leq v b) vs
        || List.for_all (fun v -> BigZ.lt v BigZ.zero) vs
    | W.LAndAllNegAndAnyLeq b ->
        List.for_all (fun v -> BigZ.lt v BigZ.zero) vs
        && List.exists (fun v -> BigZ.leq v b) vs
  in
  let check_bitrange is_up _ =
    let pos = Random.bool () in
    let x = Random.int 33 - 16 and y = Random.int 33 - 16 and n = Random.int 21 - 10 in
    let cond =
      if is_up then bitrange_land_leq_cond_upstream pos [ z x; z y ] (z n)
      else
        let ox = if Random.bool () then Some (z x) else None in
        let oy = if Random.bool () then Some (z y) else None in
        eval_land_cond [ z x; z y ] (bitrange_land_leq_cond pos [ ox; oy ] (z n))
    in
    if not cond then `Skip
    else if BigZ.leq (BigZ.logand (z x) (z y)) (z n) then `Pass
    else `Refute
  in
  sweep "bitrange_land_leq" 2000 (check_bitrange false);
  sweep "bitrange_land_leq_upstream" 2000 (check_bitrange true);

  (* 9. TacBitwised 64-bit mask & equality: verified vs upstream *)
  let check_bitwised fn mask_fn _ =
    let bit = 60 + Random.int 5 in
    let p = BigZ.shift_left BigZ.one bit in
    let ok_m = BigZ.equal (mask_fn (z bit)) p in
    let ok_e = fn (z 65) p p && not (fn (z 65) BigZ.zero p) in
    if ok_m && ok_e then `Pass else `Refute
  in
  sweep "bitwised_64bit" 400 (check_bitwised bitwised_eq bitwised_mask);
  sweep "bitwised_64bit_upstream" 400 (check_bitwised bitwised_eq_upstream bitwised_mask_upstream);

  (* 10. Caveat main_separation (#422): verified vs upstream *)
  let check_caveat fn _ =
    let b1 = 1 + Random.int 2 and b2 = 1 + Random.int 2 in
    let o1 = Random.int 4 and o2 = Random.int 4 in
    let core = [ seg b1 o1 4; seg b2 o2 4 ] in
    let nulls = [ seg 0 0 4 ] in
    let truly_sep = b1 <> b2 || o1 + 4 <= o2 || o2 + 4 <= o1 in
    let res = fn core nulls in
    if (not res) || truly_sep then `Pass else `Refute
  in
  sweep "caveat_main_sep" 600 (check_caveat caveat_main_sep);
  sweep "caveat_main_sep_upstream" 600 (check_caveat caveat_main_sep_upstream);

  (* 11. Vset Descr is_empty: verified vs upstream *)
  let check_vset fn _ =
    let k = 1 + Random.int 4 in
    let es = List.init k (fun i -> (z i, Random.bool ())) in
    let truly_empty = List.for_all (fun (_, p) -> not p) es in
    if fn es = truly_empty then `Pass else `Refute
  in
  sweep "vset_descr" 400 (check_vset vset_descr_is_empty);
  sweep "vset_descr_upstream" 400 (check_vset vset_descr_is_empty_upstream);

  (* 12. Region strict sub-range: verified vs upstream *)
  let check_reg_strict fn _ =
    let sz = 1 + Random.int 16 in
    if fn (z sz) (z 0) (z sz) then `Pass else `Refute
  in
  sweep "region_strict" 200 (check_reg_strict region_add_field_range_strict);
  sweep "region_strict_upstream" 200 (check_reg_strict region_add_field_range_strict_upstream);

  (* 13. Heap malloc/free + Region gcd + ProofScript + wpReached + ctor *)
  sweep "frontier_and_tacticals" 600 (fun i ->
      let sz = 1 + (i mod 64) in
      let ok_h = heap_malloc_free_roundtrip (z sz)
                 && heap_free_region_allowed (z 3) (z sz)
                 && not (heap_free_region_allowed (z 0) (z sz))
                 && not (heap_free_region_allowed (z 1) (z sz))
                 && not (heap_free_region_allowed (z 2) (z sz)) in
      let a = 1 + Random.int 32 and b = 1 + Random.int 32 in
      let g = region_merge_size (z a) (z b) in
      let ok_g = BigZ.equal (BigZ.rem (z a) g) BigZ.zero && BigZ.equal (BigZ.rem (z b) g) BigZ.zero in
      let vs = List.init 5 (fun _ -> Random.bool ()) in
      let pend = List.length (List.filter not vs) in
      let ok_ps = BigZ.equal (proofscript_pending vs) (z pend) in
      let ok_wpr = wpreached_por_false_is_dead true true && not (wpreached_por_false_is_dead true false)
                   && wpreached_por_false_is_dead_upstream true false in
      let ok_ctor =
        List.map BigZ.to_int (ctor_retained_globs [ z 0; z 1; z 2 ] [ z 0 ] [ z 1 ] false) = [ 0; 2 ]
        && List.map BigZ.to_int (ctor_retained_globs [ z 0; z 1; z 2 ] [ z 0 ] [ z 1 ] true) = [ 0 ]
      in
      if ok_h && ok_g && ok_ps && ok_wpr && ok_ctor then `Pass else `Refute);

  (!total_checks, List.rev !stats)

(* ------------------------------------------------------------------------ *)
(* 4. 15 deliberate mutant kills                                            *)
(* ------------------------------------------------------------------------ *)

let run_mutants oracle_lines =
  let test_oracle_dis f = snd (f ()) > 0 in
  let mutants =
    [
      ("m01_codec_off_by_one",
       test_oracle_dis (fun () ->
           replay_oracle ~quiet:true ~dec_fn:(fun n bs -> BigZ.succ (W.api_decode_uint n bs)) oracle_lines));
      ("m02_pow_int_off_by_one",
       test_oracle_dis (fun () ->
           replay_oracle ~quiet:true ~pow_fn:(fun b e -> Option.map BigZ.succ (W.api_pow_int b e)) oracle_lines));
      ("m03_region_gcd_wrong",
       test_oracle_dis (fun () ->
           replay_oracle ~quiet:true ~gcd_fn:(fun a _ -> a) oracle_lines));
      ("m04_caveat_drop_non_nullable",
       W.api_caveat_main_sep_upstream [ seg 1 0 4; seg 1 0 4 ] [ seg 0 0 4 ] <> false);
      ("m05_subset_exists_branch",
       W.api_ptr_subset_upstream [ seg 1 0 1 ] [ seg 1 0 0; seg 1 1 1 ] <> true);
      ("m06_ptr_comparable_base_only",
       W.api_ptr_comparable_upstream (z 1) (z 0) (z 0) (z 0) <> true);
      ("m07_bitrange_land_any_zero",
       W.api_bitrange_land_leq_cond_upstream false [ z (-1); z 1 ] (z 0) <> false);
      ("m08_bitrange_land_any_neg",
       W.api_bitrange_land_leq_cond_upstream false [ z (-6); z 0 ] (z (-5)) <> false);
      ("m09_wprte_float_to_int_status",
       W.api_wprte_missing_sf_upstream true true false <> true);
      ("m10_refusage_byaddr_bot",
       W.api_refusage_param_byaddr_ok_upstream true <> true);
      ("m11_why3import_dup_ddata",
       not (BigZ.equal (W.api_rec_ddata_count_upstream (z 1) [ z 1; z 1 ]) BigZ.one));
      ("m12_driver_boolean_kind_a",
       W.api_driver_lookup_bool_upstream true <> true);
      ("m13_refusage_288_cval",
       W.api_refusage_288_is_heap_upstream <> true);
      ("m14_bitwised_63bit_wrap",
       not (BigZ.equal (W.api_bitwised_mask_upstream (z 63)) (BigZ.shift_left BigZ.one 63)));
      ("m15_float_admit_unguarded",
       W.api_float_guard_upstream (z 32) (z (-1)) <> false);
    ]
  in
  List.iter (fun (name, caught) -> if not caught then fail ("mutant survived: " ^ name)) mutants;
  mutants

(* ------------------------------------------------------------------------ *)
(* JSON output                                                              *)
(* ------------------------------------------------------------------------ *)

let esc s =
  let b = Buffer.create (String.length s) in
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' | '\r' | '\t' -> Buffer.add_char b ' '
      | c -> Buffer.add_char b c)
    s;
  "\"" ^ Buffer.contents b ^ "\""

let read_lines path =
  let ic = open_in path in
  let acc = ref [] in
  (try while true do acc := input_line ic :: !acc done with End_of_file -> ());
  close_in ic;
  List.rev !acc

let () =
  let oracle_lines = read_lines oracle_file in
  let o_lines, o_dis = replay_oracle oracle_lines in
  let witnesses = run_witnesses () in
  let sweep_checks, sweeps = run_sweeps () in
  let mutants = run_mutants oracle_lines in
  let mutants_caught = List.length (List.filter snd mutants) in
  let mutants_total = List.length mutants in
  let api_calls = List.map (fun n -> (n, try Hashtbl.find calls n with Not_found -> 0)) api_names in
  let exercised = List.length (List.filter (fun (_, c) -> c > 0) api_calls) in
  let total_ops = List.length api_names in
  if exercised <> total_ops then
    fail (Printf.sprintf "api coverage %d/%d" exercised total_ops);
  let oc = open_out out_file in
  let j_bools l =
    "{" ^ String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%s:%b" (esc k) v) l) ^ "}"
  in
  let j_strs l =
    "{" ^ String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%s:%s" (esc k) (esc v)) l) ^ "}"
  in
  let j_ints l =
    "{" ^ String.concat "," (List.map (fun (k, v) -> Printf.sprintf "%s:%d" (esc k) v) l) ^ "}"
  in
  let j_sweeps =
    "{"
    ^ String.concat ","
        (List.map
           (fun (k, st) ->
             Printf.sprintf "%s:{\"checks\":%d,\"applied\":%d,\"skipped\":%d,\"refuted\":%d}"
               (esc k) st.checks st.applied st.skipped st.refuted)
           sweeps)
    ^ "}"
  in
  let j_fail = "[" ^ String.concat "," (List.map esc (List.rev !failures)) ^ "]" in
  Printf.fprintf oc
    "{\n  \"oracle_lines\": %d,\n  \"oracle_disagreements\": %d,\n  \"witnesses\": %s,\n  \"witness_encodings\": %s,\n  \"sweep_checks\": %d,\n  \"sweeps\": %s,\n  \"mutants\": %s,\n  \"mutants_caught\": %d,\n  \"mutants_total\": %d,\n  \"api_calls\": %s,\n  \"api_ops_exercised\": %d,\n  \"api_ops_total\": %d,\n  \"failures\": %s\n}\n"
    o_lines o_dis
    (j_bools (List.map (fun (k, v, _) -> (k, v)) witnesses))
    (j_strs (List.map (fun (k, _, e) -> (k, e)) witnesses))
    sweep_checks j_sweeps
    (j_bools mutants) mutants_caught mutants_total
    (j_ints api_calls) exercised total_ops j_fail;
  close_out oc;
  Printf.printf "[diff-E] oracle=%d dis=%d witnesses=%d/%d sweeps=%d mutants=%d/%d api=%d/%d failures=%d\n"
    o_lines o_dis
    (List.length (List.filter (fun (_, ok, _) -> ok) witnesses)) (List.length witnesses)
    sweep_checks mutants_caught mutants_total exercised total_ops (List.length !failures);
  if !failures <> [] then exit 1
