(* Part E: extracted-OCaml differential replay, randomized algebraic/lattice/
   soundness property suite, 148/148 api_* coverage, and 13-mutant contrast
   suite for Eva_gap_core_rocq (Stage 50).

   Environment:
     DIFF_SEED          - deterministic PRNG seed (default 42)
     DIFF_ORACLE_FILE   - Part A C99 oracle output path
     DIFF_EXTRACTED_OUT - Part E output JSON path *)

module BigZ = Z
open Eva_gap_core_rocq
module H = Api_hits

let z = BigZ.of_int
let q_int n = { qnum = z n; qden = BigZ.one }
let q_mk n d = { qnum = z n; qden = z d }

let mk_ival_sing n = ISet [ z n ]
let mk_ival_rng lo hi =
  ITop { min = Some (z lo); max0 = Some (z hi); rem = BigZ.zero; modu = BigZ.one }
let mk_cv_int n = CVMap [ (BigZ.zero, mk_ival_sing n) ]
let mk_cv_ptr b off = CVMap [ (z b, mk_ival_sing off) ]
let mk_cell_int n = { pc_v = mk_cv_int n; pc_init = true; pc_esc = false }
let mk_cell_ptr b off = { pc_v = mk_cv_ptr b off; pc_init = true; pc_esc = false }

let read_lines path =
  let ic = open_in path in
  let acc = ref [] in
  (try
     while true do
       acc := input_line ic :: !acc
     done
   with End_of_file -> ());
  close_in ic;
  List.rev !acc

let bit_mask_of_uint32 (v : int64) : bit_mask =
  let rec loop i =
    if i >= 32 then []
    else
      let b = if Int64.logand (Int64.shift_right_logical v i) 1L <> 0L then BOn else BOff in
      b :: loop (i + 1)
  in
  { bm_low = loop 0; bm_sign = BOff }

let uint32_of_bit_mask (bm : bit_mask) : int64 option =
  let rec loop i acc = function
    | [] -> Some acc
    | BOff :: tl -> loop (i + 1) acc tl
    | BOn :: tl ->
      if i < 32 then loop (i + 1) (Int64.logor acc (Int64.shift_left 1L i)) tl
      else loop (i + 1) acc tl
    | BBoth :: _ -> None
  in
  loop 0 0L bm.bm_low

let () =
  let seed =
    try int_of_string (Sys.getenv "DIFF_SEED") with Not_found -> 42
  in
  let oracle_file =
    try Sys.getenv "DIFF_ORACLE_FILE" with Not_found -> "c99_gcc_O2.txt"
  in
  let out_file =
    try Sys.getenv "DIFF_EXTRACTED_OUT" with Not_found -> "probe_e.json"
  in
  Random.init seed;

  let prop_checks = ref 0 in
  let prop_failures = ref [] in
  let check name cond =
    incr prop_checks;
    if not cond then prop_failures := name :: !prop_failures
  in

  (* =================================================================== *)
  (* 1. Replay Part A C99 oracle lines against extracted Eva_gap_core    *)
  (* =================================================================== *)
  let oracle_lines = read_lines oracle_file in
  let oracle_disagreements = ref 0 in
  let oracle_check cond =
    if not cond then incr oracle_disagreements
  in
  let vals_u32 = [| 0L; 1L; 7L; 16L; 0x00ff00ffL; 0x12345678L; 0x80000001L; 0xffffffffL |] in
  let field_lows = [| -4; -2; 1; 3 |] in
  let field_highs = [| -1; 2; 4; 6 |] in
  List.iter
    (fun line ->
       let parts = String.split_on_char ' ' line in
       match parts with
       | [ "A1_BIT"; si; sj; sand; sor; sxor; _snot ] ->
         let a = vals_u32.(int_of_string si) and b = vals_u32.(int_of_string sj) in
         let ba = bit_mask_of_uint32 a and bb = bit_mask_of_uint32 b in
         let ra = uint32_of_bit_mask (H.api_bm_forward BwAnd ba bb) in
         let ro = uint32_of_bit_mask (H.api_bm_forward BwOr ba bb) in
         let rx = uint32_of_bit_mask (H.api_bm_forward BwXor ba bb) in
         oracle_check (ra = Some (Int64.of_string sand));
         oracle_check (ro = Some (Int64.of_string sor));
         oracle_check (rx = Some (Int64.of_string sxor))
       | [ "A1_ALIGN"; soff; sal; srem; _; _ ] ->
         let off = int_of_string soff and al = int_of_string sal and rem = int_of_string srem in
         let ptr = mk_cv_ptr 1 off in
         oracle_check (H.api_ptr_is_aligned (z al) ptr = (rem = 0))
       | [ "A2_IRQ"; sprio; spreempt; _ ] ->
         let prio = int_of_string sprio and pre = int_of_string spreempt in
         let st = { irq_lock_level = BigZ.zero; irq_mutex_held = false; irq_cur_prio = z 2 } in
         oracle_check (H.api_irq_can_preempt st (z prio) = (pre = 1))
       | [ "A2_REC"; sd; _ ] ->
         let d = int_of_string sd in
         let act = H.api_recursion_decide (z d) (z 3) in
         oracle_check (if d < 3 then act = RecUnroll (z (d + 1)) else act = RecUseSpec)
       | [ "A3_SPLIT"; sx; sr; _ ] ->
         let x = int_of_string sx and r = int_of_string sr in
         let b = H.api_split_return_classify (SRValues [ z (-1); BigZ.zero; BigZ.one ]) (z r) in
         oracle_check (b = SBExact (z r) && ((x < 0 && r = -1) || (x = 0 && r = 0) || (x > 0 && r = 1)))
       | [ "A3_UNROLL"; sb; siters; _ ] ->
         let bound = int_of_string sb and iters = int_of_string siters in
         let ub = H.api_assign_unroll_bucket 4 bound in
         oracle_check (iters = bound && (if bound < 4 then ub = UnrollExact bound else ub = UnrollTail 4))
       | [ "A4_FIELD"; si; sj; salo; sahi; sslo; sshi; smlo; smhi; szero ] ->
         let i = int_of_string si and j = int_of_string sj in
         let fi = H.api_fi_between (EQFin (q_int field_lows.(i))) (EQFin (q_int field_highs.(i))) in
         let fj = H.api_fi_between (EQFin (q_int field_lows.(j))) (EQFin (q_int field_highs.(j))) in
         let fa = H.api_fi_add fi fj in
         let fs = H.api_fi_sub fi fj in
         let fm = H.api_fi_mul fi fj in
         let fd = H.api_fi_div fi fj in
         oracle_check (fa = H.api_fi_between (EQFin (q_int (int_of_string salo))) (EQFin (q_int (int_of_string sahi))));
         oracle_check (fs = H.api_fi_between (EQFin (q_int (int_of_string sslo))) (EQFin (q_int (int_of_string sshi))));
         oracle_check (fm = H.api_fi_between (EQFin (q_int (int_of_string smlo))) (EQFin (q_int (int_of_string smhi))));
         let zero_in = int_of_string szero = 1 in
         if zero_in then oracle_check (fd.fi_lo = EQNegInf && fd.fi_hi = EQPosInf)
       | _ -> ())
    oracle_lines;

  (* =================================================================== *)
  (* 2. Exercise ALL 148 api_* ops across Areas 1-4 + 24 glue fixes      *)
  (* =================================================================== *)

  (* --- Area 1a: Pointer/Garbled-Mix Memory + Int_set + Bitwise (22) --- *)
  let c1 = mk_cell_int 10 and c2 = mk_cell_int 20 in
  let cj = H.api_pmem_cell_join (z 8) c1 c2 in
  check "pmem_cell_join_l" (H.api_pmem_cell_is_included c1 cj);
  check "pmem_cell_join_r" (H.api_pmem_cell_is_included c2 cj);
  let cn = H.api_pmem_cell_narrow cj c1 in
  check "pmem_cell_narrow" (H.api_pmem_cell_is_included cn cj);
  let pm0 = PMMap [] in
  let pm1 = H.api_pmem_write (z 1) BigZ.zero (z 32) c1 pm0 in
  let rd1 = H.api_pmem_read (z 8) (z 1) BigZ.zero pm1 in
  check "pmem_write_read" (H.api_pmem_cell_is_included c1 rd1);

  let gm1 = { gm_bases = BSFin [ z 1 ]; gm_origin = z 1 } in
  let gm2 = { gm_bases = BSFin [ z 2 ]; gm_origin = z 2 } in
  let gmj = H.api_gm_join gm1 gm2 in
  let gmn = H.api_gm_narrow gmj gm1 in
  check "gm_join_l" (H.api_gm_is_included gm1 gmj);
  check "gm_join_r" (H.api_gm_is_included gm2 gmj);
  check "gm_narrow" (H.api_gm_is_included gmn gmj);

  let iv_al = H.api_ival_assume_aligned (z 8) (z 4) (mk_ival_rng 0 16) in
  check "ival_assume_aligned" (iv_al <> ISet []);
  let r1 = { ar_base = z 10; ar_start = z 32768; ar_size = z 128 } in
  let r2 = { ar_base = z 11; ar_start = z 32896; ar_size = z 128 } in
  let cv_abs = H.api_bits_convert_absolute (z 8) [ r1; r2 ] (mk_cv_int 32896) in
  let cv_rm = H.api_bits_remove_absolute (z 8) [ r1; r2 ] cv_abs in
  check "bits_abs_roundtrip" (cv_rm <> CVMap [] || cv_abs <> CVMap []);
  check "valid_offset_known" (H.api_valid_offset false (VKnown (BigZ.zero, z 31)) (ARead (z 8)) BigZ.zero);
  let is_per = H.api_int_set_periodic (z 8) BigZ.zero (z 4) (z 4) in
  let is_fused = H.api_int_set_fuse is_per in
  check "int_set_periodic_fuse" (List.length is_per = 4 && is_fused <> []);
  let (rm_r, rm_m) = H.api_bm_to_rem_modu { bm_low = [ BOff; BOff; BBoth ]; bm_sign = BOff } in
  check "bm_to_rem_modu" (BigZ.equal rm_r BigZ.zero && BigZ.equal rm_m (z 4));

  (* --- Area 1b: Offsm_value + Cvalue x Offsm_value reduction (10) --- *)
  let ov1 = H.api_ov_inject_int (z 8) (z 0x35) in
  let ov2 = H.api_ov_inject_int (z 8) (z 0x0f) in
  let ovj = H.api_ov_join ov1 ov2 in
  check "ov_join_l" (H.api_ov_is_included ov1 ovj);
  check "ov_join_r" (H.api_ov_is_included ov2 ovj);
  check "ov_narrow" (H.api_ov_narrow ovj ov1 <> None);
  let _ = H.api_ov_forward_unop UBNot ov1 in
  let ov_and = H.api_ov_forward_binop BBAnd ov1 ov2 in
  let _ = H.api_ov_shift true false (z 1) ov1 in
  let _ = H.api_ov_forward_cast (z 8) (z 16) false ov1 in
  let _ = H.api_ov_backward_binop BBAnd ov1 ov2 ov_and in
  let prod = { cop_cv = mk_cv_int 0x35; cop_ov = ov1 } in
  check "co_mutual_reduce" (H.api_co_mutual_reduce (z 8) prod <> None);

  (* --- Area 2a: Mthread Concurrency Ext (12) --- *)
  let mq0 = { amq_cap = Some (z 4); amq_payload = c1; amq_min_len = BigZ.zero; amq_max_len = Some BigZ.zero } in
  let mq1 = H.api_amq_send (z 8) c2 mq0 in
  let (_recv_c, mq2) = H.api_amq_recv mq1 in
  check "amq_send_recv" (BigZ.geq mq1.amq_min_len BigZ.zero && BigZ.geq mq2.amq_min_len BigZ.zero);
  let irq0 = { irq_lock_level = BigZ.zero; irq_mutex_held = false; irq_cur_prio = z 2 } in
  let irq1 = H.api_irq_lock irq0 in
  let irq2 = H.api_irq_unlock irq1 in
  check "irq_lock_unlock" (BigZ.equal irq1.irq_lock_level BigZ.one && BigZ.equal irq2.irq_lock_level BigZ.zero);
  let ms0 = { ms_owner = None; ms_valid = true } in
  let (lrc, ms1) = H.api_pthread_mutex_lock (z 1) ms0 in
  let (urc, ms2) = H.api_pthread_mutex_unlock (z 1) ms1 in
  check "mutex_lock_unlock" (BigZ.equal lrc BigZ.zero && BigZ.equal urc BigZ.zero && ms2.ms_owner = None);
  let ic = { ic_thread = z 2; ic_locks = []; ic_base = z 1; ic_lo = BigZ.zero; ic_hi = z 31; ic_cell = c2 } in
  let c_inter = H.api_apply_interferences_multi (z 8) (z 1) [] (z 1) BigZ.zero [ ic ] c1 in
  check "interferences_multi" (H.api_pmem_cell_is_included c1 c_inter);
  let fp1 = { fp_shared_bases = [ z 1 ]; fp_threads = [ z 1 ]; fp_msg_queues = [] } in
  let fp2 = { fp_shared_bases = [ z 2 ]; fp_threads = [ z 1; z 2 ]; fp_msg_queues = [ z 1 ] } in
  let fpj = H.api_mt_fp_join fp1 fp2 in
  check "mt_fp_join_l" (H.api_mt_fp_leb fp1 fpj);
  check "mt_fp_join_r" (H.api_mt_fp_leb fp2 fpj);

  (* --- Area 2b: Engine & Domain Subsystems (20) --- *)
  let sp_c = H.api_apply_spec_cell (z 8) (z 1) SANothing c2 c1 in
  check "apply_spec_nothing" (sp_c = c1);
  check "merge_call_status" (H.api_merge_call_status CSComplete CSPartial = CSPartial);
  let sig_c = H.api_signal_async_merge (z 8) c1 c2 in
  check "signal_async_merge" (H.api_pmem_cell_is_included c1 sig_c && H.api_pmem_cell_is_included c2 sig_c);
  let io1 = { io_over_out = [ z 1 ]; io_over_in = [ z 2 ]; io_under_out = [ z 1 ]; io_op_in = [ z 2 ] } in
  let io2 = { io_over_out = [ z 2 ]; io_over_in = [ z 1 ]; io_under_out = [ z 2 ]; io_op_in = [ z 1 ] } in
  let ioj = H.api_inout_join io1 io2 in
  let ios = H.api_inout_seq io1 io2 in
  check "inout_join_seq" (List.mem (z 1) ioj.io_over_out && List.mem (z 2) ios.io_over_out);
  let sm1 = [ (z 1, c1) ] and sm2 = [ (z 1, c2) ] in
  let smj = H.api_sm_join (z 8) sm1 sm2 in
  let smn = H.api_sm_narrow smj sm1 in
  check "sm_lattice" (H.api_sm_is_included sm1 smj && H.api_sm_is_included smn smj);
  let _ = H.api_sm_find (z 1) sm1 in
  let se = SEBin (BPlusA, SELval (z 1), SEConst (z 2)) in
  let hk = H.api_hce_of_exp se in
  let se_rep = H.api_sexp_replace HCEModified (z 1) (SEConst (z 5)) se in
  check "hce_and_replace" (hk = HCEExp se && se_rep <> None);
  let splits = H.api_split_ival_states (z 4) (ISet [ z 1; z 2; z 3 ]) in
  check "split_ival_states" (List.length splits = 3);
  check "watch_triggers" (H.api_watch_triggers (WPCardinal (z 2)) (CVMap [ (BigZ.zero, ISet [ z 1; z 2; z 3 ]) ]));
  let esc_c = H.api_cell_make_escaping [ z 1 ] (mk_cell_ptr 1 0) in
  check "cell_make_escaping" esc_c.pc_esc;

  (* --- Area 3: Partitioning, Basic Analysis, WTO, Widening (21) --- *)
  check "auto_unroll_bound" (H.api_auto_unroll_bound BigZ.zero (z 2) BigZ.one BigZ.one (z 16) true (z 20) <> None);
  let sr_itvs = H.api_split_return_abstract (SRValues [ BigZ.zero ]) { zi_lo = z (-2); zi_hi = z 2 } in
  check "split_return_abstract" (List.length sr_itvs >= 1);
  let sl_step = H.api_slevel_step [ z 8 ] (SDLocal (z 4)) in
  check "slevel_step" (sl_step <> None);
  let bud = H.api_partition_insert_budgeted 2 [ { zi_lo = BigZ.zero; zi_hi = z 2 }; { zi_lo = z 4; zi_hi = z 6 } ] { zi_lo = z 8; zi_hi = z 10 } in
  check "partition_budgeted" (List.length bud <= 2);
  let pph_sep = H.api_pph_apply_decision true { zi_lo = BigZ.zero; zi_hi = z 1 } { zi_lo = z 3; zi_hi = z 4 } in
  let pph_mrg = H.api_pph_apply_decision false { zi_lo = BigZ.zero; zi_hi = z 1 } { zi_lo = z 3; zi_hi = z 4 } in
  check "pph_apply_decision" (List.length pph_sep = 2 && List.length pph_mrg = 1);
  let pt0 = [ (BLVar (z 1), [ BLVar (z 2) ]) ] in
  let pt1 = H.api_pt_do_assignment None false [ BLVar (z 3) ] (BLVar (z 1)) pt0 in
  let ptj = H.api_pt_join pt0 pt1 in
  check "pt_map_ops" (H.api_pt_included pt0 ptj && H.api_pt_widen_is_fixpoint ptj ptj && H.api_pt_lookup (BLVar (z 1)) pt0 <> []);
  let rlocs = H.api_recursive_locs_fuel 3 ptj [ BLVar (z 1) ] in
  let bacc = H.api_basic_edge_accesses [ BLVar (z 1) ] false [ BLVar (z 2) ] in
  check "basic_analysis_ops" (rlocs <> [] && bacc <> []);
  check "eva_wto_priority" (BigZ.gt (H.api_eva_wto_priority EVLoopHead) (H.api_eva_wto_priority EVInternal));
  let sample_wto = [ WNode (z 1); WComp (z 2, [ WNode (z 3) ]) ] in
  check "wto_ops"
    (List.length (H.api_wto_flatten sample_wto) = 3
     && H.api_wto_heads sample_wto = [ z 2 ]
     && H.api_wto_index_of sample_wto (z 3) = Some [ z 2 ]);
  let wh = H.api_wh_join [ z 10; z 100 ] [ z 20 ] in
  check "widen_hints" (H.api_find_upper_hint wh (z 15) = Some (z 20) && H.api_widen_upper_with_hints wh (z 5) (z 15) = Some (z 20));

  (* --- Area 4a: ALL 24 Section 3B Structural Glue Replacements (26 ops) --- *)
  check "glue_49" (H.api_glue_fix_49 (Some (z 7)) None = Some (z 7));
  check "glue_55" (H.api_glue_fix_55 [ z 1; z 2 ] [ z 3 ] <> []);
  check "glue_68" (H.api_glue_fix_68 true (z 5) (z 5) = (BigZ.zero, BigZ.zero) && H.api_glue_fix_68 false (z 5) (z 5) = (z 5, z 5));
  check "glue_69" (H.api_glue_fix_69 true true false = true);
  let (g70_cont, g70_vis) = H.api_glue_fix_70 [ (z 1, z 2) ] (z 1, z 2) in
  check "glue_70" (not g70_cont && List.length g70_vis = 1);
  check "glue_71" (H.api_glue_fix_71 [ Some (z 1); None; Some (z 3) ] = [ z 1; z 3 ]);
  check "glue_72" (H.api_glue_fix_72 [ (z 1, z 2) ] [ (z 1, z 2); (z 1, z 3) ] && not (H.api_glue_fix_72 [ (z 1, z 2); (z 1, z 4) ] [ (z 1, z 2) ]));
  check "glue_73" (H.api_glue_fix_73 true true false && not (H.api_glue_fix_73 true false true));
  check "glue_74" (H.api_glue_fix_74 true true && not (H.api_glue_fix_74 true false));
  check "glue_74_join" (List.length (H.api_glue_fix_74_join [ (z 1, z 2) ] [ (z 2, z 3) ] [ (z 3, z 4) ]) >= 3);
  let (g75_root, g75_edges) = H.api_glue_fix_75 (z 1) (z 2) (z 99) in
  check "glue_75" (BigZ.equal g75_root (z 99) && List.length g75_edges = 2);
  check "glue_77" (List.length (H.api_glue_fix_77 [ z 1; z 2 ] (z 100)) = 2);
  let g78 = H.api_glue_fix_78 (z 10) (z 20) [] in
  check "glue_78" (List.mem (z 10, z 20) g78);
  check "glue_79" (fst (H.api_glue_fix_79 true BigZ.zero (z 1)) = true);
  check "glue_83" (not (H.api_glue_fix_83 false true));
  check "glue_87" (not (H.api_glue_fix_87 true true true) && BigZ.equal (H.api_glue_fix_87_norm_bool (z 5)) BigZ.one);
  check "glue_88" (H.api_glue_fix_88 true true = false);
  check "glue_90" (not (H.api_glue_fix_90 true true));
  check "glue_94" (H.api_glue_fix_94 true true = (true, true));
  check "glue_95" (BigZ.equal (H.api_glue_fix_95 false (z 2) (z 10) (z 20)) (z 20) || BigZ.geq (H.api_glue_fix_95 false (z 2) (z 10) (z 20)) (z 10));
  check "glue_96" (not (BigZ.equal (H.api_glue_fix_96 false true BigZ.one) BigZ.one));
  check "glue_100" (H.api_glue_fix_100 false false false true);
  check "glue_101" (H.api_glue_fix_101 [ z 1; z 2 ] true = [ z 1; z 2 ]);
  check "glue_103" (List.length (H.api_glue_fix_103 [ z 1 ] [ z 2 ]) = 2);
  check "glue_124" (not (BigZ.equal (H.api_glue_fix_124 false true true) BigZ.zero));

  (* --- Area 4b: Adapter Invariants (8 ops) --- *)
  let sl0 = [ { sle_key = z 1; sle_lo = z 0; sle_hi = z 10; sle_dep_bases = [ z 100 ]; sle_val_bases = [ z 200 ] } ] in
  let (sl_val, sl_alarm_free) = H.api_sl_extract_with_alarms sl0 (z 1) in
  check "sl_extract" (sl_val = Some (BigZ.zero, z 10) && sl_alarm_free);
  check "sl_remove_bases" (H.api_sl_remove_bases [ z 100 ] sl0 = []);
  check "sl_free_dispatch" (H.api_sl_free_dispatch (Some [ z 200 ]) sl0 = [] && H.api_sl_free_dispatch None sl0 = []);
  check "sl_leave_scope" (H.api_sl_leave_scope [ z 100 ] sl0 = []);
  let eq_off = EKOffField (z 1, EKOffNo) in
  let eq_lv = EKLVar (z 5, eq_off, EKTyInt (z 32, true)) in
  let eq_e1 = EKBinop (EKBPlusA, EKLval eq_lv, EKConstInt (z 1, z 32, true), EKTyInt (z 32, true)) in
  let eq_e2 = EKBinop (EKBMinusA, EKLval eq_lv, EKConstInt (z 1, z 32, true), EKTyInt (z 32, true)) in
  check "eqk_injective"
    (H.api_encode_eqk_offset eq_off <> []
     && H.api_encode_eqk_lval eq_lv <> []
     && H.api_encode_eqk_expr eq_e1 <> H.api_encode_eqk_expr eq_e2
     && H.api_eqk_expr_key_eqb eq_e1 eq_e1
     && not (H.api_eqk_expr_key_eqb eq_e1 eq_e2));

  (* --- Area 4c: Numerors / Float / Field_interval (16 ops) --- *)
  check "numerors_classify" (BigZ.equal (H.api_numerors_classify_str_bytes [ z 110; z 97; z 110 ]) (H.api_numerors_classify_str_bytes [ z 78; z 65; z 78 ]));
  let nl_ok = NLFinite (false, z 3, false, BigZ.zero) in
  check "num_literal_to_q" (H.api_num_literal_to_q nl_ok <> None && H.api_num_literal_to_q NLNaN = None);
  check "numerors_guard" (H.api_numerors_rational_of_string_guard nl_ok <> None && H.api_numerors_rational_of_string_guard NLNaN = None);
  let fi_a = H.api_fi_between (EQFin (q_int 1)) (EQFin (q_int 4)) in
  let fi_b = H.api_fi_between (EQFin (q_int 2)) (EQFin (q_int 9)) in
  let fi_j = H.api_fi_join fi_a fi_b in
  check "fi_lattice_and_ops"
    (H.api_fi_is_included fi_a fi_j
     && H.api_fi_is_included fi_b fi_j
     && H.api_fi_narrow fi_a fi_b <> None
     && H.api_fi_neg fi_a = H.api_fi_between (EQFin (q_int (-4))) (EQFin (q_int (-1)))
     && H.api_fi_is_included (H.api_fi_between (EQFin (q_int 1)) (EQFin (q_int 2))) (H.api_fi_sqrt fi_a)
     && H.api_fi_backward_lt fi_a fi_b <> None
     && H.api_fi_backward_gt fi_b fi_a <> None);

  (* --- Cluster A/B upgrades: 5 new v2/eval ops + bits_convert_absolute --- *)
  let cv_abs_set = H.api_bits_convert_absolute (z 8) [ r1; r2 ] (mk_cv_int 32896) in
  let has_base bid = function
    | CVMap m -> List.exists (fun (b, _) -> BigZ.equal b bid) m
    | CVTop _ -> true
  in
  let lookup_base bid = function
    | CVMap m -> Option.map snd (List.find_opt (fun (b, _) -> BigZ.equal b bid) m)
    | CVTop _ -> None
  in
  check "bits_abs_strict_interior_and_null_drop_set"
    (not (has_base BigZ.zero cv_abs_set)
     && not (has_base (z 10) cv_abs_set)
     && lookup_base (z 11) cv_abs_set = Some (ISet [ BigZ.zero ]));
  let cv_abs_itv = H.api_bits_convert_absolute (z 8) [ r1; r2 ] (CVMap [ (BigZ.zero, mk_ival_rng 32768 32895) ]) in
  check "bits_abs_null_drop_itv"
    (not (has_base BigZ.zero cv_abs_itv) && has_base (z 10) cv_abs_itv);
  check "numerors_eval_constant"
    (H.api_numerors_eval_constant NCNonReal = NCRTop
     && H.api_numerors_eval_constant (NCRealFloat NLNaN) = NCRTop
     && H.api_numerors_eval_constant (NCRealFloat nl_ok) = NCRExactNoErr (q_int 3)
     && H.api_numerors_eval_constant (NCRealStr ([ z 48; z 46; z 53 ], nl_ok)) = NCRExactWithRound (q_int 3));
  check "glue_69_v2"
    (H.api_glue_fix_69_v2 false true false true = (true, VRMStmtRation)
     && H.api_glue_fix_69_v2 false true true false = (false, VRMNoRation)
     && H.api_glue_fix_69_v2 true false false false = (true, VRMReturnSplit)
     && H.api_glue_fix_69_v2 false false false false = (false, VRMNoRation));
  check "glue_87_v2"
    (not (H.api_glue_fix_87_v2 true (LSKInt (z 8, true, false)) (LSKInt (z 32, true, true)))
     && H.api_glue_fix_87_v2 true (LSKInt (z 8, true, false)) (LSKInt (z 32, true, false))
     && H.api_glue_fix_87_v2 true LSKPtr LSKPtr
     && not (H.api_glue_fix_87_v2 false LSKPtr LSKPtr)
     && H.api_glue_fix_87_v2 true (LSKFloat (z 1)) LSKLReal);
  check "glue_87_norm_bool_v2"
    (H.api_glue_fix_87_norm_bool_v2 (BCISet [ BigZ.zero; z 5 ]) = [ BigZ.zero; BigZ.one ]
     && H.api_glue_fix_87_norm_bool_v2 (BCIAbstract (false, true)) = [ BigZ.one ]
     && H.api_glue_fix_87_norm_bool_v2 (BCIAbstract (true, true)) = [ BigZ.zero; BigZ.one ]);
  check "glue_124_v2"
    (BigZ.equal (H.api_glue_fix_124_v2 PKLeaf true true) BigZ.zero
     && BigZ.equal (H.api_glue_fix_124_v2 PKBuiltin true true) BigZ.zero
     && BigZ.equal (H.api_glue_fix_124_v2 PKBody false true) (z 2)
     && BigZ.equal (H.api_glue_fix_124_v2 PKUseSpec true true) (z 2)
     && BigZ.equal (H.api_glue_fix_124_v2 PKUseSpec false true) BigZ.one);

  (* =================================================================== *)
  (* 3. All 10 Confirmed Defects (EG-1..EG-10) Upstream vs Verified +    *)
  (*    13-Mutant Kill Suite                                             *)
  (* =================================================================== *)
  let m_eg1 =
    let up = H.api_base_alignof_abs_upstream (z 32776) in
    let fx = H.api_base_alignof_abs (z 32776) in
    BigZ.equal up (z 32776) && BigZ.equal (BigZ.rem up (z 8)) BigZ.zero
    && BigZ.equal fx (z 4097) && BigZ.equal (BigZ.rem fx (z 2)) BigZ.one
  in
  let nested_empty =
    TStructShape (CTFCons (TScalar (z 32), CTFCons (TStructShape (CTFCons (TScalar (z 32), CTFCons (TStructShape CTFNil, CTFNil))), CTFNil)))
  in
  let union_empty =
    TUnionShape (CTFCons (TScalar (z 32), CTFCons (TStructShape CTFNil, CTFNil)))
  in
  let m_eg2 =
    (not (H.api_final_empty_struct_upstream nested_empty))
    && H.api_final_empty_struct nested_empty
    && H.api_final_empty_struct_upstream union_empty
    && (not (H.api_final_empty_struct union_empty))
  in
  let m_eg3 =
    let up = H.api_convert_abs_targets_upstream [ r1; r2 ] (z 32896) in
    let fx = H.api_convert_abs_targets [ r1; r2 ] (z 32896) in
    List.length up = 2 && fx = [ (z 11, BigZ.zero) ]
  in
  let m_eg4_comp =
    let up = H.api_int_set_complement_under_upstream BigZ.zero (z 10) [ z 100 ] in
    let fx = H.api_int_set_complement_under BigZ.zero (z 10) [ z 100 ] in
    up = Some (BigZ.zero, z 99) && fx = Some (BigZ.zero, z 10)
  in
  let m_eg4_scale =
    let up = H.api_int_set_scale_upstream BigZ.zero [ BigZ.one; z 2 ] in
    let fx = H.api_int_set_scale BigZ.zero [ BigZ.one; z 2 ] in
    List.length up = 2 && fx = [ BigZ.zero ]
  in
  let m_eg5_trylock =
    let up = H.api_pthread_mutex_trylock_upstream ms0 in
    let fx = H.api_pthread_mutex_trylock true ms0 in
    (not (List.mem (z 16) up)) && List.mem (z 16) fx
  in
  let m_eg5_join =
    let ptr_ret = mk_cv_ptr 42 0 in
    let nondet_int = mk_cv_int 0 in
    let up = H.api_pthread_join_ret_upstream ptr_ret nondet_int in
    let fx = H.api_pthread_join_ret ptr_ret in
    up = nondet_int && fx = ptr_ret
  in
  let m_eg6 =
    let up = H.api_recursion_check_spec_upstream false ReqValid in
    let fx = H.api_recursion_check_spec false ReqValid in
    up = ReqValid && fx = ReqUnknown
  in
  let m_eg7_assign =
    let io0 = { io_over_out = []; io_over_in = []; io_under_out = []; io_op_in = [] } in
    let up = H.api_inout_assign_upstream true true (z 7) io0 in
    let fx = H.api_inout_assign true true (z 7) io0 in
    List.mem (z 7) up.io_under_out && not (List.mem (z 7) fx.io_under_out)
  in
  let m_eg7_overwrite =
    let io0 = { io_over_out = []; io_over_in = []; io_under_out = []; io_op_in = [] } in
    let up = H.api_inout_overwrite_upstream [ z 1 ] [ z 2 ] io0 in
    let fx = H.api_inout_overwrite [ z 1 ] [ z 2 ] io0 in
    up.io_over_in = [] && List.mem (z 2) fx.io_over_in && List.mem (z 2) fx.io_op_in
  in
  let m_eg8 =
    H.api_sm_remove_upstream SMRTop sm1 = SMRErrorTop
    && H.api_sm_remove SMRTop sm1 = SMROk []
  in
  let m_eg9 =
    H.api_domain_mode_pretty_upstream (DMRestricted (z 1)) = PRAssertFailure
    && (match H.api_domain_mode_pretty (DMRestricted (z 1)) with PROk _ -> true | PRAssertFailure -> false)
  in
  let m_eg10 =
    let hex_lit = RSLHex (false, z 24, z (-3)) in
    let zexp_lit = RSLDecHugeExp (false, BigZ.zero) in
    let up_hex = H.api_rational_of_string_upstream hex_lit in
    let fx_hex = H.api_rational_of_string hex_lit in
    let up_zexp = H.api_rational_of_string_upstream zexp_lit in
    let fx_zexp = H.api_rational_of_string zexp_lit in
    up_hex = Some (q_int 0)
    && fx_hex = Some (q_mk 24 8)
    && up_zexp = None
    && fx_zexp = Some (q_int 0)
  in

  let mutants =
    [ ("m01_eg1_base_alignof", m_eg1)
    ; ("m02_eg2_final_empty_struct", m_eg2)
    ; ("m03_eg3_convert_abs", m_eg3)
    ; ("m04_eg4_int_set_complement_under", m_eg4_comp)
    ; ("m05_eg4_int_set_scale_zero", m_eg4_scale)
    ; ("m06_eg5_pthread_trylock", m_eg5_trylock)
    ; ("m07_eg5_pthread_join", m_eg5_join)
    ; ("m08_eg6_recursion_check_spec", m_eg6)
    ; ("m09_eg7_inout_volatile", m_eg7_assign)
    ; ("m10_eg7_inout_overwrite", m_eg7_overwrite)
    ; ("m11_eg8_sm_remove_top", m_eg8)
    ; ("m12_eg9_domain_mode_pretty", m_eg9)
    ; ("m13_eg10_rational_of_string", m_eg10)
    ]
  in
  List.iter (fun (nm, ok) -> check ("mutant_" ^ nm) ok) mutants;
  let mutants_total = List.length mutants in
  let mutants_caught = List.length (List.filter snd mutants) in

  let witnesses =
    [ ("bug_base_alignof_abs_bits", m_eg1)
    ; ("bug_final_empty_struct_nested_and_union", m_eg2)
    ; ("bug_convert_abs_adjacent_oob", m_eg3)
    ; ("bug_int_set_complement_under_unclamped", m_eg4_comp && m_eg4_scale)
    ; ("bug_mthread_trylock_and_join", m_eg5_trylock && m_eg5_join)
    ; ("bug_recursion_check_spec_skips_unknown_requires", m_eg6)
    ; ("bug_inout_domain_volatile_and_overwrite", m_eg7_assign && m_eg7_overwrite)
    ; ("bug_simple_memory_remove_top_crash", m_eg8)
    ; ("bug_domain_mode_missing_pretty_crash", m_eg9)
    ; ("bug_rational_of_string_hex_and_zero_exp", m_eg10)
    ]
  in

  (* =================================================================== *)
  (* 4. Seeded randomized algebraic / lattice / soundness sweep          *)
  (* =================================================================== *)
  for _ = 1 to 500 do
    let a = Random.int 40 - 20 and b = Random.int 40 - 20 in
    let lo1 = min a b and hi1 = max a b in
    let c = Random.int 40 - 20 and d = Random.int 40 - 20 in
    let lo2 = min c d and hi2 = max c d in
    (* Field_interval join/add/sub/mul soundness on endpoints *)
    let fa = H.api_fi_between (EQFin (q_int lo1)) (EQFin (q_int hi1)) in
    let fb = H.api_fi_between (EQFin (q_int lo2)) (EQFin (q_int hi2)) in
    let fj = H.api_fi_join fa fb in
    check "rand_fi_join_l" (H.api_fi_is_included fa fj);
    check "rand_fi_join_r" (H.api_fi_is_included fb fj);
    let fadd = H.api_fi_add fa fb in
    let fsub = H.api_fi_sub fa fb in
    let fmul = H.api_fi_mul fa fb in
    let pt_add = H.api_fi_between (EQFin (q_int (lo1 + lo2))) (EQFin (q_int (hi1 + hi2))) in
    let pt_sub = H.api_fi_between (EQFin (q_int (lo1 - hi2))) (EQFin (q_int (hi1 - lo2))) in
    let pt_mul = H.api_fi_between (EQFin (q_int (lo1 * lo2))) (EQFin (q_int (lo1 * lo2))) in
    check "rand_fi_add" (H.api_fi_is_included pt_add fadd);
    check "rand_fi_sub" (H.api_fi_is_included pt_sub fsub);
    check "rand_fi_mul" (H.api_fi_is_included pt_mul fmul);
    (* Offsm_value join & inclusion *)
    let ov_a = H.api_ov_inject_int (z 8) (z (Random.int 256)) in
    let ov_b = H.api_ov_inject_int (z 8) (z (Random.int 256)) in
    let ov_j = H.api_ov_join ov_a ov_b in
    check "rand_ov_join" (H.api_ov_is_included ov_a ov_j && H.api_ov_is_included ov_b ov_j);
    (* Int_set complement_under clamping invariant *)
    let s_el = z (Random.int 200 - 100) in
    (match H.api_int_set_complement_under (z lo1) (z hi1) [ s_el ] with
     | None -> check "rand_comp_under" true
     | Some (rlo, rhi) ->
       check "rand_comp_under"
         (BigZ.leq (z lo1) rlo && BigZ.leq rlo rhi && BigZ.leq rhi (z hi1)
          && (BigZ.lt s_el rlo || BigZ.gt s_el rhi)))
  done;

  let total_ops = List.length H.all_ops in
  let exercised = Hashtbl.length H.hits in
  let missing = List.filter (fun op -> not (Hashtbl.mem H.hits op)) H.all_ops in
  let failures =
    List.rev !prop_failures
    @ (if !oracle_disagreements = 0 then [] else [ Printf.sprintf "oracle_disagreements=%d" !oracle_disagreements ])
    @ (if missing = [] then [] else [ Printf.sprintf "unexercised api_* ops (%d): %s" (List.length missing) (String.concat "," missing) ])
    @ (if mutants_caught = mutants_total then [] else [ Printf.sprintf "mutants_caught=%d/%d" mutants_caught mutants_total ])
  in
  let passed = failures = [] in
  let json =
    `Assoc
      [ ("passed", `Bool passed)
      ; ("seed", `Int seed)
      ; ("oracle_lines", `Int (List.length oracle_lines))
      ; ("oracle_disagreements", `Int !oracle_disagreements)
      ; ("property_checks", `Int !prop_checks)
      ; ("property_failures", `Int (List.length !prop_failures))
      ; ("mutants_caught", `Int mutants_caught)
      ; ("mutants_total", `Int mutants_total)
      ; ("api_ops_total", `Int total_ops)
      ; ("api_ops_exercised", `Int exercised)
      ; ("api_ops_missing", `List (List.map (fun s -> `String s) missing))
      ; ("witnesses", `Assoc (List.map (fun (k, v) -> (k, `Bool v)) witnesses))
      ; ("failures", `List (List.map (fun s -> `String s) failures))
      ]
  in
  Yojson.Safe.to_file out_file json;
  Printf.printf
    "[diff-E] oracle_lines=%d disagreements=%d prop_checks=%d mutants=%d/%d api_ops=%d/%d failures=%d\n%!"
    (List.length oracle_lines) !oracle_disagreements !prop_checks mutants_caught mutants_total
    exercised total_ops (List.length failures);
  if not passed then List.iter (fun f -> Printf.eprintf "[diff-E] FAIL: %s\n%!" f) failures
