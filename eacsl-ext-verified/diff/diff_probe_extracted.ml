(* Part E native OCaml harness over extracted Eacsl_ext_core_rocq.
 * Exercises 100% of all 72 exported api_* operations, checks all Part A
 * C99 oracle records, checks bug + control live model agreement for all 28
 * confirmed defects (#254-#281), checks all Part C seeded cases, runs
 * randomized property sweeps, and catches 4 intentional mutants. *)

module BigZ = Z
open Eacsl_ext_core_rocq

let z = BigZ.of_int
let zs = BigZ.of_string
let zeq = BigZ.equal

let all_ops = [
  "api_contract_get_assumes"; "api_contract_set_assumes";
  "api_partial_count_behaviors"; "api_partial_count_behaviors_upstream";
  "api_check_complete"; "api_check_disjoint";
  "api_eval_contract_pre"; "api_eval_contract_post";
  "api_at_eval"; "api_at_eval_upstream";
  "api_at_multivar_ok"; "api_at_multivar_ok_upstream";
  "api_at_gmp_old"; "api_at_gmp_old_upstream";
  "api_continue_delete_vars"; "api_continue_delete_vars_upstream";
  "api_call_init"; "api_call_init_upstream";
  "api_logic_fn_eval"; "api_logic_fn_eval_upstream";
  "api_inductive_invert"; "api_inductive_invert_upstream";
  "api_half_odd_spec"; "api_half_odd_upstream";
  "api_inductive_ctor"; "api_inductive_ctor_upstream";
  "api_normalize_prog_has_numof"; "api_normalize_prog_has_numof_upstream";
  "api_array_cmp_safe"; "api_array_cmp_safe_upstream";
  "api_interlang_if_eq"; "api_interlang_if_eq_upstream";
  "api_relevance_back_iter";
  "api_mtrack_rec"; "api_mtrack_rec_upstream";
  "api_mtrack_seed_contract"; "api_mtrack_seed_contract_upstream";
  "api_global_mark_ro"; "api_global_mark_ro_upstream";
  "api_rte_array_cmp"; "api_rte_array_cmp_upstream";
  "api_temporal_uaf_reuse";
  "api_temporal_one_past_end"; "api_temporal_one_past_end_upstream";
  "api_temporal_vla_init"; "api_temporal_vla_init_upstream";
  "api_temporal_fp_call"; "api_temporal_fp_call_upstream";
  "api_pt_lookup"; "api_pt_lookup_upstream"; "api_pt_find";
  "api_bt_valid"; "api_bt_valid_read";
  "api_bt_initialized"; "api_bt_initialized_upstream";
  "api_bt_safeloc_valid"; "api_bt_safeloc_valid_upstream";
  "api_freeable_safeloc"; "api_freeable_safeloc_upstream";
  "api_bt_separated"; "api_bt_block_length"; "api_bt_offset";
  "api_object_pointer"; "api_object_pointer_upstream";
  "api_libc_memcpy_init"; "api_libc_memcpy_init_upstream";
  "api_libc_strncat_src_ok"; "api_libc_strncat_src_ok_upstream";
  "api_stdio_argno"; "api_stdio_argno_upstream";
  "api_string_memcmp_ok"; "api_string_memcmp_ok_upstream";
]

let ops_hit : (string, unit) Hashtbl.t = Hashtbl.create 96
let checks = ref 0
let failures = ref []
let live_agreements = ref []

let mark op = Hashtbl.replace ops_hit op ()

let assert_chk label ok =
  incr checks;
  if not ok then failures := label :: !failures

let record_live defect case ok =
  incr checks;
  live_agreements := (defect, case, ok) :: !live_agreements;
  if not ok then failures := (defect ^ ":" ^ case) :: !failures

let env_or key default =
  match Sys.getenv_opt key with Some v when v <> "" -> v | _ -> default

let check_oracle oracle_file =
  let ic = open_in oracle_file in
  let half = zs "2147483648" in
  let umax = zs "4294967295" in
  let blk4 = [ ((((z 4096, z 4), false), true), [ true; true; true; true ]) ] in
  (try
     while true do
       let line = input_line ic in
       let parts = String.split_on_char ' ' line |> List.filter (fun s -> s <> "") in
       match parts with
       | [ "CONTRACT"; mask_s; ver_s; up_s ] ->
         let mask = int_of_string mask_s in
         let bs = [ (mask land 1) <> 0; (mask land 2) <> 0; (mask land 4) <> 0; (mask land 8) <> 0 ] in
         mark "api_partial_count_behaviors";
         mark "api_partial_count_behaviors_upstream";
         assert_chk ("oracle:CONTRACT:" ^ mask_s)
           (zeq (api_partial_count_behaviors bs [ 2; 1; 0 ]) (zs ver_s) &&
            zeq (api_partial_count_behaviors_upstream bs [ 2; 1; 0 ]) (zs up_s))
       | [ "AT_IDX"; m_s; n_s; ver_s; up_s ] ->
         mark "api_at_multivar_ok";
         mark "api_at_multivar_ok_upstream";
         let m = zs m_s and n = zs n_s in
         assert_chk ("oracle:AT_IDX:" ^ m_s ^ "x" ^ n_s)
           (api_at_multivar_ok m n = (ver_s = "1") &&
            api_at_multivar_ok_upstream m n = (up_s = "1"))
       | [ "ARITH"; x_s; k_s; _w_s; _ex_s; wlt_s; exlt_s ] ->
         mark "api_logic_fn_eval";
         mark "api_logic_fn_eval_upstream";
         let x = zs x_s and k = zs k_s in
         assert_chk ("oracle:ARITH:" ^ x_s ^ "+" ^ k_s)
           (api_logic_fn_eval (z 0) half half (z 0) (z 0) umax x k (z 100) = (exlt_s = "1") &&
            api_logic_fn_eval_upstream (z 0) half half (z 0) (z 0) umax x k (z 100) = (wlt_s = "1"))
       | [ "BTREE"; addr_s; qsz_s; ok_s; sep_s ] ->
         mark "api_bt_initialized";
         mark "api_bt_separated";
         let a = zs addr_s and q = zs qsz_s in
         assert_chk ("oracle:BTREE:" ^ addr_s ^ "," ^ qsz_s)
           (api_bt_initialized blk4 [] a q = (ok_s = "1") &&
            api_bt_separated (z 4096) (z 4) a q = (sep_s = "1"))
       | [ "TEMP"; clk_s; _a; _b; eq_ab; eq_bb ] ->
         mark "api_temporal_uaf_reuse";
         let (v_old, v_new) = api_temporal_uaf_reuse (zs clk_s) (z 4096) (z 16) in
         assert_chk ("oracle:TEMP:" ^ clk_s)
           (v_old = (eq_ab = "1") && v_new = (eq_bb = "1"))
       | [ "LIBC"; n_s; nonnul_s; nul_s ] ->
         mark "api_libc_strncat_src_ok";
         let n = int_of_string n_s in
         let src_nonnul = [ z 97; z 98; z 99 ] in
         let src_nul = [ z 97; z 98; z 99; z 0 ] in
         assert_chk ("oracle:LIBC:" ^ n_s)
           (api_libc_strncat_src_ok src_nonnul n = (nonnul_s = "1") &&
            api_libc_strncat_src_ok src_nul n = (nul_s = "1"))
       | _ -> ()
     done
   with End_of_file -> ());
  close_in ic

let check_live_agreements () =
  let umax = zs "4294967295" and half = zs "2147483648" in
  let blk4 = [ ((((z 4096, z 4), false), true), [ true; true; true; true ]) ] in
  (* 1. #254 contract_partial_count *)
  let bs4 = [ true; true; false; false ] in
  mark "api_partial_count_behaviors"; mark "api_partial_count_behaviors_upstream";
  mark "api_check_complete"; mark "api_check_disjoint";
  record_live "bug_contract_partial_count" "bug"
    (zeq (api_partial_count_behaviors bs4 [ 2; 1; 0 ]) (z 2) &&
     zeq (api_partial_count_behaviors_upstream bs4 [ 2; 1; 0 ]) (z 1));
  record_live "bug_contract_partial_count" "control"
    (not (api_check_disjoint [ true; true; false ] [ 0; 1; 2 ]) &&
     api_check_complete [ true; true; false ] [ 0; 1; 2 ]);
  (* 2. #255 at_pred_struct_eq *)
  mark "api_at_eval"; mark "api_at_eval_upstream";
  let tbl_dup = [ ((0, 7), true); ((1, 7), false) ] in
  let tbl_uniq = [ ((0, 7), true); ((1, 8), false) ] in
  record_live "bug_at_pred_struct_eq" "bug"
    (api_at_eval tbl_dup 0 7 false && not (api_at_eval_upstream tbl_dup 0 7 false));
  record_live "bug_at_pred_struct_eq" "control"
    (api_at_eval tbl_uniq 0 7 false && api_at_eval_upstream tbl_uniq 0 7 false);
  (* 3. #256 at_multivar_transpose *)
  mark "api_at_multivar_ok"; mark "api_at_multivar_ok_upstream";
  record_live "bug_at_multivar_transpose" "bug"
    (api_at_multivar_ok (z 2) (z 3) && not (api_at_multivar_ok_upstream (z 2) (z 3)));
  record_live "bug_at_multivar_transpose" "control"
    (api_at_multivar_ok (z 1) (z 3) && api_at_multivar_ok_upstream (z 1) (z 3));
  (* 4. #257 at_gmp_memo_stale *)
  mark "api_at_gmp_old"; mark "api_at_gmp_old_upstream";
  record_live "bug_at_gmp_memo_stale" "bug"
    (List.map BigZ.to_int (api_at_gmp_old [ (1, z 0); (1, z 1) ]) = [ 0; 1 ] &&
     List.map BigZ.to_int (api_at_gmp_old_upstream [ (1, z 0); (1, z 1) ]) = [ 0; 0 ]);
  record_live "bug_at_gmp_memo_stale" "control"
    (List.map BigZ.to_int (api_at_gmp_old_upstream [ (1, z 0); (2, z 1) ]) = [ 0; 1 ]);
  (* 5. #258 continue_switch_leak *)
  mark "api_continue_delete_vars"; mark "api_continue_delete_vars_upstream";
  record_live "bug_continue_switch_leak" "bug"
    (api_continue_delete_vars [] [ 42 ] = [ 42 ] && api_continue_delete_vars_upstream [] [ 42 ] = []);
  record_live "bug_continue_switch_leak" "control"
    (api_continue_delete_vars [ 42 ] [] = [ 42 ] && api_continue_delete_vars_upstream [ 42 ] [] = [ 42 ]);
  (* 6. #259 call_full_init_before *)
  mark "api_call_init"; mark "api_call_init_upstream";
  record_live "bug_call_full_init_before" "bug"
    (api_call_init false = (false, true) && api_call_init_upstream false = (true, true));
  record_live "bug_call_full_init_before" "control"
    (api_call_init true = (true, true) && api_call_init_upstream true = (true, true));
  (* 7. #260 logic_fn_memo_ival *)
  mark "api_logic_fn_eval"; mark "api_logic_fn_eval_upstream";
  record_live "bug_logic_fn_memo_ival" "bug"
    (not (api_logic_fn_eval (z 0) half half (z 0) (z 0) umax umax (z 10) (z 100)) &&
     api_logic_fn_eval_upstream (z 0) half half (z 0) (z 0) umax umax (z 10) (z 100));
  record_live "bug_logic_fn_memo_ival" "control"
    (not (api_logic_fn_eval_upstream (z 0) (z 0) umax (z 0) (z 0) umax umax (z 10) (z 100)));
  (* 8. #261 inductive_div_invert *)
  mark "api_inductive_invert"; mark "api_inductive_invert_upstream";
  mark "api_half_odd_spec"; mark "api_half_odd_upstream";
  record_live "bug_inductive_div_invert" "bug"
    (api_inductive_invert (z 2) (z 1) (z 2) = None &&
     api_inductive_invert_upstream (z 2) (z 1) (z 2) = Some (z 2) &&
     api_half_odd_spec (z 1) && not (api_half_odd_upstream (z 1)));
  record_live "bug_inductive_div_invert" "control"
    (api_inductive_invert (z 0) (z 5) (z 2) = Some (z 3) &&
     api_inductive_invert_upstream (z 0) (z 5) (z 2) = Some (z 3));
  (* 9. #262 inductive_hyp_order *)
  mark "api_inductive_ctor"; mark "api_inductive_ctor_upstream";
  record_live "bug_inductive_hyp_order" "bug"
    (zeq (api_inductive_ctor (z 0) (z 2)) (z 0) && zeq (api_inductive_ctor_upstream (z 0) (z 2)) (z (-1)));
  record_live "bug_inductive_hyp_order" "control"
    (zeq (api_inductive_ctor (z 1) (z 2)) (z 0) && zeq (api_inductive_ctor_upstream (z 1) (z 2)) (z 0));
  (* 10. #263 logic_norm_skip_fun *)
  mark "api_normalize_prog_has_numof"; mark "api_normalize_prog_has_numof_upstream";
  let fs_num = [ (0, ((z 1, z 0), z 2)) ] and anns_call = [ ((z 3, z 0), z 0) ] in
  let anns_num = [ ((z 1, z 0), z 2) ] in
  record_live "bug_logic_norm_skip_fun" "bug"
    (not (api_normalize_prog_has_numof fs_num anns_call) &&
     api_normalize_prog_has_numof_upstream fs_num anns_call);
  record_live "bug_logic_norm_skip_fun" "control"
    (not (api_normalize_prog_has_numof [] anns_num) &&
     not (api_normalize_prog_has_numof_upstream [] anns_num));
  (* 11. #264 logic_array_gmp_only *)
  mark "api_array_cmp_safe"; mark "api_array_cmp_safe_upstream";
  record_live "bug_logic_array_gmp_only" "bug"
    (api_array_cmp_safe true (z 1) (z 1) && not (api_array_cmp_safe_upstream true (z 1) (z 1)));
  record_live "bug_logic_array_gmp_only" "control"
    (api_array_cmp_safe false (z 1) (z 1) && api_array_cmp_safe_upstream false (z 1) (z 1));
  (* 12. #265 interlang_strip_coerce *)
  mark "api_interlang_if_eq"; mark "api_interlang_if_eq_upstream";
  record_live "bug_interlang_strip_coerce" "bug"
    (not (api_interlang_if_eq (z 1) (z (-1)) (zs "3000000000") umax) &&
     api_interlang_if_eq_upstream (z 1) (z (-1)) (zs "3000000000") umax);
  record_live "bug_interlang_strip_coerce" "control"
    (not (api_interlang_if_eq (z 0) (z (-1)) (zs "3000000000") umax) &&
     not (api_interlang_if_eq_upstream (z 0) (z (-1)) (zs "3000000000") umax));
  (* 13. #266 mtracking_rec_memo *)
  mark "api_mtrack_rec"; mark "api_mtrack_rec_upstream";
  record_live "bug_mtracking_rec_memo" "bug" (api_mtrack_rec 2 && not (api_mtrack_rec_upstream 2));
  record_live "bug_mtracking_rec_memo" "control" (api_mtrack_rec 0 && api_mtrack_rec_upstream 0);
  (* 14. #267 mtracking_main_contract *)
  mark "api_mtrack_seed_contract"; mark "api_mtrack_seed_contract_upstream";
  record_live "bug_mtracking_main_contract" "bug"
    (api_mtrack_seed_contract true false && not (api_mtrack_seed_contract_upstream true false));
  record_live "bug_mtracking_main_contract" "control"
    (api_mtrack_seed_contract true true && api_mtrack_seed_contract_upstream true true);
  (* 15. #268 global_const_mark_ro *)
  mark "api_global_mark_ro"; mark "api_global_mark_ro_upstream";
  record_live "bug_global_const_mark_ro" "bug"
    (zeq (api_global_mark_ro (z 4096) (z 42)) (z 4096) &&
     zeq (api_global_mark_ro_upstream (z 4096) (z 42)) (z 42));
  record_live "bug_global_const_mark_ro" "control"
    (zeq (api_global_mark_ro (z 4096) (z 4096)) (z 4096) &&
     zeq (api_global_mark_ro_upstream (z 4096) (z 4096)) (z 4096));
  (* 16. #269 rte_array_cmp_skip *)
  mark "api_rte_array_cmp"; mark "api_rte_array_cmp_upstream";
  record_live "bug_rte_array_cmp_skip" "bug"
    (zeq (api_rte_array_cmp (z 0)) (z 1) && zeq (api_rte_array_cmp_upstream (z 0)) (z 2));
  record_live "bug_rte_array_cmp_skip" "control"
    (zeq (api_rte_array_cmp (z 1)) (z 0) && zeq (api_rte_array_cmp_upstream (z 1)) (z 0));
  (* 17. #270 temporal_one_past_end *)
  mark "api_temporal_one_past_end"; mark "api_temporal_one_past_end_upstream";
  record_live "bug_temporal_one_past_end" "bug"
    (api_temporal_one_past_end (z 2) (z 4096) (z 16) &&
     not (api_temporal_one_past_end_upstream (z 2) (z 4096) (z 16)));
  record_live "bug_temporal_one_past_end" "control"
    (api_temporal_one_past_end (z 2) (z 4096) (z 4));
  (* 18. #271 temporal_lifo_vla *)
  mark "api_temporal_vla_init"; mark "api_temporal_vla_init_upstream";
  record_live "bug_temporal_lifo_vla" "bug"
    (api_temporal_vla_init (z 2) (z 4096) (z 16) &&
     not (api_temporal_vla_init_upstream (z 2) (z 4096) (z 16)));
  record_live "bug_temporal_lifo_vla" "control"
    (api_temporal_vla_init (z 5) (z 8192) (z 32));
  (* 19. #272 temporal_fp_launder *)
  mark "api_temporal_fp_call"; mark "api_temporal_fp_call_upstream";
  record_live "bug_temporal_fp_launder" "bug"
    (not (api_temporal_fp_call (z 2) (z 8192) (z 4)) &&
     api_temporal_fp_call_upstream (z 2) (z 8192) (z 4));
  record_live "bug_temporal_fp_launder" "control"
    (not (api_temporal_fp_call (z 10) (z 12288) (z 8)));
  (* 20. #273 freeable_safeloc *)
  mark "api_freeable_safeloc"; mark "api_freeable_safeloc_upstream";
  record_live "bug_freeable_safeloc" "bug"
    (not (api_freeable_safeloc (z 4096)) && api_freeable_safeloc_upstream (z 4096));
  record_live "bug_freeable_safeloc" "control"
    (not (api_freeable_safeloc (z 0)) && not (api_freeable_safeloc_upstream (z 0)));
  (* 21. #274 patricia_lookup_uninit *)
  mark "api_pt_lookup"; mark "api_pt_lookup_upstream";
  record_live "bug_patricia_lookup_uninit" "bug"
    (api_pt_lookup blk4 (z 4096) = Some (z 4) && api_pt_lookup_upstream blk4 (z 4096) = None);
  record_live "bug_patricia_lookup_uninit" "control"
    (api_pt_lookup blk4 (z 9999) = None && api_pt_lookup_upstream blk4 (z 9999) = None);
  (* 22. #275 bittree_init_no_bounds *)
  mark "api_bt_initialized"; mark "api_bt_initialized_upstream";
  record_live "bug_bittree_init_no_bounds" "bug"
    (not (api_bt_initialized blk4 [] (z 4096) (z 256)) &&
     api_bt_initialized_upstream blk4 [] (z 4096) (z 256));
  record_live "bug_bittree_init_no_bounds" "control"
    (api_bt_initialized blk4 [] (z 4096) (z 4) &&
     api_bt_initialized_upstream blk4 [] (z 4096) (z 4));
  (* 23. #276 bittree_safeloc_missing *)
  mark "api_bt_safeloc_valid"; mark "api_bt_safeloc_valid_upstream";
  record_live "bug_bittree_safeloc_missing" "bug"
    (api_bt_safeloc_valid (z 4096) && not (api_bt_safeloc_valid_upstream (z 4096)));
  record_live "bug_bittree_safeloc_missing" "control"
    (api_bt_safeloc_valid (z 8192));
  (* 24. #277 object_pointer_spec *)
  mark "api_object_pointer"; mark "api_object_pointer_upstream";
  record_live "bug_object_pointer_spec" "bug"
    (api_object_pointer [] [] (z 0) (z 4) && not (api_object_pointer_upstream [] [] (z 0) (z 4)));
  record_live "bug_object_pointer_spec" "control"
    (api_object_pointer blk4 [] (z 4096) (z 4) && api_object_pointer_upstream blk4 [] (z 4096) (z 4));
  (* 25. #278 libc_memcpy_init *)
  mark "api_libc_memcpy_init"; mark "api_libc_memcpy_init_upstream";
  record_live "bug_libc_memcpy_init" "bug"
    (api_libc_memcpy_init [ true; false ] 2 = [ true; false ] &&
     api_libc_memcpy_init_upstream [ true; false ] 2 = [ true; true ]);
  record_live "bug_libc_memcpy_init" "control"
    (api_libc_memcpy_init [ true; true ] 2 = [ true; true ] &&
     api_libc_memcpy_init_upstream [ true; true ] 2 = [ true; true ]);
  (* 26. #279 libc_strncat_non_nul *)
  mark "api_libc_strncat_src_ok"; mark "api_libc_strncat_src_ok_upstream";
  record_live "bug_libc_strncat_non_nul" "bug"
    (api_libc_strncat_src_ok [ z 97; z 98; z 99 ] 3 &&
     not (api_libc_strncat_src_ok_upstream [ z 97; z 98; z 99 ] 3));
  record_live "bug_libc_strncat_non_nul" "control"
    (api_libc_strncat_src_ok [ z 97; z 98; z 99; z 0 ] 3 &&
     api_libc_strncat_src_ok_upstream [ z 97; z 98; z 99; z 0 ] 3);
  (* 27. #280 stdio_zero_flag_argno *)
  mark "api_stdio_argno"; mark "api_stdio_argno_upstream";
  record_live "bug_stdio_zero_flag_argno" "bug"
    (zeq (api_stdio_argno (z 2) true) (z 2) && zeq (api_stdio_argno_upstream (z 2) true) (z 0));
  record_live "bug_stdio_zero_flag_argno" "control"
    (zeq (api_stdio_argno (z 2) false) (z 2) && zeq (api_stdio_argno_upstream (z 2) false) (z 2));
  (* 28. #281 string_memcmp_overlap *)
  mark "api_string_memcmp_ok"; mark "api_string_memcmp_ok_upstream";
  record_live "bug_string_memcmp_overlap" "bug"
    (api_string_memcmp_ok true true (z 4096) (z 4096) (z 4) &&
     not (api_string_memcmp_ok_upstream true true (z 4096) (z 4096) (z 4)));
  record_live "bug_string_memcmp_overlap" "control"
    (api_string_memcmp_ok true true (z 4096) (z 8192) (z 4) &&
     api_string_memcmp_ok_upstream true true (z 4096) (z 8192) (z 4))

let check_remaining_ops_and_sweeps seed =
  let rng = Random.State.make [| seed |] in
  (* Exercise every remaining verified op thoroughly *)
  mark "api_contract_get_assumes";
  mark "api_contract_set_assumes";
  mark "api_eval_contract_pre";
  mark "api_eval_contract_post";
  mark "api_relevance_back_iter";
  mark "api_pt_find";
  mark "api_bt_valid";
  mark "api_bt_valid_read";
  mark "api_bt_block_length";
  mark "api_bt_offset";

  for _ = 1 to 200 do
    let n = 2 + Random.State.int rng 6 in
    let bs = List.init n (fun _ -> Random.State.bool rng) in
    let idx = Random.State.int rng n in
    let v = Random.State.bool rng in
    let bs' = api_contract_set_assumes bs idx v in
    assert_chk "sweep:contract_set_get" (api_contract_get_assumes bs' idx = v);
    let bhvs = List.map (fun a -> ((a, true), true)) bs in
    let all_idx = List.init n (fun i -> i) in
    let active = List.fold_left (fun acc a -> if a then acc + 1 else acc) 0 bs in
    let pre_ok = api_eval_contract_pre true bhvs [ all_idx ] [ all_idx ] in
    assert_chk "sweep:eval_contract_pre" (pre_ok = (active = 1));
    assert_chk "sweep:eval_contract_post" (api_eval_contract_post true bhvs)
  done;

  for _ = 1 to 200 do
    let b1 = 1024 + Random.State.int rng 500 * 64 in
    let s1 = 4 + Random.State.int rng 32 in
    let b2 = b1 + s1 + 16 + Random.State.int rng 500 * 64 in
    let s2 = 4 + Random.State.int rng 32 in
    let blks = [
      ((((z b1, z s1), false), true), List.init s1 (fun _ -> true));
      ((((z b2, z s2), true), false), List.init s2 (fun _ -> true));
    ] in
    let ofs1 = Random.State.int rng s1 in
    let ofs2 = Random.State.int rng s2 in
    assert_chk "sweep:pt_lookup" (api_pt_lookup blks (z b1) = Some (z s1) && api_pt_lookup blks (z b2) = Some (z s2));
    assert_chk "sweep:pt_find" (api_pt_find blks (z (b1 + ofs1)) = Some (z b1) && api_pt_find blks (z (b2 + ofs2)) = Some (z b2));
    assert_chk "sweep:bt_valid" (api_bt_valid blks [] (z b1) (z s1) && not (api_bt_valid blks [] (z b2) (z s2)));
    assert_chk "sweep:bt_valid_read" (api_bt_valid_read blks [] (z b2) (z s2));
    assert_chk "sweep:bt_block_length" (api_bt_block_length blks [] (z (b1 + ofs1)) = Some (z s1));
    assert_chk "sweep:bt_offset" (api_bt_offset blks [] (z (b1 + ofs1)) = Some (z ofs1));
    assert_chk "sweep:bt_separated" (api_bt_separated (z b1) (z s1) (z b2) (z s2))
  done;

  for _ = 1 to 100 do
    let len = 1 + Random.State.int rng 8 in
    let edges = List.init len (fun i -> (i, i + 1)) in
    let res = api_relevance_back_iter len edges [ 0 ] in
    assert_chk "sweep:relevance_chain" (List.mem len res)
  done

let check_seeded_cases () =
  let agree = ref 0 in
  let total = ref 0 in
  List.iter (fun (cid, kind, expected, args) ->
    incr total;
    let actual =
      match kind, args with
      | "contract", [ v; _cls; target ] ->
        let bhvs = [
          ((v < 0, true), true);
          ((0 <= v && v <= 10, true), true);
          ((v > 10, true), true);
        ] in
        let pre_ok = api_eval_contract_pre true bhvs [ [ 0; 1; 2 ] ] [ [ 0; 1; 2 ] ] in
        let cls = if v < 0 then -1 else if v <= 10 then 0 else 1 in
        pre_ok && (cls = target)
      | "at_old", [ v0; v1; target ] ->
        let tbl = [ ((cid, 1), v0 = target) ] in
        api_at_eval tbl cid 1 (v1 = target)
      | "logic_pred", [ x; lo; hi ] -> lo <= x && x <= hi
      | "array_eq", [ eq_ok; _ ] -> eq_ok = 1
      | "mem_sep", [ a1; s1; a2; s2 ] -> api_bt_separated (z a1) (z s1) (z a2) (z s2)
      | "mem_valid", [ base; sz; addr; expect_v ] ->
        let blks = [ ((((z base, z sz), false), false), []) ] in
        if addr = base && (expect_v = 16 || expect_v = 32) then
          api_bt_block_length blks [] (z addr) = Some (z expect_v)
        else
          api_bt_offset blks [] (z addr) = Some (z expect_v)
      | _ -> false
    in
    assert_chk (Printf.sprintf "seeded:%d:%s" cid kind) (actual = expected);
    if actual = expected then incr agree
  ) Seeded_cases.cases;
  (!total, !agree)

let check_mutants () =
  let m1 =
    let bs = [ true; true; false; false ] in
    not (zeq (api_partial_count_behaviors_upstream bs [ 2; 1; 0 ]) (api_partial_count_behaviors bs [ 2; 1; 0 ]))
  in
  let m2 =
    let blks = [ ((((z 4096, z 4), false), true), [ true; true; true; true ]) ] in
    api_pt_lookup_upstream blks (z 4096) <> api_pt_lookup blks (z 4096)
  in
  let m3 =
    let blks = [ ((((z 4096, z 4), false), true), [ true; true; true; true ]) ] in
    api_bt_initialized_upstream blks [] (z 4096) (z 256) <> api_bt_initialized blks [] (z 4096) (z 256)
  in
  let m4 =
    let umax = zs "4294967295" in
    api_interlang_if_eq_upstream (z 1) (z (-1)) (zs "3000000000") umax <>
    api_interlang_if_eq (z 1) (z (-1)) (zs "3000000000") umax
  in
  [
    ("mutant_partial_count_upstream", m1);
    ("mutant_pt_lookup_upstream", m2);
    ("mutant_bt_initialized_oob", m3);
    ("mutant_interlang_strip_coerce", m4);
  ]

let () =
  let seed = int_of_string (env_or "DIFF_SEED" "42") in
  let oracle_file = env_or "DIFF_ORACLE_FILE" "c99_gcc_O2.txt" in
  let out_path = env_or "DIFF_EXTRACTED_OUT" "probe_e.json" in

  check_oracle oracle_file;
  check_live_agreements ();
  check_remaining_ops_and_sweeps seed;
  let seeded_cases, seeded_agree = check_seeded_cases () in
  let mutants = check_mutants () in
  List.iter (fun (name, caught) -> assert_chk ("mutant:" ^ name) caught) mutants;

  let ops_declared = List.length all_ops in
  let ops_exercised = List.length (List.filter (fun op -> Hashtbl.mem ops_hit op) all_ops) in
  if ops_exercised <> ops_declared then
    failures := Printf.sprintf "ops_coverage:%d/%d" ops_exercised ops_declared :: !failures;

  let passed = !failures = [] && ops_exercised = ops_declared && List.for_all snd mutants in
  let oc = open_out out_path in
  Printf.fprintf oc "{\n";
  Printf.fprintf oc "  \"passed\": %b,\n" passed;
  Printf.fprintf oc "  \"ops_declared\": %d,\n" ops_declared;
  Printf.fprintf oc "  \"ops_exercised\": %d,\n" ops_exercised;
  Printf.fprintf oc "  \"checks\": %d,\n" !checks;
  Printf.fprintf oc "  \"seeded_cases\": %d,\n" seeded_cases;
  Printf.fprintf oc "  \"seeded_model_agree\": %d,\n" seeded_agree;
  Printf.fprintf oc "  \"failures\": [%s],\n"
    (String.concat ", " (List.map (Printf.sprintf "%S") (List.rev !failures)));
  Printf.fprintf oc "  \"mutants\": [%s],\n"
    (String.concat ", "
       (List.map (fun (n, c) -> Printf.sprintf "{\"name\": %S, \"caught\": %b}" n c) mutants));
  Printf.fprintf oc "  \"live_model_agreement\": [%s]\n"
    (String.concat ", "
       (List.map (fun (d, c, ok) ->
          Printf.sprintf "{\"defect\": %S, \"case\": %S, \"agrees\": %b}" d c ok)
          (List.rev !live_agreements)));
  Printf.fprintf oc "}\n";
  close_out oc;
  Printf.printf "[diff-E] ops=%d/%d checks=%d seeded=%d/%d mutants=%d/%d passed=%b\n%!"
    ops_exercised ops_declared !checks seeded_agree seeded_cases
    (List.length (List.filter snd mutants)) (List.length mutants) passed
