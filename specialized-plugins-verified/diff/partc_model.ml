(* Part C extracted Rocq model runner for SpecializedPlugins_core (Stage 46).
 * Runs Specialized_plugins_core_rocq verified & _upstream APIs across all 36
 * seeded programs in Partc_corpus.corpus, emitting one JSON line per program.
 *)

module BigZ = Z
open Specialized_plugins_core_rocq

let z = BigZ.of_int
let z_mem_l x zs = List.exists (fun y -> BigZ.equal x y) zs
let empty_op = { os_over_in = []; os_under_out = []; os_over_out = []; os_nonterm_in = [] }

let () =
  List.iter (fun (name, family, a, b, _c, g_in, n_iters, expected, user_edges, has_dead, has_vol) ->
    (* 1. Aorai automaton step: initial state 0 -> accepting state 1 on CALL(leaf) *)
    let auto = {
      aa_states = [ z 0; z 1; z 9 ];
      aa_reject = z 9;
      aa_cur_state_loc = z 100;
      aa_history_locs = [ z 101 ];
      aa_bhv_reads = [];
      aa_trans = [ { tr_src = z 0; tr_dst = z 1; tr_guard = ACCall (z 2, None); tr_actions = [] } ];
    } in
    let sr = api_aorai_sync_step auto false [ z 0; z 1 ] (z 0) (EvCall (z 2, [])) (fun _ -> z 0) in
    let aorai_ok = BigZ.equal sr.sr_state (z 1) && z_mem_l (z 101) sr.sr_assigns in

    (* 2. Instantiate alignment & memmove check for int[4] *)
    let arr4 = CTArray (z 4, Some (z 4)) in
    let inst_ok =
      api_inst_memset_aligned arr4 (z 16) &&
      api_inst_memset_byte_val CTInt (z 0) = Some (z 0) &&
      api_inst_can_specialize { sc_op = OpMemset; sc_has_body = false; sc_key_arg = ArgValueOf arr4 }
    in

    (* 3. Inout: loc 1=a, 2=b, 3=c(dead), 10=g_in, 11=g_out, 12=v_reg *)
    let vol_z = if has_vol then [ z 12 ] else [] in
    let body_st =
      ISeq (IRead ([ z 1; z 2; z 10 ] @ vol_z),
            IAssign ([ z 11 ], [ z 1; z 2; z 10 ], true))
    in
    let io_st = api_inout_eval vol_z [] body_st empty_op in
    let inout_ok =
      z_mem_l (z 1) io_st.os_over_in &&
      z_mem_l (z 2) io_st.os_over_in &&
      z_mem_l (z 10) io_st.os_over_in &&
      not (z_mem_l (z 3) io_st.os_over_in) &&
      z_mem_l (z 11) io_st.os_over_out &&
      z_mem_l (z 11) io_st.os_under_out
    in

    (* 4. Callgraph: build synthetic callgraph with user_edges and optional dead node *)
    let rec mk_edges k =
      if k <= 0 then [] else (z k, z (k + 1)) :: mk_edges (k - 1)
    in
    let rec mk_nodes k =
      if k <= 0 then [] else z k :: mk_nodes (k - 1)
    in
    let base_nodes = mk_nodes (user_edges + 1) in
    let all_nodes = if has_dead then z 99 :: base_nodes else base_nodes in
    let cg = { dg_nodes = all_nodes; dg_edges = mk_edges user_edges } in
    let cg_pruned = api_cg_prune_uncalled cg (z 1) in
    let cg_nb = api_cg_nb_calls cg in
    let cg_nb_up = api_cg_nb_calls_upstream cg in
    let cg_ok =
      cg_nb = user_edges &&
      cg_nb_up = user_edges / 2 &&
      (not has_dead || not (z_mem_l (z 99) cg_pruned.dg_nodes))
    in

    (* 5. Loop analysis: while (i < n_iters) i++ *)
    let ls = {
      ls_width = W32; ls_signed = true; ls_cast = None;
      ls_init = z 0; ls_inc = z 1; ls_offset = z 0; ls_bound = z n_iters;
      ls_rel = RLt; ls_do_while = false; ls_counter_clean = true;
    } in
    let loop_bound =
      match api_loop_bound_compute ls with
      | Some n -> BigZ.to_int n
      | None -> -1
    in
    let loop_ok =
      loop_bound = n_iters &&
      api_loop_no_wrap_check W32 true None (z 0) (z 1) (z n_iters)
    in

    (* 6. Nonterm: terminating CFG produces 0 warnings *)
    let cfg = {
      nt_nodes = [
        { ntn_id = z 0; ntn_kind = NTOther; ntn_eva_before = true; ntn_eva_after_empty = false; ntn_has_ub_alarm = false; ntn_syntactic_dead = false };
        { ntn_id = z 1; ntn_kind = NTRet;   ntn_eva_before = true; ntn_eva_after_empty = false; ntn_has_ub_alarm = false; ntn_syntactic_dead = false };
      ];
      nt_edges = [ (z 0, z 1) ];
      nt_entry = z 0;
      nt_ret = z 1;
    } in
    let nonterm_ok = (api_nonterm_analyze cfg true = []) in

    (* 7. Constant propagation: folds pure expr, preserves volatile expr *)
    let cp_e =
      if has_vol then CPEBinop (CPBAdd, CPEVar (z 12, true), CPEConst (CPInt (z (a + b))))
      else CPEBinop (CPBAdd, CPEConst (CPInt (z a)), CPEConst (CPInt (z g_in)))
    in
    let folded = api_cp_fold_verified cp_e false (Some (CPInt (z (a + g_in)))) in
    let cp_ok =
      if has_vol then folded = cp_e
      else folded = CPEConst (CPInt (z (a + g_in)))
    in

    Printf.printf
      "{\"name\":%S,\"family\":%S,\"expected\":%d,\"loop_bound\":%d,\"cg_nb_calls\":%d,\"cg_nb_calls_upstream\":%d,\"aorai_ok\":%b,\"inst_ok\":%b,\"inout_ok\":%b,\"cg_ok\":%b,\"loop_ok\":%b,\"nonterm_ok\":%b,\"cp_ok\":%b}\n"
      name family expected loop_bound cg_nb cg_nb_up
      aorai_ok inst_ok inout_ok cg_ok loop_ok nonterm_ok cp_ok
  ) Partc_corpus.corpus
