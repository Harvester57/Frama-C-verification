(** * EvaGapApi: Unified pure OCaml-extractable API for [EvaGap_core] (Stage 50).

    Exports pure value-delegated [api_*] entry points across all four areas:
    - Area 1a ([EvaGapPointerMem]): pointer/garbled-mix memory, alignment,
      final empty struct, absolute-address conversion, [Int_set], [BitwiseOperator].
    - Area 1b ([EvaGapOffsmValue]): bitwise [Offsm_value] lattice & transfer ops,
      [Cvalue x Offsm_value] mutual reduction, [narrow_any_truth].
    - Area 2a ([EvaGapMthreadExt]): message queues, IRQ masking, pthread mutex/
      trylock/join, multi-chunk interferences, fixpoint state lattice.
    - Area 2b ([EvaGapEngineDomains]): spec cells, call status, recursion guard,
      async signal merge, [Inout_domain], [Simple_memory], [Domain_mode],
      [Hcexprs], [builtins_split], [builtins_watchpoint], [locals_scoping].
    - Area 3 ([EvaGapPartitionWto]): auto loop unroll, split-return, slevel stack,
      budgeted partitioning, path-partitioning heuristic, basic pre-analysis,
      Bourdoncle WTO utilities, widening hints.
    - Area 4a ([EvaGapGlueReplacements]): all 24 Section 3B structural OCaml glue
      replacements ([#49], [#55], [#68]-[#75], [#77]-[#79], [#83], [#87]-[#88],
      [#90], [#94]-[#96], [#100]-[#101], [#103], [#124]).
    - Area 4b ([EvaGapAdapterInvariants]): [verified_symbolic_locs] extraction &
      escape-path base removal, [verified_equality] prefix-free key encoding.
    - Area 4c ([EvaGapFloatField]): [Numerors] [NaN]/inf/[Rational.of_string]
      guards and [Field_interval] extended-rational interval arithmetic.
    - Upstream buggy reference models ([*_upstream]) for Part E mutant-kill tests
      covering all 10 newly confirmed live defects (EG-1..EG-10 / #430--#439).

    Every [Definition api_*] delegates directly to an underlying non-[api_*]
    definition so extraction produces a 1-to-1 interface in [eva_gap_core_rocq.mli]
    with zero duplicate or renamed symbols. *)

From Stdlib Require Import ZArith QArith Bool List.
From CvalueVerified Require CvalTypes.
From EvaGapVerified Require Import
  EvaGapPointerMem EvaGapOffsmValue EvaGapMthreadExt EvaGapEngineDomains
  EvaGapPartitionWto EvaGapGlueReplacements
  EvaGapAdapterInvariants EvaGapFloatField.

Open Scope Z_scope.

(** ========================================================================= *)
(** Area 1a: Pointer/Garbled-Mix Memory, Int_set, BitwiseOperator             *)
(** ========================================================================= *)

Definition api_base_alignof_abs (start_bits : Z) : Z :=
  fixed_base_alignof_abs start_bits.

Definition api_convert_abs_targets (abs : list abs_range) (addr : Z)
  : list (CvalTypes.base_id * Z) :=
  fixed_convert_abs_targets abs addr.

Definition api_int_set_complement_under (mn mx : Z) (s : CvalTypes.int_set)
  : option (Z * Z) :=
  fixed_int_set_complement_under mn mx s.

Definition api_int_set_scale (f : Z) (s : CvalTypes.int_set) : CvalTypes.int_set :=
  fixed_int_set_scale f s.

Definition api_pmem_cell_join (sc : Z) (c1 c2 : pmem_cell) : pmem_cell :=
  pmem_cell_join sc c1 c2.

Definition api_pmem_cell_narrow (c1 c2 : pmem_cell) : pmem_cell :=
  pmem_cell_narrow c1 c2.

Definition api_pmem_cell_is_included (c1 c2 : pmem_cell) : bool :=
  pmem_cell_is_included c1 c2.

Definition api_pmem_read (sc : Z) (b : CvalTypes.base_id) (ofs : Z)
  (st : pmem_state) : pmem_cell :=
  pmem_read sc b ofs st.

Definition api_pmem_write (b : CvalTypes.base_id) (lo hi : Z)
  (c : pmem_cell) (st : pmem_state) : pmem_state :=
  pmem_write b lo hi c st.

Definition api_gm_join (g1 g2 : garbled_mix) : garbled_mix :=
  gm_join g1 g2.

Definition api_gm_narrow (g1 g2 : garbled_mix) : garbled_mix :=
  gm_narrow g1 g2.

Definition api_gm_is_included (g1 g2 : garbled_mix) : bool :=
  gm_is_included g1 g2.

Definition api_ptr_is_aligned (align : Z) (cv : CvalTypes.cval) : bool :=
  ptr_is_aligned align cv.

Definition api_ival_assume_aligned (sc align : Z) (iv : CvalTypes.ival)
  : CvalTypes.ival :=
  ival_assume_aligned sc align iv.

Definition api_bits_convert_absolute (sc : Z) (abs : list abs_range)
  (cv : CvalTypes.cval) : CvalTypes.cval :=
  bits_convert_absolute_addresses sc abs cv.

Definition api_bits_remove_absolute (sc : Z) (abs : list abs_range)
  (cv : CvalTypes.cval) : CvalTypes.cval :=
  bits_remove_absolute_addresses sc abs cv.

Definition api_final_empty_struct (t : ctype_shape) : bool :=
  final_empty_struct_exact t.

Definition api_valid_offset (ends_empty : bool) (val : base_validity_ext)
  (a : access_kind) (ofs : Z) : bool :=
  valid_offset_bool ends_empty val a ofs.

Definition api_int_set_periodic (sc from period count : Z) : CvalTypes.int_set :=
  int_set_inject_periodic sc from period count.

Definition api_int_set_fuse (s : CvalTypes.int_set) : list (Z * Z) :=
  int_set_fuse_intervals s.

Definition api_bm_forward (op : bit_op) (m1 m2 : bit_mask) : bit_mask :=
  bm_forward op m1 m2.

Definition api_bm_to_rem_modu (bm : bit_mask) : Z * Z :=
  bm_to_rem_modu bm.

(** ========================================================================= *)
(** Area 1b: Offsm_value and Cvalue x Offsm_value Product Reduction           *)
(** ========================================================================= *)

Definition api_ov_join (o1 o2 : offsm_val) : offsm_val := ov_join o1 o2.
Definition api_ov_narrow (o1 o2 : offsm_val) : option offsm_val := ov_narrow o1 o2.
Definition api_ov_is_included (o1 o2 : offsm_val) : bool := ov_is_included o1 o2.
Definition api_ov_inject_int (sz z : Z) : offsm_val := ov_inject_int sz z.

Definition api_ov_forward_unop (op : CvalTypes.unop) (o : offsm_val) : offsm_val :=
  ov_forward_unop op o.

Definition api_ov_forward_binop (op : CvalTypes.binop) (o1 o2 : offsm_val)
  : offsm_val :=
  ov_forward_binop op o1 o2.

Definition api_ov_shift (dir_left signed : bool) (n : Z) (o : offsm_val)
  : offsm_val :=
  ov_shift dir_left signed n o.

Definition api_ov_forward_cast (old_sz new_sz : Z) (signed : bool) (o : offsm_val)
  : offsm_val :=
  ov_forward_cast old_sz new_sz signed o.

Definition api_ov_backward_binop (op : CvalTypes.binop) (o1 o2 res : offsm_val)
  : option (offsm_val * offsm_val) :=
  ov_backward_binop op o1 o2 res.

Definition api_co_mutual_reduce (sz : Z) (p : cval_offsm_prod)
  : option cval_offsm_prod :=
  co_mutual_reduce sz p.

(** ========================================================================= *)
(** Area 2a: Extended Concurrency & Mthread Fixpoint                          *)
(** ========================================================================= *)

Definition api_amq_send (sc : Z) (v : pmem_cell) (aq : abs_mqueue) : abs_mqueue :=
  amq_send sc v aq.

Definition api_amq_recv (aq : abs_mqueue) : pmem_cell * abs_mqueue :=
  amq_recv aq.

Definition api_irq_lock (st : irq_state) : irq_state := irq_lock st.
Definition api_irq_unlock (st : irq_state) : irq_state := irq_unlock st.
Definition api_irq_can_preempt (st : irq_state) (hprio : Z) : bool :=
  irq_can_preempt st hprio.

Definition api_pthread_mutex_lock (tid : thread_id) (m : mutex_state)
  : Z * mutex_state :=
  pthread_mutex_lock_op tid m.

Definition api_pthread_mutex_unlock (tid : thread_id) (m : mutex_state)
  : Z * mutex_state :=
  pthread_mutex_unlock_op tid m.

Definition api_pthread_mutex_trylock (concurrent : bool) (m : mutex_state)
  : list Z :=
  fixed_pthread_mutex_trylock concurrent m.

Definition api_pthread_join_ret (ret_val : CvalTypes.cval) : CvalTypes.cval :=
  fixed_pthread_join_ret ret_val.

Definition api_apply_interferences_multi (sc : Z) (reader : thread_id)
  (rl : list mutex_id) (b : CvalTypes.base_id) (ofs : Z)
  (chunks : list interf_chunk) (loc : pmem_cell) : pmem_cell :=
  apply_interferences_multi sc reader rl b ofs chunks loc.

Definition api_mt_fp_join (s1 s2 : mt_fp_state) : mt_fp_state := mt_fp_join s1 s2.
Definition api_mt_fp_leb (s1 s2 : mt_fp_state) : bool := mt_fp_leb s1 s2.

(** ========================================================================= *)
(** Area 2b: Unmodeled Engine, Domain, and Builtin Subsystems                 *)
(** ========================================================================= *)

Definition api_apply_spec_cell (sc : Z) (b : CvalTypes.base_id)
  (assigns : spec_assigns) (post cur : pmem_cell) : pmem_cell :=
  apply_spec_cell sc b assigns post cur.

Definition api_merge_call_status (s1 s2 : call_status) : call_status :=
  merge_call_status s1 s2.

Definition api_recursion_decide (depth max_unroll : Z) : rec_action :=
  recursion_decide depth max_unroll.

Definition api_recursion_check_spec (has_assigns : bool) (prev : rec_req_status)
  : rec_req_status :=
  fixed_recursion_check_spec has_assigns prev.

Definition api_signal_async_merge (sc : Z) (norm hdl : pmem_cell) : pmem_cell :=
  signal_async_merge sc norm hdl.

Definition api_inout_join (a b : inout_state) : inout_state := inout_join a b.
Definition api_inout_seq (a b : inout_state) : inout_state := inout_seq a b.

Definition api_inout_assign (exact is_vol : bool) (loc : Z) (st : inout_state)
  : inout_state :=
  fixed_inout_assign exact is_vol loc st.

Definition api_inout_overwrite (out_locs in_locs : CvalTypes.int_set)
  (st : inout_state) : inout_state :=
  fixed_inout_overwrite out_locs in_locs st.

Definition api_sm_find (b : CvalTypes.base_id) (m : sm_map) : pmem_cell :=
  sm_find b m.

Definition api_sm_join (sc : Z) (m1 m2 : sm_map) : sm_map := sm_join sc m1 m2.
Definition api_sm_narrow (m1 m2 : sm_map) : sm_map := sm_narrow m1 m2.
Definition api_sm_is_included (m1 m2 : sm_map) : bool := sm_is_included m1 m2.

Definition api_sm_remove (tgt : sm_remove_target) (m : sm_map) : sm_remove_res :=
  fixed_sm_remove tgt m.

Definition api_domain_mode_pretty (m : domain_mode) : pretty_res :=
  fixed_domain_mode_pretty m.

Definition api_hce_of_exp (e : sexp) : hce_key := hce_of_exp e.

Definition api_sexp_replace (kind : hce_kill_kind) (late : Z) (heir e : sexp)
  : option sexp :=
  sexp_replace kind late heir e.

Definition api_split_ival_states (max_card : Z) (iv : CvalTypes.ival)
  : list CvalTypes.ival :=
  split_ival_states max_card iv.

Definition api_watch_triggers (w : watch_spec) (cur : CvalTypes.cval) : bool :=
  watch_triggers w cur.

Definition api_cell_make_escaping (escaping : CvalTypes.int_set) (c : pmem_cell)
  : pmem_cell :=
  cell_make_escaping escaping c.

(** ========================================================================= *)
(** Area 3: Partitioning, Basic Pre-Analysis, WTO, and Widening Hints         *)
(** ========================================================================= *)

Definition api_auto_unroll_bound
  (init_lo init_hi d_lo d_hi exit_bound : Z)
  (exit_ge : bool) (max_unroll : Z) : option Z :=
  auto_unroll_bound init_lo init_hi d_lo d_hi exit_bound exit_ge max_unroll.

Definition api_assign_unroll_bucket (k n : nat) : unroll_bucket :=
  assign_unroll_bucket k n.

Definition api_split_return_classify (mode : split_return_mode) (v : Z)
  : split_bucket :=
  split_return_classify mode v.

Definition api_split_return_abstract (mode : split_return_mode) (i : z_itv)
  : list z_itv :=
  split_return_abstract mode i.

Definition api_slevel_step (st : list Z) (d : slevel_dir)
  : option (list Z * Z * bool) :=
  slevel_step st d.

Definition api_partition_insert_budgeted (cap : nat) (ps : list z_itv) (a : z_itv)
  : list z_itv :=
  partition_insert_budgeted cap ps a.

Definition api_pph_apply_decision (keep_separate : bool) (a1 a2 : z_itv)
  : list z_itv :=
  pph_apply_decision keep_separate a1 a2.

Definition api_pt_lookup (k : basic_loc) (m : pt_map) : list basic_loc :=
  pt_lookup k m.

Definition api_pt_join (m1 m2 : pt_map) : pt_map := pt_join m1 m2.
Definition api_pt_included (m_sub m_sup : pt_map) : bool := pt_included m_sub m_sup.
Definition api_pt_widen_is_fixpoint (m1 m2 : pt_map) : bool :=
  pt_widen_is_fixpoint m1 m2.

Definition api_pt_do_assignment
  (alloc_stmt : option Z) (weak_update : bool)
  (target_locs : list basic_loc) (ml : basic_loc) (pt : pt_map) : pt_map :=
  pt_do_assignment alloc_stmt weak_update target_locs ml pt.

Definition api_recursive_locs_fuel (fuel : nat) (pt : pt_map) (locs : list basic_loc)
  : list basic_loc :=
  recursive_locs_fuel fuel pt locs.

Definition api_basic_edge_accesses
  (written : list basic_loc) (partial : bool) (read : list basic_loc)
  : list basic_access :=
  basic_edge_accesses written partial read.

Definition api_eva_wto_priority (k : eva_vertex_kind) : Z := eva_wto_priority k.
Definition api_wto_flatten (w : wto) : list Z := wto_flatten w.
Definition api_wto_heads (w : wto) : list Z := wto_heads w.
Definition api_wto_index_of (w : wto) (target : Z) : option (list Z) :=
  wto_index_of w target.

Definition api_wh_join (h1 h2 : widen_hints) : widen_hints := wh_join h1 h2.
Definition api_find_upper_hint (hints : widen_hints) (new_hi : Z) : option Z :=
  find_upper_hint hints new_hi.
Definition api_widen_upper_with_hints (hints : widen_hints) (old_hi new_hi : Z)
  : option Z :=
  widen_upper_with_hints hints old_hi new_hi.

(** ========================================================================= *)
(** Area 4a: All 24 Section 3B Structural OCaml Glue Replacements             *)
(** ========================================================================= *)

Definition api_glue_fix_49 (in_bounds oob_tail : option Z) : option Z :=
  glue_fix_49 in_bounds oob_tail.

Definition api_glue_fix_55 (src_bases fresh_init : list Z) : list Z :=
  glue_fix_55 src_bases fresh_init.

Definition api_glue_fix_68 (has_incoming : bool) (part_size idx_size : Z) : Z * Z :=
  glue_fix_68 has_incoming part_size idx_size.

Definition api_glue_fix_69 (is_skip has_loop_annot is_wto_head : bool) : bool :=
  glue_fix_69 is_skip has_loop_annot is_wto_head.

Definition api_glue_fix_69_v2
  (is_return_point has_stmt is_skip_annot is_wto_head : bool)
  : bool * vertex_rationing_mode :=
  glue_fix_69_v2 is_return_point has_stmt is_skip_annot is_wto_head.

Definition api_glue_fix_70 (visited : list (Z * Z)) (key : Z * Z)
  : bool * list (Z * Z) :=
  glue_fix_70 visited key.

Definition api_glue_fix_71 (hints : list (option Z)) : list Z :=
  glue_fix_71 hints.

Definition api_glue_fix_72 (out_l out_r : list (Z * Z)) : bool :=
  glue_fix_72 out_l out_r.

Definition api_glue_fix_73 (l_top r_top body_incl : bool) : bool :=
  glue_fix_73 l_top r_top body_incl.

Definition api_glue_fix_74 (has_eps body_incl : bool) : bool :=
  glue_fix_74_incl has_eps body_incl.

Definition api_glue_fix_74_join (open_e unroll_e bridge : list (Z * Z))
  : list (Z * Z) :=
  glue_fix_74_join open_e unroll_e bridge.

Definition api_glue_fix_75 (orig1 orig2 next_id : Z) : Z * list (Z * Z) :=
  glue_fix_75 orig1 orig2 next_id.

Definition api_glue_fix_77 (caller_formals : list Z) (fresh_base : Z)
  : list (Z * Z) :=
  glue_fix_77 caller_formals fresh_base.

Definition api_glue_fix_78 (start_node copied_start : Z) (existing : list (Z * Z))
  : list (Z * Z) :=
  glue_fix_78 start_node copied_start existing.

Definition api_glue_fix_79 (is_top : bool) (op_kind depth : Z) : bool * Z :=
  glue_fix_79 is_top op_kind depth.

Definition api_glue_fix_83 (positive is_exists : bool) : bool :=
  glue_fix_83 positive is_exists.

Definition api_glue_fix_87 (target_is_bool same_signed same_width : bool) : bool :=
  glue_fix_87 target_is_bool same_signed same_width.

Definition api_glue_fix_87_v2 (allow_ptr : bool) (src dst : logic_scalar_kind) : bool :=
  glue_fix_87_v2 allow_ptr src dst.

Definition api_glue_fix_87_norm_bool (v : Z) : Z :=
  glue_fix_87_norm_bool v.

Definition api_glue_fix_87_norm_bool_v2 (inp : bool_cast_input) : list Z :=
  glue_fix_87_norm_bool_v2 inp.

Definition api_glue_fix_88 (is_block_length fallback_is_ctype : bool) : bool :=
  glue_fix_88 is_block_length fallback_is_ctype.

Definition api_glue_fix_90 (src_is_int dst_is_real : bool) : bool :=
  glue_fix_90 src_is_int dst_is_real.

Definition api_glue_fix_94 (has_filter_pred base_under_nonempty : bool) : bool * bool :=
  glue_fix_94 has_filter_pred base_under_nonempty.

Definition api_glue_fix_95 (is_weak : bool) (target_count old_bits new_bits : Z) : Z :=
  glue_fix_95 is_weak target_count old_bits new_bits.

Definition api_glue_fix_96 (unlock_error imprecise_target : bool) (cur_state : Z) : Z :=
  glue_fix_96 unlock_error imprecise_target cur_state.

Definition api_glue_fix_100 (is_null is_fun is_ro is_local : bool) : bool :=
  glue_fix_100 is_null is_fun is_ro is_local.

Definition api_glue_fix_101 (active_domains : list Z) (is_sync : bool) : list Z :=
  glue_fix_101 active_domains is_sync.

Definition api_glue_fix_103 (candidate_tids existing : list Z) : list Z :=
  glue_fix_103 candidate_tids existing.

Definition api_glue_fix_124 (is_use_spec assumes_verified holds : bool) : Z :=
  glue_fix_124 is_use_spec assumes_verified holds.

Definition api_glue_fix_124_v2 (k : postcond_kf_kind) (assumes_verified holds : bool) : Z :=
  glue_fix_124_v2 k assumes_verified holds.

(** ========================================================================= *)
(** Area 4b: Track 1 Adapter Invariants (symbolic_locs & equality)            *)
(** ========================================================================= *)

Definition api_sl_extract_with_alarms (st : sl_state) (key : Z)
  : option (Z * Z) * bool :=
  sl_extract_with_alarms st key.

Definition api_sl_remove_bases (dead : list Z) (st : sl_state) : sl_state :=
  sl_remove_bases dead st.

Definition api_sl_free_dispatch (free_opt : option (list Z)) (st : sl_state)
  : sl_state :=
  sl_free_dispatch free_opt st.

Definition api_sl_leave_scope (scope_vars : list Z) (st : sl_state) : sl_state :=
  sl_leave_scope scope_vars st.

Definition api_encode_eqk_expr (e : eqk_expr) : list Z := encode_eqk_expr e.
Definition api_encode_eqk_lval (lv : eqk_lval) : list Z := encode_eqk_lval lv.
Definition api_encode_eqk_offset (off : eqk_offset) : list Z := encode_eqk_offset off.
Definition api_eqk_expr_key_eqb (e1 e2 : eqk_expr) : bool := eqk_expr_key_eqb e1 e2.

(** ========================================================================= *)
(** Area 4c: Numerors Rational.of_string Guards & Field Interval Arithmetic   *)
(** ========================================================================= *)

Definition api_numerors_classify_str_bytes (bs : list Z) : Z :=
  numerors_classify_str_bytes bs.

Definition api_num_literal_to_q (lit : num_literal) : option Q :=
  num_literal_to_q lit.

Definition api_numerors_rational_of_string_guard (lit : num_literal)
  : option (Q * Q) :=
  numerors_rational_of_string_guard lit.

Definition api_numerors_eval_constant (inp : numerors_const_input) : numerors_const_res :=
  numerors_eval_constant inp.

Definition api_rational_of_string (lit : rat_str_lit) : option Q :=
  fixed_rational_of_string lit.

Definition api_fi_between (l u : ext_q) : field_itv := fi_between l u.
Definition api_fi_is_included (l r : field_itv) : bool := fi_is_included l r.
Definition api_fi_join (l r : field_itv) : field_itv := fi_join l r.
Definition api_fi_narrow (l r : field_itv) : option field_itv := fi_narrow l r.
Definition api_fi_neg (b : field_itv) : field_itv := fi_neg b.
Definition api_fi_add (l r : field_itv) : field_itv := fi_add l r.
Definition api_fi_sub (l r : field_itv) : field_itv := fi_sub l r.
Definition api_fi_mul (l r : field_itv) : field_itv := fi_mul l r.
Definition api_fi_div (l r : field_itv) : field_itv := fi_div l r.
Definition api_fi_sqrt (b : field_itv) : field_itv := fi_sqrt b.
Definition api_fi_backward_lt (l r : field_itv) : option field_itv :=
  fi_backward_lt l r.
Definition api_fi_backward_gt (l r : field_itv) : option field_itv :=
  fi_backward_gt l r.

(** ========================================================================= *)
(** Upstream Buggy Reference Models (for Part E mutant-kill verification)     *)
(** ========================================================================= *)

Definition api_base_alignof_abs_upstream (start_bits : Z) : Z :=
  buggy_base_alignof_abs start_bits.

Definition api_final_empty_struct_upstream (t : ctype_shape) : bool :=
  buggy_final_empty_struct t.

Definition api_convert_abs_targets_upstream (abs : list abs_range) (addr : Z)
  : list (CvalTypes.base_id * Z) :=
  buggy_convert_abs_targets abs addr.

Definition api_int_set_complement_under_upstream (mn mx : Z) (s : CvalTypes.int_set)
  : option (Z * Z) :=
  buggy_int_set_complement_under mn mx s.

Definition api_int_set_scale_upstream (f : Z) (s : CvalTypes.int_set)
  : CvalTypes.int_set :=
  buggy_int_set_scale f s.

Definition api_pthread_mutex_trylock_upstream (m : mutex_state) : list Z :=
  buggy_pthread_mutex_trylock m.

Definition api_pthread_join_ret_upstream (ret_val non_det_int : CvalTypes.cval)
  : CvalTypes.cval :=
  buggy_pthread_join_ret ret_val non_det_int.

Definition api_recursion_check_spec_upstream (has_assigns : bool) (prev : rec_req_status)
  : rec_req_status :=
  buggy_recursion_check_spec has_assigns prev.

Definition api_inout_assign_upstream (exact is_vol : bool) (loc : Z) (st : inout_state)
  : inout_state :=
  buggy_inout_assign exact is_vol loc st.

Definition api_inout_overwrite_upstream (out_locs in_locs : CvalTypes.int_set)
  (st : inout_state) : inout_state :=
  buggy_inout_overwrite out_locs in_locs st.

Definition api_sm_remove_upstream (tgt : sm_remove_target) (m : sm_map)
  : sm_remove_res :=
  buggy_sm_remove tgt m.

Definition api_domain_mode_pretty_upstream (m : domain_mode) : pretty_res :=
  buggy_domain_mode_pretty m.

Definition api_rational_of_string_upstream (lit : rat_str_lit) : option Q :=
  buggy_rational_of_string lit.
