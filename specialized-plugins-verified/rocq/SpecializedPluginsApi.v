From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import
  SpBase SpAorai SpAoraiProof SpInstantiate SpAcslImporter
  SpInoutCallgraph SpLoopAnalysis SpNontermMisc.
Import ListNotations.
Open Scope Z_scope.

(** * SpecializedPluginsApi: Extractable Verified & Upstream API for Stage 46.

    Exports non-dependent, monomorphic OCaml-extractable operations covering
    all 10 specialized plugins (Aorai, Instantiate, ACSL-Importer, Inout,
    Callgraph, Loop Analysis, Nonterm, Volatile, Security Slicing, and
    Constant Propagation) along with faithful [_upstream] mirrors for all
    36 defects (SP-01 .. SP-36) and [api_*_spec] soundness theorems. *)

(** ** Verified Aorai API *)

Definition api_b3_and : bool3 -> bool3 -> bool3 := b3_and.
Definition api_b3_or : bool3 -> bool3 -> bool3 := b3_or.
Definition api_b3_not : bool3 -> bool3 := b3_not.
Definition api_aorai_swap_rel : rel_atom -> rel_atom := aorai_swap_rel.
Definition api_aorai_contradict_rel : rel_atom -> rel_atom -> bool := aorai_contradict_rel.
Definition api_aorai_simplify_clauses : aorai_dnf -> aorai_dnf := aorai_simplify_clauses.
Definition api_aorai_positive_call_ret : aorai_clause -> option aorai_clause := aorai_positive_call_ret.
Definition api_aorai_simplify_cond : aorai_cond -> aorai_cond := aorai_simplify_cond.
Definition api_aorai_eval_rel_init : init_env -> fun_id -> aorai_cond -> bool3 := aorai_eval_rel_init.
Definition api_aorai_included_range : aorai_range -> aorai_range -> bool := aorai_included_range.
Definition api_aorai_merge_range : aorai_range -> aorai_range -> aorai_range := aorai_merge_range.
Definition api_aorai_join_range : aorai_range -> aorai_range -> aorai_range := aorai_join_range.
Definition api_aorai_compose_range : aorai_range -> aorai_range -> aorai_range := aorai_compose_range.
Definition api_aorai_exit_loops : list state_rel -> state_rel -> state_rel := aorai_exit_loops.
Definition api_aorai_post_guard : aorai_cond -> list aorai_action -> post_guard_spec := aorai_post_guard.
Definition api_aorai_loop_inv_label : state_label -> state_label := aorai_loop_inv_label.
Definition api_aorai_mk_loop_inv_eq : state_label -> loc -> loc -> Z -> loop_inv_eq := mk_loop_inv_eq.
Definition api_aorai_default_trans : state_id -> state_id -> list aorai_cond -> list aorai_action -> aorai_trans := aorai_default_trans.
Definition api_aorai_parse_sub_left : aorai_term -> list aorai_term -> aorai_term := aorai_parse_sub_left.
Definition api_aorai_sync_step : aorai_automaton -> bool -> list state_id -> state_id -> aorai_event -> store -> sync_result := aorai_sync_step.

(** ** Verified Instantiate API *)

Definition api_inst_memmove_post : bmem -> bmem -> Z -> Z -> Z -> Z -> bool := inst_memmove_post.
Definition api_inst_memset_aligned : sp_ctype -> Z -> bool := inst_memset_aligned.
Definition api_inst_memset_assigns_bytes : sp_ctype -> Z -> Z := inst_memset_assigns_bytes.
Definition api_inst_memset_byte_val : sp_ctype -> Z -> option Z := inst_memset_byte_val.
Definition api_inst_memcmp_iff : sp_ctype -> bool := inst_memcmp_iff_admissible.
Definition api_inst_calloc_count : sp_ctype -> Z -> Z -> option Z := inst_calloc_count.
Definition api_inst_never_allocable : Z -> Z -> bool := inst_never_allocable.
Definition api_inst_can_specialize : sp_callee -> bool := inst_can_specialize.

(** ** Verified ACSL-Importer API *)

Definition api_acsl_unroll_for : loop_stmt -> loop_stmt := acsl_unroll_for.
Definition api_acsl_resolve_var : bool -> list acsl_global -> acsl_fun_env -> acsl_label -> var_name -> option var_id := acsl_resolve_var.
Definition api_acsl_merge_funspec : acsl_funspec -> acsl_funspec -> acsl_result acsl_funspec := acsl_merge_funspec.
Definition api_acsl_resolve_includes : list (Z * list Z) -> Z -> acsl_result (list Z) := acsl_resolve_includes.
Definition api_acsl_resolve_markup : acsl_call_table -> acsl_markup -> acsl_result (list stmt_id) := acsl_resolve_markup.

(** ** Verified Inout & Callgraph API *)

Definition api_inout_nonterm_subcall : op_state -> zone -> op_state := inout_nonterm_subcall.
Definition api_inout_compound_init : zone -> zone -> bool -> zone -> list init_field -> op_state -> op_state := inout_compound_init.
Definition api_inout_add_read : zone -> op_state -> op_state := inout_add_read.
Definition api_inout_add_out : zone -> zone -> bool -> zone -> zone -> op_state -> op_state := inout_add_out.
Definition api_inout_derefs : list (fun_id * zone) -> deref_stmt -> zone := inout_derefs.
Definition api_inout_asm : zone -> zone -> asm_instr -> op_state -> op_state := inout_asm.
Definition api_inout_asm_raw_inputs : asm_instr -> zone := inout_asm_raw_inputs.
Definition api_inout_eval : zone -> zone -> inout_stmt -> op_state -> op_state := inout_eval.
Definition api_cg_subgraph : dgraph -> zone -> dgraph := cg_subgraph.
Definition api_cg_service_roots : dgraph -> zone -> zone := cg_service_roots.
Definition api_cg_is_uncalled_leaf : dgraph -> Z -> Z -> bool := cg_is_uncalled_leaf.
Definition api_cg_prune_uncalled : dgraph -> fun_id -> dgraph := cg_prune_uncalled.
Definition api_cg_nb_calls : dgraph -> nat := cg_nb_calls.

(** ** Verified Loop Analysis API *)

Definition api_loop_not_cond : rel_op -> rel_op := loop_not_cond.
Definition api_loop_store_transfer : var_info -> loop_instr -> abs_counter -> abs_counter := loop_store_transfer.
Definition api_loop_no_wrap_check : c_int_width -> bool -> option (c_int_width * bool) -> Z -> Z -> Z -> bool := loop_no_wrap_check.
Definition api_loop_bound_compute : loop_spec -> option Z := loop_bound_compute.
Definition api_region_compile_preds : dgraph -> zone -> (Z -> Z -> bool) -> Z -> zone := region_compile_preds.
Definition api_region_compile_fuel : (Z -> zone) -> nat -> Z -> option zone := region_compile_fuel.

(** ** Verified Nonterm, Volatile, Security Slicing & Constant Propagation API *)

Definition api_nonterm_analyze : nt_cfg -> bool -> list nt_warning := nonterm_analyze.
Definition api_nonterm_call_status : bool -> bool -> bool -> bool -> bool -> bool -> nt_call_outcome := nonterm_call_status.
Definition api_vol_match_lpath : bool -> vpath -> vqual_type -> vol_binding -> bool := vol_match_lpath.
Definition api_vol_rewrite_instr : list vol_binding -> vol_instr -> vol_rewrite_res := vol_rewrite_instr.
Definition api_sec_slice_bwd : ipdg -> zone -> zone := sec_slice_bwd.
Definition api_sec_slice_fwd : ipdg -> zone -> zone := sec_slice_fwd.
Definition api_sec_handle_top : ipdg -> bool -> zone -> sec_top_res := sec_handle_top.
Definition api_cp_fold_expr : cp_expr -> option cp_val -> cp_expr := cp_fold_expr.
Definition api_cp_format_float : Z -> bool -> option cp_float_lit := cp_format_float.
Definition api_cp_parse_float : cp_float_lit -> option cp_val := cp_parse_float.
Definition api_cp_guard_fold : bool -> cp_val -> cp_guard_res := cp_guard_fold.
Definition api_cp_fold_verified : cp_expr -> bool -> option cp_val -> cp_expr := cp_fold_verified.

(** ** Faithful Upstream Frama-C 35.0~~dev Mirrors (SP-01 .. SP-36) *)

Definition api_aorai_swap_rel_upstream : rel_atom -> rel_atom := aorai_swap_rel_upstream.
Definition api_aorai_contradict_rel_upstream : rel_atom -> rel_atom -> bool := aorai_contradict_rel_upstream.
Definition api_aorai_simplify_clauses_upstream : aorai_dnf -> aorai_dnf := aorai_simplify_clauses_upstream.
Definition api_aorai_positive_call_ret_upstream : aorai_clause -> option aorai_clause := aorai_positive_call_ret_upstream.
Definition api_aorai_eval_rel_init_upstream : init_env -> fun_id -> aorai_cond -> bool3 := aorai_eval_rel_init_upstream.
Definition api_aorai_included_range_upstream : aorai_range -> aorai_range -> bool := aorai_included_range_upstream.
Definition api_aorai_join_range_upstream : aorai_range -> aorai_range -> aorai_range := aorai_join_range_upstream.
Definition api_aorai_exit_loops_upstream : list state_rel -> state_rel -> state_rel := aorai_exit_loops_upstream.
Definition api_aorai_post_guard_upstream : aorai_cond -> list aorai_action -> post_guard_spec := aorai_post_guard_upstream.
Definition api_aorai_loop_inv_label_upstream : state_label -> state_label := aorai_loop_inv_label_upstream.
Definition api_aorai_mk_loop_inv_eq_upstream : state_label -> loc -> loc -> Z -> loop_inv_eq := mk_loop_inv_eq_upstream.
Definition api_aorai_default_trans_upstream : state_id -> state_id -> list aorai_cond -> list aorai_action -> aorai_trans := aorai_default_trans_upstream.
Definition api_aorai_parse_sub_right_upstream : aorai_term -> list aorai_term -> aorai_term := aorai_parse_sub_right_upstream.
Definition api_aorai_sync_step_upstream : aorai_automaton -> bool -> list state_id -> state_id -> aorai_event -> store -> sync_result := aorai_sync_step_upstream.

Definition api_inst_memmove_post_upstream : bmem -> Z -> Z -> Z -> Z -> bool := inst_memmove_post_upstream.
Definition api_inst_memset_aligned_upstream : sp_ctype -> Z -> bool := inst_memset_aligned_upstream.
Definition api_inst_memset_byte_val_upstream : sp_ctype -> Z -> option Z := inst_memset_byte_val_upstream.
Definition api_inst_memcmp_iff_upstream : sp_ctype -> bool := inst_memcmp_iff_upstream.
Definition api_inst_calloc_count_upstream : sp_ctype -> Z -> Z -> option Z := inst_calloc_count_upstream.
Definition api_inst_never_allocable_upstream : Z -> Z -> bool := inst_never_allocable_upstream.
Definition api_inst_can_specialize_upstream : sp_callee -> bool := inst_can_specialize_upstream.

Definition api_acsl_unroll_for_upstream : loop_stmt -> loop_stmt := acsl_unroll_for_upstream.
Definition api_acsl_resolve_var_upstream : bool -> list acsl_global -> acsl_fun_env -> acsl_label -> var_name -> option var_id := acsl_resolve_var_upstream.
Definition api_acsl_merge_funspec_upstream : acsl_funspec -> acsl_funspec -> acsl_upstream_outcome acsl_funspec := acsl_merge_funspec_upstream.
Definition api_acsl_resolve_includes_upstream : nat -> list (Z * list Z) -> Z -> acsl_upstream_outcome (list Z) := acsl_resolve_includes_upstream.
Definition api_acsl_resolve_markup_upstream : acsl_call_table -> acsl_markup -> acsl_result (list stmt_id) := acsl_resolve_markup_upstream.

Definition api_inout_nonterm_subcall_upstream : op_state -> zone -> op_state := inout_nonterm_subcall_upstream.
Definition api_inout_compound_init_upstream : zone -> zone -> bool -> zone -> list init_field -> op_state -> op_state := inout_compound_init_upstream.
Definition api_inout_add_out_upstream : bool -> zone -> zone -> op_state -> op_state := inout_add_out_upstream.
Definition api_inout_derefs_upstream : deref_stmt -> zone := inout_derefs_upstream.
Definition api_inout_asm_upstream : op_state -> asm_instr -> op_state := inout_asm_upstream.
Definition api_inout_asm_raw_inputs_upstream : asm_instr -> zone := inout_asm_raw_inputs_upstream.

Definition api_cg_subgraph_upstream : dgraph -> zone -> option dgraph := cg_subgraph_upstream.
Definition api_cg_service_roots_upstream : dgraph -> zone -> option zone := cg_service_roots_upstream.
Definition api_cg_is_uncalled_leaf_upstream : (Z -> bool) -> dgraph -> Z -> Z -> bool := cg_is_uncalled_leaf_upstream.
Definition api_cg_prune_uncalled_upstream : dgraph -> fun_id -> dgraph := cg_prune_uncalled_upstream.
Definition api_cg_nb_calls_upstream : dgraph -> nat := cg_nb_calls_upstream.

Definition api_loop_not_cond_upstream : rel_op -> rel_op := loop_not_cond_upstream.
Definition api_loop_store_transfer_upstream : var_info -> loop_instr -> abs_counter -> abs_counter := loop_store_transfer_upstream.
Definition api_loop_no_wrap_check_upstream : c_int_width -> bool -> option (c_int_width * bool) -> Z -> Z -> Z -> bool := loop_no_wrap_check_upstream.
Definition api_loop_bound_compute_upstream : loop_spec -> bool -> option Z := loop_bound_compute_upstream.
Definition api_region_compile_preds_upstream : dgraph -> zone -> (Z -> Z -> bool) -> Z -> zone := region_compile_preds_upstream.
Definition api_region_step_upstream : dgraph -> zone -> (Z -> Z -> bool) -> Z -> zone := region_step_upstream.

Definition api_nonterm_analyze_upstream : nt_cfg -> bool -> list nt_warning := nonterm_analyze_upstream.
Definition api_nonterm_call_status_upstream : bool -> bool -> bool -> bool -> bool -> bool -> nt_call_outcome := nonterm_call_status_upstream.
Definition api_vol_match_lpath_upstream : vpath -> vol_binding -> bool := vol_match_lpath_upstream.
Definition api_vol_rewrite_instr_upstream : list vol_binding -> vol_instr -> vol_rewrite_res := vol_rewrite_instr_upstream.
Definition api_sec_slice_upstream : bool -> ipdg -> zone -> zone := sec_slice_upstream.
Definition api_sec_handle_top_upstream : ipdg -> bool -> zone -> sec_top_res := sec_handle_top_upstream.
Definition api_cp_fold_expr_upstream : cp_expr -> option cp_val -> cp_expr := cp_fold_expr_upstream.
Definition api_cp_format_float_upstream : Z -> bool -> option cp_float_lit := cp_format_float_upstream.
Definition api_cp_guard_fold_upstream : bool -> bool -> cp_val -> cp_guard_res := cp_guard_fold_upstream.

(** ** Top-Level API Specification Theorems *)

Theorem api_aorai_b3_spec :
  forall b1 b2 v1 v2,
    (b3_refines b1 v1 -> b3_refines b2 v2 -> b3_refines (b1 && b2) (api_b3_and v1 v2)) /\
    (b3_refines b1 v1 -> b3_refines b2 v2 -> b3_refines (b1 || b2) (api_b3_or v1 v2)) /\
    (b3_refines b1 v1 -> b3_refines (negb b1) (api_b3_not v1)).
Proof.
  intros b1 b2 v1 v2.
  repeat split; [apply b3_and_sound | apply b3_or_sound | apply b3_not_sound].
Qed.

Theorem api_aorai_guard_spec :
  forall ev s a1 a2 cl d c,
    eval_rel_atom s (api_aorai_swap_rel a1) = eval_rel_atom s a1 /\
    (api_aorai_contradict_rel a1 a2 = true ->
     eval_rel_atom s a1 && eval_rel_atom s a2 = false) /\
    (match api_aorai_positive_call_ret cl with
     | None => eval_aorai_clause ev s cl = false
     | Some cl' => eval_aorai_clause ev s cl' = eval_aorai_clause ev s cl
     end) /\
    eval_aorai_dnf ev s (api_aorai_simplify_clauses d) = eval_aorai_dnf ev s d /\
    eval_aorai_cond ev s (api_aorai_simplify_cond c) = eval_aorai_cond ev s c.
Proof.
  intros ev s a1 a2 cl d c. repeat split.
  - apply aorai_swap_rel_equiv.
  - apply aorai_contradict_rel_sound.
  - apply aorai_positive_call_ret_sound.
  - apply aorai_simplify_clauses_sound.
  - apply aorai_simplify_cond_equiv.
Qed.

Theorem api_aorai_init_range_loop_spec :
  forall env main_kf bs s c r1 r2 v exited_loops cur s_entry s_inner s_cur,
    (valid_init_store env s ->
     b3_refines (eval_aorai_cond (EvCall main_kf bs) s c)
                (api_aorai_eval_rel_init env main_kf c)) /\
    (api_aorai_included_range r1 r2 = true ->
     in_aorai_range r1 v -> in_aorai_range r2 v) /\
    ((in_aorai_range r1 v \/ in_aorai_range r2 v) ->
     in_aorai_range (api_aorai_merge_range r1 r2) v) /\
    ((in_aorai_range r1 v \/ in_aorai_range r2 v) ->
     in_aorai_range (api_aorai_join_range r1 r2) v) /\
    (loop_chain_reach exited_loops s_entry s_inner ->
     In (s_inner, s_cur) cur ->
     In (s_entry, s_cur) (api_aorai_exit_loops exited_loops cur)).
Proof.
  intros env main_kf bs s c r1 r2 v exited_loops cur s_entry s_inner s_cur.
  repeat split.
  - apply aorai_init_eval_sound.
  - apply aorai_included_range_sound.
  - apply aorai_merge_range_sound.
  - apply aorai_join_range_sound.
  - apply aorai_exit_loops_sound.
Qed.

Theorem api_aorai_instrumentation_spec :
  forall A spec_off reach st ev s acts guard s_pre s_loop_entry s_here lhs rhs off src dst gs head ts,
    (eval_aorai_cond ev s_pre guard = true ->
     eval_post_guard ev s_pre (exec_aorai_actions s_pre acts)
                     (api_aorai_post_guard guard acts) = true) /\
    (s_here lhs = s_loop_entry rhs + off ->
     eval_loop_inv_eq s_pre s_loop_entry s_here
                      (api_aorai_mk_loop_inv_eq SpAorai.LblLoopEntry lhs rhs off) = true) /\
    tr_actions (api_aorai_default_trans src dst gs acts) = acts /\
    eval_aorai_term s (api_aorai_parse_sub_left head ts) =
      eval_aorai_term s head - fold_right (fun t r => eval_aorai_term s t + r) 0 ts /\
    (z_mem st (effective_reach A spec_off reach) = true ->
     let res := api_aorai_sync_step A spec_off reach st ev s in
     let '(st_ref, _) := aorai_auto_step A st ev s in
     sr_state res = st_ref /\
     (forall x, z_mem x (sr_assigns res) = false -> sr_store res x = s x)).
Proof.
  intros A spec_off reach st ev s acts guard s_pre s_loop_entry s_here lhs rhs off src dst gs head ts.
  repeat match goal with |- _ /\ _ => split end.
  - apply aorai_post_guard_sound.
  - apply aorai_loop_inv_label_sound.
  - reflexivity.
  - apply aorai_parse_sub_left_eval.
  - intro Hreach.
    pose proof (aorai_instrumentation_sound A spec_off reach st ev s Hreach) as Hs.
    destruct (aorai_auto_step A st ev s) as [st_ref s_ref].
    destruct Hs as [H1 [_ [_ [H4 _]]]]. split; assumption.
Qed.

Theorem api_instantiate_mem_spec :
  forall m_pre m1 m2 dst src elem_sz len t val byte_val v count,
    (0 < elem_sz -> 0 <= len -> len mod elem_sz = 0 ->
     api_inst_memmove_post m_pre (bmem_copy m_pre dst src len)
                           dst src elem_sz (len / elem_sz) = true) /\
    (api_inst_memset_aligned t len = true ->
     api_inst_memset_assigns_bytes t len = len /\
     (forall i, 0 <= i < len -> bmem_set m_pre dst val len (dst + i) = val mod 256)) /\
    (api_inst_memset_byte_val t byte_val = Some v ->
     ct_val_in_domain t v = true) /\
    (api_inst_memcmp_iff t = true -> 0 <= count ->
     (bmem_cmp m1 m2 dst src (Z.to_nat (count * ct_sizeof t)) = 0 <->
      forall j, 0 <= j < count ->
        ct_val_eq t m1 m2 (dst + j * ct_sizeof t) (src + j * ct_sizeof t))).
Proof.
  intros m_pre m1 m2 dst src elem_sz len t val byte_val v count.
  destruct instantiate_memset_sound as [Hms1 Hms2].
  repeat match goal with |- _ /\ _ => split end.
  - intros Hsz Hlen Hmod.
    exact (proj1 (instantiate_memmove_sound m_pre dst src elem_sz len Hsz Hlen Hmod)).
  - intro Hal. destruct (Hms1 m_pre dst val t len Hal) as [Hcov [Hin _]].
    rewrite Hcov in Hin. split; assumption.
  - apply Hms2.
  - intros Hadm Hcnt. exact (instantiate_memcmp_sound t m1 m2 dst src count Hadm Hcnt).
Qed.

Theorem api_instantiate_alloc_guard_spec :
  forall t num size cnt max_sz (is_allocable : Z -> Prop) c,
    (api_inst_calloc_count t num size = Some cnt ->
     cnt * ct_sizeof t = num * size /\ ct_is_union t = false) /\
    (0 <= max_sz ->
     (forall i, api_inst_never_allocable max_sz i = true -> ~ is_allocable i) ->
     forall i, is_allocable i -> 0 <= i <= max_sz) /\
    (api_inst_can_specialize c = true ->
     sc_has_body c = false /\
     exists ty, sc_key_arg c = ArgValueOf ty /\ 0 < ct_sizeof ty /\ ct_has_fam ty = false).
Proof.
  intros t num size cnt max_sz is_allocable c.
  repeat match goal with |- _ /\ _ => split end.
  - intro Hc. destruct (instantiate_calloc_sound t num size cnt (fun _ => 0) 0 Hc)
      as [_ [Hu [_ [Heq _]]]]. split; assumption.
  - apply instantiate_alloc_never_allocable_sound.
  - intro Hc. split; [apply instantiate_no_user_hijack_sound; exact Hc |].
    destruct (instantiate_type_guard_total c Hc) as [ty [H1 [_ [H3 [H4 _]]]]].
    exists ty. repeat split; assumption.
Qed.

Theorem api_acsl_importer_spec :
  forall fuel st s in_funspec gs fn lbl name vid existing imported g f tbl mk,
    (stmt_inc_wf st = true ->
     eval_stmt fuel (api_acsl_unroll_for st) s = eval_stmt fuel st s) /\
    (api_acsl_resolve_var in_funspec gs fn lbl name = Some vid ->
     valid_var_binding in_funspec gs fn lbl name vid) /\
    ((exists merged, api_acsl_merge_funspec existing imported = AcslOk merged) \/
     (exists err, api_acsl_merge_funspec existing imported = AcslErr err)) /\
    ((exists rs, api_acsl_resolve_includes g f = AcslOk rs /\ In f rs) \/
     (exists c, api_acsl_resolve_includes g f = AcslErr (ErrIncludeCycle c) /\ inc_path g c c)) /\
    (forall targets, api_acsl_resolve_markup tbl mk = AcslOk targets -> targets <> []).
Proof.
  intros fuel st s in_funspec gs fn lbl name vid existing imported g f tbl mk.
  repeat match goal with |- _ /\ _ => split end.
  - apply acsl_importer_unroll_for_sound.
  - apply (proj1 acsl_importer_scope_sound).
  - destruct (acsl_importer_merge_total existing imported) as [[m [Hm _]] | [e He]];
      [left; exists m; exact Hm | right; exists e; exact He].
  - apply acsl_importer_include_terminates.
  - intros targets Ht. exact (proj1 (acsl_importer_no_silent_drop tbl mk targets Ht)).
Qed.

Theorem api_inout_spec :
  forall vol_z pad_z tr1 tr2 st sub_in fold_implicit full_zone inits is_exact lv_zone lv_deps env ds b a,
    (trace_vol_wf vol_z tr2 -> trace_terminates tr1 = true ->
     op_state_sound vol_z pad_z tr1 st ->
     z_subset (concrete_op_inputs vol_z pad_z tr2) sub_in = true ->
     z_subset (concrete_op_inputs vol_z pad_z (tr1 ++ tr2))
              (op_state_all_over_in (api_inout_nonterm_subcall st sub_in)) = true) /\
    (z_intersects st.(os_under_out) vol_z = false ->
     z_intersects st.(os_under_out) pad_z = false ->
     let res := api_inout_compound_init vol_z pad_z fold_implicit full_zone inits st in
     z_subset (fold_init_fields vol_z pad_z inits st).(os_over_in) res.(os_over_in) = true /\
     z_intersects res.(os_under_out) vol_z = false /\
     z_intersects res.(os_under_out) pad_z = false) /\
    (z_intersects st.(os_under_out) vol_z = false ->
     let st1 := api_inout_add_out vol_z pad_z is_exact lv_zone lv_deps st in
     z_intersects st1.(os_under_out) vol_z = false /\
     (forall v, z_mem v vol_z = true ->
       z_mem v (api_inout_add_read [v] st1).(os_over_in) = true)) /\
    (z_mem b (concrete_derefs env ds) = true <->
     z_mem b (api_inout_derefs env ds) = true) /\
    (trace_terminates tr1 = true ->
     op_state_sound vol_z pad_z tr1 st ->
     op_state_sound vol_z pad_z (tr1 ++ asm_trace vol_z a) (api_inout_asm vol_z pad_z a st)).
Proof.
  intros vol_z pad_z tr1 tr2 st sub_in fold_implicit full_zone inits is_exact lv_zone lv_deps env ds b a.
  repeat match goal with |- _ /\ _ => split end.
  - apply inout_nonterm_subcall_sound.
  - apply inout_compound_init_sound.
  - apply inout_volatile_sound.
  - apply inout_derefs_sound.
  - intros Ht Hs. exact (proj1 (inout_asm_sound vol_z pad_z tr1 a st Ht Hs)).
Qed.

Theorem api_callgraph_spec :
  forall g roots entry,
    (dgraph_wf g ->
     let sg := api_cg_subgraph g roots in
     dgraph_wf sg /\
     (forall r, z_mem r roots = true -> z_mem r (dg_nodes g) = true ->
        z_mem r (dg_nodes sg) = true)) /\
    (dgraph_wf g ->
     z_subset (api_cg_service_roots g roots) (dg_nodes g) = true) /\
    (dgraph_wf g ->
     let pg := api_cg_prune_uncalled g entry in
     dgraph_wf pg /\
     (forall v, z_mem v (dg_nodes pg) = true <-> SpInoutCallgraph.dg_path g entry v)) /\
    (NoDup (dg_edges g) -> api_cg_nb_calls g = length (dg_edges g)).
Proof.
  intros g roots entry.
  repeat match goal with |- _ /\ _ => split end.
  - intro Hwf. destruct (cg_subgraph_sound g roots Hwf) as [H1 [H2 _]]. split; assumption.
  - intro Hwf. exact (proj1 (cg_service_roots_total g roots Hwf)).
  - intro Hwf. destruct (cg_prune_uncalled_sound g entry Hwf) as [H1 [H2 _]]. split; assumption.
  - destruct (cg_nb_calls_exact g) as [_ [_ [_ H4]]]. exact H4.
Qed.

Theorem api_loop_analysis_spec :
  forall r v1 v2 vi ins base off off' s s' v0 w signed cast_ty init inc n j L N k g tset is_back_edge rank max_rank node fuel,
    eval_rel (api_loop_not_cond r) v1 v2 = negb (eval_rel r v1 v2) /\
    (api_loop_store_transfer vi ins (ACAffine base off) = ACAffine base off' ->
     s vi.(vi_id) = v0 + off ->
     instr_step vi ins s s' ->
     s' vi.(vi_id) = v0 + off') /\
    (api_loop_no_wrap_check w signed cast_ty init inc n = true ->
     0 <= j <= n ->
     wrap_int w signed (init + j * inc) = init + j * inc) /\
    (api_loop_bound_compute L = Some N ->
     loop_execs_at_least L k ->
     Z.of_nat k <= N) /\
    (region_dag_ranked g tset is_back_edge rank max_rank ->
     z_mem node tset = true ->
     (max_rank <= fuel)%nat ->
     exists vis,
       api_region_compile_fuel (api_region_compile_preds g tset is_back_edge) fuel node = Some vis /\
       z_mem node vis = true /\
       z_subset vis tset = true).
Proof.
  intros r v1 v2 vi ins base off off' s s' v0 w signed cast_ty init inc n j L N k g tset is_back_edge rank max_rank node fuel.
  destruct loop_store_and_wrap_sound as [Hst Hnw].
  repeat match goal with |- _ /\ _ => split end.
  - apply loop_not_cond_exact.
  - apply Hst.
  - intros Hc Hj. exact (proj1 (Hnw w signed cast_ty init inc n j Hc Hj)).
  - apply verified_loop_bound_sound.
  - apply verified_region_terminates.
Qed.

Theorem api_nonterm_spec :
  forall cfg dc s n w stf is_rec has_asgn is_ex aft ub,
    (dg_edges_wf (nt_graph cfg) ->
     In (NTWarnCycle s) (api_nonterm_analyze cfg dc) ->
     dg_path_plus (nt_graph cfg) s s /\ ~ SpNontermMisc.dg_path (nt_graph cfg) s (nt_ret cfg)) /\
    (In n (nt_nodes cfg) ->
     ntn_eva_before n = true ->
     (ntn_kind n = NTLoop \/ ntn_kind n = NTGoto) ->
     nt_is_closed_cycle cfg (ntn_id n) = true ->
     In (NTWarnCycle (ntn_id n)) (api_nonterm_analyze cfg dc)) /\
    (In w (api_nonterm_analyze cfg false) ->
     In w (api_nonterm_analyze cfg true)) /\
    (ub = true -> api_nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCUbAlarm) /\
    (ub = false -> is_ex = true ->
     api_nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCExitIgnored) /\
    (ub = false -> is_ex = false -> (stf = true \/ is_rec = true) ->
     api_nonterm_call_status stf is_rec has_asgn is_ex aft ub = NTCNonTerm).
Proof.
  intros cfg dc s n w stf is_rec has_asgn is_ex aft ub.
  destruct nonterm_sound as [H1 [H2 [H3 H4]]].
  destruct (H4 stf is_rec has_asgn is_ex aft ub) as [H4a [H4b H4c]].
  repeat match goal with |- _ /\ _ => split end; [apply H1 | apply H2 | apply H3 | exact H4a | exact H4b | exact H4c].
Qed.

Theorem api_volatile_spec :
  forall is_write lv ty b bs ins,
    (api_vol_match_lpath is_write lv ty b = true ->
     lv = vb_path b /\ vol_type_compat is_write ty (vb_type b) = true) /\
    api_vol_rewrite_instr bs ins <> VRCrash /\
    vol_res_wf bs ins (api_vol_rewrite_instr bs ins).
Proof.
  intros is_write lv ty b bs ins.
  destruct volatile_hook_sound as [H1 [H2 _]].
  repeat match goal with |- _ /\ _ => split end.
  - intro Hm. unfold api_vol_match_lpath, vol_match_lpath in Hm.
    rewrite andb_true_iff, vpath_eqb_eq in Hm. exact Hm.
  - apply H1.
  - apply H2.
Qed.

Theorem api_security_slicing_spec :
  forall g node_sem sink s1 s2 k is_impact seeds,
    (ipdg_wf g ->
     ipdg_sem_sound g node_sem ->
     ipdg_status g <> PdgBottom ->
     z_mem sink (ipdg_nodes g) = true ->
     agree_on (api_sec_slice_bwd g (z_singleton sink)) s1 s2 ->
     sec_eval_steps node_sem k s1 sink = sec_eval_steps node_sem k s2 sink) /\
    api_sec_handle_top g is_impact seeds <> SecCrashTop /\
    (ipdg_status g = PdgTop ->
     api_sec_handle_top g is_impact seeds = SecSlice (ipdg_nodes g)).
Proof.
  intros g node_sem sink s1 s2 k is_impact seeds.
  destruct security_slicing_top_sound as [H1 [H2 _]].
  repeat match goal with |- _ /\ _ => split end; [apply security_slicing_noninterference | apply H1 | apply H2].
Qed.

Theorem api_constant_propagation_spec :
  forall s env_vol e has_ub_alarm eva_cand b b1 b2 ub sz off cand,
    (cp_eva_sound s env_vol e has_ub_alarm eva_cand ->
     cp_eval s env_vol (api_cp_fold_verified e has_ub_alarm eva_cand) =
     cp_eval s env_vol e) /\
    (exists lit, api_cp_format_float b true = Some lit /\
                 api_cp_parse_float lit = Some (CPFloatBits b true)) /\
    (api_cp_format_float b1 true = api_cp_format_float b2 true -> b1 = b2) /\
    api_cp_format_float b false = None /\
    api_cp_guard_fold true cand = CPNoFold /\
    api_cp_guard_fold ub (CPPtr true sz off) = CPNoFold /\
    api_cp_guard_fold ub cand <> CPCrashDivZero.
Proof.
  intros s env_vol e has_ub_alarm eva_cand b b1 b2 ub sz off cand.
  destruct constant_propagation_sound as [H1 [H2 [H3 [H4 [H5 [H6 [H7 _]]]]]]].
  repeat match goal with |- _ /\ _ => split end; [apply H1 | apply H2 | apply H3 | apply H4 | apply H5 | apply H6 | apply H7].
Qed.
