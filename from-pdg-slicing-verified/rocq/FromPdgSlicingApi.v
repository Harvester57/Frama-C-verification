From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import
  FpsBase FpsFrom FpsFromProof FpsPdg FpsSlicing FpsImpactScope NegativeWitnesses.
Import ListNotations.
Open Scope Z_scope.

(** * FromPdgSlicingApi: Extractable Verified & Upstream API for Stage 43.

    Exports every verified operation and every faithful [_upstream] model
    used by the offline 5-part differential suite (Parts A--E), accompanied
    by [api_*_spec] soundness theorems. *)

(** ** Concrete execution helpers for differential oracle replay *)

Definition api_eval_expr := eval_expr.
Definition api_exec_stmt := exec_stmt.

(** ** Verified From API *)

Definition api_from_stmt (afuel : nat) (is_vol : loc -> bool) (st : stmt) : from_mem :=
  from_stmt_clean afuel is_vol z_empty st fm_empty.

Definition api_from_dep_zone := fm_dep_zone.
Definition api_from_array_init := fm_array_init.
Definition api_from_prototype := fm_from_prototype.
Definition api_from_compose := fm_compose.
Definition api_from_substitute := fm_substitute.
Definition api_from_bind := fm_bind.
Definition api_from_recursive := from_recursive_summary.
Definition api_callwise_indirect_merge := callwise_indirect_merge.
Definition api_callwise_return := callwise_return_summary.

(** ** Verified PDG API *)

Definition api_cfg_preds := cfg_preds.
Definition api_pdom_compute := pdom_compute.
Definition api_ctrl_dpd := ctrl_dpd_of.
Definition api_pdg_state_merge := pdg_state_test_and_merge.
Definition api_pdg_write_range := pdg_state_write_range.
Definition api_pdg_backward_slice := pdg_backward_slice.
Definition api_pdg_forward_impact := pdg_forward_impact.
Definition api_pdg_call_ctrl_edges := pdg_build_call_ctrl_edges.
Definition api_pdg_spec_ret_deps := pdg_spec_ret_deps.
Definition api_pdg_nodes_at_stmt := pdg_nodes_at_stmt.
Definition api_pdg_sig_merge := @pdg_sig_merge bool orb.

(** ** Verified Slicing & Sparecode API *)

Definition api_mark_make := mark_make.
Definition api_mark_is_data := mark_is_data.
Definition api_mark_is_addr := mark_is_addr.
Definition api_mark_merge := mark_merge.
Definition api_mark_minus := mark_minus.
Definition api_slice_stmt := slice_stmt.
Definition api_needed_vars := needed_vars.
Definition api_prune_call_params := prune_call_params.
Definition api_prune_globals := prune_globals.
Definition api_sparecode_annot_visible := sparecode_annot_visible.
Definition api_slicing_propagate_inimpl := slicing_propagate_inimpl.
Definition api_slice_rd_zone := slice_rd_zone.
Definition api_postcond_visible := postcond_visible.

(** ** Verified Impact & Scope API *)

Definition api_impact_filter := impact_filter.
Definition api_impact_add_todo := impact_add_todo.
Definition api_impact_downward_inimpl := impact_downward_inimpl.
Definition api_impact_call_out := impact_call_out_safe.
Definition api_impact_outputs := impact_outputs.
Definition api_datascope_transfer := ds_transfer.
Definition api_datascope_rm_asserts := datascope_can_prove_assert.
Definition api_zones_compound_init := zones_compound_init_bw.
Definition api_zones_process_call := zones_process_one_call.
Definition api_zones_combine := zones_combine_stmt_data.
Definition api_defs_ascend := defs_ascend_callers.

(** ** Faithful Upstream Frama-C 35.0~~dev Mirrors (FPS-01 .. FPS-20) *)

Definition api_from_array_init_upstream := fm_array_init_upstream.
Definition api_from_prototype_upstream := fm_from_prototype_upstream.
Definition api_from_recursive_upstream := from_recursive_summary_upstream.
Definition api_from_bind_upstream := fm_bind_upstream.
Definition api_callwise_indirect_merge_upstream := callwise_indirect_merge_upstream.
Definition api_callwise_return_upstream := callwise_return_summary_upstream.
Definition api_cfg_preds_upstream := cfg_preds_upstream.
Definition api_pdg_init_upstream := pdg_init_upstream.
Definition api_pdg_call_ctrl_edges_upstream := pdg_build_call_ctrl_edges_upstream.
Definition api_pdg_spec_ret_deps_upstream := pdg_spec_ret_deps_upstream.
Definition api_pdg_nodes_at_stmt_upstream := pdg_nodes_at_stmt_upstream.
Definition api_pdg_sig_merge_upstream := @pdg_sig_merge_upstream bool orb.
Definition api_prune_call_params_upstream := prune_call_params_upstream.
Definition api_sparecode_annot_visible_upstream := sparecode_annot_visible_upstream.
Definition api_slicing_propagate_inimpl_upstream := slicing_propagate_inimpl_upstream.
Definition api_slice_rd_zone_upstream := slice_rd_zone_upstream.
Definition api_postcond_visible_upstream := postcond_visible_upstream.
Definition api_mark_is_data_upstream := mark_is_data_upstream.
Definition api_mark_is_addr_upstream := mark_is_addr_upstream.
Definition api_impact_filter_upstream := impact_filter_upstream.
Definition api_impact_downward_inimpl_upstream := impact_downward_inimpl_upstream.
Definition api_impact_add_todo_upstream := impact_add_todo_upstream.
Definition api_impact_call_out_upstream := impact_call_out_upstream.
Definition api_datascope_rm_asserts_upstream := datascope_can_prove_assert_upstream.
Definition api_datascope_bw_transfer_upstream := ds_bw_transfer_upstream.
Definition api_zones_compound_init_upstream := zones_compound_init_bw_upstream.
Definition api_zones_process_call_upstream := zones_process_one_call_upstream.
Definition api_zones_combine_upstream := zones_combine_upstream.

(** ** Top-Level API Specification Theorems *)

Theorem api_from_stmt_spec :
  forall efuel afuel is_vol s1 s2 env1 env2 st t1' t2' m,
    stmt_pts_ok is_vol env1 st ->
    stmt_pts_ok is_vol env2 st ->
    api_exec_stmt efuel is_vol env1 s1 st = Some t1' ->
    api_exec_stmt efuel is_vol env2 s2 st = Some t2' ->
    api_from_stmt afuel is_vol st = FM_Map m ->
    forall out,
      agree_on (api_from_dep_zone is_vol m out) s1 s2 ->
      agree_on (api_from_dep_zone is_vol m out) env1 env2 ->
      t1' out = t2' out.
Proof. exact from_sound. Qed.

Theorem api_from_algebra_spec :
  forall is_vol fm,
    api_from_compose is_vol FM_Bottom fm = FM_Bottom /\
    api_from_compose is_vol fm FM_Bottom = FM_Bottom /\
    api_from_substitute is_vol fm deps_bot = Some deps_bot.
Proof.
  intros is_vol fm. split; [apply fm_compose_bottom_l | split; [apply fm_compose_bottom_r | apply fm_substitute_bot]].
Qed.

Theorem api_pdg_spec :
  forall g pg u v pm slice imp e,
    (In v (cfg_succs g u) <-> In u (api_cfg_preds g v)) /\
    (pdom_is_postfix g pm ->
     forall p path q, cfg_path g p (cfg_exit g) path ->
                      z_mem q (pdom_get pm (cfg_nodes g) p) = true -> In q path) /\
    (z_subset (pdg_backward_step pg slice) slice = true ->
     In e (pg_edges pg) -> z_mem (pe_dst e) slice = true -> z_mem (pe_src e) slice = true) /\
    (z_subset (pdg_forward_step pg imp) imp = true ->
     In e (pg_edges pg) -> z_mem (pe_src e) imp = true -> z_mem (pe_dst e) imp = true).
Proof.
  intros g pg u v pm slice imp e. split; [| split; [| split]].
  - apply cfg_succs_preds_sym.
  - intros Hpost p path q Hpath Hq. eapply postdom_sound; eassumption.
  - intros Hfix He Hdst. eapply pdg_slice_closed; eassumption.
  - intros Hfix He Hsrc. eapply pdg_impact_sound; eassumption.
Qed.

Theorem api_slice_stmt_spec :
  forall fuel is_vol env st crit s1 s2 s1',
    stmt_wf is_vol env st ->
    agree_on (api_needed_vars is_vol st crit) s1 s2 ->
    api_exec_stmt fuel is_vol env s1 st = Some s1' ->
    exists s2',
      api_exec_stmt fuel is_vol env s2 (api_slice_stmt is_vol st crit) = Some s2' /\
      agree_on crit s1' s2'.
Proof. exact slice_sound. Qed.

Theorem api_mark_spec : forall a d c m1 m2 m3,
  api_mark_is_addr (api_mark_make a d c) = a /\
  api_mark_is_data (api_mark_make a d c) = d /\
  mark_le m1 (api_mark_merge m2 (api_mark_minus m1 m2)) = true /\
  (mark_le m1 m2 = true -> mark_le m2 m3 = true -> mark_le m1 m3 = true).
Proof.
  intros a d c m1 m2 m3.
  destruct (mark_make_predicates a d c) as [Ha [Hd _]].
  destruct (mark_lattice_laws m1 m2 m3) as [_ [_ [_ [_ [_ [Hres Htr]]]]]].
  repeat split; assumption.
Qed.

Theorem api_impact_outputs_spec :
  forall efuel afuel is_vol s1 s2 env st t1' t2' m src_mut candidates out,
    stmt_pts_ok is_vol env st ->
    api_exec_stmt efuel is_vol env s1 st = Some t1' ->
    api_exec_stmt efuel is_vol env s2 st = Some t2' ->
    api_from_stmt afuel is_vol st = FM_Map m ->
    (forall x, z_mem x src_mut = false -> s1 x = s2 x) ->
    In out candidates ->
    t1' out <> t2' out ->
    In out (api_impact_outputs is_vol m src_mut candidates).
Proof. exact impact_sound. Qed.

Theorem api_datascope_rm_asserts_spec :
  forall fuel is_vol env mid beh_src l1 v1 beh_dst l2 v2 (beh_active : Z -> Prop) s s',
    stmt_wf is_vol env mid ->
    api_datascope_rm_asserts is_vol mid beh_src l1 v1 beh_dst l2 v2 = true ->
    api_exec_stmt fuel is_vol env s mid = Some s' ->
    (match beh_src with None => True | Some b => beh_active b end -> s l1 = v1) ->
    (match beh_dst with None => True | Some b => beh_active b end -> s' l2 = v2).
Proof. exact datascope_rm_asserts_sound. Qed.

Theorem api_defs_ascend_spec :
  forall cg fuel visited f z d_here undef_here,
    cgd_intra_defs cg f z = (d_here, undef_here) ->
    z_mem f visited = false ->
    forall w,
      z_mem w d_here = true ->
      z_mem w (fst (api_defs_ascend cg (S fuel) visited f z)) = true.
Proof. exact defs_sound. Qed.
