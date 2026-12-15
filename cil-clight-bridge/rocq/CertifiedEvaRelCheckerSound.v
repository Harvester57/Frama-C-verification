(** * CertifiedEvaRelCheckerSound: Direct CompCert 3.18 soundness proofs for
      `CertifiedEvaRelChecker` (relational + C-string + flow-slot + dlist CFG
      fixpoint and module DAG checker). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaAllocSound
  CertifiedEvaChecker CertifiedEvaFlowChecker
  CertifiedEvaRelState CertifiedEvaRelTransfer CertifiedEvaRelTransferSound
  CertifiedEvaListPool CertifiedEvaListTransfer CertifiedEvaListSound
  CertifiedEvaListLoadSound CertifiedEvaListStoreSound CertifiedEvaListStoreMain
  CertifiedEvaRelChecker.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Concretization of `rel_state` and entailment / edge soundness          *)
(* ========================================================================= *)

Definition gamma_rel_state (mb : Z -> block * Z) (bs : block -> Z)
  (m : mem) (le : Clight.temp_env) (st : rel_state) : Prop :=
  gamma_env mb bs (rs_env st) le /\
  gamma_flow_slots mb bs m le (rs_slots st) /\
  gamma_rel_bundle bs le m (rs_rel st) /\
  gamma_dlist_state bs le m (rs_dl st).

Lemma ae_has_bot_unsat : forall mb bs ae le,
  gamma_env mb bs ae le -> ae_has_bot ae = true -> False.
Proof.
  intros mb bs ae le Hge Hb; unfold ae_has_bot in Hb; apply existsb_exists in Hb.
  destruct Hb as [[k v] [_ Hc]]; apply andb_true_iff in Hc; destruct Hc as [Hk Hv].
  apply Z.gtb_gt in Hk; destruct (ae_get ae k) eqn:Eg; try discriminate.
  destruct (Hge k Hk ltac:(rewrite Eg; discriminate)) as [v0 [_ Hgv]]; rewrite Eg in Hgv; exact Hgv.
Qed.

Lemma rel_state_le_sound : forall mb bs m le s1 s2,
  rel_state_le s1 s2 = true ->
  gamma_rel_state mb bs m le s1 ->
  gamma_rel_state mb bs m le s2.
Proof.
  intros mb bs m le s1 s2 Hle [Hge [Hfs [Hrb Hdl]]].
  unfold rel_state_le in Hle; apply orb_true_iff in Hle; destruct Hle as [Hbot | Hle].
  - exfalso; eapply ae_has_bot_unsat; eassumption.
  - repeat rewrite andb_true_iff in Hle; destruct Hle as [[[He Hf] Hr] Hd].
    split; [eapply ae_le_sound; [exact He | exact Hge]|].
    split; [eapply flow_slots_le_sound; [exact Hf | exact Hfs]|].
    split; [eapply rel_bundle_le_sound; [exact Hge | exact Hrb | exact Hr]|].
    eapply dlist_state_le_sound; [exact Hd | exact Hdl].
Qed.

Lemma check_rel_edge_sound : forall mb bs inv st dst_pc le m,
  check_rel_edge inv st dst_pc = VOk tt ->
  gamma_rel_state mb bs m le st ->
  exists dst_st,
    rel_inv_lookup inv dst_pc = Some dst_st /\
    gamma_rel_state mb bs m le dst_st.
Proof.
  intros mb bs inv st dst_pc le m Hce Hg.
  unfold check_rel_edge in Hce.
  destruct (rel_inv_lookup inv dst_pc) as [dst_st|] eqn:Elu; [|discriminate].
  destruct (rel_state_le st dst_st) eqn:Ele; [|discriminate].
  exists dst_st; split; [reflexivity | eapply rel_state_le_sound; eassumption].
Qed.

Lemma rel_inv_slots_supported_lookup : forall inv pc st,
  rel_inv_slots_supported inv = true ->
  rel_inv_lookup inv pc = Some st ->
  flow_slots_supported (rs_slots st) = true.
Proof.
  induction inv as [|[k s] tl IH]; intros pc st Hall Hlu; simpl in *; [discriminate|].
  apply andb_true_iff in Hall; destruct Hall as [Hhd Htl].
  destruct (Z.eqb k pc) eqn:E; [injection Hlu as ->; exact Hhd | eapply IH; eassumption].
Qed.

Lemma check_cfg_nodes_rel_in : forall callees plans inv nds nd,
  check_cfg_nodes_rel callees plans inv nds = VOk tt ->
  In nd nds ->
  check_cfg_node_rel callees plans inv nd = VOk tt.
Proof.
  intros callees plans inv nds nd. induction nds as [|h tl IH]; intros Hc Hin; [contradiction|].
  simpl in Hc; unfold vbind in Hc.
  destruct (check_cfg_node_rel callees plans inv h) as [[]|] eqn:Eh; [|discriminate].
  destruct Hin as [-> | Htl]; [exact Eh | apply IH; assumption].
Qed.

(* ========================================================================= *)
(* 2. Soundness of expression, access, load, store, branch, and call helpers *)
(* ========================================================================= *)

Lemma rel_ptr_arg_av_sound : forall ge e le m mb bs ae rb arg v,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_rel_bundle bs le m rb ->
  rel_expr_ub_ok ae rb arg = true ->
  Clight.eval_expr ge e le m (to_clight_expr arg) v ->
  gamma_val mb bs (rel_ptr_arg_av ae rb arg) v.
Proof.
  intros ge e le m mb bs ae rb arg v Hmok Hge Hrb Hub Hev.
  pose proof (rel_eval_expr_sound ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb) arg v
                Hmok Hge (proj1 Hrb) (proj1 (proj2 Hrb)) (proj1 (proj2 (proj2 (proj2 Hrb)))) Hub Hev) as Hbase.
  unfold rel_ptr_arg_av, rel_expr_eval_av in *.
  destruct (rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) arg) as [[rem al]|] eqn:Einfo; [|exact Hbase].
  destruct (rel_ptr_expr_info_sound ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) arg v rem al
              Hmok Hge (proj1 Hrb) (proj1 (proj2 Hrb)) Einfo Hev)
    as [b [ofs [Hv [H0 [Hrem [Hal Hdiv]]]]]].
  subst v.
  remember (rel_eval_expr ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb) arg) as av0.
  destruct av0 as [| | | | |bid ol oh sz|ol oh r0 a0| |ol oh r0 a0| | | | |];
    simpl in *;
    try exact Hbase;
    try solve [
      exists b, ofs; repeat split; try reflexivity;
      try (pose proof (Ptrofs.unsigned_range ofs); change Ptrofs.modulus with 18446744073709551616 in *; unfold u64_max in *; lia);
      try (destruct (Z.max_spec 1 al) as [[_ ->] | [_ ->]]; [exact Hdiv | apply Z.divide_1_l])
    ].
  - destruct Hbase as [b0 [ofs0 [Heq [H0l [Hro [Hr0 [Hal0 Hdiv0]]]]]]]; injection Heq as <- <-.
    exists b, ofs; repeat split; try reflexivity; try lia.
    destruct (Z.max_spec a0 al) as [[_ ->] | [_ ->]]; assumption.
  - destruct Hbase as [Hnull | [b0 [ofs0 [Heq [H0l [Hro [Hr0 [Hal0 Hdiv0]]]]]]]]; [discriminate|].
    injection Heq as <- <-.
    right; exists b, ofs; repeat split; try reflexivity; try lia.
    destruct (Z.max_spec a0 al) as [[_ ->] | [_ ->]]; assumption.
Qed.

Lemma dlist_ptr_valid_access_is_vptr : forall ge e0 le m bs dls ptr elem_ty v,
  gamma_dlist_state bs le m dls ->
  dlist_ptr_valid_access dls ptr elem_ty = true ->
  Clight.eval_expr ge e0 le m (to_clight_expr ptr) v ->
  exists b ofs, v = Vptr b ofs.
Proof.
  intros ge e0 le m bs dls ptr elem_ty v [w Hw] Hacc Hev.
  destruct Hw as [_ [Hwl [Hwr [Hwf [Hph [Hdl [Hda [Hdr [Hdf [Hdn _]]]]]]]]]].
  unfold dlist_ptr_valid_access in Hacc.
  destruct (ptr_var_const_offset ptr) as [[pv off]|] eqn:Eptr; [|discriminate].
  destruct (find_dle_at pv off (dl_lists dls)) as [[e foff]|] eqn:Ede.
  - apply find_dle_at_some in Ede; destruct Ede as [Hine [Ev [Hrng _]]]; subst pv.
    destruct (Hdl e Hine) as [_ [_ [wl [o1 [Hfw [Hpt [Ho1 _]]]]]]].
    destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] _].
    exists (dwl_b wl), (Ptrofs.repr (Ptrofs.unsigned o1 + off)).
    eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_hdr_size in *; lia].
  - destruct (find_dre_at pv off (dl_raws dls)) as [[r foff]|] eqn:Edr.
    + apply find_dre_at_some in Edr; destruct Edr as [Hinr [Ev [Hrng _]]]; subst pv.
      destruct (Hdr r Hinr) as [_ [_ [wr [o1 [Hfw [Hpt Ho1]]]]]].
      destruct (find_wr_in _ _ _ Hfw) as [Hinw _]; destruct (Hwr wr Hinw) as [H0 [Hle [Hbm _]]].
      exists (dwr_b wr), (Ptrofs.repr (Ptrofs.unsigned o1 + off)).
      eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_hdr_size in *; lia].
    + destruct (find_dfe_at pv off (dl_frees dls)) as [[f foff]|] eqn:Edf.
      * apply find_dfe_at_some in Edf; destruct Edf as [Hinf [Ev [Hrng _]]]; subst pv.
        destruct (Hdf f Hinf) as [_ [_ [wf [o1 [Hff [Hpt Ho1]]]]]].
        destruct (find_wr_in _ _ _ Hff) as [Hinw _]; destruct (Hwf wf Hinw) as [H0 [Hle [Hbm _]]].
        exists (dwr_b wf), (Ptrofs.repr (Ptrofs.unsigned o1 + off)).
        eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev | unfold list_item_size in *; lia].
      * destruct (find_dla pv (dl_aliases dls)) as [a|] eqn:Eda.
        -- destruct (Hda a (proj1 (find_dla_some _ _ _ Eda))) as [_ [lid [wl [_ [Hfw [Hpt _]]]]]].
           destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [[[H0 [Hle [Hbm _]]] _] _].
           pose proof (list_field_valid_chunk_size _ _ Hacc) as Hcsz.
           exists (dwl_b wl), (Ptrofs.repr (Ptrofs.unsigned (Ptrofs.repr (dwl_off wl)) + off)).
           rewrite (proj2 (find_dla_some _ _ _ Eda)) in Hpt.
           eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev|].
           rewrite ptrofs_unsigned_repr_u64 by (unfold list_hdr_size in *; lia); pose proof (size_chunk_pos (chunk_of_btype elem_ty)); unfold list_hdr_size in *; lia.
        -- destruct (find_dnv pv (dl_nodes dls)) as [dn|] eqn:Edn.
           ++ destruct (Hdn dn (proj1 (find_dnv_some _ _ _ Edn))) as [_ [lid [wl [nd [_ [Hfw [Hinr [Hpt _]]]]]]]].
              destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
              assert (Hreg : valid_item_region bs m nd)
                by (eapply valid_dlist_ring_item_valid; [exact Hgeom | destruct (dnv_non_sent dn); [right; exact Hinr | exact Hinr]]).
              destruct nd as [nb no]; destruct Hreg as [H0 [Hle [Hbm _]]].
              pose proof (item_field_valid_chunk_size _ _ Hacc) as Hcsz.
              rewrite (proj2 (find_dnv_some _ _ _ Edn)) in Hpt; simpl in Hpt.
              exists nb, (Ptrofs.repr (Ptrofs.unsigned (Ptrofs.repr no) + off)).
              eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev|].
              rewrite ptrofs_unsigned_repr_u64 by (unfold list_item_size in *; lia); pose proof (size_chunk_pos (chunk_of_btype elem_ty)); unfold list_item_size in *; lia.
           ++ destruct (dl_phase dls) eqn:Eph; try discriminate.
              ** destruct (z_in_list pv p_vars || z_in_list pv n_vars) eqn:Einp; [|discriminate].
                 pose proof (item_field_valid_chunk_size _ _ Hacc) as Hcsz.
                 destruct Hph as [wl [wf [k [Hfw [_ [_ [Hk [Hpvs [Hnvs _]]]]]]]]].
                 destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
                 apply orb_true_iff in Einp; destruct Einp as [Hp | Hn]; apply z_in_list_true_iff in Hp + apply z_in_list_true_iff in Hn.
                 --- destruct (Hpvs pv Hp) as [_ Hpt].
                     set (nd := nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)) in *.
                     assert (Hreg : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | apply (@nth_In node_addr); exact Hk]).
                     destruct nd as [nb no]; destruct Hreg as [H0 [Hle [Hbm _]]]; simpl in Hpt.
                     exists nb, (Ptrofs.repr (Ptrofs.unsigned (Ptrofs.repr no) + off)).
                     eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev|].
                     rewrite ptrofs_unsigned_repr_u64 by (unfold list_item_size in *; lia); pose proof (size_chunk_pos (chunk_of_btype elem_ty)); unfold list_item_size in *; lia.
                 --- destruct (Hnvs pv Hn) as [_ Hpt].
                     set (nd := ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k) in *.
                     assert (Hreg : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold nd, ring_next; apply (@nth_In node_addr); apply ring_next_idx_lt; simpl; lia]).
                     destruct nd as [nb no]; destruct Hreg as [H0 [Hle [Hbm _]]]; simpl in Hpt.
                     exists nb, (Ptrofs.repr (Ptrofs.unsigned (Ptrofs.repr no) + off)).
                     eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev|].
                     rewrite ptrofs_unsigned_repr_u64 by (unfold list_item_size in *; lia); pose proof (size_chunk_pos (chunk_of_btype elem_ty)); unfold list_item_size in *; lia.
              ** destruct (z_in_list pv item_vars || z_in_list pv p_vars || z_in_list pv n_vars) eqn:Einp; [|discriminate].
                 pose proof (item_field_valid_chunk_size _ _ Hacc) as Hcsz.
                 destruct Hph as [wl [k [Hfw [[_ Hk] [Hivs [Hpvs [Hnvs _]]]]]]].
                 destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
                 repeat rewrite orb_true_iff in Einp; destruct Einp as [[Hi | Hp] | Hn];
                 [apply z_in_list_true_iff in Hi; destruct (Hivs pv Hi) as [_ Hpt];
                  set (nd := nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)) in *;
                  assert (Hreg : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | apply (@nth_In node_addr); exact Hk])
                 |apply z_in_list_true_iff in Hp; destruct (Hpvs pv Hp) as [_ Hpt];
                  set (nd := ring_prev ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k) in *;
                  assert (Hreg : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold nd, ring_prev; apply (@nth_In node_addr); apply ring_prev_idx_lt; simpl; lia])
                 |apply z_in_list_true_iff in Hn; destruct (Hnvs pv Hn) as [_ Hpt];
                  set (nd := ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k) in *;
                  assert (Hreg : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold nd, ring_next; apply (@nth_In node_addr); apply ring_next_idx_lt; simpl; lia])];
                 (destruct nd as [nb no]; destruct Hreg as [H0 [Hle [Hbm _]]]; simpl in Hpt;
                  exists nb, (Ptrofs.repr (Ptrofs.unsigned (Ptrofs.repr no) + off));
                  eapply ptr_var_const_offset_eval_total; [exact Eptr | exact Hpt | exact Hev|];
                  rewrite ptrofs_unsigned_repr_u64 by (unfold list_item_size in *; lia); pose proof (size_chunk_pos (chunk_of_btype elem_ty)); unfold list_item_size in *; lia).
Qed.

Lemma rel_ptr_access_ok_sound : forall ge e le m mb bs ae rb dls ptr elem_ty v,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_rel_bundle bs le m rb ->
  gamma_dlist_state bs le m dls ->
  is_supported_mem_btype elem_ty = true ->
  rel_ptr_access_ok ae rb dls ptr elem_ty = true ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) v ->
  exists b ofs,
    v = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Writable /\
    Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Readable.
Proof.
  intros ge e le m mb bs ae rb dls ptr elem_ty v Hmok Hge Hrb Hdl Hsup Hok Hev.
  unfold rel_ptr_access_ok in Hok; apply orb_true_iff in Hok; destruct Hok as [Hrel | Hdlp].
  - eapply rel_ptr_expr_aligned_valid_access; [exact Hmok | exact Hge | exact (proj1 Hrb) | exact (proj1 (proj2 Hrb)) | exact Hsup | exact Hrel | exact Hev].
  - destruct (dlist_ptr_valid_access_is_vptr ge e le m bs dls ptr elem_ty v Hdl Hdlp Hev) as [b [ofs ->]].
    exists b, ofs; split; [reflexivity|].
    split; eapply dlist_ptr_valid_access_sound; [exact Hdl | exact Hdlp | exact Hev | right; reflexivity | exact Hdl | exact Hdlp | exact Hev | left; reflexivity].
Qed.

Lemma dlist_var_is_valid_node_av_sound : forall mb bs le m dls dst v,
  gamma_dlist_state bs le m dls ->
  dlist_var_is_valid_node dls dst = true ->
  Maps.PTree.get (pos_of_z dst) le = Some v ->
  gamma_val mb bs (AVPtrBound 0 (u64_max - list_item_size) list_item_size 8) v.
Proof.
  intros mb bs le m dls dst v [w [_ [Hwl [_ [_ [Hph [_ [_ [_ [_ [Hnds _]]]]]]]]]]] Hvn Hpt.
  assert (Hreg_v : exists nb no, v = Vptr nb (Ptrofs.repr no) /\ valid_item_region bs m (nb, no)).
  { unfold dlist_var_is_valid_node in Hvn.
    destruct (find_dnv dst (dl_nodes dls)) as [dn|] eqn:Edn.
    - destruct (Hnds dn (proj1 (find_dnv_some _ _ _ Edn))) as [_ [lid [wl [nd [_ [Hfw [Hinr [Hptn _]]]]]]]].
      rewrite (proj2 (find_dnv_some _ _ _ Edn)), Hpt in Hptn.
      destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
      assert (Hr : valid_item_region bs m nd)
        by (eapply valid_dlist_ring_item_valid; [exact Hgeom | destruct (dnv_non_sent dn); [right; exact Hinr | exact Hinr]]).
      destruct nd as [nb no]; simpl in Hptn; injection Hptn as ->; exists nb, no; split; [reflexivity | exact Hr].
    - destruct (dl_phase dls) as [| |lid fid pvs nvs wn wp wnp wpn wnm|lid ivs pvs nvs wnp wpn isf icl wnm];
        simpl in Hvn; try discriminate.
      + destruct Hph as [wl [wf [k [Hfw [_ [_ [Hk [Hpvs [Hnvs _]]]]]]]]].
        destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
        apply orb_true_iff in Hvn; destruct Hvn as [Hp | Hn].
        * apply z_in_list_true_iff in Hp; destruct (Hpvs dst Hp) as [_ Hptn]; rewrite Hpt in Hptn.
          set (nd := nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)) in *.
          assert (Hr : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | apply (@nth_In node_addr); exact Hk]).
          destruct nd as [nb no]; simpl in Hptn; injection Hptn as ->; exists nb, no; split; [reflexivity | exact Hr].
        * apply z_in_list_true_iff in Hn; destruct (Hnvs dst Hn) as [_ Hptn]; rewrite Hpt in Hptn.
          set (nd := ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k) in *.
          assert (Hr : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold nd, ring_next; apply (@nth_In node_addr); apply ring_next_idx_lt; simpl; lia]).
          destruct nd as [nb no]; simpl in Hptn; injection Hptn as ->; exists nb, no; split; [reflexivity | exact Hr].
      + destruct Hph as [wl [k [Hfw [[_ Hk] [Hivs [Hpvs [Hnvs _]]]]]]].
        destruct (find_wl_in _ _ _ Hfw) as [Hinw _]; destruct (Hwl wl Hinw) as [Hgeom _].
        apply orb_true_iff in Hvn; destruct Hvn as [Hvn | Hn]; [apply orb_true_iff in Hvn; destruct Hvn as [Hi | Hp]|].
        * apply z_in_list_true_iff in Hi; destruct (Hivs dst Hi) as [_ Hptn]; rewrite Hpt in Hptn.
          set (nd := nth k ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent)) in *.
          assert (Hr : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | apply (@nth_In node_addr); exact Hk]).
          destruct nd as [nb no]; simpl in Hptn; injection Hptn as ->; exists nb, no; split; [reflexivity | exact Hr].
        * apply z_in_list_true_iff in Hp; destruct (Hpvs dst Hp) as [_ Hptn]; rewrite Hpt in Hptn.
          set (nd := ring_prev ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k) in *.
          assert (Hr : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold nd, ring_prev; apply (@nth_In node_addr); apply ring_prev_idx_lt; simpl; lia]).
          destruct nd as [nb no]; simpl in Hptn; injection Hptn as ->; exists nb, no; split; [reflexivity | exact Hr].
        * apply z_in_list_true_iff in Hn; destruct (Hnvs dst Hn) as [_ Hptn]; rewrite Hpt in Hptn.
          set (nd := ring_next ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl) (dwl_b wl, dwl_off wl + list_off_sent) k) in *.
          assert (Hr : valid_item_region bs m nd) by (eapply valid_dlist_ring_item_valid; [exact Hgeom | unfold nd, ring_next; apply (@nth_In node_addr); apply ring_next_idx_lt; simpl; lia]).
          destruct nd as [nb no]; simpl in Hptn; injection Hptn as ->; exists nb, no; split; [reflexivity | exact Hr]. }
  destruct Hreg_v as [nb [no [-> [H0 [Hle [Hbm [Hal _]]]]]]].
  exists nb, (Ptrofs.repr no); split; [reflexivity|].
  rewrite ptrofs_unsigned_repr_u64 by (unfold list_item_size in *; lia).
  unfold list_item_size in *; repeat split; try lia; exact Hal.
Qed.

Lemma check_call_rem_static_sound : forall ge e le m mb bs ae rb args pidx c vidx vir bias ap av vp vv,
  mem_bounds_ok bs m ->
  gamma_env mb bs ae le ->
  gamma_rel_bundle bs le m rb ->
  check_call_rem_static ae rb args (PRRemGe pidx c vidx vir bias) = true ->
  nth_expr_opt args pidx = Some ap ->
  nth_expr_opt args vidx = Some av ->
  rel_expr_ub_ok ae rb ap = true ->
  Clight.eval_expr ge e le m (to_clight_expr ap) vp ->
  Clight.eval_expr ge e le m (to_clight_expr av) vv ->
  exists zv,
    eval_int_repr vir vv zv /\
    (vp = Vlong Int64.zero \/
     exists b ofs, vp = Vptr b ofs /\ Ptrofs.unsigned ofs <= bs b /\ bs b - Ptrofs.unsigned ofs >= c * zv + bias).
Proof.
  intros ge e le m mb bs ae rb args pidx c vidx vir bias ap av vp vv Hmok Hge Hrb Hchk Eap Eav Hubp Hevp Hevv.
  unfold check_call_rem_static in Hchk; rewrite Eap, Eav in Hchk.
  destruct (expr_int_bounds ae av) as [[[ir' lo] hi]|] eqn:Eib; [|discriminate].
  destruct (int_repr_eqb ir' vir) eqn:Eir; [|discriminate]; apply int_repr_eqb_eq in Eir; subst ir'.
  destruct (expr_int_bounds_sound ge e le m mb bs ae av vv vir lo hi (proj1 Hmok) Hge Eib Hevv) as [zv [Hezv [Hrng _]]].
  exists zv; split; [exact Hezv|].
  destruct (rel_ptr_arg_av ae rb ap) eqn:Epa;
    try (destruct (rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) ap) as [[rem al]|] eqn:Epi; [|discriminate];
         apply andb_true_iff in Hchk; destruct Hchk as [Hr0 Hchk]; apply Z.leb_le in Hr0; apply Z.leb_le in Hchk;
         destruct (rel_ptr_expr_info_sound ge e le m mb bs ae (rb_rels rb) (rb_cstrs rb) ap vp rem al
                     Hmok Hge (proj1 Hrb) (proj1 (proj2 Hrb)) Epi Hevp) as [b [ofs [-> [H0 [Hrem _]]]]];
         right; exists b, ofs; repeat split; try lia;
         assert (Hlin : c * zv + bias <= Z.max (c * lo + bias) (c * hi + bias)) by (destruct (Z_le_gt_dec 0 c); nia); lia);
    pose proof (rel_ptr_arg_av_sound ge e le m mb bs ae rb ap vp Hmok Hge Hrb Hubp Hevp) as Hgn;
    rewrite Epa in Hgn; simpl in Hgn; try contradiction; left; exact Hgn.
Qed.

Lemma rel_load_result_av_sound : forall ge e le m mb bs fs dls dls_post dst ptr_av ptr elem_ty b ofs vl,
  dst > 0 ->
  is_supported_mem_btype elem_ty = true ->
  gamma_flow_slots mb bs m le fs ->
  gamma_dlist_state bs le m dls ->
  gamma_dlist_state bs (Maps.PTree.set (pos_of_z dst) vl le) m dls_post ->
  gamma_val mb bs ptr_av (Vptr b ofs) ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) (Vptr b ofs) ->
  Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl ->
  val_is_defined_for_btype elem_ty vl ->
  gamma_val mb bs (rel_load_result_av fs dls dls_post dst ptr_av ptr elem_ty) vl.
Proof.
  intros ge e le m mb bs fs dls dls_post dst ptr_av ptr elem_ty b ofs vl Hdst Hsup Hfs Hdl Hdl_post Hgp Hevp Hld Hdef.
  unfold rel_load_result_av.
  destruct (match elem_ty with BTpointer _ false => dlist_var_is_valid_node dls_post dst | _ => false end) eqn:Evn.
  - destruct elem_ty as [| | | |? vol| | | |]; try discriminate; destruct vol; try discriminate.
    eapply dlist_var_is_valid_node_av_sound; [exact Hdl_post | exact Evn | apply Maps.PTree.gss].
  - assert (Hbase : gamma_val mb bs (flow_load_result_av fs ptr_av elem_ty) vl).
    { unfold flow_load_result_av.
      destruct ptr_av as [| | | | |bid ol oh sz| | | | | | | |]; simpl in Hgp; try contradiction;
        try (eapply mem_load_typed_bounds; eassumption).
      destruct (Z.eqb ol oh) eqn:Eo; [|eapply mem_load_typed_bounds; eassumption].
      apply Z.eqb_eq in Eo.
      destruct (lookup_flow_slot fs bid ol elem_ty) as [s|] eqn:Esl;
        [|eapply mem_load_typed_bounds; eassumption].
      destruct (lookup_flow_slot_in fs _ _ _ _ Esl) as [Hins [Eb [Eoff Et]]].
      destruct (Hfs s Hins) as [v0 [Hld0 [Hgv0 _]]].
      destruct Hgp as [ofs0 [Heq [_ [_ Hro]]]]; injection Heq as -> ->.
      assert (Hofs_eq : Ptrofs.unsigned ofs0 = ol) by lia.
      rewrite Eb, Eoff, Et in Hld0; rewrite Hofs_eq in Hld; rewrite Hld in Hld0; injection Hld0 as <-.
      exact Hgv0. }
    destruct (dlist_load_u32_bounds dls ptr elem_ty) as [[lo hi]|] eqn:Edu; [|exact Hbase].
    destruct (dlist_load_u32_bounds_sound ge e le m bs dls ptr elem_ty b ofs vl lo hi Hdl Edu Hevp Hld)
      as [n [-> Hnr]].
    destruct (flow_load_result_av fs ptr_av elem_ty) as [| |bl bh| | | | | | | | | | |];
      try (exists n; split; [reflexivity | exact Hnr]).
    destruct Hbase as [n0 [Heq Hbn]]; injection Heq as <-.
    destruct (Z.leb (Z.max bl lo) (Z.min bh hi)) eqn:Ele;
      [exists n; split; [reflexivity | lia] | exists n; split; [reflexivity | exact Hnr]].
Qed.

Lemma preserve_frame_slots_sound : forall mb bs m m' le ae dls fs ch b ofs v_wr,
  gamma_env mb bs ae le ->
  gamma_flow_slots mb bs m le fs ->
  flow_slots_supported fs = true ->
  gamma_dlist_state bs le m dls ->
  Mem.store ch m b ofs v_wr = Some m' ->
  (forall fv lo hi fb, In (fv, lo, hi) (dl_frames dls) ->
     Maps.PTree.get (pos_of_z fv) le = Some (Vptr fb Ptrofs.zero) ->
     region_disj b ofs (size_chunk ch) fb lo (hi - lo)) ->
  gamma_flow_slots mb bs m' le (preserve_frame_slots ae (dl_frames dls) fs).
Proof.
  intros mb bs m m' le ae dls fs ch b ofs v_wr Hge Hfs Hfsup [w Hw] Hst Hdisj s Hin.
  unfold preserve_frame_slots in Hin; apply filter_In in Hin; destruct Hin as [Hins Hcov].
  unfold slot_covered_by_frames in Hcov; apply existsb_exists in Hcov.
  destruct Hcov as [[[fv lo] hi] [Hinf Hc]].
  destruct (ae_get ae fv) as [| | | | |bid ol oh sz| | | | | | | |] eqn:Ea; try discriminate.
  destruct ol; try discriminate; destruct oh; try discriminate.
  repeat rewrite andb_true_iff in Hc; destruct Hc as [[Eb Hlo] Hhi].
  apply Z.eqb_eq in Eb; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi; subst bid.
  destruct Hw as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hfrm]]]]]]]]]]]]]].
  destruct (Hfrm fv lo hi Hinf) as [Hfv_pos [_ [fb [Hpt _]]]].
  destruct (Hge fv Hfv_pos ltac:(rewrite Ea; discriminate)) as [v0 [Hpt0 Hgv0]].
  rewrite Hpt in Hpt0; injection Hpt0 as <-; rewrite Ea in Hgv0.
  destruct Hgv0 as [o0 [Heq _]]; injection Heq as Hfb _.
  pose proof (Hdisj fv lo hi fb Hinf Hpt) as Hdj.
  destruct (Hfs s Hins) as [vs [Hlds [Hgvs Halis]]].
  assert (Hssup : is_supported_mem_btype (fs_ty s) = true).
  { unfold flow_slots_supported in Hfsup; rewrite forallb_forall in Hfsup; exact (Hfsup s Hins). }
  pose proof (chunk_size_align_eq (fs_ty s) Hssup) as [Hsz_eq _].
  exists vs; split; [|split; [exact Hgvs | exact Halis]].
  erewrite region_disj_load_store_other; [exact Hlds | exact Hst|].
  rewrite <- Hfb; eapply region_disj_sub; [exact Hdj | lia | lia | exact Hlo | rewrite Hsz_eq; lia].
Qed.

Lemma check_rel_switch_sound : forall ge e le m mb bs inv st scrut cases default_pc vs k,
  gamma_rel_state mb bs m le st ->
  Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
  Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k ->
  check_rel_switch_cases inv st scrut cases = VOk tt ->
  check_rel_edge inv
    (mk_rel_state (refine_switch_default (rs_env st) scrut cases)
                  (refine_flow_slots_from_env (refine_switch_default (rs_env st) scrut cases) (rs_slots st))
                  (rs_rel st) (rs_dl st)) default_pc = VOk tt ->
  exists dst_st,
    rel_inv_lookup inv (select_switch_target k cases default_pc) = Some dst_st /\
    gamma_rel_state mb bs m le dst_st.
Proof.
  intros ge e le m mb bs inv st scrut cases default_pc vs k [Hge [Hfs [Hrb Hdl]]] Hev Hsw Hcs Hdef.
  assert (Hcase_or_def :
    (exists dst, select_switch_target k cases default_pc = dst /\ In (k, dst) cases) \/
    (select_switch_target k cases default_pc = default_pc /\ forall c d, In (c, d) cases -> c <> k)).
  { clear. induction cases as [|[c0 d0] r IHr]; simpl; [right; split; [reflexivity | intros; contradiction]|].
    destruct (Z.eqb c0 k) eqn:E0.
    - apply Z.eqb_eq in E0; subst c0; left; exists d0; split; [reflexivity | left; reflexivity].
    - apply Z.eqb_neq in E0; destruct IHr as [[d [Hs Hin]] | [Hs Hall]].
      + left; exists d; split; [exact Hs | right; exact Hin].
      + right; split; [exact Hs | intros c d [Heq | Hin]; [injection Heq as <- <-; exact E0 | eapply Hall; exact Hin]]. }
  destruct Hcase_or_def as [[dst [Hsel Hin]] | [Hsel Hall]].
  - rewrite Hsel.
    assert (Hedge : check_rel_edge inv
                      (mk_rel_state (refine_switch_case (rs_env st) scrut k)
                                    (refine_flow_slots_from_env (refine_switch_case (rs_env st) scrut k) (rs_slots st))
                                    (rs_rel st) (rs_dl st)) dst = VOk tt).
    { clear -Hcs Hin. induction cases as [|[c0 d0] r IHr]; [contradiction|].
      simpl in Hcs; unfold vbind in Hcs.
      destruct (check_rel_edge inv _ d0) as [[]|] eqn:E0; [|discriminate].
      destruct Hin as [Heq | Hr]; [injection Heq as -> ->; exact E0 | apply IHr; assumption]. }
    pose proof (refine_switch_case_sound ge e le m mb bs (rs_env st) scrut vs k Hge Hev Hsw) as Hgk.
    eapply check_rel_edge_sound; [exact Hedge |].
    split; [exact Hgk | split; [apply refine_flow_slots_from_env_sound; assumption | split; assumption]].
  - rewrite Hsel.
    assert (Hgdef : forall cs ae0,
      gamma_env mb bs ae0 le ->
      (forall c d, In (c, d) cs -> c <> k) ->
      gamma_env mb bs (refine_switch_default ae0 scrut cs) le).
    { induction cs as [|[c0 d0] r IHr]; intros ae0 Ha0 Hn0; simpl; [exact Ha0|].
      apply IHr; [eapply refine_switch_default_step; try eassumption; eapply Hn0; left; reflexivity
                 | intros c d Hcd; eapply Hn0; right; exact Hcd]. }
    pose proof (Hgdef cases (rs_env st) Hge Hall) as Hgd.
    eapply check_rel_edge_sound; [exact Hdef |].
    split; [exact Hgd | split; [apply refine_flow_slots_from_env_sound; assumption | split; assumption]].
Qed.

Lemma rel_ptr_info_temp_defined : forall mb bs ae rels cstrs le m pvar rem al,
  pvar > 0 ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le rels ->
  gamma_cstrs bs le m cstrs ->
  rel_ptr_expr_info ae rels cstrs (KETemp pvar (BTpointer (BTint BI8 BUnsigned false) false)) = Some (rem, al) ->
  exists v, Maps.PTree.get (pos_of_z pvar) le = Some v.
Proof.
  intros mb bs ae rels cstrs le m pvar rem al Hp Hge _ Hgc Einfo.
  simpl in Einfo.
  destruct (Z.gtb pvar 0 && (av_is_nonnull_ptr (ae_get ae pvar) || existsb (Z.eqb pvar) cstrs)) eqn:Eg; [|discriminate].
  apply andb_true_iff in Eg; destruct Eg as [_ Hor].
  apply orb_true_iff in Hor; destruct Hor as [Hnn | Hcs].
  - destruct (Hge pvar Hp ltac:(intro Ht; rewrite Ht in Hnn; discriminate)) as [v [Hpt _]]; exists v; exact Hpt.
  - apply existsb_exists in Hcs; destruct Hcs as [p0 [Hin Heq]]; apply Z.eqb_eq in Heq; subst p0.
    destruct (Hgc _ Hin) as [_ [b [ofs [Hpt _]]]]; exists (Vptr b ofs); exact Hpt.
Qed.

Lemma apply_ret_lin_sound_exact : forall mb bs ae rb le dst args p1 p2 bias ir a1 a2 v1 v2 va1 va2 v_ret z1 z2 z_ret,
  dst > 0 ->
  v1 > 0 -> v2 > 0 ->
  gamma_env mb bs ae le ->
  gamma_ptr_rels bs le (rb_rels rb) ->
  nth_expr_opt args p1 = Some a1 ->
  nth_expr_opt args p2 = Some a2 ->
  arg_int_var_opt ir a1 = Some v1 ->
  arg_int_var_opt ir a2 = Some v2 ->
  Maps.PTree.get (pos_of_z v1) le = Some va1 ->
  Maps.PTree.get (pos_of_z v2) le = Some va2 ->
  eval_int_repr ir va1 z1 ->
  eval_int_repr ir va2 z2 ->
  eval_int_repr ir v_ret z_ret ->
  z_ret = z1 + z2 + bias ->
  gamma_ptr_rels bs (Maps.PTree.set (pos_of_z dst) v_ret le)
    (apply_ret_lin ae rb dst args (Some (p1, p2, bias, ir))).
Proof.
  intros mb bs ae rb le dst args p1 p2 bias ir a1 a2 v1 v2 va1 va2 v_ret z1 z2 z_ret
         Hdst Hv1 Hv2 Hge Hgr Ea1 Ea2 Eu1 Eu2 Hp1 Hp2 He1 He2 Her Hsum r Hin.
  unfold apply_ret_lin in Hin; rewrite Ea1, Ea2, Eu1, Eu2 in Hin.
  destruct (negb (Z.eqb v1 dst) && negb (Z.eqb v2 dst)) eqn:Ene; [|contradiction].
  apply andb_true_iff in Ene; destruct Ene as [Hne1 Hne2].
  apply negb_true_iff, Z.eqb_neq in Hne1; apply negb_true_iff, Z.eqb_neq in Hne2.
  apply in_app_iff in Hin; destruct Hin as [[<- | []] | Hin].
  - (* PRAddDef *)
    simpl; repeat split; try lia.
    exists v_ret, va1, va2, z_ret, z1, z2; repeat split; try assumption.
    + rewrite Maps.PTree.gss; reflexivity.
    + rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hp1.
    + rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hp2.
  - apply in_app_iff in Hin; destruct Hin as [Hst | Hub].
    + destruct (av_bounds_for_repr ir (ae_get ae v2)) as [[lo2 hi2]|] eqn:Eb2; [|contradiction].
      assert (Hnt2 : ae_get ae v2 <> AVTop) by (intro H; rewrite H in Eb2; destruct ir; discriminate).
      destruct (Hge v2 Hv2 Hnt2) as [va2' [Hp2' Hg2]].
      rewrite Hp2 in Hp2'; injection Hp2' as <-.
      destruct (av_bounds_for_repr_sound mb bs ir _ _ lo2 hi2 Eb2 Hg2) as [z2' [He2' Hrng2]].
      assert (z2 = z2') by (eapply eval_int_repr_det; eassumption); subst z2'.
      destruct Hst as [<- | Hst2].
      * simpl; repeat split; try lia.
        exists va1, v_ret, z1, z_ret; repeat split; try assumption; try lia;
          [rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hp1 | rewrite Maps.PTree.gss; reflexivity].
      * apply in_flat_map in Hst2; destruct Hst2 as [r0 [Hin0 Hemit]].
        destruct r0 as [|x xir y yir d| | |]; try contradiction.
        destruct (Z.eqb y v1 && int_repr_eqb yir ir && negb (Z.eqb x dst)) eqn:Em; [|contradiction].
        repeat rewrite andb_true_iff in Em; destruct Em as [[Ey Eyir] Hnx].
        apply Z.eqb_eq in Ey; apply int_repr_eqb_eq in Eyir; apply negb_true_iff, Z.eqb_neq in Hnx; subst y yir.
        destruct Hemit as [<- | []].
        destruct (Hgr _ Hin0) as [Hx [_ [vx [vy [zx [zy [Hpx [Hpy [Hex [Hey Hd]]]]]]]]]].
        rewrite Hp1 in Hpy; injection Hpy as <-; assert (z1 = zy) by (eapply eval_int_repr_det; eassumption); subst zy.
        simpl; repeat split; try lia.
        exists vx, v_ret, zx, z_ret; repeat split; try assumption; try lia;
          [rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hpx | rewrite Maps.PTree.gss; reflexivity].
    + apply in_flat_map in Hub; destruct Hub as [r0 [Hin0 Hemit]].
      destruct r0 as [| |av air len lir a_v air2 sb| |]; try contradiction.
      destruct (int_repr_eqb air ir && int_repr_eqb lir ir && int_repr_eqb air2 ir &&
                Z.eqb a_v v1 && Z.eqb sb (-bias) && negb (Z.eqb len dst)) eqn:Em; [|contradiction].
      repeat rewrite andb_true_iff in Em; destruct Em as [[[[[E1 E2] E3] Ea] Esb] Hnel].
      apply int_repr_eqb_eq in E1; apply int_repr_eqb_eq in E2; apply int_repr_eqb_eq in E3;
      apply Z.eqb_eq in Ea; apply Z.eqb_eq in Esb; apply negb_true_iff, Z.eqb_neq in Hnel; subst air lir air2 a_v sb.
      destruct (rel_diff_ub (rb_rels rb) v2 ir av ir) as [d_va|] eqn:Edu; [|contradiction].
      destruct Hemit as [<- | []].
      destruct (Hgr _ Hin0) as [Hav_pos [Hlen_pos [_ [vav [vlen [va1' [zav [zlen [z1' [Hpav [Hplen [Hpa1 [Heav [Helen [He1' Hsub]]]]]]]]]]]]]]].
      rewrite Hp1 in Hpa1; injection Hpa1 as <-.
      assert (z1' = z1) by (eapply eval_int_repr_det; eassumption); subst z1'.
      pose proof (rel_diff_ub_sound bs le (rb_rels rb) v2 ir av ir d_va va2 vav z2 zav Hgr Edu Hp2 Hpav He2 Heav) as Hdiff.
      simpl; repeat split; try lia.
      exists v_ret, vlen, z_ret, zlen; repeat split; try assumption; try lia.
      * rewrite Maps.PTree.gss; reflexivity.
      * rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia); exact Hplen.
Qed.

Lemma btype_wide_int_repr_inj : forall t1 t2 ir,
  btype_wide_int_repr t1 = Some ir ->
  btype_wide_int_repr t2 = Some ir ->
  t1 = t2.
Proof.
  intros t1 t2 ir H1 H2.
  destruct t1 as [|sz1 sg1 v1|sg1 v1| | | | | |]; simpl in H1; try discriminate;
    try (destruct sz1, sg1, v1; try discriminate); try (destruct sg1, v1; try discriminate);
  destruct t2 as [|sz2 sg2 v2|sg2 v2| | | | | |]; simpl in H2; try discriminate;
    try (destruct sz2, sg2, v2; try discriminate); try (destruct sg2, v2; try discriminate);
  congruence.
Qed.

Lemma sem_cmp_negate_int : forall ge op ty ir v1 v2 vb m,
  is_cmp_binop op = true ->
  btype_wide_int_repr ty = Some ir ->
  ((exists n1 n2, v1 = Vint n1 /\ v2 = Vint n2) \/ (exists n1 n2, v1 = Vlong n1 /\ v2 = Vlong n2)) ->
  Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype ty) v2 (to_ctype ty) m = Some vb ->
  Cop.bool_val vb (to_ctype (BTint BI32 BSigned false)) m = Some false ->
  Cop.sem_binary_operation ge (to_clight_binop (negate_cmp_op op)) v1 (to_ctype ty) v2 (to_ctype ty) m = Some Vtrue.
Proof.
  intros ge op ty ir v1 v2 vb m Hcmp Hty Hvl Hsem Hbv.
  assert (Hbool_neg : forall (c : bool),
    Cop.bool_val (if c then Vtrue else Vfalse) (to_ctype (BTint BI32 BSigned false)) m = Some false ->
    c = false).
  { intros [|] H; [unfold Cop.bool_val, Cop.classify_bool in H; simpl in H; discriminate | reflexivity]. }
  destruct Hvl as [[n1 [n2 [-> ->]]] | [n1 [n2 [-> ->]]]];
  destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in Hty; try discriminate;
    try (destruct sz, sg, vol; try discriminate);
    try (destruct sg, vol; try discriminate);
  destruct op; simpl in Hcmp; try discriminate;
  cbn [negate_cmp_op to_clight_binop to_ctype to_intsize to_signedness to_attr] in *;
  cbv [Cop.sem_binary_operation Cop.sem_cmp Cop.classify_cmp Cop.sem_binarith
       Cop.classify_binarith Cop.binarith_type Cop.sem_cast Cop.classify_cast Ctypes.typeconv
       Ctypes.remove_attributes Ctypes.change_attributes] in *;
  change Archi.ptr64 with true in *; cbv beta iota in *;
  try discriminate;
  unfold Cop.cmp_ptr, Val.cmp, Val.cmpu, Val.cmpl, Val.cmplu, Val.of_optbool, Val.of_bool, option_map,
         Val.cmp_bool, Val.cmpu_bool, Val.cmpl_bool, Val.cmplu_bool in *;
  change Archi.ptr64 with true in *;
  cbv beta iota in Hsem |- *;
  injection Hsem as <-; apply Hbool_neg in Hbv;
  match goal with
  | |- Some (if ?c2 then _ else _) = Some Vtrue =>
      assert (Hneg : c2 = negb false) by
        (rewrite <- Hbv;
         first [ apply (Int.negate_cmp Ceq) | apply (Int.negate_cmp Cne)
               | apply (Int.negate_cmp Clt) | apply (Int.negate_cmp Cle)
               | apply (Int.negate_cmp Cgt) | apply (Int.negate_cmp Cge)
               | apply (Int.negate_cmpu Ceq) | apply (Int.negate_cmpu Cne)
               | apply (Int.negate_cmpu Clt) | apply (Int.negate_cmpu Cle)
               | apply (Int.negate_cmpu Cgt) | apply (Int.negate_cmpu Cge)
               | apply (Int64.negate_cmp Ceq) | apply (Int64.negate_cmp Cne)
               | apply (Int64.negate_cmp Clt) | apply (Int64.negate_cmp Cle)
               | apply (Int64.negate_cmp Cgt) | apply (Int64.negate_cmp Cge)
               | apply (Int64.negate_cmpu Ceq) | apply (Int64.negate_cmpu Cne)
               | apply (Int64.negate_cmpu Clt) | apply (Int64.negate_cmpu Cle)
               | apply (Int64.negate_cmpu Cgt) | apply (Int64.negate_cmpu Cge) ]);
      rewrite Hneg; reflexivity
  end.
Qed.

Lemma const_int_of_expr_btype : forall e ir k,
  const_int_of_expr e = Some (ir, k) ->
  btype_wide_int_repr (clight_typeof e) = Some ir.
Proof.
  intros e ir k Hc.
  destruct e; simpl in Hc; try discriminate;
  destruct ty as [|sz sg vol|sg vol| | | | | |]; simpl in Hc |- *; try discriminate;
    try (destruct sz, sg, vol; try discriminate);
    try (destruct sg, vol; try discriminate);
    destruct (_ && _); try discriminate; injection Hc as <- _; reflexivity.
Qed.

Lemma rel_transfer_branch_cmp_mismatch : forall ae_post rb op lhs rhs,
  (forall ir, btype_wide_int_repr (clight_typeof lhs) = Some ir ->
              btype_wide_int_repr (clight_typeof rhs) <> Some ir) ->
  rel_transfer_branch_cmp ae_post rb op lhs rhs = rel_transfer_branch_bool ae_post rb.
Proof.
  intros ae_post rb op lhs rhs Hmis.
  unfold rel_transfer_branch_cmp, rel_transfer_branch_bool; f_equal.
  destruct lhs; try reflexivity; simpl in Hmis.
  - destruct rhs; simpl in Hmis; cbv beta iota zeta;
    match goal with
    | |- context [Z.gtb ?t1 0 && Z.gtb ?t2 0 && btype_eqb ?ty1 ?ty2] =>
        destruct (Z.gtb t1 0 && Z.gtb t2 0 && btype_eqb ty1 ty2) eqn:Eb; [|reflexivity];
        repeat rewrite andb_true_iff in Eb; destruct Eb as [_ Hte]; apply btype_eqb_eq in Hte; subst ty2;
        destruct (btype_wide_int_repr ty1) as [ir1|] eqn:E1; [|reflexivity];
        exfalso; exact (Hmis ir1 eq_refl eq_refl)
    | |- context [const_int_of_expr ?e] =>
        destruct (btype_wide_int_repr ty) as [ir1|] eqn:E1; cbv beta iota; [|reflexivity];
        destruct (const_int_of_expr e) as [[kir k]|] eqn:Eci; cbv beta iota; [|reflexivity];
        pose proof (const_int_of_expr_btype _ _ _ Eci) as E2; simpl in E2;
        destruct (int_repr_eqb ir1 kir) eqn:Eeq;
        [apply int_repr_eqb_eq in Eeq; subst kir; exfalso; exact (Hmis ir1 eq_refl E2)
        |rewrite andb_false_r; reflexivity]
    end.
  - destruct op0; try reflexivity; destruct lhs1; try reflexivity; destruct lhs2; try reflexivity;
      destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try reflexivity; destruct sz1, sg1, vol1; try reflexivity;
      destruct ty1 as [|sz2 sg2 vol2| | | | | | |]; try reflexivity; destruct sz2, sg2, vol2; try reflexivity;
      destruct ty as [|sz3 sg3 vol3| | | | | | |]; try reflexivity; destruct sz3, sg3, vol3; try reflexivity.
    destruct (const_int_of_expr rhs) as [[kir k]|] eqn:Eci; [|reflexivity]; destruct kir; try reflexivity.
    exfalso; exact (Hmis IRI32 eq_refl (const_int_of_expr_btype _ _ _ Eci)).
  - destruct lhs; try reflexivity; destruct ty0 as [|sz1 sg1 vol1| | | | | | |]; try reflexivity;
      destruct sz1, vol1; try reflexivity; destruct ty as [|sz3 sg3 vol3| | | | | | |]; try reflexivity;
      destruct sz3, sg3, vol3; try reflexivity; destruct rhs; try reflexivity; destruct rhs; try reflexivity;
      destruct ty0 as [|sz2 sg2 vol2| | | | | | |]; try reflexivity; destruct sz2, vol2; try reflexivity;
      destruct ty as [|sz4 sg4 vol4| | | | | | |]; try reflexivity; destruct sz4, sg4, vol4; try reflexivity.
    exfalso; exact (Hmis IRI32 eq_refl eq_refl).
Qed.

Lemma rel_transfer_branch_cmp_bool_sound : forall ge e le m mb bs ae_pre ae_post rb op lhs rhs v1 v2 vb (b : bool),
  mem_bounds_ok bs m ->
  gamma_env mb bs ae_pre le ->
  gamma_env mb bs ae_post le ->
  gamma_rel_bundle bs le m rb ->
  is_cmp_binop op = true ->
  abs_expr_ub_free ae_pre lhs = true ->
  abs_expr_ub_free ae_pre rhs = true ->
  abs_int_binop_ub_free op (clight_typeof lhs) (clight_typeof rhs)
    (BTint BI32 BSigned false) (abs_eval_expr ae_pre lhs) (abs_eval_expr ae_pre rhs) = true ->
  Clight.eval_expr ge e le m (to_clight_expr lhs) v1 ->
  Clight.eval_expr ge e le m (to_clight_expr rhs) v2 ->
  Cop.sem_binary_operation ge (to_clight_binop op)
    v1 (to_ctype (clight_typeof lhs)) v2 (to_ctype (clight_typeof rhs)) m = Some vb ->
  Cop.bool_val vb (to_ctype (BTint BI32 BSigned false)) m = Some b ->
  gamma_rel_bundle bs le m (rel_transfer_branch_cmp ae_post rb (if b then op else negate_cmp_op op) lhs rhs).
Proof.
  intros ge e le m mb bs ae_pre ae_post rb op lhs rhs v1 v2 vb b Hmok Hgpre Hge Hrb Hcmp Hub1 Hub2 Hbo Hev1 Hev2 Hsem Hbv.
  destruct b.
  - eapply rel_transfer_branch_cmp_sound; eassumption.
  - assert (Hneg_cmp : is_cmp_binop (negate_cmp_op op) = true) by (destruct op; simpl in *; try discriminate; reflexivity).
    destruct (btype_wide_int_repr (clight_typeof lhs)) as [ir1|] eqn:Eir1;
    destruct (btype_wide_int_repr (clight_typeof rhs)) as [ir2|] eqn:Eir2.
    + destruct (int_repr_eqb ir1 ir2) eqn:Eeq.
      * apply int_repr_eqb_eq in Eeq; subst ir2.
        pose proof (btype_wide_int_repr_inj _ _ _ Eir1 Eir2) as Hteq.
        pose proof (abs_eval_expr_sound ge e le m mb bs ae_pre lhs v1 (proj1 Hmok) Hgpre Hub1 Hev1) as Hgv1.
        pose proof (abs_eval_expr_sound ge e le m mb bs ae_pre rhs v2 (proj1 Hmok) Hgpre Hub2 Hev2) as Hgv2.
        pose proof (abs_expr_ub_free_matches_btype ae_pre lhs Hub1) as Hmt1.
        pose proof (abs_expr_ub_free_matches_btype ae_pre rhs Hub2) as Hmt2.
        assert (Hvl : (exists n1 n2, v1 = Vint n1 /\ v2 = Vint n2) \/ (exists n1 n2, v1 = Vlong n1 /\ v2 = Vlong n2)).
        { unfold abs_int_binop_ub_free in Hbo; rewrite Hcmp in Hbo; rewrite <- Hteq in Hbo, Hmt2.
          destruct (clight_typeof lhs) as [|sz sg vol|sg vol| | | | | |]; simpl in Eir1; try discriminate;
            [destruct sz, sg, vol; try discriminate; simpl in Hbo, Hmt1, Hmt2;
             destruct (abs_eval_expr ae_pre lhs); simpl in Hmt1, Hgv1; try discriminate; try contradiction;
             destruct (abs_eval_expr ae_pre rhs); simpl in Hmt2, Hgv2; try discriminate; try contradiction;
             try (destruct op; simpl in Hcmp, Hbo; discriminate);
             destruct Hgv1 as [n1 [-> _]]; destruct Hgv2 as [n2 [-> _]]; left; exists n1, n2; split; reflexivity
            |destruct sg, vol; try discriminate; simpl in Hbo, Hmt1, Hmt2;
             destruct (abs_eval_expr ae_pre lhs); simpl in Hmt1, Hgv1; try discriminate; try contradiction;
             destruct (abs_eval_expr ae_pre rhs); simpl in Hmt2, Hgv2; try discriminate; try contradiction;
             try (destruct op; simpl in Hcmp, Hbo; discriminate);
             destruct Hgv1 as [n1 [-> _]]; destruct Hgv2 as [n2 [-> _]]; right; exists n1, n2; split; reflexivity]. }
        rewrite <- Hteq in Hsem.
        pose proof (sem_cmp_negate_int ge op (clight_typeof lhs) ir1 v1 v2 vb m
                      Hcmp Eir1 Hvl Hsem Hbv) as Hsem'.
        rewrite Hteq in Hsem' at 2.
        eapply rel_transfer_branch_cmp_sound; [exact Hmok | exact Hge | exact Hrb | exact Hneg_cmp | exact Hev1 | exact Hev2 | exact Hsem'|].
        unfold Cop.bool_val, Cop.classify_bool; simpl; reflexivity.
      * rewrite rel_transfer_branch_cmp_mismatch by (intros ir H1 H2; rewrite Eir1 in H1; rewrite Eir2 in H2; injection H1 as <-; injection H2 as <-; destruct ir2; discriminate).
        eapply rel_transfer_branch_bool_sound; eassumption.
    + rewrite rel_transfer_branch_cmp_mismatch by (intros ir _ H2; rewrite Eir2 in H2; discriminate).
      eapply rel_transfer_branch_bool_sound; eassumption.
    + rewrite rel_transfer_branch_cmp_mismatch by (intros ir H1 _; rewrite Eir1 in H1; discriminate).
      eapply rel_transfer_branch_bool_sound; eassumption.
    + rewrite rel_transfer_branch_cmp_mismatch by (intros ir H1 _; rewrite Eir1 in H1; discriminate).
      eapply rel_transfer_branch_bool_sound; eassumption.
Qed.

(* ========================================================================= *)
(* 3. Main inductive soundness and unified safety theorems                   *)
(* ========================================================================= *)

Lemma rel_transfer_branch_bool_cond_sound : forall ge e le m mb bs ae_post rb cond vc (b : bool),
  mem_bounds_ok bs m ->
  gamma_env mb bs ae_post le ->
  gamma_rel_bundle bs le m rb ->
  Clight.eval_expr ge e le m (to_clight_expr cond) vc ->
  Cop.bool_val vc (to_ctype (clight_typeof cond)) m = Some b ->
  gamma_rel_bundle bs le m (rel_transfer_branch_bool_cond ae_post rb cond b).
Proof.
  intros ge e le m mb bs ae_post rb cond vc b Hmok Hge Hrb Hevc Hbv.
  pose proof (rel_transfer_branch_bool_sound mb bs ae_post rb le m Hmok Hge Hrb)
    as [Hr [Hc [Hcb [Hca [Hcp [Hbi Hdb]]]]]].
  unfold rel_transfer_branch_bool_cond, gamma_rel_bundle; simpl.
  split; [exact Hr | split; [exact Hc | split; [exact Hcb | split; [|split; [exact Hcp | split; [exact Hbi | exact Hdb]]]]]].
  assert (Hca1 : gamma_cstr_aliases le m (mark_cstr_alias_nz cond b (rb_cals (rel_transfer_branch_bool ae_post rb)))).
  { unfold mark_cstr_alias_nz; destruct b; [|exact Hca].
    destruct cond; try exact Hca; destruct ty as [|sz sg vol| | | | | | |]; try exact Hca; destruct sz, vol; try exact Hca.
    intros a Hin; apply in_map_iff in Hin; destruct Hin as [a0 [<- Hin0]].
    destruct (Z.eqb (cba_tmp a0) tid) eqn:Et; [|exact (Hca a0 Hin0)].
    apply Z.eqb_eq in Et; destruct (Hca a0 Hin0) as [Htmp [Hptr [vt [zt [bp [op [vb [Hp1 [He1 [Hp2 [Hld [Himp _]]]]]]]]]]]].
    inversion Hevc; subst; try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with Hpt : Maps.PTree.get (pos_of_z _) le = Some vc |- _ =>
      rewrite Hp1 in Hpt; injection Hpt as <- end.
    cbn [clight_typeof to_ctype to_intsize to_signedness to_attr] in Hbv.
    unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv.
    destruct vt as [|nv| | | |]; try discriminate.
    destruct (Int.eq nv Int.zero) eqn:Ez; simpl in Hbv; try discriminate.
    pose proof (Int.eq_spec nv Int.zero) as Hne; rewrite Ez in Hne.
    split; [exact Htmp | split; [exact Hptr |]].
    exists (Vint nv), zt, bp, op, vb.
    split; [exact Hp1 | split; [exact He1 | split; [exact Hp2 | split; [exact Hld | split; [exact Himp |]]]]].
    intros _. destruct (cba_ir a0); simpl in He1; try contradiction; subst zt; intro Hz; apply Hne;
      first [rewrite <- (Int.repr_signed nv), Hz; reflexivity | rewrite <- (Int.repr_unsigned nv), Hz; reflexivity]. }
  unfold propagate_cstr_alias_nz; intros a Hin; apply in_map_iff in Hin; destruct Hin as [a0 [<- Hin0]].
  destruct (cba_nz a0) eqn:Enz; [exact (Hca1 a0 Hin0)|].
  destruct (cstr_known_non_nul _ _ _ _) eqn:Hkn; [|exact (Hca1 a0 Hin0)].
  destruct (Hca1 a0 Hin0) as [Htmp [Hptr [vt [zt [bp [op [vb [Hp1 [He1 [Hp2 [Hld [Himp _]]]]]]]]]]]].
  pose proof (cstr_known_non_nul_sound mb bs ae_post _ _ le m (cba_ptr a0) bp op Hge Hr Hca1 Hkn Hp2) as Hldne.
  split; [exact Htmp | split; [exact Hptr |]].
  exists vt, zt, bp, op, vb.
  split; [exact Hp1 | split; [exact He1 | split; [exact Hp2 | split; [exact Hld | split; [exact Himp |]]]]].
  intros _; apply (proj2 Himp); intro Hvb; subst vb; exact (Hldne Hld).
Qed.

Definition cfg_has_no_alloc (f : cfg_func) : Prop :=
  forall nd, In nd (cg_nodes f) ->
    match cn_instr nd with
    | CIAlloc _ _ _ _ _ => False
    | _ => True
    end.

Lemma check_cfg_fixpoint_rel_inductive_gen :
  forall (allow_alloc : bool) fe ge e f init_st plans callees inv mb bs le0 m0 pc le m,
    mb_injective mb ->
    check_cfg_fixpoint_rel f init_st plans callees inv = VOk tt ->
    gamma_rel_state mb bs m0 le0 init_st ->
    mem_bounds_ok bs m0 ->
    (allow_alloc = false -> cfg_has_no_alloc f) ->
    (allow_alloc = true -> temp_env_valid_blocks m0 le0 /\ mem_ptrs_valid m0) ->
    cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
    exists mb' bs' st,
      mb_injective mb' /\
      rel_inv_lookup inv pc = Some st /\
      gamma_rel_state mb' bs' m le st /\
      mem_bounds_ok bs' m /\
      (allow_alloc = true -> temp_env_valid_blocks m le /\ mem_ptrs_valid m) /\
      (allow_alloc = false -> mb' = mb /\ bs' = bs).
Proof.
  intros allow_alloc fe ge e f init_st plans callees inv mb bs le0 m0 pc le m
         Hinj Hchk Hg0 Hm0 Hnoalloc Hvbmv0 Hreach.
  unfold check_cfg_fixpoint_rel in Hchk.
  destruct (rel_inv_slots_supported inv &&
            ae_le (cg_entry_env f) (rs_env init_st) &&
            ae_le (rs_env init_st) (cg_entry_env f)) eqn:Hsup_all; [|discriminate].
  repeat rewrite andb_true_iff in Hsup_all; destruct Hsup_all as [[Hinv_sup _] _].
  unfold vbind in Hchk.
  destruct (check_rel_edge inv init_st (cg_entry f)) as [[]|] eqn:Hent; [|discriminate].
  remember (cg_entry f, le0, m0) as s0 eqn:Hs0.
  remember (pc, le, m) as s1 eqn:Hs1.
  revert pc le m Hs1.
  induction Hreach as [| sa sb Hreach IH Hstep]; intros pc le m Hs1.
  - subst s0; injection Hs1 as <- <- <-.
    destruct (check_rel_edge_sound mb bs inv _ _ _ _ Hent Hg0) as [st [Elu Hgst]].
    exists mb, bs, st; split; [exact Hinj | split; [exact Elu | split; [exact Hgst | split; [exact Hm0 | split; [exact Hvbmv0 | intros _; split; reflexivity]]]]].
  - destruct sa as [[pc1 le1] m1].
    destruct (IH pc1 le1 m1 eq_refl) as [mb1 [bs1 [st1 [Hinj1 [Elu1 [[Hg1 [Hfs1 [Hrb1 Hdl1]]] [Hm1 [Hvbmv1 Hna1]]]]]]]].
    pose proof (rel_inv_slots_supported_lookup inv pc1 st1 Hinv_sup Elu1) as Hfs1_sup.
    subst sb; inversion Hstep; subst;
      try (match goal with Hin : In (mk_cfg_node _ _) (cg_nodes f) |- _ =>
             pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd;
             unfold check_cfg_node_rel in Hnd; simpl in Hnd; rewrite Elu1 in Hnd end).
    + (* CISkip *)
      destruct (check_rel_edge_sound mb1 bs1 inv st1 pc le m Hnd (conj Hg1 (conj Hfs1 (conj Hrb1 Hdl1)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CISet *)
      cbv zeta in Hnd.
      destruct (Z.gtb dst 0 && rel_expr_ub_ok (rs_env st1) (rs_rel st1) rhs) eqn:Hgd; [|discriminate].
      apply andb_true_iff in Hgd; destruct Hgd as [Hpos Hub]; apply Z.gtb_gt in Hpos.
      match goal with
      | Hex : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSSet dst rhs)) _ _ _ _ |- _ =>
          inversion Hex; subst
      end.
      assert (Hg_set : gamma_env mb1 bs1 (ae_set (rs_env st1) dst (rel_expr_eval_av (rs_env st1) (rs_rel st1) rhs))
                         (Maps.PTree.set (pos_of_z dst) v le1)).
      { apply gamma_env_set; [exact Hg1 | exact Hpos|].
        eapply rel_eval_expr_sound; [exact Hm1 | exact Hg1 | exact (proj1 Hrb1) | exact (proj1 (proj2 Hrb1)) | exact (proj1 (proj2 (proj2 (proj2 Hrb1)))) | exact Hub | eassumption]. }
      pose proof (clear_flow_alias_sound mb1 bs1 m le1 dst v (rs_slots st1) Hpos Hfs1) as Hfs_set.
      pose proof (rel_transfer_set_sound ge e le1 m mb1 bs1 (rs_env st1) (rs_rel st1) dst rhs v
                    Hm1 Hpos Hg1 Hrb1 ltac:(assumption)) as Hrb_set.
      pose proof (dlist_transfer_set_sound ge e le1 m bs1 (rs_dl st1) dst rhs v
                    Hpos Hdl1 ltac:(assumption)) as Hdl_set.
      assert (Hvbmv2 : allow_alloc = true -> temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) v le1) /\ mem_ptrs_valid m).
      { intro Ha; destruct (Hvbmv1 Ha) as [Hvb1 Hmv1]; split; [|exact Hmv1].
        apply temp_env_valid_blocks_set; [exact Hvb1 | exact Hpos|].
        intros b0 o0 ->; eapply eval_expr_pure_temp_valid_block;
          [exact Hvb1 | eapply rel_expr_ub_ok_pure_temp; exact Hub | eassumption]. }
      destruct (check_rel_edge_sound mb1 bs1 inv _ pc _ _ Hnd
                  (conj Hg_set (conj Hfs_set (conj Hrb_set Hdl_set)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv2 | exact Hna1]]]]].
    + (* CIBranchLt true *)
      cbv zeta in Hnd.
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get (rs_env st1) vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]; apply Z.gtb_gt in Hpos.
      unfold vbind in Hnd.
      destruct (check_rel_edge inv _ pc) as [[]|] eqn:Et; [|discriminate].
      assert (Hgpost : gamma_env mb1 bs1 (ae_set (rs_env st1) vid (refine_lt_true (ae_get (rs_env st1) vid) bound)) le).
      { eapply gamma_env_refine_existing; [exact Hpos | exact Hg1 | eassumption |].
        destruct (ae_get (rs_env st1) vid) eqn:Ev; simpl in Hsafe; try discriminate.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]]; rewrite Ev in Hgv.
          destruct Hgv as [n0 [Hv0 Hrn]].
          match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
          inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
          unfold refine_lt_true; destruct (Z.leb lo (Z.min hi (bound - 1))) eqn:Er; simpl;
            [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia]. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le _ (rs_slots st1) Hgpost Hfs1) as Hfs_post.
      destruct (check_rel_edge_sound mb1 bs1 inv _ pc _ _ Et
                  (conj Hgpost (conj Hfs_post (conj Hrb1 Hdl1)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CIBranchLt false *)
      cbv zeta in Hnd.
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get (rs_env st1) vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]; apply Z.gtb_gt in Hpos.
      unfold vbind in Hnd.
      destruct (check_rel_edge inv _ t_next) as [[]|] eqn:Et; [|discriminate].
      assert (Hgpost : gamma_env mb1 bs1 (ae_set (rs_env st1) vid (refine_lt_false (ae_get (rs_env st1) vid) bound)) le).
      { eapply gamma_env_refine_existing; [exact Hpos | exact Hg1 | eassumption |].
        destruct (ae_get (rs_env st1) vid) eqn:Ev; simpl in Hsafe; try discriminate.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]]; rewrite Ev in Hgv.
          destruct Hgv as [n0 [Hv0 Hrn]].
          match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
          inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
          unfold refine_lt_false; destruct (Z.leb (Z.max lo bound) hi) eqn:Er; simpl;
            [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia]. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le _ (rs_slots st1) Hgpost Hfs1) as Hfs_post.
      destruct (check_rel_edge_sound mb1 bs1 inv _ pc _ _ Hnd
                  (conj Hgpost (conj Hfs_post (conj Hrb1 Hdl1)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CIBranchCmp *)
      cbv zeta in Hnd.
      destruct (is_cmp_binop op && abs_expr_ub_free (rs_env st1) lhs && abs_expr_ub_free (rs_env st1) rhs &&
                abs_int_binop_ub_free op (clight_typeof lhs) (clight_typeof rhs)
                  (BTint BI32 BSigned false) (abs_eval_expr (rs_env st1) lhs) (abs_eval_expr (rs_env st1) rhs)) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[Hcmp Hub1] Hub2] Hbo].
      set (can_ref := rel_branch_cmp_can_refine (rs_env st1) lhs rhs) in *.
      set (op' := if b then op else negate_cmp_op op) in *.
      set (ae_post := if can_ref then refine_env_cmp (rs_env st1) op' lhs rhs else rs_env st1) in *.
      set (rb_post := rel_transfer_branch_cmp ae_post (rs_rel st1) op' lhs rhs) in *.
      set (dl_post := dlist_transfer_branch_cmp (rs_dl st1) op lhs rhs b) in *.
      assert (Hged : check_rel_edge inv
                       (mk_rel_state ae_post (refine_flow_slots_from_env ae_post (rs_slots st1)) rb_post dl_post)
                       (if b then t_next else f_next) = VOk tt).
      { unfold ae_post, rb_post, dl_post, op'; unfold vbind in Hnd;
        destruct (check_rel_edge inv _ t_next) as [[]|] eqn:Et; try discriminate;
        destruct b; assumption. }
      assert (Hgpost : gamma_env mb1 bs1 ae_post le).
      { unfold ae_post; destruct can_ref eqn:Ecr; [|exact Hg1].
        unfold can_ref, rel_branch_cmp_can_refine in Ecr; repeat rewrite andb_true_iff in Ecr; destruct Ecr as [[Hteq Hint] Hsm].
        apply btype_eqb_eq in Hteq.
        pose proof (abs_eval_expr_sound ge e le m mb1 bs1 (rs_env st1) lhs v1 (proj1 Hm1) Hg1 Hub1 ltac:(assumption)) as Hgv1.
        pose proof (abs_eval_expr_sound ge e le m mb1 bs1 (rs_env st1) rhs v2 (proj1 Hm1) Hg1 Hub2 ltac:(assumption)) as Hgv2.
        pose proof (abs_expr_ub_free_matches_btype (rs_env st1) lhs Hub1) as Hmt1.
        pose proof (abs_expr_ub_free_matches_btype (rs_env st1) rhs Hub2) as Hmt2.
        rewrite <- Hteq in Hmt2.
        assert (Hsem' : Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype (clight_typeof lhs)) v2 (to_ctype (clight_typeof lhs)) m = Some vb)
          by (rewrite Hteq at 2; assumption).
        assert (Hsmall : match clight_typeof lhs with
                         | BTint (BI8 | BI16 | BIBool) _ false =>
                             (match abs_eval_expr (rs_env st1) lhs with AVUInt _ h1 => h1 <= i32_max | _ => True end) /\
                             (match abs_eval_expr (rs_env st1) rhs with AVUInt _ h2 => h2 <= i32_max | _ => True end)
                         | _ => True
                         end).
        { destruct (clight_typeof lhs) as [|sz0 sg0 vf0| | | | | | |]; try exact I;
          destruct sz0, vf0; try exact I;
          apply andb_true_iff in Hsm; destruct Hsm as [Hs1 Hs2];
          (split; [destruct (abs_eval_expr (rs_env st1) lhs); try exact I; apply Z.leb_le; exact Hs1
                  | destruct (abs_eval_expr (rs_env st1) rhs); try exact I; apply Z.leb_le; exact Hs2]). }
        pose proof (cmp_sem_to_bool_val ge op (clight_typeof lhs) v1 v2 vb m b mb1 bs1
                      (abs_eval_expr (rs_env st1) lhs) (abs_eval_expr (rs_env st1) rhs)
                      Hcmp Hint Hsmall Hmt1 Hmt2 Hgv1 Hgv2 Hsem' ltac:(assumption)) as [Hr1 Hr2].
        unfold refine_env_cmp.
        assert (Hge1 : gamma_env mb1 bs1
                         (match lhs with
                          | KETemp tid _ => if Z.gtb tid 0 then ae_set (rs_env st1) tid (refine_av_cmp op' (abs_eval_expr (rs_env st1) lhs) (abs_eval_expr (rs_env st1) rhs)) else rs_env st1
                          | _ => rs_env st1 end) le).
        { destruct lhs; try exact Hg1; destruct (Z.gtb tid 0) eqn:Ep; [|exact Hg1]; apply Z.gtb_gt in Ep.
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) v1 |- _ =>
            inversion H; subst; [| match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end] end.
          eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption | exact Hr1]. }
        destruct rhs; try exact Hge1; destruct (Z.gtb tid 0) eqn:Ep; [|exact Hge1]; apply Z.gtb_gt in Ep.
        match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) v2 |- _ =>
          inversion H; subst; [| match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end] end.
        eapply gamma_env_refine_existing; [lia | exact Hge1 | eassumption | exact Hr2]. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le ae_post (rs_slots st1) Hgpost Hfs1) as Hfs_post.
      pose proof (rel_transfer_branch_cmp_bool_sound ge e le m mb1 bs1 (rs_env st1) ae_post (rs_rel st1) op lhs rhs v1 v2 vb b
                    Hm1 Hg1 Hgpost Hrb1 Hcmp Hub1 Hub2 Hbo ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hrb_post.
      pose proof (dlist_transfer_branch_cmp_sound ge e le m bs1 (rs_dl st1) op lhs rhs v1 v2 vb b
                    Hdl1 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hdl_post.
      destruct (check_rel_edge_sound mb1 bs1 inv _ _ le m Hged
                  (conj Hgpost (conj Hfs_post (conj Hrb_post Hdl_post)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CIBranchBool *)
      cbv zeta in Hnd.
      destruct (rel_expr_ub_ok (rs_env st1) (rs_rel st1) cond &&
                rel_cond_bool_typed (rs_env st1) (rs_rel st1) cond) eqn:Hgd; [|discriminate].
      apply andb_true_iff in Hgd; destruct Hgd as [Hubc Htyc].
      pose proof (rel_eval_expr_sound ge e le m mb1 bs1 (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) cond vc
                    Hm1 Hg1 (proj1 Hrb1) (proj1 (proj2 Hrb1)) (proj1 (proj2 (proj2 (proj2 Hrb1)))) Hubc ltac:(assumption)) as Hgvc.
      set (ae_post := rel_branch_bool_env (rs_env st1) cond b) in *.
      assert (Hgpost : gamma_env mb1 bs1 ae_post le).
      { unfold ae_post, rel_branch_bool_env; unfold rel_cond_bool_typed, rel_expr_eval_av in Htyc.
        destruct cond; try exact Hg1.
        destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try exact Hg1.
        - destruct sg, vol; try exact Hg1;
          destruct (Z.gtb tid 0) eqn:Ep; try exact Hg1;
          match type of Hgvc with gamma_val _ _ (rel_eval_expr _ _ _ _ ?e) _ =>
            assert (Hrel_eq : rel_eval_expr (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) e = ae_get (rs_env st1) tid)
              by (unfold rel_eval_expr; unfold rel_expr_ub_ok, rel_expr_ub_free in Hubc; cbn [orb] in Hubc; rewrite orb_false_r in Hubc; rewrite Hubc; simpl; rewrite Ep; reflexivity)
          end;
          rewrite Hrel_eq in Hgvc, Htyc; apply Z.gtb_gt in Ep;
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) vc |- _ =>
            inversion H; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end) end;
          simpl in Htyc, Hgvc;
          destruct (ae_get (rs_env st1) tid) as [|lo hi|lo hi| | | | | | | | | | |]; simpl in Htyc, Hgvc;
          try contradiction; try discriminate;
          destruct Hgvc as [n [-> Hn]];
          match goal with Hbv : Cop.bool_val (Vint n) _ m = Some b |- _ =>
            cbn [to_ctype to_intsize to_signedness to_attr] in Hbv;
            unfold Cop.bool_val, Cop.classify_bool in Hbv; destruct sz; simpl in Hbv; injection Hbv as <-
          end;
          destruct (Int.eq n Int.zero) eqn:Ez; cbn [negb refine_av_cmp];
          pose proof (Int.eq_spec n Int.zero) as Hsp; rewrite Ez in Hsp;
          eapply gamma_env_refine_existing; try lia; try exact Hg1; try eassumption;
          try (subst; try change (Int.signed Int.zero) with 0 in *; try change (Int.unsigned Int.zero) with 0 in *;
               destruct (refine_itv_cmp_sound BEq 0 0 lo hi 0 0 Hn ltac:(lia) eq_refl) as [l' [h' [Hr Hb']]];
               rewrite Hr; exists Int.zero; split; [reflexivity | try change (Int.signed Int.zero) with 0; try change (Int.unsigned Int.zero) with 0; exact Hb']);
          try (assert (Hnz_s : Int.signed n <> 0) by (intro H0; apply Hsp; rewrite <- (Int.repr_signed n), H0; reflexivity);
               destruct (refine_itv_cmp_sound BNe (Int.signed n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_s) as [l' [h' [Hr Hb']]];
               rewrite Hr; exists n; split; [reflexivity | exact Hb']);
          try (assert (Hnz_u : Int.unsigned n <> 0) by (intro H0; apply Hsp; rewrite <- (Int.repr_unsigned n), H0; reflexivity);
               destruct (refine_itv_cmp_sound BNe (Int.unsigned n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_u) as [l' [h' [Hr Hb']]];
               rewrite Hr; exists n; split; [reflexivity | exact Hb']).
        - destruct sg, vol; try exact Hg1;
          destruct (Z.gtb tid 0) eqn:Ep; try exact Hg1;
          match type of Hgvc with gamma_val _ _ (rel_eval_expr _ _ _ _ ?e) _ =>
            assert (Hrel_eq : rel_eval_expr (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) e = ae_get (rs_env st1) tid)
              by (unfold rel_eval_expr; unfold rel_expr_ub_ok, rel_expr_ub_free in Hubc; cbn [orb] in Hubc; rewrite orb_false_r in Hubc; rewrite Hubc; simpl; rewrite Ep; reflexivity)
          end;
          rewrite Hrel_eq in Hgvc, Htyc; apply Z.gtb_gt in Ep;
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) vc |- _ =>
            inversion H; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end) end;
          simpl in Htyc, Hgvc;
          destruct (ae_get (rs_env st1) tid) as [| | |lo hi|lo hi| | | | | | | | |]; simpl in Htyc, Hgvc;
          try contradiction; try discriminate;
          destruct Hgvc as [n [-> Hn]];
          match goal with Hbv : Cop.bool_val (Vlong n) _ m = Some b |- _ =>
            cbn [to_ctype to_signedness to_attr] in Hbv;
            unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; injection Hbv as <-
          end;
          destruct (Int64.eq n Int64.zero) eqn:Ez; cbn [negb refine_av_cmp];
          pose proof (Int64.eq_spec n Int64.zero) as Hsp; rewrite Ez in Hsp;
          eapply gamma_env_refine_existing; try lia; try exact Hg1; try eassumption;
          try (subst; try change (Int64.signed Int64.zero) with 0 in *; try change (Int64.unsigned Int64.zero) with 0 in *;
               destruct (refine_itv_cmp_sound BEq 0 0 lo hi 0 0 Hn ltac:(lia) eq_refl) as [l' [h' [Hr Hb']]];
               rewrite Hr; exists Int64.zero; split; [reflexivity | try change (Int64.signed Int64.zero) with 0; try change (Int64.unsigned Int64.zero) with 0; exact Hb']);
          try (assert (Hnz_s : Int64.signed n <> 0) by (intro H0; apply Hsp; rewrite <- (Int64.repr_signed n), H0; reflexivity);
               destruct (refine_itv_cmp_sound BNe (Int64.signed n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_s) as [l' [h' [Hr Hb']]];
               rewrite Hr; exists n; split; [reflexivity | exact Hb']);
          try (assert (Hnz_u : Int64.unsigned n <> 0) by (intro H0; apply Hsp; rewrite <- (Int64.repr_unsigned n), H0; reflexivity);
               destruct (refine_itv_cmp_sound BNe (Int64.unsigned n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_u) as [l' [h' [Hr Hb']]];
               rewrite Hr; exists n; split; [reflexivity | exact Hb']).
        - destruct vol; try exact Hg1;
          destruct (Z.gtb tid 0) eqn:Ep; try exact Hg1;
          match type of Hgvc with gamma_val _ _ (rel_eval_expr _ _ _ _ ?e) _ =>
            assert (Hrel_eq : rel_eval_expr (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) e = ae_get (rs_env st1) tid)
              by (unfold rel_eval_expr; unfold rel_expr_ub_ok, rel_expr_ub_free in Hubc; cbn [orb] in Hubc; rewrite orb_false_r in Hubc; rewrite Hubc; simpl; rewrite Ep; reflexivity)
          end;
          rewrite Hrel_eq in Hgvc; apply Z.gtb_gt in Ep;
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) vc |- _ =>
            inversion H; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end) end;
          eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption | eapply refine_ptr_bool_sound; eassumption]. }
      assert (Hged : check_rel_edge inv
                       (mk_rel_state ae_post (refine_flow_slots_from_env ae_post (rs_slots st1))
                                     (rel_transfer_branch_bool_cond ae_post (rs_rel st1) cond b) (rs_dl st1))
                       (if b then t_next else f_next) = VOk tt).
      { unfold ae_post; unfold vbind in Hnd;
        destruct (check_rel_edge inv _ t_next) as [[]|] eqn:Et; try discriminate;
        destruct b; assumption. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le ae_post (rs_slots st1) Hgpost Hfs1) as Hfs_post.
      pose proof (rel_transfer_branch_bool_cond_sound ge e le m mb1 bs1 ae_post (rs_rel st1) cond vc b Hm1 Hgpost Hrb1 ltac:(assumption) ltac:(assumption)) as Hrb_post.
      destruct (check_rel_edge_sound mb1 bs1 inv _ _ le m Hged
                  (conj Hgpost (conj Hfs_post (conj Hrb_post Hdl1)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CISwitch *)
      cbv zeta in Hnd.
      destruct (abs_expr_ub_free (rs_env st1) scrut &&
                match clight_typeof scrut, abs_eval_expr (rs_env st1) scrut with
                | BTint _ BSigned false, v => av_is_i32_safe v
                | BTint _ BUnsigned false, v => av_is_u32_safe v
                | BTlong BSigned false, v => av_is_i64_safe v
                | BTlong BUnsigned false, v => av_is_u64_safe v
                | _, _ => false
                end) eqn:Hgd; [|discriminate].
      unfold vbind in Hnd.
      destruct (check_rel_switch_cases inv st1 scrut cases) as [[]|] eqn:Ecs; [|discriminate].
      destruct (check_rel_switch_sound ge e le m mb1 bs1 inv st1 scrut cases default_pc vs k
                  (conj Hg1 (conj Hfs1 (conj Hrb1 Hdl1))) ltac:(assumption) ltac:(assumption) Ecs Hnd) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CIBoundsCheck *)
      cbv zeta in Hnd.
      destruct (Z.gtb pvar 0 && _) eqn:Hgd; [|discriminate].
      destruct (check_rel_edge_sound mb1 bs1 inv st1 pc le m Hnd (conj Hg1 (conj Hfs1 (conj Hrb1 Hdl1)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
    + (* CILoad *)
      cbv zeta in Hnd.
      destruct (Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
                rel_expr_ub_ok (rs_env st1) (rs_rel st1) ptr &&
                match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
                rel_ptr_access_ok (rs_env st1) (rs_rel st1) (rs_dl st1) ptr elem_ty) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[Hpos Hsup] Hub] _] _].
      apply Z.gtb_gt in Hpos.
      pose proof (rel_eval_expr_sound ge e le1 m mb1 bs1 (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) ptr (Vptr b ofs)
                    Hm1 Hg1 (proj1 Hrb1) (proj1 (proj2 Hrb1)) (proj1 (proj2 (proj2 (proj2 Hrb1)))) Hub ltac:(assumption)) as Hgp.
      pose proof (dlist_transfer_load_sound ge e le1 m bs1 (rs_dl st1) dst ptr elem_ty b ofs vl
                    Hpos Hdl1 ltac:(assumption) ltac:(assumption)) as Hdl_set.
      pose proof (rel_load_result_av_sound ge e le1 m mb1 bs1 (rs_slots st1) (rs_dl st1)
                    (dlist_transfer_load (rs_dl st1) dst ptr elem_ty) dst
                    (rel_expr_eval_av (rs_env st1) (rs_rel st1) ptr) ptr elem_ty b ofs vl
                    Hpos Hsup Hfs1 Hdl1 Hdl_set Hgp ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hgvl.
      pose proof (gamma_env_set mb1 bs1 (rs_env st1) le1 dst _ vl Hg1 Hpos Hgvl) as Hg_set.
      pose proof (record_flow_load_alias_sound mb1 bs1 m le1 dst (rel_expr_eval_av (rs_env st1) (rs_rel st1) ptr) elem_ty b ofs vl (rs_slots st1)
                    Hpos Hfs1 Hgp ltac:(assumption)) as Hfs_set.
      pose proof (rel_transfer_load_sound ge e le1 m mb1 bs1 (rs_env st1) (rs_rel st1) dst ptr elem_ty b ofs vl
                    Hm1 Hpos Hg1 Hrb1 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hrb_set.
      assert (Hvbmv2 : allow_alloc = true -> temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) vl le1) /\ mem_ptrs_valid m).
      { intro Ha; destruct (Hvbmv1 Ha) as [Hvb1 Hmv1]; split; [|exact Hmv1].
        apply temp_env_valid_blocks_set; [exact Hvb1 | exact Hpos|].
        intros b' o' ->; eapply mem_ptrs_valid_load; [exact Hmv1 | eassumption]. }
      destruct (check_rel_edge_sound mb1 bs1 inv _ pc _ _ Hnd
                  (conj Hg_set (conj Hfs_set (conj Hrb_set Hdl_set)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv2 | exact Hna1]]]]].
    + (* CIStore *)
      cbv zeta in Hnd.
      destruct (is_supported_mem_btype elem_ty &&
                rel_expr_ub_ok (rs_env st1) (rs_rel st1) ptr &&
                rel_expr_ub_ok (rs_env st1) (rs_rel st1) rhs &&
                match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
                rel_ptr_access_ok (rs_env st1) (rs_rel st1) (rs_dl st1) ptr elem_ty &&
                av_le (rel_expr_eval_av (rs_env st1) (rs_rel st1) rhs) (av_of_loaded_btype elem_ty)) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[[Hsup Hubp] Hubr] _] _] _].
      pose proof (rel_eval_expr_sound ge e le m1 mb1 bs1 (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) ptr (Vptr b ofs)
                    Hm1 Hg1 (proj1 Hrb1) (proj1 (proj2 Hrb1)) (proj1 (proj2 (proj2 (proj2 Hrb1)))) Hubp ltac:(assumption)) as Hgp.
      pose proof (rel_eval_expr_sound ge e le m1 mb1 bs1 (rs_env st1) (rb_rels (rs_rel st1)) (rb_cstrs (rs_rel st1)) (rb_cals (rs_rel st1)) rhs v_wr
                    Hm1 Hg1 (proj1 Hrb1) (proj1 (proj2 Hrb1)) (proj1 (proj2 (proj2 (proj2 Hrb1)))) Hubr ltac:(assumption)) as Hgr.
      pose proof (rel_transfer_store_sound ge e le m1 mb1 bs1 (rs_env st1) (rs_rel st1) ptr rhs elem_ty b ofs v_wr m
                    Hm1 Hg1 Hrb1 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hrb'.
      assert (Hm' : mem_bounds_ok bs1 m).
      { destruct Hm1 as [Hbmax Hperm]; split; [exact Hbmax | intros b0 o0 Ho0; eapply Mem.perm_store_1; [eassumption | apply Hperm; exact Ho0]]. }
      assert (Hvbmv2 : allow_alloc = true -> temp_env_valid_blocks m le /\ mem_ptrs_valid m).
      { intro Ha; destruct (Hvbmv1 Ha) as [Hvb1 Hmv1]; split.
        - eapply temp_env_valid_blocks_store; eauto.
        - eapply mem_ptrs_valid_store; [exact Hmv1 | | eassumption].
          intros b' o' ->; eapply eval_expr_pure_temp_valid_block;
            [exact Hvb1 | eapply rel_expr_ub_ok_pure_temp; exact Hubr | eassumption]. }
      destruct (dlist_transfer_store (rs_dl st1) ptr rhs elem_ty) as [dls'|] eqn:Edls.
      * destruct (dlist_transfer_store_sound ge e le m1 bs1 (rs_dl st1) ptr rhs elem_ty b ofs v_wr m dls'
                    Hdl1 ltac:(assumption) ltac:(assumption) ltac:(assumption) Edls) as [Hdl' Hfrm_disj].
        destruct (store_in_frame (rs_dl st1) ptr elem_ty || dlist_is_raw_only (rs_dl st1)) eqn:Esf.
        -- pose proof (update_flow_slots_by_store_sound mb1 bs1 m1 m le (rs_slots st1)
                         (rel_expr_eval_av (rs_env st1) (rs_rel st1) ptr) (rel_expr_eval_av (rs_env st1) (rs_rel st1) rhs)
                         elem_ty b ofs v_wr Hinj1 Hsup Hfs1_sup Hfs1 Hgp Hgr ltac:(assumption)) as Hfs'.
           destruct (check_rel_edge_sound mb1 bs1 inv _ pc le m Hnd
                       (conj Hg1 (conj Hfs' (conj Hrb' Hdl')))) as [st [Elu Hgst]].
           exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm' | split; [exact Hvbmv2 | exact Hna1]]]]].
        -- apply orb_false_iff in Esf; destruct Esf as [Esf _].
           pose proof (preserve_frame_slots_sound mb1 bs1 m1 m le (rs_env st1) (rs_dl st1) (rs_slots st1)
                         (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) v_wr
                         Hg1 Hfs1 Hfs1_sup Hdl1 ltac:(assumption) (Hfrm_disj Esf)) as Hfs'.
           destruct (check_rel_edge_sound mb1 bs1 inv _ pc le m Hnd
                       (conj Hg1 (conj Hfs' (conj Hrb' Hdl')))) as [st [Elu Hgst]].
           exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm' | split; [exact Hvbmv2 | exact Hna1]]]]].
      * pose proof (update_flow_slots_by_store_sound mb1 bs1 m1 m le (rs_slots st1)
                      (rel_expr_eval_av (rs_env st1) (rs_rel st1) ptr) (rel_expr_eval_av (rs_env st1) (rs_rel st1) rhs)
                      elem_ty b ofs v_wr Hinj1 Hsup Hfs1_sup Hfs1 Hgp Hgr ltac:(assumption)) as Hfs'.
        assert (Hdl_emp : gamma_dlist_state bs1 le m empty_dlist_state).
        { exists (mk_dlist_world nil nil nil); unfold gamma_dlist_world, world_disj_ok; simpl;
          repeat split; try constructor; try (intros; contradiction); try exact I. }
        destruct (check_rel_edge_sound mb1 bs1 inv _ pc le m Hnd
                    (conj Hg1 (conj Hfs' (conj Hrb' Hdl_emp)))) as [st [Elu Hgst]].
        exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm' | split; [exact Hvbmv2 | exact Hna1]]]]].
    + (* CIAlloc *)
      destruct allow_alloc.
      * destruct (Hvbmv1 eq_refl) as [Hvb1 Hmv1].
        cbv zeta in Hnd.
        repeat match goal with H : context [if ?c then _ else VErr _] |- _ => destruct c eqn:Hgd; [|discriminate] end.
        repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[Hvid Hbsz] Hal] Hmax] Hfr].
        apply Z.gtb_gt in Hvid; apply Z.ltb_lt in Hbsz; apply Z.ltb_lt in Hal; apply Z.leb_le in Hmax.
        set (live := ae_used_bases (rs_env st1) var_id ++ flow_slots_used_bases (rs_slots st1)).
        assert (Hfresh : base_id > 0 -> ~ In base_id live).
        { intro Hbp; rewrite (proj2 (Z.gtb_gt _ _) Hbp) in Hfr; simpl in Hfr.
          apply andb_true_iff in Hfr; destruct Hfr as [Hfa Hfs].
          intro Hinl; apply in_app_iff in Hinl; destruct Hinl as [Hinl1 | Hinl2];
            [exact (ae_base_fresh_not_in_used _ _ _ Hfa Hinl1) | exact (flow_slots_base_fresh_not_in_used _ _ Hfs Hinl2)]. }
        assert (Hne_live : forall bid, In bid live -> fst (mb1 bid) <> b_new).
        { intros bid Hinl Heq; apply in_app_iff in Hinl; destruct Hinl as [Hinl1 | Hinl2].
          - unfold ae_used_bases in Hinl1; apply in_flat_map in Hinl1; destruct Hinl1 as [[k _] [_ Hk]].
            destruct (Z.leb k 0) eqn:Ek0; [contradiction|]; destruct (Z.eqb k var_id) eqn:Ekv; [contradiction|].
            apply Z.leb_gt in Ek0; destruct (ae_get (rs_env st1) k) eqn:Eg; simpl in Hk; try contradiction.
            destruct Hk as [<- | []].
            destruct (Hg1 k ltac:(lia) ltac:(rewrite Eg; discriminate)) as [v0 [Hpt Hgv]].
            rewrite Eg in Hgv; destruct Hgv as [ofs0 [Hv0 _]]; subst v0.
            rewrite Heq in Hpt; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) (Hvb1 k b_new ofs0 ltac:(lia) Hpt)).
          - unfold flow_slots_used_bases in Hinl2; apply in_flat_map in Hinl2; destruct Hinl2 as [s [Hins Hinb]].
            destruct (Hfs1 s Hins) as [v0 [Hld [Hgv _]]].
            destruct Hinb as [<- | Hinv].
            + pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as Hva.
              pose proof (Mem.valid_access_valid_block m1 _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb_s.
              rewrite Heq in Hvb_s; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) Hvb_s).
            + destruct (fs_av s); simpl in Hinv, Hgv; try contradiction.
              destruct Hinv as [<- | []]; destruct Hgv as [ofs0 [Hv0 _]]; subst v0.
              rewrite Heq in Hld; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) (mem_ptrs_valid_load _ _ _ _ _ _ Hmv1 Hld)). }
        set (mb2 := mb_alloc_update mb1 live base_id b_new byte_size (Mem.nextblock m)).
        set (bs2 := fun b => if eq_block b b_new then byte_size else bs1 b).
        assert (Hinj2 : mb_injective mb2) by (apply mb_alloc_update_injective; assumption).
        assert (Hg2 : gamma_env mb2 bs2
                        (ae_set (rs_env st1) var_id (if Z.gtb base_id 0 then AVPtr base_id 0 0 byte_size else AVPtrBound 0 0 byte_size align))
                        (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)).
        { eapply gamma_env_alloc_step; [exact Hvid | exact Hbsz | exact Hal | exact Hfresh | | exact Hg1 | exact Hvb1 | eassumption].
          intros bid Hin; apply in_app_iff; left; exact Hin. }
        assert (Hfs2 : gamma_flow_slots mb2 bs2 m (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)
                         (clear_flow_alias var_id (rs_slots st1))).
        { eapply gamma_flow_slots_alloc_step; [exact Hvid | exact Hfresh | | exact Hfs1 | exact Hmv1 | eassumption].
          intros bid Hin; apply in_app_iff; right; exact Hin. }
        assert (Hbs2_other : forall b, b <> b_new -> bs2 b = bs1 b)
          by (intros b Hneb; unfold bs2; destruct (eq_block b b_new) as [Heq | _]; [exfalso; exact (Hneb Heq) | reflexivity]).
        assert (Hbs2_new : bs2 b_new = byte_size)
          by (unfold bs2; destruct (eq_block b_new b_new); [reflexivity | congruence]).
        assert (Hrb2 : gamma_rel_bundle bs2 (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1) m
                         (rel_transfer_alloc (rs_env st1) (rs_rel st1) var_id)).
        { eapply rel_transfer_alloc_sound;
            [exact Hvid | exact Hg1 | exact Hrb1 | eassumption | exact Hbs2_other | exact Hbs2_new | lia | exact Hvb1]. }
        assert (Hdl2 : gamma_dlist_state bs2 (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1) m
                         (dlist_transfer_alloc (rs_dl st1) var_id byte_size (alloc_plan_lookup plans pc1))).
        { eapply dlist_transfer_alloc_sound;
            [exact Hvid | lia | exact Hdl1 | eassumption | exact Hbs2_other | exact Hbs2_new | exact Hvb1|].
          intro b; destruct (plt b (Mem.nextblock m1)); [left | right]; exact p || exact n. }
        assert (Hm2 : mem_bounds_ok bs2 m) by (eapply mem_bounds_ok_alloc; [exact Hm1 | lia | eassumption]).
        assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)).
        { apply temp_env_valid_blocks_set; [eapply temp_env_valid_blocks_alloc; [exact Hvb1 | eassumption] | exact Hvid|].
          intros b' o' Heq; injection Heq as <- _; eapply Mem.valid_new_block; eassumption. }
        assert (Hmv2 : mem_ptrs_valid m) by (eapply mem_ptrs_valid_alloc; [exact Hmv1 | eassumption]).
        destruct (check_rel_edge_sound mb2 bs2 inv _ pc _ m Hnd
                    (conj Hg2 (conj Hfs2 (conj Hrb2 Hdl2)))) as [st [Elu Hgst]].
        exists mb2, bs2, st; split; [exact Hinj2 | split; [exact Elu | split; [exact Hgst | split; [exact Hm2 | split; [intros _; split; assumption | discriminate]]]]].
      * exfalso; match goal with Hin : In (mk_cfg_node _ (CIAlloc _ _ _ _ _)) (cg_nodes f) |- _ =>
          exact (Hnoalloc eq_refl _ Hin) end.
    + (* CIExternPure *)
      cbv zeta in Hnd.
      destruct (forallb (rel_expr_ub_ok (rs_env st1) (rs_rel st1)) args) eqn:Hgd; [|discriminate].
      destruct (check_rel_edge_sound mb1 bs1 inv st1 pc le m Hnd (conj Hg1 (conj Hfs1 (conj Hrb1 Hdl1)))) as [st [Elu Hgst]].
      exists mb1, bs1, st; split; [exact Hinj1 | split; [exact Elu | split; [exact Hgst | split; [exact Hm1 | split; [exact Hvbmv1 | exact Hna1]]]]].
Qed.

Theorem check_cfg_fixpoint_rel_inductive :
  forall fe ge e f init_st plans callees inv mb bs le0 m0 pc le m,
    mb_injective mb ->
    check_cfg_fixpoint_rel f init_st plans callees inv = VOk tt ->
    gamma_rel_state mb bs m0 le0 init_st ->
    mem_bounds_ok bs m0 ->
    temp_env_valid_blocks m0 le0 ->
    mem_ptrs_valid m0 ->
    cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
    exists mb' bs' st,
      mb_injective mb' /\
      rel_inv_lookup inv pc = Some st /\
      gamma_rel_state mb' bs' m le st /\
      mem_bounds_ok bs' m /\
      temp_env_valid_blocks m le /\
      mem_ptrs_valid m.
Proof.
  intros fe ge e f init_st plans callees inv mb bs le0 m0 pc le m Hinj Hchk Hg0 Hm0 Hvb0 Hmv0 Hreach.
  destruct (check_cfg_fixpoint_rel_inductive_gen true fe ge e f init_st plans callees inv mb bs le0 m0 pc le m
              Hinj Hchk Hg0 Hm0 (fun H => match H with end) (fun _ => conj Hvb0 Hmv0) Hreach)
    as [mb' [bs' [st [Hinj' [Elu [Hgst [Hmb [Hvbmv _]]]]]]]].
  destruct (Hvbmv eq_refl) as [Hvb Hmv].
  exists mb', bs', st; split; [exact Hinj' | split; [exact Elu | split; [exact Hgst | split; [exact Hmb | split; [exact Hvb | exact Hmv]]]]].
Qed.

Theorem check_cfg_fixpoint_rel_sound :
  forall fe ge e f init_st plans callees inv mb bs le0 m0 pc le m,
    mb_injective mb ->
    check_cfg_fixpoint_rel f init_st plans callees inv = VOk tt ->
    gamma_rel_state mb bs m0 le0 init_st ->
    mem_bounds_ok bs m0 ->
    temp_env_valid_blocks m0 le0 ->
    mem_ptrs_valid m0 ->
    cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
    (exists mb' bs' st,
       mb_injective mb' /\
       rel_inv_lookup inv pc = Some st /\
       gamma_rel_state mb' bs' m le st /\
       mem_bounds_ok bs' m /\
       temp_env_valid_blocks m le /\
       mem_ptrs_valid m /\
       (forall pvar esz next,
          In (mk_cfg_node pc (CIBoundsCheck pvar esz next)) (cg_nodes f) ->
          exists b ofs,
            Maps.PTree.get (pos_of_z pvar) le = Some (Vptr b ofs) /\
            0 <= Ptrofs.unsigned ofs /\
            Ptrofs.unsigned ofs + esz <= bs' b)) /\
    (forall dst ptr elem_ty next vptr,
       In (mk_cfg_node pc (CILoad dst ptr elem_ty next)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr ptr) vptr ->
       exists b ofs v_loaded,
         vptr = Vptr b ofs /\
         Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Readable /\
         Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some v_loaded) /\
    (forall ptr rhs elem_ty next vptr v_wr,
       In (mk_cfg_node pc (CIStore ptr rhs elem_ty next)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr ptr) vptr ->
       exists bs' b ofs m',
         vptr = Vptr b ofs /\
         Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Writable /\
         Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' /\
         mem_bounds_ok bs' m') /\
    (forall scrut cases default_pc vs,
       In (mk_cfg_node pc (CISwitch scrut cases default_pc)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
       exists k, Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k).
Proof.
  intros fe ge e f init_st plans callees inv mb bs le0 m0 pc le m Hinj Hchk Hg0 Hm0 Hvb0 Hmv0 Hreach.
  destruct (check_cfg_fixpoint_rel_inductive fe ge e f init_st plans callees inv mb bs le0 m0 pc le m
              Hinj Hchk Hg0 Hm0 Hvb0 Hmv0 Hreach) as [mb' [bs' [st [Hinj' [Elu [[Hge [Hfs [Hrb Hdl]]] [Hmb [Hvb Hmv]]]]]]]].
  unfold check_cfg_fixpoint_rel in Hchk.
  destruct (rel_inv_slots_supported inv &&
            ae_le (cg_entry_env f) (rs_env init_st) &&
            ae_le (rs_env init_st) (cg_entry_env f)); [|discriminate].
  unfold vbind in Hchk.
  destruct (check_rel_edge inv init_st (cg_entry f)) as [[]|]; [|discriminate].
  split; [|split; [|split]].
  - exists mb', bs', st;
    split; [exact Hinj' | split; [exact Elu | split; [split; [exact Hge | split; [exact Hfs | split; [exact Hrb | exact Hdl]]] | split; [exact Hmb | split; [exact Hvb | split; [exact Hmv|]]]]]].
    intros pvar esz next Hin.
    pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_rel in Hnd; cbn [cn_pc cn_instr] in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (Z.gtb pvar 0 && _) eqn:Hgd; [|discriminate].
    apply andb_true_iff in Hgd; destruct Hgd as [Hpos Hsf]; apply Z.gtb_gt in Hpos.
    apply orb_true_iff in Hsf; destruct Hsf as [Habs | Hrel].
    + destruct (ae_get (rs_env st) pvar) as [| | | | |bid ol oh sz|ol oh rem al| | | | | | |] eqn:Ev; simpl in Habs; try discriminate.
      * destruct (Hge pvar Hpos ltac:(rewrite Ev; discriminate)) as [v [_ Hgv]]; rewrite Ev in Hgv; contradiction.
      * repeat rewrite andb_true_iff in Habs; destruct Habs as [[[Hesz Hz] Hoh] Hhi].
        apply Z.leb_le in Hz; apply Z.leb_le in Hhi.
        destruct (Hge pvar Hpos ltac:(rewrite Ev; discriminate)) as [v [Hpt Hgv]]; rewrite Ev in Hgv.
        destruct Hgv as [ofs [-> [_ [Hbs Hro]]]]; exists (fst (mb' bid)), ofs; repeat split; [exact Hpt | lia | lia].
      * repeat rewrite andb_true_iff in Habs; destruct Habs as [[[[[Hesz Hz] Hoh] Hrem] Hal] _].
        apply Z.leb_le in Hz; apply Z.leb_le in Hrem.
        destruct (Hge pvar Hpos ltac:(rewrite Ev; discriminate)) as [v [Hpt Hgv]]; rewrite Ev in Hgv.
        destruct Hgv as [b [ofs [-> [_ [Hro [Hrem_b _]]]]]]; exists b, ofs; repeat split; [exact Hpt | lia | lia].
    + destruct (rel_ptr_expr_info (rs_env st) (rb_rels (rs_rel st)) (rb_cstrs (rs_rel st))
                  (KETemp pvar (BTpointer (BTint BI8 BUnsigned false) false))) as [[rem al]|] eqn:Einfo; [|discriminate].
      apply andb_true_iff in Hrel; destruct Hrel as [Hesz Hle]; apply Z.ltb_lt in Hesz; apply Z.leb_le in Hle.
      destruct (rel_ptr_info_temp_defined mb' bs' (rs_env st) (rb_rels (rs_rel st)) (rb_cstrs (rs_rel st)) le m pvar rem al
                  Hpos Hge (proj1 Hrb) (proj1 (proj2 Hrb)) Einfo) as [v Hpt].
      assert (Hev : Clight.eval_expr ge e le m (to_clight_expr (KETemp pvar (BTpointer (BTint BI8 BUnsigned false) false))) v)
        by (simpl; apply Clight.eval_Etempvar; exact Hpt).
      destruct (rel_ptr_expr_info_sound ge e le m mb' bs' (rs_env st) (rb_rels (rs_rel st)) (rb_cstrs (rs_rel st)) _ v rem al
                  Hmb Hge (proj1 Hrb) (proj1 (proj2 Hrb)) Einfo Hev) as [b [ofs [-> [H0 [Hrem_b _]]]]].
      exists b, ofs; repeat split; [exact Hpt | lia | lia].
  - (* Load safety *)
    intros dst ptr elem_ty next vptr Hin Hevp.
    pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_rel in Hnd; cbn [cn_pc cn_instr] in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
              rel_expr_ub_ok (rs_env st) (rs_rel st) ptr &&
              match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
              rel_ptr_access_ok (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty) eqn:Hgd; [|discriminate].
    repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[_ Hsup] _] _] Hacc].
    destruct (rel_ptr_access_ok_sound ge e le m mb' bs' (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty vptr
                Hmb Hge Hrb Hdl Hsup Hacc Hevp) as [b [ofs [Hv [_ Hvr]]]].
    destruct (Mem.valid_access_load m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Hvr) as [vl Hld].
    exists b, ofs, vl; split; [exact Hv | split; [exact Hvr | exact Hld]].
  - (* Store safety *)
    intros ptr rhs elem_ty next vptr v_wr Hin Hevp.
    pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_rel in Hnd; cbn [cn_pc cn_instr] in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (is_supported_mem_btype elem_ty &&
              rel_expr_ub_ok (rs_env st) (rs_rel st) ptr &&
              rel_expr_ub_ok (rs_env st) (rs_rel st) rhs &&
              match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
              rel_ptr_access_ok (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty &&
              av_le (rel_expr_eval_av (rs_env st) (rs_rel st) rhs) (av_of_loaded_btype elem_ty)) eqn:Hgd; [|discriminate].
    repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[[Hsup _] _] _] Hacc] _].
    destruct (rel_ptr_access_ok_sound ge e le m mb' bs' (rs_env st) (rs_rel st) (rs_dl st) ptr elem_ty vptr
                Hmb Hge Hrb Hdl Hsup Hacc Hevp) as [b [ofs [Hv [Hvw _]]]].
    destruct (Mem.valid_access_store m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) v_wr Hvw) as [m' Hst'].
    exists bs', b, ofs, m'; split; [exact Hv | split; [exact Hvw | split; [exact Hst'|]]].
    destruct Hmb as [Hmax Hperm]; split; [exact Hmax | intros b0 o0 Ho0; eapply Mem.perm_store_1; [exact Hst' | apply Hperm; exact Ho0]].
  - (* Switch safety *)
    intros scrut cases default_pc vs Hin Hevs.
    pose proof (check_cfg_nodes_rel_in callees plans inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_rel in Hnd; cbn [cn_pc cn_instr] in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (abs_expr_ub_free (rs_env st) scrut &&
              match clight_typeof scrut, abs_eval_expr (rs_env st) scrut with
              | BTint _ BSigned false, v => av_is_i32_safe v
              | BTint _ BUnsigned false, v => av_is_u32_safe v
              | BTlong BSigned false, v => av_is_i64_safe v
              | BTlong BUnsigned false, v => av_is_u64_safe v
              | _, _ => false
              end) eqn:Hgd; [|discriminate].
    apply andb_true_iff in Hgd; destruct Hgd as [Hubs Hty].
    pose proof (abs_eval_expr_sound ge e le m mb' bs' (rs_env st) scrut vs (proj1 Hmb) Hge Hubs Hevs) as Hgv.
    destruct (clight_typeof scrut) as [|sz sg vol|sg vol| | | | | |]; try discriminate;
      [ destruct sg, vol; try discriminate;
        destruct (abs_eval_expr (rs_env st) scrut); simpl in Hty, Hgv; try contradiction; try discriminate;
        destruct Hgv as [n [-> _]];
        cbn [to_ctype to_intsize to_signedness to_attr];
        unfold Cop.sem_switch_arg, Cop.classify_switch; destruct sz; simpl; eexists; reflexivity
      | destruct sg, vol; try discriminate;
        destruct (abs_eval_expr (rs_env st) scrut); simpl in Hty, Hgv; try contradiction; try discriminate;
        destruct Hgv as [n [-> _]];
        cbn [to_ctype to_signedness to_attr];
        unfold Cop.sem_switch_arg, Cop.classify_switch; simpl; eexists; reflexivity ].
Qed.

(* ========================================================================= *)
(* 4. Module-level DAG soundness theorem                                     *)
(* ========================================================================= *)

Lemma check_cfg_module_rel_aux_sound : forall verified entries,
  check_cfg_module_rel_aux verified entries = VOk tt ->
  forall e, In e entries ->
    exists pref,
      (rcs_callable (crme_summary e) = true ->
         check_param_reqs (cg_entry_env (crme_func e)) (crme_params e) (rcs_arg_reqs (crme_summary e)) = true /\
         check_entry_in_slots (cg_entry_env (crme_func e)) (crme_params e) (rs_slots (crme_init_state e)) (rcs_in_slots (crme_summary e)) = true /\
         check_entry_rel_bundle (crme_params e) (rs_rel (crme_init_state e)) (rcs_in_rels (crme_summary e)) (rcs_in_cstrs (crme_summary e)) = true /\
         check_entry_dlist (crme_params e) (rs_dl (crme_init_state e)) (rcs_dlist_spec (crme_summary e)) = true /\
         check_rel_return_summary (cg_entry_env (crme_func e)) (crme_params e) (rs_dl (crme_init_state e)) (crme_inv e) (crme_summary e) (cg_nodes (crme_func e)) = true /\
         (rcs_preserves_slots (crme_summary e) = true -> cfg_rel_is_slot_preserving (pref ++ verified) (cg_nodes (crme_func e)) = true) /\
         check_mod_params_ok (cg_entry_env (crme_func e)) (crme_params e) (pref ++ verified) (crme_inv e) (rcs_mod_params (crme_summary e)) (cg_nodes (crme_func e)) = true /\
         check_mod_frame_ranges_ok (cg_entry_env (crme_func e)) (crme_params e) (pref ++ verified) (crme_inv e) (rcs_mod_frame_ranges (crme_summary e)) (cg_nodes (crme_func e)) = true /\
         check_dcs_mod_only_dlists (pref ++ verified) (crme_inv e) (rcs_dlist_spec (crme_summary e)) (cg_nodes (crme_func e)) = true) /\
      check_cfg_fixpoint_rel (crme_func e) (crme_init_state e) (crme_alloc_plans e) (pref ++ verified) (crme_inv e) = VOk tt.
Proof.
  intros verified entries; revert verified.
  induction entries as [|hd tl IH]; intros verified Hchk e Hin; [contradiction|].
  simpl in Hchk; cbv zeta in Hchk.
  destruct (Z.eqb (rcs_id (crme_summary hd)) (crme_id hd) && _) eqn:Hgd; [|discriminate].
  apply andb_true_iff in Hgd; destruct Hgd as [Hid Hcal].
  unfold vbind in Hchk.
  destruct (check_cfg_fixpoint_rel (crme_func hd) (crme_init_state hd) (crme_alloc_plans hd) verified (crme_inv hd)) as [[]|] eqn:Hfp; [|discriminate].
  destruct Hin as [<- | Htl].
  - exists nil; simpl; split; [|exact Hfp].
    intro Hc; rewrite Hc in Hcal; repeat rewrite andb_true_iff in Hcal.
    destruct Hcal as [[[[[[[[H1 H2] H3] H4] H5] H6] H7] H8] H9].
    repeat split; try assumption.
    intro Hp; rewrite Hp in H6; simpl in H6; exact H6.
  - destruct (IH (crme_summary hd :: verified) Hchk e Htl) as [pref [Hca Hfp']].
    exists (pref ++ [crme_summary hd]); rewrite <- app_assoc; simpl; split; [exact Hca | exact Hfp'].
Qed.

Lemma slot_disjoint_from_raws_sound : forall mb bs m m' le ae args in_raws fs,
  mb_injective mb ->
  gamma_env mb bs ae le ->
  gamma_flow_slots mb bs m le fs ->
  (forall b ofs sz,
     (forall pidx off v aoff br,
        In (pidx, off) in_raws ->
        arg_ptr_const_off args pidx off = Some (v, aoff) ->
        Maps.PTree.get (pos_of_z v) le = Some (Vptr br Ptrofs.zero) ->
        b <> br \/ ofs + sz <= aoff \/ aoff + list_hdr_size <= ofs) ->
     forall ch, size_chunk ch = sz -> Mem.load ch m' b ofs = Mem.load ch m b ofs) ->
  gamma_flow_slots mb bs m' le (filter (slot_disjoint_from_raws ae args in_raws) fs).
Proof.
  intros mb bs m m' le ae args in_raws fs Hinj Hge Hfs Hmem s Hin.
  apply filter_In in Hin; destruct Hin as [Hins Hdisj].
  unfold slot_disjoint_from_raws in Hdisj; apply andb_true_iff in Hdisj; destruct Hdisj as [Hsup Hall].
  destruct (Hfs s Hins) as [vs [Hld [Hgvs Halis]]].
  exists vs; split; [|split; [exact Hgvs | exact Halis]].
  pose proof (chunk_size_align_eq (fs_ty s) Hsup) as [Hsz _].
  rewrite Hmem with (sz := btype_elem_size (fs_ty s)); [exact Hld | | exact Hsz].
  intros pidx off v aoff br Hinr Harg Hptv.
  rewrite forallb_forall in Hall; specialize (Hall (pidx, off) Hinr); simpl in Hall.
  rewrite Harg in Hall; destruct (Z.gtb v 0) eqn:Hvpos; [|discriminate]; apply Z.gtb_gt in Hvpos.
  destruct (ae_get ae v) as [| | | | |bid ol oh bsz| | | | | | | |] eqn:Ev; try discriminate.
  destruct ol, oh; try discriminate.
  destruct (Hge v Hvpos ltac:(rewrite Ev; discriminate)) as [vv [Hptv' Hgv]].
  rewrite Hptv in Hptv'; injection Hptv' as <-; rewrite Ev in Hgv; destruct Hgv as [ofs0 [Heq _]]; injection Heq as -> _.
  repeat rewrite orb_true_iff in Hall; destruct Hall as [[Hne | Hle1] | Hle2].
  - left; apply negb_true_iff, Z.eqb_neq in Hne; intro Heq; apply Hne; symmetry; exact (Hinj _ _ Heq).
  - right; left; apply Z.leb_le in Hle1; exact Hle1.
  - right; right; apply Z.leb_le in Hle2; exact Hle2.
Qed.

Theorem check_cfg_module_rel_sound : forall entries,
  check_cfg_module_rel entries = VOk tt ->
  forall e, In e entries ->
    exists pref,
      (rcs_callable (crme_summary e) = true ->
         check_param_reqs (cg_entry_env (crme_func e)) (crme_params e) (rcs_arg_reqs (crme_summary e)) = true /\
         check_entry_in_slots (cg_entry_env (crme_func e)) (crme_params e) (rs_slots (crme_init_state e)) (rcs_in_slots (crme_summary e)) = true /\
         check_entry_rel_bundle (crme_params e) (rs_rel (crme_init_state e)) (rcs_in_rels (crme_summary e)) (rcs_in_cstrs (crme_summary e)) = true /\
         check_entry_dlist (crme_params e) (rs_dl (crme_init_state e)) (rcs_dlist_spec (crme_summary e)) = true /\
         check_rel_return_summary (cg_entry_env (crme_func e)) (crme_params e) (rs_dl (crme_init_state e)) (crme_inv e) (crme_summary e) (cg_nodes (crme_func e)) = true /\
         (rcs_preserves_slots (crme_summary e) = true -> cfg_rel_is_slot_preserving pref (cg_nodes (crme_func e)) = true) /\
         check_mod_params_ok (cg_entry_env (crme_func e)) (crme_params e) pref (crme_inv e) (rcs_mod_params (crme_summary e)) (cg_nodes (crme_func e)) = true /\
         check_mod_frame_ranges_ok (cg_entry_env (crme_func e)) (crme_params e) pref (crme_inv e) (rcs_mod_frame_ranges (crme_summary e)) (cg_nodes (crme_func e)) = true /\
         check_dcs_mod_only_dlists pref (crme_inv e) (rcs_dlist_spec (crme_summary e)) (cg_nodes (crme_func e)) = true) /\
      check_cfg_fixpoint_rel (crme_func e) (crme_init_state e) (crme_alloc_plans e) pref (crme_inv e) = VOk tt.
Proof.
  intros entries Hchk e Hin.
  destruct (check_cfg_module_rel_aux_sound nil entries Hchk e Hin) as [pref [Hca Hfp]].
  rewrite app_nil_r in Hca, Hfp; exists pref; split; [exact Hca | exact Hfp].
Qed.

